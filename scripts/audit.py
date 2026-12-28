#!/usr/bin/env python3
"""Audit the finite Lean proofs. Execute from any directory with Python 3.10+."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time

from certificates import ROOT, SOURCE, WEIGHTS, compare, name, read_rows

MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
DEFINITION = '18f265e04324b3e951fe058004915d38944f04c1fab450b72698d9a046cb0921'
CERT = 'd18a6c8b2af5225752f3f06785cd0af6598860796b8b458c703c04fa6139b5ec'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'\b(?:sorry|admit|native_decide|unsafe|axiom|implemented_by)\b')
DIAGNOSTIC = re.compile(r'\b(?:warning|error):|^⚠|^✖', re.M | re.I)
CORE = ['GS.entries', 'GS.orthogonality', 'goethalsSeidel', 'pop_spec',
        'Mask.ternary', 'Mask.dot_spec', 'shift49_spec', 'shift45_spec',
        'score_spec', 'check_sound', 'of_checked', 'checked49', 'checked45']
FINAL = ['weighing_matrix_196', 'weighing_matrix_180', 'solution']

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def run(*args, stdin=None):
    print('$', shlex.join(args), flush=True)
    start = time.monotonic()
    p = subprocess.run(args, input=stdin, text=True, encoding='utf-8',
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end='')
    print(f'[exit {p.returncode}, {time.monotonic()-start:.2f}s]', flush=True)
    require(p.returncode == 0, f'command failed: {args}')
    require(not DIAGNOSTIC.search(p.stdout), f'diagnostic from {args}')
    return p.stdout

def check_sources():
    require(SOURCE.is_file() and hashlib.sha256(SOURCE.read_bytes()).hexdigest() == CERT,
            'certificate bytes differ from the supplied file')
    compare(read_rows())
    manifest = json.loads(Path('lake-manifest.json').read_text())
    dep = next(d for d in manifest['packages'] if d['name'] == 'mathlib')
    require(dep['rev'] == MATHLIB and dep['inputRev'] == 'v4.36.0', 'unexpected Mathlib')
    print('Mathlib pin:', dep['inputRev'], dep['rev'])
    require(Path('lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0',
            'unexpected toolchain pin')
    print('Lake local package overrides present:', Path('.lake/package-overrides.json').exists())
    text = Path('Weighing/Definitions.lean').read_text(encoding='utf-8')
    definition = text[text.index('def IsWeighingMatrix'):text.index('\n\n', text.index('def IsWeighingMatrix'))]
    require(hashlib.sha256(definition.encode()).hexdigest() == DEFINITION,
            'predicate differs from the pinned upstream definition')
    print('Pinned IsWeighingMatrix definition: PASS', DEFINITION)
    config = json.loads(Path('comparator.json').read_text())
    require(config == {
        'challenge_module': 'Challenge', 'solution_module': 'Solution',
        'theorem_names': ['WeighingMatrix.' + n for n in FINAL],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
    }, 'unexpected comparator configuration')
    require('allowNonModules' not in Path('lakefile.toml').read_text(),
            'module enforcement must stay enabled')
    sources = sorted(f for f in Path('.').rglob('*.lean') if '.lake' not in f.parts and '.git' not in f.parts)
    for f in sources:
        require(f.is_file() and not f.is_symlink(), f'not a regular file: {f}')
        src = f.read_text(encoding='utf-8')
        require(src.startswith('module\n'), f'missing module header: {f}')
        require(len(src.splitlines()) <= 10000, f'too many lines: {f}')
        if f == Path('Challenge.lean'):
            require(len(src.splitlines()) <= 1000 and f.stat().st_size <= 100 * 1024,
                    'Challenge exceeds the submission limits')
            print(f'Challenge: {len(src.splitlines())} lines, {f.stat().st_size} bytes.')
            src, count = re.subn(r'^  sorry$', '', src, flags=re.M)
            require(count == len(FINAL), 'unexpected number of comparison placeholders')
        hits = FORBIDDEN.findall(src)
        require(not hits, f'blocked tokens in {f}: {hits}')
        print(hashlib.sha256(f.read_bytes()).hexdigest(), f)
    print(f'Lean modules: {len(sources)}. Forbidden tokens: 0.')
    return [str(p.with_suffix('')).replace(os.sep, '.') for p in sources]

def check_declarations():
    rows = [name(m,k) for m in WEIGHTS for k in WEIGHTS[m]]
    blocks = ['weights180_ok'] + [f'part{i}_ok' for i in range(8)]
    names = ['WeighingMatrix.'+s for s in CORE + rows + blocks + FINAL]
    # Type-check the two externally usable conclusions, with an explicit list for order 180.
    checks = f'''import Solution
open WeighingMatrix
example : ∀ k : ℕ, k ≤ 196 → ∃ W, IsWeighingMatrix (n := 4 * 49) k W :=
  weighing_matrix_196
example : ∀ k : ℕ, k ∈ ({WEIGHTS[45]} : List ℕ) →
    ∃ W, IsWeighingMatrix (n := 4 * 45) k W := weighing_matrix_180
example : Target196 ∧ Target180 := solution
'''
    checks += ''.join(f'#print axioms {n}\n' for n in names)
    print(f'Comparing targets and running #print axioms on {len(names)} declarations.')
    output = run('lake','env','lean','--stdin',stdin=checks)
    reports = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", output)
    require(len(reports) == len(names) and set(n for n,_ in reports) == set(names),
            'incomplete dependency report')
    for n, body in reports:
        used = {a.strip() for a in body.split(',') if a.strip()}
        require(used <= ALLOWED, f'unexpected dependency in {n}: {used - ALLOWED}')
        if n.split('.')[-1] in FINAL + rows:
            require(used == ALLOWED, f'check dependency report for {n}')
    print(f'PASS: {len(reports)} dependency reports including all {len(rows)} individual weights.')

def replay(modules):
    # Starting a separate checker process for each module bounds peak memory.
    for module in modules:
        base = Path('.lake/build/lib/lean') / module.replace('.', '/')
        for suffix in ['.olean', '.olean.server', '.olean.private']:
            require(Path(str(base)+suffix).is_file(), f'missing object part for {module}: {suffix}')
        result = run('lake','env','leanchecker','--verbose',module)
        require('replaying '+module in result.splitlines(), f'no replay for {module}')
    print(f'PASS: leanchecker replayed {len(modules)} project modules.')

def main():
    os.chdir(ROOT)
    os.environ.setdefault('LEAN_NUM_THREADS', '2')
    print('weighing-matrix-196 | certificate, build, dependency and replay audit')
    print('LEAN_NUM_THREADS =', os.environ['LEAN_NUM_THREADS'])
    modules = check_sources()
    version = run('lake','env','lean','--version')
    require('version 4.36.0,' in version, 'unexpected runtime version')
    run('lake','--wfail','build')
    run('lake','--wfail','build','Challenge')
    check_declarations()
    replay(modules)
    print('PASS: all checks completed.')

if __name__ == '__main__':
    try:
        main()
    except Exception as exc:
        print('FAILED:', exc, file=sys.stderr)
        sys.exit(1)
