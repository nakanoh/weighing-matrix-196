[日本語 README](README.ja.md)

# weighing-matrix-196

**We determined all 197 possible weights for order 196 ($m=49$) and constructed weighing matrices for 19 new weights at order 180 ($m=45$).** We proved existence in all 216 cases below using Lean 4.36.0 and Mathlib v4.36.0. The Geramita–Seberry conjecture for general orders remains open.

| Order | Weights for which existence was proved | Certificates | Autocorrelation checks |
|---|---|---:|---:|
| 196 | Every integer from 0 to 196 | 197 | 9,653 |
| 180 | 91, 94, 98, 106, 107, 110, 113, 115, 121, 126, 130, 131, 137, 146, 149, 154, 157, 162, 170 | 19 | 855 |
| Total | | 216 | 10,508 |

## Proof entry points

[Definitions.lean](Weighing/Definitions.lean) contains the shared definitions. [Challenge.lean](Challenge.lean) states the three comparison targets with placeholders. [Solution.lean](Solution.lean) proves the targets independently of Challenge. All declarations are in the `WeighingMatrix` namespace.

| Theorem | Statement |
|---|---|
| `weighing_matrix_196` | A $W(196,k)$ exists for every natural number $k\le 196$ |
| `weighing_matrix_180` | A $W(180,k)$ exists for every $k\in\mathtt{weights180}$ |
| `solution` | `Target196 ∧ Target180` |
| `W196_000` through `W196_196`, as well as `W180_091` and others | Individual existence theorems for each weight |

The reference for comparison is [the pinned file in google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/WeighingMatrix.lean). The commit is `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` and the file's Git blob is `73e18cc3d68d8c0c92bc69c23cdc7f29ee0ca92e`. We use the upstream definition of `IsWeighingMatrix` unchanged. The integer matrices satisfy both the entry condition and $W W^{\mathsf T} = k I$.

The upstream `weighing_matrix_conjecture` assumes $1\le m$ and $w\le 4m$. Here we fix $m$ at 49 or 45. In the first case we require $w\le196$. In the second, the weight must belong to the specified list. No part of the proof assumes the general upstream statement. This is a standalone project. Avoid importing it together with the upstream file, which contains definitions with the same names.

## Construction and verification

1. `goethalsSeidel` in [GS.lean](Weighing/GS.lean) works over any finite abelian group. Let $F_f(x,z)=f(z-x)$ and let $R$ reverse the column indices by $R(z)=-z$. In the implementation, `p` denotes $F_f$, `q` denotes $F_fR$, and `r` denotes $F_f^{\mathsf T}R$. In the inner products between blocks, bijections on the indices cancel the cross terms and reduce the diagonal blocks to sums of autocorrelations. We reindex the rows and columns by `Fin n` using the same bijection for both.
2. `pop_spec` in [Pop.lean](Weighing/Pop.lean) proves that 6 stages of masked addition give the sum of the low 64 bits. [Dot.lean](Weighing/Dot.lean) decodes each value as the difference between the corresponding bits of 2 masks, one positive and one negative. It computes the signed inner product from the bit counts of 4 intersections. The difference is 0 even when both bits are set. Bits above the relevant $m$ bits are discarded.
3. [Shift.lean](Weighing/Shift.lean) proves that for any input mask, the permutation obtained by combining cyclic shifts in each coordinate reads the bit at $x+t$. The leftmost bit of each string is bit 0. The index is $7i+j$ for $\mathbb F_7^2$ and $15i+5j+h$ for $\mathbb F_3^2\times\mathbb Z/5\mathbb Z$. Each coordinate of the additive group uses `Fin` with modular addition.
4. `check_sound` in [Checker.lean](Weighing/Checker.lean) derives from the checks at all shifts that the sum of the autocorrelations of the 4 functions is $k$ at the zero shift and 0 elsewhere. `of_checked` passes this result to the general theorem. Each certificate requires computations for 49 or 45 shifts. The proof never expands the concrete matrix product.
5. [Order180.lean](Weighing/Order180.lean) and the 8 files for order 196 store each row as literal masks and prove each check with `decide +kernel`. For order 196, Lean also verifies that concatenating the 8 intervals gives exactly `List.range 197`.

## Reproducing the results

You can use elan to manage the Lean toolchain. The Python scripts use only the standard library of Python 3.10 or later. Run the following commands from the root of the extracted project.

```sh
sha256sum --check SHA256SUMS
lake exe cache get
lake --wfail build
python3 scripts/audit.py
lake comparator
```

To reduce memory use, you can set `export LEAN_NUM_THREADS=2` before running the commands. The build covers `Solution` and all its dependencies. All Lean proofs are included, so the build requires no Python.

- [weighing_cert.txt](weighing_cert.txt) preserves the 216 supplied lines byte for byte. The hyphen in the original filename was changed to an underscore as requested.
- `python3 scripts/certificates.py` enumerates the coordinates of the direct product groups, independently recomputes the integer autocorrelations, and compares the 9 Lean files byte for byte with the output of regeneration. Adding `--write` regenerates those source files.
- [scripts/audit.py](scripts/audit.py) checks the certificates, the hash of the upstream definition, forbidden tokens, versions, build diagnostics, the types of both conclusions, `#print axioms` for 241 declarations, and `leanchecker` for all 17 modules, including Challenge. A single discrepancy causes the audit to fail. It also checks that the public, server, and private object files exist for each module.
- [audit_log.txt](audit_log.txt) records the full audit after the initial build. [clean_build_log.txt](clean_build_log.txt) separately records a rebuild in an empty output directory and the accompanying axiom audit. All 48 object files were byte-for-byte identical across the 2 builds. Each module was rechecked individually against the environment immediately after its imports. We did not use the mode that rechecks every declaration in the dependencies from scratch.
- [source_check.txt](source_check.txt) records the comparison of the local dependency sources with the public archives at the pinned revisions. The verification environment used Lake's local package settings to access the verified dependencies and an existing Mathlib cache. The ZIP archive omits local paths and build artifacts and includes a manifest pinning the standard Git dependencies.
- [.github/workflows/ci.yml](.github/workflows/ci.yml) checks tracked files for credentials and temporary files, verifies [SHA256SUMS](SHA256SUMS), runs the audit, and compares the three targets in [comparator.json](comparator.json) using the default Linux sandbox. The comparison requires Bubblewrap (`bwrap`).

The axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`. The main theorems and all 216 individual theorems depend on these 3 axioms alone. Some lemmas depend on only a subset of them.

We also verified that the checker rejects incorrect inputs. In a working copy, we flipped only the least significant bit of the first positive mask for each of $W(180,91)$ and $W(196,0)$. The Lean check failed in both cases. The included certificates match the original data.

## What “new” means here

Our reference is Michaël Perreault, [All Weighing Matrices of Order at Most 160 via Cyclotomic-Coset Pair Matching, Table 3](https://library.arithmoi.org/library/explorations/weighing-matrices-160/read/9/) ([public data and code](https://github.com/mik-tf/weighing-matrices-160), [DOI](https://doi.org/10.5281/zenodo.25106032)). Applying the rules of that table to the public records, our certificates cover all 17 weights listed as open at order 196 and the specified 19 of the 76 weights listed as open at order 180. The remaining 57 cases at order 180 are the difference between that table and these certificates.

This comparison measures progress relative to the published table. We have not assessed priority of discovery worldwide or the number of cases still open in the latest literature. The existence theorems proved in Lean are independent of the published table and the known results it lists.

## License

[Apache License 2.0](LICENSE). [Definitions.lean](Weighing/Definitions.lean) records the copyright notice for the upstream definition and identifies the changes. The certificate data were supplied with the original request. AI was used to write the Lean implementation and verification code.
