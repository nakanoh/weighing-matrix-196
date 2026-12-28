module

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.EquivFin

/- Definition from FormalConjectures/Wikipedia/WeighingMatrix.lean,
   commit d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
   Modified file: local imports, finite targets and construction hypotheses. -/
@[expose] public section

namespace WeighingMatrix

def IsWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • 1

def Ternary {G : Type*} (a : G → ℤ) : Prop :=
  ∀ x, a x = -1 ∨ a x = 0 ∨ a x = 1

def Corr {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (a b c d : G → ℤ) (k : ℕ) : Prop :=
  ∀ t : G, (∑ x : G, (a x * a (x + t) + b x * b (x + t) +
                     c x * c (x + t) + d x * d (x + t))) =
    if t = 0 then (k : ℤ) else 0

def weights180 : List ℕ :=
  [91, 94, 98, 106, 107, 110, 113, 115, 121, 126, 130, 131, 137, 146, 149, 154, 157, 162, 170]

def Target196 : Prop :=
  ∀ k : ℕ, k ≤ 196 → ∃ W, IsWeighingMatrix (n := 4 * 49) k W

def Target180 : Prop :=
  ∀ k : ℕ, k ∈ weights180 → ∃ W, IsWeighingMatrix (n := 4 * 45) k W

end WeighingMatrix
