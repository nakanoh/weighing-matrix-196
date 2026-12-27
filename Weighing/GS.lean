module

public import Weighing.Definitions
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

/-!
# The Goethals–Seidel array on a finite abelian group

For a function f let F(x,z) = f(z-x), and let R act by negation on columns.
The three block shapes below are F, FR and FᵀR.  Each identity for the scalar
products of their rows is proved by an explicit permutation of the summation
variable. No property of cyclic groups is required.
-/

@[expose] public section

namespace WeighingMatrix
namespace GS

variable {G : Type*} [AddCommGroup G]

def p (f : G → ℤ) (x z : G) : ℤ := f (z - x)
def q (f : G → ℤ) (x z : G) : ℤ := f (-z - x)
def r (f : G → ℤ) (x z : G) : ℤ := f (z + x)

variable [Fintype G] (f g : G → ℤ) (x y : G)

private theorem qq :
    (∑ z, q f x z * q g y z) = ∑ z, p f x z * p g y z :=
  Fintype.sum_equiv (Equiv.neg G) _ _ fun _ => rfl

private theorem rr :
    (∑ z, r f x z * r g y z) = ∑ z, p g x z * p f y z := by
  refine Fintype.sum_equiv (Equiv.addRight (x + y)) _ _ ?_
  intro z
  simp only [p, r, Equiv.coe_addRight]
  rw [mul_comm]
  congr 2 <;> grind

private theorem pq :
    (∑ z, p f x z * q g y z) = ∑ z, q g x z * p f y z := by
  refine Fintype.sum_equiv (Equiv.addRight (y - x)) _ _ ?_
  intro z
  simp only [p, q, Equiv.coe_addRight]
  rw [mul_comm]
  congr 2 <;> grind

private theorem pr :
    (∑ z, p f x z * r g y z) = ∑ z, r g x z * p f y z := by
  refine Fintype.sum_equiv (Equiv.addRight (y - x)) _ _ ?_
  intro z
  simp only [p, r, Equiv.coe_addRight]
  rw [mul_comm]
  congr 2 <;> grind

private theorem qr :
    (∑ z, q f x z * r g y z) = ∑ z, q g x z * r f y z := by
  refine Fintype.sum_equiv (Equiv.subLeft (-x - y)) _ _ ?_
  intro z
  simp only [q, r, Equiv.subLeft_apply]
  rw [mul_comm]
  congr 2 <;> grind

private theorem rq :
    (∑ z, r f x z * q g y z) = ∑ z, r g x z * q f y z := by
  refine Fintype.sum_equiv (Equiv.subLeft (-x - y)) _ _ ?_
  intro z
  simp only [q, r, Equiv.subLeft_apply]
  rw [mul_comm]
  congr 2 <;> grind

private theorem pp :
    (∑ z, p f x z * p f y z) = ∑ z, f z * f (z + (x - y)) := by
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ ?_
  intro z
  simp only [p, Equiv.subRight_apply]
  congr 2
  grind

/-- The block index is ordered TT, TF, FT, FF. -/
def block (a b c d : G → ℤ) (i j : Bool × Bool) (x z : G) : ℤ :=
  match i, j with
  | (true,  true),  (true,  true)  => p a x z
  | (true,  true),  (true,  false) => q b x z
  | (true,  true),  (false, true)  => q c x z
  | (true,  true),  (false, false) => q d x z
  | (true,  false), (true,  true)  => -q b x z
  | (true,  false), (true,  false) => p a x z
  | (true,  false), (false, true)  => -r d x z
  | (true,  false), (false, false) => r c x z
  | (false, true),  (true,  true)  => -q c x z
  | (false, true),  (true,  false) => r d x z
  | (false, true),  (false, true)  => p a x z
  | (false, true),  (false, false) => -r b x z
  | (false, false), (true,  true)  => -q d x z
  | (false, false), (true,  false) => -r c x z
  | (false, false), (false, true)  => r b x z
  | (false, false), (false, false) => p a x z

abbrev Index (G : Type*) := (Bool × Bool) × G

def array (a b c d : G → ℤ) (u v : Index G) : ℤ :=
  block a b c d u.1 v.1 u.2 v.2

variable {a b c d : G → ℤ} {k : ℕ}

omit [Fintype G] [AddCommGroup G] in
private theorem ternary_neg (h : Ternary f) (z : G) :
    -(f z) = -1 ∨ -(f z) = 0 ∨ -(f z) = 1 := by
  rcases h z with h' | h' | h' <;> simp [h']

omit [Fintype G] in
theorem entries (ha : Ternary a) (hb : Ternary b) (hc : Ternary c) (hd : Ternary d)
    (u v : Index G) :
    array a b c d u v = -1 ∨ array a b c d u v = 0 ∨ array a b c d u v = 1 := by
  unfold array block
  split <;> first
    | exact ha _
    | exact hb _
    | exact hc _
    | exact hd _
    | exact ternary_neg b hb _
    | exact ternary_neg c hc _
    | exact ternary_neg d hd _

set_option maxHeartbeats 800000 in
theorem orthogonality [DecidableEq G] (h : Corr a b c d k) (u v : Index G) :
    (∑ w, array a b c d u w * array a b c d v w) =
      if u = v then (k : ℤ) else 0 := by
  rcases u with ⟨⟨i, j⟩, s⟩
  rcases v with ⟨⟨l, m⟩, t⟩
  have H := h (s - t)
  simp only [Finset.sum_add_distrib, sub_eq_zero] at H
  simp only [array, Fintype.sum_prod_type, Fintype.sum_bool]
  cases i <;> cases j <;> cases l <;> cases m <;>
    simp [block, mul_neg, neg_mul, Finset.sum_neg_distrib, qq, rr, pq, pr, qr, rq, pp] <;>
    omega

end GS

/-- A supplementary family of four ternary functions yields a weighing matrix.
The same equivalence is used on the row and column index sets. -/
theorem goethalsSeidel {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    {n k : ℕ} (hn : n = 4 * Fintype.card G) (a b c d : G → ℤ)
    (ha : Ternary a) (hb : Ternary b) (hc : Ternary c) (hd : Ternary d)
    (h : Corr a b c d k) : ∃ W, IsWeighingMatrix (n := n) k W := by
  let e : Fin n ≃ GS.Index G := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, hn])
  let W : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => GS.array a b c d (e i) (e j)
  refine ⟨W, fun i j => GS.entries ha hb hc hd (e i) (e j), ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  calc
    _ = ∑ w, GS.array a b c d (e i) w * GS.array a b c d (e j) w :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [GS.orthogonality h]
      by_cases hij : i = j <;> simp [hij]

end WeighingMatrix
