module

public import Weighing.Pop
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Int.Defs

/-! # Signed bit masks and exact dot products -/

@[expose] public section

namespace WeighingMatrix

/-- The two masks encode positive and negative entries. An overlap cancels,
so the signed representation always takes ternary values. -/
structure Mask where
  pos : ℕ
  neg : ℕ

namespace Mask

def val (a : Mask) (i : ℕ) : ℤ :=
  ((a.pos.testBit i).toNat : ℤ) - ((a.neg.testBit i).toNat : ℤ)

theorem ternary (a : Mask) (i : ℕ) :
    a.val i = -1 ∨ a.val i = 0 ∨ a.val i = 1 := by
  unfold val
  cases a.pos.testBit i <;> cases a.neg.testBit i <;> decide

def overlap (m x y : ℕ) : ℤ :=
  pop ((x &&& y) &&& (2^m - 1))

/-- Signed dot product over the first `m` bits, for `m ≤ 64`. -/
def dot (m : ℕ) (a b : Mask) : ℤ :=
  (overlap m a.pos b.pos - overlap m a.pos b.neg) -
  (overlap m a.neg b.pos - overlap m a.neg b.neg)

private theorem bit_eq (n i : ℕ) : (n >>> i) % 2 = (n.testBit i).toNat := by
  rw [← Nat.decide_shiftRight_mod_two_eq_one]
  rcases Nat.mod_two_eq_zero_or_one (n >>> i) with h | h <;> rw [h] <;> rfl

private theorem overlap_spec {m : ℕ} (hm : m ≤ 64) (x y : ℕ) :
    overlap m x y =
    ∑ i : Fin m, ((x.testBit i.val).toNat : ℤ) * ((y.testBit i.val).toNat : ℤ) := by
  rw [overlap, Nat.and_two_pow_sub_one_eq_mod, pop_spec, Nat.cast_sum,
    ← Nat.add_sub_of_le hm, Finset.sum_range_add]
  have z : ∀ i : ℕ, (↑(((((x &&& y) % 2^m) >>> (m+i)) % 2) : ℕ) : ℤ) = 0 := by
    intro i
    rw [bit_eq, Nat.testBit_mod_two_pow, decide_eq_false (by omega)]
    rfl
  simp only [z, Finset.sum_const_zero, add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [bit_eq, Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and, Nat.testBit_and]
  cases x.testBit i.val <;> cases y.testBit i.val <;> rfl

theorem dot_spec {m : ℕ} (hm : m ≤ 64) (a b : Mask) :
    Mask.dot m a b = ∑ i : Fin m, a.val i.val * b.val i.val := by
  simp only [dot, val, sub_mul, overlap_spec hm]
  simp only [mul_sub, Finset.sum_sub_distrib]

end Mask
end WeighingMatrix
