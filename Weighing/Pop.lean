module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Counting bits by parallel addition

At each stage a single pair of bitwise masks selects all the even and odd
lanes. Their sums fit in the doubled lanes. All claims about carries are
proved for arbitrary inputs, including those with high bits set.
-/

@[expose] public section

namespace WeighingMatrix

def mergeLanes (width mask x : ℕ) : ℕ :=
  (x &&& mask) + ((x >>> width) &&& mask)

/-- Population count of the least significant 64 bits. -/
def pop (x : ℕ) : ℕ :=
  let a := mergeLanes 1  0x5555555555555555 x
  let b := mergeLanes 2  0x3333333333333333 a
  let c := mergeLanes 4  0x0f0f0f0f0f0f0f0f b
  let d := mergeLanes 8  0x00ff00ff00ff00ff c
  let e := mergeLanes 16 0x0000ffff0000ffff d
  mergeLanes 32 0x00000000ffffffff e % 0x10000000000000000

private theorem mask_bound (x mask n : ℕ) :
    (x &&& mask) % 2^n ≤ mask % 2^n := by
  rw [Nat.and_mod_two_pow]
  exact Nat.and_le_right

private theorem masked_lane (x mask w t : ℕ)
    (h : (mask >>> t) % 2^(w+w) = 2^w - 1) :
    ((x &&& mask) >>> t) % 2^(w+w) = (x >>> t) % 2^w := by
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, h,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

private theorem merge_spec (x mask w t : ℕ)
    (hm : (mask >>> t) % 2^(w+w) = 2^w - 1)
    (hc : 2 * (mask % 2^t) < 2^t)
    (hl : 2 * (2^w - 1) < 2^(w+w)) :
    (mergeLanes w mask x >>> t) % 2^(w+w) =
    (x >>> t) % 2^w + (x >>> (t+w)) % 2^w := by
  have nocarry : (x &&& mask) % 2^t + ((x >>> w) &&& mask) % 2^t < 2^t := by
    have := mask_bound x mask t
    have := mask_bound (x >>> w) mask t
    omega
  have shift (a b : ℕ) (h : a % 2^t + b % 2^t < 2^t) :
      (a+b) >>> t = (a >>> t) + (b >>> t) := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.add_div (Nat.pow_pos (by decide : 0 < 2)),
      ite_eq_right (Nat.not_le_of_lt h), Nat.add_zero]
  rw [mergeLanes, shift _ _ nocarry, Nat.add_mod, masked_lane _ _ _ _ hm,
    masked_lane _ _ _ _ hm, ← Nat.shiftRight_add, Nat.add_comm w t]
  exact Nat.mod_eq_of_lt (by
    have := Nat.mod_lt (x >>> t) (Nat.pow_pos (by decide : 0 < 2) (n := w))
    have := Nat.mod_lt (x >>> (t+w)) (Nat.pow_pos (by decide : 0 < 2) (n := w))
    omega)

private def Lanes (x y w c : ℕ) : Prop :=
  ∀ i : Fin c, (y >>> (i.val*w)) % 2^w =
    ∑ j ∈ Finset.range w, (x >>> (i.val*w + j)) % 2

private theorem step (w c mask : ℕ) {x y : ℕ}
    (h : Lanes x y w (c+c))
    (hm : ∀ i : Fin c,
      (mask >>> (i.val*(w+w))) % 2^(w+w) = 2^w - 1 ∧
      2 * (mask % 2^(i.val*(w+w))) < 2^(i.val*(w+w)))
    (hl : 2 * (2^w - 1) < 2^(w+w)) :
    Lanes x (mergeLanes w mask y) (w+w) c := by
  intro i
  rw [merge_spec _ _ _ _ (hm i).1 (hm i).2 hl, Finset.sum_range_add]
  have h₁ := h ⟨i.val+i.val, by omega⟩
  have h₂ := h ⟨(i.val+i.val).succ, by omega⟩
  simp only [Nat.succ_mul, Nat.add_mul, Nat.mul_add, Nat.add_assoc] at h₁ h₂ ⊢
  exact congrArg₂ (· + ·) h₁ h₂

/-- Soundness of the six bit-parallel reductions. -/
theorem pop_spec (n : ℕ) : pop n = ∑ i ∈ Finset.range 64, (n >>> i) % 2 := by
  have init : Lanes n n 1 64 := by
    intro i
    rw [Finset.sum_range_one, Nat.add_zero]
    rfl
  have ha := step 1 32 0x5555555555555555 init (by decide) (by decide)
  have hb := step 2 16 0x3333333333333333 ha (by decide) (by decide)
  have hc := step 4 8 0x0f0f0f0f0f0f0f0f hb (by decide) (by decide)
  have hd := step 8 4 0x00ff00ff00ff00ff hc (by decide) (by decide)
  have he := step 16 2 0x0000ffff0000ffff hd (by decide) (by decide)
  have hf := step 32 1 0x00000000ffffffff he (by decide) (by decide)
  have done := hf ⟨0, by decide⟩
  simp only [Nat.zero_mul, Nat.shiftRight_zero, Nat.zero_add] at done
  exact done

end WeighingMatrix
