module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Fintype.Prod

/-!
# Translations in the two product groups

Within a packed word, each coordinate acts by rotation of fixed-width lanes.
The checks below verify the lane routing independently of the word's contents.
-/

@[expose] public section

namespace WeighingMatrix

abbrev G49 := Fin 7 × Fin 7
abbrev G45 := Fin 3 × Fin 3 × Fin 5

/-- Row-major coordinates, with the second coordinate varying fastest. -/
def idx49 : G49 ≃ Fin 49 where
  toFun x := ⟨7 * x.1.val + x.2.val, by omega⟩
  invFun i := (⟨i.val / 7, by omega⟩, ⟨i.val % 7, by omega⟩)
  left_inv x := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv i := by apply Fin.ext; dsimp; omega

/-- Row-major coordinates, with the third coordinate varying fastest. -/
def idx45 : G45 ≃ Fin 45 where
  toFun x := ⟨15 * x.1.val + 5 * x.2.1.val + x.2.2.val, by omega⟩
  invFun i := (⟨i.val / 15, by omega⟩, ⟨i.val / 5 % 3, by omega⟩, ⟨i.val % 5, by omega⟩)
  left_inv x := by
    apply Prod.ext
    · apply Fin.ext; dsimp; omega
    · apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv i := by apply Fin.ext; dsimp; omega

/-- Rotate each block of `width` bits to the right by `r`.
`starts` has a single bit at the start of every block, `allBits` covers the whole word. -/
def turn (width starts allBits r n : ℕ) : ℕ :=
  let l := width - r
  let low := ((1 <<< l) - 1) * starts
  ((n >>> r) &&& low) ||| ((n <<< l) &&& (allBits - low))

/-- The two masks route exactly one source bit `j` to the destination bit `i`. -/
private def routed (width starts allBits r i j : ℕ) : Bool :=
  let l := width - r
  let low := ((1 <<< l) - 1) * starts
  if low.testBit i then
    !(allBits - low).testBit i && (r + i == j)
  else
    (allBits - low).testBit i && decide (i ≥ l) && (i - l == j)

private theorem turn_spec {width starts allBits r i j : ℕ} (n : ℕ)
    (h : routed width starts allBits r i j) :
    (turn width starts allBits r n).testBit i = n.testBit j := by
  simp only [turn, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  unfold routed at h
  dsimp only at h
  split at h <;> rename_i hbit
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    simp [hbit, h.1, h.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp [hbit, h.1.1, h.1.2, h.2]

/-- The bit of the output at `x` is the input bit at `x + t`. -/
def shift49 (t : G49) (n : ℕ) : ℕ :=
  turn 49 1 0x1ffffffffffff (7 * t.1.val)
    (turn 7 0x40810204081 0x1ffffffffffff t.2.val n)

/-- Three independent cyclic coordinates of lengths 3, 3, 5. -/
def shift45 (t : G45) (n : ℕ) : ℕ :=
  turn 45 1 0x1fffffffffff (15 * t.1.val)
    (turn 15 0x40008001 0x1fffffffffff (5 * t.2.1.val)
      (turn 5 0x10842108421 0x1fffffffffff t.2.2.val n))

private theorem row49 : ∀ (u i j : Fin 7),
    routed 49 1 0x1ffffffffffff (7 * u.val) (idx49 (i, j)).val (idx49 (i+u, j)).val := by
  decide +kernel

private theorem col49 : ∀ (v i j : Fin 7),
    routed 7 0x40810204081 0x1ffffffffffff v.val (idx49 (i, j)).val (idx49 (i, j+v)).val := by
  decide +kernel

theorem shift49_spec (t x : G49) (n : ℕ) :
    (shift49 t n).testBit (idx49 x).val = n.testBit (idx49 (x+t)).val := by
  rcases t with ⟨u, v⟩
  rcases x with ⟨i, j⟩
  exact (turn_spec _ (row49 u i j)).trans (turn_spec n (col49 v (i+u) j))

private theorem first45 : ∀ (u i j : Fin 3) (h : Fin 5),
    routed 45 1 0x1fffffffffff (15 * u.val)
      (idx45 (i, j, h)).val (idx45 (i+u, j, h)).val := by
  decide +kernel

private theorem second45 : ∀ (v i j : Fin 3) (h : Fin 5),
    routed 15 0x40008001 0x1fffffffffff (5 * v.val)
      (idx45 (i, j, h)).val (idx45 (i, j+v, h)).val := by
  decide +kernel

private theorem third45 : ∀ (w : Fin 5) (i j : Fin 3) (h : Fin 5),
    routed 5 0x10842108421 0x1fffffffffff w.val
      (idx45 (i, j, h)).val (idx45 (i, j, h+w)).val := by
  decide +kernel

theorem shift45_spec (t x : G45) (n : ℕ) :
    (shift45 t n).testBit (idx45 x).val = n.testBit (idx45 (x+t)).val := by
  rcases t with ⟨u, v, w⟩
  rcases x with ⟨i, j, h⟩
  exact (turn_spec _ (first45 u i j h)).trans
    ((turn_spec _ (second45 v (i+u) j h)).trans (turn_spec n (third45 w (i+u) (j+v) h)))

end WeighingMatrix
