module

public import Weighing.GS
public import Weighing.Dot
public import Weighing.Shift

/-!
# A verified reduction to one scalar test per translation

The word length is a parameter. Only the proof of the bit permutation and the
equivalence between coordinates and bit positions depend on the group.
-/
@[expose] public section

namespace WeighingMatrix

structure Family where
  a : Mask
  b : Mask
  c : Mask
  d : Mask

namespace Mask

def decode {m : ℕ} {G : Type*} (a : Mask) (idx : G ≃ Fin m) (x : G) : ℤ :=
  a.val (idx x).val

def translated (a : Mask) (s : ℕ → ℕ) : Mask := ⟨s a.pos, s a.neg⟩

def score (m : ℕ) (a : Mask) (s : ℕ → ℕ) : ℤ :=
  dot m a (a.translated s)

end Mask

section General

variable {m : ℕ} {G : Type*} [Fintype G] [AddCommGroup G]
    (idx : G ≃ Fin m) (shift : G → ℕ → ℕ)

def Routes : Prop :=
  ∀ t x n, (shift t n).testBit (idx x).val = n.testBit (idx (x + t)).val

theorem score_spec (hm : m ≤ 64) (hs : Routes idx shift) (a : Mask) (t : G) :
    a.score m (shift t) = ∑ x, a.decode idx x * a.decode idx (x + t) := by
  rw [Mask.score, Mask.dot_spec hm]
  symm
  refine Fintype.sum_equiv idx _ _ ?_
  intro x
  simp only [Mask.decode, Mask.val, Mask.translated, hs t x]

variable [DecidableEq G]

def checkAt (len : ℕ) (perm : G → ℕ → ℕ) (k : ℕ) (f : Family) (t : G) : Bool :=
  let s := perm t
  (f.a.score len s + f.b.score len s + f.c.score len s + f.d.score len s) ==
    (if t = 0 then (k : ℤ) else 0)

/-- A successful check gives exactly the signed, unnormalised autocorrelation. -/
theorem check_sound (hm : m ≤ 64) (hs : Routes idx shift) {k : ℕ} {f : Family}
    (h : ∀ t, checkAt m shift k f t = true) :
    Corr (f.a.decode idx) (f.b.decode idx) (f.c.decode idx) (f.d.decode idx) k := by
  intro t
  have ht := h t
  simp only [checkAt, beq_iff_eq, score_spec idx shift hm hs] at ht
  simpa only [Finset.sum_add_distrib] using ht

theorem of_checked (hm : m ≤ 64) (hs : Routes idx shift) (k : ℕ) (f : Family)
    (h : ∀ t, checkAt m shift k f t = true) :
    ∃ W, IsWeighingMatrix (n := 4 * m) k W := by
  have hc : Fintype.card G = m := (Fintype.card_congr idx).trans (Fintype.card_fin m)
  exact goethalsSeidel (by rw [hc]) _ _ _ _
    (fun _ => Mask.ternary _ _) (fun _ => Mask.ternary _ _)
    (fun _ => Mask.ternary _ _) (fun _ => Mask.ternary _ _)
    (check_sound idx shift hm hs h)

end General

theorem checked49 (k : ℕ) (f : Family)
    (h : ∀ i j : Fin 7, checkAt 49 shift49 k f (i, j) = true) :
    ∃ W, IsWeighingMatrix (n := 196) k W :=
  of_checked idx49 shift49 (by decide) shift49_spec k f (fun t => h t.1 t.2)

theorem checked45 (k : ℕ) (f : Family)
    (h : ∀ (i j : Fin 3) (z : Fin 5), checkAt 45 shift45 k f (i, j, z) = true) :
    ∃ W, IsWeighingMatrix (n := 180) k W :=
  of_checked idx45 shift45 (by decide) shift45_spec k f (fun t => h t.1 t.2.1 t.2.2)

end WeighingMatrix
