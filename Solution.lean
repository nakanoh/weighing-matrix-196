module

public import Weighing.Order180
public import Weighing.Order196Part0
public import Weighing.Order196Part1
public import Weighing.Order196Part2
public import Weighing.Order196Part3
public import Weighing.Order196Part4
public import Weighing.Order196Part5
public import Weighing.Order196Part6
public import Weighing.Order196Part7

/-! # Finite instances of the Geramita–Seberry conjecture -/
public section

namespace WeighingMatrix

/-- Every weight at order 196, including both endpoints. -/
theorem weighing_matrix_196 (k : ℕ) (hk : k ≤ 196) :
    ∃ W, IsWeighingMatrix (n := 196) k W := by
  have cover : List.range 197 =
      part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 := by
    decide +kernel
  have all : ∀ i ∈ List.range 197, ∃ W, IsWeighingMatrix (n := 196) i W := by
    rw [cover]
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨part0_ok, part1_ok⟩, part2_ok⟩, part3_ok⟩, part4_ok⟩,
      part5_ok⟩, part6_ok⟩, part7_ok⟩
  exact all k (List.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The nineteen specified weights at order 180. -/
theorem weighing_matrix_180 (k : ℕ) (hk : k ∈ weights180) :
    ∃ W, IsWeighingMatrix (n := 180) k W :=
  weights180_ok k hk

/-- The two comparison targets from Challenge.lean. -/
theorem solution : Target196 ∧ Target180 :=
  ⟨weighing_matrix_196, weighing_matrix_180⟩

end WeighingMatrix
