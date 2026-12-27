module

public import Weighing.Definitions

/-! Statements for independent comparison. -/
@[expose] public section

namespace WeighingMatrix

theorem weighing_matrix_196 (k : ℕ) (hk : k ≤ 196) :
    ∃ W, IsWeighingMatrix (n := 196) k W := by
  sorry

theorem weighing_matrix_180 (k : ℕ) (hk : k ∈ weights180) :
    ∃ W, IsWeighingMatrix (n := 180) k W := by
  sorry

theorem solution : Target196 ∧ Target180 := by
  sorry

end WeighingMatrix
