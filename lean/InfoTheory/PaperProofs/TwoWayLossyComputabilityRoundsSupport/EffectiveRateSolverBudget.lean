import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateScale

/-! # Bit tape and machine-step budgets for all dual grid LP calls -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open scoped BigOperators
namespace RationalTwoWayInput

def gridProgramVariables (I : RationalTwoWayInput) (S : ℕ) : ℕ :=
  S ^ ((I.k - 1) + (I.l - 1))

def gridProgramRows (I : RationalTwoWayInput) (S : ℕ) : ℕ :=
  let v := I.gridProgramVariables S
  2 * v + v * (1 + 2 * v)

/-- Total bit length of each serialized solver input. -/
def gridInputTapeCap (I : RationalTwoWayInput) (S : ℕ) : ℕ :=
  let v := I.gridProgramVariables S
  let r := I.gridProgramRows S
  2 * (v + r) + 2 + (v + r * (v + 1)) * I.gridProgramBitWidth S

/-- Label steps used by one call to the LP solver. -/
def gridSolverStepCap (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver) (S : ℕ) : ℕ :=
  solver.prefactor * (I.gridProgramVariables S + I.gridProgramRows S + I.gridProgramBitWidth S + 1) ^
    solver.degree

def gridReplyHeightCap (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver) (S : ℕ) : ℕ :=
  I.gridInputTapeCap S + I.gridSolverStepCap solver S * tm2PushBound solver.machine.tm

theorem GridMeshBound.program_sizes {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (hγ : 0 < I.tolerance) {g : ℚ × ℚ} (hg : g ∈ I.penaltyGrid) :
    (I.programAt g).numVariables ≤ I.gridProgramVariables S ∧
      (I.programAt g).numConstraints ≤ I.gridProgramRows S ∧
      (I.programAt g).maxBitLength ≤ I.gridProgramBitWidth S := by
  obtain ⟨hn, hN, hJ⟩ := h.mesh g hg
  exact I.programAt_sizes hg hγ ((Nat.le_succ _).trans h.axis₁) ((Nat.le_succ _).trans h.axis₂) hn hN hJ

theorem GridMeshBound.input_tape_length {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (hγ : 0 < I.tolerance) {g : ℚ × ℚ} (hg : g ∈ I.penaltyGrid) :
    (I.programAt g).encode.length ≤ I.gridInputTapeCap S := by
  obtain ⟨hv, hr, hw⟩ := h.program_sizes hγ hg
  refine (I.programAt g).encoded_length_le.trans ?_
  unfold gridInputTapeCap
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add hv hr)) _)
    (Nat.mul_le_mul (Nat.add_le_add hv (Nat.mul_le_mul hr (Nat.add_le_add_right hv _))) hw)

theorem GridMeshBound.solver_step_bound {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (solver : KhachiyanBinarySolver) (hγ : 0 < I.tolerance)
    {g : ℚ × ℚ} (hg : g ∈ I.penaltyGrid) :
    let P := I.programAt g
    solver.prefactor * (P.numVariables + P.numConstraints + P.maxBitLength + 1) ^ solver.degree ≤
      I.gridSolverStepCap solver S := by
  obtain ⟨hv, hr, hw⟩ := h.program_sizes hγ hg
  unfold gridSolverStepCap
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- The batch includes one extra call for a seed at the zero penalty. -/
theorem GridMeshBound.solver_batch_bound {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (solver : KhachiyanBinarySolver) (hγ : 0 < I.tolerance) :
    let P₀ := I.programAt (0, 0)
    solver.batchStepBound I.penaltyGrid I.programAt +
      solver.prefactor * (P₀.numVariables + P₀.numConstraints + P₀.maxBitLength + 1) ^ solver.degree ≤
      (S ^ 2 + 1) * I.gridSolverStepCap solver S := by
  have hzero : (0, 0) ∈ I.penaltyGrid := Finset.mem_product.mpr
    ⟨rationalDualGrid_zero _ _ _ _, rationalDualGrid_zero _ _ _ _⟩
  have hBatch := solver.batchStepBound_le I.penaltyGrid I.programAt (fun _ hg => h.program_sizes hγ hg)
  have h0 := h.solver_step_bound solver hγ hzero
  have h := Nat.add_le_add (hBatch.trans (Nat.mul_le_mul_right _ h.grid_card)) h0
  simpa only [gridSolverStepCap, Nat.add_mul, Nat.one_mul] using h

/-- Size bound for the exact rational reply, deduced from label steps of the actual solver. -/
theorem GridMeshBound.reply_height_bound {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (solver : KhachiyanBinarySolver)
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) {g : ℚ × ℚ} (hg : g ∈ I.penaltyGrid) :
    BernsteinRatHeight (solver.solve (I.programAt g)) (I.gridReplyHeightCap solver S) := by
  obtain ⟨hF, hB, _⟩ := I.programAt_correct solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1 g hg
  apply (solver.rational_height_le _ hF hB).mono
  unfold gridReplyHeightCap
  exact Nat.add_le_add (h.input_tape_length hγ hg)
    (Nat.mul_le_mul_right _ (h.solver_step_bound solver hγ hg))

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
