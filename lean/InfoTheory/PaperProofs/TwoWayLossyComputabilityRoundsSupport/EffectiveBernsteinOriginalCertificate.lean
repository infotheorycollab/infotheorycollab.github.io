import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalMachine
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPComputedCertificate

/-! # Exact binary result and analytic envelope guarantee from the original source -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open InfoTheory Turing
open BernsteinFieldBank.Prefix (sourceWidth_formula)
open scoped BigOperators

private theorem original_input_width (I : RationalTwoWayInput) :
    I.binaryEncoding.length ≤ initialWidth I.k I.l I.binaryEncoding.length := by
  unfold initialWidth
  rw [sourceWidth_formula]
  omega

private theorem originalMesh_eq (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (hD : 0 ≤ I.D) (hε : 0 < I.tolerance) (hε₁ : I.tolerance ≤ 1)
    (hx : ∀ x y, 0 ≤ I.d₁ x y) (hy : ∀ x y, 0 ≤ I.d₂ x y) :
    originalBernsteinMesh I hk hl =
      rationalBernsteinMeshes I.k I.l (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance := by
  have prod : 1 < I.k * I.l := by
    by_cases h : 2 ≤ I.k
    · exact (show 1 < I.k * 1 by omega).trans_le (Nat.mul_le_mul_left I.k hl)
    · have hx1 : I.k = 1 := by omega
      rw [hx1, Nat.one_mul]
      omega
  have M : (1 : ℚ) ≤ (Nat.clog 2 (I.k * I.l) : ℚ) := by
    exact_mod_cast (Nat.clog_pos (by decide : 1 < 2) prod : 1 ≤ Nat.clog 2 (I.k * I.l))
  have sl : 0 ≤ SourceSlopeLP.slope I hk hl := by
    unfold SourceSlopeLP.slope rationalBernsteinSlope
    refine add_nonneg (add_nonneg (zero_le_one.trans M) (mul_nonneg hD.1 ?_)) (mul_nonneg hD.2 ?_)
    · exact (hx ⟨0, hk⟩ ⟨0, hk⟩).trans (le_rationalBernsteinDistortionMax hk I.d₁ _ _)
    · exact (hy ⟨0, hl⟩ ⟨0, hl⟩).trans (le_rationalBernsteinDistortionMax hl I.d₂ _ _)
  exact straightLineBernsteinMeshes_eq hk hl hd sl M hε hε₁

/-- The exact original-input run returns the one-sided envelope estimate, with
its solver request size measured in the same source parameters as the paper. -/
theorem original_machine_certificate {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (_hk : I.k = k) (_hl : I.l = l)
      (hki : 0 < I.k) (hli : 0 < I.l) (hD : 0 ≤ I.D) (hε : 0 < I.tolerance) (hε₁ : I.tolerance ≤ 1)
      (hp : ∀ i, 0 ≤ I.p i) (hp₁ : ∑ i, I.p i = 1)
      (hx : ∀ x y, 0 ≤ I.d₁ x y) (hy : ∀ x y, 0 ≤ I.d₂ x y)
      (hdiagx : ∀ x, I.d₁ x x = 0) (hdiagy : ∀ y, I.d₂ y y = 0),
    letI : Nonempty (Fin I.k) := ⟨⟨0, hki⟩⟩
    letI : Nonempty (Fin I.l) := ⟨⟨0, hli⟩⟩
    let ix : Fin I.k := ⟨0, hki⟩
    let iy : Fin I.l := ⟨0, hli⟩
    let G := sconc (terminalReward (probDistOfRationals I.p hp hp₁)
      (fun x y => (I.d₁ x y : ℝ)) (fun x y => (I.d₂ x y : ℝ))
      ((I.D.1 : ℝ), (I.D.2 : ℝ))) ProbDist.uniform ProbDist.uniform
    let A := A0Const (Fin I.k) (Fin I.l) (rationalBernsteinDistortionMax hki I.d₁ : ℝ)
      (rationalBernsteinDistortionMax hli I.d₂ : ℝ) ((I.D.1 : ℝ), (I.D.2 : ℝ))
    let S := Nat.ceil (C * ((A + 9) / (I.tolerance : ℝ)) ^ 43)
    let B := I.binaryEncoding.length
    let dim := (I.k - 1) + (I.l - 1)
    let V := S ^ dim
    let R := 2 * V + V * (1 + 2 * V)
    let W := 4 * bernsteinLPHeightPolynomial dim
      (I.k + I.l + 3 * S + 2 + bernsteinComputedInputHeight I.k I.l S B) + 7
    let r := originalBernsteinMesh I hki hli
    ∃ hn : 2 ≤ r.n,
      let lp := (originalMatrix I hki hli hn).toEncoded
      let L := solver.solve lp
      (∃ c, lp.feasible c) ∧ (L : ℝ) = (originalMatrix I hki hli hn).value ∧
      G ≤ (L : ℝ) ∧ (L : ℝ) ≤ G + (5 / 8 : ℝ) * (I.tolerance : ℝ) ∧ (L : ℝ) < G + (I.tolerance : ℝ) ∧
      lp.numVariables ≤ V ∧ lp.numConstraints ≤ R ∧ lp.maxBitLength ≤ W ∧
      r.n + 1 ≤ S ∧ r.N + 1 ≤ S ∧ 2 * r.J + 1 ≤ S ∧
      Nonempty (TM2OutputsInTime (originalMachine solver I.k I.l ix iy) I.binaryEncoding
        (some ((encodeRational L).map solver.machine.outputAlphabet.symm)) (originalRunTime solver I hki hli ix iy hn)) := by
  obtain ⟨C, hC, cert⟩ := theorem4_computed_rational_bernstein_lp hk hl hd
  refine ⟨C, hC, ?_⟩
  intro solver I hki hli hk' hl' hD hε hε₁ hp hp₁ hx hy hdiagx hdiagy
  subst k
  subst l
  letI : Nonempty (Fin I.k) := ⟨⟨0, hk'⟩⟩
  letI : Nonempty (Fin I.l) := ⟨⟨0, hl'⟩⟩
  obtain ⟨hpW, hxW, hyW, hD₁W, hD₂W, hεW⟩ := I.binaryInput_heights
  have data := cert I.p hp hp₁ I.d₁ I.d₂ hx hy hdiagx hdiagy I.D hD I.tolerance hε hε₁
    I.binaryEncoding.length hpW hxW hyW hD₁W hD₂W hεW solver
  obtain ⟨value, lower, upper, strict, vars, rows, bits, _, _, feasible, bounded, degree, grid, directions⟩ := data
  let A := SourceSlopeLP.slope I hk' hl'
  let M : ℚ := Nat.clog 2 (I.k * I.l)
  let straight := originalBernsteinMesh I hk' hl'
  let canonical := rationalBernsteinMeshes I.k I.l A M I.tolerance
  have eq : straight = canonical := originalMesh_eq I hk' hl' hd hD hε hε₁ hx hy
  have hn' : 2 ≤ canonical.n := rationalBernsteinMeshes_degree _ _ _ _ _
  have hn : 2 ≤ straight.n := (congrArg RationalBernsteinMeshes.n eq).symm ▸ hn'
  have hnGrid : 0 < straight.N := by
    rw [congrArg RationalBernsteinMeshes.N eq]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have ⟨same, sameValue⟩ := bernsteinComputedMatrix_congr hn hn' (congrArg RationalBernsteinMeshes.n eq)
    (congrArg RationalBernsteinMeshes.N eq) (congrArg RationalBernsteinMeshes.J eq) M I.tolerance I.p I.d₁ I.d₂ I.D
  change originalBernsteinMesh I hk' hl' = canonical at eq
  change (originalMatrix I hk' hl' hn).toEncoded = _ at same
  change (originalMatrix I hk' hl' hn).value = _ at sameValue
  have feasibleOriginal : ∃ c, (originalMatrix I hk' hl' hn).toEncoded.feasible c := same.symm ▸ feasible
  have boundedOriginal : (originalMatrix I hk' hl' hn).toEncoded.objectiveBoundedBelow := same.symm ▸ bounded
  refine ⟨hn, feasibleOriginal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same, sameValue]
    exact value
  · rw [same]
    exact lower
  · rw [same]
    exact upper
  · rw [same]
    exact strict
  · change (originalMatrix I hk' hl' hn).toEncoded.numVariables ≤ _
    rw [same]
    exact vars
  · change (originalMatrix I hk' hl' hn).toEncoded.numConstraints ≤ _
    rw [same]
    exact rows
  · rw [same]
    exact bits
  · rw [eq]
    exact degree
  · rw [eq]
    exact grid
  · rw [eq]
    exact directions
  · exact ⟨originalMachineInTime solver I hk' hl' ⟨0, hk'⟩ ⟨0, hl'⟩ hn hnGrid hD hε hp hp₁
      (fun z => (hpW z).mono (original_input_width I)) (hεW.mono (original_input_width I)) feasibleOriginal boundedOriginal⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
