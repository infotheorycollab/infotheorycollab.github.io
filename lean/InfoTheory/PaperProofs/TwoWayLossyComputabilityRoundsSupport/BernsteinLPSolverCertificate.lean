import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPExact
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSerialization

/-! # Exact binary-solver output for the Bernstein envelope LP -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory

/-- The same cited binary LP machine that satisfies the bound on an encoded program returns
the actual optimum of the analytic Bernstein LP. The returned rational number obeys the
printed sandwich. -/
theorem theorem4_rational_bernstein_solver {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1))
    (P : ProbDist (Fin k × Fin l)) (d₁ : Fin k → Fin k → ℝ) (d₂ : Fin l → Fin l → ℝ)
    {Dmax₁ Dmax₂ : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax₁)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax₂)
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    {M0 ε : ℚ} (hM0 : log2 ((k : ℝ) * (l : ℝ)) ≤ (M0 : ℝ))
    (p : BernsteinLPParams k l (A0Const (Fin k) (Fin l) Dmax₁ Dmax₂ lam) (M0 : ℝ) (ε : ℝ))
    (Fbar : BernsteinSimplexNumerators k l p.N → ℚ)
    (hFbar : ∀ m : BernsteinSimplexNumerators k l p.N,
      letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
      let z := fun i => (bernsteinSimplexPoint m i : ℝ)
      let hz := simplexGrid_subset (bernsteinSimplexPoint_mem p.hN1 m)
      let a := probDistOfAffine hk (splitA z) hz.1
      let b := probDistOfAffine hl (splitB z) hz.2
      terminalReward P d₁ d₂ lam a b ≤ (Fbar m : ℝ) ∧
        (Fbar m : ℝ) ≤ terminalReward P d₁ d₂ lam a b + (ε : ℝ) / 16)
    {inputBits : ℕ}
    (hM : BernsteinRatHeight M0 inputBits) (hε : BernsteinRatHeight ε inputBits)
    (hF : ∀ m, BernsteinRatHeight (Fbar m) inputBits)
    (solver : KhachiyanBinarySolver) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    let matrix := mkRationalBernsteinLP k l p.n p.N p.J p.hn2 M0 ε Fbar
    let program := matrix.toEncoded
    let G0 := sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform
    let L := solver.solve program
    (L : ℝ) = matrix.value ∧
      G0 ≤ (L : ℝ) ∧ (L : ℝ) ≤ G0 + (5 / 8 : ℝ) * (ε : ℝ) ∧ (L : ℝ) < G0 + (ε : ℝ) ∧
      Nonempty (Turing.TM2OutputsInTime solver.machine.tm
        (program.encode.map solver.machine.inputAlphabet.symm)
        (some ((encodeRational L).map solver.machine.outputAlphabet.symm))
        (solver.prefactor * (program.numVariables + program.numConstraints +
          program.maxBitLength + 1) ^ solver.degree)) ∧
      (∃ c, program.feasible c) ∧ program.objectiveBoundedBelow := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let matrix := mkRationalBernsteinLP k l p.n p.N p.J p.hn2 M0 ε Fbar
  let F := bernsteinRealEnclosure Fbar
  have hFconvert (m) : (Fbar m : ℝ) = F (fun i => (bernsteinSimplexPoint m i : ℝ)) :=
    (bernsteinRealEnclosure_at_grid p.hN1 Fbar m).symm
  obtain ⟨hFeasible, hlo, hhi, hlt, _⟩ :=
    theorem4_rational_bernstein_lp hk hl hd P d₁ d₂ hd₁ hd₂ hd₁_diag hd₂_diag
      hlam hM0 p Fbar hFbar (Classical.choice khachiyanLPInput_nonempty) hM hε hF
  have hBdd : BddBelow {v : ℝ | ∃ c, matrix.Feasible c ∧ v = ∑ j, (matrix.objective j : ℝ) * c j} := by
    refine ⟨-((M0 : ℝ) + 1), ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hbox := ((rationalBernsteinLP_feasible_iff p Fbar F hFconvert c).mp hc).1
    rw [rationalBernsteinLP_objective]
    exact (abs_le.mp (tensorBernsteinPoly_abs_le (fun _ => p.n) hbox
      (affineSet_subset_unitCube (uniformAffine_mem hk hl)))).1
  have hFeasibleEncoded : ∃ c, matrix.toEncoded.feasible c := by
    obtain ⟨c, hc⟩ := hFeasible
    refine ⟨fun j => c (finFunctionFinEquiv.symm j), ?_⟩
    rw [matrix.toEncoded_feasible_iff]
    simpa only [Equiv.symm_apply_apply] using hc
  have hBddEncoded : matrix.toEncoded.objectiveBoundedBelow := by
    unfold EncodedRationalLP.objectiveBoundedBelow
    rwa [matrix.encodedObjectiveSet_eq]
  have hValue := matrix.solve_value solver hFeasible hBdd
  exact ⟨hValue, hValue.symm ▸ hlo, hValue.symm ▸ hhi, hValue.symm ▸ hlt,
    ⟨solver.outputsInTime matrix.toEncoded hFeasibleEncoded hBddEncoded⟩, hFeasibleEncoded, hBddEncoded⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
