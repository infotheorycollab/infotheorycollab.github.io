import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSerialization

/-! # Certified exact rational envelope LP calls -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators

/-- Construct the binary-encodable LP from rational data. -/
def effectiveBernsteinProgram (k l n N J : ℕ) (hn : 2 ≤ n) (M ε : ℚ)
    (rewardUpper : (Fin ((k - 1) + (l - 1)) → ℚ) → ℚ) : EncodedRationalLP :=
  (mkRationalBernsteinLP k l n N J hn M ε (rewardUpper ∘ bernsteinSimplexPoint)).toEncoded

theorem effectiveBernsteinProgram_congr {k l n n' N N' J J' : ℕ}
    (hₙ : n = n') (hₙ' : 2 ≤ n) (hₙ'' : 2 ≤ n') (hN : N = N') (hJ : J = J')
    (M ε : ℚ) (f : (Fin ((k - 1) + (l - 1)) → ℚ) → ℚ) :
    effectiveBernsteinProgram k l n N J hₙ' M ε f =
      effectiveBernsteinProgram k l n' N' J' hₙ'' M ε f := by
  subst n'
  subst N'
  subst J'
  rfl

/-- A real extension is needed only for the correctness proof. -/
private noncomputable def extendRational {d : ℕ} (f : (Fin d → ℚ) → ℚ)
    (z : Fin d → ℝ) : ℝ := by
  classical
  exact if h : ∃ x : Fin d → ℚ, (fun i => (x i : ℝ)) = z then (f (Classical.choose h) : ℝ) else 0

private theorem extendRational_cast {d : ℕ} (f : (Fin d → ℚ) → ℚ) (x : Fin d → ℚ) :
    extendRational f (fun i => (x i : ℝ)) = (f x : ℝ) := by
  classical
  have h : ∃ y : Fin d → ℚ, (fun i => (y i : ℝ)) = (fun i => (x i : ℝ)) := ⟨x, rfl⟩
  unfold extendRational
  rw [dif_pos h]
  have he : Classical.choose h = x := by
    funext i
    exact Rat.cast_injective (congrFun (Classical.choose_spec h) i)
  rw [he]

/-- The encoded solver returns the exact objective value of the verified Bernstein LP. -/
theorem effectiveBernsteinProgram_correct {k l : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hd : 1 ≤ (k - 1) + (l - 1))
    (P : ProbDist (Fin k × Fin l)) (d₁ : Fin k → Fin k → ℝ) (d₂ : Fin l → Fin l → ℝ)
    {Dmax : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax)
    (hdiag₁ : ∀ x, d₁ x x = 0) (hdiag₂ : ∀ y, d₂ y y = 0)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam) {M ε : ℚ} (hM : log2 ((k : ℝ) * (l : ℝ)) ≤ (M : ℝ))
    (p : BernsteinLPParams k l (A0Const (Fin k) (Fin l) Dmax Dmax lam) (M : ℝ) (ε : ℝ))
    (rewardUpper : (Fin ((k - 1) + (l - 1)) → ℚ) → ℚ)
    (hcert : ∀ m : BernsteinSimplexNumerators k l p.N,
      let z := fun i => (bernsteinSimplexPoint m i : ℝ)
      let hz := bernsteinSimplexPoint_mem p.hN1 m
      let a := probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1
      let b := probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2
      terminalReward P d₁ d₂ lam a b ≤ (rewardUpper (bernsteinSimplexPoint m) : ℝ) ∧
      (rewardUpper (bernsteinSimplexPoint m) : ℝ) ≤ terminalReward P d₁ d₂ lam a b + (ε : ℝ) / 16)
    (solver : KhachiyanBinarySolver) :
    let program := effectiveBernsteinProgram k l p.n p.N p.J p.hn2 M ε rewardUpper
    (∃ x, program.feasible x) ∧ program.objectiveBoundedBelow ∧
    ∃ F : (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ,
      (solver.solve program : ℝ) = bernsteinLPVal p F ∧
      (∀ z (hz : z ∈ simplexGrid k l p.N),
        let a := probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1
        let b := probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2
        terminalReward P d₁ d₂ lam a b ≤ F z ∧
        F z ≤ terminalReward P d₁ d₂ lam a b + (ε : ℝ) / 16) := by
  dsimp only
  let Fbar := rewardUpper ∘ (bernsteinSimplexPoint : BernsteinSimplexNumerators k l p.N →
    Fin ((k - 1) + (l - 1)) → ℚ)
  let F := extendRational rewardUpper
  let matrix := mkRationalBernsteinLP k l p.n p.N p.J p.hn2 M ε Fbar
  have hF (m : BernsteinSimplexNumerators k l p.N) :
      (Fbar m : ℝ) = F (fun i => (bernsteinSimplexPoint m i : ℝ)) :=
    (extendRational_cast rewardUpper (bernsteinSimplexPoint m)).symm
  have hFcert (z : Fin ((k - 1) + (l - 1)) → ℝ) (hz : z ∈ simplexGrid k l p.N) :
      let a := probDistOfAffine hk (splitA z) (simplexGrid_subset hz).1
      let b := probDistOfAffine hl (splitB z) (simplexGrid_subset hz).2
      terminalReward P d₁ d₂ lam a b ≤ F z ∧
      F z ≤ terminalReward P d₁ d₂ lam a b + (ε : ℝ) / 16 := by
    obtain ⟨m, rfl⟩ := exists_bernsteinSimplexPoint p.hN1 hz
    have h := hcert m
    dsimp only at h ⊢
    rw [← hF]
    exact h
  have hLP := theorem4_explicit_bernstein_lp hk hl hd P d₁ d₂ hd₁ hd₂ hdiag₁ hdiag₂ hlam
    hM p F hFcert (Classical.choice khachiyanLPInput_nonempty) 0
  have hfeas : ∃ c, matrix.Feasible c := by
    obtain ⟨c, hc⟩ := hLP.1
    exact ⟨c, (rationalBernsteinLP_feasible_iff p Fbar F hF c).mpr hc⟩
  have hbd : BddBelow {v : ℝ | ∃ c, matrix.Feasible c ∧ v = ∑ j, (matrix.objective j : ℝ) * c j} := by
    refine ⟨-((M : ℝ) + 1), ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hbox := ((rationalBernsteinLP_feasible_iff p Fbar F hF c).mp hc).1
    rw [rationalBernsteinLP_objective]
    exact (abs_le.mp (tensorBernsteinPoly_abs_le (fun _ => p.n) hbox
      (affineSet_subset_unitCube (uniformAffine_mem hk hl)))).1
  have hEncFeas : ∃ c, matrix.toEncoded.feasible c := by
    obtain ⟨c, hc⟩ := hfeas
    refine ⟨fun i => c (finFunctionFinEquiv.symm i), ?_⟩
    rw [matrix.toEncoded_feasible_iff]
    simpa only [Equiv.symm_apply_apply] using hc
  have hEncBd : matrix.toEncoded.objectiveBoundedBelow := by
    unfold EncodedRationalLP.objectiveBoundedBelow
    rwa [matrix.encodedObjectiveSet_eq]
  refine ⟨hEncFeas, hEncBd, F, ?_, hFcert⟩
  exact (matrix.solve_value solver hfeas hbd).trans (rationalBernsteinLP_value_eq p Fbar F hF)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
