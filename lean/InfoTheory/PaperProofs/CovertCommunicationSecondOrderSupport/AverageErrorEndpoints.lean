import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageKLOperational

/-! The zero-divergence and full TV-threshold clauses of the
average-error theorem. -/

open InfoTheory InfoTheory.Bridge Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Y]

/-- The KL maximum is uniformly bounded at zero Bob divergence. -/
theorem average_kl_zero_divergence (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : AbsCont (dmcRow B true) (dmcRow B false))
    (hD : klNats (dmcRow B true) (dmcRow B false) = 0)
    (n : ℕ) {ε : ℝ} (hε : ε < 1) (δ : ℝ) :
    averageCovertMax B W n ε (averageKLCover W n δ) ≤ (1-ε)⁻¹ := by
  have hd := (mul_eq_zero.mp hD).resolve_left (Real.log_pos (by norm_num)).ne'
  have he := (klDivergence_eq_zero_iff _ _ hB).mp hd
  exact averageCovertMax_of_equal_rows B W (fun y => congrArg (fun P : ProbDist Y => P.pmf y) he)
    n hε (averageKLCover W n δ)

/-- The TV linear-rate clause holds at every budget above the printed
threshold, including budgets at least one. -/
theorem average_error_tv_above_threshold (B : DMC Bool Y) (W : DMC Bool Z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ : 1-ε < δ) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, c*n ≤ Real.log
      (averageCovertMax B W n ε (fun R => finiteTV R (innocentWardenLaw W n) ≤ δ)) := by
  classical
  have hB : ∃ y, B.trans true y ≠ B.trans false y := by
    by_contra! h
    rw [klNats_eq_sum] at hD
    have hz (y : Y) : (if (dmcRow B true).pmf y ≤ 0 then 0 else
        (dmcRow B true).pmf y *
          Real.log ((dmcRow B true).pmf y / (dmcRow B false).pmf y)) = 0 := by
      change (if B.trans true y ≤ 0 then 0 else
        B.trans true y * Real.log (B.trans true y / B.trans false y)) = 0
      rw [h y]
      split_ifs with hzero
      · rfl
      · simp [div_self (ne_of_gt (lt_of_not_ge hzero))]
    simp_rw [hz, Finset.sum_const_zero] at hD
    exact (lt_irrefl 0) hD
  let δ' := (1-ε+min δ 1)/2
  have hmin : 1-ε < min δ 1 := lt_min hδ (by linarith)
  have hδ'₀ : 0 < δ' := by dsimp [δ']; linarith
  have hδ' : 1-ε < δ' := by dsimp [δ']; linarith
  have hδ'₁ : δ' < 1 := by dsimp [δ']; linarith [min_le_right δ 1]
  have hδle : δ' ≤ δ := by dsimp [δ']; linarith [min_le_left δ 1]
  obtain ⟨c,hc,N,hN⟩ :=
    averageErrorTV_max_linearRate_of_distinct_rows B W hB hε₀ hε₁ hδ' hδ'₁
  refine ⟨c,hc,N,fun n hn => (hN n hn).trans ?_⟩
  let C₁ := fun R => finiteTV R (innocentWardenLaw W n) ≤ δ'
  let C₂ := fun R => finiteTV R (innocentWardenLaw W n) ≤ δ
  have hmem : (1 : ℝ) ∈ averageCovertSizes B W n ε C₁ := by
    refine ⟨1,1,fun _ _ _ => false,fun _ _ => 0,by omega,by omega,by norm_num,?_,?_⟩
    · simpa [dmcAvgError, Subsingleton.elim (α := Fin 1)] using hε₀.le
    · have he : keyedWardenLaw W (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin n) => false) =
          innocentWardenLaw W n := by
        funext z
        simp [keyedWardenLaw,keylessWardenLaw,innocentWardenLaw]
      simpa [C₁,he,finiteTV] using hδ'₀.le
  have hSub : averageCovertSizes B W n ε C₁ ⊆ averageCovertSizes B W n ε C₂ := by
    rintro x ⟨m,K,enc,dec,hm,hK,hx,herr,hcov⟩
    exact ⟨m,K,enc,dec,hm,hK,hx,herr,hcov.trans hδle⟩
  have hle := csSup_le_csSup (averageCovertSizes_bddAbove B W n hε₁ C₂) ⟨1,hmem⟩ hSub
  have hone := le_csSup (averageCovertSizes_bddAbove B W n hε₁ C₁) hmem
  exact Real.log_le_log (zero_lt_one.trans_le hone) hle

open Lean in
run_cmd do
  for result in #[``average_kl_zero_divergence, ``average_error_tv_above_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
