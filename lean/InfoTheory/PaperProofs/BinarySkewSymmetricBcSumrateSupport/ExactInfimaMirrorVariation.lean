import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaChords

/-! # Stability of the uniform mirror objective under a uniform auxiliary error -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open scoped BigOperators

private theorem concaveEnv_le_of_pointwise_add {ι : Type*} [Fintype ι]
    (f g : ProbDist ι → ℝ) (e : ℝ) (hg : BddAbove (Set.range g)) (hfg : ∀ p, f p ≤ g p + e)
    (p : ProbDist ι) : concaveEnv f p ≤ concaveEnv g p + e := by
  refine csSup_le (concaveEnv_set_nonempty f p) ?_
  rintro v ⟨r, w, q, hw₀, hw₁, hmean, rfl⟩
  calc
    (∑ j, w j * f (q j)) ≤ ∑ j, w j * (g (q j) + e) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg (q j)) (hw₀ j)
    _ = (∑ j, w j * g (q j)) + e := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul]
    _ ≤ concaveEnv g p + e :=
      add_le_add (convexComb_le_concaveEnv hg p w q hw₀ hw₁ hmean) le_rfl

/-- At the uniform input, the mirror four-node objective changes by at most
five times a uniform change in the single auxiliary information curve. -/
theorem funcFGKlam_uniform_mirror_le_of_auxiliary_distance
    (IY IZ : ProbDist (BoolVec 1) → ℝ) (lam : ℝ) (ν μ : BlackwellMeasure 1)
    (hLam₀ : 0 ≤ lam) (hLam₁ : lam ≤ 1)
    (hZ : ∀ p, IZ p = IY (p.map (tauBoolVecEquiv 1).symm))
    (hYabove : BddAbove (Set.range IY)) (hYbelow : BddBelow (Set.range IY))
    (δ : ℝ) (hδ : 0 ≤ δ) (hDist : ∀ p, |blackwellMI ν p - blackwellMI μ p| ≤ δ) :
    funcFGKlam IY IZ lam ν (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform ≤
      funcFGKlam IY IZ lam μ (μ.reindex (tauBoolVecEquiv 1)) ProbDist.uniform + 5 * δ := by
  let c := (1 - lam) / 2
  let d := (1 + lam) / 2
  let S := fun η q => blackwellMI η q - IY q
  let E := fun η q => c * (IY q - blackwellMI η q) + concaveEnv (S η) q
  let B := fun η q => c * blackwellMI (η.reindex (tauBoolVecEquiv 1)) q - d * blackwellMI η q
  have hc : 0 ≤ c := by dsimp only [c]; linarith
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  have hC : c ≤ 1 / 2 := by dsimp only [c]; linarith
  have hSum : c + d = 1 := by dsimp only [c, d]; ring
  have hSbounded : BddAbove (Set.range (S μ)) := bddAbove_sub_of_bdd (blackwellMI_bddAbove μ) hYbelow
  have hSle (t : ProbDist (BoolVec 1)) : S ν t ≤ S μ t + δ := by
    dsimp only [S]
    linarith only [(abs_le.mp (hDist t)).2]
  have hSenv (t : ProbDist (BoolVec 1)) : concaveEnv (S ν) t ≤ concaveEnv (S μ) t + δ :=
    concaveEnv_le_of_pointwise_add _ _ δ hSbounded hSle t
  have hEbounded : BddAbove (Set.range (E μ)) := by
    obtain ⟨U, hU⟩ := hYabove
    obtain ⟨V, hV⟩ := concaveEnv_bddAbove hSbounded
    refine ⟨c * U + V, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact add_le_add (mul_le_mul_of_nonneg_left ((sub_le_self _ (blackwellMI_nonneg μ q)).trans (hU ⟨q, rfl⟩)) hc)
      (hV ⟨q, rfl⟩)
  have hEle (t : ProbDist (BoolVec 1)) : E ν t ≤ E μ t + (c * δ + δ) := by
    have h := mul_le_mul_of_nonneg_left ((abs_le.mp (hDist t)).1) hc
    dsimp only [E]
    linarith only [h, hSenv t]
  have hBbounded : BddAbove (Set.range (B μ)) := by
    obtain ⟨U, hU⟩ := blackwellMI_bddAbove (μ.reindex (tauBoolVecEquiv 1))
    refine ⟨c * U, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (sub_le_self _ (mul_nonneg hd (blackwellMI_nonneg μ q))).trans
      (mul_le_mul_of_nonneg_left (hU ⟨q, rfl⟩) hc)
  have hBle (t : ProbDist (BoolVec 1)) : B ν t ≤ B μ t + δ := by
    have hLeft := mul_le_mul_of_nonneg_left ((abs_le.mp (hDist (t.map (tauBoolVecEquiv 1).symm))).2) hc
    have hRight := mul_le_mul_of_nonneg_left ((abs_le.mp (hDist t)).1) hd
    have hDelta : c * δ + d * δ = δ := by rw [← add_mul, hSum, one_mul]
    dsimp only [B]
    rw [blackwellMI_reindex, blackwellMI_reindex]
    linarith only [hLeft, hRight, hDelta]
  have hE := concaveEnv_le_of_pointwise_add _ _ _ hEbounded hEle ProbDist.uniform
  have hB := concaveEnv_le_of_pointwise_add _ _ _ hBbounded hBle ProbDist.uniform
  rw [funcFGKlam_uniform_mirror_legs IY IZ lam ν hZ, funcFGKlam_uniform_mirror_legs IY IZ lam μ hZ]
  change (1 + lam) * IY ProbDist.uniform + 2 * concaveEnv (E ν) ProbDist.uniform +
    2 * concaveEnv (B ν) ProbDist.uniform ≤ (1 + lam) * IY ProbDist.uniform +
      2 * concaveEnv (E μ) ProbDist.uniform + 2 * concaveEnv (B μ) ProbDist.uniform + 5 * δ
  have hCδ := mul_le_mul_of_nonneg_right hC hδ
  linarith only [hE, hB, hCδ]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let axioms ← Lean.collectAxioms ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.funcFGKlam_uniform_mirror_le_of_auxiliary_distance
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "The mirror variation theorem depends on disallowed axioms: {extra}"
