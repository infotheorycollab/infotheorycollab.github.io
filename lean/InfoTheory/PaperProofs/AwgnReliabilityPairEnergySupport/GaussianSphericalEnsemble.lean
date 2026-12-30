import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs
import Mathlib.Probability.Independence.Basic

/-! Pair energy of independent spherical codewords. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- The classical one-dimensional marginal of uniform spherical measure.
The normalized Beta-integral formula is expressed through its exponential
moments, which suffices for random spherical coding. -/
structure UniformSphereMarginal (n : ℕ) where
  law : Measure (Fin n → ℝ)
  probability : IsProbabilityMeasure law
  unit : ∀ᵐ u ∂law, OnUnitSphere u
  moment : ∀ (u : Fin n → ℝ), OnUnitSphere u → ∀ β : ℝ,
    (∫ v, Real.exp (-β * (1 - innerProd u v)) ∂law) = sphereExpTilt n β

set_option maxHeartbeats 700000 in
/-- The ensemble upper bound follows from the classical one-coordinate
marginal of the unit sphere and independence of the codewords. -/
theorem random_code_pair_energy_le_of_marginal {n M : ℕ} {P : ℝ}
    (hP : 0 ≤ P) (hM : 2 ≤ M) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hUnit : ∀ᵐ u ∂μ, OnUnitSphere u)
    (hMarginal : ∀ u : Fin n → ℝ, OnUnitSphere u →
      (∫ v, Real.exp (-((n : ℝ) * P / 4) * (1 - innerProd u v)) ∂μ) =
        sphereExpTilt n ((n : ℝ) * P / 4)) :
    Smin n M P ≤ ((M : ℝ) - 1) * sphereExpTilt n ((n : ℝ) * P / 4) := by
  let ν := Measure.pi (fun _ : Fin M => μ)
  let r := Real.sqrt ((n : ℝ) * P)
  let scale (u : Fin n → ℝ) : Fin n → ℝ := fun k => r * u k
  let g (a : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
    Real.exp (-sqDist (scale a.1) (scale a.2) / 8)
  have hg : Continuous g := by
    unfold g sqDist scale
    fun_prop
  have hBound (a : (Fin n → ℝ) × (Fin n → ℝ)) : ‖g a‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [sqDist_nonneg (scale a.1) (scale a.2)])
  have hgInt : Integrable g (μ.prod μ) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall hBound)
  have hAll : ∀ᵐ u ∂ν, ∀ i, OnUnitSphere (u i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin M => μ) i).quasiMeasurePreserving.ae hUnit
  have hScaleNorm (u : Fin n → ℝ) (hu : OnUnitSphere u) : sqNorm (scale u) = (n : ℝ) * P := by
    have hu' : (∑ k, (u k) ^ 2) = 1 := hu
    unfold sqNorm scale
    simp only [mul_pow, ← Finset.mul_sum, hu', mul_one, r, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP)]
  have hScaleDist (u v : Fin n → ℝ) (hu : OnUnitSphere u) (hv : OnUnitSphere v) :
      sqDist (scale u) (scale v) = 2 * ((n : ℝ) * P) * (1 - innerProd u v) := by
    have hScale' : sqDist (scale u) (scale v) = ((n : ℝ) * P) * sqDist u v := by
      unfold sqDist scale
      simp_rw [← mul_sub, mul_pow, ← Finset.mul_sum, r,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP)]
    rw [hScale', sqDist_eq_expand, show sqNorm u = 1 from hu, show sqNorm v = 1 from hv]
    ring
  have hPairMean : (∫ a, g a ∂μ.prod μ) = sphereExpTilt n ((n : ℝ) * P / 4) := by
    rw [integral_prod g hgInt]
    have hInner : ∀ᵐ u ∂μ, (∫ v, g (u, v) ∂μ) = sphereExpTilt n ((n : ℝ) * P / 4) := by
      filter_upwards [hUnit] with u hu
      rw [← hMarginal u hu]
      apply integral_congr_ae
      filter_upwards [hUnit] with v hv
      dsimp [g]
      rw [hScaleDist u v hu hv]
      congr 1
      ring
    rw [integral_congr_ae hInner, integral_const, probReal_univ, one_smul]
  have hMap (i j : Fin M) (hij : i ≠ j) :
      ν.map (fun u => (u i, u j)) = μ.prod μ := by
    have hInd := (iIndepFun_pi (μ := fun _ : Fin M => μ)
      (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
    have h := hInd.map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    change ν.map (fun u => (u i, u j)) = (ν.map (fun u => u i)).prod (ν.map (fun u => u j)) at h
    rwa [(measurePreserving_eval (fun _ : Fin M => μ) i).map_eq,
      (measurePreserving_eval (fun _ : Fin M => μ) j).map_eq] at h
  have hMean (i j : Fin M) (hij : i ≠ j) :
      (∫ u, g (u i, u j) ∂ν) = sphereExpTilt n ((n : ℝ) * P / 4) := by
    have hMeas : Measurable (fun u : Fin M → Fin n → ℝ => (u i, u j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    rw [← integral_map hMeas.aemeasurable hg.aestronglyMeasurable, hMap i j hij]
    exact hPairMean
  have hInt (i j : Fin M) : Integrable (fun u => g (u i, u j)) ν :=
    Integrable.of_bound
      (hg.comp ((continuous_apply i).prodMk (continuous_apply j))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => hBound (u i, u j))
  let E (u : Fin M → Fin n → ℝ) := pairEnergy (fun i => scale (u i))
  have hE : Integrable E ν := by
    unfold E pairEnergy
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt i j).const_mul _
  have hEmean : (∫ u, E u ∂ν) = ((M : ℝ) - 1) * sphereExpTilt n ((n : ℝ) * P / 4) := by
    change (∫ u, (1 / (M : ℝ)) * ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, g (u i, u j) ∂ν) = _
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
    have hRow (i : Fin M) :
        (∫ u, ∑ j ∈ Finset.univ.erase i, g (u i, u j) ∂ν) =
          ((M : ℝ) - 1) * sphereExpTilt n ((n : ℝ) * P / 4) := by
      rw [integral_finsetSum _ (fun j _ => hInt i j)]
      rw [Finset.sum_congr rfl (fun j hj => hMean i j (Finset.mem_erase.mp hj).1.symm),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    simp_rw [hRow]
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, one_div_mul_cancel hM0, one_mul]
  have hAE : ∀ᵐ u ∂ν, Smin n M P ≤ E u := by
    filter_upwards [hAll] with u hu
    unfold Smin
    refine csInf_le ⟨0, ?_⟩ ⟨fun i => scale (u i), fun i => hScaleNorm (u i) (hu i), rfl⟩
    rintro _ ⟨x, _, rfl⟩
    unfold pairEnergy
    exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
  rw [← hEmean]
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (integrable_const (Smin n M P)) hE hAE

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
