import InfoTheory.External.ProbabilityApproximation.ChenShao.UniformBerryEsseen
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Model
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.NormalCdf

/-! # Normal approximation for a sum of functions of independent channel uses -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma integral_block_eval {n : ℕ} (i : Fin n) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω i) ∂blockLaw μH n = ∫ o, f o ∂useLaw μH := by
  have h := (measurePreserving_eval (fun _ : Fin n => useLaw μH) i).map_eq
  have h2 := integral_map (μ := blockLaw μH n) (φ := Function.eval i)
    (measurable_pi_apply (X := fun _ : Fin n => ℝ × ℝ) i).aemeasurable (f := f)
    hf.aestronglyMeasurable
  rw [blockLaw] at h2 ⊢
  rw [h] at h2
  exact h2.symm

lemma integrable_block_eval {n : ℕ} (i : Fin n) {f : ℝ × ℝ → ℝ} (hf : Integrable f (useLaw μH)) :
    Integrable (fun ω => f (ω i)) (blockLaw μH n) :=
  (measurePreserving_eval (fun _ : Fin n => useLaw μH) i).integrable_comp_of_integrable hf

/-- Berry--Esseen for `∑ i, X i (ω i)` over independent channel uses, with arbitrary summands. -/
theorem sum_berryEsseen {n : ℕ} {X : Fin n → ℝ × ℝ → ℝ} (hX : ∀ i, Measurable (X i))
    (h3 : ∀ i, Integrable (fun o => |X i o| ^ 3) (useLaw μH)) {m v t : Fin n → ℝ}
    (hm : ∀ i, m i = ∫ o, X i o ∂useLaw μH) (hv : ∀ i, v i = Var[X i; useLaw μH])
    (ht : ∀ i, ∫ o, |X i o - m i| ^ 3 ∂useLaw μH ≤ t i)
    {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ^ 2 = ∑ i, v i) (a : ℝ) :
    |(blockLaw μH n).real {ω | ∑ i, X i (ω i) ≤ a} - Phi ((a - ∑ i, m i) / σ)| ≤
      30 * (∑ i, t i) / σ ^ 3 := by
  have hLp3 (i) : MemLp (X i) 3 (useLaw μH) := by
    rw [← integrable_norm_rpow_iff (hX i).aestronglyMeasurable (by norm_num) (by norm_num)]
    simpa using h3 i
  have hLp2 (i) : MemLp (X i) 2 (useLaw μH) := (hLp3 i).mono_exponent (by norm_num)
  have hint (i) : Integrable (X i) (useLaw μH) := (hLp2 i).integrable (by norm_num)
  let Y : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω => (X i (ω i) - m i) / σ
  have hYm (i) : Measurable (Y i) := by
    have := (hX i).comp (measurable_pi_apply (X := fun _ : Fin n => ℝ × ℝ) i)
    exact (this.sub_const _).div_const _
  have hmp (i : Fin n) := measurePreserving_eval (fun _ : Fin n => useLaw μH) i
  have hY2 (i) : MemLp (Y i) 2 (blockLaw μH n) := by
    have h1 : MemLp (fun o => (X i o - m i) / σ) 2 (useLaw μH) := by
      simp only [div_eq_mul_inv]
      exact ((hLp2 i).sub (memLp_const (m i))).mul_const σ⁻¹
    exact h1.comp_measurePreserving (hmp i)
  have hind : iIndepFun Y (blockLaw μH n) :=
    iIndepFun_pi (μ := fun _ : Fin n => useLaw μH) (X := fun i o => (X i o - m i) / σ)
      fun i => (((hX i).sub_const _).div_const _).aemeasurable
  have hmean (i) : ∫ ω, Y i ω ∂blockLaw μH n = 0 := by
    rw [integral_block_eval i (f := fun o => (X i o - m i) / σ) (((hX i).sub_const _).div_const _),
      integral_div, integral_sub (hint i) (integrable_const _), ← hm i]
    simp
  have hvar : ∑ i, Var[Y i; blockLaw μH n] = 1 := by
    have h1 (i) : Var[Y i; blockLaw μH n] = v i / σ ^ 2 := by
      have e1 : Var[Y i; blockLaw μH n] = Var[fun o => (X i o - m i) / σ; useLaw μH] := by
        have := (hmp i).variance_fun_comp (f := fun o => (X i o - m i) / σ)
          (((hX i).sub_const _).div_const _).aemeasurable
        exact this
      rw [e1, hv i]
      have e2 : (fun o => (X i o - m i) / σ) = fun o => σ⁻¹ * (X i o - m i) := by
        ext o; rw [div_eq_inv_mul]
      rw [e2, variance_const_mul, variance_sub_const (hX i).aestronglyMeasurable]
      field_simp
    simp_rw [h1, ← Finset.sum_div, ← hσ2]
    exact div_self (by positivity)
  have hcube (i) : ∀ o, |(X i o - m i) / σ| ^ 3 = |X i o - m i| ^ 3 / σ ^ 3 := fun o => by
    rw [abs_div, abs_of_pos hσ, div_pow]
  have hi3 (i) : Integrable (fun o => |X i o - m i| ^ 3) (useLaw μH) := by
    have h1 : MemLp (fun o => X i o - m i) 3 (useLaw μH) := (hLp3 i).sub (memLp_const _)
    have := h1.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  have hY3 (i) : Integrable (fun ω => |Y i ω| ^ 3) (blockLaw μH n) := by
    refine integrable_block_eval i (f := fun o => |(X i o - m i) / σ| ^ 3) ?_
    simp_rw [hcube i]
    exact (hi3 i).div_const _
  have hBE := uniformBerryEsseen_thirdMoment hY2 hYm hind hmean hvar hY3 ((a - ∑ i, m i) / σ)
  have hsum3 : thirdMomentSum (X := Y) (blockLaw μH n) ≤ (∑ i, t i) / σ ^ 3 := by
    rw [thirdMomentSum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_block_eval i (f := fun o => |(X i o - m i) / σ| ^ 3) (by
      have := hX i
      fun_prop)]
    simp_rw [hcube i]
    rw [integral_div]
    gcongr
    exact ht i
  have hset : (cdf ((blockLaw μH n).map fun ω => ∑ i, Y i ω)) ((a - ∑ i, m i) / σ) =
      (blockLaw μH n).real {ω | ∑ i, X i (ω i) ≤ a} := by
    have hms : Measurable fun ω => ∑ i, Y i ω := Finset.measurable_fun_sum _ fun i _ => hYm i
    have : IsProbabilityMeasure ((blockLaw μH n).map fun ω => ∑ i, Y i ω) :=
      (Measure.isProbabilityMeasure_map_iff hms.aemeasurable).2 inferInstance
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hms measurableSet_Iic, measureReal_def]
    congr 2
    ext ω
    simp only [mem_preimage, mem_Iic, Y]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, div_le_div_iff_of_pos_right hσ,
      sub_le_sub_iff_right]
    rfl
  rw [hset] at hBE
  refine hBE.trans ?_
  rw [thirdMomentBerryEsseenConstant, mul_div_assoc]
  gcongr

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
