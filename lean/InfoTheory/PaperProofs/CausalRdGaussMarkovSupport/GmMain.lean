import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.GmConverse

/-!
# Theorem 3: the non-asymptotic converse for a general innovation variance, operational form
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Ξ]

/-- Squared-error distortion. -/
def sqDist (x y : ℝ) : ℝ := (x - y) ^ 2

/-- `R_trunc(D) = ½ log₂(a² + 1/v_max(D/σ²))`, bits per sample. -/
noncomputable def Rtrunc (a s2 D : ℝ) : ℝ := log (a ^ 2 + 1 / TG.vmax (D / s2)) / 2 / log 2

/-- `R_na(D) = ½ log₂(a² + σ²/D)`, bits per sample. -/
noncomputable def Rna (a s2 D : ℝ) : ℝ := log (a ^ 2 + s2 / D) / 2 / log 2

theorem Rna_lt_Rtrunc (a : ℝ) {s2 D : ℝ} (hD : 0 < D) (h : D < s2) : Rna a s2 D < Rtrunc a s2 D := by
  have hs : 0 < s2 := hD.trans h
  have hq : 0 < D / s2 := div_pos hD hs
  have h1 := TG.vmax_lt hq ((div_lt_one hs).2 h)
  have h2 := TG.vmax_pos (D / s2)
  have h3 : s2 / D < 1 / TG.vmax (D / s2) := by
    have : s2 / D = 1 / (D / s2) := by rw [one_div_div]
    rw [this]; exact one_div_lt_one_div_of_lt h2 h1
  unfold Rna Rtrunc
  have h4 : 0 < s2 / D := div_pos hs hD
  have h5 : log (a ^ 2 + s2 / D) < log (a ^ 2 + 1 / TG.vmax (D / s2)) :=
    log_lt_log (by positivity) (by linarith)
  have := log_pos one_lt_two
  gcongr

theorem Rtrunc_eq_Rna (a : ℝ) {s2 D : ℝ} (hs : 0 < s2) (h : s2 ≤ D) : Rtrunc a s2 D = Rna a s2 D := by
  unfold Rtrunc Rna
  rw [TG.vmax_eq ((one_le_div hs).2 h), one_div_div]

/-- The coder outputs satisfy the causality condition of the converse. -/
lemma gm_coder_indep {a s2 : ℝ} {X : ℕ → Ω → ℝ} (hX : IsGaussMarkov μ a s2 X)
    (f : RandCausalCoder ℝ ℝ Ξ) {U : Ω → Ξ} (hU : Measurable U)
    (hUX : ∀ t, IndepFun U (hist X t) μ) (t : ℕ) :
    IndepFun (fun ω => (X t ω, hist (f.out X U) (t + 1) ω)) (fun ω => X (t + 1) ω - a * X t ω) μ := by
  refine f.indep_of (indepFun_prod_of_indep (measurable_hist hX.measurable _)
    ((hX.measurable _).sub ((hX.measurable _).const_mul a)) hU (hX.indep t) ?_)
  have hm : Measurable (fun x : Fin (t + 2) → ℝ =>
      ((fun i : Fin (t + 1) => x i.castSucc), x (Fin.last _) - a * x (Fin.last t).castSucc)) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_pi_apply _) ?_
    fun_prop
  exact (hUX (t + 2)).comp measurable_id hm

/-- **Theorem 3 (non-asymptotic converse).** Every randomized causal coder for the stationary
Gauss–Markov source with average squared error at most `D` has rate at least `R_trunc(D)`. -/
theorem gm_rtrunc_converse {a s2 : ℝ} (ha : a ^ 2 < 1) (hs : 0 < s2) {X : ℕ → Ω → ℝ}
    (hX : IsGaussMarkov μ a s2 X) (f : RandCausalCoder ℝ ℝ Ξ) {U : Ω → Ξ} (hU : Measurable U)
    (hUX : ∀ t, IndepFun U (hist X t) μ) {D : ℝ} (hD : 0 < D)
    (hd : avgDist μ sqDist X (f.out X U) ≤ ENNReal.ofReal D) :
    ENNReal.ofReal (Rtrunc a s2 D) ≤ rateBits μ (f.out X U) := by
  set σ := √s2 with hσ
  have hσ0 : 0 < σ := sqrt_pos.2 hs
  have hσ2 : σ ^ 2 = s2 := sq_sqrt hs.le
  set Y := f.out X U with hY
  have hYm : ∀ t, Measurable (Y t) := f.measurable_out hX.measurable hU
  have hYc : ∀ t, (Set.range (Y t)).Countable := f.countable_range_out X U
  set X' : ℕ → Ω → ℝ := fun t ω => σ⁻¹ * X t ω with hX'
  set Y' : ℕ → Ω → ℝ := fun t ω => σ⁻¹ * Y t ω with hY'
  have hW : ∀ t, (fun ω => X' (t + 1) ω - a * X' t ω)
      = fun ω => σ⁻¹ * (X (t + 1) ω - a * X t ω) := by
    intro t; funext ω; simp only [hX']; ring
  have scale : ∀ {Z : Ω → ℝ} {v : ℝ}, Measurable Z → 0 ≤ v → μ.map Z = gaussianReal 0 v.toNNReal →
      μ.map (fun ω => σ⁻¹ * Z ω) = gaussianReal 0 (v / s2).toNNReal := by
    intro Z v hZ hv h
    have h1 := (gaussianReal_const_mul (X := Z) (P := μ) ⟨hZ.aemeasurable, h⟩ σ⁻¹).map_eq
    rw [h1]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk]
      rw [Real.coe_toNNReal _ hv, Real.coe_toNNReal _ (div_nonneg hv hs.le), inv_pow, hσ2]
      field_simp
  have ha' : 0 < 1 - a ^ 2 := by linarith
  have hS : GM.Setup μ a X' Y' := by
    refine ⟨ha, ⟨fun t => (hX.measurable t).const_mul _, ?_, fun t => ?_, fun t => ?_⟩,
      fun t => (hYm t).const_mul _, fun t => ?_, fun t => ?_⟩
    · have := scale (hX.measurable 0) (div_nonneg hs.le ha'.le) hX.init
      rw [show s2 / (1 - a ^ 2) / s2 = 1 / (1 - a ^ 2) by field_simp] at this
      exact this
    · rw [hW]
      have := scale ((hX.measurable (t + 1)).sub ((hX.measurable t).const_mul a)) hs.le (hX.innov t)
      rwa [div_self hs.ne'] at this
    · rw [hW]
      have hm : Measurable fun x : Fin (t + 1) → ℝ => fun i => σ⁻¹ * x i :=
        measurable_pi_iff.2 fun i => (measurable_pi_apply i).const_mul _
      exact (hX.indep t).comp hm (measurable_id.const_mul σ⁻¹)
    · exact ((hYc t).image fun y => σ⁻¹ * y).mono (by rintro _ ⟨ω, rfl⟩; exact ⟨_, ⟨ω, rfl⟩, rfl⟩)
    · rw [hW]
      have hm : Measurable fun z : ℝ × (Fin (t + 1) → ℝ) => (σ⁻¹ * z.1, fun i => σ⁻¹ * z.2 i) :=
        (measurable_fst.const_mul _).prodMk (measurable_pi_iff.2 fun i =>
          ((measurable_pi_apply i).comp measurable_snd).const_mul _)
      exact (gm_coder_indep hX f hU hUX t).comp hm (measurable_id.const_mul σ⁻¹)
  have hrate : rateNats μ Y' ≤ rateNats μ Y := by
    refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    gcongr
    exact discEntropy_comp_le (measurable_hist hYm n) (countable_range_hist hYc n)
      (measurable_hist hS.measY n) (countable_range_hist hS.rangeY n) (fun v i => σ⁻¹ * v i)
      fun _ => rfl
  have hdist : avgDist μ (fun x y => (x - y) ^ 2) X' Y' ≤ ENNReal.ofReal (D / s2) := by
    have e : avgDist μ (fun x y => (x - y) ^ 2) X' Y'
        = ENNReal.ofReal (1 / s2) * avgDist μ sqDist X Y := by
      unfold avgDist
      rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
      congr 1; funext n
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [hX', hY', sqDist]
      rw [← mul_sub, mul_pow, inv_pow, hσ2]; ring
    rw [e, show D / s2 = 1 / s2 * D by ring, ENNReal.ofReal_mul (by positivity)]
    gcongr
  have key := (GM.gm_converse hS (div_pos hD hs) hdist).trans hrate
  have h2 := log_pos one_lt_two
  rw [rateBits_eq, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using h2))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul' h2.le]
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) key
  rw [GM.psi_Hmax]; unfold Rtrunc; field_simp

/-- **Theorem 3 for the causal rate-distortion function.** -/
theorem gm_causalRD_ge {a s2 : ℝ} (ha : a ^ 2 < 1) (hs : 0 < s2) {X : ℕ → Ω → ℝ}
    (hX : IsGaussMarkov μ a s2 X) {D : ℝ} (hD : 0 < D) :
    ENNReal.ofReal (Rtrunc a s2 D) ≤ causalRD μ X sqDist D := by
  refine le_iInf₂ fun f hf => ?_
  have := gm_rtrunc_converse (Ξ := Unit) ha hs hX f.toRand (U := fun _ => ()) measurable_const
    (fun t => indepFun_const_left () _) hD (by rwa [CausalCoder.toRand_out])
  rwa [CausalCoder.toRand_out] at this

/-- `R_c(D) ≥ R_na(D)`, strictly for `D < σ²`. -/
theorem gm_causalRD_ge_Rna {a s2 : ℝ} (ha : a ^ 2 < 1) (hs : 0 < s2) {X : ℕ → Ω → ℝ}
    (hX : IsGaussMarkov μ a s2 X) {D : ℝ} (hD : 0 < D) :
    ENNReal.ofReal (Rna a s2 D) ≤ causalRD μ X sqDist D := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (gm_causalRD_ge ha hs hX hD)
  rcases lt_or_ge D s2 with h | h
  · exact (Rna_lt_Rtrunc a hD h).le
  · exact (Rtrunc_eq_Rna a hs h).ge

end InfoTheory.PaperProofs.CausalRdGaussMarkov
