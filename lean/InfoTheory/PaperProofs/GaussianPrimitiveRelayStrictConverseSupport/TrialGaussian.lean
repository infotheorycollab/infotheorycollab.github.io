import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.SyntheticAndTrial

/-! The conditional Gaussian observation law and the trial decoder of Lemma 8. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private lemma gd_shift_eq_tilt {n : ℕ} (u x : V n) {γ : ℝ} (hγ : 0 ≤ γ) :
    gd 1 (u - Real.sqrt γ • x) =
      gd 1 u * Real.exp (Real.sqrt γ * dot u x - (γ / 2) * nsq x) := by
  unfold gd
  rw [nsq_sub, dot_smul_right, nsq_smul, Real.sq_sqrt hγ]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- Multiplying the trial posterior by its observation density recovers the joint density. -/
private lemma trialPost_mul_mixture {n M K : ℕ} (x : Fin M → V n)
    (q : Fin M → Fin K → ℝ) (hq0 : ∀ w j, 0 ≤ q w j) (hq1 : ∀ j, ∑ w, q w j = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (w : Fin M) (j : Fin K) (u : V n) :
    trialPost x q γ w (u, j) * (∑ v : Fin M, q v j * gd 1 (u - Real.sqrt γ • x v)) =
      q w j * gd 1 (u - Real.sqrt γ • x w) := by
  let e (v : Fin M) := Real.exp (Real.sqrt γ * dot u (x v) - (γ / 2) * nsq (x v))
  have hsum_pos : 0 < ∑ v, q v j * e v := by
    obtain ⟨v, hv⟩ : ∃ v, 0 < q v j := by
      by_contra! hall
      have hzero : ∑ v, q v j = 0 :=
        Finset.sum_eq_zero fun v _ => le_antisymm (hall v) (hq0 v j)
      linarith [hq1 j]
    exact Finset.sum_pos' (fun v _ => mul_nonneg (hq0 v j) (Real.exp_pos _).le)
      ⟨v, Finset.mem_univ v, mul_pos hv (Real.exp_pos _)⟩
  have hmix : (∑ v : Fin M, q v j * gd 1 (u - Real.sqrt γ • x v)) =
      gd 1 u * ∑ v, q v j * e v := by
    simp_rw [gd_shift_eq_tilt u _ hγ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by simp only [e]; ring
  rw [hmix, gd_shift_eq_tilt u _ hγ]
  unfold trialPost trialPsi
  change q w j * Real.exp (_ - Real.log (∑ v, q v j * e v)) *
    (gd 1 u * ∑ v, q v j * e v) = q w j * (gd 1 u * e w)
  rw [Real.exp_sub, Real.exp_log hsum_pos]
  change q w j * (e w / (∑ v, q v j * e v)) * (gd 1 u * ∑ v, q v j * e v) =
    q w j * (gd 1 u * e w)
  field_simp [hsum_pos.ne']

private lemma trialPost_sum_one {n M K : ℕ} (x : Fin M → V n)
    (q : Fin M → Fin K → ℝ) (hq0 : ∀ w j, 0 ≤ q w j) (hq1 : ∀ j, ∑ w, q w j = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (j : Fin K) (u : V n) :
    (∑ w, trialPost x q γ w (u, j)) = 1 := by
  let Z := ∑ v : Fin M, q v j * gd 1 (u - Real.sqrt γ • x v)
  have hZ : 0 < Z := by
    obtain ⟨v, hv⟩ : ∃ v, 0 < q v j := by
      by_contra! hall
      have hzero : ∑ v, q v j = 0 :=
        Finset.sum_eq_zero fun v _ => le_antisymm (hall v) (hq0 v j)
      linarith [hq1 j]
    exact Finset.sum_pos' (fun v _ => mul_nonneg (hq0 v j) (gd_pos zero_lt_one _).le)
      ⟨v, Finset.mem_univ v, mul_pos hv (gd_pos zero_lt_one _)⟩
  apply mul_right_cancel₀ hZ.ne'
  rw [Finset.sum_mul, one_mul]
  exact Finset.sum_congr rfl fun w _ => trialPost_mul_mixture x q hq0 hq1 hγ w j u

private lemma lintegral_gaussian_conditioned {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K : ℕ} [NeZero M] [NeZero K]
    {W : Ω → Fin M} {J : Ω → Fin K} {G : Ω → V n}
    (hW : Measurable W) (hJ : Measurable J) (hG : Measurable G)
    (hIndep : IndepFun (fun ω => (W ω, J ω)) G μ) (hG_law : μ.map G = gam n 1)
    (x : Fin M → V n) (γ : ℝ) {F : Fin M → Fin K → V n → ℝ≥0∞}
    (hF : ∀ w j, Measurable (F w j)) :
    ∫⁻ ω, F (W ω) (J ω) (Real.sqrt γ • x (W ω) + G ω) ∂μ =
      ∫⁻ ω, ∑ w : Fin M, ENNReal.ofReal (post μ W J w (J ω)) *
        (∫⁻ y : V n, F w (J ω) y * ENNReal.ofReal (gd 1 (y - Real.sqrt γ • x w))) ∂μ := by
  let f (p : (Fin M × Fin K) × V n) :=
    F p.1.1 p.1.2 (Real.sqrt γ • x p.1.1 + p.2)
  have hf : Measurable f := by
    refine measurable_from_prod_countable_right (f := f) fun p => ?_
    change Measurable (fun z : V n => F p.1 p.2 (Real.sqrt γ • x p.1 + z))
    exact (hF p.1 p.2).comp ((measurable_const (a := Real.sqrt γ • x p.1)).add measurable_id)
  have hWJ := hW.prodMk hJ
  have hIntegral : Measurable (fun p : Fin M × Fin K => ∫⁻ z : V n, f (p, z) ∂(gam n 1)) :=
    hf.lintegral_prod_right'
  change ∫⁻ ω, f ((W ω, J ω), G ω) ∂μ = _
  rw [← lintegral_map hf (hWJ.prodMk hG),
    hIndep.map_prod_eq_prod_map_map hWJ.aemeasurable hG.aemeasurable, hG_law,
    lintegral_prod _ hf.aemeasurable, lintegral_map hIntegral hWJ]
  change ∫⁻ ω, (∫⁻ z : V n, F (W ω) (J ω) (Real.sqrt γ • x (W ω) + z) ∂(gam n 1)) ∂μ = _
  let H (w : Fin M) (j : Fin K) :=
    ∫⁻ y : V n, F w j y * ENNReal.ofReal (gd 1 (y - Real.sqrt γ • x w))
  have hshift : ∫⁻ ω, (∫⁻ z : V n, F (W ω) (J ω) (Real.sqrt γ • x (W ω) + z) ∂(gam n 1)) ∂μ =
      ∫⁻ ω, H (W ω) (J ω) ∂μ :=
    lintegral_congr fun ω => lintegral_gam_shift_one _ (hF (W ω) (J ω))
  rw [hshift]
  exact (isPost_post (μ := μ) hW hJ).disint H (fun w => measurable_of_finite (H w))

private lemma lintegral_post_density_sum {n M K : ℕ}
    (x : Fin M → V n) (q : Fin M → Fin K → ℝ) (hq0 : ∀ w j, 0 ≤ q w j)
    (γ : ℝ) (j : Fin K) {F : Fin M → V n → ℝ≥0∞} (hF : ∀ w, Measurable (F w)) :
    (∑ w : Fin M, ENNReal.ofReal (q w j) *
      (∫⁻ y : V n, F w y * ENNReal.ofReal (gd 1 (y - Real.sqrt γ • x w)))) =
    ∫⁻ y : V n, ∑ w : Fin M, F w y *
      ENNReal.ofReal (q w j * gd 1 (y - Real.sqrt γ • x w)) := by
  have hd (w : Fin M) : Measurable (fun y : V n => gd 1 (y - Real.sqrt γ • x w)) :=
    (measurable_gd _).comp (measurable_id.sub measurable_const)
  rw [lintegral_finset_sum' Finset.univ
    (f := fun w y => F w y * ENNReal.ofReal (q w j * gd 1 (y - Real.sqrt γ • x w)))
    (fun w _ => (hF w).mul (measurable_const.mul (hd w)).ennreal_ofReal)]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine ((lintegral_const_mul (μ := volume) (ENNReal.ofReal (q w j))
    ((hF w).mul (hd w).ennreal_ofReal)).symm).trans ?_
  refine lintegral_congr fun u => ?_
  rw [ENNReal.ofReal_mul (hq0 w j)]
  simp only [Pi.mul_apply]
  ac_rfl

/-- Bayes' formula for an actual independent Gaussian observation with finite side information. -/
theorem isPost_trial_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K : ℕ} [NeZero M] [NeZero K]
    {W : Ω → Fin M} {J : Ω → Fin K} {G : Ω → V n}
    (hW : Measurable W) (hJ : Measurable J) (hG : Measurable G)
    (hIndep : IndepFun (fun ω => (W ω, J ω)) G μ) (hG_law : μ.map G = gam n 1)
    (x : Fin M → V n) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsPost μ W (fun ω => (Real.sqrt γ • x (W ω) + G ω, J ω))
      (trialPost x (post μ W J) γ) := by
  let q := post μ W J
  have hQ := isPost_post (μ := μ) hW hJ
  have hq0 : ∀ w j, 0 ≤ q w j := hQ.nonneg
  have hq1 : ∀ j, ∑ w, q w j = 1 := hQ.sum_one
  refine ⟨measurable_trialPost x q γ, ?_, ?_, ?_⟩
  · intro w p
    exact mul_nonneg (hq0 w p.2) (Real.exp_pos _).le
  · intro p
    exact trialPost_sum_one x q hq0 hq1 hγ p.2 p.1
  · intro h hh
    let H (y : V n) (j : Fin K) := ∑ w : Fin M, ENNReal.ofReal (trialPost x q γ w (y, j)) * h w (y, j)
    have hH (j : Fin K) : Measurable (fun y => H y j) := by
      refine Finset.measurable_sum _ fun w _ => ?_
      have hm : Measurable (fun y : V n => (y, j)) := measurable_id.prodMk measurable_const
      exact ((measurable_trialPost x q γ w).comp hm).ennreal_ofReal.mul ((hh w).comp hm)
    change ∫⁻ ω, h (W ω) (Real.sqrt γ • x (W ω) + G ω, J ω) ∂μ =
      ∫⁻ ω, H (Real.sqrt γ • x (W ω) + G ω) (J ω) ∂μ
    rw [lintegral_gaussian_conditioned hW hJ hG hIndep hG_law x γ
      (F := fun w j y => h w (y, j)) (fun w _ => (hh w).comp (measurable_id.prodMk measurable_const))]
    rw [lintegral_gaussian_conditioned hW hJ hG hIndep hG_law x γ
      (F := fun _ j y => H y j) (fun _ j => hH j)]
    refine lintegral_congr fun ω => ?_
    have hleft (w : Fin M) : Measurable (fun y : V n => h w (y, J ω)) :=
      (hh w).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_post_density_sum x q hq0 γ (J ω) hleft,
      lintegral_post_density_sum x q hq0 γ (J ω) (fun _ => hH _)]
    refine lintegral_congr fun u => ?_
    unfold H
    rw [← Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    let L (v : Fin M) := q v (J ω) * gd 1 (u - Real.sqrt γ • x v)
    have hL (v : Fin M) : 0 ≤ L v := mul_nonneg (hq0 _ _) (gd_pos zero_lt_one _).le
    have hP0 : 0 ≤ trialPost x q γ w (u, J ω) :=
      mul_nonneg (hq0 _ _) (Real.exp_pos _).le
    change h w (u, J ω) * ENNReal.ofReal (L w) =
      ENNReal.ofReal (trialPost x q γ w (u, J ω)) * h w (u, J ω) * ∑ v, ENNReal.ofReal (L v)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hL v),
      mul_comm (ENNReal.ofReal _) (h w _), mul_assoc, ← ENNReal.ofReal_mul hP0,
      trialPost_mul_mixture x q hq0 hq1 hγ w (J ω) u]

/-- Lemma 8 for an explicitly sampled Gaussian observation and arbitrary finite input masses. -/
theorem lemma_8_trial_decoder_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K : ℕ} [NeZero M] [NeZero K] (hn : 0 < n)
    {W : Ω → Fin M} {J : Ω → Fin K} {G Uhat : Ω → V n}
    (hW : Measurable W) (hJ : Measurable J) (hG : Measurable G) (hUhat : Measurable Uhat)
    (hIndep : IndepFun (fun ω => (W ω, J ω)) G μ) (hG_law : μ.map G = gam n 1)
    (x : Fin M → V n) (hpow : ∀ w, nsq (x w) ≤ (n : ℝ)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsq_Uhat : Integrable (fun ω => nsq (Uhat ω)) μ)
    (horth : ∫ ω, dot (x (W ω)) (Uhat ω - (Real.sqrt γ • x (W ω) + G ω)) ∂μ = 0) :
    let U : Ω → V n := fun ω => Real.sqrt γ • x (W ω) + G ω
    (1 / (n : ℝ)) * cmi μ W U J -
      Real.sqrt γ * Real.sqrt ((1 / (n : ℝ)) * ∫ ω, nsq (Uhat ω - U ω) ∂μ) ≤
      (1 / (n : ℝ)) * cmi μ W Uhat J := by
  let U : Ω → V n := fun ω => Real.sqrt γ • x (W ω) + G ω
  have hx : Measurable (fun ω => Real.sqrt γ • x (W ω)) :=
    (measurable_const (a := Real.sqrt γ)).smul ((measurable_of_finite x).comp hW)
  have hU : Measurable U := hx.add hG
  have hsignal : Integrable (fun ω => nsq (Real.sqrt γ • x (W ω))) μ := by
    refine (integrable_const (γ * (n : ℝ))).mono' (measurable_nsq.comp hx).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _), nsq_smul, Real.sq_sqrt hγ]
    exact mul_le_mul_of_nonneg_left (hpow _) hγ
  have hnoise : Integrable (fun ω => nsq (G ω)) μ := by
    have h : Integrable (nsq : V n → ℝ) (μ.map G) := by
      rw [hG_law]
      exact integrable_nsq_gam_one
    exact h.comp_measurable hG
  have hsq_U : Integrable (fun ω => nsq (U ω)) μ := by
    refine ((hsignal.add hnoise).const_mul 2).mono' (measurable_nsq.comp hU).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    have hp := nsq_nonneg (Real.sqrt γ • x (W ω) - G ω)
    rw [nsq_sub] at hp
    change nsq (Real.sqrt γ • x (W ω) + G ω) ≤
      2 * (nsq (Real.sqrt γ • x (W ω)) + nsq (G ω))
    rw [nsq_add]
    linarith
  have hq := isPost_post (μ := μ) hW hJ
  exact lemma_8_trial_decoder_on_support hn hW hJ hU hUhat x hpow _ hq.nonneg hq.sum_one hγ
    (isPost_trial_gaussian hW hJ hG hIndep hG_law x hγ) hsq_U hsq_Uhat horth

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
