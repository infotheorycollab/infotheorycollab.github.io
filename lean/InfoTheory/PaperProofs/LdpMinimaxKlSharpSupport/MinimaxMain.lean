import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Minimax
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Removing the finiteness restriction: `mmx = sup` of finite-prior Bayes risks
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {Ω Θ ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Convexity of `w ↦ φ(h, w²)` on `(0,∞)`. -/
lemma phi_sq_convex {h : ℝ} (hh : 0 ≤ h) {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    phi h ((a * x + b * y) ^ 2) ≤ a * phi h (x ^ 2) + b * phi h (y ^ 2) := by
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  rcases hh.eq_or_lt with rfl | hp
  · simpa using hsq
  · have hz : 0 < a * x + b * y := by
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; simpa using hy
      · have := mul_pos ha' hx; have := mul_nonneg hb hy.le; linarith
    have hlog : a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
      simpa [smul_eq_mul] using
        strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) ha hb hab
    rw [phi_of_pos hp, phi_of_pos hp, phi_of_pos hp, Real.log_div hp.ne' (by positivity),
      Real.log_div hp.ne' (by positivity), Real.log_div hp.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hlog hp.le
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith

lemma continuousOn_phi (h : ℝ) : ContinuousOn (phi h) (Ioi 0) := by
  unfold phi
  split_ifs with h0
  · exact continuousOn_id
  · refine ContinuousOn.add (ContinuousOn.sub (continuousOn_const.mul ?_) continuousOn_const)
      continuousOn_id
    refine ContinuousOn.log ?_ ?_
    · exact continuousOn_const.div continuousOn_id fun x hx => (mem_Ioi.mp hx).ne'
    · intro x hx; exact div_ne_zero h0 (mem_Ioi.mp hx).ne'

section Main

variable {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)] {H : Θ → ι → ℝ}

/-- Uniform `L²` bound for square roots of rules with small risk at a reference parameter. -/
lemma sqrt_rule_memLp {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : ι → ℝ}
    (hh : ∀ i, 0 ≤ h i) (u : Rule Ω ι) {c : ℝ} (hc : 0 ≤ c)
    (hu : mRisk P₀ h u.1 ≤ ENNReal.ofReal c) :
    ∃ hm : MemLp (fun x => WithLp.toLp 2 fun i => Real.sqrt (u.1 x i) : Ω → EuclideanSpace ℝ ι) 2 P₀,
      ‖hm.toLp‖ ^ 2 ≤ 2 * c + 2 * Real.log 2 * ∑ i, h i := by
  have hmeas : Measurable
      (fun x => WithLp.toLp 2 fun i => Real.sqrt (u.1 x i) : Ω → EuclideanSpace ℝ ι) := by
    have h0 : Measurable fun x => fun i => Real.sqrt (u.1 x i) :=
      measurable_pi_iff.mpr fun i => (u.meas_i i).sqrt
    exact (by fun_prop : Measurable fun y : ι → ℝ => (WithLp.toLp 2 y : EuclideanSpace ℝ ι)).comp h0
  have hns : ∀ x, ‖(WithLp.toLp 2 fun i => Real.sqrt (u.1 x i) : EuclideanSpace ℝ ι)‖ ^ 2 =
      ∑ i, u.1 x i := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (u.pos x i).le
  have hlossint : Integrable (fun x => loss h (u.1 x)) P₀ := by
    refine ⟨((measurable_loss h).comp u.meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => loss_nonneg hh (u.pos x))]
    exact hu.trans_lt ENNReal.ofReal_lt_top
  have hpt : ∀ x, ∑ i, u.1 x i ≤ 2 * loss h (u.1 x) + 2 * Real.log 2 * ∑ i, h i := by
    intro x
    rw [loss, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by linarith [le_two_phi (hh i) (u.pos x i)]
  have hbint : Integrable (fun x => 2 * loss h (u.1 x) + 2 * Real.log 2 * ∑ i, h i) P₀ :=
    (hlossint.const_mul 2).add (integrable_const _)
  have hsint : Integrable (fun x => ∑ i, u.1 x i) P₀ := by
    refine hbint.mono' (Finset.measurable_sum _ fun i _ => u.meas_i i).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => (u.pos x i).le)]
    exact hpt x
  have hm : MemLp (fun x => WithLp.toLp 2 fun i => Real.sqrt (u.1 x i) :
      Ω → EuclideanSpace ℝ ι) 2 P₀ := by
    rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
    simpa only [hns] using hsint
  refine ⟨hm, ?_⟩
  have h1 : ‖hm.toLp‖ ^ 2 = ∫ x, ∑ i, u.1 x i ∂P₀ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, hns]
  rw [h1]
  calc _ ≤ ∫ x, (2 * loss h (u.1 x) + 2 * Real.log 2 * ∑ i, h i) ∂P₀ :=
        integral_mono hsint hbint hpt
    _ = 2 * ∫ x, loss h (u.1 x) ∂P₀ + 2 * Real.log 2 * ∑ i, h i := by
        rw [integral_add (hlossint.const_mul 2) (integrable_const _), integral_const_mul]; simp
    _ ≤ _ := by
        have : ∫ x, loss h (u.1 x) ∂P₀ ≤ c := by
          rw [integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun x => loss_nonneg hh (u.pos x)) hlossint.aestronglyMeasurable]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hc)
        linarith

/-- If every finite prior has Bayes risk at most `c`, the minimax risk is at most `c`. -/
theorem mmx_le_of_bayes_le (θ₀ : Θ) (hac : ∀ θ, P θ ≪ P θ₀) (hH : ∀ θ i, 0 ≤ H θ i) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hc : ∀ (N : ℕ) (θ : Fin N → Θ) (w : Fin N → ℝ≥0), ∑ j, w j = 1 →
      bayes (fun j => P (θ j)) (fun j => H (θ j)) w ≤ ENNReal.ofReal c) :
    mmx P H ≤ ENNReal.ofReal c := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  let η : ℝ := min 1 (ε / 2 / (Fintype.card ι + 1))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hηc : Fintype.card ι * η ≤ ε / 2 := by
    have h1 : η ≤ ε / 2 / (Fintype.card ι + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  let c' : ℝ := c + ε
  have hc' : 0 ≤ c' := by positivity
  let C : Θ → Set (Lp (EuclideanSpace ℝ ι) 2 (P θ₀)) := fun θ =>
    {f | (∀ᵐ x ∂(P θ₀), ∀ i, Real.sqrt η ≤ f x i) ∧
      ∫⁻ x, ENNReal.ofReal (loss (H θ) fun i => (f x i) ^ 2) ∂(P θ) ≤ ENNReal.ofReal c'}
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  -- finitely many constraints
  have hfin : ∀ F : Finset Θ, ∃ f : Lp (EuclideanSpace ℝ ι) 2 (P θ₀), (∀ θ ∈ F, f ∈ C θ) ∧
      ‖f‖ ^ 2 ≤ 2 * c' + 2 * Real.log 2 * ∑ i, H θ₀ i := by
    intro F
    let F' := insert θ₀ F
    obtain ⟨N, e⟩ : ∃ N, Nonempty (Fin N ≃ F') := ⟨_, ⟨(Fintype.equivFin F').symm⟩⟩
    obtain ⟨e⟩ := e
    haveI : Nonempty (Fin N) := ⟨e.symm ⟨θ₀, Finset.mem_insert_self _ _⟩⟩
    obtain ⟨v, hv⟩ := exists_rule_of_bayes_le (P := fun j => P (e j)) (h := fun j => H (e j))
      (fun j i => hH _ i) hc0 (hc N fun j => (e j : Θ)) (half_pos hε')
    let u : Rule Ω ι := ⟨fun x i => max (v.1 x i) η,
      measurable_pi_iff.mpr fun i => (v.meas_i i).max measurable_const,
      fun x i => lt_max_of_lt_right hη⟩
    have hu : ∀ θ ∈ F', mRisk (P θ) (H θ) u.1 ≤ ENNReal.ofReal c' := by
      intro θ hθ
      have h1 := hv (e.symm ⟨θ, hθ⟩)
      simp only [Equiv.apply_symm_apply] at h1
      calc mRisk (P θ) (H θ) u.1
          ≤ ∫⁻ x, (ENNReal.ofReal (loss (H θ) (v.1 x)) + ENNReal.ofReal (ε / 2)) ∂(P θ) := by
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_add (loss_nonneg (hH θ) (v.pos x)) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc loss (H θ) (u.1 x) ≤ ∑ i, (phi (H θ i) (v.1 x i) + η) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rcases le_total (v.1 x i) η with h | h
                  · simp only [u, max_eq_right h]
                    linarith [phi_clip_lower_le (hH θ i) (v.pos x i) h, v.pos x i]
                  · simp only [u, max_eq_left h]; linarith
              _ = loss (H θ) (v.1 x) + Fintype.card ι * η := by
                  simp [loss, Finset.sum_add_distrib]
              _ ≤ _ := by linarith
        _ = mRisk (P θ) (H θ) v.1 + ENNReal.ofReal (ε / 2) := by
            rw [lintegral_add_right _ measurable_const]; simp [mRisk]
        _ ≤ ENNReal.ofReal (c + ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    obtain ⟨hm, hbd⟩ := sqrt_rule_memLp (hH θ₀) u hc' (hu θ₀ (Finset.mem_insert_self _ _))
    refine ⟨hm.toLp _, fun θ hθ => ⟨?_, ?_⟩, hbd⟩
    · filter_upwards [hm.coeFn_toLp] with x hx i
      rw [hx]
      exact Real.sqrt_le_sqrt (le_max_right _ _)
    · refine (le_of_eq ?_).trans (hu θ (Finset.mem_insert_of_mem hθ))
      refine lintegral_congr_ae ?_
      filter_upwards [hac θ hm.coeFn_toLp] with x hx
      have : (fun i => ((hm.toLp _ : Lp (EuclideanSpace ℝ ι) 2 (P θ₀)) x i) ^ 2) = u.1 x := by
        funext i
        rw [hx]; exact Real.sq_sqrt (u.pos x i).le
      simp only [this]
  have hcv : ∀ θ, Convex ℝ (C θ) := by
    rintro θ f ⟨hf1, hf2⟩ g ⟨hg1, hg2⟩ a b ha hb hab
    have hcoe : ∀ᵐ x ∂(P θ₀), ∀ i, (a • f + b • g : Lp (EuclideanSpace ℝ ι) 2 (P θ₀)) x i =
        a * f x i + b * g x i := by
      filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
        with x h1 h2 h3 i
      rw [h1, Pi.add_apply, h2, h3]; simp [PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply]
    refine ⟨?_, ?_⟩
    · filter_upwards [hcoe, hf1, hg1] with x h1 h2 h3 i
      rw [h1 i]
      have hb' : b = 1 - a := by linarith
      nlinarith [mul_le_mul_of_nonneg_left (h2 i) ha, mul_le_mul_of_nonneg_left (h3 i) hb]
    · have hfm : ∀ f : Lp (EuclideanSpace ℝ ι) 2 (P θ₀), AEMeasurable
          (fun x => ENNReal.ofReal (loss (H θ) fun i => (f x i) ^ 2)) (P θ) := by
        intro f
        have h1 : Measurable fun y : EuclideanSpace ℝ ι => ENNReal.ofReal (loss (H θ) fun i => (y i) ^ 2) := by
          refine ((measurable_loss (H θ)).comp (measurable_pi_iff.mpr fun i => ?_)).ennreal_ofReal
          fun_prop
        exact h1.comp_aemeasurable ((Lp.aestronglyMeasurable f).aemeasurable.mono_ac (hac θ))
      calc _ ≤ ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (loss (H θ) fun i => (f x i) ^ 2) +
              ENNReal.ofReal b * ENNReal.ofReal (loss (H θ) fun i => (g x i) ^ 2)) ∂(P θ) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hac θ hcoe, hac θ hf1, hac θ hg1] with x h1 h2 h3
            have hfp : ∀ i, 0 < f x i := fun i => hsη.trans_le (h2 i)
            have hgp : ∀ i, 0 < g x i := fun i => hsη.trans_le (h3 i)
            have n1 : 0 ≤ loss (H θ) fun i => (f x i) ^ 2 :=
              loss_nonneg (hH θ) fun i => pow_pos (hfp i) 2
            have n2 : 0 ≤ loss (H θ) fun i => (g x i) ^ 2 :=
              loss_nonneg (hH θ) fun i => pow_pos (hgp i) 2
            rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
              ← ENNReal.ofReal_add (mul_nonneg ha n1) (mul_nonneg hb n2)]
            refine ENNReal.ofReal_le_ofReal ?_
            unfold loss
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [h1 i]
            exact phi_sq_convex (hH θ i) (hfp i) (hgp i) ha hb hab
        _ = ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (loss (H θ) fun i => (f x i) ^ 2) ∂(P θ) +
              ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (loss (H θ) fun i => (g x i) ^ 2) ∂(P θ) := by
            rw [lintegral_add_left' ((hfm f).const_mul _), lintegral_const_mul'' _ (hfm f),
              lintegral_const_mul'' _ (hfm g)]
        _ ≤ ENNReal.ofReal a * ENNReal.ofReal c' + ENNReal.ofReal b * ENNReal.ofReal c' := by
            gcongr
        _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab]; simp
  have hcl : ∀ θ, IsClosed (C θ) := by
    intro θ
    refine IsSeqClosed.isClosed fun f g hf hfg => ?_
    obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
    have hns' : ∀ᵐ x ∂(P θ₀), ∀ i, Tendsto (fun n => f (ns n) x i) atTop (𝓝 (g x i)) := by
      filter_upwards [hns] with x hx i
      exact ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.tendsto _).comp hx
    have hlow : ∀ᵐ x ∂(P θ₀), ∀ n i, Real.sqrt η ≤ f (ns n) x i :=
      ae_all_iff.mpr fun n => (hf (ns n)).1
    have hg1 : ∀ᵐ x ∂(P θ₀), ∀ i, Real.sqrt η ≤ g x i := by
      filter_upwards [hns', hlow] with x h1 h2 i
      exact ge_of_tendsto' (h1 i) fun n => h2 n i
    refine ⟨hg1, ?_⟩
    have hfm : ∀ f : Lp (EuclideanSpace ℝ ι) 2 (P θ₀), AEMeasurable
        (fun x => ENNReal.ofReal (loss (H θ) fun i => (f x i) ^ 2)) (P θ) := by
      intro f
      have h1 : Measurable fun y : EuclideanSpace ℝ ι => ENNReal.ofReal (loss (H θ) fun i => (y i) ^ 2) := by
        refine ((measurable_loss (H θ)).comp (measurable_pi_iff.mpr fun i => ?_)).ennreal_ofReal
        fun_prop
      exact h1.comp_aemeasurable ((Lp.aestronglyMeasurable f).aemeasurable.mono_ac (hac θ))
    calc ∫⁻ x, ENNReal.ofReal (loss (H θ) fun i => (g x i) ^ 2) ∂(P θ)
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal
            (loss (H θ) fun i => (f (ns n) x i) ^ 2)) atTop ∂(P θ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hac θ hns', hac θ hg1] with x h1 h2
          refine (Tendsto.liminf_eq ?_).symm
          refine ENNReal.tendsto_ofReal ?_
          unfold loss
          refine tendsto_finsetSum _ fun i _ => ?_
          have hpos : 0 < (g x i) ^ 2 := pow_pos (hsη.trans_le (h2 i)) 2
          exact (((continuousOn_phi (H θ i)).continuousAt (Ioi_mem_nhds hpos)).tendsto).comp
            ((h1 i).pow 2)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal
            (loss (H θ) fun i => (f (ns n) x i) ^ 2) ∂(P θ)) atTop :=
          lintegral_liminf_le' fun n => hfm _
      _ ≤ ENNReal.ofReal c' := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hf (ns n)).2)
  obtain ⟨f, hf⟩ := exists_mem_all_of_finite_bounded C hcl hcv _ hfin
  -- a genuine positive measurable rule
  let f' : Ω → EuclideanSpace ℝ ι := (Lp.aestronglyMeasurable f).mk f
  have hf'm : Measurable f' := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf'e : ∀ᵐ x ∂(P θ₀), f x = f' x := (Lp.aestronglyMeasurable f).ae_eq_mk
  let v : Rule Ω ι := ⟨fun x i => max ((f' x i) ^ 2) η,
    measurable_pi_iff.mpr fun i => by fun_prop,
    fun x i => lt_max_of_lt_right hη⟩
  refine (mmx_le_risk v).trans (iSup_le fun θ => ?_)
  calc mRisk (P θ) (H θ) v.1
      = ∫⁻ x, ENNReal.ofReal (loss (H θ) fun i => (f x i) ^ 2) ∂(P θ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hac θ hf'e, hac θ (hf θ₀).1] with x h1 h2
        have : v.1 x = fun i => (f x i) ^ 2 := by
          funext i
          simp only [v, ← h1]
          refine max_eq_left ?_
          calc η = Real.sqrt η ^ 2 := (Real.sq_sqrt hη.le).symm
            _ ≤ _ := pow_le_pow_left₀ hsη.le (h2 i) 2
        rw [this]
    _ ≤ ENNReal.ofReal c' := (hf θ).2
    _ = _ := by rw [ENNReal.ofReal_add hc0 hε'.le, ENNReal.ofReal_coe_nnreal]

/-- **Finite-prior Bayes representation of the minimax risk.** -/
theorem mmx_eq_iSup_bayes (θ₀ : Θ) (hac : ∀ θ, P θ ≪ P θ₀) (hH : ∀ θ i, 0 ≤ H θ i) :
    mmx P H = ⨆ (N : ℕ) (θ : Fin N → Θ) (w : Fin N → ℝ≥0) (_ : ∑ j, w j = 1),
      bayes (fun j => P (θ j)) (fun j => H (θ j)) w := by
  refine le_antisymm ?_ ?_
  · by_cases htop : (⨆ (N : ℕ) (θ : Fin N → Θ) (w : Fin N → ℝ≥0) (_ : ∑ j, w j = 1),
      bayes (fun j => P (θ j)) (fun j => H (θ j)) w) = ∞
    · rw [htop]; exact le_top
    · rw [← ENNReal.ofReal_toReal htop]
      refine mmx_le_of_bayes_le θ₀ hac hH ENNReal.toReal_nonneg fun N θ w hw => ?_
      rw [ENNReal.ofReal_toReal htop]
      exact le_iSup_of_le N (le_iSup_of_le θ (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))
  · exact iSup_le fun N => iSup_le fun θ => iSup_le fun w => iSup_le fun hw =>
      bayes_le_mmx θ w hw

end Main

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
