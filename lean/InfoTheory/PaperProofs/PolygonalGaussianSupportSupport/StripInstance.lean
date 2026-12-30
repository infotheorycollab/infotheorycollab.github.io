import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.JinLimit
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CurveSeq

/-!
# Lemmas 1 and 2 for the actual averaged posterior mean

`stripData` instantiates the interface used in Section V with the half-strip integrals of the real
channel.
-/

open Filter Topology Metric Set Complex MeasureTheory
open scoped Interval

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

/-- Rough bound for the tangential integral. -/
lemma Jin_rough (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) {C : ℝ} (hC0 : 0 ≤ C) :
    ∃ K ≥ 0, ∀ n ∈ edges V, ∀ g : ℝ × ℝ → ℂ,
      (∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) → ∀ z t : ℂ, R2 L r₀ ≤ z.re →
      ‖Jin μ c n g z t‖ ≤ K * (1 + ‖t‖) * Real.exp (Et t + L * |t.re|) := by
  have hL := T.Lpos
  have hθ := c.θ.C_nonneg
  refine ⟨2 * C * (1 + c.θ.C) * (2 * L), by positivity, fun n hn g hC z t hz => ?_⟩
  have hn0 := norm_nonneg t
  have hb : ∀ u ∈ Icc (-L) L, ‖kin μ n g z t (gam c t u) * gam' c t u‖ ≤
      Real.exp (Et t + L * |t.re|) * (2 * C) * ((1 + c.θ.C) * (1 + ‖t‖)) := by
    intro u hu
    obtain ⟨g1, g2⟩ := gam_re_im c t u
    obtain ⟨h0, h1⟩ := c.θ01 u
    have hu' : |u| ≤ L := abs_le.mpr hu
    rw [norm_mul, kin_eq, norm_mul]
    refine mul_le_mul (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_nonneg _)) ?_ (norm_nonneg _)
      (by positivity)
    · rw [norm_gk', g1, g2, Et_eq]
      refine Real.exp_le_exp.mpr ?_
      have a1 : ((1 - c.θ.f u) * t.im - t.im) ^ 2 ≤ t.im ^ 2 := by
        have : ((1 - c.θ.f u) * t.im - t.im) ^ 2 = c.θ.f u ^ 2 * t.im ^ 2 := by ring
        rw [this]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      have a2 : u * t.re ≤ L * |t.re| := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu' (abs_nonneg _))
      nlinarith [sq_nonneg u]
    · refine qq_le hμ (strip_good T hn hz (by rw [g1]; linarith) ?_) hC hC0
      rw [g1, g2]
      by_cases h : |u| ≤ 5 * L / 8
      · left; rw [c.θ1 u h]; ring
      · right; linarith [not_le.mp h]
    · unfold gam'
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real, norm_one]
      have a1 := mul_le_mul (c.θ.b1 u) (Complex.abs_im_le_norm t) (abs_nonneg _) hθ
      simp only [Real.norm_eq_abs]
      nlinarith
  refine (norm_setIntegral_le_of_norm_le_const (by simp) hb).trans (le_of_eq ?_)
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Integrability of the outer integrand. -/
lemma JJ_integrable (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) (s : ℂ × ℂ)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) {n : ℝ × ℝ} (hn : n ∈ edges V) :
    IntegrableOn (fun v : ℝ => (Real.exp (-(v - (pn n s).re) ^ 2 / 2) : ℂ) *
      Jin μ c n g (v + I * (pn n s).im) (tn n s)) (Ioi (R2 L r₀)) := by
  have hu := (edge_two hn).1
  have hi := HH_integrable hμ T c s hg hC0 hC
  have hi2 : Integrable (fun p => HH μ V c g s (rot n p))
      ((volume.restrict (Ioi (R2 L r₀))).prod (volume.restrict (Icc (-L) L))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((rot_measurePreserving hu).integrable_comp_emb
      (rotH hu).measurableEmbedding |>.mpr hi).integrableOn
  refine hi2.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Jin, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu' => ?_
  have hp : rot n (v, u) ∈ Wn L r₀ n := by
    have : (v, u) ∈ rot n ⁻¹' Wn L r₀ n := by rw [rot_pre hu]; exact ⟨hv, hu'⟩
    exact this
  exact HH_strip T c s g hn hp

lemma int_gauss (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : ℝ => Real.exp (-(v - a) ^ 2 * b)) ∧
      ∫ v : ℝ, Real.exp (-(v - a) ^ 2 * b) = √(Real.pi / b) := by
  have e : ∀ v : ℝ, Real.exp (-(v - a) ^ 2 * b) = Real.exp (-b * (v - a) ^ 2) := fun v => by
    congr 1; ring
  simp only [e]
  refine ⟨(integrable_exp_neg_mul_sq hb).comp_sub_right a, ?_⟩
  rw [integral_sub_right_eq_self (fun v => Real.exp (-b * v ^ 2)) a, integral_gaussian]

/-- **Bound (eq:rough).** -/
theorem JJ_rough (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) {C : ℝ} (hC0 : 0 ≤ C) :
    ∃ K ≥ 0, ∀ n ∈ edges V, ∀ g : ℝ × ℝ → ℂ,
      (∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) → ∀ s : ℂ × ℂ,
      ‖JJ μ c n g s‖ ≤ K * (1 + ‖tn n s‖) * Real.exp (Lexp n s + L * |(tn n s).re|) := by
  obtain ⟨K, hK, hJ⟩ := Jin_rough hμ T c hC0 (V := V)
  have hL := T.Lpos; have hr := T.rpos
  have hR2 : 0 ≤ R2 L r₀ := by unfold R2; positivity
  set P := ‖(2 * Real.pi : ℂ)⁻¹‖
  set S := √(Real.pi / (1/2))
  refine ⟨P * (S * K), by positivity, fun n hn g hC s => ?_⟩
  set a := (pn n s).re with ha
  set t := tn n s with ht
  have hn0 := norm_nonneg t
  set m := max 0 (-a) with hm
  set a' := max a 0 with ha'
  set Y := Real.exp (-(m ^ 2 / 2)) * (K * (1 + ‖t‖) * Real.exp (Et t + L * |t.re|)) with hY
  have hb : ∀ v ∈ Ioi (R2 L r₀), ‖(Real.exp (-(v - a) ^ 2 / 2) : ℂ) *
      Jin μ c n g (v + I * (pn n s).im) t‖ ≤ Real.exp (-(v - a') ^ 2 * (1/2)) * Y := by
    intro v hv
    have hv0 : 0 ≤ v := hR2.trans (le_of_lt hv)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), hY, ← mul_assoc,
      ← Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hJ n hn g hC _ t (by simpa using le_of_lt hv))
      (norm_nonneg _) (Real.exp_nonneg _)
    rcases le_total 0 a with h | h
    · rw [hm, ha', max_eq_left h, max_eq_left (by linarith)]; linarith
    · rw [hm, ha', max_eq_right h, max_eq_right (by linarith)]; nlinarith
  obtain ⟨i1, i2⟩ := int_gauss a' (b := 1/2) (by norm_num)
  have h1 : ‖∫ v in Ioi (R2 L r₀), (Real.exp (-(v - a) ^ 2 / 2) : ℂ) *
      Jin μ c n g (v + I * (pn n s).im) t‖ ≤ S * Y := by
    have h2 := norm_integral_le_of_norm_le ((i1.mul_const Y).integrableOn (s := Ioi (R2 L r₀)))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hb))
    refine h2.trans ((setIntegral_le_integral (i1.mul_const Y)
      (Eventually.of_forall fun v => by positivity)).trans (le_of_eq ?_))
    rw [integral_mul_const, i2]
  rw [JJ, norm_mul]
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (le_of_eq ?_)
  have e : Real.exp (Lexp n s + L * |t.re|) =
      Real.exp (-(m ^ 2 / 2)) * Real.exp (Et t + L * |t.re|) := by
    rw [← Real.exp_add]; congr 1; unfold Lexp; rw [← ht, ← ha, ← hm]; ring
  rw [e, hY]; ring

lemma tail2 (a b : ℝ) {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    ∃ T₁, ∀ x ≥ T₁, (1 + x) * Real.exp (a + b * x - k * x ^ 2) ≤ ε := by
  refine ⟨max (max 0 ((|b| + 2) / k)) (a - Real.log ε), fun x hx => ?_⟩
  have h0 : 0 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have h1 : (|b| + 2) / k ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have h2 : a - Real.log ε ≤ x := (le_max_right _ _).trans hx
  rw [div_le_iff₀' hk] at h1
  have h3 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (1 + x) * Real.exp (a + b * x - k * x ^ 2)
      ≤ Real.exp x * Real.exp (a + b * x - k * x ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = Real.exp (x + (a + b * x - k * x ^ 2)) := by rw [Real.exp_add]
    _ ≤ Real.exp (Real.log ε) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right h1 h0
        have := mul_le_mul_of_nonneg_right (le_abs_self b) h0
        nlinarith
    _ = ε := Real.exp_log hε

/-- Averaging against a Gaussian bump centred far out, when the integrand is close to a constant on
the far half and roughly bounded elsewhere. -/
lemma gauss_avg {J : ℝ → ℂ} {a R X e : ℝ} {B : ℂ} (ha0 : 0 ≤ a) (haR : R ≤ a / 2) (he : 0 ≤ e)
    (hi : IntegrableOn (fun v : ℝ => (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * J v) (Ioi R))
    (h1 : ∀ v, a / 2 ≤ v → ‖J v - B‖ ≤ e) (h2 : ∀ v ∈ Ioi R, ‖J v - B‖ ≤ X) (hB : ‖B‖ ≤ X) :
    ‖(∫ v in Ioi R, (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * J v) -
      ((√(Real.pi / (1/2)) : ℝ) : ℂ) * B‖ ≤
      √(Real.pi / (1/2)) * e + 2 * (√(Real.pi / (1/4)) * (Real.exp (-(a ^ 2 / 16)) * X)) := by
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hB
  have far : ∀ v, v ≤ a / 2 → Real.exp (-(v - a) ^ 2 / 2) ≤
      Real.exp (-(v - a) ^ 2 * (1/4)) * Real.exp (-(a ^ 2 / 16)) := fun v hva => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : (a / 2) ^ 2 ≤ (a - v) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hpt : ∀ v ∈ Ioi R, ‖(Real.exp (-(v - a) ^ 2 / 2) : ℂ) * J v -
      (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * B‖ ≤ Real.exp (-(v - a) ^ 2 * (1/2)) * e +
        Real.exp (-(v - a) ^ 2 * (1/4)) * (Real.exp (-(a ^ 2 / 16)) * X) := by
    intro v hv
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have p1 : 0 ≤ Real.exp (-(v - a) ^ 2 * (1/2)) * e := by positivity
    have p2 : 0 ≤ Real.exp (-(v - a) ^ 2 * (1/4)) * (Real.exp (-(a ^ 2 / 16)) * X) := by
      positivity
    by_cases hva : a / 2 ≤ v
    · have h3 := mul_le_mul_of_nonneg_left (h1 v hva) (Real.exp_nonneg (-(v - a) ^ 2 / 2))
      have h4 : -(v - a) ^ 2 / 2 = -(v - a) ^ 2 * (1/2) := by ring
      rw [h4] at h3 ⊢
      linarith
    · have h4 := mul_le_mul (far v (not_le.mp hva).le) (h2 v hv) (norm_nonneg _) (by positivity)
      rw [mul_assoc] at h4
      linarith
  obtain ⟨i1, i2⟩ := int_gauss a (b := 1/2) (by norm_num)
  obtain ⟨i3, i4⟩ := int_gauss a (b := 1/4) (by norm_num)
  have eG : ∀ v : ℝ, Real.exp (-(v - a) ^ 2 / 2) = Real.exp (-(v - a) ^ 2 * (1/2)) := fun v => by
    congr 1; ring
  have hGi : Integrable fun v : ℝ => ((Real.exp (-(v - a) ^ 2 / 2) : ℝ) : ℂ) * B := by
    simp only [eG]; exact (i1.ofReal).mul_const B
  have main1 : ‖(∫ v in Ioi R, (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * J v) -
      ∫ v in Ioi R, (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * B‖ ≤
      √(Real.pi / (1/2)) * e + √(Real.pi / (1/4)) * (Real.exp (-(a ^ 2 / 16)) * X) := by
    rw [← integral_sub hi hGi.integrableOn]
    have hbi := (i1.mul_const e).add (i3.mul_const (Real.exp (-(a ^ 2 / 16)) * X))
    have h3 := norm_integral_le_of_norm_le (hbi.integrableOn (s := Ioi R))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
    refine h3.trans ((setIntegral_le_integral hbi
      (Eventually.of_forall fun v => add_nonneg (by positivity) (by positivity))).trans
      (le_of_eq ?_))
    rw [integral_add' (i1.mul_const _) (i3.mul_const _), integral_mul_const, integral_mul_const,
      i2, i4]
  have main2 : ‖(∫ v in Ioi R, (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * B) -
      ((√(Real.pi / (1/2)) : ℝ) : ℂ) * B‖ ≤
      √(Real.pi / (1/4)) * (Real.exp (-(a ^ 2 / 16)) * X) := by
    have e1 : ((√(Real.pi / (1/2)) : ℝ) : ℂ) * B =
        ∫ v : ℝ, (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * B := by
      simp only [eG]
      rw [integral_mul_const, integral_complex_ofReal, i2]
    rw [e1, ← integral_add_compl measurableSet_Ioi hGi, sub_add_cancel_left, norm_neg]
    have hb : ∀ v ∈ (Ioi R)ᶜ, ‖(Real.exp (-(v - a) ^ 2 / 2) : ℂ) * B‖ ≤
        Real.exp (-(v - a) ^ 2 * (1/4)) * (Real.exp (-(a ^ 2 / 16)) * X) := by
      intro v hv
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc]
      exact mul_le_mul (far v ((not_lt.mp hv).trans haR)) hB (norm_nonneg _) (by positivity)
    have hbi := i3.mul_const (Real.exp (-(a ^ 2 / 16)) * X)
    have h3 := norm_integral_le_of_norm_le (hbi.integrableOn (s := (Ioi R)ᶜ))
      ((ae_restrict_iff' measurableSet_Ioi.compl).mpr (Eventually.of_forall hb))
    refine h3.trans ((setIntegral_le_integral hbi
      (Eventually.of_forall fun v => by positivity)).trans (le_of_eq ?_))
    rw [integral_mul_const, i4]
  have := norm_sub_le_norm_sub_add_norm_sub
    (∫ v in Ioi R, (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * J v)
    (∫ v in Ioi R, (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * B)
    (((√(Real.pi / (1/2)) : ℝ) : ℂ) * B)
  linarith

/-- The Gaussian tail beats the rough bound. -/
lemma tail_bound {Z : Finset ℂ} (hZ : Z.Nonempty) {C₁ K N k ε₂ a : ℝ} {t : ℂ} (hC₁ : 0 ≤ C₁)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hL : 0 ≤ L) (hk : 0 < k)
    (hlow : Real.exp (Et t - C₁ * (1 + ‖t‖)) ≤ Amax Z t) (hat : k / 2 * ‖t‖ ≤ a)
    (h1 : (1 + ‖t‖) * Real.exp (C₁ + (L + C₁) * ‖t‖ - k ^ 2 / 64 * ‖t‖ ^ 2) ≤ ε₂) :
    Real.exp (-(a ^ 2 / 16)) *
      (K * (1 + ‖t‖) * Real.exp (Et t + L * |t.re|) + N * Amax Z t) ≤
      ε₂ * ((K + N) * Amax Z t) := by
  have hA := Amax_pos hZ t
  have hn0 := norm_nonneg t
  set W := Real.exp (C₁ + (L + C₁) * ‖t‖) with hW
  have h2 : Real.exp (-(a ^ 2 / 16)) ≤ Real.exp (-(k ^ 2 / 64 * ‖t‖ ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have := pow_le_pow_left₀ (by positivity) hat 2
    nlinarith
  have h3 : Real.exp (Et t + L * |t.re|) ≤ W * Amax Z t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (Real.exp_nonneg _))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm t) hL
    linarith
  have h4 : 1 ≤ W := Real.one_le_exp (by positivity)
  have hW0 : 0 < W := Real.exp_pos _
  have h5 : K * (1 + ‖t‖) * Real.exp (Et t + L * |t.re|) + N * Amax Z t ≤
      (1 + ‖t‖) * W * ((K + N) * Amax Z t) := by
    have a1 : K * (1 + ‖t‖) * Real.exp (Et t + L * |t.re|) ≤ K * (1 + ‖t‖) * (W * Amax Z t) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have a2 : N * Amax Z t ≤ (1 + ‖t‖) * W * (N * Amax Z t) := by
      refine le_mul_of_one_le_left (by positivity) ?_
      nlinarith
    linarith
  calc _ ≤ Real.exp (-(k ^ 2 / 64 * ‖t‖ ^ 2)) * ((1 + ‖t‖) * W * ((K + N) * Amax Z t)) :=
        mul_le_mul h2 h5 (by positivity) (Real.exp_nonneg _)
    _ = ((1 + ‖t‖) * Real.exp (C₁ + (L + C₁) * ‖t‖ - k ^ 2 / 64 * ‖t‖ ^ 2)) *
        ((K + N) * Amax Z t) := by
        rw [sub_eq_add_neg, Real.exp_add (C₁ + (L + C₁) * ‖t‖), hW]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

set_option maxHeartbeats 1000000 in
/-- **Lemma 2 (eq:poles)** in the upper half-plane, one component. -/
theorem JJ_limit (H : Hull μ V) (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) {n : ℝ × ℝ}
    (hn : n ∈ edges V) {h : ℝ} {Z : Finset ℂ} {d : ℂ → ℕ} {C₁ : ℝ} (Q : Ceil μ V L n h Z d C₁)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |g x| ≤ C) {α β : ℝ}
    (hlin : ∀ x, g x = α * dot n x + β * dot (tr n) x) {k : ℝ} (hk : 0 < k) {ε : ℝ}
    (hε : 0 < ε) : ∃ T₀, ∀ s, T₀ ≤ ‖tn n s‖ → k * ‖s‖ ≤ (pn n s).re →
      ‖tn n s‖ / 2 ≤ (tn n s).im →
      ‖JJ μ c n (fun x => (g x : ℂ)) s - I * (√(2 * Real.pi) : ℝ) * β * Bsum Z d (tn n s)‖ ≤
        ε * Amax Z (tn n s) := by
  have hL := T.Lpos; have hr := T.rpos
  have hu := (edge_two hn).1
  have hg' : Continuous fun x : ℝ × ℝ => (g x : ℂ) := Complex.continuous_ofReal.comp hg
  have hC' : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(g x : ℂ)‖ ≤ C := fun x hx => by
    rw [Complex.norm_real]; exact hC x hx
  obtain ⟨K, hK, hJ⟩ := Jin_rough hμ T c hC0 (V := V)
  set P := ‖(2 * Real.pi : ℂ)⁻¹‖ with hP
  have hP0 : 0 < P := norm_pos_iff.mpr (inv_ne_zero (by
    have := Real.pi_pos.ne'; simp [this]))
  set S := √(Real.pi / (1/2)) with hS
  set S' := √(Real.pi / (1/4)) with hS'
  have hSp : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hSp' : 0 < S' := Real.sqrt_pos.mpr (by positivity)
  set N := 2 * Real.pi * |β| * ∑ w ∈ Z, (d w : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set ε₁ := ε / (2 * P * S) with hε₁
  have hε₁p : 0 < ε₁ := by positivity
  obtain ⟨T₁, hT₁⟩ := Jin_limit H hμ T c hn Q hg hC0 hC hlin (κ := k / 4) (by positivity) hε₁p
  set ε₂ := ε / (4 * P * S' * (K + N + 1)) with hε₂
  have hε₂p : 0 < ε₂ := by positivity
  obtain ⟨T₂, hT₂⟩ := tail2 (C₁) (L + C₁) (k := k ^ 2 / 64) (by positivity) hε₂p
  refine ⟨max (max T₁ T₂) (max 0 (4 * R2 L r₀ / k)), fun s hs hsp him => ?_⟩
  set a := (pn n s).re with ha
  set t := tn n s with ht
  have hn0 := norm_nonneg t
  have t1 : T₁ ≤ ‖t‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have t2 : T₂ ≤ ‖t‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have t3 : 4 * R2 L r₀ / k ≤ ‖t‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  rw [div_le_iff₀' hk] at t3
  have hts : ‖t‖ ≤ 2 * ‖s‖ := norm_tn_le hu s
  have hat : k / 2 * ‖t‖ ≤ a := by nlinarith
  have ha0 : 0 ≤ a := le_trans (by positivity) hat
  have haR : R2 L r₀ ≤ a / 2 := by linarith
  have hA := Amax_pos Q.ne t
  set B := 2 * Real.pi * I * β * Bsum Z d t with hB
  have hBn : ‖B‖ ≤ N * Amax Z t := by
    have e1 : ‖(2 * Real.pi * I * β : ℂ)‖ = 2 * Real.pi * |β| := by
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]; simp
    rw [hB, norm_mul, e1, hN, mul_assoc _ _ (Amax Z t)]
    exact mul_le_mul_of_nonneg_left (norm_Bsum_le Z d t) (by positivity)
  set X := K * (1 + ‖t‖) * Real.exp (Et t + L * |t.re|) + N * Amax Z t with hX
  have hX0 : 0 ≤ X := by positivity
  set J : ℝ → ℂ := fun v => Jin μ c n (fun x => (g x : ℂ)) (v + I * (pn n s).im) t with hJd
  have hzre : ∀ v : ℝ, (v + I * (pn n s).im : ℂ).re = v := fun v => by simp
  have hXB : N * Amax Z t ≤ X := by
    have : 0 ≤ K * (1 + ‖t‖) * Real.exp (Et t + L * |t.re|) := by positivity
    linarith
  have final0 := gauss_avg (J := J) (B := B) (X := X) (e := ε₁ * Amax Z t) ha0 haR (by positivity)
    (JJ_integrable hμ T c s hg' hC0 hC' hn)
    (fun v hv => hT₁ (v + I * (pn n s).im) t t1 him (by rw [hzre]; linarith))
    (fun v hv => (norm_sub_le _ _).trans (add_le_add
      (hJ n hn _ hC' (v + I * (pn n s).im) t (by rw [hzre]; exact le_of_lt hv)) hBn))
    (hBn.trans hXB)
  have tail := tail_bound (L := L) Q.ne Q.C0 hK hN0 hL.le hk (Q.lower t) hat (hT₂ ‖t‖ t2)
  have final : ‖(∫ v in Ioi (R2 L r₀), (Real.exp (-(v - a) ^ 2 / 2) : ℂ) * J v) - (S : ℂ) * B‖ ≤
      S * (ε₁ * Amax Z t) + 2 * (S' * (ε₂ * ((K + N) * Amax Z t))) := by
    rw [← hX] at tail
    have := mul_le_mul_of_nonneg_left tail hSp'.le
    rw [← hS, ← hS'] at final0
    refine final0.trans ?_
    linarith
  have e2 : I * (√(2 * Real.pi) : ℝ) * β * Bsum Z d t = (2 * Real.pi : ℂ)⁻¹ * ((S : ℂ) * B) := by
    have : S = √(2 * Real.pi) := by rw [hS]; congr 1; ring
    rw [this, hB]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp
  rw [e2, JJ, ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left final hP0.le).trans ?_
  have e3 : P * (S * (ε₁ * Amax Z t)) = ε / 2 * Amax Z t := by
    rw [hε₁]; field_simp
  have e4 : P * (2 * (S' * (ε₂ * ((K + N) * Amax Z t)))) ≤ ε / 2 * Amax Z t := by
    have e5 : P * (2 * (S' * (ε₂ * ((K + N) * Amax Z t)))) =
        ε / 2 * Amax Z t * ((K + N) / (K + N + 1)) := by
      rw [hε₂]; field_simp; ring
    rw [e5]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  rw [mul_add, e3]; linarith

end InfoTheory.PaperProofs.PolygonalGaussianSupport
