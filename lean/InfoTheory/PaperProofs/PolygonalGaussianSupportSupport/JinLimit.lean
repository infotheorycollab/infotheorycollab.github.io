import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.PoleLimit

/-!
# Limit of the tangential integral, and the half-strip integral (eq:poles)
-/

open Filter Topology Metric Set Complex MeasureTheory
open scoped Interval

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

lemma kin_eq (n : ℝ × ℝ) (g : ℝ × ℝ → ℂ) (z t w : ℂ) :
    kin μ n g z t w = gk w t * qq μ g (fr n z w) := rfl

lemma norm_gk' (w t : ℂ) :
    ‖gk w t‖ = Real.exp (((w.im - t.im) ^ 2 - (w.re - t.re) ^ 2) / 2) := by
  rw [gk, Complex.norm_exp]; congr 1; simp [sq]

lemma gk_differentiable (t : ℂ) : Differentiable ℂ fun w => gk w t := by unfold gk; fun_prop

/-- On and above the ceiling the Gaussian weight is small. -/
lemma gk_high {h : ℝ} {w t : ℂ} (hw : |w.re| ≤ L) (h1 : h ≤ w.im) (h2 : w.im ≤ t.im) :
    ‖gk w t‖ ≤ Real.exp (Et t + L * ‖t‖ - h * t.im + h ^ 2 / 2) := by
  rw [norm_gk', Et_eq]
  refine Real.exp_le_exp.mpr ?_
  have a1 : (w.im - t.im) ^ 2 ≤ (h - t.im) ^ 2 := by nlinarith
  have a2 : w.re * t.re ≤ L * ‖t‖ := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul hw (Complex.abs_re_le_norm _) (abs_nonneg _)
      ((abs_nonneg _).trans hw))
  nlinarith [sq_nonneg w.re]

/-- Near a zero the Gaussian weight is comparable with its value at the zero. -/
lemma gk_near {h ρ : ℝ} {w a t : ℂ} (hw : ‖w‖ ≤ h) (ha : ‖a‖ ≤ h) (hwa : ‖w - a‖ ≤ 2 * ρ) :
    ‖gk w t‖ ≤ ‖gk a t‖ * Real.exp (2 * ρ * ‖t‖ + h ^ 2) := by
  rw [norm_gk, norm_gk, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have a1 : (w * t).re - (a * t).re ≤ 2 * ρ * ‖t‖ := by
    rw [← Complex.sub_re, ← sub_mul]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hwa (norm_nonneg _)
  have a2 : |(w ^ 2).re| ≤ h ^ 2 := (Complex.abs_re_le_norm _).trans (by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw 2)
  have a3 : |(a ^ 2).re| ≤ h ^ 2 := (Complex.abs_re_le_norm _).trans (by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha 2)
  linarith [neg_abs_le (w ^ 2).re, le_abs_self (a ^ 2).re]

lemma norm_Rc {h : ℝ} {w : ℂ} (hw : w ∈ Rc L h) : ‖w‖ ≤ L + h := by
  refine (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add hw.1 ?_)
  rw [abs_of_nonneg hw.2.1]; exact hw.2.2

lemma exists_rho {h : ℝ} {Z : Finset ℂ} (hL : 0 < L)
    (hin : ∀ a ∈ Z, |a.re| < L / 2 ∧ 0 < a.im ∧ a.im < h) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ > 0, 2 * ρ ≤ κ ∧ ∀ w ∈ Rb L h, ∀ a ∈ Z, 2 * ρ ≤ ‖w - a‖ := by
  obtain ⟨g, hg, hgap⟩ := finite_gap Z fun a => min (L / 2) (min a.im (h - a.im))
  refine ⟨min g κ / 2, by positivity, by linarith [min_le_right g κ], fun w hw a ha => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hin a ha
  have h4 := (hgap a ha).resolve_left
    (not_le.mpr (lt_min (by positivity) (lt_min h2 (by linarith))))
  have h5 : g ≤ L / 2 := h4.trans (min_le_left _ _)
  have h6 : g ≤ a.im := h4.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h7 : g ≤ h - a.im := h4.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h8 : g ≤ ‖w - a‖ := by
    rcases hw.2 with h' | h' | h'
    · have b1 := Complex.abs_re_le_norm (w - a)
      rw [Complex.sub_re] at b1
      have b2 := abs_sub_abs_le_abs_sub w.re a.re
      linarith
    · have b1 := (neg_le_abs _).trans (Complex.abs_im_le_norm (w - a))
      rw [Complex.sub_im, h'] at b1; linarith
    · have b1 := (le_abs_self _).trans (Complex.abs_im_le_norm (w - a))
      rw [Complex.sub_im, h'] at b1; linarith
  linarith [min_le_left g κ]

lemma tail_small {C C' κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ T₁ : ℝ, 0 ≤ T₁ ∧ ∀ x ≥ T₁, C * Real.exp (-(κ * x)) + C' * ((1 + x) * Real.exp (-x)) ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => C * Real.exp (-(κ * x))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul _
  have h2 : Tendsto (fun x : ℝ => (1 + x) * Real.exp (-x)) atTop (𝓝 (0 + 0)) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.add
      (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
        Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0))
    refine this.congr fun x => ?_
    ring
  have h3 := h1.add (h2.const_mul C')
  rw [mul_zero, add_zero, mul_zero, add_zero] at h3
  obtain ⟨T₁, hT⟩ := eventually_atTop.mp ((h3.eventually (gt_mem_nhds hε)).mono fun x hx => hx.le)
  exact ⟨max T₁ 0, le_max_right _ _, fun x hx => hT x ((le_max_left _ _).trans hx)⟩

/-- The boundary integral of the actual integrand converges to the residue sum. -/
lemma RI_limit (H : Hull μ V) (hμ : Bdd μ r) (T : Tube μ V L r₀) {n : ℝ × ℝ}
    (hn : n ∈ edges V) {h : ℝ} {Z : Finset ℂ} {d : ℂ → ℕ} {C₁ : ℝ} (Q : Ceil μ V L n h Z d C₁)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |g x| ≤ C) {α β : ℝ}
    (hlin : ∀ x, g x = α * dot n x + β * dot (tr n) x) {κ : ℝ} (hκ : 0 < κ) :
    ∃ κ' > 0, ∃ C₃ ≥ 0, ∃ X₀, ∀ z t : ℂ, X₀ ≤ z.re → κ * ‖t‖ ≤ z.re →
      ‖RI L h (kin μ n (fun x => (g x : ℂ)) z t) - 2 * Real.pi * I * β * Bsum Z d t‖ ≤
        C₃ * Real.exp (-(κ' * ‖t‖)) * Amax Z t := by
  have hL := T.Lpos
  have hhp := Q.hpos
  -- a preliminary value of `δ` fixes the radius
  obtain ⟨δ, hδ, happ⟩ := edge_approx H hμ
  have hquot : ∀ ρ > 0, ∃ C₂ ≥ 0, ∃ X₀, ∀ z : ℂ, X₀ ≤ z.re →
      ∀ w ∈ Kaway L h Z ρ, MM μ (fr n z w) ≠ 0 ∧
        ‖qq μ (fun x => (g x : ℂ)) (fr n z w) - DD μ V n g w / DD μ V n (fun _ => 1) w‖ ≤
          C₂ * Real.exp (-(δ * z.re)) := fun ρ hρ => quot_approx' hμ hδ happ T hn Q hρ hg hC0 hC
  obtain ⟨ρ, hρ, hρκ, hρb⟩ := exists_rho (h := h) hL Q.inside (κ := δ * κ / 2) (by positivity)
  obtain ⟨C₂, hC₂, X₀, hX⟩ := hquot ρ hρ
  obtain ⟨η, hη, h0, h1⟩ := exists_eta Z hρ
  obtain ⟨K', hK'⟩ := (isCompact_Rc L h).exists_bound_of_continuousOn
    ((hη.continuous_fderiv one_ne_zero).continuousOn)
  set K := max K' 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : ∀ w ∈ Rc L h, ‖fderiv ℝ η w‖ ≤ K := fun w hw => (hK' w hw).trans (le_max_left _ _)
  have hg' : Continuous fun x : ℝ × ℝ => (g x : ℂ) := Complex.continuous_ofReal.comp hg
  have hC' : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(g x : ℂ)‖ ≤ C := fun x hx => by
    rw [Complex.norm_real]; exact hC x hx
  refine ⟨δ * κ / 2, by positivity,
    2 * K * (C₂ * Real.exp ((L + h) ^ 2)) * h * (2 * L), by positivity, X₀, fun z t hz hzt => ?_⟩
  set D := DD μ V n fun _ => 1 with hD
  set Dg := DD μ V n g with hDg
  have hDd : Differentiable ℂ D := DD_differentiable _ _
  have hDgd : Differentiable ℂ Dg := DD_differentiable _ _
  have hDne : ∀ w ∈ Kaway L h Z ρ, D w ≠ 0 := fun w hw h0 => by
    have := hw.2 w ((Q.zeros w hw.1).mp h0)
    rw [sub_self, norm_zero] at this; linarith
  have hbK : Rb L h ⊆ Kaway L h Z ρ := fun w hw =>
    ⟨hw.1, fun a ha => by linarith [hρb w hw a ha]⟩
  set k : ℂ → ℂ := fun w => gk w t * (qq μ (fun x => (g x : ℂ)) (fr n z w) - Dg w / D w) with hk
  have hkd : ∀ w ∈ Kaway L h Z ρ, DifferentiableAt ℂ k w := fun w hw => by
    have a1 : DifferentiableAt ℂ (qq μ fun x => (g x : ℂ)) (fr n z w) :=
      (qq_deriv hμ hg' hC' (hX z hz w hw).1).differentiableAt
    have a2 : DifferentiableAt ℂ (fun w => fr n z w) w := by unfold fr; fun_prop
    have a3 : DifferentiableAt ℂ (fun w => qq μ (fun x => (g x : ℂ)) (fr n z w)) w := a1.comp w a2
    exact (gk_differentiable t w).mul (a3.sub ((hDgd w).div (hDd w) (hDne w hw)))
  have hA := Amax_pos Q.ne t
  have hy : Real.exp (-(δ * z.re)) ≤ Real.exp (-(δ * κ * ‖t‖)) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hzt hδ.le
    linarith
  have hS : ∀ w ∈ Kaway L h Z ρ, (∃ a ∈ Z, ‖w - a‖ ≤ 2 * ρ) →
      ‖k w‖ ≤ Amax Z t * Real.exp (δ * κ / 2 * ‖t‖ + (L + h) ^ 2) *
        (C₂ * Real.exp (-(δ * κ * ‖t‖))) := by
    rintro w hw ⟨a, ha, hwa⟩
    rw [hk]
    simp only
    rw [norm_mul]
    have haR : a ∈ Rc L h := ⟨by linarith [(Q.inside a ha).1], (Q.inside a ha).2.1.le,
      (Q.inside a ha).2.2.le⟩
    refine mul_le_mul ((gk_near (norm_Rc hw.1) (norm_Rc haR) hwa).trans ?_)
      ((hX z hz w hw).2.trans (mul_le_mul_of_nonneg_left hy hC₂)) (norm_nonneg _) (by positivity)
    refine mul_le_mul (le_Amax ha t) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hA.le
    have := mul_le_mul_of_nonneg_right hρκ (norm_nonneg t)
    linarith
  have key := RI_eta hL.le hhp.le Z hη h0 h1 hK0 hK hkd (by positivity) hS hρb
  -- the limit integrand
  have hP : RI L h (fun w => gk w t * (Dg w / D w)) = 2 * Real.pi * I * β * Bsum Z d t := by
    have e : ∀ w ∈ Rb L h, gk w t * (Dg w / D w) =
        (α * hh V n : ℂ) * gk w t + β * (gk w t * (deriv D w / D w)) := fun w hw => by
      have := hDne w (hbK hw)
      rw [hDg, DD_linear hlin w, ← hD]; field_simp
    have c1 : ContinuousOn (fun w => (α * hh V n : ℂ) * gk w t) (Rb L h) :=
      (((gk_differentiable t).const_mul _).continuous).continuousOn
    have c2 : ContinuousOn (fun w => (β : ℂ) * (gk w t * (deriv D w / D w))) (Rb L h) :=
      continuousOn_const.mul ((gk_differentiable t).continuous.continuousOn.mul
        (hDd.deriv.continuous.continuousOn.div hDd.continuous.continuousOn
          fun w hw => hDne w (hbK hw)))
    rw [RI_congr hL.le hhp.le e, RI_add hL.le hhp.le c1 c2, RI_const_mul, RI_const_mul,
      RI_zero hL.le hhp.le (gk_differentiable t).differentiableOn, Q.res _ (gk_differentiable t),
      Bsum]
    ring
  have hsum : RI L h (kin μ n (fun x => (g x : ℂ)) z t) =
      RI L h k + RI L h (fun w => gk w t * (Dg w / D w)) := by
    rw [← RI_add hL.le hhp.le (fun w hw => (hkd w (hbK hw)).continuousAt.continuousWithinAt)]
    · exact RI_congr hL.le hhp.le fun w _ => by rw [kin_eq, hk]; ring
    · exact (gk_differentiable t).continuous.continuousOn.mul
        (hDgd.continuous.continuousOn.div hDd.continuous.continuousOn
          fun w hw => hDne w (hbK hw))
  rw [hsum, hP, add_sub_cancel_right]
  refine key.trans (le_of_eq ?_)
  have e1 : Real.exp (δ * κ / 2 * ‖t‖ + (L + h) ^ 2) * Real.exp (-(δ * κ * ‖t‖)) =
      Real.exp ((L + h) ^ 2) * Real.exp (-(δ * κ / 2 * ‖t‖)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  linear_combination (2 * K * Amax Z t * C₂ * h * (2 * L)) * e1

/-- **Limit of the tangential integral.** -/
theorem Jin_limit (H : Hull μ V) (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) {n : ℝ × ℝ}
    (hn : n ∈ edges V) {h : ℝ} {Z : Finset ℂ} {d : ℂ → ℕ} {C₁ : ℝ} (Q : Ceil μ V L n h Z d C₁)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |g x| ≤ C) {α β : ℝ}
    (hlin : ∀ x, g x = α * dot n x + β * dot (tr n) x) {κ : ℝ} (hκ : 0 < κ) {ε : ℝ}
    (hε : 0 < ε) : ∃ T₁, ∀ z t : ℂ, T₁ ≤ ‖t‖ → ‖t‖ / 2 ≤ t.im → κ * ‖t‖ ≤ z.re →
      ‖Jin μ c n (fun x => (g x : ℂ)) z t - 2 * Real.pi * I * β * Bsum Z d t‖ ≤
        ε * Amax Z t := by
  have hL := T.Lpos
  have hhp := Q.hpos
  obtain ⟨κ', hκ', C₃, hC₃, X₀, hRI⟩ := RI_limit H hμ T hn Q hg hC0 hC hlin hκ
  obtain ⟨δ, hδ, happ⟩ := edge_approx H hμ
  -- bound for the quotient at the ceiling
  obtain ⟨ρ, hρ, -, hρb⟩ := exists_rho (h := h) hL Q.inside one_pos
  obtain ⟨C₂, hC₂, X₁, hX⟩ := quot_approx' hμ hδ happ T hn Q hρ hg hC0 hC
  have hbK : Rb L h ⊆ Kaway L h Z ρ := fun w hw =>
    ⟨hw.1, fun a ha => by linarith [hρb w hw a ha]⟩
  set D := DD μ V n fun _ => 1 with hD
  set Dg := DD μ V n g with hDg
  have hDd : Differentiable ℂ D := DD_differentiable _ _
  have hDgd : Differentiable ℂ Dg := DD_differentiable _ _
  have hDne : ∀ w ∈ Kaway L h Z ρ, D w ≠ 0 := fun w hw h0 => by
    have := hw.2 w ((Q.zeros w hw.1).mp h0)
    rw [sub_self, norm_zero] at this; linarith
  obtain ⟨B', hB'⟩ := (isCompact_Kaway L h Z ρ).exists_bound_of_continuousOn
    (hDgd.continuous.continuousOn.div hDd.continuous.continuousOn hDne)
  set C₄ := max (B' + C₂) (2 * C) with hC4
  have hC40 : 0 ≤ C₄ := (by positivity : 0 ≤ 2 * C).trans (le_max_right _ _)
  have hg' : Continuous fun x : ℝ × ℝ => (g x : ℂ) := Complex.continuous_ofReal.comp hg
  have hC' : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(g x : ℂ)‖ ≤ C := fun x hx => by
    rw [Complex.norm_real]; exact hC x hx
  set C₅ := C₄ * Real.exp (C₁ + h ^ 2 / 2) * (2 * L + 2) with hC5
  obtain ⟨T₂, hT₂0, hT₂⟩ := tail_small (C := C₃) (C' := C₅) hκ' hε
  set X := max (max X₀ X₁) (max (R2 L r₀) 0) with hXd
  refine ⟨max (max T₂ (X / κ)) (2 * h), fun z t ht hti hzt => ?_⟩
  have t1 : T₂ ≤ ‖t‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have t2 : X ≤ z.re := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
    rw [div_le_iff₀' hκ] at this; exact this.trans hzt
  have t3 : h ≤ t.im := by linarith [(le_max_right _ _).trans ht]
  have x0 : X₀ ≤ z.re := ((le_max_left _ _).trans (le_max_left _ _)).trans t2
  have x1 : X₁ ≤ z.re := ((le_max_right _ _).trans (le_max_left _ _)).trans t2
  have x2 : R2 L r₀ ≤ z.re := ((le_max_left _ _).trans (le_max_right _ _)).trans t2
  have x3 : 0 ≤ z.re := ((le_max_right _ _).trans (le_max_right _ _)).trans t2
  have hA := Amax_pos Q.ne t
  have hn0 := norm_nonneg t
  rw [Jin_split hμ T c hn hg' hC' x2 hhp.le t3]
  -- the pieces above the ceiling
  set Y := C₄ * Real.exp (C₁ + h ^ 2 / 2) * (Real.exp (-‖t‖) * Amax Z t) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYb : ∀ w : ℂ, |w.re| ≤ L → h ≤ w.im → w.im ≤ t.im →
      ‖qq μ (fun x => (g x : ℂ)) (fr n z w)‖ ≤ C₄ → ‖kin μ n (fun x => (g x : ℂ)) z t w‖ ≤ Y := by
    intro w h1 h2 h3 h4
    rw [kin_eq, norm_mul]
    have e1 := gk_high h1 h2 h3
    have e2 : Real.exp (Et t + L * ‖t‖ - h * t.im + h ^ 2 / 2) ≤
        Real.exp (C₁ + h ^ 2 / 2) * (Real.exp (-‖t‖) * Amax Z t) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Q.lower t)
        (Real.exp_nonneg _)) (Real.exp_nonneg _))
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hti hhp.le
      have := mul_le_mul_of_nonneg_right Q.high hn0
      nlinarith
    calc _ ≤ Real.exp (C₁ + h ^ 2 / 2) * (Real.exp (-‖t‖) * Amax Z t) * C₄ :=
          mul_le_mul (e1.trans e2) h4 (norm_nonneg _) (by positivity)
      _ = Y := by rw [hY]; ring
  have p1 : ‖∫ x in (-L)..L, kin μ n (fun x => (g x : ℂ)) z t (x + h * I)‖ ≤ Y * (2 * L) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Y) fun x hx => ?_).trans
      (le_of_eq (by rw [abs_of_nonneg (by linarith)]; ring))
    rw [uIoc_of_le (by linarith)] at hx
    have hw : (x + h * I : ℂ) ∈ Rb L h := (side_mem hL.le hhp.le).2.1 x (by
      rw [uIcc_of_le (by linarith)]; exact ⟨hx.1.le, hx.2⟩)
    refine hYb _ hw.1.1 (by simp) (by simpa using t3) ?_
    refine le_trans ?_ (le_max_left _ _)
    have a1 := (hX z x1 _ (hbK hw)).2
    have a2 : ‖Dg (x + h * I) / D (x + h * I)‖ ≤ B' := hB' _ (hbK hw)
    have a3 : C₂ * Real.exp (-(δ * z.re)) ≤ C₂ :=
      mul_le_of_le_one_right hC₂ (Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hδ.le x3; linarith))
    have a4 := norm_le_norm_add_norm_sub' (qq μ (fun x => (g x : ℂ)) (fr n z (x + h * I)))
      (Dg (x + h * I) / D (x + h * I))
    linarith
  have side : ∀ b : ℂ, |b.re| = L → b.im = 0 →
      ‖∫ y in h..t.im, kin μ n (fun x => (g x : ℂ)) z t (b + y * I)‖ ≤ Y * ‖t‖ := by
    intro b hb hbi
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Y) fun y hy => ?_).trans ?_
    · rw [uIoc_of_le t3] at hy
      have r1 : (b + y * I).re = b.re := by simp
      have r2 : (b + y * I).im = y := by simp [hbi]
      refine hYb _ (by rw [r1, hb]) (by rw [r2]; exact hy.1.le) (by rw [r2]; exact hy.2) ?_
      refine le_trans ?_ (le_max_right _ _)
      exact qq_le hμ (strip_good T hn x2 (by rw [r1, hb]; linarith)
        (Or.inr (by rw [r1, hb]; linarith))) hC' hC0
    · refine mul_le_mul_of_nonneg_left ?_ hY0
      rw [abs_of_nonneg (by linarith)]
      linarith [(le_abs_self _).trans (Complex.abs_im_le_norm t)]
  have p2 := side L (by simp [abs_of_pos hL]) (by simp)
  have p3 := side (-L) (by simp [abs_of_pos hL]) (by simp)
  have p0 := hRI z t x0 hzt
  set I1 := ∫ x in (-L)..L, kin μ n (fun x => (g x : ℂ)) z t (x + h * I)
  set I2 := ∫ y in h..t.im, kin μ n (fun x => (g x : ℂ)) z t (L + y * I)
  set I3 := ∫ y in h..t.im, kin μ n (fun x => (g x : ℂ)) z t (-L + y * I)
  set RR := RI L h (kin μ n (fun x => (g x : ℂ)) z t)
  have e : RR + (I1 + I * I2 - I * I3) - 2 * Real.pi * I * β * Bsum Z d t =
      (RR - 2 * Real.pi * I * β * Bsum Z d t) + (I1 + I * I2 - I * I3) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have q1 : ‖I1 + I * I2 - I * I3‖ ≤ Y * (2 * L) + Y * ‖t‖ + Y * ‖t‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add p1 ?_)) ?_)
    · rw [norm_mul, norm_I, one_mul]; exact p2
    · rw [norm_mul, norm_I, one_mul]; exact p3
  have q2 : Y * (2 * L) + Y * ‖t‖ + Y * ‖t‖ ≤
      C₅ * ((1 + ‖t‖) * Real.exp (-‖t‖)) * Amax Z t := by
    have : Y * (2 * L) + Y * ‖t‖ + Y * ‖t‖ ≤ Y * ((2 * L + 2) * (1 + ‖t‖)) := by
      have : 2 * L + ‖t‖ + ‖t‖ ≤ (2 * L + 2) * (1 + ‖t‖) := by nlinarith
      calc _ = Y * (2 * L + ‖t‖ + ‖t‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hY0
    refine this.trans (le_of_eq ?_)
    rw [hY, hC5]; ring
  have q3 := mul_le_mul_of_nonneg_right (hT₂ ‖t‖ t1) hA.le
  rw [add_mul] at q3
  linarith

end InfoTheory.PaperProofs.PolygonalGaussianSupport
