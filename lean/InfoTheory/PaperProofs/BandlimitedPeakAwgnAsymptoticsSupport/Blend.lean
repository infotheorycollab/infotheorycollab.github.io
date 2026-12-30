import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Step

/-! # Gluing a bandlimited signal to `-1` on the left and `+1` on the right -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set
open scoped Topology

/-- Pointwise algebra behind the gluing: `p + q + r = 1` are the weights of `g`, `-1`, `+1`. -/
lemma blend_pointwise {p q r g : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (h1 : p + q + r = 1)
    (hg : |g| ≤ 1) :
    1 - (p * g - q + r) ^ 2
      = p * (1 - g ^ 2) + p * q * (g + 1) ^ 2 + p * r * (1 - g) ^ 2 + 4 * (q * r) := by
  have : p = 1 - q - r := by linarith
  subst this; ring

/-- The least cost is at most the cost of any transition of type slightly above `π`, after
dilation. -/
lemma transitionCost_le_of_type {κ : ℝ} (hκ : 0 ≤ κ) {g : ℝ → ℝ}
    (hB : IsBernstein ((1 + κ) * Real.pi) g) (hb : ∀ t, |g t| ≤ 1) (h0 : Tendsto g atBot (𝓝 (-1)))
    (h1 : Tendsto g atTop (𝓝 1)) (hi : Integrable fun t => 1 - g t ^ 2) :
    transitionCost ≤ (1 + κ) * ∫ t, (1 - g t ^ 2) := by
  have hκ' : 0 < 1 + κ := by linarith
  have hinv : 0 < (1 + κ)⁻¹ := inv_pos.2 hκ'
  have hnn : ∀ d ∈ transitionCosts, 0 ≤ d := by
    rintro d ⟨f, hf, -, rfl⟩
    refine integral_nonneg fun t => ?_
    have := (sq_le_one_iff_abs_le_one _).2 (hf.bound t)
    simp only [Pi.zero_apply]; linarith
  refine csInf_le ⟨0, hnn⟩ ⟨fun t => g ((1 + κ)⁻¹ * t), ⟨?_, fun t => hb _, ?_, ?_⟩, ?_, ?_⟩
  · have h := hB.comp_affine hinv.le 0
    have e : (1 + κ)⁻¹ * ((1 + κ) * Real.pi) = Real.pi := by field_simp
    rw [e] at h; simpa using h
  · exact h0.comp (tendsto_id.const_mul_atBot hinv)
  · exact h1.comp (tendsto_id.const_mul_atTop hinv)
  · exact hi.comp_mul_left' hinv.ne'
  · rw [Measure.integral_comp_mul_left (fun t => 1 - g t ^ 2)]
    rw [inv_inv, abs_of_pos hκ', smul_eq_mul]

/-- The tail function used for the gluing error. -/
noncomputable def tl (β C t : ℝ) : ℝ := C / (1 + β * |t|) ^ 8

/-- The tail function restricted to `|t| ≥ r`. -/
noncomputable def tlOff (β C r t : ℝ) : ℝ := if r ≤ |t| then tl β C t else 0

lemma tl_nonneg {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (t : ℝ) : 0 ≤ tl β C t := by
  unfold tl; positivity

lemma tlOff_nonneg {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (r t : ℝ) : 0 ≤ tlOff β C r t := by
  unfold tlOff; split_ifs; exacts [tl_nonneg hβ hC t, le_rfl]

lemma integrable_tl {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) : Integrable (tl β C) := by
  have h1 : Integrable fun t : ℝ => (1 + (β * t) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' hβ.ne'
  have hc : Continuous (tl β C) := by
    unfold tl
    refine continuous_const.div ?_ fun t => ?_
    · exact (continuous_const.add (continuous_const.mul continuous_abs)).pow 8
    · have h2 : (0 : ℝ) < 1 + β * |t| := by positivity
      exact (pow_pos h2 8).ne'
  refine (h1.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tl_nonneg hβ.le hC t), tl, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hC
  have h2 : 0 ≤ β * |t| := by positivity
  have h3 : (β * t) ^ 2 = (β * |t|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  rw [h3]
  calc 1 + (β * |t|) ^ 2 ≤ (1 + β * |t|) ^ 2 := by nlinarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)

lemma measurable_tlOff (β C r : ℝ) : Measurable (tlOff β C r) := by
  unfold tlOff tl
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop)
    measurable_const

lemma tlOff_le_tl {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (r t : ℝ) : tlOff β C r t ≤ tl β C t := by
  unfold tlOff; split_ifs; exacts [le_rfl, tl_nonneg hβ hC t]

lemma integrable_tlOff {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (r : ℝ) : Integrable (tlOff β C r) :=
  (integrable_tl hβ hC).mono' (measurable_tlOff β C r).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tlOff_nonneg hβ.le hC r t)]
      exact tlOff_le_tl hβ.le hC r t)

lemma tendsto_integral_tlOff {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) :
    Tendsto (fun r => ∫ t, tlOff β C r t) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun r : ℝ => tlOff β C r) (f := fun _ => 0) (tl β C)
    (Eventually.of_forall fun r => (measurable_tlOff β C r).aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tlOff_nonneg hβ.le hC r t)]
      exact tlOff_le_tl hβ.le hC r t)
    (integrable_tl hβ hC)
    (Eventually.of_forall fun t => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |t|] with r hr
      rw [tlOff, if_neg (not_le.2 hr)])
  simpa using h

/-- A junction term is charged to the window or to the tail. -/
lemma junction {S : Set ℝ} {h : ℝ → ℝ} {t v x o : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ho : 0 ≤ o)
    (hin : t ∈ S → x ^ 2 ≤ h t) (hout : t ∉ S → v ≤ o) (hx : x ^ 2 ≤ 4) :
    v * x ^ 2 ≤ S.indicator h t + 4 * o := by
  by_cases hm : t ∈ S
  · rw [indicator_of_mem hm]
    have h1 := mul_le_mul hv1 (hin hm) (sq_nonneg x) zero_le_one
    linarith
  · rw [indicator_of_notMem hm]
    have h1 := mul_le_mul (hout hm) hx (sq_nonneg x) ho
    linarith

/-- Outside the window the tail function is the cut-off tail function. -/
lemma off_window {β C r a t v : ℝ} (hm : t ∉ Icc (a - r) (a + r))
    (hl : t ≤ a → v ≤ tl β C (t - a)) (hr : a ≤ t → v ≤ tl β C (t - a)) :
    v ≤ tlOff β C r (t - a) := by
  have h1 : r ≤ |t - a| := by
    by_contra hc
    have := abs_lt.1 (not_le.1 hc)
    exact hm ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [tlOff, if_pos h1]
  rcases le_total t a with h | h
  exacts [hl h, hr h]

set_option maxHeartbeats 1000000 in
/-- **Gluing lemma.** For every `κ > 0` there are `β, C > 0` such that any bandlimited `g` bounded
by one, nonpositive on `[a - r, a + r]` and nonnegative on `[b - r, b + r]` (disjoint windows), can
be glued to `-1` on the left and `+1` on the right. The glued function has type `(1 + κ) π`, fast
tails, and its cost density is dominated by that of `g` on `[a - r, b + r]`, counted twice in the
windows, plus fixed tails. -/
theorem blend {κ : ℝ} (hκ : 0 < κ) : ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
    ∀ (g : ℝ → ℝ) (a b r : ℝ), IsBernstein Real.pi g → (∀ t, |g t| ≤ 1) → 0 ≤ r →
      a + r ≤ b - r → (∀ t ∈ Icc (a - r) (a + r), g t ≤ 0) →
      (∀ t ∈ Icc (b - r) (b + r), 0 ≤ g t) →
      ∃ f : ℝ → ℝ, IsBernstein ((1 + κ) * Real.pi) f ∧ (∀ t, |f t| ≤ 1) ∧
        (∀ t ≤ a, |f t + 1| ≤ 4 * tl β C (t - a)) ∧ (∀ t, b ≤ t → |f t - 1| ≤ 4 * tl β C (t - b)) ∧
        ∀ t, 1 - f t ^ 2 ≤ (Icc (a - r) (b + r)).indicator (fun t => 1 - g t ^ 2) t
          + (Icc (a - r) (a + r)).indicator (fun t => 1 - g t ^ 2) t
          + (Icc (b - r) (b + r)).indicator (fun t => 1 - g t ^ 2) t
          + 9 * (tlOff β C r (t - a) + tlOff β C r (t - b)) := by
  obtain ⟨w, τ, C, hτ, hC, hwB, hmono, hw0, hw1, hL, hR⟩ := exists_step
  have hpi := Real.pi_pos
  set β := κ * Real.pi / τ with hβ
  have hβ0 : 0 < β := by positivity
  refine ⟨β, C, hβ0, hC, fun g a b r hg hgb hr hab hna hnb => ?_⟩
  set A : ℝ → ℝ := fun t => w (β * (t - a)) with hA
  set B : ℝ → ℝ := fun t => w (β * (t - b)) with hB
  have hba : a ≤ b := by linarith
  have hAB : ∀ t, B t ≤ A t := fun t => hmono (by gcongr)
  have hAL : ∀ t ≤ a, A t ≤ tl β C (t - a) := fun t ht => by
    have := hL (β * (t - a)) (mul_nonpos_of_nonneg_of_nonpos hβ0.le (by linarith))
    rwa [abs_mul, abs_of_pos hβ0] at this
  have hAR : ∀ t, a ≤ t → 1 - A t ≤ tl β C (t - a) := fun t ht => by
    have := hR (β * (t - a)) (mul_nonneg hβ0.le (by linarith))
    rwa [abs_mul, abs_of_pos hβ0] at this
  have hBL : ∀ t ≤ b, B t ≤ tl β C (t - b) := fun t ht => by
    have := hL (β * (t - b)) (mul_nonpos_of_nonneg_of_nonpos hβ0.le (by linarith))
    rwa [abs_mul, abs_of_pos hβ0] at this
  have hBR : ∀ t, b ≤ t → 1 - B t ≤ tl β C (t - b) := fun t ht => by
    have := hR (β * (t - b)) (mul_nonneg hβ0.le (by linarith))
    rwa [abs_mul, abs_of_pos hβ0] at this
  have hA0 : ∀ t, 0 ≤ A t := fun t => hw0 _
  have hA1 : ∀ t, A t ≤ 1 := fun t => hw1 _
  have hB0 : ∀ t, 0 ≤ B t := fun t => hw0 _
  have hB1 : ∀ t, B t ≤ 1 := fun t => hw1 _
  set f : ℝ → ℝ := fun t => (A t - B t) * g t - (1 - A t) + B t with hf
  have hτβ : β * τ = κ * Real.pi := by rw [hβ]; field_simp
  have hAB' : IsBernstein (κ * Real.pi) A := by
    have h := hwB.comp_affine hβ0.le (-(β * a))
    rw [hτβ] at h
    convert h using 2 with t
    simp only [hA]; congr 1; ring
  have hBB' : IsBernstein (κ * Real.pi) B := by
    have h := hwB.comp_affine hβ0.le (-(β * b))
    rw [hτβ] at h
    convert h using 2 with t
    simp only [hB]; congr 1; ring
  have hk0 : 0 ≤ κ * Real.pi := by positivity
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := (hAB'.add (hBB'.const_mul (-1))).mul hg
    have h2 := (hAB'.add hBB').add ((IsBernstein.const (-1)).mono hk0)
    have h3 := h1.add (h2.mono (τ' := κ * Real.pi + Real.pi) (by linarith))
    convert h3 using 1
    · ring
    · funext t; simp only [hf]; ring
  · intro t
    have h1 := abs_le.1 (hgb t)
    have h2 := hAB t; have h3 := hA1 t; have h4 := hB0 t
    rw [abs_le]; constructor <;> simp only [hf] <;> nlinarith
  · intro t ht
    have h1 := abs_le.1 (hgb t)
    have h2 := hAB t; have h4 := hB0 t; have h5 := hAL t ht
    have h6 : f t + 1 = (A t - B t) * g t + A t + B t := by simp only [hf]; ring
    rw [h6, abs_le]; constructor <;> nlinarith
  · intro t ht
    have h1 := abs_le.1 (hgb t)
    have h2 := hAB t; have h3 := hA1 t; have h5 := hBR t ht
    have h6 : f t - 1 = (A t - B t) * g t - (1 - A t) - (1 - B t) := by simp only [hf]; ring
    rw [h6, abs_le]; constructor <;> nlinarith
  · intro t
    have hgt := hgb t
    have h1 := abs_le.1 hgt
    have hh0 : 0 ≤ 1 - g t ^ 2 := by have := (sq_le_one_iff_abs_le_one _).2 hgt; linarith
    have hh1 : 1 - g t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (g t)]
    have ha0 := hA0 t; have ha1 := hA1 t; have hb0 := hB0 t; have hb1 := hB1 t; have hab' := hAB t
    have hO1 := tlOff_nonneg hβ0.le hC.le r (t - a)
    have hO2 := tlOff_nonneg hβ0.le hC.le r (t - b)
    have key := blend_pointwise (p := A t - B t) (q := 1 - A t) (r := B t) (g := g t)
      (by linarith) (by linarith) hb0 (by ring) hgt
    have hft : f t = (A t - B t) * g t - (1 - A t) + B t := rfl
    rw [hft, key]
    -- the term of `g` itself
    have T1 : (A t - B t) * (1 - g t ^ 2)
        ≤ (Icc (a - r) (b + r)).indicator (fun t => 1 - g t ^ 2) t
          + (tlOff β C r (t - a) + tlOff β C r (t - b)) := by
      by_cases hmem : t ∈ Icc (a - r) (b + r)
      · rw [indicator_of_mem hmem]
        have : (A t - B t) * (1 - g t ^ 2) ≤ 1 * (1 - g t ^ 2) := by gcongr; linarith
        linarith
      · rw [indicator_of_notMem hmem, zero_add]
        have h7 : (A t - B t) * (1 - g t ^ 2) ≤ (A t - B t) * 1 := by
          gcongr
        rcases lt_or_ge t (a - r) with hlt | hge
        · have h8 : tlOff β C r (t - a) = tl β C (t - a) := by
            rw [tlOff, if_pos]; rw [abs_of_nonpos (by linarith)]; linarith
          have := hAL t (by linarith)
          rw [h8]; linarith
        · have hgt' : b + r < t := by
            by_contra hc; exact hmem ⟨hge, not_lt.1 hc⟩
          have h8 : tlOff β C r (t - b) = tl β C (t - b) := by
            rw [tlOff, if_pos]; rw [abs_of_nonneg (by linarith)]; linarith
          have := hBR t (by linarith)
          rw [h8]; linarith
    -- the left junction
    have T2 : (A t - B t) * (1 - A t) * (g t + 1) ^ 2
        ≤ (Icc (a - r) (a + r)).indicator (fun t => 1 - g t ^ 2) t + 4 * tlOff β C r (t - a) := by
      have hv0 : 0 ≤ (A t - B t) * (1 - A t) := mul_nonneg (by linarith) (by linarith)
      refine junction hv0 (mul_le_one₀ (by linarith) (by linarith) (by linarith)) hO1 (fun hm => ?_)
        (fun hm => off_window hm (fun ht => ?_) fun ht => ?_) (by nlinarith)
      · have := hna t hm; nlinarith
      · refine le_trans ?_ (hAL t ht)
        calc (A t - B t) * (1 - A t) ≤ A t * 1 :=
              mul_le_mul (by linarith) (by linarith) (by linarith) ha0
          _ = A t := mul_one _
      · refine le_trans ?_ (hAR t ht)
        exact mul_le_of_le_one_left (by linarith) (by linarith)
    -- the right junction
    have T3 : (A t - B t) * B t * (1 - g t) ^ 2
        ≤ (Icc (b - r) (b + r)).indicator (fun t => 1 - g t ^ 2) t + 4 * tlOff β C r (t - b) := by
      have hv0 : 0 ≤ (A t - B t) * B t := mul_nonneg (by linarith) hb0
      refine junction hv0 (mul_le_one₀ (by linarith) hb0 hb1) hO2 (fun hm => ?_)
        (fun hm => off_window hm (fun ht => ?_) fun ht => ?_) (by nlinarith)
      · have := hnb t hm; nlinarith
      · refine le_trans ?_ (hBL t ht)
        exact mul_le_of_le_one_left hb0 (by linarith)
      · refine le_trans ?_ (hBR t ht)
        calc (A t - B t) * B t ≤ (1 - B t) * 1 := mul_le_mul (by linarith) hb1 hb0 (by linarith)
          _ = 1 - B t := mul_one _
    -- the cross term
    have T4 : (1 - A t) * B t ≤ tlOff β C r (t - a) + tlOff β C r (t - b) := by
      rcases le_total t (b - r) with hle | hge
      · have h8 : tlOff β C r (t - b) = tl β C (t - b) := by
          rw [tlOff, if_pos]; rw [abs_of_nonpos (by linarith)]; linarith
        have := hBL t (by linarith)
        rw [h8]; nlinarith
      · have h8 : tlOff β C r (t - a) = tl β C (t - a) := by
          rw [tlOff, if_pos]; rw [abs_of_nonneg (by linarith)]; linarith
        have := hAR t (by linarith)
        rw [h8]; nlinarith
    linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
