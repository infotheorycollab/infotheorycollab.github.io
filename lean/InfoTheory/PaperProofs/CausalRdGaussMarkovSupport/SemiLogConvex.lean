import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.TruncSymm
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.OrthoCov

/-!
# Extremal entropy of semi-log-convex densities on convex sets
-/

open MeasureTheory Filter Real
open scoped Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov
namespace TG

/-! ### Gaussian-weighted integrability -/

lemma integrable_mul_w {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C c : ℝ}
    (h : ∀ x, |f x| ≤ C * exp (c * |x|)) : Integrable (fun x => f x * w x) := by
  have hg := (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul (|C| * exp (c ^ 2))
  refine hg.mono' (hf.mul continuous_w.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (w_pos x)]
  have h1 : exp (c * |x|) * w x ≤ exp (c ^ 2) * exp (-(1 / 4) * x ^ 2) := by
    unfold w; rw [← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have := sq_abs x
    nlinarith [sq_nonneg (c - |x| / 2)]
  calc |f x| * w x ≤ |C| * exp (c * |x|) * w x := by
        refine mul_le_mul_of_nonneg_right ((h x).trans ?_) (w_pos x).le
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le
    _ = |C| * (exp (c * |x|) * w x) := by ring
    _ ≤ |C| * (exp (c ^ 2) * exp (-(1 / 4) * x ^ 2)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := by ring

lemma integrable_w : Integrable w := by
  have := integrable_mul_w (f := fun _ => 1) aestronglyMeasurable_const (C := 1) (c := 0)
    (fun x => by simp)
  simpa using this

lemma integrable_x_w : Integrable fun x => x * w x := by
  refine integrable_mul_w (by fun_prop) (C := 1) (c := 1) fun x => ?_
  have := add_one_le_exp |x|
  rw [one_mul, one_mul]; linarith

lemma integrable_sq_w : Integrable fun x => x ^ 2 * w x := by
  refine integrable_mul_w (by fun_prop) (C := 2) (c := 1) fun x => ?_
  have := quadratic_le_exp_of_nonneg (abs_nonneg x)
  rw [one_mul, abs_pow]; nlinarith [abs_nonneg x]

/-! ### Truncation to an arbitrary convex set -/

noncomputable def ZS (S : Set ℝ) : ℝ := ∫ x in S, w x
noncomputable def mS (S : Set ℝ) : ℝ := (∫ x in S, x * w x) / ZS S
noncomputable def vS (S : Set ℝ) : ℝ := (∫ x in S, x ^ 2 * w x) / ZS S - mS S ^ 2

lemma ZS_pos {S : Set ℝ} (h : volume S ≠ 0) : 0 < ZS S := by
  unfold ZS
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (w_pos x).le)
    integrable_w.integrableOn]
  have : Function.support w = Set.univ := by ext x; simp [(w_pos x).ne']
  rw [this, Set.univ_inter]; exact pos_iff_ne_zero.2 h

/-- A bounded convex set of positive measure is an interval up to a null set. -/
lemma convex_bdd {S : Set ℝ} (hS : Convex ℝ S) (h : volume S ≠ 0) {n : ℝ} (hn : S ⊆ Set.Icc (-n) n) :
    ∃ a b, a < b ∧ S =ᵐ[volume] Set.Ioc a b := by
  have hne : S.Nonempty := nonempty_of_measure_ne_zero h
  have bb : BddBelow S := ⟨-n, fun x hx => (hn hx).1⟩
  have ba : BddAbove S := ⟨n, fun x hx => (hn hx).2⟩
  have h1 : Set.Ioo (sInf S) (sSup S) ⊆ S :=
    IsConnected.Ioo_csInf_csSup_subset ⟨hne, hS.isPreconnected⟩ bb ba
  have h2 : S ⊆ Set.Icc (sInf S) (sSup S) := fun x hx => ⟨csInf_le bb hx, le_csSup ba hx⟩
  refine ⟨sInf S, sSup S, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    refine h (measure_mono_null h2 ?_)
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
  · refine ae_eq_set.2 ⟨measure_mono_null (t := {sInf S}) ?_ (measure_singleton _),
      measure_mono_null (t := {sSup S}) ?_ (measure_singleton _)⟩
    · rintro x ⟨hx, hx'⟩
      have h3 := h2 hx
      by_contra hne'
      exact hx' ⟨lt_of_le_of_ne h3.1 (Ne.symm hne'), h3.2⟩
    · rintro x ⟨hx, hx'⟩
      by_contra hne'
      exact hx' (h1 ⟨hx.1, lt_of_le_of_ne hx.2 hne'⟩)

/-- **Symmetric maximizer for arbitrary convex truncation sets.** -/
theorem FS_le_symm {γ L₀ : ℝ} (h0 : 0 < L₀) (hγ : γ * (L₀ ^ 2 - vL L₀) = 1) {S : Set ℝ}
    (hS : Convex ℝ S) (hSm : MeasurableSet S) (h : volume S ≠ 0) :
    log (ZS S) + mS S ^ 2 / 2 - γ * vS S ≤ log (ZL L₀) - γ * vL L₀ := by
  set T : ℕ → Set ℝ := fun n => S ∩ Set.Icc (-(n : ℝ)) n with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n => hSm.inter measurableSet_Icc
  have hmono : Monotone T := by
    intro m n hmn x hx
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hU : ⋃ n, T n = S := by
    ext x; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨n, hn⟩ => hn.1, fun hx => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, hx, (abs_le.1 hn).1, (abs_le.1 hn).2⟩
  have lim : ∀ {f : ℝ → ℝ}, Integrable f → Tendsto (fun n => ∫ x in T n, f x) atTop (𝓝 (∫ x in S, f x)) := by
    intro f hf
    have := tendsto_setIntegral_of_monotone (μ := volume) hTm hmono (f := f) hf.integrableOn
    rwa [hU] at this
  have hZ := ZS_pos h
  have l0 := lim integrable_w
  have l1 := (lim integrable_x_w).div l0 hZ.ne'
  have l2 := ((lim integrable_sq_w).div l0 hZ.ne').sub (l1.pow 2)
  have lF := ((l0.log hZ.ne').add ((l1.pow 2).div_const 2)).sub (l2.const_mul γ)
  refine le_of_tendsto lF ?_
  have hpos : ∀ᶠ n in atTop, volume (T n) ≠ 0 := by
    have := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hU] at this
    exact this.eventually_ne h
  filter_upwards [hpos] with n hn
  obtain ⟨a, b, hab, hae⟩ := convex_bdd (hS.inter (convex_Icc _ _)) hn (n := n) Set.inter_subset_right
  have e : ∀ f : ℝ → ℝ, ∫ x in T n, f x = ∫ x in a..b, f x := by
    intro f
    rw [intervalIntegral.integral_of_le hab.le]
    exact setIntegral_congr_set hae
  have h1 := F_le_symm h0 hγ hab
  refine le_trans (le_of_eq ?_) h1
  simp only [e, Pi.div_apply, Pi.pow_apply]
  rw [int_w1, int_w2]
  change log (Z a b) + ((w a - w b) / Z a b) ^ 2 / 2
    - γ * ((Z a b + a * w a - b * w b) / Z a b - ((w a - w b) / Z a b) ^ 2) = _
  have hZ' := (Z_pos hab).ne'
  unfold F va mu
  field_simp
  ring

/-! ### Exponential tilting -/

noncomputable def tiltG (S : Set ℝ) (m θ : ℝ) : ℝ := ∫ x in S, (x - m) * exp (θ * (x - m)) * w x

lemma tilt_bound (m θ x : ℝ) : |(x - m) * exp (θ * (x - m))|
    ≤ exp ((|θ| + 1) * |m|) * exp ((|θ| + 1) * |x|) := by
  have h1 : |x - m| ≤ exp |x - m| := by linarith [add_one_le_exp |x - m|]
  have h2 : θ * (x - m) ≤ |θ| * |x - m| := by rw [← abs_mul]; exact le_abs_self _
  have h3 : |x - m| ≤ |m| + |x| := by
    have := abs_sub x m; linarith
  rw [abs_mul, abs_of_pos (exp_pos _), ← exp_add]
  calc |x - m| * exp (θ * (x - m)) ≤ exp |x - m| * exp (|θ| * |x - m|) := by gcongr
    _ = exp ((|θ| + 1) * |x - m|) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := by
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ |θ| + 1)
      linarith

lemma integrable_tilt (m θ : ℝ) : Integrable fun x => (x - m) * exp (θ * (x - m)) * w x :=
  integrable_mul_w (by fun_prop) (tilt_bound m θ)

lemma continuous_tiltG (S : Set ℝ) (m : ℝ) : Continuous (tiltG S m) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  unfold tiltG
  refine continuousAt_of_dominated
    (bound := fun x => exp ((|θ₀| + 1 + 1) * |m|) * exp ((|θ₀| + 1 + 1) * |x|) * w x) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun θ => (integrable_tilt m θ).integrableOn.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds θ₀ one_pos] with θ hθ
    refine Eventually.of_forall fun x => ?_
    have h1 : |θ| ≤ |θ₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hθ
      have := abs_sub_abs_le_abs_sub θ θ₀; linarith
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (w_pos x)]
    refine mul_le_mul_of_nonneg_right ((tilt_bound m θ x).trans ?_) (w_pos x).le
    gcongr
  · refine (integrable_mul_w (f := fun x => exp ((|θ₀| + 1 + 1) * |m|) * exp ((|θ₀| + 1 + 1) * |x|))
      (by fun_prop) (C := exp ((|θ₀| + 1 + 1) * |m|)) (c := |θ₀| + 1 + 1) fun x => ?_).integrableOn
    rw [abs_of_pos (by positivity)]
  · exact Eventually.of_forall fun x => by fun_prop

lemma tilt_nonneg {S : Set ℝ} (hSm : MeasurableSet S) {m : ℝ} (h : volume (S ∩ Set.Ioi m) ≠ 0) :
    ∃ θ, 0 ≤ tiltG S m θ := by
  -- a point `c > m` with mass beyond it
  obtain ⟨n, hn⟩ : ∃ n : ℕ, volume (S ∩ Set.Ioi (m + 1 / ((n : ℝ) + 1))) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    refine h (measure_mono_null (t := ⋃ n : ℕ, S ∩ Set.Ioi (m + 1 / ((n : ℝ) + 1))) ?_
      (measure_iUnion_null hcon))
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (show m < x from hx.2))
    exact Set.mem_iUnion.2 ⟨n, hx.1, by show m + 1 / ((n : ℝ) + 1) < x; linarith⟩
  set e := 1 / ((n : ℝ) + 1) with he
  have he0 : 0 < e := by positivity
  set A := S ∩ Set.Ioi (m + e) with hA
  have hAm : MeasurableSet A := hSm.inter measurableSet_Ioi
  have hZA := ZS_pos hn
  set C := ∫ x, |x - m| * w x with hC
  have iC : Integrable fun x => |x - m| * w x := by
    have := (integrable_tilt m 0).norm
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [abs_mul, abs_of_pos (w_pos x)]
  have hC0 : 0 ≤ C := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (w_pos x).le
  set θ := C / (e * e * ZS A) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  refine ⟨θ, ?_⟩
  -- pointwise lower bound
  have hpt : ∀ x, A.indicator (fun x => θ * e * e * w x) x - |x - m| * w x
      ≤ (x - m) * exp (θ * (x - m)) * w x := by
    intro x
    have hw := w_pos x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hxe : e < x - m := by have : m + e < x := hx.2; linarith
      have h1 : θ * e ≤ exp (θ * (x - m)) := by
        have := add_one_le_exp (θ * (x - m)); nlinarith
      have h2 : e * (θ * e) ≤ (x - m) * exp (θ * (x - m)) :=
        mul_le_mul hxe.le h1 (by positivity) (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2 hw.le
      have h4 := mul_nonneg (abs_nonneg (x - m)) hw.le
      linarith
    · rw [Set.indicator_of_notMem hx]
      rcases le_total 0 (x - m) with h1 | h1
      · have h4 := mul_nonneg (abs_nonneg (x - m)) hw.le
        have : 0 ≤ (x - m) * exp (θ * (x - m)) * w x := by positivity
        linarith
      · have h2 : exp (θ * (x - m)) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hθ0 h1)
        have h3 : (x - m) * 1 ≤ (x - m) * exp (θ * (x - m)) := mul_le_mul_of_nonpos_left h2 h1
        rw [abs_of_nonpos h1]
        have := mul_le_mul_of_nonneg_right h3 hw.le
        linarith
  have iA : Integrable (A.indicator fun x => θ * e * e * w x) :=
    (integrable_w.const_mul _).indicator hAm
  have h1 : ∫ x in S, (A.indicator (fun x => θ * e * e * w x) x - |x - m| * w x) ≤ tiltG S m θ :=
    setIntegral_mono (iA.sub iC).integrableOn (integrable_tilt m θ).integrableOn hpt
  refine le_trans ?_ h1
  rw [integral_sub iA.integrableOn iC.integrableOn, setIntegral_indicator hAm,
    show S ∩ A = A from Set.inter_eq_right.2 Set.inter_subset_left, integral_const_mul]
  have h2 : ∫ x in S, |x - m| * w x ≤ C :=
    setIntegral_le_integral iC (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (w_pos x).le)
  change 0 ≤ θ * e * e * ZS A - _
  have h3 : θ * e * e * ZS A = C := by rw [hθ]; field_simp
  linarith

lemma tilt_reflect (S : Set ℝ) (m θ : ℝ) :
    tiltG ((fun x => -x) ⁻¹' S) (-m) θ = -tiltG S m (-θ) := by
  unfold tiltG
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x => (x - m) * exp (-θ * (x - m)) * w x) S
  rw [← h, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [w_neg]
  rw [show θ * (x - -m) = -θ * (-x - m) by ring]; ring

/-- Existence of the tilt with prescribed mean. -/
lemma exists_tilt {S : Set ℝ} (hSm : MeasurableSet S) {m : ℝ} (h1 : volume (S ∩ Set.Ioi m) ≠ 0)
    (h2 : volume (S ∩ Set.Iio m) ≠ 0) : ∃ θ, tiltG S m θ = 0 := by
  obtain ⟨θ1, h3⟩ := tilt_nonneg hSm h1
  have h2' : volume ((fun x => -x) ⁻¹' S ∩ Set.Ioi (-m)) ≠ 0 := by
    have e : (fun x : ℝ => -x) ⁻¹' S ∩ Set.Ioi (-m) = (fun x => -x) ⁻¹' (S ∩ Set.Iio m) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩
    rw [e, (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      (hSm.inter measurableSet_Iio).nullMeasurableSet]
    exact h2
  obtain ⟨θ2, h4⟩ := tilt_nonneg (measurable_neg hSm) h2'
  rw [tilt_reflect] at h4
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc (a := -θ2) (b := θ1)
    (continuous_tiltG S m).continuousOn
    (Set.mem_uIcc.2 (Or.inl ⟨by linarith, h3⟩))
  exact ⟨θ, hθ⟩

end TG
end InfoTheory.PaperProofs.CausalRdGaussMarkov
