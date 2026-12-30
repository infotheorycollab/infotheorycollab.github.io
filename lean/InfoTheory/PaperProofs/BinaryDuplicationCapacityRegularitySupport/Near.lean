import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Density

/-!
# The law of `τ` charges every neighbourhood of zero

Consequently the formal input is negative for all large odd indices as soon as `ρ < 2p`.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

variable {p : ℝ} {μ : Measure ℝ}

lemma CM.add {f g : ℕ → ℝ} (hf : CM f) (hg : CM g) : CM (fun s => f s + g s) := fun j s =>
  ((hf.hm (j + s)).add (hg.hm (j + s))).iter le_rfl

lemma CM.mul {f g : ℕ → ℝ} (hf : CM f) (hg : CM g) : CM (fun s => f s * g s) := fun j s =>
  ((hf.hm (j + s)).mul (hg.hm (j + s))).iter le_rfl

lemma CM.shift {f : ℕ → ℝ} (hf : CM f) : CM (fun s => f (s + 1)) := fun j s =>
  ((hf.hm (j + s + 1)).shift).iter le_rfl

/-- `(1+z)^N - 1` and `(1+z)^N - N z` stay completely monotone. -/
lemma HM.pow_sub {H : ℕ} {z : ℕ → ℝ} (hz : HM H z) (N : ℕ) :
    HM H (fun s => (1 + z s) ^ N - 1) ∧ HM H (fun s => (1 + z s) ^ N - N * z s) := by
  induction N with
  | zero => simpa using ⟨HM.const le_rfl H, HM.const zero_le_one H⟩
  | succ N ih =>
    constructor
    · have := (ih.1.mul ((HM.const zero_le_one H).add hz)).add hz
      convert this using 2 with s; ring
    · have := ih.2.add (hz.mul ih.1)
      convert this using 2 with s; push_cast; ring

/-- `e^y - y` is completely monotone when `y` is. -/
lemma CM.exp_sub {y : ℕ → ℝ} (hy : CM y) : CM (fun s => Real.exp (y s) - y s) := by
  have key : ∀ H, HM H (fun s => Real.exp (y s) - y s) := by
    intro H
    refine HM.lim (F := fun n s => (1 + y s / n) ^ n - y s) ?_
      fun s => (Real.tendsto_one_add_div_pow_exp (y s)).sub_const _
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hz : HM H (fun s => y s / (n : ℝ)) := by
      have := (HM.const (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹) H).mul (hy.hm H)
      convert this using 2 with s; ring
    have := (hz.pow_sub n).2
    convert this using 2 with s; field_simp
  exact fun j s => (key (j + s)).iter le_rfl

/-- Geometric lower bound for differences of a product. -/
lemma cm_geom_lower {f y : ℕ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (hf : CM f) (hy : CM y)
    (h : CM (fun s => nab y s - θ * y s)) (k s : ℕ) :
    θ ^ k * (f s * y s) ≤ nab^[k] (fun s => f s * y s) s := by
  set F : ℕ → ℝ := fun s => f s * y s with hF
  have hG : CM (fun s => nab F s - θ * F s) := by
    have := (hf.mul h).add (hy.shift.mul hf.nab)
    convert this using 2 with s; simp only [hF, nab]; ring
  have hlin : ∀ (k s : ℕ), nab^[k] (fun s => nab F s - θ * F s) s =
      nab^[k + 1] F s - θ * nab^[k] F s := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply', nab, ih, ih, Function.iterate_succ_apply' nab (k + 1) F,
        nab, Function.iterate_succ_apply' nab k F, nab]
      simp only [Function.iterate_succ_apply', nab]; ring
  induction k with
  | zero => simp [hF]
  | succ k ih =>
    have h2 := hG k s
    rw [hlin] at h2
    have h3 := mul_le_mul_of_nonneg_left ih hθ
    rw [pow_succ]; linarith

/-- **`τ` charges every neighbourhood of zero.** -/
theorem near_zero (h0 : 0 < p) (h1 : p < 1) (H : DualData p (bfun p) μ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : 0 < ∫ x in Set.Iio δ, x ∂μ := by
  haveI := H.prob
  set β := min (δ / 2) (1 + p)⁻¹ with hβ
  have hβ0 : 0 < β := lt_min (by linarith) (by positivity)
  have hβδ : β < δ := (min_le_left _ _).trans_lt (by linarith)
  have hβ1 : β < 1 := hβδ.trans hδ1
  set α := β / 2 with hα
  have hα0 : 0 < α := by positivity
  have hαβ : α < β := by rw [hα]; linarith
  have hsub : Set.Ioo α β ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo hα0.le hβ1.le
  -- the Lévy weight on `(α,β)`
  set w : ℝ → ℝ := fun x => (x * (1 - x))⁻¹ * (Lf x - Lf ((1 - p) * x / (1 - p * x))) with hw
  have wm : Measurable w := by rw [hw]; unfold Lf; fun_prop
  have wpos : ∀ x ∈ Set.Ioo α β, 0 < w x := by
    intro x hx
    obtain ⟨x0, x1⟩ := hsub hx
    have hb : 0 < 1 - p * x := by nlinarith
    have hq : 0 < 1 - p := by linarith
    have d0 : 0 < (1 - p) * x / (1 - p * x) := by positivity
    have dlt : (1 - p) * x / (1 - p * x) < x := by
      rw [div_lt_iff₀ hb]; nlinarith [mul_pos (mul_pos h0 x0) (sub_pos.2 x1)]
    have l1 := Real.log_lt_log d0 dlt
    have l2 := Real.log_neg x0 x1
    have : Lf ((1 - p) * x / (1 - p * x)) < Lf x := inv_strictAnti₀ (by linarith) (by linarith)
    exact mul_pos (inv_pos.2 (mul_pos x0 (sub_pos.2 x1))) (by linarith)
  have wbd : ∀ x ∈ Set.Ioo α β, w x ≤ (α * (1 - β))⁻¹ * Lf β := by
    intro x hx
    obtain ⟨x0, x1⟩ := hsub hx
    obtain ⟨d0, d1⟩ := density_nonneg' h0 h1 x0 x1
    have l1 := Lf_mono x0 hx.2.le hβ1
    apply mul_le_mul _ (by linarith) (by linarith) (by
      have : 0 < 1 - β := by linarith
      positivity)
    apply inv_anti₀ (mul_pos hα0 (by linarith))
    exact mul_le_mul hx.1.le (by linarith [hx.2]) (by linarith) x0.le
  have wint : ∀ n s : ℕ, IntegrableOn (fun x => x ^ s * (1 - x) ^ n * w x) (Set.Ioo α β) := by
    intro n s
    refine Integrable.of_bound (by fun_prop : Measurable fun x : ℝ =>
      x ^ s * (1 - x) ^ n * w x).aestronglyMeasurable ((α * (1 - β))⁻¹ * Lf β)
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
    obtain ⟨x0, x1⟩ := hsub hx
    have h2 : 0 ≤ x ^ s * (1 - x) ^ n := mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    have h3 : x ^ s * (1 - x) ^ n ≤ 1 := mul_le_one₀ (pow_le_one₀ x0.le x1.le)
      (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith) (by linarith))
    rw [Real.norm_of_nonneg (mul_nonneg h2 (wpos x hx).le)]
    have := mul_le_mul_of_nonneg_right h3 (wpos x hx).le
    linarith [wbd x hx]
  set y : ℕ → ℝ := fun s => ∫ x in Set.Ioo α β, x ^ s * w x with hy
  have ydiff : ∀ n s : ℕ, nab^[n] y s = ∫ x in Set.Ioo α β, x ^ s * (1 - x) ^ n * w x := by
    intro n
    induction n with
    | zero => intro s; simp [hy]
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply', nab, ih, ih, ← integral_sub (wint n s) (wint n (s + 1))]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have ycm : CM y := fun n s => by
    rw [ydiff]
    refine setIntegral_nonneg measurableSet_Ioo fun x hx => ?_
    obtain ⟨x0, x1⟩ := hsub hx
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (wpos x hx).le
  have y1 : 0 < y 1 := by
    simp only [hy, pow_one]
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Set.Ioo α β ⊆ Function.support (fun x => x * w x) ∩ Set.Ioo α β := fun x hx =>
        ⟨(mul_pos (hsub hx).1 (wpos x hx)).ne', hx⟩
      refine lt_of_lt_of_le ?_ (measure_mono this)
      rw [Real.volume_Ioo]; simpa using hαβ
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx =>
        (mul_pos (hsub hx).1 (wpos x hx)).le)
    · simpa using wint 0 1
  have yθ : CM (fun s => nab y s - (1 - β) * y s) := by
    have e : ∀ n s : ℕ, nab^[n] (fun s => nab y s - (1 - β) * y s) s =
        ∫ x in Set.Ioo α β, x ^ s * (1 - x) ^ n * w x * (β - x) := by
      intro n
      have hi : ∀ m s : ℕ, IntegrableOn (fun x => x ^ s * (1 - x) ^ m * w x * (β - x))
          (Set.Ioo α β) := fun m s => by
        have := ((wint m s).const_mul β).sub (wint m (s + 1))
        refine this.congr (ae_of_all _ fun x => ?_)
        simp only [Pi.sub_apply]; ring
      induction n with
      | zero =>
        intro s
        have h2 := ydiff 1 s
        have h3 := ydiff 0 s
        simp only [Function.iterate_one, Function.iterate_zero, id] at h2 h3
        show nab y s - (1 - β) * y s = _
        rw [h2, h3, ← integral_const_mul, ← integral_sub (wint 1 s) ((wint 0 s).const_mul _)]
        exact integral_congr_ae (ae_of_all _ fun x => by simp only [pow_zero, pow_one]; ring)
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply', nab, ih, ih, ← integral_sub (hi n s) (hi n (s + 1))]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
    intro n s
    rw [e]
    refine setIntegral_nonneg measurableSet_Ioo fun x hx => ?_
    obtain ⟨x0, x1⟩ := hsub hx
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
      (wpos x hx).le) (by linarith [hx.2])
  -- remove the weight from the exponent
  have hdiff2 : ∀ n s : ℕ, nab^[n + 2] y s ≤ nab^[n + 2] (bfun p) s := by
    intro n s
    have h2 := gfun_diff_lower h0 h1 hα0 (min_le_right _ _ : β ≤ (1 + p)⁻¹) n s
    have h3 : nab^[n + 2] (gfun p) s = nab^[n + 2] (bfun p) s := by
      rw [Function.iterate_add_apply nab n 2, Function.iterate_add_apply nab n 2]
      show nab^[n] (nab (nab (gfun p))) s = nab^[n] (nab (nab (bfun p))) s
      rw [bfun_nab2]
    rw [← h3, ydiff]
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_)) h2
    obtain ⟨x0, x1⟩ := hsub hx
    have : 1 - x ≠ 0 := by linarith
    simp only [hw, Hw]; field_simp; ring
  set b1 : ℕ → ℝ := fun s => bfun p s - y s with hb1
  have hlin : ∀ n s : ℕ, nab^[n] (nab b1) s = nab^[n + 1] (bfun p) s - nab^[n + 1] y s := by
    intro n
    induction n with
    | zero => intro s; simp only [hb1, nab, Function.iterate_zero, id, zero_add,
                Function.iterate_one]; ring
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply', nab, ih, ih, Function.iterate_succ_apply' nab (n + 1),
        Function.iterate_succ_apply' nab (n + 1)]
      simp only [nab]; ring
  have b1cm : CM (nab b1) := by
    intro n s
    rcases n with _ | n
    · -- the first difference is antitone with nonnegative limit
      have hanti : Antitone (nab b1) := antitone_nat_of_succ_le fun k => by
        have h2 := hdiff2 0 k
        have h3 := hlin 1 k
        have h4 : nab^[1] (nab b1) k = nab b1 k - nab b1 (k + 1) := rfl
        rw [h4] at h3
        simp only [zero_add] at h2
        linarith
      have ylim : Tendsto y atTop (𝓝 0) := by
        have hle : ∀ s, y s ≤ β ^ s * y 0 := by
          intro s
          have i0 : IntegrableOn (fun x => x ^ 0 * w x) (Set.Ioo α β) := by simpa using wint 0 0
          have is : IntegrableOn (fun x => x ^ s * w x) (Set.Ioo α β) := by simpa using wint 0 s
          simp only [hy]
          rw [← integral_const_mul]
          refine setIntegral_mono_on is (Integrable.const_mul i0 (β ^ s))
            measurableSet_Ioo fun x hx => ?_
          obtain ⟨x0, x1⟩ := hsub hx
          rw [pow_zero, one_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x0.le hx.2.le s) (wpos x hx).le
        have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (y 0)
        rw [zero_mul] at hl
        exact squeeze_zero (fun s => ycm 0 s) hle hl
      have hge : ∀ j, s ≤ j → -y j ≤ nab b1 s := by
        intro j hj
        have h2 := hanti hj
        have h3 : nab b1 j = nab (bfun p) j - nab y j := by simp only [hb1, nab]; ring
        have h4 := bfun_anti h0 h1 j
        have h5 : nab y j = y j - y (j + 1) := rfl
        have h6 := ycm 0 (j + 1)
        simp only [Function.iterate_zero, id] at h6
        linarith
      have := ylim.neg
      rw [neg_zero] at this
      exact le_of_tendsto this ((eventually_ge_atTop s).mono hge)
    · rw [hlin]; have := hdiff2 n s; linarith
  have e1cm := b1cm.exp
  -- geometric lower bound
  have hlow : ∀ k : ℕ, (1 - β) ^ k * (Real.exp (b1 1) * y 1) ≤ ∫ x, x * (1 - x) ^ k ∂μ := by
    intro k
    have h2 := cm_geom_lower (by linarith : 0 ≤ 1 - β) e1cm ycm yθ k 1
    have h3 := (e1cm.mul ycm.exp_sub) k 1
    have h4 : ∀ (k s : ℕ), nab^[k] (fun s => Real.exp (bfun p s)) s =
        nab^[k] (fun s => Real.exp (b1 s) * y s) s +
          nab^[k] (fun s => Real.exp (b1 s) * (Real.exp (y s) - y s)) s := by
      intro k
      induction k with
      | zero =>
        intro s
        simp only [Function.iterate_zero, id]
        rw [← mul_add, add_sub_cancel, ← Real.exp_add]; congr 1; simp only [hb1]; ring
      | succ k ih =>
        intro s
        rw [Function.iterate_succ_apply', nab, ih, ih, Function.iterate_succ_apply' nab k,
          Function.iterate_succ_apply' nab k]
        simp only [nab]; ring
    have h5 : ∀ (k s : ℕ), nab^[k] (fun s => Real.exp (bfun p s)) s =
        ∫ x, x ^ s * (1 - x) ^ k ∂μ := by
      intro k
      induction k with
      | zero => intro s; simp [H.mom]
      | succ k ih =>
        intro s
        rw [Function.iterate_succ_apply', nab, ih, ih,
          ← integral_sub (H.integrable (by fun_prop)) (H.integrable (by fun_prop))]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have h6 := h5 k 1
    simp only [pow_one] at h6
    rw [← h6, h4]; linarith
  -- conclude
  by_contra hneg
  push_neg at hneg
  have hsupp := H.supp
  have hz : ∀ᵐ x ∂μ, x < δ → x = 0 := by
    have hnn : 0 ≤ᵐ[μ.restrict (Set.Iio δ)] fun x => x :=
      ae_restrict_of_ae (hsupp.mono fun x hx => hx.1)
    have h2 : ∫ x in Set.Iio δ, x ∂μ = 0 := le_antisymm hneg (integral_nonneg_of_ae hnn)
    rw [integral_eq_zero_iff_of_nonneg_ae hnn (H.integrable continuous_id).integrableOn] at h2
    have h3 := (ae_restrict_iff' measurableSet_Iio).1 h2
    exact h3
  have hup : ∀ k : ℕ, ∫ x, x * (1 - x) ^ k ∂μ ≤ (1 - δ) ^ k := by
    intro k
    calc ∫ x, x * (1 - x) ^ k ∂μ ≤ ∫ _x, (1 - δ) ^ k ∂μ := by
          refine integral_mono_ae (H.integrable (by fun_prop)) (integrable_const _) ?_
          filter_upwards [hsupp, hz] with x hx hx0
          rcases lt_or_ge x δ with h | h
          · rw [hx0 h, zero_mul]; exact pow_nonneg (by linarith) k
          · have h2 : (1 - x) ^ k ≤ (1 - δ) ^ k := pow_le_pow_left₀ (by linarith [hx.2]) (by linarith) k
            have h3 : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith [hx.2]) k
            nlinarith [hx.1, hx.2]
      _ = _ := by simp
  set c := Real.exp (b1 1) * y 1 with hc
  have hc0 : 0 < c := by positivity
  have hr : (1 - δ) / (1 - β) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr0 : 0 ≤ (1 - δ) / (1 - β) := div_nonneg (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).eventually
    (gt_mem_nhds hc0)).exists
  have h2 := (hlow k).trans (hup k)
  have h3 : 0 < (1 - β) ^ k := pow_pos (by linarith) k
  rw [div_pow, div_lt_iff₀ h3] at hk
  linarith

/-- **Above the threshold the formal input takes negative values.** -/
theorem Bin_neg (h0 : 0 < p) (h1 : p < 1) (H : DualData p (bfun p) μ) {M ρ : ℝ} (hM : 0 < M)
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2 * p) : ∃ r, Bin p μ M ρ r < 0 := by
  haveI := H.prob
  have hq : 0 < 1 - p := by linarith
  set m := max (ρ - p) 0 with hm
  have hmp : m < p := max_lt (by linarith) h0
  have hm0 : 0 ≤ m := le_max_right _ _
  set δ := min (1 / 2) ((p - m) / (2 * ρ)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hρδ : ρ * δ ≤ (p - m) / 2 := by
    calc ρ * δ ≤ ρ * ((p - m) / (2 * ρ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hρ0.le
      _ = _ := by field_simp
  set K := p - ρ * δ with hK
  have hKm : m < K := by rw [hK]; linarith
  have hK0 : 0 < K := hm0.trans_lt hKm
  have hc := near_zero h0 h1 H hδ0 hδ1
  set c := ∫ x in Set.Iio δ, x ∂μ with hcdef
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hm0 hK0.le)
    ((div_lt_one hK0).2 hKm)).eventually (gt_mem_nhds hc)).exists_forall_of_atTop
  set r := 2 * N + 1 with hr
  have hodd : Odd r := ⟨N, rfl⟩
  have hNr := hN r (by omega)
  rw [div_pow, div_lt_iff₀ (by positivity)] at hNr
  refine ⟨r, ?_⟩
  have key : ∫ x, x * (ρ * x - p) ^ r ∂μ ≤ m ^ r - c * K ^ r := by
    have e : m ^ r - c * K ^ r = ∫ x, (m ^ r - (Set.Iio δ).indicator (fun x => x * K ^ r) x) ∂μ := by
      rw [integral_sub (integrable_const _) ((H.integrable (by fun_prop)).indicator
        measurableSet_Iio), integral_indicator measurableSet_Iio, integral_mul_const]
      simp [hcdef]
    rw [e]
    refine integral_mono_ae (H.integrable (by fun_prop)) ((integrable_const _).sub
      ((H.integrable (by fun_prop)).indicator measurableSet_Iio)) ?_
    filter_upwards [H.supp] with x hx
    have hmr : 0 ≤ m ^ r := by positivity
    by_cases h : x < δ
    · rw [Set.indicator_of_mem (show x ∈ Set.Iio δ from h)]
      have h2 : ρ * x - p ≤ -K := by rw [hK]; nlinarith
      have h3 := hodd.strictMono_pow.monotone h2
      simp only [hodd.neg_pow] at h3
      have := mul_le_mul_of_nonneg_left h3 hx.1
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iio δ from h), sub_zero]
      have h2 : ρ * x - p ≤ m := (by nlinarith [hx.2] : ρ * x - p ≤ ρ - p).trans (le_max_left _ _)
      have h3 := hodd.strictMono_pow.monotone h2
      calc x * (ρ * x - p) ^ r ≤ x * m ^ r := mul_le_mul_of_nonneg_left h3 hx.1
        _ ≤ 1 * m ^ r := mul_le_mul_of_nonneg_right hx.2 hmr
        _ = _ := one_mul _
  have e : ∫ x, ρ * x * ((ρ * x - p) / (1 - p)) ^ r ∂μ =
      ρ / (1 - p) ^ r * ∫ x, x * (ρ * x - p) ^ r ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [div_pow]; ring
  unfold Bin
  rw [e]
  have h3 : ∫ x, x * (ρ * x - p) ^ r ∂μ < 0 := by linarith
  exact mul_neg_of_pos_of_neg (div_pos hM hq) (mul_neg_of_pos_of_neg (by positivity) h3)

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
