import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Reference
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Factor
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.ComplexSeries

/-! # Lemma 5 (i), (ii), (iv): kernels and penalty -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat Interval

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Pointwise kernel bounds -/

lemma kk_nonneg (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kk s x := by unfold kk; positivity

lemma continuous_kk (s : ℕ) : Continuous (kk s) := by unfold kk; fun_prop

lemma kk_zero (x : ℝ) : kk 0 x = Real.exp (-x) := by simp [kk]

lemma kk_le_pow (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : kk s x ≤ x ^ s / (s ! : ℝ) := by
  unfold kk
  have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  gcongr
  exact mul_le_of_le_one_left (by positivity) this

/-- Tail bound `k_s(x) ≤ 2^s e^{-x/2}` for all `x ≥ 0`. -/
lemma kk_tail (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : kk s x ≤ 2 ^ s * Real.exp (-(x / 2)) := by
  have h := Real.pow_div_factorial_le_exp (x / 2) (by linarith) s
  have h2 : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by rw [← Real.exp_add]; simp
  have e : kk s x = 2 ^ s * Real.exp (-(x / 2)) * (Real.exp (-(x / 2)) * ((x / 2) ^ s / (s ! : ℝ))) := by
    unfold kk; rw [h2, div_pow]; field_simp
  rw [e]
  apply mul_le_of_le_one_right (by positivity)
  calc Real.exp (-(x / 2)) * ((x / 2) ^ s / (s ! : ℝ)) ≤ Real.exp (-(x / 2)) * Real.exp (x / 2) := by
        gcongr
    _ = 1 := h3

lemma one_sub_pow_le (n : ℕ) {p : ℝ} (h1 : p ≤ 1) : (1 - p) ^ n ≤ Real.exp (-(n * p)) := by
  have h := Real.add_one_le_exp (-p)
  calc (1 - p) ^ n ≤ Real.exp (-p) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Tail bound `W_{n,p}(s) ≤ 2^s e^{-np/2}` for all `p ∈ [0,1]`. -/
lemma binW_tail (n s : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binW n p s ≤ 2 ^ s * Real.exp (-(n * p / 2)) := by
  by_cases hs : s ≤ n
  · have hq : 0 ≤ 1 - p := by linarith
    have h2 : ∑ t ∈ Finset.range (n + 1), (p / 2) ^ t * (1 - p) ^ (n - t) * (n.choose t : ℝ) =
        (1 - p / 2) ^ n := by
      rw [← add_pow]; congr 1; ring
    have h3 : (p / 2) ^ s * (1 - p) ^ (n - s) * (n.choose s : ℝ) ≤ (1 - p / 2) ^ n := by
      rw [← h2]
      exact Finset.single_le_sum (f := fun t => (p / 2) ^ t * (1 - p) ^ (n - t) * (n.choose t : ℝ))
        (fun t _ => by positivity) (Finset.mem_range.2 (by omega))
    have h4 := one_sub_pow_le n (p := p / 2) (by linarith)
    have e : binW n p s = 2 ^ s * ((p / 2) ^ s * (1 - p) ^ (n - s) * (n.choose s : ℝ)) := by
      unfold binW; rw [div_pow]; field_simp
    rw [e, show (n : ℝ) * p / 2 = n * (p / 2) by ring]
    gcongr; exact h3.trans h4
  · have : binW n p s = 0 := by simp [binW, Nat.choose_eq_zero_of_lt (not_le.1 hs)]
    rw [this]; positivity

/-- `W_{n,x/n}(s) ≤ x^s/s!`. -/
lemma binW_le_pow {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ n) :
    binW n (x / n) s ≤ x ^ s / (s ! : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s ! := Nat.choose_le_pow_div s n
  have h3 : x / n ≤ 1 := (div_le_one hn0).2 h1
  have h4 : 0 ≤ 1 - x / n := by linarith
  have h5 : (1 - x / n) ^ (n - s) ≤ 1 := pow_le_one₀ h4 (by linarith [div_nonneg h0 hn0.le])
  unfold binW
  calc (n.choose s : ℝ) * (x / n) ^ s * (1 - x / n) ^ (n - s)
      ≤ (n : ℝ) ^ s / s ! * (x / n) ^ s * 1 := by gcongr
    _ = _ := by rw [div_pow]; field_simp

/-- **Lemma 5(iv)**: `k_s(x) ≤ (s+1)^{-1/2} e^{-(√x-√s)²}`. -/
theorem kk_le_gauss (s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    kk s x ≤ 1 / √((s : ℝ) + 1) * Real.exp (-(√x - √(s : ℝ)) ^ 2) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [kk, Real.sq_sqrt hx]
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  rcases hx.eq_or_lt with rfl | hx
  · have : kk s 0 = 0 := by simp [kk, hs.ne']
    rw [this]; positivity
  have hst := Stirling.le_factorial_stirling s
  have hpi := Real.pi_gt_three
  have h2 : √((s : ℝ) + 1) ≤ √(2 * Real.pi * s) := Real.sqrt_le_sqrt (by nlinarith)
  have hsx : 0 < √x := Real.sqrt_pos.2 hx
  have hss : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs0
  have h3 : √((s : ℝ) + 1) * ((s : ℝ) / Real.exp 1) ^ s ≤ (s ! : ℝ) :=
    (mul_le_mul_of_nonneg_right h2 (by positivity)).trans hst
  -- the exponent inequality
  have h4 : Real.exp (-x) * x ^ s ≤
      ((s : ℝ) / Real.exp 1) ^ s * Real.exp (-(√x - √(s : ℝ)) ^ 2) := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hsx hss)
    rw [Real.log_div hsx.ne' hss.ne', Real.log_sqrt hx.le, Real.log_sqrt hs0.le] at hl
    have e1 : Real.exp (-x) * x ^ s = Real.exp (-x + s * Real.log x) := by
      rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
    have e2 : ((s : ℝ) / Real.exp 1) ^ s * Real.exp (-(√x - √(s : ℝ)) ^ 2) =
        Real.exp (s * (Real.log s - 1) + -(√x - √(s : ℝ)) ^ 2) := by
      rw [Real.exp_add]
      congr 1
      rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hs0]
    rw [e1, e2, Real.exp_le_exp]
    have a := Real.mul_self_sqrt hx.le
    have b := Real.mul_self_sqrt hs0.le
    have h5 : (s : ℝ) * (√x / √(s : ℝ)) = √x * √(s : ℝ) := by
      rw [mul_div_assoc', div_eq_iff hss.ne']; linear_combination (-√x) * b
    have h6 := mul_le_mul_of_nonneg_left hl hs0.le
    have h7 : (s : ℝ) * (√x / √(s : ℝ) - 1) = √x * √(s : ℝ) - s := by rw [mul_sub, h5]; ring
    rw [h7] at h6
    nlinarith
  unfold kk
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (-x) * x ^ s
      ≤ ((s : ℝ) / Real.exp 1) ^ s * Real.exp (-(√x - √(s : ℝ)) ^ 2) := h4
    _ = 1 / √((s : ℝ) + 1) * Real.exp (-(√x - √(s : ℝ)) ^ 2) *
          (√((s : ℝ) + 1) * ((s : ℝ) / Real.exp 1) ^ s) := by field_simp
    _ ≤ _ := by gcongr

/-! ### Weighted uniform convergence -/

/-- Uniform convergence on `[0,n]` relative to the weight `e^{-x/32}`. -/
def UC (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ n →
    |f n x - g x| ≤ ε * Real.exp (-(x / 32))

lemma UC_of_bounds {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ n → |f n x| ≤ A * Real.exp (-(x / 2)))
    (hg : ∀ x : ℝ, 0 ≤ x → |g x| ≤ A * Real.exp (-(x / 2)))
    (hloc : ∀ X : ℝ, 0 ≤ X → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n : ℕ, X ≤ n → 2 ≤ n →
      ∀ x : ℝ, 0 ≤ x → x ≤ X → |f n x - g x| ≤ δ n) : UC f g := by
  intro ε hε
  -- choose `X` with `2 A e^{-15X/32} ≤ ε`
  have h1 : Tendsto (fun X : ℝ => 2 * A * Real.exp (-(15 / 32 * X))) atTop (𝓝 0) := by
    have : Tendsto (fun X : ℝ => Real.exp (-(15 / 32 * X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
    simpa using this.const_mul (2 * A)
  obtain ⟨X, hX, hX0⟩ := ((h1.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  obtain ⟨δ, hδ, hb⟩ := hloc X hX0
  have h2 : ∀ᶠ n : ℕ in atTop, δ n < ε * Real.exp (-(X / 32)) :=
    hδ.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h2, eventually_ge_atTop 2, eventually_ge_atTop ⌈X⌉₊] with n hn hn2 hnX x hx0 hxn
  rcases le_total x X with h | h
  · refine ((hb n (Nat.ceil_le.1 hnX) hn2 x hx0 h).trans hn.le).trans ?_
    gcongr
  · have a := hf n (by omega) x hx0 hxn
    have b := hg x hx0
    have c : Real.exp (-(x / 2)) = Real.exp (-(15 / 32 * x)) * Real.exp (-(x / 32)) := by
      rw [← Real.exp_add]; congr 1; ring
    have d : Real.exp (-(15 / 32 * x)) ≤ Real.exp (-(15 / 32 * X)) := by
      rw [Real.exp_le_exp]; linarith
    calc |f n x - g x| ≤ |f n x| + |g x| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (f n x) (-(g x))
      _ ≤ 2 * A * Real.exp (-(15 / 32 * x)) * Real.exp (-(x / 32)) := by rw [mul_assoc, ← c]; linarith
      _ ≤ 2 * A * Real.exp (-(15 / 32 * X)) * Real.exp (-(x / 32)) := by gcongr
      _ ≤ _ := by gcongr

/-- **Lemma 5(i)**, local part: `W_{n,x/n}(s) → k_s(x)` uniformly on `[0,X]`. -/
theorem binW_unif (s : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n, 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ X →
      |binW n (x / n) s - kk s x| ≤ δ n := by
  set b : ℕ → ℝ := fun t => if t = s then 1 else 0 with hb
  have hbb : ∀ t, |b t| ≤ 1 * ((t : ℝ) + 1) ^ 2 := by
    intro t
    have h1 : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) t])
    simp only [hb]; split_ifs
    · simpa using h1
    · simp; positivity
  obtain ⟨δ, hδ, h⟩ := unif_series_real (b := fun _ => b) (fun _ t _ => hbb t) hbb
    (fun t => tendsto_const_nhds) hX
  refine ⟨fun n => δ n + if n < s then X ^ s / (s ! : ℝ) else 0, ?_, fun n hn x hx0 hx => ?_⟩
  · have h1 : Tendsto (fun n : ℕ => if n < s then X ^ s / (s ! : ℝ) else 0) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop s] with n hn
      rw [if_neg (by omega)]
    simpa using hδ.add h1
  · have h1 := h n hn x hx0 hx
    have e2 : ∑' t, kk t x * b t = kk s x := by
      rw [tsum_eq_single s (fun t ht => by simp [hb, ht])]; simp [hb]
    rw [e2] at h1
    by_cases hs : s ≤ n
    · have e1 : ∑ t ∈ Finset.range (n + 1), binW n (x / n) t * b t = binW n (x / n) s := by
        rw [Finset.sum_eq_single s (fun t _ ht => by simp [hb, ht])
          (fun ht => absurd (Finset.mem_range.2 (by omega)) ht)]
        simp [hb]
      rw [e1] at h1
      simp only [if_neg (show ¬ n < s by omega), add_zero]; exact h1
    · have hd : 0 ≤ δ n := (abs_nonneg _).trans h1
      have e3 : binW n (x / n) s = 0 := by simp [binW, Nat.choose_eq_zero_of_lt (not_le.1 hs)]
      rw [e3, zero_sub, abs_neg, abs_of_nonneg (kk_nonneg s hx0)]
      simp only [if_pos (show n < s by omega)]
      have : kk s x ≤ X ^ s / (s ! : ℝ) := (kk_le_pow s hx0).trans (by gcongr)
      linarith

/-- **Lemma 5(i)** in weighted form. -/
theorem UC_binW (s : ℕ) : UC (fun n x => binW n (x / n) s) (kk s) := by
  refine UC_of_bounds (A := 2 ^ s) (by positivity) (fun n hn x h0 h1 => ?_) (fun x hx => ?_)
    fun X hX => ?_
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hp0 : 0 ≤ x / n := div_nonneg h0 hn0.le
    have hp1 : x / n ≤ 1 := (div_le_one hn0).2 h1
    rw [abs_of_nonneg (binW_nonneg hp0 hp1 s)]
    have := binW_tail n s hp0 hp1
    rwa [mul_div_cancel₀ _ hn0.ne'] at this
  · rw [abs_of_nonneg (kk_nonneg s hx)]; exact kk_tail s hx
  · obtain ⟨δ, hδ, h⟩ := binW_unif s hX
    exact ⟨δ, hδ, fun n _ hn2 x h0 h1 => h n (by omega) x h0 h1⟩

/-! ### The penalty -/

lemma Hn_le (j : ℕ) : Hn j ≤ j := by
  induction j with
  | zero => simp [Hn]
  | succ j ih =>
    rw [Hn_succ]; push_cast
    have : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    linarith

lemma abs_hh_le (s : ℕ) : |hh s| ≤ 1 * ((s : ℝ) + 1) ^ 2 := by
  rw [abs_of_nonneg (hh_nonneg s), one_mul]
  unfold hh
  have h1 := Hn_le (s - 1)
  have h2 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
  have h3 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  calc (s : ℝ) * Hn (s - 1) ≤ s * s := by gcongr; linarith
    _ ≤ _ := by nlinarith

lemma RL_le_exp {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ n) :
    RL n (x / n) ≤ Real.exp (-x) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : x / n ≤ 1 := (div_le_one hn0).2 h1
  refine (RL_le n hn (div_nonneg h0 hn0.le) hp1).trans ?_
  have := one_sub_pow_le n hp1
  rwa [mul_div_cancel₀ _ hn0.ne'] at this

lemma expInt_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi x) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) / x) (Ioi x) :=
    (integrableOn_exp_neg_Ioi x).div_const x
  refine Integrable.mono' h1 (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : x < t := ht
  have ht0 : 0 < t := hx.trans ht'
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

lemma rr_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rr x := by
  unfold rr
  refine mul_nonneg hx (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have : 0 < t := hx.trans_lt ht
  positivity

lemma rr_zero : rr 0 = 0 := by simp [rr]

/-- `e^{-x} - r(x) = ∫_x^∞ e^{-t} (1 - x/t) dt` is positive, so `r(x) < e^{-x}`. -/
lemma rr_lt_exp {x : ℝ} (hx : 0 ≤ x) : rr x < Real.exp (-x) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [rr_zero]; positivity
  have h1 := expInt_integrable hx
  have h2 := integrableOn_exp_neg_Ioi x
  have h3 : ∫ t in Ioi x, Real.exp (-t) = Real.exp (-x) := integral_exp_neg_Ioi x
  have h4 : Real.exp (-x) - rr x = ∫ t in Ioi x, (Real.exp (-t) - x * (Real.exp (-t) / t)) := by
    unfold rr
    rw [integral_sub h2 (h1.const_mul x), h3, integral_const_mul]
  have h5 : 0 < ∫ t in Ioi x, (Real.exp (-t) - x * (Real.exp (-t) / t)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Ioi x ⊆ Function.support fun t => Real.exp (-t) - x * (Real.exp (-t) / t) := by
        intro t ht
        have ht' : x < t := ht
        have ht0 : 0 < t := hx.trans ht'
        have e : Real.exp (-t) - x * (Real.exp (-t) / t) = Real.exp (-t) * (t - x) / t := by
          field_simp
        rw [Function.mem_support, e]
        have : 0 < t - x := by linarith
        positivity
      rw [inter_eq_right.2 this]; simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : x < t := ht
      have ht0 : 0 < t := hx.trans ht'
      have e : Real.exp (-t) - x * (Real.exp (-t) / t) = Real.exp (-t) * (t - x) / t := by
        field_simp
      have : 0 < t - x := by linarith
      simp only [Pi.zero_apply]
      rw [e]; positivity
    · exact h2.sub (h1.const_mul x)
  linarith

lemma rr_pos {x : ℝ} (hx : 0 < x) : 0 < rr x := by
  unfold rr
  refine mul_pos hx ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Ioi x ⊆ Function.support fun t => Real.exp (-t) / t := by
      intro t ht
      have ht' : 0 < t := hx.trans ht
      rw [Function.mem_support]; positivity
    rw [inter_eq_right.2 this]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0 < t := hx.trans ht
    simp only [Pi.zero_apply]; positivity
  · exact expInt_integrable hx

/-- Pointwise limit of the penalty, by dominated convergence. -/
lemma tendsto_RL {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => RL n (x / n)) atTop (𝓝 (rr x)) := by
  set F : ℕ → ℝ → ℝ := fun n t => if t ≤ n ∧ 2 ≤ n then (1 - t / n) ^ (n - 1) / t else 0 with hF
  have hmain : Tendsto (fun n : ℕ => ∫ t in Ioi x, F n t) atTop
      (𝓝 (∫ t in Ioi x, Real.exp (-t) / t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (-(1 / 2) * t) / x)
      (fun n => ?_) ?_ ?_ ?_
    · apply Measurable.aestronglyMeasurable
      exact Measurable.ite (measurableSet_Iic.inter (MeasurableSet.const _)) (by fun_prop)
        measurable_const
    · exact (integrableOn_exp_mul_Ioi (by norm_num) x).div_const x
    · -- domination for every `n`
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : x < t := ht
      have ht0 : 0 < t := hx.trans ht'
      simp only [hF]
      split_ifs with hh
      · obtain ⟨h, h2⟩ := hh
        have hn0 : (0 : ℝ) < n := ht0.trans_le h
        have hn1 : 1 ≤ n := by exact_mod_cast hn0
        have hp1 : t / n ≤ 1 := (div_le_one hn0).2 h
        have h1 : 0 ≤ 1 - t / n := by linarith
        rw [Real.norm_of_nonneg (by positivity)]
        have h3 := one_sub_pow_le (n - 1) hp1
        have h4 : Real.exp (-(((n - 1 : ℕ) : ℝ) * (t / n))) ≤ Real.exp (-(1 / 2) * t) := by
          rw [Real.exp_le_exp, Nat.cast_sub hn1]
          have h5 : (2 : ℝ) ≤ n := by exact_mod_cast h2
          have h6 : 1 / 2 * t ≤ ((n : ℝ) - (1 : ℕ)) * (t / n) := by
            rw [mul_div_assoc', le_div_iff₀ hn0]; push_cast; nlinarith
          linarith
        calc (1 - t / n) ^ (n - 1) / t ≤ Real.exp (-(1 / 2) * t) / t := by
              gcongr; exact h3.trans h4
          _ ≤ _ := by gcongr
      · rw [norm_zero]; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : x < t := ht
      have ht0 : 0 < t := hx.trans ht'
      have h1 : Tendsto (fun n : ℕ => (1 - t / n) ^ n / (1 - t / n) / t) atTop
          (𝓝 (Real.exp (-t) / (1 - 0) / t)) := by
        refine Tendsto.div_const (Tendsto.div ?_ (tendsto_const_nhds.sub
          (tendsto_const_div_atTop_nhds_zero_nat t)) (by norm_num)) t
        have := Real.tendsto_one_add_div_pow_exp (-t)
        refine this.congr fun n => ?_
        congr 1; ring
      rw [sub_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop ⌈t⌉₊, eventually_ge_atTop 2] with n hn hn2
      have hn' : t < n := (Nat.le_ceil t).trans_lt (by exact_mod_cast hn)
      have hn0 : (0 : ℝ) < n := ht0.trans hn'
      have h2 : 0 < 1 - t / n := by rw [sub_pos, div_lt_one hn0]; exact hn'
      simp only [hF]
      rw [if_pos ⟨hn'.le, hn2⟩]
      congr 1
      rw [div_eq_iff h2.ne', ← pow_succ, Nat.sub_add_cancel (by exact_mod_cast hn0)]
  have h2 := hmain.const_mul x
  change Tendsto _ _ (𝓝 (rr x)) at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈x⌉₊, eventually_ge_atTop 2] with n hn hn2
  have hn1 : 1 ≤ n := by omega
  have hxn : x ≤ n := Nat.ceil_le.1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have e1 : ∫ t in Ioi x, F n t = ∫ t in x..n, (1 - t / n) ^ (n - 1) / t := by
    rw [intervalIntegral.integral_of_le hxn, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
    congr 1; ext t
    simp [hF, indicator, hn2]
  have e2 : ∫ t in x..n, (1 - t / n) ^ (n - 1) / t = ∫ u in (x / n)..1, (1 - u) ^ (n - 1) / u := by
    have h := intervalIntegral.integral_comp_div (a := x) (b := n)
      (fun u : ℝ => (1 - u) ^ (n - 1) / u) hn0.ne'
    rw [div_self hn0.ne', smul_eq_mul] at h
    rw [eq_comm, ← mul_right_inj' hn0.ne', ← h, ← intervalIntegral.integral_const_mul]
    congr 1; ext t; field_simp
  unfold RL
  rw [e1, e2, mul_div_cancel₀ _ hn0.ne']

/-- `∑_s k_s(x) h_s = E h_Y`, `Y ~ Poi(x)`. -/
noncomputable def EhP (x : ℝ) : ℝ := ∑' s, kk s x * hh s

lemma RL_eq_scaled {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ n) :
    RL n (x / n) = ∑ s ∈ Finset.range (n + 1), binW n (x / n) s * hh s -
      x * (Hn (n - 1) - Real.log n) - x * Real.log x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [RL_eq n hn (div_nonneg h0 hn0.le) ((div_le_one hn0).2 h1), mul_div_cancel₀ _ hn0.ne']
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · rw [Real.log_div h0.ne' hn0.ne']; ring

lemma tendsto_Hn_pred : Tendsto (fun n : ℕ => Hn (n - 1) - Real.log n) atTop
    (𝓝 Real.eulerMascheroniConstant) := by
  have h1 := Real.tendsto_harmonic_sub_log.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← Hn_eq_harmonic, Hn_succ, Nat.add_sub_cancel]; push_cast; ring

/-- Uniform convergence of the penalty to its closed form on `[0,X]`. -/
lemma RL_unif_closed {X : ℝ} (hX : 0 ≤ X) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n : ℕ, X ≤ n → 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ X →
      |RL n (x / n) - (EhP x - x * Real.eulerMascheroniConstant - x * Real.log x)| ≤ δ n := by
  obtain ⟨δ, hδ, h⟩ := unif_series_real (b := fun _ => hh) (fun _ t _ => abs_hh_le t) abs_hh_le
    (fun t => tendsto_const_nhds) hX
  refine ⟨fun n => δ n + X * |Hn (n - 1) - Real.log n - Real.eulerMascheroniConstant|, ?_,
    fun n hXn hn x h0 h1 => ?_⟩
  · have := ((tendsto_Hn_pred.sub_const Real.eulerMascheroniConstant).abs).const_mul X
    rw [sub_self, abs_zero, mul_zero] at this
    simpa using hδ.add this
  · have h2 := h n hn x h0 h1
    rw [RL_eq_scaled hn h0 (h1.trans hXn)]
    have e : ∑ s ∈ Finset.range (n + 1), binW n (x / n) s * hh s -
        x * (Hn (n - 1) - Real.log n) - x * Real.log x -
        (EhP x - x * Real.eulerMascheroniConstant - x * Real.log x) =
        (∑ s ∈ Finset.range (n + 1), binW n (x / n) s * hh s - EhP x) -
          x * (Hn (n - 1) - Real.log n - Real.eulerMascheroniConstant) := by ring
    rw [e]
    have h3 : |x * (Hn (n - 1) - Real.log n - Real.eulerMascheroniConstant)| ≤
        X * |Hn (n - 1) - Real.log n - Real.eulerMascheroniConstant| := by
      rw [abs_mul, abs_of_nonneg h0]; gcongr
    calc _ ≤ |∑ s ∈ Finset.range (n + 1), binW n (x / n) s * hh s - EhP x| +
          |x * (Hn (n - 1) - Real.log n - Real.eulerMascheroniConstant)| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
      _ ≤ _ := add_le_add h2 h3

/-- The Poisson identity `E h_Y = x (ln x + γ + E_1(x))`, `Y ~ Poi(x)`, in the form
`r(x) = E h_Y - γ x - x ln x`. -/
theorem rr_closed {x : ℝ} (hx : 0 ≤ x) :
    rr x = EhP x - x * Real.eulerMascheroniConstant - x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · have : EhP 0 = 0 := by
      unfold EhP
      rw [tsum_eq_single 0 (fun s hs => by simp [kk, hs])]; simp [hh_zero]
    simp [rr_zero, this]
  · obtain ⟨δ, hδ, h⟩ := RL_unif_closed hx.le
    refine tendsto_nhds_unique (tendsto_RL hx) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδ
    filter_upwards [eventually_ge_atTop ⌈x⌉₊, eventually_ge_atTop 1] with n hn hn1
    exact h n (Nat.ceil_le.1 hn) hn1 x hx.le le_rfl

lemma continuousOn_rr : ContinuousOn rr (Ici 0) := by
  have h : Continuous fun x : ℝ => EhP x - x * Real.eulerMascheroniConstant - x * Real.log x := by
    have h1 : Continuous EhP := continuous_tsum_kk abs_hh_le
    have h2 := Real.continuous_mul_log
    fun_prop
  exact h.continuousOn.congr fun x hx => rr_closed hx

/-- **Lemma 5(ii)**: `R_n^L(x/n) → r(x)` uniformly on `[0,X]`. -/
theorem RL_unif {X : ℝ} (hX : 0 ≤ X) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n : ℕ, X ≤ n → 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ X →
      |RL n (x / n) - rr x| ≤ δ n := by
  obtain ⟨δ, hδ, h⟩ := RL_unif_closed hX
  exact ⟨δ, hδ, fun n h1 h2 x h3 h4 => by rw [rr_closed h3]; exact h n h1 h2 x h3 h4⟩

lemma exp_neg_le_half {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 * Real.exp (-(x / 2)) := by
  rw [one_mul, Real.exp_le_exp]; linarith

/-- **Lemma 5(ii)** in weighted form. -/
theorem UC_RL : UC (fun n x => RL n (x / n)) rr := by
  refine UC_of_bounds (A := 1) zero_le_one (fun n hn x h0 h1 => ?_) (fun x hx => ?_) fun X hX => ?_
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_of_nonneg (RL_nonneg n (div_nonneg h0 hn0.le) ((div_le_one hn0).2 h1))]
    exact (RL_le_exp hn h0 h1).trans (exp_neg_le_half h0)
  · rw [abs_of_nonneg (rr_nonneg hx)]; exact (rr_lt_exp hx).le.trans (exp_neg_le_half hx)
  · obtain ⟨δ, hδ, h⟩ := RL_unif hX
    exact ⟨δ, hδ, fun n h1 h2 x h3 h4 => h n h1 (by omega) x h3 h4⟩

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
