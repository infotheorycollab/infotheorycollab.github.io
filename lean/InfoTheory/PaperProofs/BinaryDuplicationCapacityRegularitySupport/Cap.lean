import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Capacity: bounds, attainment, uniqueness, KKT conditions, mass bounds -/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

/-! ### Input laws -/

/-- Geometric input law. -/
noncomputable def GP (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) : PosIntDist where
  pmf := fun r => (1 - θ) * θ ^ r
  nonneg := fun r => mul_nonneg (by linarith) (by positivity)
  summable := (summable_geometric_of_lt_one h0.le h1).mul_left _
  tsum_one := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0.le h1, mul_inv_cancel₀ (by linarith)]
  mean_summable := by
    have h : ‖θ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos h0]
    have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 h).add
      (summable_geometric_of_lt_one h0.le h1)
    refine (h2.mul_left (1 - θ)).congr fun r => ?_
    push_cast; ring

/-- Point mass at input index `k` (run length `k + 1`). -/
noncomputable def pm (k : ℕ) : PosIntDist where
  pmf := fun r => if r = k then 1 else 0
  nonneg := fun r => by split_ifs <;> norm_num
  summable := (hasSum_ite_eq k (1 : ℝ)).summable
  tsum_one := (hasSum_ite_eq k (1 : ℝ)).tsum_eq
  mean_summable := by
    apply summable_of_ne_finset_zero (s := {k})
    intro r hr
    simp only [Finset.mem_singleton] at hr
    simp [hr]

lemma mean_pm (k : ℕ) : meanRunLen (pm k) = ((k + 1 : ℕ) : ℝ) := by
  unfold meanRunLen
  rw [tsum_eq_single k (fun r hr => by simp [pm, hr])]
  simp [pm]

/-- Mixture `(1 - t) P + t P'`. -/
noncomputable def mixd (P P' : PosIntDist) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : PosIntDist where
  pmf := fun r => (1 - t) * P.pmf r + t * P'.pmf r
  nonneg := fun r => add_nonneg (mul_nonneg (by linarith) (P.nonneg r)) (mul_nonneg h0 (P'.nonneg r))
  summable := (P.summable.mul_left _).add (P'.summable.mul_left _)
  tsum_one := by
    have := ((P_hasSum P).mul_left (1 - t)).add ((P_hasSum P').mul_left t)
    rw [this.tsum_eq]; ring
  mean_summable := by
    have := (P.mean_summable.mul_left (1 - t)).add (P'.mean_summable.mul_left t)
    refine this.congr fun r => by ring

lemma mean_mixd (P P' : PosIntDist) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    meanRunLen (mixd P P' t h0 h1) = (1 - t) * meanRunLen P + t * meanRunLen P' := by
  have := ((mean_hasSum P).mul_left (1 - t)).add ((mean_hasSum P').mul_left t)
  rw [← this.tsum_eq]
  exact tsum_congr fun r => by simp only [mixd]; ring

lemma out_mixd (p : ℝ) (P P' : PosIntDist) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℕ) :
    out p (mixd P P' t h0 h1) s = (1 - t) * out p P s + t * out p P' s := by
  unfold out
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by simp only [mixd]; ring

lemma avgD_mixd (p : ℝ) (P P' : PosIntDist) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (Q : ℕ → ℝ) :
    avgD p (mixd P P' t h0 h1) Q =
      ENNReal.ofReal (1 - t) * avgD p P Q + ENNReal.ofReal t * avgD p P' Q := by
  unfold avgD
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun r => ?_
  have e : (mixd P P' t h0 h1).pmf r = (1 - t) * P.pmf r + t * P'.pmf r := rfl
  rw [e, ENNReal.ofReal_add (mul_nonneg (by linarith) (P.nonneg r)) (mul_nonneg h0 (P'.nonneg r)),
    ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul h0]
  ring

lemma avgD_pm (p : ℝ) (k : ℕ) (Q : ℕ → ℝ) : avgD p (pm k) Q = D (W p k) Q := by
  unfold avgD
  rw [tsum_eq_single k (fun r hr => by simp [pm, hr])]
  simp [pm]

@[simp] lemma D_self (U : ℕ → ℝ) : D U U = 0 := by simp [D]

/-! ### Boundedness -/

variable {p : ℝ}

lemma D_row_GP (h0 : 0 < p) (h1 : p < 1) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1) (r : ℕ) :
    D (W p r) (out p (GP θ t0 t1)) ≤ ENNReal.ofReal (-Real.log ((1 - θ) * θ ^ r)) := by
  have hθ : 0 < 1 - θ := by linarith
  exact D_le_of_dom (by positivity) (W_nonneg h0 h1 r) (W_hasSum h0 h1 r)
    (out_nonneg h0 h1 _) (out_hasSum_one h0 h1 _) (fun s => le_out h0 h1 (GP θ t0 t1) r s)

/-- `I(P) + κ ≤ log (1 + e^κ) · E[R]`. -/
lemma info_le (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) (P : PosIntDist) :
    info p P ≤ ENNReal.ofReal (Real.log (1 + Real.exp κ) * meanRunLen P - κ) := by
  have hM := Real.exp_pos κ
  set M := Real.exp κ with hMdef
  have hκ : κ = Real.log M := by rw [hMdef, Real.log_exp]
  have t0 : 0 < 1 / (1 + M) := by positivity
  have t1 : 1 / (1 + M) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have e : ∀ r : ℕ, -Real.log ((1 - 1 / (1 + M)) * (1 / (1 + M)) ^ r) =
      Real.log (1 + M) * ((r + 1 : ℕ) : ℝ) - κ := by
    intro r
    have : 1 - 1 / (1 + M) = M / (1 + M) := by field_simp; ring
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_div hM.ne' (by positivity), Real.log_div one_ne_zero (by positivity), Real.log_one,
      hκ]
    push_cast; ring
  refine (info_le_avgD h0 h1 P (out_nonneg h0 h1 (GP _ t0 t1))).trans (avgD_le P (fun r => ?_)
    (fun r => ?_))
  · have h2 : κ ≤ Real.log (1 + M) := by
      rw [hκ]; exact Real.log_le_log hM (by linarith)
    have h3 : 0 ≤ Real.log (1 + M) := Real.log_nonneg (by linarith)
    have h4 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    nlinarith
  · rw [← e r]; exact D_row_GP h0 h1 t0 t1 r

lemma info_ne_top (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) : info p P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (info_le h0 h1 0 P)

lemma mean_pos (P : PosIntDist) : 0 < meanRunLen P := lt_of_lt_of_le one_pos (one_le_mean P)

lemma rate_le (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) (P : PosIntDist) :
    rate κ p P ≤ Real.log (1 + Real.exp κ) := by
  unfold rate
  rw [div_le_iff₀ (mean_pos P)]
  have h := info_le h0 h1 κ P
  have hn : 0 ≤ Real.log (1 + Real.exp κ) * meanRunLen P - κ := by
    have h2 : κ ≤ Real.log (1 + Real.exp κ) := by
      calc κ = Real.log (Real.exp κ) := (Real.log_exp κ).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos κ) (by linarith)
    have h3 : 0 ≤ Real.log (1 + Real.exp κ) := Real.log_nonneg (by linarith [Real.exp_pos κ])
    nlinarith [one_le_mean P]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hn] at this
  linarith

lemma rate_bdd (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) : BddAbove (Set.range (rate κ p)) :=
  ⟨_, by rintro _ ⟨P, rfl⟩; exact rate_le h0 h1 κ P⟩

lemma rate_le_cap (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) (P : PosIntDist) : rate κ p P ≤ cap κ p :=
  le_csSup (rate_bdd h0 h1 κ) ⟨P, rfl⟩

lemma cap_le (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) : cap κ p ≤ Real.log (1 + Real.exp κ) :=
  csSup_le ⟨_, pm 0, rfl⟩ (by rintro _ ⟨P, rfl⟩; exact rate_le h0 h1 κ P)

/-- Real form: `I(P) + κ ≤ c(p) E[R]`. -/
lemma info_le_cap (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) (P : PosIntDist) :
    (info p P).toReal + κ ≤ cap κ p * meanRunLen P := by
  have := rate_le_cap h0 h1 κ P
  rwa [rate, div_le_iff₀ (mean_pos P)] at this

lemma kap_le (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) (r : ℕ) :
    0 ≤ cap κ p * ((r + 1 : ℕ) : ℝ) - κ := by
  have := info_le_cap h0 h1 κ (pm r)
  rw [mean_pm] at this
  linarith [ENNReal.toReal_nonneg (a := info p (pm r))]

/-- Weak duality: a linear bound on all row divergences bounds the capacity. -/
theorem cap_le_of_dual (h0 : 0 < p) (h1 : p < 1) {κ c : ℝ} {Q : ℕ → ℝ} (hQ : ∀ s, 0 ≤ Q s)
    (hc : ∀ r : ℕ, 0 ≤ c * ((r + 1 : ℕ) : ℝ) - κ)
    (h : ∀ r : ℕ, D (W p r) Q ≤ ENNReal.ofReal (c * ((r + 1 : ℕ) : ℝ) - κ)) : cap κ p ≤ c := by
  refine csSup_le ⟨_, pm 0, rfl⟩ ?_
  rintro _ ⟨P, rfl⟩
  have h2 := (info_le_avgD h0 h1 P hQ).trans (avgD_le P hc h)
  have h3 : 0 ≤ c * meanRunLen P - κ := by
    have h4 := hc 0
    have h5 := one_le_mean P
    have hs : HasSum (fun r : ℕ => P.pmf r * (c * ((r + 1 : ℕ) : ℝ) - κ)) (c * meanRunLen P - κ) := by
      have := ((mean_hasSum P).mul_left c).sub ((P_hasSum P).mul_right κ)
      simp only [one_mul] at this
      refine this.congr_fun fun r => by ring
    exact hs.nonneg fun r => mul_nonneg (P.nonneg r) (hc r)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_ofReal h3] at this
  rw [rate, div_le_iff₀ (mean_pos P)]
  linarith

/-! ### Fatou for extended series -/

lemma tsum_fatou {f : ℕ → ℕ → ℝ≥0∞} {g : ℕ → ℝ≥0∞} {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : ∀ s, Tendsto (fun n => f n s) atTop (𝓝 (g s))) (ha : ∀ᶠ n in atTop, ∑' s, f n s ≤ a n)
    (hb : Tendsto a atTop (𝓝 b)) : ∑' s, g s ≤ b := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have h1 : Tendsto (fun n => ∑ s ∈ F, f n s) atTop (𝓝 (∑ s ∈ F, g s)) :=
    tendsto_finsetSum _ fun s _ => hf s
  exact le_of_tendsto_of_tendsto h1 hb (ha.mono fun n hn => (ENNReal.sum_le_tsum F).trans hn)

lemma klt_tendsto {u v : ℕ → ℝ} {a b : ℝ} (hb : 0 < b) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) : Tendsto (fun n => klt (u n) (v n)) atTop (𝓝 (klt a b)) := by
  have hev : ∀ᶠ n in atTop, 0 < v n := hv.eventually (lt_mem_nhds hb)
  have h1 : ∀ x y : ℝ, 0 < y → klt x y = x * Real.log x - x * Real.log y - x + y := by
    intro x y hy
    unfold klt
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_div hx hy.ne']; ring
  rw [h1 a b hb]
  have h2 : Tendsto (fun n => u n * Real.log (u n) - u n * Real.log (v n) - u n + v n) atTop
      (𝓝 (a * Real.log a - a * Real.log b - a + b)) :=
    ((((Real.continuous_mul_log.tendsto a).comp hu).sub
      (hu.mul ((Real.continuousAt_log hb.ne').tendsto.comp hv))).sub hu).add hv
  exact h2.congr' (hev.mono fun n hn => (h1 _ _ hn).symm)

/-- Lower semicontinuity of the divergence in the second argument along pointwise limits. -/
lemma kt_tendsto_right {u : ℝ} (hu : 0 ≤ u) {v : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hv0 : ∀ n, 0 ≤ v n)
    (hv : Tendsto v atTop (𝓝 b)) : Tendsto (fun n => kt u (v n)) atTop (𝓝 (kt u b)) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp only [kt_zero_left]
    exact (ENNReal.continuous_ofReal.tendsto b).comp hv
  rcases hb.eq_or_lt with rfl | hb
  · rw [kt_eq_top hu.ne']
    refine ENNReal.tendsto_nhds_top fun N => ?_
    -- once `v n < u e^{-(N+u+1)/u}`, the term exceeds `N`
    have hpos : 0 < u * Real.exp (-((N + u + 1) / u)) := by positivity
    filter_upwards [hv.eventually (gt_mem_nhds hpos)] with n hn
    rcases (hv0 n).eq_or_lt with h | h
    · rw [← h, kt_eq_top hu.ne']; exact ENNReal.natCast_lt_top N
    · rw [kt_of_pos h, ← ENNReal.ofReal_natCast]
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg N)]
      have h1 : (N + u + 1) / u ≤ Real.log (u / v n) := by
        rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h]
        have h2 : Real.exp ((N + u + 1) / u) * Real.exp (-((N + u + 1) / u)) = 1 := by
          rw [← Real.exp_add]; simp
        have h3 := mul_lt_mul_of_pos_left hn (Real.exp_pos ((N + u + 1) / u))
        nlinarith
      have h4 : u * ((N + u + 1) / u) = N + u + 1 := by field_simp
      have h5 := mul_le_mul_of_nonneg_left h1 hu.le
      unfold klt; linarith
  · have h2 := (ENNReal.continuous_ofReal.tendsto _).comp
      (klt_tendsto hb (tendsto_const_nhds (x := u)) hv)
    rw [kt_of_pos hb]
    refine h2.congr' ?_
    filter_upwards [hv.eventually (lt_mem_nhds hb)] with n hn
    simp [Function.comp, kt_of_pos hn]

/-! ### Injectivity -/

lemma out_injective (h1 : p < 1) {P P' : PosIntDist} (h : out p P = out p P') :
    P.pmf = P'.pmf := by
  funext r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have := congrFun h r
    unfold out at this
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun i hi => by
      rw [ih i (mem_range.1 hi)]] at this
    have hw : W p r r ≠ 0 := by
      rw [W_eq le_rfl]; simp; intro h2; linarith
    exact mul_right_cancel₀ hw (add_left_cancel this)

lemma PosIntDist_ext {P P' : PosIntDist} (h : P.pmf = P'.pmf) : P = P' := by
  cases P; cases P'; simp only at h; subst h; rfl

/-! ### KKT conditions -/

/-- `P` is optimal at `(κ, p)`. -/
def IsOpt (κ p : ℝ) (P : PosIntDist) : Prop := rate κ p P = cap κ p

lemma IsOpt.info_eq {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P) :
    (info p P).toReal + κ = cap κ p * meanRunLen P := by
  have : rate κ p P = cap κ p := h
  rwa [rate, div_eq_iff (mean_pos P).ne'] at this

lemma info_self (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) : avgD p P (out p P) = info p P := rfl

/-- Row-divergence bound after mixing in run length `r + 1`. -/
lemma kkt_mix (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P) (r : ℕ)
    {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    D (W p r) (out p (mixd P (pm r) t t0.le t1.le)) ≤
      ENNReal.ofReal (cap κ p * ((r + 1 : ℕ) : ℝ) - κ) := by
  set Pt := mixd P (pm r) t t0.le t1.le
  have hQ := out_nonneg h0 h1 Pt
  have e1 : info p Pt = ENNReal.ofReal (1 - t) * avgD p P (out p Pt) +
      ENNReal.ofReal t * D (W p r) (out p Pt) := by
    rw [← avgD_pm, ← avgD_mixd]; rfl
  have hfin := info_ne_top h0 h1 Pt
  have hD : D (W p r) (out p Pt) ≠ ⊤ := by
    intro hD
    rw [e1, hD, ENNReal.mul_top (by simpa using t0), add_top] at hfin
    exact hfin rfl
  have ht' : (0 : ℝ) < 1 - t := by linarith
  have hA : avgD p P (out p Pt) ≠ ⊤ := by
    intro hA
    rw [e1, hA, ENNReal.mul_top (by simpa using ht'), top_add] at hfin
    exact hfin rfl
  have e2 : (info p Pt).toReal = (1 - t) * (avgD p P (out p Pt)).toReal +
      t * (D (W p r) (out p Pt)).toReal := by
    rw [e1, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht'.le, ENNReal.toReal_ofReal t0.le]
  have h3 := ENNReal.toReal_mono hA (info_le_avgD h0 h1 P hQ)
  have h4 := info_le_cap h0 h1 κ Pt
  rw [e2, mean_mixd, mean_pm] at h4
  have h5 := h.info_eq
  rw [← ENNReal.ofReal_toReal hD]
  apply ENNReal.ofReal_le_ofReal
  have h6 := mul_le_mul_of_nonneg_left h3 ht'.le
  nlinarith

/-- **KKT inequality**: `D(W_r ‖ P W_p) ≤ c(p) r - κ` for every run length. -/
theorem kkt_le (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P) (r : ℕ) :
    D (W p r) (out p P) ≤ ENNReal.ofReal (cap κ p * ((r + 1 : ℕ) : ℝ) - κ) := by
  have ht : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := fun n =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tsum_fatou (f := fun n s => kt (W p r s)
    (out p (mixd P (pm r) _ (ht n).1.le (ht n).2.le) s))
    (a := fun _ => ENNReal.ofReal (cap κ p * ((r + 1 : ℕ) : ℝ) - κ)) (fun s => ?_)
    (Eventually.of_forall fun n => kkt_mix h0 h1 h r (ht n).1 (ht n).2) tendsto_const_nhds
  refine kt_tendsto_right (W_nonneg h0 h1 r s) (out_nonneg h0 h1 P s)
    (fun n => out_nonneg h0 h1 _ s) ?_
  simp only [out_mixd]
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).mul_const (out p P s) |>.add
    (hlim.mul_const (out p (pm r) s))
  simpa using this

/-- **KKT equality on the support.** -/
theorem kkt_eq (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P) {r : ℕ}
    (hr : P.pmf r ≠ 0) :
    D (W p r) (out p P) = ENNReal.ofReal (cap κ p * ((r + 1 : ℕ) : ℝ) - κ) := by
  have hle := kkt_le h0 h1 h
  have hfin : ∀ r, D (W p r) (out p P) ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle r)
  have hI : info p P = ∑' r, ENNReal.ofReal (P.pmf r * (D (W p r) (out p P)).toReal) := by
    unfold info
    refine tsum_congr fun r => ?_
    rw [ENNReal.ofReal_mul (P.nonneg r), ENNReal.ofReal_toReal (hfin r)]
  have hle' : ∀ r, (D (W p r) (out p P)).toReal ≤ cap κ p * ((r + 1 : ℕ) : ℝ) - κ := fun r => by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle r)
    rwa [ENNReal.toReal_ofReal (kap_le h0 h1 κ r)] at this
  have hs : HasSum (fun r : ℕ => P.pmf r * (cap κ p * ((r + 1 : ℕ) : ℝ) - κ))
      (cap κ p * meanRunLen P - κ) := by
    have := ((mean_hasSum P).mul_left (cap κ p)).sub ((P_hasSum P).mul_right κ)
    simp only [one_mul] at this
    refine this.congr_fun fun r => by ring
  have hnn : ∀ r, 0 ≤ P.pmf r * (D (W p r) (out p P)).toReal := fun r =>
    mul_nonneg (P.nonneg r) ENNReal.toReal_nonneg
  have hs2 : Summable fun r => P.pmf r * (D (W p r) (out p P)).toReal :=
    Summable.of_nonneg_of_le hnn (fun r => mul_le_mul_of_nonneg_left (hle' r) (P.nonneg r))
      hs.summable
  have hs3 : HasSum (fun r => P.pmf r * (D (W p r) (out p P)).toReal)
      (cap κ p * meanRunLen P - κ) := by
    have h5 := h.info_eq
    rw [hI, ← ENNReal.ofReal_tsum_of_nonneg hnn hs2, ENNReal.toReal_ofReal (tsum_nonneg hnn)] at h5
    have := hs2.hasSum
    rwa [show ∑' r, P.pmf r * (D (W p r) (out p P)).toReal = cap κ p * meanRunLen P - κ by
      linarith] at this
  have h0' := hs.sub hs3
  rw [sub_self] at h0'
  have h6 := (hasSum_zero_iff_of_nonneg (fun r => by
    have := mul_le_mul_of_nonneg_left (hle' r) (P.nonneg r)
    exact sub_nonneg.2 this)).1 h0'
  have h7 := congrFun h6 r
  simp only [Pi.zero_apply] at h7
  rw [← mul_sub] at h7
  have h8 := (mul_eq_zero.1 h7).resolve_left hr
  rw [← ENNReal.ofReal_toReal (hfin r)]
  congr 1; linarith

/-! ### Uniqueness -/

theorem opt_unique (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P P' : PosIntDist} (h : IsOpt κ p P)
    (h' : IsOpt κ p P') : P = P' := by
  set M := mixd P P' (1 / 2) (by norm_num) (by norm_num)
  have hQ := out_nonneg h0 h1 M
  have e1 : info p M = ENNReal.ofReal (1 / 2) * avgD p P (out p M) +
      ENNReal.ofReal (1 / 2) * avgD p P' (out p M) := by
    have := avgD_mixd p P P' (1 / 2) (by norm_num) (by norm_num) (out p M)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
    exact this
  have hfin := info_ne_top h0 h1 M
  have hh : (0 : ℝ≥0∞) ≠ ENNReal.ofReal (1 / 2) := (ENNReal.ofReal_pos.2 (by norm_num)).ne
  have hA : avgD p P (out p M) ≠ ⊤ := by
    intro hA; rw [e1, hA, ENNReal.mul_top hh.symm, top_add] at hfin; exact hfin rfl
  have hA' : avgD p P' (out p M) ≠ ⊤ := by
    intro hA; rw [e1, hA, ENNReal.mul_top hh.symm, add_top] at hfin; exact hfin rfl
  have g := golden h0 h1 P hQ
  have g' := golden h0 h1 P' hQ
  have hD : D (out p P) (out p M) ≠ ⊤ := fun hD => hA (by rw [g, hD, add_top])
  have hD' : D (out p P') (out p M) ≠ ⊤ := fun hD => hA' (by rw [g', hD, add_top])
  have e2 : (info p M).toReal = 1 / 2 * ((info p P).toReal + (D (out p P) (out p M)).toReal) +
      1 / 2 * ((info p P').toReal + (D (out p P') (out p M)).toReal) := by
    rw [e1, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA'), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), g, g', ENNReal.toReal_add (info_ne_top h0 h1 P) hD,
      ENNReal.toReal_add (info_ne_top h0 h1 P') hD']
  have h4 := info_le_cap h0 h1 κ M
  rw [e2, mean_mixd] at h4
  have h5 := h.info_eq
  have h6 := h'.info_eq
  have n1 := ENNReal.toReal_nonneg (a := D (out p P) (out p M))
  have n2 := ENNReal.toReal_nonneg (a := D (out p P') (out p M))
  have z1 : (D (out p P) (out p M)).toReal = 0 := by nlinarith
  have z2 : (D (out p P') (out p M)).toReal = 0 := by nlinarith
  have w1 := eq_of_D_eq_zero (out_nonneg h0 h1 P) hQ
    ((ENNReal.toReal_eq_zero_iff _).1 z1 |>.resolve_right hD)
  have w2 := eq_of_D_eq_zero (out_nonneg h0 h1 P') hQ
    ((ENNReal.toReal_eq_zero_iff _).1 z2 |>.resolve_right hD')
  exact PosIntDist_ext (out_injective h1 (w1.trans w2.symm))

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
