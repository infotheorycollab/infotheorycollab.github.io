import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Channel
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Capacity: bounds, attainment, uniqueness, KKT conditions, mass bounds, infinite support

Adapted from the geometric sticky channel development to the single-duplication kernel. -/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

open InfoTheory.Problems.BinaryDuplicationChannel
open InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity (klt kt D klt_tangent klt_nonneg
  klt_zero_left kt_of_pos kt_zero_left kt_self kt_eq_top eq_of_kt_eq_zero eq_of_D_eq_zero
  D_ne_top_pos D_le_of_dom ofReal_tsum_le le_D_of_ratio tonelli P_hasSum mean_hasSum one_le_mean
  GP pm mean_pm mixd mean_mixd D_self tsum_fatou klt_tendsto kt_tendsto_right PosIntDist_ext)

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

variable {p : ℝ}

lemma D_row_GP (h0 : 0 < p) (h1 : p < 1) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1) (r : ℕ) :
    D (W p r) (out p (GP θ t0 t1)) ≤ ENNReal.ofReal (-Real.log ((1 - θ) * θ ^ r)) := by
  have hθ : 0 < 1 - θ := by linarith
  exact D_le_of_dom (by positivity) (W_nonneg h0 h1 r) (W_hasSum r)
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
      rw [W_diag]; exact pow_ne_zero _ (by linarith)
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

/-! ### Attainment through a nonnegative dual functional -/

/-- **Attainment.** Any positive capacity value is attained. -/
theorem exists_opt (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} (hc : 0 < cap κ p) :
    ∃ P, IsOpt κ p P := by
  set c := cap κ p with hcdef
  -- reference law with decay rate `c / 2`
  set θ := Real.exp (-(c / 2)) with hθ
  have t0 : 0 < θ := Real.exp_pos _
  have t1 : θ < 1 := by rw [hθ, Real.exp_lt_one_iff]; linarith
  set Q := out p (GP θ t0 t1) with hQdef
  have hQ0 : ∀ s, 0 < Q s := fun s =>
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (pow_pos t0 s)) (W_pos h0 h1 le_rfl (by omega)))
      (le_out h0 h1 (GP θ t0 t1) s s)
  have hrow := D_row_GP h0 h1 t0 t1
  set φ : ℕ → ℝ := fun r => (D (W p r) Q).toReal with hφ
  have hlog : ∀ r : ℕ, -Real.log ((1 - θ) * θ ^ r) = -Real.log (1 - θ) + r * (c / 2) := by
    intro r
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, hθ, Real.log_exp]; ring
  have hlog1 : 0 ≤ -Real.log (1 - θ) := by
    have := Real.log_nonpos (x := 1 - θ) (by linarith) (by linarith); linarith
  have hφle : ∀ r : ℕ, φ r ≤ -Real.log (1 - θ) + r * (c / 2) := by
    intro r
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrow r)
    rwa [ENNReal.toReal_ofReal (by rw [hlog]; positivity), hlog] at this
  have hfin : ∀ r, D (W p r) Q ≠ ⊤ := fun r => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hrow r)
  set K : ℝ := -Real.log (1 - θ) + |κ| with hK
  have hK0 : 0 ≤ K := by positivity
  set ψ : ℕ → ℝ := fun r => c * ((r + 1 : ℕ) : ℝ) - κ - φ r + K with hψ
  have hψlb : ∀ r : ℕ, c / 2 * ((r + 1 : ℕ) : ℝ) ≤ ψ r := by
    intro r
    have := hφle r
    simp only [hψ, hK]; push_cast
    have := le_abs_self κ
    nlinarith
  have hψ0 : ∀ r, 0 ≤ ψ r := fun r => le_trans (by positivity) (hψlb r)
  -- the key identity
  have key : ∀ P : PosIntDist, D (out p P) Q + ∑' r, ENNReal.ofReal (P.pmf r * ψ r) =
      ENNReal.ofReal (c * meanRunLen P - κ - (info p P).toReal + K) := by
    intro P
    have g := golden h0 h1 P (fun s => (hQ0 s).le)
    have hφs : HasSum (fun r => P.pmf r * φ r) (avgD p P Q).toReal := by
      have hle : ∀ r : ℕ, P.pmf r * φ r ≤
          P.pmf r * (-Real.log (1 - θ) + ((r + 1 : ℕ) : ℝ) * (c / 2)) := fun r => by
        apply mul_le_mul_of_nonneg_left _ (P.nonneg r)
        have := hφle r; push_cast; nlinarith
      have hs1 : Summable fun r : ℕ =>
          P.pmf r * (-Real.log (1 - θ) + ((r + 1 : ℕ) : ℝ) * (c / 2)) := by
        refine ((P.summable.mul_right (-Real.log (1 - θ))).add
          (P.mean_summable.mul_right (c / 2))).congr fun r => by ring
      have hnn : ∀ r, 0 ≤ P.pmf r * φ r := fun r =>
        mul_nonneg (P.nonneg r) ENNReal.toReal_nonneg
      have hs := Summable.of_nonneg_of_le hnn hle hs1
      have : avgD p P Q = ENNReal.ofReal (∑' r, P.pmf r * φ r) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
        refine tsum_congr fun r => ?_
        rw [ENNReal.ofReal_mul (P.nonneg r), hφ, ENNReal.ofReal_toReal (hfin r)]
      rw [this, ENNReal.toReal_ofReal (tsum_nonneg hnn)]
      exact hs.hasSum
    have hAfin : avgD p P Q ≠ ⊤ := by
      intro h
      have : avgD p P Q ≤ ENNReal.ofReal ((c / 2) * meanRunLen P -
          (c / 2 + Real.log (1 - θ))) := by
        refine avgD_le P (fun r => ?_) (fun r => ?_)
        · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
        · refine (hrow r).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [hlog]; push_cast; linarith
      rw [h] at this
      exact absurd this (by simp)
    have hDfin : D (out p P) Q ≠ ⊤ := fun h => hAfin (by rw [g, h, add_top])
    have e1 : (avgD p P Q).toReal = (info p P).toReal + (D (out p P) Q).toReal := by
      rw [g, ENNReal.toReal_add (info_ne_top h0 h1 P) hDfin]
    have hψs : HasSum (fun r => P.pmf r * ψ r) (c * meanRunLen P - κ - (avgD p P Q).toReal + K) := by
      have := ((((mean_hasSum P).mul_left c).sub ((P_hasSum P).mul_right κ)).sub hφs).add
        ((P_hasSum P).mul_right K)
      simp only [one_mul] at this
      refine this.congr_fun fun r => ?_
      simp only [hψ]; ring
    have hnn : ∀ r, 0 ≤ P.pmf r * ψ r := fun r => mul_nonneg (P.nonneg r) (hψ0 r)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hψs.summable, hψs.tsum_eq,
      ← ENNReal.ofReal_toReal hDfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (hψs.nonneg hnn),
      e1]
    congr 1; ring
  -- maximizing sequence
  have hseq : ∀ n : ℕ, ∃ P : PosIntDist, c - c / 4 / ((n : ℝ) + 1) < rate κ p P := by
    intro n
    have : c - c / 4 / ((n : ℝ) + 1) < cap κ p := by
      have : 0 < c / 4 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup (s := Set.range (rate κ p)) ⟨_, pm 0, rfl⟩ this
    exact ⟨P, hP⟩
  choose P hP using hseq
  have hdef : ∀ n, c * meanRunLen (P n) - κ - (info p (P n)).toReal ≤
      c / 4 / ((n : ℝ) + 1) * meanRunLen (P n) := by
    intro n
    have := hP n
    rw [rate, lt_div_iff₀ (mean_pos _)] at this
    linarith
  set B := 4 * K / c with hB
  have hmean : ∀ n, meanRunLen (P n) ≤ B := by
    intro n
    have k := key (P n)
    have hlow : ENNReal.ofReal (c / 2 * meanRunLen (P n)) ≤
        ∑' r, ENNReal.ofReal ((P n).pmf r * ψ r) := by
      have hs := (mean_hasSum (P n)).mul_left (c / 2)
      rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (by positivity)
        (mul_nonneg (by positivity) ((P n).nonneg r))) hs.summable]
      refine ENNReal.tsum_le_tsum fun r => ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (hψlb r) ((P n).nonneg r)
      linarith
    have h3 := hlow.trans (le_add_self.trans k.le)
    have hm := mean_pos (P n)
    have h4 := hdef n
    have h5 : c / 4 / ((n : ℝ) + 1) * meanRunLen (P n) ≤ c / 4 * meanRunLen (P n) := by
      apply mul_le_mul_of_nonneg_right _ hm.le
      apply div_le_self (by positivity); linarith [Nat.cast_nonneg (α := ℝ) n]
    have h6 : c / 2 * meanRunLen (P n) ≤
        c * meanRunLen (P n) - κ - (info p (P n)).toReal + K := by
      rcases le_or_gt (c * meanRunLen (P n) - κ - (info p (P n)).toReal + K) 0 with h | h
      · rw [ENNReal.ofReal_of_nonpos h] at h3
        have := ENNReal.ofReal_eq_zero.1 (le_antisymm h3 bot_le)
        nlinarith
      · exact (ENNReal.ofReal_le_ofReal_iff h.le).1 h3
    rw [hB, le_div_iff₀ hc]
    linarith
  -- compactness
  have hP1 : ∀ n r, (P n).pmf r ∈ Set.Icc (0 : ℝ) 1 := fun n r =>
    ⟨(P n).nonneg r, le_hasSum (P_hasSum (P n)) r fun j _ => (P n).nonneg j⟩
  have hcomp : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨x, -, σ, hσ, hx⟩ := hcomp.tendsto_subseq (x := fun n => (P n).pmf)
    (fun n => fun r _ => hP1 n r)
  have hx' : ∀ r, Tendsto (fun n => (P (σ n)).pmf r) atTop (𝓝 (x r)) := fun r =>
    (tendsto_pi_nhds.1 hx) r
  have hx0 : ∀ r, 0 ≤ x r := fun r => ge_of_tendsto' (hx' r) fun n => (P (σ n)).nonneg r
  have hsum_le : ∀ F : Finset ℕ, ∑ r ∈ F, x r ≤ 1 := fun F =>
    le_of_tendsto' (tendsto_finsetSum F fun r _ => hx' r) fun n =>
      sum_le_hasSum F (fun j _ => (P (σ n)).nonneg j) (P_hasSum _)
  have hxs : Summable x := summable_of_sum_le hx0 hsum_le
  have hmean_le : ∀ F : Finset ℕ, ∑ r ∈ F, ((r + 1 : ℕ) : ℝ) * x r ≤ B := fun F =>
    le_of_tendsto' (tendsto_finsetSum F fun r _ => (hx' r).const_mul _) fun n =>
      (sum_le_hasSum F (fun j _ => mul_nonneg (by positivity) ((P (σ n)).nonneg j))
        (mean_hasSum _)).trans (hmean _)
  have hxm : Summable fun r : ℕ => ((r + 1 : ℕ) : ℝ) * x r :=
    summable_of_sum_le (fun r => mul_nonneg (by positivity) (hx0 r)) hmean_le
  have hB0 : 0 < B := lt_of_lt_of_le (mean_pos (P 0)) (hmean 0)
  have htight : ∀ n N : ℕ, 1 - B / ((N : ℝ) + 1) ≤ ∑ r ∈ range N, (P n).pmf r := by
    intro n N
    have hs := ((mean_hasSum (P n)).div_const ((N : ℝ) + 1))
    have hge : HasSum (fun r => (P n).pmf r - if r ∈ range N then (P n).pmf r else 0)
        (1 - ∑ r ∈ range N, (P n).pmf r) := by
      refine (P_hasSum (P n)).sub ?_
      have : HasSum (fun r => if r ∈ range N then (P n).pmf r else 0)
          (∑ r ∈ range N, if r ∈ range N then (P n).pmf r else 0) :=
        hasSum_sum_of_ne_finset_zero (fun r hr => by simp [hr])
      rwa [sum_congr rfl fun r hr => if_pos hr] at this
    have := hasSum_le (fun r => ?_) hge hs
    · have h3 : meanRunLen (P n) / ((N : ℝ) + 1) ≤ B / ((N : ℝ) + 1) := by
        gcongr; exact hmean n
      linarith
    · have hn := (P n).nonneg r
      by_cases hr : r ∈ range N
      · simp only [hr, if_true, sub_self]; positivity
      · simp only [hr, if_false, sub_zero]
        rw [le_div_iff₀ (by positivity)]
        have : (N : ℝ) ≤ r := by exact_mod_cast (by simpa using hr : N ≤ r)
        push_cast; nlinarith
  have hx1 : ∑' r, x r = 1 := by
    apply le_antisymm (hxs.tsum_le_of_sum_le hsum_le)
    have h2 : ∀ N : ℕ, 1 - B / ((N : ℝ) + 1) ≤ ∑' r, x r := fun N =>
      (ge_of_tendsto' (tendsto_finsetSum (range N) fun r _ => hx' r) fun n =>
        htight (σ n) N).trans (hxs.sum_le_tsum _ fun j _ => hx0 j)
    have h3 : Tendsto (fun N : ℕ => 1 - B / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h3
    exact le_of_tendsto' h3 h2
  let Px : PosIntDist := ⟨x, hx0, hxs, hx1, hxm⟩
  refine ⟨Px, le_antisymm (rate_le_cap h0 h1 κ Px) ?_⟩
  -- lower semicontinuity
  have hout : ∀ s, Tendsto (fun n => out p (P (σ n)) s) atTop (𝓝 (out p Px s)) := fun s =>
    tendsto_finsetSum _ fun r _ => (hx' r).mul_const _
  have hlim : D (out p Px) Q + ∑' r, ENNReal.ofReal (Px.pmf r * ψ r) ≤ ENNReal.ofReal K := by
    unfold D
    rw [← ENNReal.tsum_add]
    refine tsum_fatou (f := fun n s => kt (out p (P (σ n)) s) (Q s) +
      ENNReal.ofReal ((P (σ n)).pmf s * ψ s))
      (a := fun n => ENNReal.ofReal (c / 4 / ((σ n : ℝ) + 1) * B + K)) (fun s => ?_)
      (Eventually.of_forall fun n => ?_) ?_
    · refine Tendsto.add ?_ ?_
      · simp only [kt_of_pos (hQ0 s)]
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (klt_tendsto (hQ0 s) (hout s) tendsto_const_nhds)
      · exact (ENNReal.continuous_ofReal.tendsto _).comp ((hx' s).mul_const _)
    · rw [ENNReal.tsum_add]
      have := key (P (σ n))
      unfold D at this
      rw [this]
      apply ENNReal.ofReal_le_ofReal
      have h4 := hdef (σ n)
      have h5 : c / 4 / ((σ n : ℝ) + 1) * meanRunLen (P (σ n)) ≤ c / 4 / ((σ n : ℝ) + 1) * B :=
        mul_le_mul_of_nonneg_left (hmean _) (by positivity)
      linarith
    · have h3 : Tendsto (fun n => c / 4 / ((σ n : ℝ) + 1) * B + K) atTop (𝓝 (0 * B + K)) := by
        refine Tendsto.add (Tendsto.mul_const _ ?_) tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).atTop_add tendsto_const_nhds)
      rw [zero_mul, zero_add] at h3
      exact (ENNReal.continuous_ofReal.tendsto _).comp h3
  rw [key Px, ENNReal.ofReal_le_ofReal_iff hK0] at hlim
  rw [rate, le_div_iff₀ (mean_pos Px)]
  linarith

/-! ### Positivity of capacity -/

lemma cap_ge_kappa (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) : κ ≤ cap κ p := by
  have := kap_le h0 h1 κ 0
  simp at this; linarith

/-- `c(p) ≥ (log 2 / 3)(1 - p)` in the binary case. -/
theorem cap_lower (h0 : 0 < p) (h1 : p < 1) : Real.log 2 / 3 * (1 - p) ≤ cap 0 p := by
  set P := mixd (pm 0) (pm 1) (1 / 2) (by norm_num) (by norm_num) with hP
  have hmean : meanRunLen P = 3 / 2 := by
    rw [hP, mean_mixd, mean_pm, mean_pm]; norm_num
  have ho0 : out p P 0 = (1 - p) / 2 := by
    rw [hP, out_mixd]
    simp [out, pm, W_diag]; ring
  have hQ := out_nonneg h0 h1 P
  have hQ1 := out_hasSum_one h0 h1 P
  have e1 : info p P = ENNReal.ofReal (1 / 2) * D (W p 0) (out p P) +
      ENNReal.ofReal (1 / 2) * D (W p 1) (out p P) := by
    have := avgD_mixd p (pm 0) (pm 1) (1 / 2) (by norm_num) (by norm_num) (out p P)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, avgD_pm, avgD_pm] at this
    exact this
  have hsplit : ∀ {U : ℕ → ℝ} {a : ℝ}, HasSum U a → ∀ α : ℝ,
      HasSum (fun s => U s * if s = 0 then α else 0) (U 0 * α) := fun {U a} _ α => by
    have := hasSum_single (f := fun s => U s * if s = 0 then α else 0) 0
      (fun s hs => by simp [hs])
    simpa using this
  have d0 : ENNReal.ofReal ((1 - p) * Real.log 2 - (1 - p) / 2) ≤ D (W p 0) (out p P) := by
    have hR : HasSum (fun s => Real.exp (if s = 0 then Real.log 2 else 0) * out p P s)
        (1 + (1 - p) / 2) := by
      have := hQ1.add (hsplit hQ1 1)
      rw [ho0, mul_one] at this
      refine this.congr_fun fun s => ?_
      by_cases hs : s = 0
      · simp [hs, Real.exp_log]; ring
      · simp [hs]
    have := le_D_of_ratio (W_nonneg h0 h1 0) hQ hQ1 hR (fun s => le_rfl)
      (hsplit (W_hasSum 0) (Real.log 2))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) this
    have : W p 0 0 = 1 - p := by rw [W_diag]; simp
    rw [this]; linarith
  have d1 : ENNReal.ofReal ((1 - p) / 2) ≤ D (W p 1) (out p P) := by
    have : kt (W p 1 0) (out p P 0) = ENNReal.ofReal ((1 - p) / 2) := by
      rw [W_zero (by norm_num), kt_zero_left, ho0]
    rw [← this]; exact ENNReal.le_tsum (f := fun s => kt (W p 1 s) (out p P s)) 0
  have hl := Real.log_two_gt_d9
  have h3 : ENNReal.ofReal ((1 - p) * Real.log 2 / 2) ≤ info p P := by
    rw [e1]
    calc ENNReal.ofReal ((1 - p) * Real.log 2 / 2)
        = ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((1 - p) * Real.log 2 - (1 - p) / 2) +
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((1 - p) / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
          congr 1; ring
      _ ≤ _ := by gcongr
  have h4 := ENNReal.toReal_mono (info_ne_top h0 h1 P) h3
  rw [ENNReal.toReal_ofReal (by nlinarith)] at h4
  have h5 := info_le_cap h0 h1 0 P
  rw [hmean] at h5
  linarith

theorem cap_pos (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} (hκ : 0 ≤ κ) : 0 < cap κ p := by
  have hz : 0 < cap 0 p := lt_of_lt_of_le
    (mul_pos (by positivity) (by linarith)) (cap_lower h0 h1)
  rcases hκ.eq_or_lt with rfl | hκ
  · exact hz
  · exact lt_of_lt_of_le hκ (cap_ge_kappa h0 h1 κ)

/-! ### Mass bounds -/

/-- `P*(r) ≤ e^{κ - c r}` for a run of length `r`. -/
theorem opt_mass_le (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P) (r : ℕ) :
    P.pmf r ≤ Real.exp (κ - cap κ p * ((r + 1 : ℕ) : ℝ)) := by
  rcases (P.nonneg r).eq_or_lt with hr | hr
  · rw [← hr]; positivity
  · have e := kkt_eq h0 h1 h hr.ne'
    have l := D_le_of_dom hr (W_nonneg h0 h1 r) (W_hasSum r) (out_nonneg h0 h1 P)
      (out_hasSum_one h0 h1 P) (fun s => le_out h0 h1 P r s)
    rw [e] at l
    have h3 : cap κ p * ((r + 1 : ℕ) : ℝ) - κ ≤ -Real.log (P.pmf r) := by
      have hP1 : P.pmf r ≤ 1 := le_hasSum (P_hasSum P) r fun j _ => P.nonneg j
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top l
      rwa [ENNReal.toReal_ofReal (kap_le h0 h1 κ r), ENNReal.toReal_ofReal
        (by have := Real.log_nonpos hr.le hP1; linarith)] at this
    rw [← Real.log_le_iff_le_exp hr]; linarith

/-! ### Output positivity, infinite support and the `ln 2` bound -/

/-- Every row has finite divergence from the optimal output. -/
lemma opt_row_ne_top (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P)
    (r : ℕ) : D (W p r) (out p P) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (kkt_le h0 h1 h r)

/-- **The optimal output charges every output run length.** -/
theorem opt_out_pos (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P)
    (s : ℕ) : 0 < out p P s :=
  D_ne_top_pos (out_nonneg h0 h1 P) (opt_row_ne_top h0 h1 h s)
    (by rw [W_diag]; exact pow_ne_zero _ (by linarith))

/-- **Infinite support**: the optimizer charges arbitrarily long runs.  A run of length
`r + 1` beyond the support produces the fresh output `2 r + 1` with probability `p^(r+1)`. -/
theorem opt_infinite (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P) :
    ∀ M : ℕ, ∃ r, M ≤ r ∧ P.pmf r ≠ 0 := by
  intro M
  by_contra hcon
  push_neg at hcon
  have hpos := opt_out_pos h0 h1 h (2 * M + 1)
  have : out p P (2 * M + 1) = 0 := by
    unfold out
    refine sum_eq_zero fun r hr => ?_
    by_cases hrM : M ≤ r
    · rw [hcon r hrM, zero_mul]
    · rw [W_zero_high (by omega), mul_zero]
  linarith

/-- `c(p) ≤ ln 2` (binary input bits). -/
theorem cap_le_log_two (h0 : 0 < p) (h1 : p < 1) : cap 0 p ≤ Real.log 2 := by
  have := cap_le h0 h1 0
  rwa [Real.exp_zero, show (1 : ℝ) + 1 = 2 by norm_num] at this

/-- The binary capacity is attained by a unique law. -/
theorem exists_unique_opt (h0 : 0 < p) (h1 : p < 1) : ∃! P, IsOpt 0 p P := by
  obtain ⟨P, hP⟩ := exists_opt h0 h1 (cap_pos h0 h1 le_rfl)
  exact ⟨P, hP, fun P' hP' => opt_unique h0 h1 hP' hP⟩

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
