import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.QuantileStrip

/-!
# Uniform Inversion Radius for `w_a(z) = z / H_a(z)` (Lemma 5)

Proves Lemma 5 (`lem:rouche`):
Setting `r₀ = (1/2) s⁻¹ e^{-σ₂/2}`, `B = 2 ∑_{d=1}^{D₀} b_d`,
`r₁ = min(r₀, 1/2, 1/(4B + 4))`, and `r = r₁ / 3 ∈ (0, 1/6)`:
for every `a ∈ 𝒦`, `w_a(z) = z / H_a(z)` admits a holomorphic inverse
`z_a : {|w| ≤ r} → {|z| < r₁}` with `z_a(0) = 0`, `z_a'(0) = 1`, and `|z_a(w)| ≤ r₀`.

Proved directly via Banach's contraction mapping theorem on `g_{w₀}(z) = w₀ + z - w_a(z)`
over the closed ball `{|z| ≤ r₁}` together with the holomorphic inverse function theorem.
-/

noncomputable section

open Real Complex Filter Topology Metric Set Finset BigOperators

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### Explicit Constants for Lemma 5 and Proposition 2 -/

def r0Disk (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  (1 / 2) * (Real.sqrt q)⁻¹ * Real.exp (-(sigma2 q prof) / 2)

def BConst {q : ℕ} (prof : StrictInteriorProfile q) : ℝ :=
  2 * ∑ d ∈ Finset.Icc 1 prof.D₀, prof.b d

def r1Rad (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  min (r0Disk q prof) (min (1 / 2) (1 / (4 * BConst prof + 4)))

def rRad (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  r1Rad q prof / 3

lemma r0Disk_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) : 0 < r0Disk q prof := by
  unfold r0Disk
  have hs : 0 < Real.sqrt q := by linarith [sqrt_q_gt_one hq]
  positivity

lemma r0Disk_lt_half {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) :
    r0Disk q prof < 1 / 2 := by
  unfold r0Disk
  have hs : 1 < Real.sqrt q := sqrt_q_gt_one hq
  have hinv : (Real.sqrt q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have hexp : Real.exp (-(sigma2 q prof) / 2) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith [sigma2_pos hq prof]
  have hexp0 : 0 < Real.exp (-(sigma2 q prof) / 2) := Real.exp_pos _
  nlinarith

lemma BConst_nonneg {q : ℕ} (prof : StrictInteriorProfile q) : 0 ≤ BConst prof := by
  unfold BConst
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun d _ => prof.hb_nonneg d)

lemma r1Rad_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) : 0 < r1Rad q prof := by
  unfold r1Rad
  refine lt_min (r0Disk_pos hq prof) (lt_min (by norm_num) ?_)
  have hB := BConst_nonneg prof
  positivity

lemma r1Rad_le_r0 (q : ℕ) (prof : StrictInteriorProfile q) : r1Rad q prof ≤ r0Disk q prof :=
  min_le_left _ _

lemma r1Rad_le_half (q : ℕ) (prof : StrictInteriorProfile q) : r1Rad q prof ≤ 1 / 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma r1Rad_mul_B_le_quarter {q : ℕ} (prof : StrictInteriorProfile q) :
    BConst prof * r1Rad q prof ≤ 1 / 4 := by
  have hB : 0 ≤ BConst prof := BConst_nonneg prof
  have hr1 : r1Rad q prof ≤ 1 / (4 * BConst prof + 4) :=
    (min_le_right _ _).trans (min_le_right _ _)
  calc BConst prof * r1Rad q prof
      ≤ BConst prof * (1 / (4 * BConst prof + 4)) := by gcongr
    _ ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith

lemma rRad_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) : 0 < rRad q prof := by
  unfold rRad; linarith [r1Rad_pos hq prof]

lemma rRad_lt_sixth {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) : rRad q prof < 1 / 6 := by
  unfold rRad
  have h1 : r1Rad q prof < 1 / 2 := lt_of_le_of_lt (r1Rad_le_r0 q prof) (r0Disk_lt_half hq prof)
  linarith

/-! ### Elementary Complex Exponential and Logarithm Bounds -/

lemma norm_exp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  let γ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * z)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (z * Complex.exp ((t : ℂ) * z)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have h2 := ((Complex.hasDerivAt_exp ((t : ℂ) * z)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
    simpa [γ, Function.comp_def, mul_comm] using h2
  have hcont : Continuous (fun t : ℝ => z * Complex.exp ((t : ℂ) * z)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simp only [γ, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  have hconst : ∫ _t in (0 : ℝ)..1, (‖z‖ * Real.exp ‖z‖ : ℝ) = ‖z‖ * Real.exp ‖z‖ := by simp
  rw [← hconst]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((hcont.norm).intervalIntegrable 0 1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ‖z‖ * Real.exp ‖z‖) MeasureTheory.volume 0 1)
    fun t ht => ?_
  rw [norm_mul, Complex.norm_exp]
  have hre : ((t : ℂ) * z).re ≤ ‖z‖ := by
    calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
      _ = t * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      _ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
      _ = ‖z‖ := one_mul _
  gcongr

lemma norm_log_one_sub_le {w : ℂ} (hw : ‖w‖ < 1) :
    ‖Complex.log (1 - w)‖ ≤ ‖w‖ / (1 - ‖w‖) := by
  let γ : ℝ → ℂ := fun t => Complex.log (1 - (t : ℂ) * w)
  have hre_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - (t : ℂ) * w).re := by
    intro t ht
    have hnorm : ‖(t : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact ht.2
        _ = ‖w‖ := one_mul _
        _ < 1 := hw
    have hre : ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt γ (-w / (1 - (t : ℂ) * w)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h1 : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) * w) (-w) t := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const w
      simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub h0
    have h2 := ((Complex.hasDerivAt_log (Or.inl (hre_pos t ht))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
    simpa [γ, Function.comp_def, div_eq_mul_inv, mul_comm] using h2
  have hcont : ContinuousOn (fun t : ℝ => -w / (1 - (t : ℂ) * w)) (Set.Icc 0 1) := by
    have hnum : ContinuousOn (fun _ : ℝ => -w) (Set.Icc 0 1) := continuousOn_const
    have hden : Continuous (fun t : ℝ => (1 : ℂ) - (t : ℂ) * w) :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    exact hnum.div hden.continuousOn fun t ht h0 => by
      have := hre_pos t ht; rw [h0, Complex.zero_re] at this; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc (by norm_num))
  simp only [γ, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero,
    Complex.log_one, sub_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  have hconst : ∫ _t in (0 : ℝ)..1, (‖w‖ / (1 - ‖w‖) : ℝ) = ‖w‖ / (1 - ‖w‖) := by simp
  rw [← hconst]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((hcont.norm).intervalIntegrable_of_Icc (by norm_num))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ‖w‖ / (1 - ‖w‖)) MeasureTheory.volume 0 1)
    fun t ht => ?_
  rw [norm_div, norm_neg]
  have hden : 1 - ‖w‖ ≤ ‖1 - (t : ℂ) * w‖ := by
    have h1 : ‖(t : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w)
    rw [norm_one] at htri
    linarith
  exact div_le_div_of_nonneg_left (norm_nonneg w) (by linarith) hden

lemma nat_mul_half_pow_le_one (d : ℕ) (hd : 1 ≤ d) : (d : ℝ) * (1 / 2 : ℝ) ^ (d - 1) ≤ 1 := by
  induction d with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 => norm_num
    | n + 1 =>
      have ih' := ih (by omega)
      have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2) := pow_succ _ _
      simp only [Nat.add_sub_cancel] at ih' ⊢
      rw [hpow]
      have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hle2 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
      have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      nlinarith

lemma exp_quarter_lt_four_thirds : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
    have he4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he4]
    linarith [show (3 : ℝ) < (4 / 3 : ℝ) ^ 4 by norm_num]
  by_contra h
  push_neg at h
  have : (4 / 3 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
  linarith

/-! ### Conformal Map `w_a(z) = z / H_a(z)` and Lemma 5 (`lem:rouche`) -/

/-- The conformal coordinate map `w_a(z) = z / H_a(z)`. -/
def wMap (D₀ : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  z / HFunc D₀ a z

lemma wMap_eq_mul_exp (D₀ : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    wMap D₀ a z = z * Complex.exp (∑ d ∈ Finset.Icc 1 D₀, (a d : ℂ) * Complex.log (1 - z ^ d)) := by
  unfold wMap HFunc
  rw [div_eq_mul_inv, ← Complex.exp_neg, ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun d _ => by ring

lemma wMap_estimates {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof),
      ‖wMap prof.D₀ a z - z‖ ≤ (1 / 3) * r1Rad q prof) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof),
      HasDerivAt (wMap prof.D₀ a)
        (Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)) *
          (1 + ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ d / (1 - z ^ d)))) z) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof),
      ‖1 - deriv (wMap prof.D₀ a) z‖ ≤ 2 / 3) := by
  have hr1_pos : 0 < r1Rad q prof := r1Rad_pos hq prof
  have hr1_half : r1Rad q prof ≤ 1 / 2 := r1Rad_le_half q prof
  have hBr1 : BConst prof * r1Rad q prof ≤ 1 / 4 := r1Rad_mul_B_le_quarter prof
  have hlog_sum : ∀ z ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof),
      ‖∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)‖ ≤ 1 / 4 := by
    intro z hz
    have hzn : ‖z‖ ≤ r1Rad q prof := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    calc ‖∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)‖
        ≤ ∑ d ∈ Finset.Icc 1 prof.D₀, ‖(a d : ℂ) * Complex.log (1 - z ^ d)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 prof.D₀, prof.b d * (2 * r1Rad q prof) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have ⟨ha0, hab⟩ := ha.1 d hd
          have hzd : ‖z ^ d‖ ≤ r1Rad q prof := by
            rw [norm_pow]
            calc ‖z‖ ^ d ≤ (r1Rad q prof) ^ d := pow_le_pow_left₀ (norm_nonneg _) hzn d
              _ ≤ (r1Rad q prof) ^ 1 := pow_le_pow_of_le_one hr1_pos.le (by linarith) hd1
              _ = r1Rad q prof := pow_one _
          have hlog := norm_log_one_sub_le (w := z ^ d) (by linarith)
          have hdiv : ‖z ^ d‖ / (1 - ‖z ^ d‖) ≤ 2 * r1Rad q prof := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
          calc a d * ‖Complex.log (1 - z ^ d)‖
              ≤ a d * (2 * r1Rad q prof) := by gcongr; exact hlog.trans hdiv
            _ ≤ prof.b d * (2 * r1Rad q prof) := by gcongr
      _ = BConst prof * r1Rad q prof := by
          rw [← Finset.sum_mul]; unfold BConst; ring
      _ ≤ 1 / 4 := hBr1
  have hpart1 : ∀ z ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof),
      ‖wMap prof.D₀ a z - z‖ ≤ (1 / 3) * r1Rad q prof := by
    intro z hz
    have hzn : ‖z‖ ≤ r1Rad q prof := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [wMap_eq_mul_exp, show z * Complex.exp _ - z = z * (Complex.exp _ - 1) by ring, norm_mul]
    set L := ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)
    have hL : ‖L‖ ≤ 1 / 4 := hlog_sum z hz
    have hexp_sub : ‖Complex.exp L - 1‖ ≤ 1 / 3 := by
      calc ‖Complex.exp L - 1‖ ≤ ‖L‖ * Real.exp ‖L‖ := norm_exp_sub_one_le L
        _ ≤ (1 / 4) * Real.exp (1 / 4) := by gcongr
        _ ≤ (1 / 4) * (4 / 3) := by gcongr; exact exp_quarter_lt_four_thirds.le
        _ = 1 / 3 := by norm_num
    calc ‖z‖ * ‖Complex.exp L - 1‖ ≤ r1Rad q prof * (1 / 3) := by gcongr
      _ = (1 / 3) * r1Rad q prof := by ring
  have hpart2 : ∀ z ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof),
      HasDerivAt (wMap prof.D₀ a)
        (Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)) *
          (1 + ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ d / (1 - z ^ d)))) z := by
    intro z hz
    have hzn : ‖z‖ ≤ r1Rad q prof := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hfun : wMap prof.D₀ a = fun w => w * Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀,
        (a d : ℂ) * Complex.log (1 - w ^ d)) := funext (wMap_eq_mul_exp prof.D₀ a)
    rw [hfun]
    have hL_deriv : HasDerivAt (fun w => ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - w ^ d))
        (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ (d - 1) / (1 - z ^ d))) z := by
      refine HasDerivAt.fun_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hzd : ‖z ^ d‖ < 1 := by
        rw [norm_pow]
        calc ‖z‖ ^ d ≤ (r1Rad q prof) ^ d := pow_le_pow_left₀ (norm_nonneg _) hzn d
          _ ≤ (r1Rad q prof) ^ 1 := pow_le_pow_of_le_one hr1_pos.le (by linarith) hd1
          _ < 1 := by linarith
      have hre : 0 < (1 - z ^ d).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith [Complex.re_le_norm (z ^ d)]
      have hsub : HasDerivAt (fun w : ℂ => 1 - w ^ d) (-(d : ℂ) * z ^ (d - 1)) z := by
        have hp := hasDerivAt_pow d z
        simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub hp
      exact (hsub.clog (Or.inl hre)).const_mul (a d : ℂ)
    have hexp_d := hL_deriv.cexp
    have hmul : HasDerivAt
        (fun w : ℂ => w * Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - w ^ d)))
        (1 * Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)) +
          z * (Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)) *
            ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ (d - 1) / (1 - z ^ d)))) z :=
      (hasDerivAt_id z).fun_mul hexp_d
    have hpull : z * ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ (d - 1) / (1 - z ^ d)) =
        ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ d / (1 - z ^ d)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hpow : z * z ^ (d - 1) = z ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd1]
      calc z * ((a d : ℂ) * (-(d : ℂ) * z ^ (d - 1) / (1 - z ^ d)))
          = (a d : ℂ) * (-(d : ℂ) * (z * z ^ (d - 1)) / (1 - z ^ d)) := by ring
        _ = (a d : ℂ) * (-(d : ℂ) * z ^ d / (1 - z ^ d)) := by rw [hpow]
    have hval : 1 * Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)) +
          z * (Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)) *
            ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ (d - 1) / (1 - z ^ d))) =
        Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)) *
          (1 + ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ d / (1 - z ^ d))) := by
      rw [← hpull]; ring
    rwa [hval] at hmul
  refine ⟨hpart1, hpart2, ?_⟩
  intro z hz
  rw [(hpart2 z hz).deriv]
  have hzn : ‖z‖ ≤ r1Rad q prof := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  set L := ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)
  set D := ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ d / (1 - z ^ d))
  have hL : ‖L‖ ≤ 1 / 4 := hlog_sum z hz
  have hD : ‖D‖ ≤ 1 / 4 := by
    calc ‖D‖ ≤ ∑ d ∈ Finset.Icc 1 prof.D₀, ‖(a d : ℂ) * (-(d : ℂ) * z ^ d / (1 - z ^ d))‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 prof.D₀, prof.b d * (2 * r1Rad q prof) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have ⟨ha0, hab⟩ := ha.1 d hd
          have hzd_le : ‖z ^ d‖ ≤ r1Rad q prof * (1 / 2) ^ (d - 1) := by
            rw [norm_pow]
            have hpow : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hd1]
            rw [hpow]
            have h1 : ‖z‖ ≤ r1Rad q prof := hzn
            have h2 : ‖z‖ ^ (d - 1) ≤ (1 / 2 : ℝ) ^ (d - 1) :=
              pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
            exact mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) hr1_pos.le
          have hden : 1 / 2 ≤ ‖1 - z ^ d‖ := by
            have hzd_half : ‖z ^ d‖ ≤ 1 / 2 := by
              rw [norm_pow]
              calc ‖z‖ ^ d ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ (norm_nonneg _) (by linarith) d
                _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
                _ = 1 / 2 := pow_one _
            have htri := norm_sub_norm_le (1 : ℂ) (z ^ d)
            rw [norm_one] at htri; linarith
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0, norm_div, norm_mul,
            norm_neg, Complex.norm_natCast]
          have hnum : (d : ℝ) * ‖z ^ d‖ ≤ r1Rad q prof := by
            calc (d : ℝ) * ‖z ^ d‖ ≤ (d : ℝ) * (r1Rad q prof * (1 / 2) ^ (d - 1)) := by gcongr
              _ = r1Rad q prof * ((d : ℝ) * (1 / 2) ^ (d - 1)) := by ring
              _ ≤ r1Rad q prof * 1 := by gcongr; exact nat_mul_half_pow_le_one d hd1
              _ = r1Rad q prof := mul_one _
          have hfrac : (d : ℝ) * ‖z ^ d‖ / ‖1 - z ^ d‖ ≤ 2 * r1Rad q prof := by
            calc (d : ℝ) * ‖z ^ d‖ / ‖1 - z ^ d‖
                ≤ r1Rad q prof / (1 / 2) := div_le_div₀ hr1_pos.le hnum (by norm_num) hden
              _ = 2 * r1Rad q prof := by ring
          calc a d * ((d : ℝ) * ‖z ^ d‖ / ‖1 - z ^ d‖)
              ≤ a d * (2 * r1Rad q prof) := by gcongr
            _ ≤ prof.b d * (2 * r1Rad q prof) := by gcongr
      _ = BConst prof * r1Rad q prof := by rw [← Finset.sum_mul]; unfold BConst; ring
      _ ≤ 1 / 4 := hBr1
  have hexp_le : ‖Complex.exp L‖ ≤ 4 / 3 := by
    rw [Complex.norm_exp]
    calc Real.exp L.re ≤ Real.exp ‖L‖ := Real.exp_le_exp.mpr (Complex.re_le_norm L)
      _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hL
      _ ≤ 4 / 3 := exp_quarter_lt_four_thirds.le
  have hexp_sub : ‖Complex.exp L - 1‖ ≤ 1 / 3 := by
    calc ‖Complex.exp L - 1‖ ≤ ‖L‖ * Real.exp ‖L‖ := norm_exp_sub_one_le L
      _ ≤ (1 / 4) * Real.exp (1 / 4) := by gcongr
      _ ≤ (1 / 4) * (4 / 3) := by gcongr; exact exp_quarter_lt_four_thirds.le
      _ = 1 / 3 := by norm_num
  have hsplit : 1 - Complex.exp L * (1 + D) = -(Complex.exp L - 1) - Complex.exp L * D := by ring
  rw [hsplit]
  calc ‖-(Complex.exp L - 1) - Complex.exp L * D‖
      ≤ ‖Complex.exp L - 1‖ + ‖Complex.exp L‖ * ‖D‖ := by
        calc _ ≤ ‖-(Complex.exp L - 1)‖ + ‖Complex.exp L * D‖ := norm_sub_le _ _
          _ = ‖Complex.exp L - 1‖ + ‖Complex.exp L‖ * ‖D‖ := by rw [norm_neg, norm_mul]
    _ ≤ 1 / 3 + (4 / 3) * (1 / 4) := by gcongr
    _ = 2 / 3 := by norm_num

/-- **Lemma 5 (`lem:rouche`, Uniform Inversion Radius for `w_a(z) = z / H_a(z)`):**
For every `a ∈ 𝒦`, `w_a(z) = z / H_a(z)` admits a holomorphic inverse
`z_a : {|w| ≤ r} → {|z| < r₁}` (in fact holomorphic on the open ball `{|w| < 3r/2}`)
with `z_a(0) = 0`, `z_a'(0) = 1`, and `|z_a(w)| ≤ r₀`. -/
theorem lemma_rouche {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) :
    ∃ zInv : ℂ → ℂ,
      DifferentiableOn ℂ zInv (Metric.ball (0 : ℂ) (3 / 2 * rRad q prof)) ∧
      zInv 0 = 0 ∧
      deriv zInv 0 = 1 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2 * rRad q prof),
        ‖zInv w‖ < r1Rad q prof ∧
        ‖zInv w‖ ≤ r0Disk q prof ∧
        wMap prof.D₀ a (zInv w) = w ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof), wMap prof.D₀ a z = w → z = zInv w) := by
  obtain ⟨hw_sub, hw_deriv, hw_dbound⟩ := wMap_estimates hq prof ha
  have hr1_pos : 0 < r1Rad q prof := r1Rad_pos hq prof
  have hr_eq : 3 / 2 * rRad q prof = r1Rad q prof / 2 := by unfold rRad; ring
  -- For each w ∈ ball 0 (r₁/2), g_w(z) = w + z - wMap(z) is a (2/3)-contraction on closedBall 0 r₁
  have hexists : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2 * rRad q prof),
      ∃ z ∈ Metric.ball (0 : ℂ) (r1Rad q prof),
        wMap prof.D₀ a z = w ∧
        ∀ z' ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof), wMap prof.D₀ a z' = w → z' = z := by
    intro w hw
    have hwn : ‖w‖ < r1Rad q prof / 2 := by
      rw [Metric.mem_ball, dist_zero_right, hr_eq] at hw; exact hw
    let C := Metric.closedBall (0 : ℂ) (r1Rad q prof)
    let g : ℂ → ℂ := fun z => w + z - wMap prof.D₀ a z
    have hg_maps : ∀ z ∈ C, g z ∈ Metric.ball (0 : ℂ) (r1Rad q prof) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : g z = w - (wMap prof.D₀ a z - z) := by simp [g]; ring
      rw [h1]
      calc ‖w - (wMap prof.D₀ a z - z)‖
          ≤ ‖w‖ + ‖wMap prof.D₀ a z - z‖ := norm_sub_le _ _
        _ < r1Rad q prof / 2 + (1 / 3) * r1Rad q prof := by linarith [hw_sub z hz]
        _ < r1Rad q prof := by linarith
    have hg_lip : LipschitzOnWith (2 / 3 : NNReal) g C := by
      have hconv : Convex ℝ C := convex_closedBall 0 (r1Rad q prof)
      refine hconv.lipschitzOnWith_of_nnnorm_deriv_le (fun z hz =>
        ((hasDerivAt_const z w).add (hasDerivAt_id z) |>.sub (hw_deriv z hz)).differentiableAt)
        (fun z hz => ?_)
      have hd : deriv g z = 1 - deriv (wMap prof.D₀ a) z := by
        have h1 : HasDerivAt g (0 + 1 -
            (Complex.exp (∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - z ^ d)) *
              (1 + ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * z ^ d / (1 - z ^ d))))) z :=
          ((hasDerivAt_const z w).fun_add (hasDerivAt_id z)).fun_sub (hw_deriv z hz)
        rw [h1.deriv, (hw_deriv z hz).deriv]; ring
      rw [hd, ← NNReal.coe_le_coe, coe_nnnorm]
      simpa using hw_dbound z hz
    -- Restrict g to the complete metric space C
    let gC : C → C := fun z => ⟨g z.1, Metric.ball_subset_closedBall (hg_maps z.1 z.2)⟩
    have hgC_contr : ContractingWith (2 / 3 : NNReal) gC := by
      refine ⟨by norm_num, ?_⟩
      intro x y
      simpa [gC, edist_dist, Subtype.dist_eq] using hg_lip x.2 y.2
    haveI : Nonempty C := ⟨⟨0, Metric.mem_closedBall_self hr1_pos.le⟩⟩
    haveI : CompleteSpace C := Metric.isClosed_closedBall.completeSpace_coe
    let z0 : C := hgC_contr.fixedPoint gC
    have hz0_fix : g z0.1 = z0.1 := congrArg Subtype.val (hgC_contr.fixedPoint_isFixedPt)
    have hz0_ball : z0.1 ∈ Metric.ball (0 : ℂ) (r1Rad q prof) := by
      rw [← hz0_fix]; exact hg_maps z0.1 z0.2
    refine ⟨z0.1, hz0_ball, ?_, ?_⟩
    · simp only [g] at hz0_fix; linear_combination -hz0_fix
    · intro z' hz' hw'
      have hfix' : gC ⟨z', hz'⟩ = ⟨z', hz'⟩ := by
        apply Subtype.ext; simp [gC, g, hw']
      exact congrArg Subtype.val (hgC_contr.fixedPoint_unique hfix')
  -- Define zInv via Classical.choose on ball 0 (3r/2)
  classical
  let zInv : ℂ → ℂ := fun w =>
    if hw : w ∈ Metric.ball (0 : ℂ) (3 / 2 * rRad q prof) then (hexists w hw).choose else 0
  have hzInv_spec : ∀ w (hw : w ∈ Metric.ball (0 : ℂ) (3 / 2 * rRad q prof)),
      ‖zInv w‖ < r1Rad q prof ∧ wMap prof.D₀ a (zInv w) = w ∧
      ∀ z' ∈ Metric.closedBall (0 : ℂ) (r1Rad q prof), wMap prof.D₀ a z' = w → z' = zInv w := by
    intro w hw
    have hsp := (hexists w hw).choose_spec
    have hz_eq : zInv w = (hexists w hw).choose := dif_pos hw
    rw [hz_eq]
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hsp.1, hsp.2.1, hsp.2.2⟩
  -- Holomorphy of zInv on ball 0 (3r/2) via HasStrictDerivAt.to_localInverse
  have hzInv_deriv : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2 * rRad q prof),
      HasDerivAt zInv (deriv (wMap prof.D₀ a) (zInv w))⁻¹ w := by
    intro w hw
    obtain ⟨hzn, hweq, huniq⟩ := hzInv_spec w hw
    set z := zInv w
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (r1Rad q prof) := by
      simpa [Metric.mem_ball, dist_zero_right] using hzn
    have hdiff_on : DifferentiableOn ℂ (wMap prof.D₀ a) (Metric.ball (0 : ℂ) (r1Rad q prof)) :=
      fun u hu => (hw_deriv u (Metric.ball_subset_closedBall hu)).differentiableAt.differentiableWithinAt
    have hstrict : HasStrictDerivAt (wMap prof.D₀ a) (deriv (wMap prof.D₀ a) z) z :=
      (hdiff_on.analyticAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasStrictDerivAt
    have hne : deriv (wMap prof.D₀ a) z ≠ 0 := by
      intro h0
      have hb := hw_dbound z (Metric.ball_subset_closedBall hz_ball)
      rw [h0, sub_zero, norm_one] at hb
      norm_num at hb
    have hfderiv := hstrict.hasStrictFDerivAt_equiv hne
    let e := hfderiv.toOpenPartialHomeomorph (wMap prof.D₀ a)
    have hze : z ∈ e.source := hfderiv.mem_toOpenPartialHomeomorph_source
    have hwe : w ∈ e.target := by
      rw [← hweq]; exact hfderiv.image_mem_toOpenPartialHomeomorph_target
    have hloc_deriv : HasDerivAt e.symm (deriv (wMap prof.D₀ a) z)⁻¹ w := by
      rw [← hweq]; exact (hstrict.to_localInverse (hf' := hne)).hasDerivAt
    have hev : zInv =ᶠ[𝓝 w] e.symm := by
      have hnhds1 : Metric.ball (0 : ℂ) (3 / 2 * rRad q prof) ∈ 𝓝 w :=
        Metric.isOpen_ball.mem_nhds hw
      have hnhds2 : e.target ∩ e.symm ⁻¹' Metric.ball (0 : ℂ) (r1Rad q prof) ∈ 𝓝 w :=
        (e.continuousOn_symm.isOpen_inter_preimage e.open_target Metric.isOpen_ball).mem_nhds
          ⟨hwe, by
            show e.symm w ∈ Metric.ball (0 : ℂ) (r1Rad q prof)
            have heq : w = e z := hweq.symm
            rw [heq, e.left_inv hze]; exact hz_ball⟩
      refine Filter.mem_of_superset (Filter.inter_mem hnhds1 hnhds2) ?_
      rintro w' ⟨hw'_ball, hwt', hwu'⟩
      change zInv w' = e.symm w'
      have hFw' : wMap prof.D₀ a (e.symm w') = w' := e.right_inv hwt'
      exact ((hzInv_spec w' hw'_ball).2.2 (e.symm w') (Metric.ball_subset_closedBall hwu') hFw').symm
    exact hloc_deriv.congr_of_eventuallyEq hev
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 2 * rRad q prof) := by
    rw [Metric.mem_ball, dist_self]; linarith [rRad_pos hq prof]
  have hz0 : zInv 0 = 0 := by
    have h0w : wMap prof.D₀ a 0 = 0 := by unfold wMap; simp
    exact ((hzInv_spec 0 h0ball).2.2 0 (Metric.mem_closedBall_self hr1_pos.le) h0w).symm
  have hwd0 : deriv (wMap prof.D₀ a) 0 = 1 := by
    have hd := hw_deriv 0 (Metric.mem_closedBall_self hr1_pos.le)
    rw [hd.deriv]
    have hsum1 : ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * Complex.log (1 - (0 : ℂ) ^ d) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [zero_pow (by omega), sub_zero, Complex.log_one, mul_zero]
    have hsum2 : ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * (-(d : ℂ) * (0 : ℂ) ^ d / (1 - (0 : ℂ) ^ d)) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [zero_pow (by omega), mul_zero, zero_div, mul_zero]
    rw [hsum1, hsum2]; simp
  refine ⟨zInv, fun w hw => (hzInv_deriv w hw).differentiableAt.differentiableWithinAt, hz0, ?_, ?_⟩
  · rw [(hzInv_deriv 0 h0ball).deriv, hz0, hwd0, inv_one]
  · intro w hw
    obtain ⟨hzn, hweq, huniq⟩ := hzInv_spec w hw
    exact ⟨hzn, hzn.le.trans (r1Rad_le_r0 q prof), hweq, huniq⟩

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
