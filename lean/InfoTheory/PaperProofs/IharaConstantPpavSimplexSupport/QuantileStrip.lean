import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.Defs

/-!
# Uniform Analytic Quantile Map `T_a` (Proposition 1)

Proves Proposition 1 (`prop:T-strip`):
For `q ≥ 2`, `s = √q`, a finitely supported strict-interior profile `b = (b_d)_{d=1}^{D₀}` with
slack `ε = 1 - ∑ d b_d / (s^d - 1) > 0`, and `σ₁ = (1/2) log s`,
`M₁ = ∑ d² b_d s^{-d/2} / (1 - s^{-d/2})²`, `σ₂ = min(σ₁, ε / (2 M₁ + 1))`, `ρ = (ε / 4) σ₂`:
for every `a ∈ 𝒦 = ∏ [0, b_d]`:
1. `f_a` and `F_a` are holomorphic on `S_{2σ₁}° ⊃ S_{σ₁}`, with `‖f_a'(θ)‖ ≤ M₁` on `S_{σ₁}`
   and `Re f_a(θ) ≥ ε / 2` on `S_{σ₂}`.
2. `F_a` is injective (biholomorphic) on `S_{σ₂}°` onto an open set containing `S_ρ`.
3. The inverse `T_a : S_ρ → S_{σ₂/2}` is holomorphic on an open neighborhood of `S_ρ`, odd,
   real-valued on `ℝ`, satisfies `T_a(u + 2π) = T_a(u) + 2π`, `T_a(0) = 0`, `T_a(π) = π`,
   and obeys the uniform real derivative bounds `1/2 < T_a'(u) ≤ 1/ε` and `|T_a''(u)| ≤ M₁/ε³`.
-/

noncomputable section

open Real Complex Filter Topology Metric Set Finset BigOperators

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### Explicit Strip Constants -/

def sigma1 (q : ℕ) : ℝ := (1 / 2) * Real.log (Real.sqrt q)

def M1 (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  ∑ d ∈ Finset.Icc 1 prof.D₀,
    (d : ℝ) ^ 2 * prof.b d * (Real.sqrt q) ^ (-(d : ℝ) / 2) /
      (1 - (Real.sqrt q) ^ (-(d : ℝ) / 2)) ^ 2

def sigma2 (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  min (sigma1 q) (prof.eps / (2 * M1 q prof + 1))

def rhoStrip (q : ℕ) (prof : StrictInteriorProfile q) : ℝ :=
  (prof.eps / 4) * sigma2 q prof

lemma sqrt_q_gt_one {q : ℕ} (hq : 2 ≤ q) : 1 < Real.sqrt q := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.lt_sqrt (by norm_num)]
  linarith

lemma sigma1_pos {q : ℕ} (hq : 2 ≤ q) : 0 < sigma1 q := by
  unfold sigma1
  have := Real.log_pos (sqrt_q_gt_one hq)
  linarith

lemma M1_nonneg {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) : 0 ≤ M1 q prof := by
  unfold M1
  refine Finset.sum_nonneg fun d _ => ?_
  have hs : 0 < Real.sqrt q := by linarith [sqrt_q_gt_one hq]
  have hb : 0 ≤ prof.b d := prof.hb_nonneg d
  have hr : 0 ≤ (Real.sqrt q) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hs.le _
  have hden : 0 ≤ (1 - (Real.sqrt q) ^ (-(d : ℝ) / 2)) ^ 2 := sq_nonneg _
  positivity

lemma sigma2_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) : 0 < sigma2 q prof := by
  unfold sigma2
  refine lt_min (sigma1_pos hq) ?_
  have heps : 0 < prof.eps := prof.hslack
  have hM : 0 ≤ M1 q prof := M1_nonneg hq prof
  positivity

lemma sigma2_le_sigma1 (q : ℕ) (prof : StrictInteriorProfile q) : sigma2 q prof ≤ sigma1 q :=
  min_le_left _ _

lemma rhoStrip_pos {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) : 0 < rhoStrip q prof := by
  unfold rhoStrip
  have heps : 0 < prof.eps := prof.hslack
  have hs2 : 0 < sigma2 q prof := sigma2_pos hq prof
  positivity

lemma eps_le_one {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) : prof.eps ≤ 1 := by
  unfold StrictInteriorProfile.eps
  have hs : 1 < Real.sqrt q := sqrt_q_gt_one hq
  have hsum : 0 ≤ ∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * prof.b d / ((Real.sqrt q) ^ d - 1) := by
    refine Finset.sum_nonneg fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hpow : 1 < (Real.sqrt q) ^ d := one_lt_pow₀ hs (by omega)
    have hb : 0 ≤ prof.b d := prof.hb_nonneg d
    have hnum : 0 ≤ (d : ℝ) * prof.b d := by positivity
    exact div_nonneg hnum (by linarith)
  linarith

/-! ### Complex Trigonometric Bounds on Horizontal Strips -/

lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hcos : Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  rw [hcos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-(z * Complex.I))‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have hle1 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs z.im)
  have hle2 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
  have htri : ‖Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))‖ ≤ 2 * Real.exp |z.im| := by
    calc ‖Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))‖
        ≤ ‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-(z * Complex.I))‖ := norm_add_le _ _
      _ ≤ 2 * Real.exp |z.im| := by rw [h1, h2]; linarith
  rw [norm_div, Complex.norm_ofNat]
  linarith

lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hsin : Complex.sin z = (Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)) * Complex.I / 2 := by
    rw [Complex.sin, neg_mul]
  rw [hsin]
  have h1 : ‖Complex.exp (-(z * Complex.I))‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have hle1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
  have hle2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs z.im)
  have htri : ‖Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)‖ ≤ 2 * Real.exp |z.im| := by
    calc ‖Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)‖
        ≤ ‖Complex.exp (-(z * Complex.I))‖ + ‖Complex.exp (z * Complex.I)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp |z.im| := by rw [h1, h2]; linarith
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  linarith

/-! ### Geometric Series Helpers -/

lemma tsum_geom_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
  have h1 : (∑' k : ℕ, r ^ (k + 1)) = r * ∑' k : ℕ, r ^ k := by
    simp_rw [pow_succ']
    rw [tsum_mul_left]
  rw [h1, tsum_geometric_of_lt_one hr0 hr1]
  ring

lemma tsum_succ_mul_geom_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) = r / (1 - r) ^ 2 := by
  have h1 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) =
      r * ∑' k : ℕ, ((k : ℝ) + 1) * r ^ k := by
    rw [← tsum_mul_left]
    congr 1; ext k; push_cast; ring
  rw [h1]
  have hsum : (∑' k : ℕ, ((k : ℝ) + 1) * r ^ k) = 1 / (1 - r) ^ 2 := by
    have h0 := hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by rw [Real.norm_of_nonneg hr0]; exact hr1)
    have h0' := h0.tsum_eq
    have hgeom := hasSum_geometric_of_lt_one hr0 hr1
    have hadd := (h0.add hgeom).tsum_eq
    have hfun : (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) = (fun k : ℕ => (k : ℝ) * r ^ k + r ^ k) := by
      ext k; ring
    rw [hfun, hadd]
    have hne : 1 - r ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [hsum]; ring

/-! ### Derivative of `f_a` and Holomorphy of `F_a` and `f_a` on `S_{2σ₁}°` -/

/-- Explicit derivative `f_a'(θ) = ∑_{d=1}^{D₀} d² a_d ∑_{k=1}^∞ k s^{-dk} sin(dkθ)`. -/
def fDensityDeriv (q D₀ : ℕ) (a : ℕ → ℝ) (θ : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D₀,
    ((d : ℂ) ^ 2 * (a d : ℂ)) *
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
        Complex.sin ((d * (k + 1) : ℂ) * θ)

private lemma strip_ratio_lt_one {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) {σ : ℝ}
    (hσ : σ < 2 * sigma1 q) :
    (Real.sqrt q) ^ (-(d : ℝ)) * Real.exp ((d : ℝ) * σ) < 1 := by
  have hs : 1 < Real.sqrt q := sqrt_q_gt_one hq
  have hs0 : 0 < Real.sqrt q := by linarith
  have hlog : σ < Real.log (Real.sqrt q) := by unfold sigma1 at hσ; linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (Real.sqrt q) ^ (-(d : ℝ)) * Real.exp ((d : ℝ) * σ) =
      Real.exp ((d : ℝ) * (σ - Real.log (Real.sqrt q))) := by
    rw [Real.rpow_def_of_pos hs0, ← Real.exp_add]
    congr 1; ring
  rw [h1, Real.exp_lt_one_iff]
  nlinarith

private lemma norm_s_zpow_neg {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ‖(Real.sqrt q : ℂ) ^ (-(n : ℤ))‖ = (Real.sqrt q) ^ (-(n : ℝ)) := by
  have hs0 : 0 < Real.sqrt q := by linarith [sqrt_q_gt_one hq]
  rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  rw [zpow_neg, zpow_natCast, Real.rpow_neg hs0.le, Real.rpow_natCast]

lemma hasDerivAt_FMap {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) (a : ℕ → ℝ)
    {θ : ℂ} (hθ : θ ∈ openStrip (2 * sigma1 q)) :
    HasDerivAt (FMap q prof.D₀ a) (fDensity q prof.D₀ a θ) θ := by
  have hθ_lt : |θ.im| < 2 * sigma1 q := hθ
  set σ : ℝ := (|θ.im| + 2 * sigma1 q) / 2 with hσ_def
  have hσ_gt : |θ.im| < σ := by rw [hσ_def]; linarith
  have hσ_lt : σ < 2 * sigma1 q := by rw [hσ_def]; linarith
  set δ : ℝ := σ - |θ.im| with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hball_sub : ∀ z ∈ Metric.ball θ δ, |z.im| ≤ σ := by
    intro z hz
    have hdist : |z.im - θ.im| ≤ ‖z - θ‖ := by
      simpa using Complex.abs_im_le_norm (z - θ)
    have hlt : ‖z - θ‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have htri : |z.im| ≤ |θ.im| + |z.im - θ.im| := by
      have := abs_add_le θ.im (z.im - θ.im); simpa using this
    linarith
  unfold FMap fDensity
  refine (hasDerivAt_id θ).sub ?_
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 prof.D₀)
    (A := fun d z => (a d : ℂ) * ∑' k : ℕ,
      ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
        Complex.sin ((d * (k + 1) : ℂ) * z))
    (A' := fun d => ((d : ℂ) * (a d : ℂ)) * ∑' k : ℕ,
      ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * θ))
    (x := θ) ?_
  · exact hsum
  · intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hs0 : 0 < Real.sqrt q := by linarith [sqrt_q_gt_one hq]
    set r : ℝ := (Real.sqrt q) ^ (-(d : ℝ)) * Real.exp ((d : ℝ) * σ)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := strip_ratio_lt_one hq hd1 hσ_lt
    -- Termwise derivative of ∑' k, (s^{-d(k+1)} / (k+1)) * sin(d(k+1) z)
    let g : ℕ → ℂ → ℂ := fun k z =>
      ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
        Complex.sin ((d * (k + 1) : ℂ) * z)
    let g' : ℕ → ℂ → ℂ := fun k z =>
      (d : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
        Complex.cos ((d * (k + 1) : ℂ) * z)
    have hg_deriv : ∀ k z, HasDerivAt (g k) (g' k z) z := by
      intro k z
      have hlin : HasDerivAt (fun w : ℂ => ((d * (k + 1) : ℂ) * w)) (d * (k + 1) : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul ((d * (k + 1) : ℂ))
      have hsin := (Complex.hasDerivAt_sin _).comp z hlin
      have hmul := hsin.const_mul ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ))
      have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have heq : ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
          (Complex.cos ((d * (k + 1) : ℂ) * z) * (d * (k + 1) : ℂ)) = g' k z := by
        simp only [g']; push_cast; field_simp [hk0]
      rw [heq] at hmul
      exact hmul
    have hg'_bound : ∀ k z, z ∈ Metric.ball θ δ → ‖g' k z‖ ≤ (d : ℝ) * r ^ (k + 1) := by
      intro k z hz
      have hzim : |z.im| ≤ σ := hball_sub z hz
      have hcos : ‖Complex.cos ((d * (k + 1) : ℂ) * z)‖ ≤ Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
        calc ‖Complex.cos ((d * (k + 1) : ℂ) * z)‖
            ≤ Real.exp |((d * (k + 1) : ℂ) * z).im| := norm_cos_le_exp_abs_im _
          _ ≤ Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
              apply Real.exp_le_exp.mpr
              have him : ((d * (k + 1) : ℂ) * z).im = (d : ℝ) * ((k + 1 : ℕ) : ℝ) * z.im := by
                have hcast : ((d * (k + 1) : ℂ)) = (((d : ℝ) * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
                  push_cast; rfl
                rw [hcast, Complex.im_ofReal_mul]
              rw [him, abs_mul, abs_of_nonneg (by positivity)]
              gcongr
      have hrpow : r ^ (k + 1) = (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
          Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
        rw [mul_pow, ← Real.rpow_natCast ((Real.sqrt q) ^ (-(d : ℝ))) (k + 1),
          ← Real.rpow_mul hs0.le, ← Real.exp_nat_mul]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      calc ‖g' k z‖
          = (d : ℝ) * ‖(Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))‖ *
              ‖Complex.cos ((d * (k + 1) : ℂ) * z)‖ := by
            simp only [g', norm_mul, Complex.norm_natCast]
        _ = (d : ℝ) * (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
              ‖Complex.cos ((d * (k + 1) : ℂ) * z)‖ := by
            rw [show (-(d * (k + 1) : ℤ)) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; ring,
              norm_s_zpow_neg hq (d * (k + 1))]
        _ ≤ (d : ℝ) * (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
              Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by gcongr
        _ = (d : ℝ) * r ^ (k + 1) := by rw [hrpow]; ring
    have hsumm_u : Summable (fun k : ℕ => (d : ℝ) * r ^ (k + 1)) := by
      refine Summable.mul_left (d : ℝ) ?_
      have := summable_geometric_of_lt_one hr0 hr1
      exact (summable_nat_add_iff 1).mpr this
    have hsumm_gθ : Summable (fun k : ℕ => g k θ) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => r ^ (k + 1))
        ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)) ?_
      intro k
      have hθim : |θ.im| ≤ σ := hσ_gt.le
      have hsin : ‖Complex.sin ((d * (k + 1) : ℂ) * θ)‖ ≤ Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
        calc ‖Complex.sin ((d * (k + 1) : ℂ) * θ)‖
            ≤ Real.exp |((d * (k + 1) : ℂ) * θ).im| := norm_sin_le_exp_abs_im _
          _ ≤ Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
              apply Real.exp_le_exp.mpr
              have him : ((d * (k + 1) : ℂ) * θ).im = (d : ℝ) * ((k + 1 : ℕ) : ℝ) * θ.im := by
                have hcast : ((d * (k + 1) : ℂ)) = (((d : ℝ) * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
                  push_cast; rfl
                rw [hcast, Complex.im_ofReal_mul]
              rw [him, abs_mul, abs_of_nonneg (by positivity)]
              gcongr
      have hrpow : r ^ (k + 1) = (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
          Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
        rw [mul_pow, ← Real.rpow_natCast ((Real.sqrt q) ^ (-(d : ℝ))) (k + 1),
          ← Real.rpow_mul hs0.le, ← Real.exp_nat_mul]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc ‖g k θ‖
          = (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) *
              ‖Complex.sin ((d * (k + 1) : ℂ) * θ)‖ := by
            simp only [g, norm_mul, norm_div, Complex.norm_natCast]
            rw [show (-(d * (k + 1) : ℤ)) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; ring,
              norm_s_zpow_neg hq (d * (k + 1))]
        _ ≤ (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
              Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
            have hdiv : (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤
                (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) :=
              div_le_self (Real.rpow_nonneg hs0.le _) hk1
            nlinarith [norm_nonneg (Complex.sin ((d * (k + 1) : ℂ) * θ)),
              Real.rpow_nonneg hs0.le (-((d * (k + 1) : ℕ) : ℝ))]
        _ = r ^ (k + 1) := hrpow.symm
    have htsum_deriv : HasDerivAt (fun z => ∑' k, g k z) (∑' k, g' k θ) θ :=
      hasDerivAt_tsum_of_isPreconnected (t := Metric.ball θ δ) hsumm_u Metric.isOpen_ball
        (convex_ball θ δ).isPreconnected (fun k z _ => hg_deriv k z) hg'_bound
        (Metric.mem_ball_self hδ) hsumm_gθ (Metric.mem_ball_self hδ)
    have hmul := htsum_deriv.const_mul (a d : ℂ)
    have hpull : (a d : ℂ) * (∑' k : ℕ, g' k θ) = ((d : ℂ) * (a d : ℂ)) *
        ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * θ) := by
      have h1 : (∑' k : ℕ, g' k θ) = (d : ℂ) * ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
          Complex.cos ((d * (k + 1) : ℂ) * θ) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun k => by dsimp only [g']; ring
      rw [h1]; ring
    rw [hpull] at hmul
    exact hmul

lemma hasDerivAt_fDensity {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) (a : ℕ → ℝ)
    {θ : ℂ} (hθ : θ ∈ openStrip (2 * sigma1 q)) :
    HasDerivAt (fDensity q prof.D₀ a) (fDensityDeriv q prof.D₀ a θ) θ := by
  have hθ_lt : |θ.im| < 2 * sigma1 q := hθ
  set σ : ℝ := (|θ.im| + 2 * sigma1 q) / 2 with hσ_def
  have hσ_gt : |θ.im| < σ := by rw [hσ_def]; linarith
  have hσ_lt : σ < 2 * sigma1 q := by rw [hσ_def]; linarith
  set δ : ℝ := σ - |θ.im| with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hball_sub : ∀ z ∈ Metric.ball θ δ, |z.im| ≤ σ := by
    intro z hz
    have hdist : |z.im - θ.im| ≤ ‖z - θ‖ := by
      simpa using Complex.abs_im_le_norm (z - θ)
    have hlt : ‖z - θ‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have htri : |z.im| ≤ |θ.im| + |z.im - θ.im| := by
      have := abs_add_le θ.im (z.im - θ.im); simpa using this
    linarith
  unfold fDensity fDensityDeriv
  have h0 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 θ := hasDerivAt_const θ 1
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 prof.D₀)
    (A := fun d z => ((d : ℂ) * (a d : ℂ)) * ∑' k : ℕ,
      ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * z))
    (A' := fun d => -(((d : ℂ) ^ 2 * (a d : ℂ)) * ∑' k : ℕ,
      ((k + 1 : ℕ) : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
        Complex.sin ((d * (k + 1) : ℂ) * θ)))
    (x := θ) ?_
  · convert h0.sub hsum using 1
    rw [Finset.sum_neg_distrib, zero_sub, neg_neg]
  · intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hs0 : 0 < Real.sqrt q := by linarith [sqrt_q_gt_one hq]
    set r : ℝ := (Real.sqrt q) ^ (-(d : ℝ)) * Real.exp ((d : ℝ) * σ)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := strip_ratio_lt_one hq hd1 hσ_lt
    let g : ℕ → ℂ → ℂ := fun k z =>
      ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * z)
    let g' : ℕ → ℂ → ℂ := fun k z =>
      -((d : ℂ) * ((k + 1 : ℕ) : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
        Complex.sin ((d * (k + 1) : ℂ) * z))
    have hg_deriv : ∀ k z, HasDerivAt (g k) (g' k z) z := by
      intro k z
      have hlin : HasDerivAt (fun w : ℂ => ((d * (k + 1) : ℂ) * w)) (d * (k + 1) : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul ((d * (k + 1) : ℂ))
      have hcos := (Complex.hasDerivAt_cos _).comp z hlin
      have hmul := hcos.const_mul ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)))
      have heq : ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
          (-Complex.sin ((d * (k + 1) : ℂ) * z) * (d * (k + 1) : ℂ)) = g' k z := by
        simp only [g']; push_cast; ring
      rw [heq] at hmul
      exact hmul
    have hg'_bound : ∀ k z, z ∈ Metric.ball θ δ →
        ‖g' k z‖ ≤ (d : ℝ) * ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by
      intro k z hz
      have hzim : |z.im| ≤ σ := hball_sub z hz
      have hsin : ‖Complex.sin ((d * (k + 1) : ℂ) * z)‖ ≤ Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
        calc ‖Complex.sin ((d * (k + 1) : ℂ) * z)‖
            ≤ Real.exp |((d * (k + 1) : ℂ) * z).im| := norm_sin_le_exp_abs_im _
          _ ≤ Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
              apply Real.exp_le_exp.mpr
              have him : ((d * (k + 1) : ℂ) * z).im = (d : ℝ) * ((k + 1 : ℕ) : ℝ) * z.im := by
                have hcast : ((d * (k + 1) : ℂ)) = (((d : ℝ) * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
                  push_cast; rfl
                rw [hcast, Complex.im_ofReal_mul]
              rw [him, abs_mul, abs_of_nonneg (by positivity)]
              gcongr
      have hrpow : r ^ (k + 1) = (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
          Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
        rw [mul_pow, ← Real.rpow_natCast ((Real.sqrt q) ^ (-(d : ℝ))) (k + 1),
          ← Real.rpow_mul hs0.le, ← Real.exp_nat_mul]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      calc ‖g' k z‖
          = (d : ℝ) * ((k + 1 : ℕ) : ℝ) * (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
              ‖Complex.sin ((d * (k + 1) : ℂ) * z)‖ := by
            simp only [g', norm_neg, norm_mul, Complex.norm_natCast]
            rw [show (-(d * (k + 1) : ℤ)) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; ring,
              norm_s_zpow_neg hq (d * (k + 1))]
        _ ≤ (d : ℝ) * ((k + 1 : ℕ) : ℝ) * (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
              Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by gcongr
        _ = (d : ℝ) * ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by rw [hrpow]; ring
    have hsumm_u : Summable (fun k : ℕ => (d : ℝ) * ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := by
      have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := r)
        (by rw [Real.norm_of_nonneg hr0]; exact hr1)).summable
      have h1 := summable_geometric_of_lt_one hr0 hr1
      have h2 := (h0.add h1).mul_left ((d : ℝ) * r)
      convert h2 using 1; ext k; push_cast; ring
    have hsumm_gθ : Summable (fun k : ℕ => g k θ) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => r ^ (k + 1))
        ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)) ?_
      intro k
      have hθim : |θ.im| ≤ σ := hσ_gt.le
      have hcos : ‖Complex.cos ((d * (k + 1) : ℂ) * θ)‖ ≤ Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
        calc ‖Complex.cos ((d * (k + 1) : ℂ) * θ)‖
            ≤ Real.exp |((d * (k + 1) : ℂ) * θ).im| := norm_cos_le_exp_abs_im _
          _ ≤ Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
              apply Real.exp_le_exp.mpr
              have him : ((d * (k + 1) : ℂ) * θ).im = (d : ℝ) * ((k + 1 : ℕ) : ℝ) * θ.im := by
                have hcast : ((d * (k + 1) : ℂ)) = (((d : ℝ) * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
                  push_cast; rfl
                rw [hcast, Complex.im_ofReal_mul]
              rw [him, abs_mul, abs_of_nonneg (by positivity)]
              gcongr
      have hrpow : r ^ (k + 1) = (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
          Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by
        rw [mul_pow, ← Real.rpow_natCast ((Real.sqrt q) ^ (-(d : ℝ))) (k + 1),
          ← Real.rpow_mul hs0.le, ← Real.exp_nat_mul]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      calc ‖g k θ‖
          = (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
              ‖Complex.cos ((d * (k + 1) : ℂ) * θ)‖ := by
            simp only [g, norm_mul]
            rw [show (-(d * (k + 1) : ℤ)) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; ring,
              norm_s_zpow_neg hq (d * (k + 1))]
        _ ≤ (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
              Real.exp ((d : ℝ) * (k + 1 : ℕ) * σ) := by gcongr
        _ = r ^ (k + 1) := hrpow.symm
    have htsum_deriv : HasDerivAt (fun z => ∑' k, g k z) (∑' k, g' k θ) θ :=
      hasDerivAt_tsum_of_isPreconnected (t := Metric.ball θ δ) hsumm_u Metric.isOpen_ball
        (convex_ball θ δ).isPreconnected (fun k z _ => hg_deriv k z) hg'_bound
        (Metric.mem_ball_self hδ) hsumm_gθ (Metric.mem_ball_self hδ)
    have hmul := htsum_deriv.const_mul ((d : ℂ) * (a d : ℂ))
    convert hmul using 1
    have hpull : (∑' k, g' k θ) = -(d : ℂ) * ∑' k,
        ((k + 1 : ℕ) : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
          Complex.sin ((d * (k + 1) : ℂ) * θ) := by
      rw [← tsum_mul_left]; congr 1; ext k; simp only [g']; ring
    rw [hpull]; ring

lemma norm_fDensityDeriv_le_M1 {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) {θ : ℂ} (hθ : θ ∈ closedStrip (sigma1 q)) :
    ‖fDensityDeriv q prof.D₀ a θ‖ ≤ M1 q prof := by
  unfold fDensityDeriv M1
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have ⟨ha0, hab⟩ := ha.1 d hd
  have hs : 1 < Real.sqrt q := sqrt_q_gt_one hq
  have hs0 : 0 < Real.sqrt q := by linarith
  set r : ℝ := (Real.sqrt q) ^ (-(d : ℝ) / 2)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hs0.le _
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_def_of_pos hs0, Real.exp_lt_one_iff]
    have hlog := Real.log_pos hs
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    nlinarith
  have hterm : ∀ k : ℕ, ‖((k + 1 : ℕ) : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
      Complex.sin ((d * (k + 1) : ℂ) * θ)‖ ≤ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by
    intro k
    have hθim : |θ.im| ≤ sigma1 q := hθ
    have hsin : ‖Complex.sin ((d * (k + 1) : ℂ) * θ)‖ ≤
        Real.exp ((d : ℝ) * (k + 1 : ℕ) * sigma1 q) := by
      calc ‖Complex.sin ((d * (k + 1) : ℂ) * θ)‖
          ≤ Real.exp |((d * (k + 1) : ℂ) * θ).im| := norm_sin_le_exp_abs_im _
        _ ≤ Real.exp ((d : ℝ) * (k + 1 : ℕ) * sigma1 q) := by
            apply Real.exp_le_exp.mpr
            have him : ((d * (k + 1) : ℂ) * θ).im = (d : ℝ) * ((k + 1 : ℕ) : ℝ) * θ.im := by
              have hcast : ((d * (k + 1) : ℂ)) = (((d : ℝ) * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
                push_cast; rfl
              rw [hcast, Complex.im_ofReal_mul]
            rw [him, abs_mul, abs_of_nonneg (by positivity)]
            gcongr
    have hprod : (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
        Real.exp ((d : ℝ) * (k + 1 : ℕ) * sigma1 q) = r ^ (k + 1) := by
      unfold r sigma1
      rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    calc ‖((k + 1 : ℕ) : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
          Complex.sin ((d * (k + 1) : ℂ) * θ)‖
        = ((k + 1 : ℕ) : ℝ) * (Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
            ‖Complex.sin ((d * (k + 1) : ℂ) * θ)‖ := by
          simp only [norm_mul, Complex.norm_natCast]
          rw [show (-(d * (k + 1) : ℤ)) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; ring,
            norm_s_zpow_neg hq (d * (k + 1))]
      _ ≤ ((k + 1 : ℕ) : ℝ) * ((Real.sqrt q) ^ (-((d * (k + 1) : ℕ) : ℝ)) *
            Real.exp ((d : ℝ) * (k + 1 : ℕ) * sigma1 q)) := by
          rw [mul_assoc]; gcongr
      _ = ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by rw [hprod]
  have hsumm : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := by
    have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := r)
      (by rw [Real.norm_of_nonneg hr0]; exact hr1)).summable
    have h1 := summable_geometric_of_lt_one hr0 hr1
    convert (h0.add h1).mul_left r using 1; ext k; push_cast; ring
  have htsum_le : ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
      Complex.sin ((d * (k + 1) : ℂ) * θ)‖ ≤ r / (1 - r) ^ 2 := by
    have hsnorm : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
        Complex.sin ((d * (k + 1) : ℂ) * θ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumm
    calc _ ≤ ∑' k : ℕ, ‖((k + 1 : ℕ) : ℂ) * ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
          Complex.sin ((d * (k + 1) : ℂ) * θ)‖ := norm_tsum_le_tsum_norm hsnorm
      _ ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := hsnorm.tsum_le_tsum hterm hsumm
      _ = r / (1 - r) ^ 2 := tsum_succ_mul_geom_succ hr0 hr1
  have hcoeff : ‖(d : ℂ) ^ 2 * (a d : ℂ)‖ = (d : ℝ) ^ 2 * a d := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ha0]
  rw [norm_mul, hcoeff]
  have hr_div_nonneg : 0 ≤ r / (1 - r) ^ 2 := by positivity
  calc (d : ℝ) ^ 2 * a d * ‖∑' k : ℕ, _‖
      ≤ (d : ℝ) ^ 2 * a d * (r / (1 - r) ^ 2) := by gcongr
    _ ≤ (d : ℝ) ^ 2 * prof.b d * (r / (1 - r) ^ 2) := by gcongr
    _ = (d : ℝ) ^ 2 * prof.b d * r / (1 - r) ^ 2 := by ring

lemma fDensity_real_bounds {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (ξ : ℝ) :
    (fDensity q prof.D₀ a (ξ : ℂ)).im = 0 ∧
    prof.eps ≤ (fDensity q prof.D₀ a (ξ : ℂ)).re ∧
    (fDensity q prof.D₀ a (ξ : ℂ)).re ≤ 2 - prof.eps := by
  have hs : 1 < Real.sqrt q := sqrt_q_gt_one hq
  have hs0 : 0 < Real.sqrt q := by linarith
  -- Each term in fDensity at real ξ is real
  have hterm_real : ∀ d ∈ Finset.Icc 1 prof.D₀,
      ∃ x : ℝ, (∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) *
        Complex.cos ((d * (k + 1) : ℂ) * (ξ : ℂ))) = (x : ℂ) ∧
        |x| ≤ 1 / ((Real.sqrt q) ^ d - 1) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    set r : ℝ := (Real.sqrt q) ^ (-(d : ℝ))
    have hr0 : 0 ≤ r := Real.rpow_nonneg hs0.le _
    have hr1 : r < 1 := by
      have h1 : (Real.sqrt q) ^ d > 1 := one_lt_pow₀ hs (by omega)
      have h2 : r = ((Real.sqrt q) ^ d)⁻¹ := by
        dsimp only [r]; rw [Real.rpow_neg hs0.le, Real.rpow_natCast]
      rw [h2]; exact inv_lt_one_of_one_lt₀ h1
    let u : ℕ → ℝ := fun k =>
      (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) * Real.cos ((d : ℝ) * ((k + 1 : ℕ) : ℝ) * ξ)
    have hpow_eq : ∀ k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) = r ^ (k + 1) := by
      intro k
      dsimp only [r]
      rw [Real.rpow_neg hs0.le, Real.rpow_natCast, inv_pow, ← pow_mul, zpow_neg,
        show (d * (k + 1) : ℤ) = ((d * (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hsumm : Summable u := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => r ^ (k + 1))
        ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)) ?_
      intro k
      simp only [u, hpow_eq k]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
      exact mul_le_of_le_one_right (pow_nonneg hr0 _) (Real.abs_cos_le_one _)
    refine ⟨∑' k, u k, ?_, ?_⟩
    · rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => ?_
      simp only [u, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_cos,
        Complex.ofReal_natCast]
      congr 2; push_cast; ring
    · have hsnorm : Summable (fun k : ℕ => ‖u k‖) := hsumm.norm
      have hsr : Summable (fun k : ℕ => r ^ (k + 1)) :=
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)
      have hle : ‖∑' k, u k‖ ≤ ∑' k, r ^ (k + 1) :=
        (norm_tsum_le_tsum_norm hsnorm).trans (hsnorm.tsum_le_tsum (fun k => by
          simp only [u, hpow_eq k]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
          exact mul_le_of_le_one_right (pow_nonneg hr0 _) (Real.abs_cos_le_one _)) hsr)
      rw [Real.norm_eq_abs, tsum_geom_succ hr0 hr1] at hle
      have hr_eq : r / (1 - r) = 1 / ((Real.sqrt q) ^ d - 1) := by
        have h2 : r = ((Real.sqrt q) ^ d)⁻¹ := by
          dsimp only [r]; rw [Real.rpow_neg hs0.le, Real.rpow_natCast]
        have hsd : (Real.sqrt q) ^ d ≠ 0 := pow_ne_zero d hs0.ne'
        have hsd1 : (Real.sqrt q) ^ d - 1 ≠ 0 := by
          have := one_lt_pow₀ hs (by omega : d ≠ 0); linarith
        rw [h2]; field_simp [hsd, hsd1]
      rwa [hr_eq] at hle
  choose x hx_eq hx_abs using hterm_real
  have hsum_eq : ∑ d ∈ Finset.Icc 1 prof.D₀,
      ((d : ℂ) * (a d : ℂ)) * ∑' k : ℕ,
        ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * (ξ : ℂ)) =
      ((∑ d ∈ (Finset.Icc 1 prof.D₀).attach, (d.1 : ℝ) * a d.1 * x d.1 d.2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_attach (Finset.Icc 1 prof.D₀)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hx_eq d.1 d.2]; push_cast; ring
  have hf_val : fDensity q prof.D₀ a (ξ : ℂ) =
      ((1 - ∑ d ∈ (Finset.Icc 1 prof.D₀).attach, (d.1 : ℝ) * a d.1 * x d.1 d.2 : ℝ) : ℂ) := by
    unfold fDensity; rw [hsum_eq]; push_cast; rfl
  rw [hf_val, Complex.ofReal_im, Complex.ofReal_re]
  have hbound : |∑ d ∈ (Finset.Icc 1 prof.D₀).attach, (d.1 : ℝ) * a d.1 * x d.1 d.2| ≤
      ∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * prof.b d / ((Real.sqrt q) ^ d - 1) := by
    calc |∑ d ∈ (Finset.Icc 1 prof.D₀).attach, (d.1 : ℝ) * a d.1 * x d.1 d.2|
        ≤ ∑ d ∈ (Finset.Icc 1 prof.D₀).attach, |(d.1 : ℝ) * a d.1 * x d.1 d.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (Finset.Icc 1 prof.D₀).attach,
            (d.1 : ℝ) * prof.b d.1 / ((Real.sqrt q) ^ d.1 - 1) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have ⟨ha0, hab⟩ := ha.1 d.1 d.2
          have hd1 : 1 ≤ d.1 := (Finset.mem_Icc.mp d.2).1
          have hpow : 1 < (Real.sqrt q) ^ d.1 := one_lt_pow₀ hs (by omega)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d.1), abs_of_nonneg ha0]
          calc (d.1 : ℝ) * a d.1 * |x d.1 d.2|
              ≤ (d.1 : ℝ) * a d.1 * (1 / ((Real.sqrt q) ^ d.1 - 1)) := by gcongr; exact hx_abs d.1 d.2
            _ ≤ (d.1 : ℝ) * prof.b d.1 * (1 / ((Real.sqrt q) ^ d.1 - 1)) := by gcongr
            _ = (d.1 : ℝ) * prof.b d.1 / ((Real.sqrt q) ^ d.1 - 1) := by ring
      _ = ∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * prof.b d / ((Real.sqrt q) ^ d - 1) :=
          Finset.sum_attach (Finset.Icc 1 prof.D₀) (fun d => (d : ℝ) * prof.b d / ((Real.sqrt q) ^ d - 1))
  refine ⟨rfl, ?_, ?_⟩
  · unfold StrictInteriorProfile.eps
    linarith [le_abs_self (∑ d ∈ (Finset.Icc 1 prof.D₀).attach, (d.1 : ℝ) * a d.1 * x d.1 d.2)]
  · unfold StrictInteriorProfile.eps
    linarith [neg_abs_le (∑ d ∈ (Finset.Icc 1 prof.D₀).attach, (d.1 : ℝ) * a d.1 * x d.1 d.2)]

lemma re_fDensity_ge_half_eps {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) {θ : ℂ} (hθ : θ ∈ closedStrip (sigma2 q prof)) :
    prof.eps / 2 ≤ (fDensity q prof.D₀ a θ).re := by
  set ξ : ℝ := θ.re
  set τ : ℝ := θ.im
  have hτ : |τ| ≤ sigma2 q prof := hθ
  have hreal := (fDensity_real_bounds hq prof ha ξ).2.1
  have hconv : Convex ℝ (closedStrip (sigma1 q)) := by
    intro x hx y hy c d hc hd hcd
    change |(c • x + d • y).im| ≤ sigma1 q
    have him : (c • x + d • y).im = c * x.im + d * y.im := by simp
    rw [him]
    have hx' : |x.im| ≤ sigma1 q := hx
    have hy' : |y.im| ≤ sigma1 q := hy
    calc |c * x.im + d * y.im|
        ≤ |c * x.im| + |d * y.im| := abs_add_le _ _
      _ = c * |x.im| + d * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
      _ ≤ c * sigma1 q + d * sigma1 q := by nlinarith
      _ = sigma1 q := by rw [← add_mul, hcd, one_mul]
  have hderiv_le : ∀ z ∈ closedStrip (sigma1 q), ‖deriv (fDensity q prof.D₀ a) z‖ ≤ M1 q prof := by
    intro z hz
    have hz' : |z.im| ≤ sigma1 q := hz
    have hlt : |z.im| < 2 * sigma1 q := by linarith [sigma1_pos hq]
    rw [(hasDerivAt_fDensity hq prof a hlt).deriv]
    exact norm_fDensityDeriv_le_M1 hq prof ha hz
  have hξ_mem : (ξ : ℂ) ∈ closedStrip (sigma1 q) := by
    change |(ξ : ℂ).im| ≤ sigma1 q
    simp [(sigma1_pos hq).le]
  have hθ_mem : θ ∈ closedStrip (sigma1 q) := le_trans hθ (sigma2_le_sigma1 q prof)
  have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => by
      have hz' : |z.im| ≤ sigma1 q := hz
      have hlt : z ∈ openStrip (2 * sigma1 q) := by
        change |z.im| < 2 * sigma1 q; linarith [sigma1_pos hq]
      exact (hasDerivAt_fDensity hq prof a hlt).differentiableAt)
    hderiv_le hξ_mem hθ_mem
  -- Simplify ‖θ - ξ‖ = |τ|
  have hdist : ‖θ - (ξ : ℂ)‖ = |τ| := by
    have hsub : θ - (ξ : ℂ) = (τ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ξ, τ]
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hdist] at hmvt
  have hMσ : M1 q prof * |τ| < prof.eps / 2 := by
    have hσ2 : sigma2 q prof ≤ prof.eps / (2 * M1 q prof + 1) := min_le_right _ _
    have hM0 : 0 ≤ M1 q prof := M1_nonneg hq prof
    have heps : 0 < prof.eps := prof.hslack
    have h1 : M1 q prof * |τ| ≤ M1 q prof * (prof.eps / (2 * M1 q prof + 1)) := by
      gcongr; exact le_trans hτ hσ2
    have h2 : M1 q prof * (prof.eps / (2 * M1 q prof + 1)) < prof.eps / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  have hre_diff : |(fDensity q prof.D₀ a θ).re - (fDensity q prof.D₀ a (ξ : ℂ)).re| ≤
      ‖fDensity q prof.D₀ a θ - fDensity q prof.D₀ a (ξ : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm (fDensity q prof.D₀ a θ - fDensity q prof.D₀ a (ξ : ℂ))
  linarith [le_abs_self ((fDensity q prof.D₀ a (ξ : ℂ)).re - (fDensity q prof.D₀ a θ).re),
    abs_sub_comm (fDensity q prof.D₀ a θ).re (fDensity q prof.D₀ a (ξ : ℂ)).re]

/-! ### Coercivity, Symmetries, and Global Biholomorphic Inverse `T_a` -/

lemma FMap_coercive {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) {θ₁ θ₂ : ℂ}
    (h1 : θ₁ ∈ closedStrip (sigma2 q prof)) (h2 : θ₂ ∈ closedStrip (sigma2 q prof)) :
    (prof.eps / 2) * ‖θ₂ - θ₁‖ ≤ ‖FMap q prof.D₀ a θ₂ - FMap q prof.D₀ a θ₁‖ := by
  let γ : ℝ → ℂ := fun t => θ₁ + (t : ℂ) * (θ₂ - θ₁)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closedStrip (sigma2 q prof) := by
    intro t ht
    change |(γ t).im| ≤ sigma2 q prof
    have him : (γ t).im = (1 - t) * θ₁.im + t * θ₂.im := by simp [γ]; ring
    rw [him]
    calc |(1 - t) * θ₁.im + t * θ₂.im|
        ≤ |(1 - t) * θ₁.im| + |t * θ₂.im| := abs_add_le _ _
      _ = (1 - t) * |θ₁.im| + t * |θ₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * sigma2 q prof + t * sigma2 q prof := by
          have h1' : |θ₁.im| ≤ sigma2 q prof := h1
          have h2' : |θ₂.im| ≤ sigma2 q prof := h2
          have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
          have ht2 : 0 ≤ t := ht.1
          nlinarith
      _ = sigma2 q prof := by ring
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => FMap q prof.D₀ a (γ s))
        (fDensity q prof.D₀ a (γ t) * (θ₂ - θ₁)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hlt : |(γ t).im| < 2 * sigma1 q :=
      lt_of_le_of_lt (hγ_mem t ht) (lt_of_le_of_lt (sigma2_le_sigma1 q prof) (by linarith [sigma1_pos hq]))
    have hγd : HasDerivAt γ (θ₂ - θ₁) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa [γ] using (h1.mul_const (θ₂ - θ₁)).const_add θ₁
    exact (hasDerivAt_FMap hq prof a hlt).comp t hγd
  have hcont : ContinuousOn (fun t : ℝ => fDensity q prof.D₀ a (γ t)) (Set.Icc 0 1) := by
    intro t ht
    have hlt : |(γ t).im| < 2 * sigma1 q :=
      lt_of_le_of_lt (hγ_mem t ht) (lt_of_le_of_lt (sigma2_le_sigma1 q prof) (by linarith [sigma1_pos hq]))
    have hf_cont : ContinuousAt (fDensity q prof.D₀ a) (γ t) :=
      (hasDerivAt_fDensity hq prof a hlt).continuousAt
    have hγ_cont : ContinuousAt γ t := by fun_prop
    exact (hf_cont.comp hγ_cont).continuousWithinAt
  have hftc : ∫ t in (0 : ℝ)..1, fDensity q prof.D₀ a (γ t) * (θ₂ - θ₁) =
      FMap q prof.D₀ a θ₂ - FMap q prof.D₀ a θ₁ := by
    have hint : IntervalIntegrable (fun t : ℝ => fDensity q prof.D₀ a (γ t) * (θ₂ - θ₁))
        MeasureTheory.volume 0 1 :=
      (hcont.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [γ] using h
  rw [intervalIntegral.integral_mul_const] at hftc
  have hre_int : prof.eps / 2 ≤ (∫ t in (0 : ℝ)..1, fDensity q prof.D₀ a (γ t)).re := by
    have hint : IntervalIntegrable (fun t : ℝ => fDensity q prof.D₀ a (γ t)) MeasureTheory.volume 0 1 :=
      hcont.intervalIntegrable_of_Icc (by norm_num)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
    have h1 : ∫ t in (0 : ℝ)..1, (prof.eps / 2 : ℝ) = prof.eps / 2 := by simp
    rw [← h1]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (Complex.continuous_re.comp_continuousOn hcont |>.intervalIntegrable_of_Icc (by norm_num))
      fun t ht => ?_
    exact re_fDensity_ge_half_eps hq prof ha (hγ_mem t ht)
  have hnorm_int : prof.eps / 2 ≤ ‖∫ t in (0 : ℝ)..1, fDensity q prof.D₀ a (γ t)‖ :=
    le_trans hre_int (Complex.re_le_norm _)
  rw [← hftc, norm_mul]
  exact mul_le_mul_of_nonneg_right hnorm_int (norm_nonneg _)

lemma FMap_real_im_eq_zero {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q) (a : ℕ → ℝ)
    (ξ : ℝ) : (FMap q prof.D₀ a (ξ : ℂ)).im = 0 := by
  have hs : 1 < Real.sqrt q := sqrt_q_gt_one hq
  have hs0 : 0 < Real.sqrt q := by linarith
  unfold FMap
  rw [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero, Complex.im_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Complex.im_ofReal_mul]
  suffices h : (∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
      Complex.sin ((d * (k + 1) : ℂ) * (ξ : ℂ))).im = 0 by rw [h, mul_zero]
  set r : ℝ := (Real.sqrt q) ^ (-(d : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg hs0.le _
  have hr1 : r < 1 := by
    have h1 : (Real.sqrt q) ^ d > 1 := one_lt_pow₀ hs (by omega)
    rw [show r = ((Real.sqrt q) ^ d)⁻¹ by dsimp only [r]; rw [Real.rpow_neg hs0.le, Real.rpow_natCast]]
    exact inv_lt_one_of_one_lt₀ h1
  let u : ℕ → ℝ := fun k =>
    ((Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℝ)) *
      Real.sin ((d : ℝ) * ((k + 1 : ℕ) : ℝ) * ξ)
  have hpow_eq : ∀ k : ℕ, (Real.sqrt q) ^ (-(d * (k + 1) : ℤ)) = r ^ (k + 1) := by
    intro k
    dsimp only [r]
    rw [Real.rpow_neg hs0.le, Real.rpow_natCast, inv_pow, ← pow_mul, zpow_neg,
      show (d * (k + 1) : ℤ) = ((d * (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hsumm : Summable u := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => r ^ (k + 1))
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)) ?_
    intro k
    simp only [u, hpow_eq k]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (by linarith))]
    exact (mul_le_of_le_one_right (div_nonneg (pow_nonneg hr0 _) (by linarith))
      (Real.abs_sin_le_one _)).trans (div_le_self (pow_nonneg hr0 _) hk1)
  have heq : (∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
      Complex.sin ((d * (k + 1) : ℂ) * (ξ : ℂ))) = ((∑' k, u k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    simp only [u, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_zpow,
      Complex.ofReal_sin, Complex.ofReal_natCast]
    congr 2; push_cast; ring
  rw [heq, Complex.ofReal_im]

lemma FMap_im_lower {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) {θ : ℂ} (hθ : θ ∈ closedStrip (sigma2 q prof)) :
    (prof.eps / 2) * |θ.im| ≤ |(FMap q prof.D₀ a θ).im| := by
  set ξ : ℝ := θ.re
  set τ : ℝ := θ.im
  let γ : ℝ → ℂ := fun y => (ξ : ℂ) + (y : ℂ) * Complex.I
  have hγ_mem : ∀ y ∈ Set.uIcc (0 : ℝ) τ, γ y ∈ closedStrip (sigma2 q prof) := by
    intro y hy
    change |(γ y).im| ≤ sigma2 q prof
    have him : (γ y).im = y := by simp [γ]
    rw [him]
    have hτ : |τ| ≤ sigma2 q prof := hθ
    rcases le_total 0 τ with h | h
    · rw [Set.uIcc_of_le h] at hy
      rw [abs_of_nonneg hy.1]; exact hy.2.trans (le_trans (le_abs_self τ) hτ)
    · rw [Set.uIcc_of_ge h] at hy
      rw [abs_of_nonpos hy.2]
      have hneg : -y ≤ -τ := by linarith [hy.1]
      exact hneg.trans (le_trans (neg_le_abs τ) hτ)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun s : ℝ => FMap q prof.D₀ a (γ s))
        (fDensity q prof.D₀ a (γ y) * Complex.I) y := by
    intro y hy
    have hlt : |(γ y).im| < 2 * sigma1 q :=
      lt_of_le_of_lt (hγ_mem y hy) (lt_of_le_of_lt (sigma2_le_sigma1 q prof) (by linarith [sigma1_pos hq]))
    have hγd : HasDerivAt γ Complex.I y := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      simpa [γ] using (h1.mul_const Complex.I).const_add (ξ : ℂ)
    exact (hasDerivAt_FMap hq prof a hlt).comp y hγd
  have hcont : ContinuousOn (fun y : ℝ => fDensity q prof.D₀ a (γ y) * Complex.I) (Set.uIcc 0 τ) := by
    intro y hy
    have hlt : |(γ y).im| < 2 * sigma1 q :=
      lt_of_le_of_lt (hγ_mem y hy) (lt_of_le_of_lt (sigma2_le_sigma1 q prof) (by linarith [sigma1_pos hq]))
    have hf_cont : ContinuousAt (fDensity q prof.D₀ a) (γ y) :=
      (hasDerivAt_fDensity hq prof a hlt).continuousAt
    have hγ_cont : ContinuousAt γ y := by fun_prop
    exact ((hf_cont.comp hγ_cont).mul continuousAt_const).continuousWithinAt
  have hftc : ∫ y in (0 : ℝ)..τ, fDensity q prof.D₀ a (γ y) * Complex.I =
      FMap q prof.D₀ a θ - FMap q prof.D₀ a (ξ : ℂ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
    have hγτ : γ τ = θ := by apply Complex.ext <;> simp [γ, ξ, τ]
    have hγ0 : γ 0 = (ξ : ℂ) := by simp [γ]
    rwa [hγτ, hγ0] at h
  have him_eq : (FMap q prof.D₀ a θ).im = ∫ y in (0 : ℝ)..τ, (fDensity q prof.D₀ a (γ y)).re := by
    have him0 := FMap_real_im_eq_zero hq prof a ξ
    have h1 : (FMap q prof.D₀ a θ).im = (FMap q prof.D₀ a θ - FMap q prof.D₀ a (ξ : ℂ)).im := by
      rw [Complex.sub_im, him0, sub_zero]
    rw [h1, ← hftc, ← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm hcont.intervalIntegrable]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp
  rw [him_eq]
  rcases le_total 0 τ with hτ0 | hτ0
  · have hmono : prof.eps / 2 * τ ≤ ∫ y in (0 : ℝ)..τ, (fDensity q prof.D₀ a (γ y)).re := by
      have hconst : ∫ _y in (0 : ℝ)..τ, (prof.eps / 2 : ℝ) = prof.eps / 2 * τ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hτ0 intervalIntegrable_const
        (Complex.continuous_re.comp_continuousOn
          (by
            intro y hy
            have hy' : y ∈ Set.uIcc 0 τ := by rwa [Set.uIcc_of_le hτ0]
            have hlt : |(γ y).im| < 2 * sigma1 q :=
              lt_of_le_of_lt (hγ_mem y hy') (lt_of_le_of_lt (sigma2_le_sigma1 q prof) (by linarith [sigma1_pos hq]))
            have hγc : Continuous γ := by fun_prop
            exact ((hasDerivAt_fDensity hq prof a hlt).continuousAt.comp
              hγc.continuousAt).continuousWithinAt)
          |>.intervalIntegrable_of_Icc hτ0) fun y hy => ?_
      exact re_fDensity_ge_half_eps hq prof ha (hγ_mem y (by rwa [Set.uIcc_of_le hτ0]))
    rw [abs_of_nonneg hτ0]
    exact hmono.trans (le_abs_self _)
  · have hmono : prof.eps / 2 * (-τ) ≤ ∫ y in τ..(0 : ℝ), (fDensity q prof.D₀ a (γ y)).re := by
      have hconst : ∫ _y in τ..(0 : ℝ), (prof.eps / 2 : ℝ) = prof.eps / 2 * (-τ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hτ0 intervalIntegrable_const
        (Complex.continuous_re.comp_continuousOn
          (by
            intro y hy
            have hy' : y ∈ Set.uIcc 0 τ := by rwa [Set.uIcc_of_ge hτ0]
            have hlt : |(γ y).im| < 2 * sigma1 q :=
              lt_of_le_of_lt (hγ_mem y hy') (lt_of_le_of_lt (sigma2_le_sigma1 q prof) (by linarith [sigma1_pos hq]))
            have hγc : Continuous γ := by fun_prop
            exact ((hasDerivAt_fDensity hq prof a hlt).continuousAt.comp
              hγc.continuousAt).continuousWithinAt)
          |>.intervalIntegrable_of_Icc hτ0) fun y hy => ?_
      exact re_fDensity_ge_half_eps hq prof ha (hγ_mem y (by rwa [Set.uIcc_of_ge hτ0]))
    rw [intervalIntegral.integral_symm 0 τ] at hmono
    rw [abs_of_nonpos hτ0]
    exact hmono.trans (neg_le_abs _)

lemma FMap_symmetries (q D₀ : ℕ) (a : ℕ → ℝ) (θ : ℂ) :
    FMap q D₀ a (-θ) = -FMap q D₀ a θ ∧
    FMap q D₀ a (θ + 2 * Real.pi) = FMap q D₀ a θ + 2 * Real.pi ∧
    FMap q D₀ a 0 = 0 ∧
    FMap q D₀ a (Real.pi : ℂ) = (Real.pi : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold FMap
    have h1 : ∀ d ∈ Finset.Icc 1 D₀,
        (a d : ℂ) * ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
          Complex.sin ((d * (k + 1) : ℂ) * (-θ)) =
        -((a d : ℂ) * ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
          Complex.sin ((d * (k + 1) : ℂ) * θ)) := by
      intro d _
      have hneg : (fun k : ℕ => ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
          Complex.sin ((d * (k + 1) : ℂ) * (-θ))) =
          fun k : ℕ => -(((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
            Complex.sin ((d * (k + 1) : ℂ) * θ)) := by
        ext k; rw [mul_neg, Complex.sin_neg, mul_neg]
      rw [hneg, tsum_neg]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]; ring
  · unfold FMap
    have h1 : ∀ d ∈ Finset.Icc 1 D₀, ∀ k : ℕ,
        Complex.sin ((d * (k + 1) : ℂ) * (θ + 2 * (Real.pi : ℂ))) =
          Complex.sin ((d * (k + 1) : ℂ) * θ) := by
      intro d _ k
      have harg : (d * (k + 1) : ℂ) * (θ + 2 * (Real.pi : ℂ)) =
          (d * (k + 1) : ℂ) * θ + ((d * (k + 1) : ℕ) : ℂ) * (2 * (Real.pi : ℂ)) := by
        push_cast; ring
      rw [harg, Complex.sin_add_nat_mul_two_pi]
    have hsum_eq : ∑ d ∈ Finset.Icc 1 D₀, (a d : ℂ) *
        ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
          Complex.sin ((d * (k + 1) : ℂ) * (θ + 2 * (Real.pi : ℂ))) =
        ∑ d ∈ Finset.Icc 1 D₀, (a d : ℂ) *
        ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
          Complex.sin ((d * (k + 1) : ℂ) * θ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [tsum_congr fun k => by rw [h1 d hd k]]
    rw [hsum_eq]; ring
  · unfold FMap; simp
  · unfold FMap
    have h1 : ∀ d ∈ Finset.Icc 1 D₀, ∀ k : ℕ,
        Complex.sin ((d * (k + 1) : ℂ) * (Real.pi : ℂ)) = 0 := by
      intro d _ k
      have harg : (d * (k + 1) : ℂ) * (Real.pi : ℂ) = ((d * (k + 1) : ℕ) : ℂ) * (Real.pi : ℂ) := by
        push_cast; ring
      rw [harg, Complex.sin_nat_mul_pi]
    have hsum0 : ∑ d ∈ Finset.Icc 1 D₀, (a d : ℂ) *
        ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
          Complex.sin ((d * (k + 1) : ℂ) * (Real.pi : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have h0 : ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
          Complex.sin ((d * (k + 1) : ℂ) * (Real.pi : ℂ)) = 0 := by
        have hfun : (fun k : ℕ => ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
            Complex.sin ((d * (k + 1) : ℂ) * (Real.pi : ℂ))) = fun _ => 0 := by
          ext k; rw [h1 d hd k, mul_zero]
        rw [hfun, tsum_zero]
      rw [h0, mul_zero]
    rw [hsum0, sub_zero]

lemma closedStrip_rho_subset_image_FMap {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) :
    closedStrip (rhoStrip q prof) ⊆ FMap q prof.D₀ a '' openStrip (sigma2 q prof) ∧
    ∀ θ ∈ openStrip (sigma2 q prof),
      FMap q prof.D₀ a θ ∈ closedStrip (rhoStrip q prof) →
      θ ∈ closedStrip (sigma2 q prof / 2) := by
  have hbound_im : ∀ θ ∈ openStrip (sigma2 q prof),
      FMap q prof.D₀ a θ ∈ closedStrip (rhoStrip q prof) →
      θ ∈ closedStrip (sigma2 q prof / 2) := by
    intro θ hθ hu
    have hθ_le : θ ∈ closedStrip (sigma2 q prof) := show |θ.im| ≤ sigma2 q prof from le_of_lt hθ
    have him := FMap_im_lower hq prof ha hθ_le
    have hρ : |(FMap q prof.D₀ a θ).im| ≤ rhoStrip q prof := hu
    have heps : 0 < prof.eps := prof.hslack
    unfold rhoStrip at hρ
    change |θ.im| ≤ sigma2 q prof / 2
    nlinarith
  refine ⟨?_, hbound_im⟩
  set S := closedStrip (rhoStrip q prof)
  set U := openStrip (sigma2 q prof)
  set Ω := FMap q prof.D₀ a '' U
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  -- Ω is open because F_a has nonzero strict derivative everywhere on U
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨θ, hθ, rfl⟩
    have hθ_lt : |θ.im| < sigma2 q prof := hθ
    have hlt : |θ.im| < 2 * sigma1 q :=
      lt_of_lt_of_le hθ_lt (by linarith [sigma2_le_sigma1 q prof, sigma1_pos hq])
    have hdiff_on : DifferentiableOn ℂ (FMap q prof.D₀ a) (openStrip (2 * sigma1 q)) := fun z hz =>
      (hasDerivAt_FMap hq prof a hz).differentiableAt.differentiableWithinAt
    have hopen2 : IsOpen (openStrip (2 * sigma1 q)) :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hstrict : HasStrictDerivAt (FMap q prof.D₀ a) (fDensity q prof.D₀ a θ) θ := by
      have han := hdiff_on.analyticAt (hopen2.mem_nhds hlt)
      have hsd := han.hasStrictDerivAt
      rwa [(hasDerivAt_FMap hq prof a hlt).deriv] at hsd
    have hne : fDensity q prof.D₀ a θ ≠ 0 := by
      intro h0
      have hre := re_fDensity_ge_half_eps hq prof ha hθ_lt.le
      rw [h0, Complex.zero_re] at hre
      have heps := prof.hslack
      unfold StrictInteriorProfile.eps at hre
      linarith
    have hfderiv := hstrict.hasStrictFDerivAt_equiv hne
    let e := hfderiv.toOpenPartialHomeomorph (FMap q prof.D₀ a)
    have hθe : θ ∈ e.source := hfderiv.mem_toOpenPartialHomeomorph_source
    have hnhds : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (FMap q prof.D₀ a θ) := by
      exact (e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open).mem_nhds
        ⟨hfderiv.image_mem_toOpenPartialHomeomorph_target, by
          show e.symm (FMap q prof.D₀ a θ) ∈ U
          have heq : FMap q prof.D₀ a θ = e θ := rfl
          rw [heq, e.left_inv hθe]; exact hθ⟩
    refine Filter.mem_of_superset hnhds ?_
    rintro w ⟨hwt, hwu⟩
    exact ⟨e.symm w, hwu, e.right_inv hwt⟩
  -- S is connected (convex) and contains 0 ∈ S ∩ Ω
  have hS_conn : IsPreconnected S := by
    have hconv : Convex ℝ S := by
      intro x hx y hy c d hc hd hcd
      change |(c • x + d • y).im| ≤ rhoStrip q prof
      have him : (c • x + d • y).im = c * x.im + d * y.im := by simp
      rw [him]
      have hx' : |x.im| ≤ rhoStrip q prof := hx
      have hy' : |y.im| ≤ rhoStrip q prof := hy
      calc |c * x.im + d * y.im|
          ≤ |c * x.im| + |d * y.im| := abs_add_le _ _
        _ = c * |x.im| + d * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
        _ ≤ c * rhoStrip q prof + d * rhoStrip q prof := by nlinarith
        _ = rhoStrip q prof := by rw [← add_mul, hcd, one_mul]
    exact hconv.isPreconnected
  -- S ∩ Ω is closed in S
  have hSΩ_closed : IsClosed (S ∩ Ω) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u_seq u hu_mem hu_tendsto
    have hS_closed : IsClosed S :=
      isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    have huS : u ∈ S := hS_closed.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall fun n => (hu_mem n).1)
    choose θ_seq hθ_U hθ_eq using fun n => (hu_mem n).2
    -- θ_seq is bounded by coercivity
    have hbdd_u : ∃ R : ℝ, ∀ n, ‖u_seq n‖ ≤ R := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tendsto 1 zero_lt_one
      let R0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        (fun k => ‖u_seq k‖)
      refine ⟨max R0 (‖u‖ + 1), fun n => ?_⟩
      by_cases hn : n < N + 1
      · exact (Finset.le_sup' (fun k => ‖u_seq k‖) (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
      · have h1 := hN n (by omega)
        rw [dist_eq_norm] at h1
        have htri : ‖u_seq n‖ ≤ ‖u‖ + ‖u_seq n - u‖ := by
          have := norm_add_le u (u_seq n - u); simpa using this
        exact (by linarith : ‖u_seq n‖ ≤ ‖u‖ + 1).trans (le_max_right _ _)
    obtain ⟨R, hR⟩ := hbdd_u
    have hθ_ball : ∀ n, θ_seq n ∈ Metric.closedBall (0 : ℂ) (2 / prof.eps * R) := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0mem : (0 : ℂ) ∈ closedStrip (sigma2 q prof) := by
        change |(0 : ℂ).im| ≤ sigma2 q prof; simp [(sigma2_pos hq prof).le]
      have hθn_le : θ_seq n ∈ closedStrip (sigma2 q prof) :=
        show |(θ_seq n).im| ≤ sigma2 q prof from le_of_lt (hθ_U n)
      have hcoerc := FMap_coercive hq prof ha h0mem hθn_le
      rw [sub_zero, (FMap_symmetries q prof.D₀ a 0).2.2.1, sub_zero, hθ_eq n] at hcoerc
      have heps : 0 < prof.eps := prof.hslack
      have hRn := hR n
      rw [div_mul_eq_mul_div, le_div_iff₀ heps]
      linarith
    obtain ⟨θ_star, _, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_closedBall (0 : ℂ) (2 / prof.eps * R)).tendsto_subseq hθ_ball
    have hθ_star_im : θ_star ∈ closedStrip (sigma2 q prof / 2) := by
      have hcl : IsClosed (closedStrip (sigma2 q prof / 2)) :=
        isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
      exact hcl.mem_of_tendsto hφ_tendsto
        (Filter.Eventually.of_forall fun n => hbound_im (θ_seq (φ n)) (hθ_U (φ n))
          (by rw [hθ_eq]; exact (hu_mem (φ n)).1))
    have hθ_star_U : θ_star ∈ U := by
      have h1 : |θ_star.im| ≤ sigma2 q prof / 2 := hθ_star_im
      change |θ_star.im| < sigma2 q prof
      linarith [sigma2_pos hq prof]
    have hF_cont : ContinuousAt (FMap q prof.D₀ a) θ_star := by
      have h1 : |θ_star.im| < sigma2 q prof := hθ_star_U
      have hlt : |θ_star.im| < 2 * sigma1 q := by
        linarith [sigma2_le_sigma1 q prof, sigma1_pos hq]
      exact (hasDerivAt_FMap hq prof a hlt).continuousAt
    have hF_tendsto : Tendsto (fun n => FMap q prof.D₀ a (θ_seq (φ n))) atTop
        (𝓝 (FMap q prof.D₀ a θ_star)) := hF_cont.tendsto.comp hφ_tendsto
    have hu_sub : Tendsto (fun n => u_seq (φ n)) atTop (𝓝 u) :=
      hu_tendsto.comp hφ_mono.tendsto_atTop
    have hF_eq : FMap q prof.D₀ a θ_star = u := by
      have h1 : (fun n => FMap q prof.D₀ a (θ_seq (φ n))) = (fun n => u_seq (φ n)) := by
        ext n; exact hθ_eq (φ n)
      rw [h1] at hF_tendsto
      exact tendsto_nhds_unique hF_tendsto hu_sub
    exact ⟨huS, θ_star, hθ_star_U, hF_eq⟩
  -- Apply connectedness of S to the clopen partition (Ω, Ωᶜ)
  have h0S : (0 : ℂ) ∈ S := by
    change |(0 : ℂ).im| ≤ rhoStrip q prof; simp [(rhoStrip_pos hq prof).le]
  have h0Ω : (0 : ℂ) ∈ Ω :=
    ⟨0, by change |(0 : ℂ).im| < sigma2 q prof; simp [sigma2_pos hq prof],
      (FMap_symmetries q prof.D₀ a 0).2.2.1⟩
  by_contra hnot
  obtain ⟨u, huS, hu_nΩ⟩ := Set.not_subset.mp hnot
  have hS_sub : S ⊆ Ω ∪ (S ∩ Ω)ᶜ := fun x _ => by
    by_cases h : x ∈ Ω
    · exact Or.inl h
    · exact Or.inr fun hx => h hx.2
  have hdisj : S ∩ (Ω ∩ (S ∩ Ω)ᶜ) = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxS, hxΩ, hnot'⟩; exact hnot' ⟨hxS, hxΩ⟩
  have hne1 : (S ∩ Ω).Nonempty := ⟨0, h0S, h0Ω⟩
  have hne2 : (S ∩ (S ∩ Ω)ᶜ).Nonempty := ⟨u, huS, fun h => hu_nΩ h.2⟩
  have hcontra := hS_conn Ω (S ∩ Ω)ᶜ hΩ_open hSΩ_closed.isOpen_compl hS_sub hne1 hne2
  rw [hdisj] at hcontra
  exact Set.not_nonempty_empty hcontra

/-- The analytic inverse `T_a : ℂ → ℂ` of `F_a` on `S_ρ` (defined via `Function.invFunOn`). -/
def TMap (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (u : ℂ) : ℂ :=
  Function.invFunOn (FMap q prof.D₀ a) (openStrip (sigma2 q prof)) u

/-- Real-valued restriction `T_a|_{\mathbb{R}} : ℝ → ℝ`. -/
def TMapReal (q : ℕ) (prof : StrictInteriorProfile q) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  (TMap q prof a (u : ℂ)).re

private lemma TMap_on_image {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a)
    (hinj : Set.InjOn (FMap q prof.D₀ a) (openStrip (sigma2 q prof))) {u : ℂ}
    (hu : u ∈ FMap q prof.D₀ a '' openStrip (sigma2 q prof)) :
    (FMap q prof.D₀ a '' openStrip (sigma2 q prof)) ∈ 𝓝 u ∧
    HasDerivAt (TMap q prof a) (fDensity q prof.D₀ a (TMap q prof a u))⁻¹ u := by
  set θ := TMap q prof a u
  have hθU : θ ∈ openStrip (sigma2 q prof) := Function.invFunOn_mem hu
  have hFeq : FMap q prof.D₀ a θ = u := Function.invFunOn_eq hu
  have hF : DifferentiableOn ℂ (FMap q prof.D₀ a) (openStrip (2 * sigma1 q)) :=
    fun z hz => (hasDerivAt_FMap hq prof a hz).differentiableAt.differentiableWithinAt
  have hθU_lt : |θ.im| < sigma2 q prof := hθU
  have hlt : |θ.im| < 2 * sigma1 q :=
    lt_of_lt_of_le hθU_lt (by linarith [sigma2_le_sigma1 q prof, sigma1_pos hq])
  have hopen2 : IsOpen (openStrip (2 * sigma1 q)) :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hstrict : HasStrictDerivAt (FMap q prof.D₀ a) (fDensity q prof.D₀ a θ) θ := by
    have han := hF.analyticAt (hopen2.mem_nhds hlt)
    have hsd := han.hasStrictDerivAt
    rwa [(hasDerivAt_FMap hq prof a hlt).deriv] at hsd
  have hne : fDensity q prof.D₀ a θ ≠ 0 := by
    intro h0
    have hre := re_fDensity_ge_half_eps hq prof ha hθU_lt.le
    rw [h0, Complex.zero_re] at hre
    have heps := prof.hslack
    unfold StrictInteriorProfile.eps at hre
    linarith
  have hfderiv := hstrict.hasStrictFDerivAt_equiv hne
  let e := hfderiv.toOpenPartialHomeomorph (FMap q prof.D₀ a)
  have hU_open : IsOpen (openStrip (sigma2 q prof)) :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hθe : θ ∈ e.source := hfderiv.mem_toOpenPartialHomeomorph_source
  have hue : u ∈ e.target := by
    rw [← hFeq]; exact hfderiv.image_mem_toOpenPartialHomeomorph_target
  have hloc_deriv : HasDerivAt e.symm (fDensity q prof.D₀ a θ)⁻¹ u := by
    rw [← hFeq]
    exact (hstrict.to_localInverse (hf' := hne)).hasDerivAt
  have hnhds : e.target ∩ e.symm ⁻¹' openStrip (sigma2 q prof) ∈ 𝓝 u := by
    refine (e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open).mem_nhds
      ⟨hue, ?_⟩
    show e.symm u ∈ openStrip (sigma2 q prof)
    have heq : u = e θ := hFeq.symm
    rw [heq, e.left_inv hθe]; exact hθU
  have hev : TMap q prof a =ᶠ[𝓝 u] e.symm := by
    refine Filter.mem_of_superset hnhds ?_
    rintro w ⟨hwt, hwu⟩
    change TMap q prof a w = e.symm w
    have hFw : FMap q prof.D₀ a (e.symm w) = w := e.right_inv hwt
    calc TMap q prof a w = TMap q prof a (FMap q prof.D₀ a (e.symm w)) := by rw [hFw]
      _ = e.symm w := hinj (Function.invFunOn_mem ⟨e.symm w, hwu, rfl⟩) hwu
        (Function.invFunOn_eq ⟨e.symm w, hwu, rfl⟩)
  refine ⟨Filter.mem_of_superset hnhds ?_, hloc_deriv.congr_of_eventuallyEq hev⟩
  rintro w ⟨hwt, hwu⟩
  exact ⟨e.symm w, hwu, e.right_inv hwt⟩

/-- **Proposition 1 (`prop:T-strip`, Uniform Analytic Inverse `T_a`):**
Bundles all three parts of Proposition 1 uniformly for every `a ∈ 𝒦`. -/
theorem proposition_T_strip {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) :
    -- Part (1): holomorphy on S_{2σ₁}°, derivative bound M₁ on S_{σ₁}, Re f_a ≥ ε/2 on S_{σ₂}
    (DifferentiableOn ℂ (fDensity q prof.D₀ a) (openStrip (2 * sigma1 q)) ∧
     DifferentiableOn ℂ (FMap q prof.D₀ a) (openStrip (2 * sigma1 q)) ∧
     (∀ θ ∈ closedStrip (sigma1 q), ‖deriv (fDensity q prof.D₀ a) θ‖ ≤ M1 q prof) ∧
     (∀ θ ∈ closedStrip (sigma2 q prof), prof.eps / 2 ≤ (fDensity q prof.D₀ a θ).re)) ∧
    -- Part (2): F_a injective on S_{σ₂}° and image contains S_ρ
    (Set.InjOn (FMap q prof.D₀ a) (openStrip (sigma2 q prof)) ∧
     closedStrip (rhoStrip q prof) ⊆ FMap q prof.D₀ a '' openStrip (sigma2 q prof)) ∧
    -- Part (3): T_a : S_ρ → S_{σ₂/2} holomorphic, inverse, odd, real on ℝ, quasi-periodic,
    -- T_a(0) = 0, T_a(π) = π, and real derivative bounds 1/2 < T_a'(u) ≤ 1/ε, |T_a''(u)| ≤ M₁/ε³
    (DifferentiableOn ℂ (TMap q prof a) (closedStrip (rhoStrip q prof)) ∧
     (∀ u ∈ closedStrip (rhoStrip q prof),
       TMap q prof a u ∈ closedStrip (sigma2 q prof / 2) ∧
       FMap q prof.D₀ a (TMap q prof a u) = u) ∧
     (∀ θ ∈ closedStrip (sigma2 q prof / 2),
       FMap q prof.D₀ a θ ∈ closedStrip (rhoStrip q prof) →
       TMap q prof a (FMap q prof.D₀ a θ) = θ) ∧
     (∀ u ∈ closedStrip (rhoStrip q prof), TMap q prof a (-u) = -TMap q prof a u) ∧
     (∀ u : ℝ, (TMap q prof a (u : ℂ)).im = 0) ∧
     (∀ u ∈ closedStrip (rhoStrip q prof),
       TMap q prof a (u + 2 * Real.pi) = TMap q prof a u + 2 * Real.pi) ∧
     TMap q prof a 0 = 0 ∧
     TMap q prof a (Real.pi : ℂ) = (Real.pi : ℂ) ∧
     (∀ u : ℝ, (1 / 2 : ℝ) < deriv (TMapReal q prof a) u ∧
       deriv (TMapReal q prof a) u ≤ 1 / prof.eps ∧
       |deriv (deriv (TMapReal q prof a)) u| ≤ M1 q prof / prof.eps ^ 3)) := by
  have hpart1 : DifferentiableOn ℂ (fDensity q prof.D₀ a) (openStrip (2 * sigma1 q)) ∧
      DifferentiableOn ℂ (FMap q prof.D₀ a) (openStrip (2 * sigma1 q)) ∧
      (∀ θ ∈ closedStrip (sigma1 q), ‖deriv (fDensity q prof.D₀ a) θ‖ ≤ M1 q prof) ∧
      (∀ θ ∈ closedStrip (sigma2 q prof), prof.eps / 2 ≤ (fDensity q prof.D₀ a θ).re) := by
    refine ⟨fun z hz => (hasDerivAt_fDensity hq prof a hz).differentiableAt.differentiableWithinAt,
      fun z hz => (hasDerivAt_FMap hq prof a hz).differentiableAt.differentiableWithinAt,
      fun θ hθ => ?_, fun θ hθ => re_fDensity_ge_half_eps hq prof ha hθ⟩
    have hθ' : |θ.im| ≤ sigma1 q := hθ
    have hlt : |θ.im| < 2 * sigma1 q := by linarith [sigma1_pos hq]
    rw [(hasDerivAt_fDensity hq prof a hlt).deriv]
    exact norm_fDensityDeriv_le_M1 hq prof ha hθ
  have hinj : Set.InjOn (FMap q prof.D₀ a) (openStrip (sigma2 q prof)) := by
    intro θ₁ h1 θ₂ h2 heq
    have h1' : θ₁ ∈ closedStrip (sigma2 q prof) := show |θ₁.im| ≤ sigma2 q prof from le_of_lt h1
    have h2' : θ₂ ∈ closedStrip (sigma2 q prof) := show |θ₂.im| ≤ sigma2 q prof from le_of_lt h2
    have hcoerc := FMap_coercive hq prof ha h1' h2'
    rw [heq, sub_self, norm_zero] at hcoerc
    have heps : 0 < prof.eps := prof.hslack
    have hnorm0 : ‖θ₂ - θ₁‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  obtain ⟨himg, hbound_im⟩ := closedStrip_rho_subset_image_FMap hq prof ha
  have hT_inv : ∀ u ∈ closedStrip (rhoStrip q prof),
      TMap q prof a u ∈ openStrip (sigma2 q prof) ∧
      TMap q prof a u ∈ closedStrip (sigma2 q prof / 2) ∧
      FMap q prof.D₀ a (TMap q prof a u) = u := by
    intro u hu
    have hmem : u ∈ FMap q prof.D₀ a '' openStrip (sigma2 q prof) := himg hu
    have hU : TMap q prof a u ∈ openStrip (sigma2 q prof) :=
      Function.invFunOn_mem hmem
    have hFeq : FMap q prof.D₀ a (TMap q prof a u) = u :=
      Function.invFunOn_eq hmem
    exact ⟨hU, hbound_im _ hU (by rwa [hFeq]), hFeq⟩
  have hT_left : ∀ θ ∈ openStrip (sigma2 q prof),
      TMap q prof a (FMap q prof.D₀ a θ) = θ := by
    intro θ hθ
    exact hinj (Function.invFunOn_mem ⟨θ, hθ, rfl⟩) hθ (Function.invFunOn_eq ⟨θ, hθ, rfl⟩)
  have hT_deriv : ∀ u ∈ closedStrip (rhoStrip q prof),
      HasDerivAt (TMap q prof a) (fDensity q prof.D₀ a (TMap q prof a u))⁻¹ u :=
    fun _ hu => (TMap_on_image hq prof ha hinj (himg hu)).2
  -- Real-valued on ℝ: for u : ℝ, F_a(T_a(u)) = u has Im = 0, so by FMap_im_lower, Im(T_a(u)) = 0!
  have hT_real : ∀ u : ℝ, (TMap q prof a (u : ℂ)).im = 0 := by
    intro u
    have huS : (u : ℂ) ∈ closedStrip (rhoStrip q prof) := by
      change |(u : ℂ).im| ≤ rhoStrip q prof; simp [(rhoStrip_pos hq prof).le]
    obtain ⟨hθU, _, hFeq⟩ := hT_inv (u : ℂ) huS
    have hθU_le : TMap q prof a (u : ℂ) ∈ closedStrip (sigma2 q prof) :=
      show |(TMap q prof a (u : ℂ)).im| ≤ sigma2 q prof from le_of_lt hθU
    have him := FMap_im_lower hq prof ha hθU_le
    rw [hFeq, Complex.ofReal_im, abs_zero] at him
    have heps : 0 < prof.eps := prof.hslack
    have habs0 : |(TMap q prof a (u : ℂ)).im| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
    exact abs_eq_zero.mp habs0
  -- Real derivative bounds for TMapReal
  have hT_real_deriv : ∀ u : ℝ,
      HasDerivAt (TMapReal q prof a) (1 / (fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re) u := by
    intro u
    have huS : (u : ℂ) ∈ closedStrip (rhoStrip q prof) := by
      change |(u : ℂ).im| ≤ rhoStrip q prof; simp [(rhoStrip_pos hq prof).le]
    have hcomp := (hT_deriv (u : ℂ) huS).comp_ofReal
    have hre_deriv : HasDerivAt (TMapReal q prof a)
        ((fDensity q prof.D₀ a (TMap q prof a (u : ℂ)))⁻¹).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
    have hTeq : TMap q prof a (u : ℂ) = (TMapReal q prof a u : ℂ) :=
      Complex.ext rfl (by simp [hT_real u])
    have hf_im := (fDensity_real_bounds hq prof ha (TMapReal q prof a u)).1
    have hf_eq : fDensity q prof.D₀ a (TMap q prof a (u : ℂ)) =
        ((fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re : ℂ) := by
      rw [hTeq]; exact Complex.ext rfl (by simp [hf_im])
    have hinv_re : ((fDensity q prof.D₀ a (TMap q prof a (u : ℂ)))⁻¹).re =
        1 / (fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re := by
      rw [hf_eq, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rwa [hinv_re] at hre_deriv
  have hT_real_deriv2 : ∀ u : ℝ,
      HasDerivAt (deriv (TMapReal q prof a))
        (-(fDensityDeriv q prof.D₀ a (TMapReal q prof a u : ℂ)).re /
          ((fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re) ^ 3) u := by
    intro u
    have hfun : deriv (TMapReal q prof a) =
        fun x => (1 : ℝ) / (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re := by
      ext x; exact (hT_real_deriv x).deriv
    rw [hfun]
    have hθ_lt : |(TMapReal q prof a u : ℂ).im| < 2 * sigma1 q := by
      simp [sigma1_pos hq]
    have hf_d : HasDerivAt (fun x : ℝ => (fDensity q prof.D₀ a (x : ℂ)).re)
        (fDensityDeriv q prof.D₀ a (TMapReal q prof a u : ℂ)).re (TMapReal q prof a u) := by
      have h1 := (hasDerivAt_fDensity hq prof a (θ := (TMapReal q prof a u : ℂ)) hθ_lt).comp_ofReal
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (TMapReal q prof a u) h1
    have hcomp : HasDerivAt (fun x : ℝ => (fDensity q prof.D₀ a (TMapReal q prof a x : ℂ)).re)
        ((fDensityDeriv q prof.D₀ a (TMapReal q prof a u : ℂ)).re *
          (1 / (fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re)) u :=
      hf_d.comp u (hT_real_deriv u)
    have hf_pos : 0 < (fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re :=
      lt_of_lt_of_le prof.hslack (fDensity_real_bounds hq prof ha _).2.1
    have hinv := (hasDerivAt_const u (1 : ℝ)).div hcomp hf_pos.ne'
    have hval : (0 * (fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re -
        1 * ((fDensityDeriv q prof.D₀ a (TMapReal q prof a u : ℂ)).re *
          (1 / (fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re))) /
        ((fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re) ^ 2 =
        -(fDensityDeriv q prof.D₀ a (TMapReal q prof a u : ℂ)).re /
          ((fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re) ^ 3 := by
      have hfne : (fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re ≠ 0 := hf_pos.ne'
      field_simp [hfne]
      ring
    rw [hval] at hinv
    exact hinv
  refine ⟨hpart1, ⟨hinj, himg⟩, ?_, ?_, ?_, ?_, hT_real, ?_, ?_, ?_, ?_⟩
  · exact fun u hu => (hT_deriv u hu).differentiableAt.differentiableWithinAt
  · exact fun u hu => ⟨(hT_inv u hu).2.1, (hT_inv u hu).2.2⟩
  · intro θ hθ _
    have hθ' : |θ.im| ≤ sigma2 q prof / 2 := hθ
    exact hT_left θ (show |θ.im| < sigma2 q prof by linarith [sigma2_pos hq prof])
  · intro u hu
    obtain ⟨hθU, _, hFeq⟩ := hT_inv u hu
    have hθU' : |(TMap q prof a u).im| < sigma2 q prof := hθU
    have hnegU : -TMap q prof a u ∈ openStrip (sigma2 q prof) := by
      change |(-TMap q prof a u).im| < sigma2 q prof
      simpa using hθU'
    have hFneg : FMap q prof.D₀ a (-TMap q prof a u) = -u := by
      rw [(FMap_symmetries q prof.D₀ a _).1, hFeq]
    rw [← hFneg, hT_left _ hnegU]
  · intro u hu
    obtain ⟨hθU, _, hFeq⟩ := hT_inv u hu
    have hθU' : |(TMap q prof a u).im| < sigma2 q prof := hθU
    have haddU : TMap q prof a u + 2 * Real.pi ∈ openStrip (sigma2 q prof) := by
      change |(TMap q prof a u + 2 * Real.pi).im| < sigma2 q prof
      simpa using hθU'
    have hFadd : FMap q prof.D₀ a (TMap q prof a u + 2 * Real.pi) = u + 2 * Real.pi := by
      rw [(FMap_symmetries q prof.D₀ a _).2.1, hFeq]
    rw [← hFadd, hT_left _ haddU]
  · have h0U : (0 : ℂ) ∈ openStrip (sigma2 q prof) := by
      change |(0 : ℂ).im| < sigma2 q prof; simp [sigma2_pos hq prof]
    have hF0 := (FMap_symmetries q prof.D₀ a 0).2.2.1
    calc TMap q prof a 0 = TMap q prof a (FMap q prof.D₀ a 0) := by rw [hF0]
      _ = 0 := hT_left 0 h0U
  · have hπU : (Real.pi : ℂ) ∈ openStrip (sigma2 q prof) := by
      change |(Real.pi : ℂ).im| < sigma2 q prof; simp [sigma2_pos hq prof]
    have hFπ := (FMap_symmetries q prof.D₀ a 0).2.2.2
    calc TMap q prof a (Real.pi : ℂ) = TMap q prof a (FMap q prof.D₀ a (Real.pi : ℂ)) := by rw [hFπ]
      _ = (Real.pi : ℂ) := hT_left (Real.pi : ℂ) hπU
  · intro u
    rw [(hT_real_deriv u).deriv, (hT_real_deriv2 u).deriv]
    obtain ⟨_, hge, hle⟩ := fDensity_real_bounds hq prof ha (TMapReal q prof a u)
    have heps : 0 < prof.eps := prof.hslack
    have hf_pos : 0 < (fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re := lt_of_lt_of_le heps hge
    have hf_lt2 : (fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re < 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) hf_pos]; linarith
    · exact one_div_le_one_div_of_le heps hge
    · rw [abs_div, abs_neg, abs_of_pos (pow_pos hf_pos 3)]
      have hM : |(fDensityDeriv q prof.D₀ a (TMapReal q prof a u : ℂ)).re| ≤ M1 q prof := by
        calc |(fDensityDeriv q prof.D₀ a (TMapReal q prof a u : ℂ)).re|
            ≤ ‖fDensityDeriv q prof.D₀ a (TMapReal q prof a u : ℂ)‖ := Complex.abs_re_le_norm _
          _ ≤ M1 q prof := norm_fDensityDeriv_le_M1 hq prof ha (by
              change |(TMapReal q prof a u : ℂ).im| ≤ sigma1 q; simp [(sigma1_pos hq).le])
      have hpow : prof.eps ^ 3 ≤ ((fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re) ^ 3 :=
        pow_le_pow_left₀ heps.le hge 3
      calc |(fDensityDeriv q prof.D₀ a (TMapReal q prof a u : ℂ)).re| /
            ((fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re) ^ 3
          ≤ M1 q prof / ((fDensity q prof.D₀ a (TMapReal q prof a u : ℂ)).re) ^ 3 := by gcongr
        _ ≤ M1 q prof / prof.eps ^ 3 := div_le_div_of_nonneg_left (M1_nonneg hq prof)
            (pow_pos heps 3) hpow

/-- **Proposition 1(2), biholomorphy onto the full image.** The inverse is holomorphic
on the entire image of the open strip, which is open and contains the central strip. -/
theorem proposition_T_biholomorphic {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) :
    let U := openStrip (sigma2 q prof)
    let F := FMap q prof.D₀ a
    let T := TMap q prof a
    IsOpen (F '' U) ∧ DifferentiableOn ℂ F U ∧ DifferentiableOn ℂ T (F '' U) ∧
      Set.MapsTo T (F '' U) U ∧ Set.InvOn T F U (F '' U) ∧
      closedStrip (rhoStrip q prof) ⊆ F '' U := by
  intro U F T
  obtain ⟨hpart1, ⟨hinj, himg⟩, _⟩ := proposition_T_strip hq prof ha
  refine ⟨isOpen_iff_mem_nhds.mpr (fun _ hu => (TMap_on_image hq prof ha hinj hu).1),
    ?_, ?_, (fun _ hu => Function.invFunOn_mem hu), ⟨?_, ?_⟩, himg⟩
  · refine hpart1.2.1.mono fun z hz => ?_
    change |z.im| < 2 * sigma1 q
    have hbound : sigma2 q prof ≤ 2 * sigma1 q :=
      le_trans (sigma2_le_sigma1 q prof) (by linarith [sigma1_pos hq])
    exact lt_of_lt_of_le (show |z.im| < sigma2 q prof from hz) hbound
  · exact fun _ hu =>
      (TMap_on_image hq prof ha hinj hu).2.differentiableAt.differentiableWithinAt
  · intro z hz
    exact hinj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  · exact fun _ hu => Function.invFunOn_eq hu

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
