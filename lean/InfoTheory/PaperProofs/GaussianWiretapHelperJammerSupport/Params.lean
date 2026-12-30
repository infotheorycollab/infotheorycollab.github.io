import Mathlib
import InfoTheory.PaperProofs.GaussianHelperDegradedLine

/-!
# Canonical Parameters and Elementary Analytic Inequalities

Shared definitions and self-contained real-analysis inequalities for the
Gaussian wiretap channel with an independent helping jammer near degradation:

* Canonical derived parameters `C`, `S`, `V`, `w`, `D`, `c`, `L_rate`.
* Elementary inequalities: `exp_le_one_add_add_sq`, `log_one_add_le_pow_div`,
  `log_one_add_three_le`, `log_one_add_cubic_remainder`, `f_a_cubic_remainder`.
* Pure Lean proof of the outward-rounded numerical inequalities in Proposition 1(2):
  `(1/2) ln (16/5) > 0.5815 > 0.3466 > (1/2) ln 2`.
-/

noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer

/-- Gaussian capacity function in nats, `C(x) = (1/2) ln(1 + x)`. -/
def C (x : ℝ) : ℝ := (1 / 2) * Real.log (1 + x)

/-- Total power budget `S = P + Q`. -/
def S_param (P Q : ℝ) : ℝ := P + Q

/-- Harmonic-like power parameter `V = P Q / (P + Q)`. -/
def V_param (P Q : ℝ) : ℝ := P * Q / (P + Q)

/-- Helper power share `w = Q / (P + Q)`. -/
def w_param (P Q : ℝ) : ℝ := Q / (P + Q)

/-- Reverse-degraded noise gap `D = 1 - τ²`. -/
def D_param (τ : ℝ) : ℝ := 1 - τ ^ 2

/-- Mismatch coefficient `c = τ² / (1 - τ²)`. -/
def c_param (τ : ℝ) : ℝ := τ ^ 2 / (1 - τ ^ 2)

/-- Degraded-side lower-bound rate `L(d) = C(P + (1 + d)² Q) - C((P + Q) / τ²)`. -/
def L_rate (P Q τ d : ℝ) : ℝ :=
  C (P + (1 + d) ^ 2 * Q) - C ((P + Q) / τ ^ 2)

lemma C_eq_degradedLine (x : ℝ) :
    C x = InfoTheory.PaperProofs.GaussianHelperDegradedLine.C x := rfl

lemma C_zero : C 0 = 0 := by simp [C]

lemma C_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ C x := by
  unfold C
  have : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  linarith

lemma C_pos {x : ℝ} (hx : 0 < x) : 0 < C x := by
  unfold C
  have : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  linarith

lemma C_lt_C {x y : ℝ} (hx : -1 < x) (hxy : x < y) : C x < C y := by
  unfold C
  have h1 : 0 < 1 + x := by linarith
  have h2 : 1 + x < 1 + y := by linarith
  linarith [Real.log_lt_log h1 h2]

lemma C_le_C {x y : ℝ} (hx : -1 < x) (hxy : x ≤ y) : C x ≤ C y := by
  unfold C
  have h1 : 0 < 1 + x := by linarith
  have h2 : 1 + x ≤ 1 + y := by linarith
  linarith [Real.log_le_log h1 h2]

lemma C_le_half_mul {x : ℝ} (hx : -1 < x) : C x ≤ x / 2 := by
  unfold C
  have h : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    linarith
  linarith

lemma hasDerivAt_C {x : ℝ} (hx : 1 + x ≠ 0) :
    HasDerivAt C (1 / (2 * (1 + x))) x := by
  unfold C
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    simpa using h1.log hx
  have h3 := h2.const_mul (1 / 2 : ℝ)
  convert h3 using 1
  field_simp [hx]

lemma S_pos {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) : 0 < S_param P Q := by
  unfold S_param; linarith

lemma V_pos {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) : 0 < V_param P Q := by
  unfold V_param; positivity

lemma w_pos {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) : 0 < w_param P Q := by
  unfold w_param; positivity

lemma w_lt_one {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) : w_param P Q < 1 := by
  unfold w_param
  rw [div_lt_one (by linarith)]
  linarith

lemma one_sub_w {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    1 - w_param P Q = P / (P + Q) := by
  unfold w_param
  have hS : P + Q ≠ 0 := by linarith
  field_simp
  ring

lemma D_pos {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) : 0 < D_param τ := by
  unfold D_param
  nlinarith

lemma c_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) : 0 ≤ c_param τ := by
  unfold c_param
  exact div_nonneg (sq_nonneg τ) (D_pos hτ0 hτ1).le

lemma one_add_c {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    1 + c_param τ = 1 / D_param τ := by
  unfold c_param D_param
  have hD : 1 - τ ^ 2 ≠ 0 := (D_pos hτ0 hτ1).ne'
  field_simp
  ring

/-! ### Elementary Analytic Inequalities -/

/-- For `|x| ≤ 1`, `exp x ≤ 1 + x + x^2`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound (x := x) hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb
  have hle := (abs_le.mp hb).2
  have habs3 : |x| ^ 3 ≤ x ^ 2 := by
    have h1 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
    rw [h1, sq_abs]
    nlinarith [sq_nonneg x]
  -- (1/2) x^2 + |x|^3 * 4 / (6 * 3) = (1/2) x^2 + (2/9) |x|^3 ≤ (1/2 + 2/9) x^2 < x^2
  nlinarith [sq_nonneg x]

/-- For `x ≥ 0` and `s ∈ (0, 1]`, `ln(1 + x) ≤ x^s / s`. -/
lemma log_one_add_le_pow_div {x s : ℝ} (hx : 0 ≤ x) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Real.log (1 + x) ≤ x ^ s / s := by
  have h1 : (1 + x) ^ s ≤ 1 + x ^ s := by
    by_cases hx0 : x = 0
    · subst hx0; simp [Real.zero_rpow hs0.ne']
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      -- Use concavity / subadditivity: (1+x)^s ≤ 1 + x^s for s ∈ (0, 1], x > 0
      -- Since 1/(1+x) ∈ (0,1) and x/(1+x) ∈ (0,1), t^s ≥ t for t ∈ [0,1]
      have hsum : 0 < 1 + x := by linarith
      have ht1 : (1 / (1 + x)) ≤ (1 / (1 + x)) ^ s := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / (1 + x))
          (by rw [div_le_one hsum]; linarith) hs1
      have ht2 : (x / (1 + x)) ≤ (x / (1 + x)) ^ s := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < x / (1 + x))
          (by rw [div_le_one hsum]; linarith) hs1
      rw [Real.div_rpow zero_le_one hsum.le, Real.one_rpow] at ht1
      rw [Real.div_rpow hx hsum.le] at ht2
      have hadd : 1 / (1 + x) + x / (1 + x) ≤ 1 / (1 + x) ^ s + x ^ s / (1 + x) ^ s := by linarith
      have hlhs : 1 / (1 + x) + x / (1 + x) = 1 := by field_simp
      rw [hlhs, ← add_div, one_le_div (Real.rpow_pos_of_pos hsum s)] at hadd
      exact hadd
  have hlog : Real.log ((1 + x) ^ s) ≤ x ^ s := by
    have hpos : 0 < (1 + x) ^ s := Real.rpow_pos_of_pos (by linarith) s
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  rw [Real.log_rpow (by linarith : 0 < 1 + x)] at hlog
  exact (le_div_iff₀ hs0).mpr (by linarith)

/-- For `a, b, c ≥ 0` and `s ∈ (0, 1]`, `ln(1 + a + b + c) ≤ (a^s + b^s + c^s) / s`. -/
lemma log_one_add_three_le {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Real.log (1 + a + b + c) ≤ (a ^ s + b ^ s + c ^ s) / s := by
  have hsub : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ s ≤ u ^ s + v ^ s := by
    intro u v hu hv
    by_cases huv : u + v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      subst hu0; subst hv0; simp [Real.zero_rpow hs0.ne']
    · have hp : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
      have h1 : u / (u + v) ≤ (u / (u + v)) ^ s := by
        by_cases hu0 : u = 0
        · subst hu0; simp [Real.zero_rpow hs0.ne']
        · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < u / (u + v))
            (by rw [div_le_one hp]; linarith) hs1
      have h2 : v / (u + v) ≤ (v / (u + v)) ^ s := by
        by_cases hv0 : v = 0
        · subst hv0; simp [Real.zero_rpow hs0.ne']
        · have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
          simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < v / (u + v))
            (by rw [div_le_one hp]; linarith) hs1
      rw [Real.div_rpow hu hp.le] at h1
      rw [Real.div_rpow hv hp.le] at h2
      have hadd : u / (u + v) + v / (u + v) ≤ u ^ s / (u + v) ^ s + v ^ s / (u + v) ^ s := by linarith
      have hlhs : u / (u + v) + v / (u + v) = 1 := by field_simp
      rw [hlhs, ← add_div, one_le_div (Real.rpow_pos_of_pos hp s)] at hadd
      exact hadd
  have h1 : Real.log (1 + (a + b + c)) ≤ (a + b + c) ^ s / s :=
    log_one_add_le_pow_div (by linarith) hs0 hs1
  have h2 : (a + b + c) ^ s ≤ (a + b) ^ s + c ^ s := hsub (a + b) c (by linarith) hc
  have h3 : (a + b) ^ s ≤ a ^ s + b ^ s := hsub a b ha hb
  have h4 : (a + b + c) ^ s / s ≤ (a ^ s + b ^ s + c ^ s) / s :=
    div_le_div_of_nonneg_right (by linarith) hs0.le
  rw [show 1 + a + b + c = 1 + (a + b + c) by ring]
  linarith

/-- Cubic Taylor remainder for `ln(1 + x)` on `|x| ≤ 1/4`:
`|ln(1 + x) - (x - x^2 / 2)| ≤ (8 / 3) * |x|^3`. -/
lemma abs_log_one_add_sub_quad_le {x : ℝ} (hx : |x| ≤ 1 / 4) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ (8 / 3) * |x| ^ 3 := by
  have hx1 : -(1 / 4 : ℝ) ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ 1 / 4 := (abs_le.mp hx).2
  -- Define g(t) = ln(1+t) - (t - t^2/2); g(0) = 0, g'(t) = t^2 / (1+t)
  -- For |t| ≤ 1/4, 1+t ≥ 3/4, so |g'(t)| ≤ (4/3) t^2, hence |g(x)| ≤ (4/9) |x|^3 ≤ (8/3) |x|^3.
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : -(1 / 4 : ℝ) ≤ t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hpos : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log hpos.ne'
    have hd2 : HasDerivAt (fun s => s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        simp
      exact (hasDerivAt_id t).sub hsq
    convert hd1.sub hd2 using 1
    field_simp [hpos.ne']
    ring
  -- Bound g(x) by integrating or MVT on g(t) ± (4/9) t^3
  by_cases hx0 : 0 ≤ x
  · -- On [0, x], 0 ≤ g'(t) ≤ (4/3) t^2, so 0 ≤ g(x) ≤ (4/9) x^3
    have hlow : 0 ≤ g x := by
      have hmono : MonotoneOn g (Set.Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact fun t ht => (hderiv t (by rwa [Set.uIcc_of_le hx0])).continuousAt.continuousWithinAt
        · exact fun t ht => (hderiv t (by rw [Set.uIcc_of_le hx0]; exact interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hd := hderiv t (by rw [Set.uIcc_of_le hx0]; exact Set.Ioo_subset_Icc_self ht)
          rw [hd.deriv]
          have : 0 < 1 + t := by linarith [ht.1]
          positivity
      have h0 : g 0 = 0 := by simp [g]
      rw [← h0]
      exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hup : g x ≤ (4 / 9) * x ^ 3 := by
      let h : ℝ → ℝ := fun t => (4 / 9) * t ^ 3 - g t
      have hmono : MonotoneOn h (Set.Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · intro t ht
          have hg := (hderiv t (by rwa [Set.uIcc_of_le hx0])).continuousAt
          exact ((Continuous.continuousAt (by fun_prop)).sub hg).continuousWithinAt
        · intro t ht
          have hg := (hderiv t (by rw [Set.uIcc_of_le hx0]; exact interior_subset ht)).differentiableAt
          exact (((hasDerivAt_pow 3 t).const_mul (4/9 : ℝ)).differentiableAt.sub hg).differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hg := hderiv t (by rw [Set.uIcc_of_le hx0]; exact Set.Ioo_subset_Icc_self ht)
          have hdh : HasDerivAt h ((4 / 3) * t ^ 2 - t ^ 2 / (1 + t)) t := by
            have hp : HasDerivAt (fun s : ℝ => (4 / 9) * s ^ 3) ((4 / 3) * t ^ 2) t := by
              convert (hasDerivAt_pow 3 t).const_mul (4 / 9 : ℝ) using 1; ring
            exact hp.sub hg
          rw [hdh.deriv]
          have hpos : 0 < 1 + t := by linarith [ht.1]
          have hge : (3 / 4 : ℝ) ≤ 1 + t := by linarith [ht.1]
          have : t ^ 2 / (1 + t) ≤ (4 / 3) * t ^ 2 := by
            rw [div_le_iff₀ hpos]
            nlinarith [sq_nonneg t]
          linarith
      have h0 : h 0 = 0 := by simp [h, g]
      have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
      dsimp only [h] at this
      linarith
    rw [abs_of_nonneg hlow, abs_of_nonneg hx0]
    nlinarith [pow_nonneg hx0 3]
  · -- x < 0: on [x, 0], 0 ≤ g'(t) ≤ (4/3) t^2, so (4/9) x^3 ≤ g(x) ≤ 0
    have hxn : x ≤ 0 := le_of_not_ge hx0
    have hup : g x ≤ 0 := by
      have hmono : MonotoneOn g (Set.Icc x 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        · exact fun t ht => (hderiv t (by rwa [Set.uIcc_of_ge hxn])).continuousAt.continuousWithinAt
        · exact fun t ht => (hderiv t (by rw [Set.uIcc_of_ge hxn]; exact interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hd := hderiv t (by rw [Set.uIcc_of_ge hxn]; exact Set.Ioo_subset_Icc_self ht)
          rw [hd.deriv]
          have : 0 < 1 + t := by linarith [ht.1]
          positivity
      have h0 : g 0 = 0 := by simp [g]
      rw [← h0]
      exact hmono ⟨le_rfl, hxn⟩ ⟨hxn, le_rfl⟩ hxn
    have hlow : (4 / 9) * x ^ 3 ≤ g x := by
      let h : ℝ → ℝ := fun t => (4 / 9) * t ^ 3 - g t
      have hmono : MonotoneOn h (Set.Icc x 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        · intro t ht
          have hg := (hderiv t (by rwa [Set.uIcc_of_ge hxn])).continuousAt
          exact ((Continuous.continuousAt (by fun_prop)).sub hg).continuousWithinAt
        · intro t ht
          have hg := (hderiv t (by rw [Set.uIcc_of_ge hxn]; exact interior_subset ht)).differentiableAt
          exact (((hasDerivAt_pow 3 t).const_mul (4/9 : ℝ)).differentiableAt.sub hg).differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hg := hderiv t (by rw [Set.uIcc_of_ge hxn]; exact Set.Ioo_subset_Icc_self ht)
          have hdh : HasDerivAt h ((4 / 3) * t ^ 2 - t ^ 2 / (1 + t)) t := by
            have hp : HasDerivAt (fun s : ℝ => (4 / 9) * s ^ 3) ((4 / 3) * t ^ 2) t := by
              convert (hasDerivAt_pow 3 t).const_mul (4 / 9 : ℝ) using 1; ring
            exact hp.sub hg
          rw [hdh.deriv]
          have hpos : 0 < 1 + t := by linarith [ht.1]
          have hge : (3 / 4 : ℝ) ≤ 1 + t := by linarith [ht.1]
          have : t ^ 2 / (1 + t) ≤ (4 / 3) * t ^ 2 := by
            rw [div_le_iff₀ hpos]
            nlinarith [sq_nonneg t]
          linarith
      have h0 : h 0 = 0 := by simp [h, g]
      have := hmono ⟨le_rfl, hxn⟩ ⟨hxn, le_rfl⟩ hxn
      dsimp only [h] at this
      linarith
    rw [abs_of_nonpos hup, abs_of_nonpos hxn]
    have hpow : (-x) ^ 3 = -x ^ 3 := by ring
    rw [hpow]
    nlinarith [pow_nonneg (neg_nonneg.mpr hxn) 3]

/-- Uniform cubic remainder for `f_a(x) = ln(1 + (1-a)x) - ln(1+x)` on `|x| ≤ 1/4`, `a ∈ [0,1]`:
`|f_a(x) - (-a x + a(2-a)/2 * x^2)| ≤ (16 / 3) * |x|^3`. -/
lemma f_a_cubic_remainder {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : |x| ≤ 1 / 4) :
    |(Real.log (1 + (1 - a) * x) - Real.log (1 + x)) -
      (-a * x + a * (2 - a) / 2 * x ^ 2)| ≤ (16 / 3) * |x| ^ 3 := by
  have h1a0 : 0 ≤ 1 - a := by linarith
  have h1a1 : 1 - a ≤ 1 := by linarith
  have hx' : |(1 - a) * x| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg h1a0]
    nlinarith [abs_nonneg x]
  have hA := abs_log_one_add_sub_quad_le hx'
  have hB := abs_log_one_add_sub_quad_le hx
  have hpow : |(1 - a) * x| ^ 3 ≤ |x| ^ 3 := by
    rw [abs_mul, abs_of_nonneg h1a0, mul_pow]
    have hle1 : (1 - a) ^ 3 ≤ 1 := pow_le_one₀ h1a0 h1a1
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  have hid : (Real.log (1 + (1 - a) * x) - Real.log (1 + x)) -
      (-a * x + a * (2 - a) / 2 * x ^ 2) =
      (Real.log (1 + (1 - a) * x) - ((1 - a) * x - ((1 - a) * x) ^ 2 / 2)) -
      (Real.log (1 + x) - (x - x ^ 2 / 2)) := by ring
  rw [hid]
  calc
    |(Real.log (1 + (1 - a) * x) - ((1 - a) * x - ((1 - a) * x) ^ 2 / 2)) -
        (Real.log (1 + x) - (x - x ^ 2 / 2))|
      ≤ |Real.log (1 + (1 - a) * x) - ((1 - a) * x - ((1 - a) * x) ^ 2 / 2)| +
        |Real.log (1 + x) - (x - x ^ 2 / 2)| := abs_sub _ _
    _ ≤ (8 / 3) * |(1 - a) * x| ^ 3 + (8 / 3) * |x| ^ 3 := by linarith
    _ ≤ (16 / 3) * |x| ^ 3 := by linarith

/-! ### Certified Numerical Inequalities for Proposition 1(2) -/

/-- Pure Lean proof of `(1/2) ln(16/5) > 0.5815`. -/
lemma half_log_16_5_gt : (0.5815 : ℝ) < (1 / 2) * Real.log (16 / 5) := by
  -- Equivalent to exp(1.163) < 16/5 = 3.2.
  -- Since exp(1.163) = exp(0.5815)^2, we bound exp(0.5815) using exp_bound with n = 7.
  have hlt : Real.exp 1.163 < 16 / 5 := by
    have hhalf : Real.exp 0.5815 < 1.78885 := by
      have hb := Real.exp_bound (x := (0.5815 : ℝ)) (by norm_num) (n := 7) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have hle := (abs_le.mp hb).2
      norm_num at hle ⊢
      linarith
    have hsq : Real.exp 1.163 = Real.exp 0.5815 * Real.exp 0.5815 := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    have hpos : 0 < Real.exp 0.5815 := Real.exp_pos _
    nlinarith
  have hlog := Real.log_lt_log (Real.exp_pos 1.163) hlt
  rw [Real.log_exp] at hlog
  linarith

/-- Pure Lean proof of `(1/2) ln 2 < 0.3466`. -/
lemma half_log_2_lt : (1 / 2) * Real.log 2 < (0.3466 : ℝ) := by
  -- Equivalent to 2 < exp(0.6932), proved via exp_bound at x = 0.6932, n = 7.
  have hgt : (2 : ℝ) < Real.exp 0.6932 := by
    have hb := Real.exp_bound (x := (0.6932 : ℝ)) (by norm_num) (n := 7) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    have hge := (abs_le.mp hb).1
    norm_num at hge ⊢
    linarith
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hgt
  rw [Real.log_exp] at hlog
  linarith

/-! ### Binary Entropy Function -/

/-- Binary entropy in nats `h₂(p) = -p ln p - (1 - p) ln(1 - p)` on `(0, 1)`, `0` outside. -/
def binaryEntropy (p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then -p * Real.log p - (1 - p) * Real.log (1 - p) else 0

lemma binaryEntropy_nonneg (p : ℝ) : 0 ≤ binaryEntropy p := by
  unfold binaryEntropy
  split_ifs with h
  · have h1 : Real.log p ≤ 0 := Real.log_nonpos h.1.le h.2.le
    have h2 : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    nlinarith
  · exact le_rfl

/-- Elementary upper bound `h₂(p) ≤ p * (1 - ln p)` for `p ∈ (0, 1/2]`. -/
lemma binaryEntropy_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    binaryEntropy p ≤ p * (1 - Real.log p) := by
  unfold binaryEntropy
  have hp_lt1 : p < 1 := by linarith
  simp only [hp0, hp_lt1, and_self, ↓reduceIte]
  have h1mp : 0 < 1 - p := by linarith
  have hlog : -Real.log (1 - p) ≤ p / (1 - p) := by
    rw [← Real.log_inv]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp)
    have hsub : (1 - p)⁻¹ - 1 = p / (1 - p) := by field_simp [h1mp.ne']; ring
    linarith
  have hmul : (1 - p) * (-Real.log (1 - p)) ≤ p := by
    have := mul_le_mul_of_nonneg_left hlog h1mp.le
    rwa [mul_div_cancel₀ _ h1mp.ne'] at this
  linarith

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer
