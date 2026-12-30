import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.Lin

/-!
# Truncated standard Gaussians on `(a,b)`: explicit moments and the function `H_max`
-/

open MeasureTheory Filter Real intervalIntegral
open scoped Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov
namespace TG

/-- Unnormalized Gaussian weight. -/
noncomputable def w (x : ℝ) : ℝ := exp (-(x ^ 2) / 2)

lemma w_pos (x : ℝ) : 0 < w x := exp_pos _
@[fun_prop] lemma continuous_w : Continuous w := by unfold w; fun_prop
lemma w_neg (x : ℝ) : w (-x) = w x := by simp [w]
lemma w_le_one (x : ℝ) : w x ≤ 1 := by unfold w; exact exp_le_one_iff.2 (by nlinarith [sq_nonneg x])

lemma hasDerivAt_w (x : ℝ) : HasDerivAt w (-x * w x) x := by
  have h : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
    refine HasDerivAt.congr_deriv ((hasDerivAt_pow 2 x).neg.div_const 2) ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  refine HasDerivAt.congr_deriv h.exp ?_
  unfold w; ring

/-- Mass, mean and variance of the standard Gaussian weight on `(a,b)` in closed form. -/
noncomputable def Z (a b : ℝ) : ℝ := ∫ x in a..b, w x
noncomputable def mu (a b : ℝ) : ℝ := (w a - w b) / Z a b
noncomputable def va (a b : ℝ) : ℝ := 1 + (a * w a - b * w b) / Z a b - mu a b ^ 2

lemma Z_pos {a b : ℝ} (h : a < b) : 0 < Z a b :=
  intervalIntegral_pos_of_pos (continuous_w.intervalIntegrable _ _) w_pos h

lemma int_w1 (a b : ℝ) : ∫ x in a..b, x * w x = w a - w b := by
  have h := integral_eq_sub_of_hasDerivAt (f := fun x => -w x) (f' := fun x => x * w x) (a := a) (b := b)
    (fun x _ => HasDerivAt.congr_deriv (hasDerivAt_w x).neg (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h]; ring

lemma int_w2 (a b : ℝ) : ∫ x in a..b, x ^ 2 * w x = Z a b + a * w a - b * w b := by
  have h := integral_eq_sub_of_hasDerivAt (f := fun x => -(x * w x))
    (f' := fun x => x ^ 2 * w x - w x) (a := a) (b := b)
    (fun x _ => HasDerivAt.congr_deriv ((hasDerivAt_id x).mul (hasDerivAt_w x)).neg (by simp; ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [ilin2 (F := fun x => x ^ 2 * w x - w x) (f := fun x => x ^ 2 * w x) (g := w) (a := 1) (b := -1)
    (by fun_prop) (by fun_prop) fun x => by ring] at h
  unfold Z; linarith

lemma int_w3 (a b : ℝ) :
    ∫ x in a..b, x ^ 3 * w x = 2 * (w a - w b) + a ^ 2 * w a - b ^ 2 * w b := by
  have h := integral_eq_sub_of_hasDerivAt (f := fun x => -(x ^ 2 * w x))
    (f' := fun x => x ^ 3 * w x - 2 * (x * w x)) (a := a) (b := b)
    (fun x _ => HasDerivAt.congr_deriv ((hasDerivAt_pow 2 x).mul (hasDerivAt_w x)).neg
      (by simp; ring)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [ilin2 (F := fun x => x ^ 3 * w x - 2 * (x * w x)) (f := fun x => x ^ 3 * w x)
    (g := fun x => x * w x) (a := 1) (b := -2) (by fun_prop) (by fun_prop) fun x => by ring,
    int_w1] at h
  linarith

/-- The variance as a centred second moment. -/
lemma va_eq {a b : ℝ} (h : a < b) (m : ℝ) :
    ∫ x in a..b, (x - m) ^ 2 * w x = Z a b * (va a b + (mu a b - m) ^ 2) := by
  have hZ := (Z_pos h).ne'
  rw [ilin3 (F := fun x => (x - m) ^ 2 * w x) (f := fun x => x ^ 2 * w x) (g := fun x => x * w x)
    (h := w) (a := 1) (b := -2 * m) (c := m ^ 2) (by fun_prop) (by fun_prop) (by fun_prop)
    fun x => by ring, int_w1, int_w2]
  change _ + m ^ 2 * Z a b = _
  unfold va mu
  field_simp
  ring

lemma mu_eq {a b : ℝ} (h : a < b) (m : ℝ) :
    ∫ x in a..b, (x - m) * w x = Z a b * (mu a b - m) := by
  have hZ := (Z_pos h).ne'
  rw [ilin2 (F := fun x => (x - m) * w x) (f := fun x => x * w x) (g := w) (a := 1) (b := -m)
    (by fun_prop) (by fun_prop) fun x => by ring, int_w1]
  change _ + -m * Z a b = _
  unfold mu; field_simp; ring

lemma va_pos {a b : ℝ} (h : a < b) : 0 < va a b := by
  have h1 := va_eq h (mu a b)
  have hZ := Z_pos h
  have h2 : 0 < ∫ x in a..b, (x - mu a b) ^ 2 * w x := by
    refine intervalIntegral.integral_pos h ?_ ?_ ?_
    · exact (((continuous_id.sub continuous_const).pow 2).mul continuous_w).continuousOn
    · intro x _; exact mul_nonneg (sq_nonneg _) (w_pos x).le
    · rcases eq_or_ne a (mu a b) with h' | h'
      · refine ⟨b, ⟨h.le, le_rfl⟩, mul_pos (pow_pos ?_ 2) (w_pos b)⟩
        rw [← h']; linarith
      · refine ⟨a, ⟨le_rfl, h.le⟩, mul_pos ?_ (w_pos a)⟩
        exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 h')))
  rw [h1] at h2
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h2
  exact (mul_pos_iff_of_pos_left hZ).1 h2

lemma mu_mem {a b : ℝ} (h : a < b) : a < mu a b ∧ mu a b < b := by
  have hZ := Z_pos h
  constructor
  · have h1 := mu_eq h a
    have h2 : 0 < ∫ x in a..b, (x - a) * w x :=
      intervalIntegral_pos_of_pos_on
        (((continuous_id.sub continuous_const).mul continuous_w).intervalIntegrable _ _)
        (fun x hx => mul_pos (sub_pos.2 hx.1) (w_pos x)) h
    rw [h1] at h2; linarith [(mul_pos_iff_of_pos_left hZ).1 h2]
  · have h1 := mu_eq h b
    have h2 : 0 < ∫ x in a..b, (b - x) * w x :=
      intervalIntegral_pos_of_pos_on
        (((continuous_const.sub continuous_id).mul continuous_w).intervalIntegrable _ _)
        (fun x hx => mul_pos (sub_pos.2 hx.2) (w_pos x)) h
    have h3 : ∫ x in a..b, (b - x) * w x = -∫ x in a..b, (x - b) * w x := by
      rw [← intervalIntegral.integral_neg]; congr 1; funext x; ring
    rw [h3, h1] at h2
    have : 0 < Z a b * (b - mu a b) := by linarith
    linarith [(mul_pos_iff_of_pos_left hZ).1 this]

/-- `1 - v = (μ-a) p(a) + (b-μ) p(b)`. -/
lemma one_sub_va {a b : ℝ} (h : a < b) :
    1 - va a b = (mu a b - a) * (w a / Z a b) + (b - mu a b) * (w b / Z a b) := by
  have hZ := (Z_pos h).ne'
  unfold va mu; field_simp; ring

lemma va_lt_one {a b : ℝ} (h : a < b) : va a b < 1 := by
  have h1 := one_sub_va h
  obtain ⟨h2, h3⟩ := mu_mem h
  have hZ := Z_pos h
  have := mul_pos (sub_pos.2 h2) (div_pos (w_pos a) hZ)
  have := mul_pos (sub_pos.2 h3) (div_pos (w_pos b) hZ)
  linarith

lemma edge_bound {a b : ℝ} (h : a < b) : va a b + (mu a b - a) * mu a b < 1 := by
  have hZ := Z_pos h
  have e : va a b + (mu a b - a) * mu a b = 1 - (b - a) * (w b / Z a b) := by
    unfold va mu; field_simp; ring
  have := mul_pos (sub_pos.2 h) (div_pos (w_pos b) hZ)
  linarith

lemma mu_le {a b : ℝ} (h : a < b) : mu a b ≤ max a 0 + 1 := by
  by_contra hcon
  push_neg at hcon
  have h1 := edge_bound h
  have h2 := va_pos h
  have h3 : 1 < mu a b - a := by linarith [le_max_left a 0]
  have h4 : 1 < mu a b := by linarith [le_max_right a 0]
  nlinarith

/-! ### Reflection -/

lemma Z_neg (a b : ℝ) : Z (-b) (-a) = Z a b := by
  unfold Z
  rw [← intervalIntegral.integral_comp_neg]
  simp only [w_neg]

lemma mu_neg (a b : ℝ) : mu (-b) (-a) = -mu a b := by
  unfold mu; rw [Z_neg, w_neg, w_neg]; ring

lemma va_neg (a b : ℝ) : va (-b) (-a) = va a b := by
  unfold va; rw [Z_neg, w_neg, w_neg, mu_neg]; ring

lemma le_mu {a b : ℝ} (h : a < b) : min b 0 - 1 ≤ mu a b := by
  have h1 := mu_le (neg_lt_neg h)
  rw [mu_neg] at h1
  have h2 : max (-b) 0 = -min b 0 := by
    rcases le_total b 0 with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]
    · rw [max_eq_right (by linarith), min_eq_right h]; simp
  rw [h2] at h1; linarith

/-! ### Derivatives -/

lemma hasDerivAt_Z (a b : ℝ) : HasDerivAt (fun b => Z a b) (w b) b :=
  (continuous_w.integral_hasStrictDerivAt a b).hasDerivAt

lemma hasDerivAt_mu {a b : ℝ} (h : a < b) :
    HasDerivAt (fun b => mu a b) (w b / Z a b * (b - mu a b)) b := by
  have hZ := (Z_pos h).ne'
  refine HasDerivAt.congr_deriv (((hasDerivAt_w b).const_sub (w a)).div (hasDerivAt_Z a b) hZ) ?_
  unfold mu; field_simp

lemma hasDerivAt_va {a b : ℝ} (h : a < b) :
    HasDerivAt (fun b => va a b) (w b / Z a b * ((b - mu a b) ^ 2 - va a b)) b := by
  have hZ := (Z_pos h).ne'
  have h1 := (((hasDerivAt_id b).mul (hasDerivAt_w b)).const_sub (a * w a)).div
    (hasDerivAt_Z a b) hZ
  have h2 := (h1.const_add 1).sub ((hasDerivAt_mu h).pow 2)
  refine HasDerivAt.congr_deriv h2 ?_
  simp only [id, Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  unfold va mu; field_simp; ring

/-- The functional `h - (1/2+γ) Var` of the truncated Gaussian. -/
noncomputable def F (γ a b : ℝ) : ℝ := log (Z a b) + mu a b ^ 2 / 2 - γ * va a b

lemma F_neg (γ a b : ℝ) : F γ (-b) (-a) = F γ a b := by
  unfold F; rw [Z_neg, mu_neg, va_neg]; ring

lemma hasDerivAt_F (γ : ℝ) {a b : ℝ} (h : a < b) :
    HasDerivAt (fun b => F γ a b) (w b / Z a b * (1 + mu a b * (b - mu a b)
      - γ * ((b - mu a b) ^ 2 - va a b))) b := by
  have hZ := (Z_pos h).ne'
  have := (((hasDerivAt_Z a b).log hZ).add (((hasDerivAt_mu h).pow 2).div_const 2)).sub
    ((hasDerivAt_va h).const_mul γ)
  refine HasDerivAt.congr_deriv this ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

/-! ### The skewness inequality -/

/-- One-crossing form of Chebyshev's association inequality on `[0,ℓ]`. -/
lemma assoc_ineq {ℓ : ℝ} (hℓ : 0 < ℓ) {T P : ℝ → ℝ} (hT : Continuous T) (hP : Continuous P)
    (hP0 : ∀ r, 0 < P r) (hTm : StrictMonoOn T (Set.Icc 0 ℓ)) :
    (∫ r in (0 : ℝ)..ℓ, r ^ 2 * P r) * (∫ r in (0 : ℝ)..ℓ, T r * P r)
      < (∫ r in (0 : ℝ)..ℓ, P r) * ∫ r in (0 : ℝ)..ℓ, r ^ 2 * (T r * P r) := by
  set I := ∫ r in (0 : ℝ)..ℓ, P r with hI
  set J := ∫ r in (0 : ℝ)..ℓ, T r * P r with hJ
  have hIpos : 0 < I := intervalIntegral_pos_of_pos (hP.intervalIntegrable _ _) hP0 hℓ
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 ℓ :=
    fun hf => hf.intervalIntegrable _ _
  have hlo : T 0 ≤ J / I := by
    rw [le_div_iff₀ hIpos, hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hℓ.le (ii (continuous_const.mul hP)) (ii (hT.mul hP)) ?_
    intro r hr
    exact mul_le_mul_of_nonneg_right (hTm.monotoneOn ⟨le_rfl, hℓ.le⟩ hr hr.1) (hP0 r).le
  have hhi : J / I ≤ T ℓ := by
    rw [div_le_iff₀ hIpos, hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hℓ.le (ii (hT.mul hP)) (ii (continuous_const.mul hP)) ?_
    intro r hr
    exact mul_le_mul_of_nonneg_right (hTm.monotoneOn hr ⟨hℓ.le, le_rfl⟩ hr.2) (hP0 r).le
  obtain ⟨τ, hτ, hTτ⟩ := intermediate_value_Icc hℓ.le hT.continuousOn ⟨hlo, hhi⟩
  have hcont : Continuous fun r => (r ^ 2 - τ ^ 2) * ((T r - T τ) * P r) := by fun_prop
  have hsign : ∀ r ∈ Set.Icc 0 ℓ, r ≠ τ → 0 < (r ^ 2 - τ ^ 2) * ((T r - T τ) * P r) := by
    intro r hr hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hTm hr hτ h
      have h2 : r ^ 2 < τ ^ 2 := by nlinarith [hr.1]
      have := mul_pos (mul_pos (sub_pos.2 h2) (sub_pos.2 h1)) (hP0 r)
      nlinarith
    · have h1 := hTm hτ hr h
      have h2 : τ ^ 2 < r ^ 2 := by nlinarith [hτ.1]
      exact mul_pos (sub_pos.2 h2) (mul_pos (sub_pos.2 h1) (hP0 r))
  have hpos : 0 < ∫ r in (0 : ℝ)..ℓ, (r ^ 2 - τ ^ 2) * ((T r - T τ) * P r) := by
    refine intervalIntegral.integral_pos hℓ hcont.continuousOn ?_ ?_
    · intro r hr
      by_cases h : r = τ
      · subst h; simp
      · exact (hsign r ⟨hr.1.le, hr.2⟩ h).le
    · by_cases h : (0 : ℝ) = τ
      · exact ⟨ℓ, ⟨hℓ.le, le_rfl⟩, hsign ℓ ⟨hℓ.le, le_rfl⟩ (by rw [← h]; exact hℓ.ne')⟩
      · exact ⟨0, ⟨le_rfl, hℓ.le⟩, hsign 0 ⟨le_rfl, hℓ.le⟩ h⟩
  have hexp : ∫ r in (0 : ℝ)..ℓ, (r ^ 2 - τ ^ 2) * ((T r - T τ) * P r)
      = (∫ r in (0 : ℝ)..ℓ, r ^ 2 * (T r * P r)) - T τ * (∫ r in (0 : ℝ)..ℓ, r ^ 2 * P r)
        - τ ^ 2 * (J - T τ * I) := by
    have e : (fun r => (r ^ 2 - τ ^ 2) * ((T r - T τ) * P r))
        = fun r => (r ^ 2 * (T r * P r) - T τ * (r ^ 2 * P r)) - τ ^ 2 * (T r * P r - T τ * P r) := by
      funext r; ring
    rw [e, intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_const_mul]
  rw [hexp, hTτ] at hpos
  have e0 : J - J / I * I = 0 := by field_simp; ring
  rw [e0, mul_zero, sub_zero] at hpos
  have := mul_pos hpos hIpos
  have e1 : ((∫ r in (0 : ℝ)..ℓ, r ^ 2 * (T r * P r)) - J / I * ∫ r in (0 : ℝ)..ℓ, r ^ 2 * P r) * I
      = I * (∫ r in (0 : ℝ)..ℓ, r ^ 2 * (T r * P r)) - (∫ r in (0 : ℝ)..ℓ, r ^ 2 * P r) * J := by
    field_simp
  linarith

lemma strictMonoOn_mul_tanh {m : ℝ} (hm : 0 < m) (ℓ : ℝ) :
    StrictMonoOn (fun r => r * tanh (m * r)) (Set.Icc 0 ℓ) := by
  have ht : StrictMono tanh := by
    intro x y hxy
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos x) (cosh_pos y)]
    have := sinh_pos_iff.2 (sub_pos.2 hxy)
    rw [sinh_sub] at this; linarith
  intro x hx y hy hxy
  have h1 : tanh (m * x) < tanh (m * y) := ht (by nlinarith)
  have h0 : 0 ≤ tanh (m * x) := by
    have := ht.monotone (mul_nonneg hm.le hx.1); simpa using this
  have hy0 : 0 < y := hx.1.trans_lt hxy
  show x * _ < y * _
  nlinarith

lemma fold (f : ℝ → ℝ) (hf : Continuous f) (m ℓ : ℝ) :
    ∫ x in (m - ℓ)..(m + ℓ), f x = ∫ r in (0 : ℝ)..ℓ, (f (m + r) + f (m - r)) := by
  have h1 : ∫ r in (0 : ℝ)..ℓ, f (m + r) = ∫ x in m..(m + ℓ), f x := by
    rw [intervalIntegral.integral_comp_add_left]; simp
  have h2 : ∫ r in (0 : ℝ)..ℓ, f (m - r) = ∫ x in (m - ℓ)..m, f x := by
    rw [intervalIntegral.integral_comp_sub_left]; simp
  have h3 : ∫ r in (0 : ℝ)..ℓ, (f (m + r) + f (m - r))
      = (∫ r in (0 : ℝ)..ℓ, f (m + r)) + ∫ r in (0 : ℝ)..ℓ, f (m - r) := by
    refine intervalIntegral.integral_add ?_ ?_
    · exact Continuous.intervalIntegrable (hf.comp (continuous_const.add continuous_id)) _ _
    · exact Continuous.intervalIntegrable (hf.comp (continuous_const.sub continuous_id)) _ _
  rw [h3, h1, h2, add_comm (∫ x in m..(m + ℓ), f x),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

/-- **Skewness inequality** for a Gaussian truncated to an interval with positive midpoint. -/
lemma skew_pos {a b : ℝ} (h : a < b) (hm : 0 < a + b) :
    0 < (a + b - 2 * mu a b) - mu a b * ((mu a b - a) * (b - mu a b) - va a b) := by
  set m := (a + b) / 2 with hmdef
  set ℓ := (b - a) / 2 with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef]; linarith
  have hm0 : 0 < m := by rw [hmdef]; linarith
  have ea : m - ℓ = a := by rw [hmdef, hℓdef]; ring
  have eb : m + ℓ = b := by rw [hmdef, hℓdef]; ring
  set P : ℝ → ℝ := fun r => w (m + r) + w (m - r) with hP
  set T : ℝ → ℝ := fun r => r * tanh (m * r) with hT
  have hPc : Continuous P := by
    have := continuous_w; rw [hP]; fun_prop
  have hTc : Continuous T := by
    have : Continuous tanh := by
      have e : tanh = fun x => sinh x / cosh x := by funext x; exact tanh_eq_sinh_div_cosh x
      rw [e]; exact continuous_sinh.div continuous_cosh fun x => (cosh_pos x).ne'
    rw [hT]; fun_prop
  have hdiff : ∀ r, w (m - r) - w (m + r) = tanh (m * r) * P r := by
    intro r
    have e1 : w (m - r) = exp (-(m ^ 2 + r ^ 2) / 2) * exp (m * r) := by
      unfold w; rw [← exp_add]; congr 1; ring
    have e2 : w (m + r) = exp (-(m ^ 2 + r ^ 2) / 2) * exp (-(m * r)) := by
      unfold w; rw [← exp_add]; congr 1; ring
    have hc := (cosh_pos (m * r)).ne'
    rw [hP]
    simp only
    rw [e1, e2, tanh_eq_sinh_div_cosh, ← mul_sub, ← mul_add,
      show exp (m * r) - exp (-(m * r)) = 2 * sinh (m * r) by rw [sinh_eq]; ring,
      show exp (-(m * r)) + exp (m * r) = 2 * cosh (m * r) by rw [cosh_eq]; ring]
    field_simp
  have main := assoc_ineq hℓ hTc hPc (fun r => add_pos (w_pos _) (w_pos _))
    (strictMonoOn_mul_tanh hm0 ℓ)
  have cw := continuous_w
  -- translate the four integrals
  have i0 : ∫ r in (0 : ℝ)..ℓ, P r = Z a b := by
    unfold Z; rw [← ea, ← eb, fold w cw m ℓ]
  have i1 : ∫ r in (0 : ℝ)..ℓ, T r * P r = -(Z a b * (mu a b - m)) := by
    rw [← mu_eq h m, ← ea, ← eb, fold (fun x => (x - m) * w x) (by fun_prop),
      ← intervalIntegral.integral_neg]
    · congr 1; funext r
      have := hdiff r
      simp only [hT]
      linear_combination (-r) * this
  have i2 : ∫ r in (0 : ℝ)..ℓ, r ^ 2 * P r = Z a b * (va a b + (mu a b - m) ^ 2) := by
    rw [← va_eq h m, ← ea, ← eb, fold (fun x => (x - m) ^ 2 * w x) (by fun_prop)]
    congr 1; funext r; simp only [hP]; ring
  have i3 : ∫ r in (0 : ℝ)..ℓ, r ^ 2 * (T r * P r) = -∫ x in a..b, (x - m) ^ 3 * w x := by
    rw [← ea, ← eb, fold (fun x => (x - m) ^ 3 * w x) (by fun_prop),
      ← intervalIntegral.integral_neg]
    congr 1; funext r
    have := hdiff r
    simp only [hT]
    linear_combination (-r ^ 3) * this
  have hZ := Z_pos h
  have i4 : ∫ x in a..b, (x - m) ^ 3 * w x = Z a b * ((a + b) * (va a b + mu a b ^ 2)
      - a * b * mu a b + 2 * mu a b - a - b - 3 * m * (va a b + mu a b ^ 2)
      + 3 * m ^ 2 * mu a b - m ^ 3) := by
    have e : (fun x => (x - m) ^ 3 * w x) = fun x => ((x ^ 3 * w x - 3 * m * (x ^ 2 * w x))
        + 3 * m ^ 2 * (x * w x)) - m ^ 3 * w x := by funext x; ring
    rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_w3, int_w2, int_w1]
    · change _ - m ^ 3 * Z a b = _
      unfold va mu; field_simp; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [i0, i1, i2, i3, i4] at main
  have key : 0 < Z a b ^ 2 * ((a + b - 2 * mu a b)
      - mu a b * ((mu a b - a) * (b - mu a b) - va a b)) := by
    have ema : a = 2 * m - b := by rw [hmdef]; ring
    rw [ema] at main ⊢
    nlinarith [main]
  exact (mul_pos_iff_of_pos_left (by positivity)).1 key

end TG
end InfoTheory.PaperProofs.CausalRdGaussMarkov
