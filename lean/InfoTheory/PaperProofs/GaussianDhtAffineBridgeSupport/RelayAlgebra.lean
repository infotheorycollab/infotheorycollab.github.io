import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ScalarGeometry
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.WaterFilling
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The optimal relay for correlations of opposite signs

The single-letter costs of the two hops, their tangents in the information `I`, and the exact
values and slopes at the design point. -/

open Real Set

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The null conditional output variance as a function of the information `r`. -/
def outVar (a r : ℝ) : ℝ := 1 - a ^ 2 + a ^ 2 * exp (-2 * r)

theorem outVar_pos {a : ℝ} (ha : a ^ 2 < 1) (r : ℝ) : 0 < outVar a r := by
  have : 0 ≤ a ^ 2 * exp (-2 * r) := by positivity
  unfold outVar; linarith

theorem outVar_anti (a : ℝ) : Antitone (outVar a) := fun x y h => by
  have h1 : exp (-2 * y) ≤ exp (-2 * x) := exp_le_exp.mpr (by linarith)
  have := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  unfold outVar; linarith

/-- Weighted Jensen: the logarithm of a mixture of exponentials lies above its tangent. -/
theorem log_outVar_tangent {a : ℝ} (ha : a ^ 2 < 1) (r₀ τ : ℝ) :
    log (outVar a r₀) + a ^ 2 * exp (-2 * r₀) / outVar a r₀ * (τ + 2 * r₀) ≤
      log (a ^ 2 * exp τ + (1 - a ^ 2)) := by
  have hw := outVar_pos ha r₀
  let q := a ^ 2 * exp (-2 * r₀) / outVar a r₀
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [div_le_one hw]; unfold outVar; linarith
  have hx : 0 < a ^ 2 * exp τ + (1 - a ^ 2) := by
    have : 0 ≤ a ^ 2 * exp τ := by positivity
    linarith
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (τ + 2 * r₀))
    (show 0 ≤ 1 - q by linarith) hq0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hconv
  have hid : (1 - q) + q * exp (τ + 2 * r₀) = (a ^ 2 * exp τ + (1 - a ^ 2)) / outVar a r₀ := by
    have h1 : exp (-2 * r₀) * exp (τ + 2 * r₀) = exp τ := by rw [← exp_add]; congr 1; ring
    have h2 : q * exp (τ + 2 * r₀) = a ^ 2 * exp τ / outVar a r₀ := by
      simp only [q]; rw [div_mul_eq_mul_div, mul_assoc, h1]
    rw [h2]
    simp only [q]
    field_simp
    unfold outVar; ring
  rw [hid] at hconv
  have h := log_le_log (exp_pos _) hconv
  rw [log_exp, log_div hx.ne' hw.ne'] at h
  linarith

/-- Cost of the first hop. -/
def hopACost (c β s I : ℝ) : ℝ :=
  (1 / 2) * (log (s / (1 - c ^ 2)) + (1 + β ^ 2 - 2 * (c * β) * exp (-I)) / s - 1)

/-- Cost of the second hop, after the conditional entropy power inequality. -/
def hopBCost (a c δ s I : ℝ) : ℝ :=
  -(1 / 2) * log (outVar a I) + (1 / 2) * log (s / (1 - c ^ 2)) + (1 + δ ^ 2) / (2 * s) - 1 / 2 -
    c * δ / s * √(outVar a I)

theorem hopACost_mono {c β s : ℝ} (hs : 0 < s) (h : 0 ≤ c * β) : Monotone (hopACost c β s) := by
  intro x y hxy
  have h1 : exp (-y) ≤ exp (-x) := exp_le_exp.mpr (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 h
  have h3 := div_le_div_of_nonneg_right
    (show 1 + β ^ 2 - 2 * (c * β) * exp (-x) ≤ 1 + β ^ 2 - 2 * (c * β) * exp (-y) by linarith) hs.le
  unfold hopACost; linarith

theorem log_ratio_ge {c s : ℝ} (hc : c ^ 2 < 1) (hs : 0 < s) :
    1 - (1 - c ^ 2) / s ≤ log (s / (1 - c ^ 2)) := by
  have hc1 : 0 < 1 - c ^ 2 := by linarith
  have h2 := log_le_sub_one_of_pos (div_pos hc1 hs)
  have h3 : log (s / (1 - c ^ 2)) = -log ((1 - c ^ 2) / s) := by rw [← log_inv, inv_div]
  linarith

theorem hopACost_nonneg {c β s I : ℝ} (hc : c ^ 2 < 1) (hs : 0 < s) (h : 0 ≤ c * β)
    (hI : 0 ≤ I) : 0 ≤ hopACost c β s I := by
  refine le_trans ?_ (hopACost_mono hs h hI)
  have h1 := log_ratio_ge hc hs
  have h2 : (1 + β ^ 2 - 2 * (c * β) * exp (-0)) / s = (1 - c ^ 2) / s + (c - β) ^ 2 / s := by
    rw [neg_zero, exp_zero]; ring
  have h3 : 0 ≤ (c - β) ^ 2 / s := by positivity
  unfold hopACost; rw [h2]; linarith

theorem hopBCost_mono {a c δ s : ℝ} (ha : a ^ 2 < 1) (hs : 0 < s) (h : 0 ≤ c * δ) :
    Monotone (hopBCost a c δ s) := by
  intro x y hxy
  have h1 := outVar_anti a hxy
  have h2 := log_le_log (outVar_pos ha y) h1
  have h3 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (show 0 ≤ c * δ / s by positivity)
  unfold hopBCost; linarith

theorem hopBCost_nonneg {a c δ s I : ℝ} (ha : a ^ 2 < 1) (hc : c ^ 2 < 1) (hs : 0 < s)
    (h : 0 ≤ c * δ) (hI : 0 ≤ I) : 0 ≤ hopBCost a c δ s I := by
  refine le_trans ?_ (hopBCost_mono ha hs h hI)
  have h1 := log_ratio_ge hc hs
  have h0 : outVar a 0 = 1 := by simp [outVar]
  have h2 : (1 + δ ^ 2) / (2 * s) - c * δ / s =
      (1 / 2) * ((1 - c ^ 2) / s) + (1 / 2) * ((c - δ) ^ 2 / s) := by
    field_simp; ring
  have h3 : 0 ≤ (c - δ) ^ 2 / s := by positivity
  unfold hopBCost; rw [h0, log_one, Real.sqrt_one]; linarith

/-- The first cost lies below its tangent. -/
theorem hopACost_tangent {c β s : ℝ} (hs : 0 < s) (h : 0 ≤ c * β) (r I : ℝ) :
    hopACost c β s I ≤ hopACost c β s r + c * β / s * exp (-r) * (I - r) := by
  have h1 : exp (-r) * (1 - (I - r)) ≤ exp (-I) := by
    have h2 := add_one_le_exp (-(I - r))
    calc exp (-r) * (1 - (I - r)) ≤ exp (-r) * exp (-(I - r)) :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = exp (-I) := by rw [← exp_add]; congr 1; ring
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c * β / s by positivity)
  have e (x : ℝ) : hopACost c β s x =
      (1 / 2) * (log (s / (1 - c ^ 2)) + (1 + β ^ 2) / s - 1) - c * β / s * exp (-x) := by
    unfold hopACost; field_simp; ring
  rw [e, e]; linarith

/-- The second cost lies below its tangent. -/
theorem hopBCost_tangent {a c δ s : ℝ} (ha : a ^ 2 < 1) (hs : 0 < s) (h : 0 ≤ c * δ) (r I : ℝ) :
    hopBCost a c δ s I ≤ hopBCost a c δ s r +
      a ^ 2 * exp (-2 * r) / outVar a r * (1 + c * δ / s * √(outVar a r)) * (I - r) := by
  let κ := a ^ 2 * exp (-2 * r) / outVar a r
  have hl : log (outVar a r) - 2 * κ * (I - r) ≤ log (outVar a I) := by
    have h1 := log_outVar_tangent ha r (-2 * I)
    have e : a ^ 2 * exp (-2 * I) + (1 - a ^ 2) = outVar a I := by unfold outVar; ring
    rw [e] at h1
    simp only [κ]; linarith
  have hsq (x : ℝ) : √(outVar a x) = exp (log (outVar a x) / 2) := by
    rw [exp_half, exp_log (outVar_pos ha x)]
  have hr : √(outVar a r) * (1 - κ * (I - r)) ≤ √(outVar a I) := by
    have h2 := add_one_le_exp (-(κ * (I - r)))
    calc √(outVar a r) * (1 - κ * (I - r)) ≤ √(outVar a r) * exp (-(κ * (I - r))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = exp (log (outVar a r) / 2 - κ * (I - r)) := by rw [hsq, ← exp_add]; congr 1
      _ ≤ _ := by rw [hsq I]; exact exp_le_exp.mpr (by linarith)
  have h3 := mul_le_mul_of_nonneg_left hr (show 0 ≤ c * δ / s by positivity)
  unfold hopBCost
  change _ ≤ _ + κ * (1 + c * δ / s * √(outVar a r)) * (I - r)
  linarith

/-- The marginal value of information for the scalar Gaussian functional. -/
def hanSlope (a b t : ℝ) : ℝ :=
  (bridgeCovariance a b t - a * t) ^ 2 / (t * bridgeVariance a t - bridgeCovariance a b t ^ 2)

section Identities

variable {a b t u : ℝ}

private theorem relay_id_c (hb : b ≠ 0) (hba : b - a ≠ 0) (ht : t ≠ 0)
    (hw : 1 - a ^ 2 + a ^ 2 * t ≠ 0) (hh : u - a * t ≠ 0) :
    1 - u ^ 2 * ((u - a * t) / (b - a) + (1 - b ^ 2) / (b * (b - a))) /
        ((u - a * t) / (b - a) * t * (1 - a ^ 2 + a ^ 2 * t)) -
      u * (-a * (1 - b ^ 2) / (b - a)) / (b * ((u - a * t) / (b - a)) * (1 - a ^ 2 + a ^ 2 * t)) =
      (b * (t * (1 - a ^ 2 + a ^ 2 * t) - u ^ 2) - (1 - b ^ 2) * u) /
        (b * t * (1 - a ^ 2 + a ^ 2 * t)) := by
  field_simp; ring

private theorem relay_id_q (hb : b ≠ 0) (hba : b - a ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0)
    (hb1 : 1 - b ^ 2 ≠ 0) :
    (1 + b * u * ((u - a * t) / (b - a) + (1 - b ^ 2) / (b * (b - a))) /
        (t * (-a * (1 - b ^ 2) / (b - a)))) * (u * (-a * (1 - b ^ 2) / (b - a))) -
      b * ((u - a * t) / (b - a)) * (1 - a ^ 2 + a ^ 2 * t) =
      -(u - a * t) * (b * (t * (1 - a ^ 2 + a ^ 2 * t) - u ^ 2) - (1 - b ^ 2) * u) /
        (t * (b - a)) := by
  field_simp; ring

private theorem relay_id_slope (hb : b ≠ 0) (hba : b - a ≠ 0) (ha : a ≠ 0) (hu : u ≠ 0)
    (hb1 : 1 - b ^ 2 ≠ 0) (hd : t * (1 - a ^ 2 + a ^ 2 * t) - u ^ 2 ≠ 0) :
    (u - a * t) / (b - a) / ((1 - b ^ 2) / (b * (b - a))) +
        a ^ 2 * t * b * ((u - a * t) / (b - a)) / (u * (-a * (1 - b ^ 2) / (b - a))) -
      (u - a * t) ^ 2 / (t * (1 - a ^ 2 + a ^ 2 * t) - u ^ 2) =
      (u - a * t) ^ 2 * (b * (t * (1 - a ^ 2 + a ^ 2 * t) - u ^ 2) - (1 - b ^ 2) * u) /
        (u * (1 - b ^ 2) * (t * (1 - a ^ 2 + a ^ 2 * t) - u ^ 2)) := by
  field_simp; ring

private theorem relay_id_value (hb : b ≠ 0) (hba : b - a ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0)
    (hb1 : 1 - b ^ 2 ≠ 0) :
    (((u - a * t) / (b - a) * ((u - a * t) / (b - a) + (1 - b ^ 2) / (b * (b - a))) / t + 1) /
          ((1 - b ^ 2) / (b * (b - a))) - 1) / 2 -
        (u - a * t) / (b - a) / ((1 - b ^ 2) / (b * (b - a))) +
      (1 + b ^ 2 * ((u - a * t) / (b - a) *
          ((u - a * t) / (b - a) + (1 - b ^ 2) / (b * (b - a))) / t)) /
        (2 * (-a * (1 - b ^ 2) / (b - a))) - 1 / 2 -
      b * u * ((u - a * t) / (b - a) + (1 - b ^ 2) / (b * (b - a))) /
        (t * (-a * (1 - b ^ 2) / (b - a))) - b / (1 - b ^ 2) * (b - a * (1 - t) - u) =
      -(b * (t * (1 - a ^ 2 + a ^ 2 * t) - u ^ 2) - (1 - b ^ 2) * u) /
        (2 * a * t * (1 - b ^ 2)) := by
  field_simp; ring

end Identities

/-- At the design point the two costs add up to the Gaussian functional and its slope. -/
theorem exists_relay_params {a b r : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hab : a * b < 0) :
    ∃ β s c₁ δ n c₂ : ℝ, 0 < s ∧ 0 < n ∧ c₁ ^ 2 < 1 ∧ c₂ ^ 2 < 1 ∧ 0 ≤ c₁ * β ∧ 0 ≤ c₂ * δ ∧
      δ * β = b ∧ δ ^ 2 * s + n = 1 - b ^ 2 ∧
      hopACost c₁ β s r + hopBCost a c₂ δ n r = gaussianHanValue a b (exp (-2 * r)) ∧
      c₁ * β / s * exp (-r) + a ^ 2 * exp (-2 * r) / outVar a r *
        (1 + c₂ * δ / n * √(outVar a r)) = hanSlope a b (exp (-2 * r)) := by
  let τ := exp (-r)
  let t := exp (-2 * r)
  have hτ : 0 < τ := exp_pos _
  have ht : 0 < t := exp_pos _
  have hτt : τ ^ 2 = t := by simp only [τ, t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  let w := outVar a r
  have hw : 0 < w := outVar_pos ha r
  have hwd : w = 1 - a ^ 2 + a ^ 2 * t := rfl
  have hwb : bridgeVariance a t = w := rfl
  let ω := √w
  have hω : 0 < ω := Real.sqrt_pos.mpr hw
  have hωw : ω ^ 2 = w := Real.sq_sqrt hw.le
  let u := bridgeCovariance a b t
  let d := t * w - u ^ 2
  have hd : 0 < d := bridgeDeterminant_pos ha ht
  have hb1 : 0 < 1 - b ^ 2 := by linarith
  have hst : b * d = (1 - b ^ 2) * u := by
    have h : u = b / (1 - b ^ 2) * d := bridgeCovariance_stationary ha ht
    rw [h]; field_simp
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab
  have hb2 : 0 < b ^ 2 := by positivity
  have hbu : 0 < b * u := by
    have h : (1 - b ^ 2) * (b * u) = b ^ 2 * d := by linear_combination (-b) * hst
    have h2 : 0 < (1 - b ^ 2) * (b * u) := by rw [h]; positivity
    exact (mul_pos_iff_of_pos_left hb1).mp h2
  have hu0 : u ≠ 0 := by intro h; rw [h] at hbu; simp at hbu
  have hbba : 0 < b * (b - a) := by nlinarith
  have hba0 : b - a ≠ 0 := by intro h; rw [h] at hbba; simp at hbba
  let h := (u - a * t) / (b - a)
  have hh : 0 < h := by
    have e : h = (b * u + (-(a * b)) * t) / (b * (b - a)) := by simp only [h]; field_simp; ring
    rw [e]; have : 0 < -(a * b) * t := mul_pos (by linarith) ht
    positivity
  have hhd : h * (b - a) = u - a * t := by simp only [h]; field_simp
  let s₀ := (1 - b ^ 2) / (b * (b - a))
  have hs₀ : 0 < s₀ := by positivity
  have hs₀d : s₀ * (b * (b - a)) = 1 - b ^ 2 := by simp only [s₀]; field_simp
  let n := -a * (1 - b ^ 2) / (b - a)
  have hn : 0 < n := by
    have e : n = (-(a * b)) * (1 - b ^ 2) / (b * (b - a)) := by simp only [n]; field_simp
    rw [e]; have : 0 < -(a * b) := by linarith
    positivity
  let v := h * (h + s₀) / t
  have hv : 0 < v := by positivity
  let β := (√v)⁻¹
  have hβ : 0 < β := by positivity
  have hβv : β ^ 2 * v = 1 := by
    simp only [β]; rw [inv_pow, Real.sq_sqrt hv.le]; field_simp
  have hβ2 : β ^ 2 = t / (h * (h + s₀)) := by
    have e : β ^ 2 = 1 / v := eq_div_of_mul_eq hv.ne' hβv
    rw [e]; simp only [v]; field_simp
  have hc1 : (β * h / τ) ^ 2 = h / (h + s₀) := by
    rw [div_pow, mul_pow, hτt, hβ2]; field_simp
  have hc2 : (β * u * (h + s₀) / (t * ω)) ^ 2 = u ^ 2 * (h + s₀) / (h * t * w) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hωw, hβ2]; field_simp
  have hrel : b * (t * (1 - a ^ 2 + a ^ 2 * t) - u ^ 2) - (1 - b ^ 2) * u = 0 := by
    rw [← hwd]; linear_combination hst
  have hw0 : 1 - a ^ 2 + a ^ 2 * t ≠ 0 := hwd ▸ hw.ne'
  have hua : u - a * t ≠ 0 := by rw [← hhd]; exact mul_ne_zero hh.ne' hba0
  have hd0 : t * (1 - a ^ 2 + a ^ 2 * t) - u ^ 2 ≠ 0 := hwd ▸ hd.ne'
  let c₁ := β * h / τ
  let c₂ := β * u * (h + s₀) / (t * ω)
  let δ := b / β
  have hc2' : 1 - c₂ ^ 2 = u * n / (b * h * w) := by
    have e := relay_id_c hb0 hba0 ht.ne' hw0 hua
    rw [hrel, zero_div] at e
    rw [hc2]; exact sub_eq_zero.mp e
  have hun : 0 < u * n / (b * h * w) := by
    have e : u * n / (b * h * w) = (b * u) * n / (b ^ 2 * h * w) := by field_simp
    rw [e]; positivity
  have hδβ : δ * β = b := div_mul_cancel₀ b hβ.ne'
  have hδ2 : δ ^ 2 = b ^ 2 * v := by
    simp only [δ]; rw [div_pow, div_eq_iff (by positivity), mul_assoc, mul_comm v, hβv, mul_one]
  have hc2δ : c₂ * δ = b * u * (h + s₀) / (t * ω) := by
    simp only [c₂, δ]; field_simp
  have hq : c₂ * δ / n * ω = b * u * (h + s₀) / (t * n) := by
    rw [hc2δ]; field_simp
  have hc1β : c₁ * β = β ^ 2 * h / τ := by simp only [c₁]; ring
  have hp : c₁ * β / (s₀ * β ^ 2) * τ = h / s₀ := by rw [hc1β]; field_simp
  refine ⟨β, s₀ * β ^ 2, c₁, δ, n, c₂, by positivity, hn, ?_, ?_, ?_, ?_, hδβ, ?_, ?_, ?_⟩
  · rw [hc1, div_lt_one (by positivity)]; linarith
  · linarith
  · rw [hc1β]; positivity
  · rw [hc2δ]; positivity
  · have e : δ ^ 2 * (s₀ * β ^ 2) = b ^ 2 * s₀ := by
      rw [hδ2]; linear_combination b ^ 2 * s₀ * hβv
    rw [e]; simp only [s₀, n]; field_simp; ring
  · have l1 : s₀ * β ^ 2 / (1 - c₁ ^ 2) = t / h := by
      have e : 1 - h / (h + s₀) = s₀ / (h + s₀) := by
        rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; ring
      rw [hc1, e, hβ2]; field_simp
    have l2 : n / (1 - c₂ ^ 2) = b * h * w / u := by rw [hc2']; field_simp
    have l2p : 0 < b * h * w / u := by
      have e : b * h * w / u = (b * u) * h * w / u ^ 2 := by field_simp
      rw [e]; positivity
    have l3 : t * (1 - b ^ 2) / d = t / h * (b * h * w / u) / w := by
      rw [div_eq_div_iff hd.ne' hw.ne']
      field_simp
      linear_combination -hst
    have l4 : log (t * (1 - b ^ 2) / d) = log (t / h) + log (b * h * w / u) - log w := by
      rw [l3, log_div (mul_pos (by positivity) l2p).ne' hw.ne', log_mul (by positivity) l2p.ne']
    have hval := relay_id_value (u := u) hb0 hba0 ht.ne' ha0 hb1.ne'
    rw [hrel, neg_zero, zero_div] at hval
    have hval' : ((v + 1) / s₀ - 1) / 2 - h / s₀ + (1 + b ^ 2 * v) / (2 * n) - 1 / 2 -
        b * u * (h + s₀) / (t * n) - b / (1 - b ^ 2) * (b - a * (1 - t) - u) = 0 := hval
    have eA : hopACost c₁ β (s₀ * β ^ 2) r = (1 / 2) * log (t / h) + ((v + 1) / s₀ - 1) / 2 -
        h / s₀ := by
      have e1 : (1 + β ^ 2) / (s₀ * β ^ 2) = (v + 1) / s₀ := by
        rw [div_eq_div_iff (by positivity) hs₀.ne']; linear_combination (-s₀) * hβv
      have e2 : hopACost c₁ β (s₀ * β ^ 2) r = (1 / 2) * log (s₀ * β ^ 2 / (1 - c₁ ^ 2)) +
          (1 / 2) * ((1 + β ^ 2) / (s₀ * β ^ 2)) - 1 / 2 - c₁ * β / (s₀ * β ^ 2) * τ := by
        unfold hopACost; change _ = _ - c₁ * β / (s₀ * β ^ 2) * exp (-r); field_simp; ring
      rw [e2, e1, hp, l1]; ring
    have eB : hopBCost a c₂ δ n r = -(1 / 2) * log w + (1 / 2) * log (b * h * w / u) +
        (1 + b ^ 2 * v) / (2 * n) - 1 / 2 - b * u * (h + s₀) / (t * n) := by
      unfold hopBCost
      change -(1 / 2) * log w + _ + _ - _ - c₂ * δ / n * ω = _
      rw [hq, l2, hδ2]
    have eH : gaussianHanValue a b t = b / (1 - b ^ 2) * (b - a * (1 - t) - u) +
        (1 / 2) * log (t * (1 - b ^ 2) / d) := rfl
    change _ = gaussianHanValue a b t
    rw [eA, eB, eH, l4]; linear_combination hval'
  · change c₁ * β / (s₀ * β ^ 2) * τ + a ^ 2 * t / w * (1 + c₂ * δ / n * ω) = (u - a * t) ^ 2 / d
    rw [hp, hq]
    have e1 := relay_id_q (u := u) hb0 hba0 ht.ne' ha0 hb1.ne'
    rw [hrel, mul_zero, zero_div] at e1
    have e1' : (1 + b * u * (h + s₀) / (t * n)) * (u * n) - b * h * w = 0 := e1
    have e2 := relay_id_slope hb0 hba0 ha0 hu0 hb1.ne' hd0
    rw [hrel, mul_zero, zero_div] at e2
    have e2' : h / s₀ + a ^ 2 * t * b * h / (u * n) - (u - a * t) ^ 2 / d = 0 := e2
    have e3 : 1 + b * u * (h + s₀) / (t * n) = b * h * w / (u * n) := by
      rw [eq_div_iff (mul_ne_zero hu0 hn.ne')]; linarith
    have e4 : a ^ 2 * t / w * (b * h * w / (u * n)) = a ^ 2 * t * b * h / (u * n) := by
      field_simp
    rw [e3, e4]; linarith

/-- With an independent null channel (`a = 0`) one hop suffices. -/
theorem exists_relay_params_left {b r : ℝ} (hb : b ^ 2 < 1) :
    ∃ c : ℝ, c ^ 2 < 1 ∧ 0 ≤ c * b ∧
      hopACost c b (1 - b ^ 2) r = gaussianHanValue 0 b (exp (-2 * r)) ∧
      c * b / (1 - b ^ 2) * exp (-r) = hanSlope 0 b (exp (-2 * r)) := by
  let τ := exp (-r)
  let t := exp (-2 * r)
  have hτ : 0 < τ := exp_pos _
  have ht : 0 < t := exp_pos _
  have hτt : τ ^ 2 = t := by simp only [τ, t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  let u := bridgeCovariance 0 b t
  let d := t - u ^ 2
  have hw1 : bridgeVariance 0 t = 1 := by simp [bridgeVariance]
  have hd : 0 < d := by
    have h := bridgeDeterminant_pos (a := 0) (b := b) (by norm_num) ht
    rwa [hw1, mul_one] at h
  have hb1 : 0 < 1 - b ^ 2 := by linarith
  have hst : u = b / (1 - b ^ 2) * d := by
    have h := bridgeCovariance_stationary (a := 0) (b := b) (by norm_num) ht
    rwa [hw1, mul_one] at h
  have hbu : 0 ≤ b * u := by
    have e : b * u = b ^ 2 / (1 - b ^ 2) * d := by rw [hst]; ring
    rw [e]; positivity
  have hcb : u / τ * b = b * u / τ := by ring
  refine ⟨u / τ, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, hτt, div_lt_one ht]; linarith
  · rw [hcb]; positivity
  · have l1 : (1 - b ^ 2) / (1 - (u / τ) ^ 2) = t * (1 - b ^ 2) / d := by
      rw [div_pow, hτt]
      have : 1 - u ^ 2 / t = d / t := by simp only [d]; field_simp
      rw [this]; field_simp
    have eH : gaussianHanValue 0 b t = b / (1 - b ^ 2) * (b - 0 * (1 - t) - u) +
        (1 / 2) * log (t * (1 - b ^ 2) / d) := by
      simp only [gaussianHanValue, bridgeCoupling, hw1, mul_one]; rfl
    change _ = gaussianHanValue 0 b t
    unfold hopACost
    change (1 / 2) * (_ + (1 + b ^ 2 - 2 * (u / τ * b) * τ) / _ - 1) = _
    rw [eH, l1, hcb]
    field_simp; ring
  · change u / τ * b / (1 - b ^ 2) * τ = (u - 0 * t) ^ 2 / (t * bridgeVariance 0 t - u ^ 2)
    rw [hw1, mul_one, zero_mul, sub_zero]
    change _ = u ^ 2 / d
    have e : u ^ 2 / d = u * (b / (1 - b ^ 2)) := by
      rw [div_eq_iff hd.ne', pow_two]; nth_rw 2 [hst]; ring
    rw [e]; field_simp

/-- With independent alternatives (`b = 0`) the second hop alone suffices. -/
theorem exists_relay_params_right {a r : ℝ} (ha : a ^ 2 < 1) :
    hopBCost a 0 0 1 r = gaussianHanValue a 0 (exp (-2 * r)) ∧
      a ^ 2 * exp (-2 * r) / outVar a r * (1 + 0 * 0 / 1 * √(outVar a r)) =
        hanSlope a 0 (exp (-2 * r)) := by
  let t := exp (-2 * r)
  have ht : 0 < t := exp_pos _
  let w := outVar a r
  have hw : 0 < w := outVar_pos ha r
  have hu : bridgeCovariance a 0 t = 0 := by simp [bridgeCovariance, bridgeCoupling]
  have hwb : bridgeVariance a t = w := rfl
  constructor
  · change _ = gaussianHanValue a 0 t
    have e : t * (1 - 0 ^ 2) / (t * w - 0 ^ 2) = w⁻¹ := by field_simp; ring
    simp only [gaussianHanValue, hu, hwb, bridgeCoupling]
    rw [e, log_inv]
    unfold hopBCost; change -(1 / 2) * log w + _ + _ - _ - _ = _
    norm_num
  · change a ^ 2 * t / w * _ = (bridgeCovariance a 0 t - a * t) ^ 2 /
      (t * bridgeVariance a t - bridgeCovariance a 0 t ^ 2)
    rw [hu, hwb]; field_simp; ring

/-- The slope is the derivative of the functional in the information `r`. -/
theorem hasDerivAt_gaussianHanValue_exp {a b : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (r : ℝ) :
    HasDerivAt (fun r => gaussianHanValue a b (exp (-2 * r)))
      (hanSlope a b (exp (-2 * r))) r := by
  have h1 := hasDerivAt_gaussianHanValue ha hb (exp_pos (-2 * r))
  have h2 : HasDerivAt (fun r : ℝ => exp (-2 * r)) (exp (-2 * r) * -2) r := by
    have := ((hasDerivAt_id r).const_mul (-2)).exp
    simpa using this
  have h3 := h1.comp r h2
  refine h3.congr_deriv ?_
  have hd := bridgeDeterminant_pos (b := b) ha (exp_pos (-2 * r))
  have ht := exp_pos (-2 * r)
  unfold hanSlope
  field_simp

theorem hanSlope_nonneg {a b t : ℝ} (ha : a ^ 2 < 1) (ht : 0 < t) : 0 ≤ hanSlope a b t :=
  div_nonneg (sq_nonneg _) (bridgeDeterminant_pos ha ht).le

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
