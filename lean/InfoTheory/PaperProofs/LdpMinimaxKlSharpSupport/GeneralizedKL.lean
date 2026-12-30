import InfoTheory.Core
import InfoTheory.Bridge.Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Generalized (Poisson) KL Divergence and Elementary Bounds

Formalizes Section II-B of `ldp-minimax-kl-sharp`:
* `phi h v`: generalized KL divergence `h * log (h / v) - h + v` (with `phi 0 v = v`)
* `phi_nonneg`, `phi_homog`, `phi_convex_v`, `phi_le_quad`, `phi_le_abs_log`
* `klNat_normalization`: exact normalization identity and inequality (Eq. (5))
* `two_point_phi_min`, `eighth_lt_log_two_div_four` (used in Lemma 1(3) and Lemma 5)
* `clipped_max_one_sq_le`, `phi_clip_upper_le`, `phi_clip_lower_le` (used in Lemma 1(1)-(2))
-/

open scoped BigOperators
open Real

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- Generalized (Poisson) KL divergence `φ(h, v) = h log(h/v) - h + v` for `h ≥ 0, v > 0`,
    with `φ(0, v) = v`. -/
noncomputable def phi (h v : ℝ) : ℝ :=
  if h = 0 then v else h * Real.log (h / v) - h + v

@[simp]
lemma phi_zero (v : ℝ) : phi 0 v = v := by
  simp [phi]

lemma phi_of_pos {h : ℝ} (hh : 0 < h) (v : ℝ) :
    phi h v = h * Real.log (h / v) - h + v := by
  simp [phi, hh.ne']

/-- Nonnegativity of `φ(h, v)` for `h ≥ 0, v > 0`. -/
theorem phi_nonneg {h v : ℝ} (hh : 0 ≤ h) (hv : 0 < v) : 0 ≤ phi h v := by
  rcases hh.eq_or_lt with rfl | hhpos
  · simp [hv.le]
  · rw [phi_of_pos hhpos]
    have hlog : Real.log (v / h) ≤ v / h - 1 := Real.log_le_sub_one_of_pos (div_pos hv hhpos)
    have hlog' : -(Real.log (h / v)) ≤ v / h - 1 := by
      rw [← Real.log_inv, inv_div]
      exact hlog
    have hmul := mul_le_mul_of_nonneg_left hlog' hhpos.le
    have h1 : h * (v / h - 1) = v - h := by field_simp
    linarith

/-- Positive 1-homogeneity: `φ(c h, c v) = c φ(h, v)` for `c > 0`. -/
theorem phi_homog {c h v : ℝ} (hc : 0 < c) : phi (c * h) (c * v) = c * phi h v := by
  by_cases hh : h = 0
  · subst hh; simp [phi]
  · have hch : c * h ≠ 0 := mul_ne_zero hc.ne' hh
    simp only [phi, hh, hch, ↓reduceIte]
    rw [mul_div_mul_left h v hc.ne']
    ring

/-- Convexity of `v ↦ φ(h, v)` on `(0, ∞)` for fixed `h ≥ 0`. -/
theorem phi_convex_v {h : ℝ} (hh : 0 ≤ h) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun v => phi h v) := by
  rcases hh.eq_or_lt with rfl | hhpos
  · exact (convexOn_id (convex_Ioi (0 : ℝ))).congr (fun v _ => by simp [phi])
  · have h_eq : Set.EqOn (fun v => phi h v)
        (fun v => (h * Real.log h - h) + (-h) * Real.log v + v) (Set.Ioi 0) := by
      intro v hv
      dsimp only
      rw [phi_of_pos hhpos, Real.log_div hhpos.ne' (Set.mem_Ioi.mp hv).ne']
      ring
    refine ConvexOn.congr ?_ h_eq.symm
    have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun _ => h * Real.log h - h) :=
      convexOn_const _ (convex_Ioi 0)
    have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun v => (-h) * Real.log v) := by
      have hconc := strictConcaveOn_log_Ioi.concaveOn
      have hneg := hconc.neg
      have hsmul := hneg.smul hhpos.le
      refine hsmul.congr (fun v _ => by simp [smul_eq_mul])
    have h3 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun v => v) := convexOn_id (convex_Ioi 0)
    exact (h1.add h2).add h3

/-- Elementary quadratic upper bound `φ(h, v) ≤ (h - v)^2 / v` for `h ≥ 0, v > 0`. -/
theorem phi_le_quad {h v : ℝ} (hh : 0 ≤ h) (hv : 0 < v) :
    phi h v ≤ (h - v) ^ 2 / v := by
  rcases hh.eq_or_lt with rfl | hhpos
  · simp only [phi_zero, zero_sub, neg_sq]
    rw [le_div_iff₀ hv]
    nlinarith
  · rw [phi_of_pos hhpos]
    have hlog : Real.log (h / v) ≤ h / v - 1 := Real.log_le_sub_one_of_pos (div_pos hhpos hv)
    have hmul := mul_le_mul_of_nonneg_left hlog hhpos.le
    have hEq : h * (h / v - 1) - h + v = (h - v) ^ 2 / v := by
      field_simp
      ring
    linarith

/-- Elementary log-plus bound `φ(u, v) ≤ |u - v| * (1 + max 0 (log (u / v)))`
    for `u ≥ 0, v > 0` (used in Lemma 5). -/
theorem phi_le_abs_log {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    phi u v ≤ |u - v| * (1 + max 0 (Real.log (u / v))) := by
  have hmax_nonneg : 0 ≤ max (0 : ℝ) (Real.log (u / v)) := le_max_left _ _
  rcases le_or_gt u v with huv | hvu
  · have habs : |u - v| = v - u := by
      rw [abs_of_nonpos (sub_nonpos.mpr huv)]; ring
    rcases hu.eq_or_lt with rfl | hupos
    · simp only [phi_zero, zero_sub, abs_neg, abs_of_pos hv, zero_div, Real.log_zero, max_self,
        add_zero, mul_one, le_refl]
    · rw [phi_of_pos hupos]
      have hlog_nonpos : Real.log (u / v) ≤ 0 :=
        Real.log_nonpos (div_nonneg hu hv.le) ((div_le_one hv).mpr huv)
      have h1 : phi u v ≤ v - u := by
        rw [phi_of_pos hupos]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hu hlog_nonpos]
      rw [phi_of_pos hupos] at h1
      rw [habs]
      nlinarith
  · have hupos : 0 < u := lt_trans hv hvu
    have habs : |u - v| = u - v := abs_of_pos (sub_pos.mpr hvu)
    have hlog_pos : 0 < Real.log (u / v) := Real.log_pos ((one_lt_div hv).mpr hvu)
    have hmax_eq : max (0 : ℝ) (Real.log (u / v)) = Real.log (u / v) := max_eq_right hlog_pos.le
    rw [phi_of_pos hupos, habs, hmax_eq]
    have hvlog : v * Real.log (u / v) ≤ u - v := by
      have h := Real.log_le_sub_one_of_pos (div_pos hupos hv)
      have hm := mul_le_mul_of_nonneg_left h hv.le
      have heq : v * (u / v - 1) = u - v := by field_simp
      linarith
    nlinarith

/-- Natural-log KL divergence on `Fin k` for a probability vector `p` and positive vector `q`. -/
noncomputable def klNat {k : ℕ} (p q : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, if p i = 0 then 0 else p i * Real.log (p i / q i)

/-- Exact normalization identity and inequality (Eq. (5)):
    for `p ∈ Δ_k` and `w ∈ (0, ∞)^k` with `s = ∑ w_i`,
    `D_KL(p ‖ w/s) = ∑ φ(p_i, w_i) + (log s + 1 - s) ≤ ∑ φ(p_i, w_i)`. -/
theorem klNat_normalization_eq {k : ℕ} (p w : Fin k → ℝ)
    (hp_sum : ∑ i : Fin k, p i = 1) (hw_pos : ∀ i, 0 < w i)
    (hs_pos : 0 < ∑ i : Fin k, w i) :
    let s := ∑ i : Fin k, w i
    klNat p (fun i => w i / s) = (∑ i : Fin k, phi (p i) (w i)) + (Real.log s + 1 - s) := by
  intro s
  unfold klNat
  have hterm : ∀ i : Fin k,
      (if p i = 0 then 0 else p i * Real.log (p i / (w i / s))) =
      phi (p i) (w i) + p i * (Real.log s + 1) - w i := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi, phi]
    · simp only [hpi, ↓reduceIte, phi]
      have h1 : p i / (w i / s) = (p i / w i) * s := by field_simp
      rw [h1, Real.log_mul (div_ne_zero hpi (hw_pos i).ne') hs_pos.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  change (∑ i, phi (p i) (w i)) + (Real.log s + 1) - s =
    (∑ i, phi (p i) (w i)) + (Real.log s + 1 - s)
  ring

theorem klNat_normalization_le {k : ℕ} (p w : Fin k → ℝ)
    (hp_sum : ∑ i : Fin k, p i = 1) (hw_pos : ∀ i, 0 < w i)
    (hs_pos : 0 < ∑ i : Fin k, w i) :
    let s := ∑ i : Fin k, w i
    klNat p (fun i => w i / s) ≤ ∑ i : Fin k, phi (p i) (w i) := by
  intro s
  rw [klNat_normalization_eq p w hp_sum hw_pos hs_pos]
  have hlog : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
  linarith

/-- Two-point generalized KL risk minimum:
    `½(φ(0, v) + φ(1, v)) ≥ (log 2)/2` for all `v > 0`, with equality at `v = 1/2`. -/
theorem two_point_phi_ge {v : ℝ} (hv : 0 < v) :
    Real.log 2 / 2 ≤ (phi 0 v + phi 1 v) / 2 := by
  rw [phi_zero, phi_of_pos zero_lt_one, one_mul, one_div, Real.log_inv]
  have hlog : Real.log (2 * v) ≤ 2 * v - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_mul two_ne_zero hv.ne'] at hlog
  linarith

theorem two_point_phi_eq_half :
    (phi 0 (1 / 2) + phi 1 (1 / 2)) / 2 = Real.log 2 / 2 := by
  rw [phi_zero, phi_of_pos zero_lt_one]
  norm_num
  ring

/-- `1/8 < (log 2) / 4` (Lemma 1(3)). -/
theorem eighth_lt_log_two_div_four : (1 : ℝ) / 8 < Real.log 2 / 4 := by
  have h : Real.log ((1 : ℝ) / 2) < (1 : ℝ) / 2 - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Pointwise bound used in Lemma 1(1) finiteness proof:
    `(max 1 x - h)^2 ≤ (x - h)^2 + 1` for all `x ∈ ℝ, h ≥ 0`. -/
theorem clipped_max_one_sq_le {x h : ℝ} (hh : 0 ≤ h) :
    (max 1 x - h) ^ 2 ≤ (x - h) ^ 2 + 1 := by
  rcases le_or_gt 1 x with hx | hx
  · rw [max_eq_right hx]; linarith
  · rw [max_eq_left hx.le]
    rcases le_or_gt 1 h with hh1 | hh1
    · have : 0 ≤ h - 1 := by linarith
      have : h - 1 ≤ h - x := by linarith
      nlinarith
    · nlinarith

/-- Upper clipping decreases `φ(h, v)` when `0 ≤ h ≤ T < v` (Lemma 1(2)). -/
theorem phi_clip_upper_le {h T v : ℝ} (hh : 0 ≤ h) (hT : 0 < T) (hhT : h ≤ T) (hTv : T ≤ v) :
    phi h T ≤ phi h v := by
  have hv : 0 < v := lt_of_lt_of_le hT hTv
  rcases hh.eq_or_lt with rfl | hhpos
  · simp [hTv]
  · rw [phi_of_pos hhpos, phi_of_pos hhpos]
    have hlog : Real.log (v / T) ≤ v / T - 1 := Real.log_le_sub_one_of_pos (div_pos hv hT)
    have hlog_eq : Real.log (h / T) - Real.log (h / v) = Real.log (v / T) := by
      rw [Real.log_div hhpos.ne' hT.ne', Real.log_div hhpos.ne' hv.ne',
        Real.log_div hv.ne' hT.ne']
      ring
    have h1 : h * Real.log (v / T) ≤ T * (v / T - 1) := by
      have hnonneg : 0 ≤ Real.log (v / T) := Real.log_nonneg ((one_le_div hT).mpr hTv)
      calc h * Real.log (v / T) ≤ T * Real.log (v / T) :=
            mul_le_mul_of_nonneg_right hhT hnonneg
        _ ≤ T * (v / T - 1) := mul_le_mul_of_nonneg_left hlog hT.le
    have h2 : T * (v / T - 1) = v - T := by field_simp
    have h3 : h * Real.log (h / T) - h * Real.log (h / v) = h * Real.log (v / T) := by
      rw [← mul_sub, hlog_eq]
    linarith

/-- Lower clipping increases `φ(h, v)` by at most `η - v ≤ η` when `0 < v ≤ η` (Lemma 1(2)). -/
theorem phi_clip_lower_le {h v η : ℝ} (hh : 0 ≤ h) (hv : 0 < v) (hvη : v ≤ η) :
    phi h η ≤ phi h v + (η - v) := by
  have hη : 0 < η := lt_of_lt_of_le hv hvη
  rcases hh.eq_or_lt with rfl | hhpos
  · simp
  · rw [phi_of_pos hhpos, phi_of_pos hhpos]
    have hlog : Real.log (h / η) ≤ Real.log (h / v) := by
      apply Real.log_le_log (div_pos hhpos hη)
      exact div_le_div_of_nonneg_left hhpos.le hv hvη
    have hmul := mul_le_mul_of_nonneg_left hlog hhpos.le
    linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
