import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gamma weight localization on compact fractional interiors

The upper normalization point and the lower cutoff depend on the target
interval. Finitely many peak positions give a common positive weight exponent
on the whole interval and negative exponents near both ends.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Logarithmic profile of a gamma weight normalized at the fraction `p`. -/
noncomputable def fractionalGammaHeight (p θ x : ℝ) : ℝ :=
  Real.log (x / p) + (p - x) / θ

theorem fractionalGammaHeight_sub_center {p θ x : ℝ}
    (hp : 0 < p) (hθ : 0 < θ) (hx : 0 < x) :
    fractionalGammaHeight p θ x - fractionalGammaHeight p θ θ =
      Real.log (x / θ) - (x / θ - 1) := by
  unfold fractionalGammaHeight
  rw [Real.log_div hx.ne' hp.ne', Real.log_div hθ.ne' hp.ne', Real.log_div hx.ne' hθ.ne']
  field_simp [hθ.ne']
  ring

theorem fractionalGammaHeight_at_center_pos {p θ : ℝ} (hθ : 0 < θ) (hθp : θ < p) :
    0 < fractionalGammaHeight p θ θ := by
  have hp := hθ.trans hθp
  have hratio : 1 < p / θ := (one_lt_div hθ).mpr hθp
  have hlog := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hratio) hratio.ne'
  rw [Real.log_div hp.ne' hθ.ne'] at hlog
  unfold fractionalGammaHeight
  rw [Real.log_div hθ.ne' hp.ne', sub_div, div_self hθ.ne']
  linarith

private theorem fractionalGammaHeight_center_antitone {θ b p : ℝ}
    (hθ : 0 < θ) (hθb : θ ≤ b) (hbp : b ≤ p) :
    fractionalGammaHeight p b b ≤ fractionalGammaHeight p θ θ := by
  have hb := hθ.trans_le hθb
  have hp := hb.trans_le hbp
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb hθ)
  rw [Real.log_div hb.ne' hθ.ne'] at hlog
  have hdiff : p / θ - p / b - (b / θ - 1) = (p - b) * (b - θ) / (b * θ) := by
    field_simp [hθ.ne', hb.ne']
  have hineq : b / θ - 1 ≤ p / θ - p / b :=
    sub_nonneg.mp (hdiff ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr hbp) (sub_nonneg.mpr hθb))
      (mul_pos hb hθ).le)
  unfold fractionalGammaHeight
  rw [Real.log_div hb.ne' hp.ne', Real.log_div hθ.ne' hp.ne',
    sub_div p b b, div_self hb.ne', sub_div p θ θ, div_self hθ.ne']
  linarith

/-- A finite family of peaks provides a uniform positive height over `[a,b]`. -/
theorem fractionalGammaHeight_finite_cover {a b p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbp : b < p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ centers : Finset (Icc a b),
      ∀ x ∈ Icc a b, ∃ θ ∈ centers, ε ≤ fractionalGammaHeight p θ x := by
  classical
  have hb := ha.trans_le hab
  have hp := hb.trans hbp
  let δ := fractionalGammaHeight p b b
  have hδ : 0 < δ := fractionalGammaHeight_at_center_pos hb hbp
  let U (θ : Icc a b) := Ioi (0 : ℝ) ∩ {x | δ / 2 < fractionalGammaHeight p θ x}
  have hopen (θ : Icc a b) : IsOpen (U θ) := by
    have hcont : ContinuousOn (fractionalGammaHeight p θ) (Ioi (0 : ℝ)) := by
      unfold fractionalGammaHeight
      exact ((continuous_id.div_const p).continuousOn.log
        (fun x hx => (div_pos hx hp).ne')).add
        ((continuous_const.sub continuous_id).div_const (θ : ℝ)).continuousOn
    exact hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hcover : Icc a b ⊆ ⋃ θ, U θ := by
    intro x hx
    have hx0 := ha.trans_le hx.1
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, hx0, ?_⟩
    exact (half_lt_self hδ).trans_le (fractionalGammaHeight_center_antitone hx0 hx.2 hbp.le)
  obtain ⟨centers, hcenters⟩ := isCompact_Icc.elim_finite_subcover U hopen hcover
  refine ⟨δ / 2, by positivity, centers, fun x hx => ?_⟩
  obtain ⟨θ, hθ⟩ := mem_iUnion.mp (hcenters hx)
  obtain ⟨hmem, hheight⟩ := mem_iUnion.mp hθ
  exact ⟨θ, hmem, hheight.2.le⟩

/-- A positive lower bound for the logarithmic profile survives rounding
the gamma order to a natural number. -/
theorem fractionalGammaHeight_weight_lower {p θ x ε t : ℝ}
    (hε : 0 < ε) (ht : 2 ≤ t) (hx : ε ≤ fractionalGammaHeight p θ x) :
    Real.exp (ε * t) ≤ Real.exp (2 * ((Nat.floor t : ℕ) : ℝ) * fractionalGammaHeight p θ x) := by
  have hfloor : t ≤ 2 * ((Nat.floor t : ℕ) : ℝ) := by
    linarith [Nat.lt_floor_add_one t]
  apply Real.exp_le_exp.mpr
  rw [mul_comm ε t]
  exact mul_le_mul hfloor hx hε.le (by positivity)

/-- The height at the upper endpoint bounds a count segment to the
right of the peak, and is positive below the normalization point. -/
theorem fractionalGammaHeight_right_segment_lower {p θ b x : ℝ}
    (hθ : 0 < θ) (hθx : θ ≤ x) (hxb : x ≤ b) (hbp : b < p) :
    0 < fractionalGammaHeight p θ b ∧
    fractionalGammaHeight p θ b ≤ fractionalGammaHeight p θ x := by
  have hx := hθ.trans_le hθx
  have hb := hx.trans_le hxb
  have hp := hb.trans hbp
  simp only [fractionalGammaHeight, Real.log_div hb.ne' hp.ne', Real.log_div hx.ne' hp.ne']
  constructor
  · have hratio : 1 < p / b := (one_lt_div hb).mpr hbp
    have hlog := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hratio) hratio.ne'
    have hdiff : p / b - 1 = (p - b) / b := by rw [sub_div, div_self hb.ne']
    rw [Real.log_div hp.ne' hb.ne', hdiff] at hlog
    have hlinear : (p - b) / b ≤ (p - b) / θ :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hbp.le) hθ (hθx.trans hxb)
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb hx)
    have hdiff : b / x - 1 = (b - x) / x := by rw [sub_div, div_self hx.ne']
    rw [Real.log_div hb.ne' hx.ne', hdiff] at hlog
    have hlinear : (b - x) / x ≤ (b - x) / θ :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxb) hθ hθx
    have hpart : (p - x) / θ - (p - b) / θ = (b - x) / θ := by
      rw [← sub_div]
      congr 1
      ring
    linarith

/-- The lower cutoff can be placed below the interior so that every profile
has height at most `-1` below it. -/
theorem fractionalGammaHeight_left_cutoff {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    ∃ d : ℝ, 0 < d ∧ d < a ∧
      ∀ θ : ℝ, a ≤ θ → ∀ x : ℝ, 0 < x → x ≤ d → fractionalGammaHeight p θ x ≤ -1 := by
  let d := min (a / 2) (p * Real.exp (-1 - p / a))
  refine ⟨d, lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (half_lt_self ha),
    fun θ hθ x hx hxd => ?_⟩
  have hθ0 := ha.trans_le hθ
  have hlog : Real.log (x / p) ≤ -1 - p / a := by
    rw [Real.log_le_iff_le_exp (div_pos hx hp), div_le_iff₀ hp]
    simpa only [mul_comm] using hxd.trans (min_le_right _ _)
  have hlinear : (p - x) / θ ≤ p / a :=
    (div_le_div_of_nonneg_right (by linarith) hθ0.le).trans
      (div_le_div_of_nonneg_left hp.le ha hθ)
  unfold fractionalGammaHeight
  linarith

/-- A cutoff above the normalization point gives a uniform negative height. -/
theorem fractionalGammaHeight_right_cutoff {b p r θ x : ℝ}
    (hθ : 0 < θ) (hθb : θ ≤ b) (hbp : b < p) (hpr : p < r) (hrx : r ≤ x) :
    fractionalGammaHeight p θ x ≤ -((r - p) * (1 / b - 1 / p)) := by
  have hb := hθ.trans_le hθb
  have hp := hb.trans hbp
  have hx := hp.trans (hpr.trans_le hrx)
  have hcoef : 1 / b - 1 / p ≤ 1 / θ - 1 / p :=
    sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one hθ hθb) _
  have hcoef0 : 0 ≤ 1 / b - 1 / p :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hb hbp.le)
  have hmul : (r - p) * (1 / b - 1 / p) ≤ (x - p) * (1 / θ - 1 / p) :=
    mul_le_mul (sub_le_sub_right hrx _) hcoef hcoef0 (sub_nonneg.mpr (hpr.le.trans hrx))
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hp)
  have heq : x / p - 1 + (p - x) / θ = -((x - p) * (1 / θ - 1 / p)) := by
    field_simp [hp.ne', hθ.ne']
    ring
  unfold fractionalGammaHeight
  linarith

run_cmd do
  for declaration in #[``fractionalGammaHeight_sub_center, ``fractionalGammaHeight_at_center_pos,
      ``fractionalGammaHeight_finite_cover, ``fractionalGammaHeight_weight_lower,
      ``fractionalGammaHeight_right_segment_lower,
      ``fractionalGammaHeight_left_cutoff,
      ``fractionalGammaHeight_right_cutoff] do
    let extra := (← Lean.collectAxioms declaration).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
