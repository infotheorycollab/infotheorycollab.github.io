import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PlanePair

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open scoped InnerProductSpace ENNReal
open Submodule MeasureTheory Metric Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def roundBit (x z : E) : Bool := decide (0 ≤ ⟪z,x⟫_ℝ)

def disagreeSet (x y : E) := {z | roundBit x z ≠ roundBit y z}

def cutValue (x y : E) := (disagreeSet x y).indicator (fun _ => (1:ℝ))

def cutVolume (x y : E) := ∫ z in ball (0:E) 1, cutValue x y z

theorem cutValue_eq (x y z : E) :
    cutValue x y z = if roundBit x z = roundBit y z then 0 else 1 := by
  by_cases h : roundBit x z = roundBit y z <;> simp [cutValue,Set.indicator,disagreeSet,h]

theorem disagree_measurable (x y : E) : MeasurableSet (disagreeSet x y) := by
  have h (u : E) : MeasurableSet {z | 0 ≤ ⟪z,u⟫_ℝ} :=
    measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable
  have he : disagreeSet x y =
      ({z | 0 ≤ ⟪z,x⟫_ℝ} ∩ {z | 0 ≤ ⟪z,y⟫_ℝ}ᶜ) ∪
      ({z | 0 ≤ ⟪z,x⟫_ℝ}ᶜ ∩ {z | 0 ≤ ⟪z,y⟫_ℝ}) := by
    ext z
    by_cases hx : 0 ≤ ⟪z,x⟫_ℝ <;> by_cases hy : 0 ≤ ⟪z,y⟫_ℝ <;>
      simp [disagreeSet,roundBit,hx,hy]
  rw [he]
  exact ((h x).inter (h y).compl).union ((h x).compl.inter (h y))

theorem cut_integrable (x y : E) : IntegrableOn (cutValue x y) (ball (0:E) 1) := by
  exact (integrableOn_const (C:=(1:ℝ)) measure_ball_lt_top.ne).indicator
    (disagree_measurable x y)

theorem cut_measure (x y : E) :
    cutVolume x y = volume.real (ball (0:E) 1 ∩ disagreeSet x y) := by
  rw [cutVolume,cutValue,setIntegral_indicator (disagree_measurable x y),setIntegral_const]
  simp

theorem ball_mass_pos (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < volume.real (ball (0:E) 1) := by
  exact ENNReal.toReal_pos (measure_ball_pos volume (0:E) zero_lt_one).ne' measure_ball_lt_top.ne

theorem cut_invariant (x y : E) (f : E ≃ₗᵢ[ℝ] E) :
    cutVolume (f x) (f y) = cutVolume x y := by
  have he : f ⁻¹' (ball (0:E) 1 ∩ disagreeSet (f x) (f y)) = ball (0:E) 1 ∩ disagreeSet x y := by
    ext z
    simp [disagreeSet,roundBit,Metric.mem_ball,dist_zero_right,f.inner_map_map]
  rw [cut_measure,cut_measure,measureReal_def,measureReal_def,← he,
    f.measurePreserving.measure_preimage
      (measurableSet_ball.inter (disagree_measurable (f x) (f y))).nullMeasurableSet]

theorem cut_congr {x y u v : E} (hx : ‖x‖ = ‖u‖) (hy : ‖y‖ = ‖v‖)
    (hxy : ⟪x,y⟫_ℝ = ⟪u,v⟫_ℝ) : cutVolume x y = cutVolume u v := by
  obtain ⟨f,rfl,rfl⟩ := pair_isometry hx hy hxy
  exact (cut_invariant _ _ f).symm

theorem ae_not_perpendicular {x : E} (hx : ‖x‖ = 1) :
    ∀ᵐ z ∂(volume : Measure E), ⟪z,x⟫_ℝ ≠ 0 := by
  have h : (ℝ ∙ x)ᗮ ≠ ⊤ := by
    intro he
    have hs : x ∈ (ℝ ∙ x)ᗮ := by rw [he]; trivial
    rw [mem_orthogonal_singleton_iff_inner_left,real_inner_self_eq_norm_sq,hx] at hs
    norm_num at hs
  rw [ae_iff]
  have he : {z : E | ¬ ⟪z,x⟫_ℝ ≠ 0} = ((ℝ ∙ x)ᗮ : Set E) := by
    ext z
    simp [mem_orthogonal_singleton_iff_inner_left]
  rw [he]
  exact Measure.addHaar_submodule volume (ℝ ∙ x)ᗮ h

end
open Lean Elab Command in
run_cmd do
  for result in #[``cut_measure,``cut_invariant,``cut_congr,``ae_not_perpendicular,
    ``cutValue_eq,``disagree_measurable,``cut_integrable,``ball_mass_pos] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open scoped InnerProductSpace ENNReal
open Submodule MeasureTheory Metric Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cut_antipodal (x z : E) (h : ⟪z,x⟫_ℝ ≠ 0) :
    roundBit x z ≠ roundBit (-x) z := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [roundBit,inner_neg_right,not_le.mpr h,h.le]
  · simp [roundBit,inner_neg_right,h.le,not_le.mpr h]

theorem cut_full {x : E} (hx : ‖x‖ = 1) :
    cutVolume x (-x) = volume.real (ball (0:E) 1) := by
  have he : cutValue x (-x) =ᵐ[volume.restrict (ball (0:E) 1)] (fun _ => (1:ℝ)) := by
    filter_upwards [ae_restrict_of_ae (s:=ball (0:E) 1) (ae_not_perpendicular hx)] with z hz
    rw [cutValue_eq,ite_eq_right (cut_antipodal x z hz)]
  rw [cutVolume,integral_congr_ae he,setIntegral_const]
  simp

theorem cut_between {x y v z : E} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : c • v = a • x + b • y) (hxy : roundBit x z = roundBit y z) :
    roundBit x z = roundBit v z := by
  have h := congrArg (fun u : E => ⟪z,u⟫_ℝ) he
  simp only [real_inner_smul_right,inner_add_right] at h
  have hiff : 0 ≤ ⟪z,x⟫_ℝ ↔ 0 ≤ ⟪z,y⟫_ℝ := by simpa [roundBit] using hxy
  by_cases hx : 0 ≤ ⟪z,x⟫_ℝ
  · have hv : 0 ≤ ⟪z,v⟫_ℝ := by
      apply nonneg_of_mul_nonneg_right _ hc
      rw [h]
      exact add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le (hiff.mp hx))
    simp [roundBit,hx,hv]
  · have hv : ¬ 0 ≤ ⟪z,v⟫_ℝ := by
      intro hv
      have hn := add_neg (mul_neg_of_pos_of_neg ha (lt_of_not_ge hx))
        (mul_neg_of_pos_of_neg hb (lt_of_not_ge (mt hiff.mpr hx)))
      exact hn.not_ge (h ▸ mul_nonneg hc.le hv)
    simp [roundBit,hx,hv]

theorem cut_arc_split {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ π)
    (z : E) (hz : ⟪z,x⟫_ℝ ≠ 0) :
    cutValue x (planePoint x y (a+b)) z =
      cutValue x (planePoint x y a) z + cutValue (planePoint x y a) (planePoint x y (a+b)) z := by
  rcases ha.eq_or_lt with ha|ha
  · simp [← ha,plane_zero,cutValue_eq]
  rcases hb.eq_or_lt with hb|hb
  · simp [← hb,cutValue_eq]
  have h : roundBit x z = roundBit (planePoint x y (a+b)) z →
      roundBit x z = roundBit (planePoint x y a) z := by
    rcases hab.eq_or_lt with he|hlt
    · rw [he,plane_pi]
      exact fun e => False.elim (cut_antipodal x z hz e)
    · exact cut_between (sin_pos_of_pos_of_lt_pi hb (by linarith))
        (sin_pos_of_pos_of_lt_pi ha (by linarith))
        (sin_pos_of_pos_of_lt_pi (by linarith) hlt) (plane_split x y a b)
  simp only [cutValue_eq]
  generalize roundBit x z = X at *
  generalize roundBit (planePoint x y a) z = Y at *
  generalize roundBit (planePoint x y (a+b)) z = Z at *
  cases X <;> cases Y <;> cases Z <;> simp_all

end
open Lean Elab Command in
run_cmd do
  for result in #[``cut_full,``cut_between,``cut_arc_split,``cut_antipodal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open scoped InnerProductSpace ENNReal
open Submodule MeasureTheory Metric Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cut_additive {x y : E} (h : PlanePair x y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ π) :
    cutVolume x (planePoint x y (a+b)) =
      cutVolume x (planePoint x y a) + cutVolume x (planePoint x y b) := by
  have hshift : cutVolume (planePoint x y a) (planePoint x y (a+b)) =
      cutVolume x (planePoint x y b) := by
    apply cut_congr ((plane_unit h a).trans h.left.symm)
      ((plane_unit h (a+b)).trans (plane_unit h b).symm)
    conv_rhs => lhs; rw [← plane_zero x y]
    rw [plane_inner h,plane_inner h,show a-(a+b)=0-b by ring]
  rw [← hshift,cutVolume,cutVolume,cutVolume,← integral_add (cut_integrable _ _) (cut_integrable _ _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s:=ball (0:E) 1) (ae_not_perpendicular h.left)] with z hz
  exact cut_arc_split ha hb hab z hz

theorem cut_angle {x y : E} (h : PlanePair x y) :
    AngularMass (fun t => cutVolume x (planePoint x y t) / volume.real (ball (0:E) 1)) := by
  constructor
  · intro t _ _
    rw [cut_measure]
    exact div_nonneg measureReal_nonneg (ball_mass_pos E).le
  · rw [plane_pi,cut_full h.left,div_self (ball_mass_pos E).ne']
  · intro a b ha hb hab
    rw [cut_additive h ha hb hab,add_div]

theorem cut_probability {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hl : -1 < ⟪x,y⟫_ℝ) (hu : ⟪x,y⟫_ℝ < 1) :
    cutVolume x y = volume.real (ball (0:E) 1) * (arccos ⟪x,y⟫_ℝ / π) := by
  let t := arccos ⟪x,y⟫_ℝ
  have ht₀ : 0 < t := arccos_pos.mpr hu
  have ht₁ : t < π := arccos_lt_pi.mpr hl
  have he : ⟪x,y⟫_ℝ = cos t := (cos_arccos hl.le hu.le).symm
  obtain ⟨v,hv,hp⟩ := plane_of_inner hx hy ht₀ ht₁ he
  have h := (cut_angle hv).formula ht₀.le ht₁.le
  rw [hp,div_eq_iff (ball_mass_pos E).ne'] at h
  exact h.trans (mul_comm _ _)

end
open Lean Elab Command in
run_cmd do
  for result in #[``cut_additive,``cut_angle,``cut_probability] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
