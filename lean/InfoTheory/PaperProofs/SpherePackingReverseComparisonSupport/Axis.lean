import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Geometry
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Round
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Metric
open scoped Pointwise

variable {m : ℕ} {a t : ℝ}

def axialSplit (m : ℕ) : E (m+1) ≃ₗᵢ[ℝ] H m :=
  ((stdOrthonormalBasis ℝ (H m)).reindex (finCongr (dimH m))).repr.symm

def axis (m : ℕ) (d : ℝ) : H m := WithLp.toLp 2 (d,0)

theorem align (x : E (m+1)) :
    ∃ T : E (m+1) ≃ₗᵢ[ℝ] H m, T x = axis m ‖x‖ := by
  let f := axialSplit m
  have he : ‖f x‖ = ‖axis m ‖x‖‖ := by
    rw [f.norm_map, ← sq_eq_sq₀ (by positivity) (by positivity),
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖x‖^2 = ‖(‖x‖:ℝ)‖^2 + ‖(0:E m)‖^2
    simp
  exact ⟨f.trans (Submodule.span ℝ {f x - axis m ‖x‖})ᗮ.reflection,Submodule.reflection_sub he⟩

def orientedCap (m : ℕ) (t : ℝ) : Set (H m) := WithLp.ofLp ⁻¹' capSet m t

theorem oriented_volume [NeZero m] (ht' : t < 1) :
    volume.real (orientedCap m t) = cap (m+1) t * v (m+1) := by
  rw [orientedCap, Measure.real, (WithLp.volume_preserving_ofLp ℝ (E m)).measure_preimage
    (show MeasurableSet (capSet m t) by unfold capSet; measurability).nullMeasurableSet]
  exact (div_eq_iff (v_pos (m+1)).ne').mp (cap_volume ht')

theorem in_cap {x z : E (m+1)} (ha : 0 < a) (ht : 0 ≤ t) (hx : ‖x‖ ≤ 1)
    (hz : ‖z‖ < 1) (ho : radius a t < ‖x + (2*a) • z‖)
    (T : E (m+1) ≃ₗᵢ[ℝ] H m) (he : T x = axis m ‖x‖) :
    T z ∈ orientedCap m t := by
  have h₁ : ((T z).fst)^2 + ‖(T z).snd‖^2 < 1 := by
    have hh := WithLp.prod_norm_sq_eq_of_L2 (T z)
    rw [T.norm_map, Real.norm_eq_abs, sq_abs] at hh
    nlinarith [norm_nonneg z]
  refine ⟨?_,h₁⟩
  change t < (T z).fst
  rw [radius, sqrt_lt' (by exact lt_of_le_of_lt (sqrt_nonneg _) ho),
    ← T.norm_map (x + _), T.map_add, T.map_smul, he, WithLp.prod_norm_sq_eq_of_L2] at ho
  change 1+4*a^2+4*a*t < ‖‖x‖+2*a*(T z).fst‖^2 + ‖(0:E m)+(2*a) • (T z).snd‖^2 at ho
  rw [Real.norm_eq_abs, sq_abs, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at ho
  by_contra! hn
  have hh := (mul_le_mul_of_nonneg_left hn (norm_nonneg x)).trans (mul_le_of_le_one_left ht hx)
  nlinarith [mul_lt_mul_of_pos_left h₁ (by positivity : 0 < 4*a^2),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*a), norm_nonneg x]

theorem outside_bound [NeZero m] {x : E (m+1)} (ha : 0 < a)
    (ht : 0 ≤ t) (ht' : t < 1) (hx : ‖x‖ ≤ 1) :
    volume.real (ball x (2*a) \ closedBall 0 (radius a t)) ≤
    (2*a)^(m+1) * (cap (m+1) t * v (m+1)) := by
  obtain ⟨T,he⟩ := align x
  let U := T ⁻¹' orientedCap m t
  have hu : MeasurableSet (orientedCap m t) :=
    (show MeasurableSet (capSet m t) by unfold capSet; measurability).preimage
      (WithLp.volume_preserving_ofLp ℝ (E m)).measurable
  have hp : volume U = volume (orientedCap m t) :=
    T.measurePreserving.measure_preimage hu.nullMeasurableSet
  have hf : volume U ≠ ⊤ := by
    apply measure_ne_top_of_subset _ (show volume (ball (0:E (m+1)) 1) ≠ ⊤ from measure_ball_lt_top.ne)
    intro z hz
    rw [mem_ball,dist_zero_right, ← T.norm_map, ← sq_lt_sq₀ (by positivity) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, one_pow]
    exact hz.2
  have hmul : 0 < 2*a := by positivity
  let W := (fun y => -x+y) ⁻¹' ((2*a) • U)
  have hw : volume W = ENNReal.ofReal ((2*a)^(m+1)) * volume U := by
    unfold W
    rw [measure_preimage_add, Measure.addHaar_smul_of_nonneg volume hmul.le,
      finrank_euclideanSpace_fin]
  have hwf : volume W ≠ ⊤ := by rw [hw]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hs : ball x (2*a) \ closedBall 0 (radius a t) ⊆ W := by
    rintro y ⟨hy,ho⟩
    rw [mem_ball,dist_eq_norm] at hy
    rw [mem_closedBall,dist_zero_right,not_le] at ho
    let z := (2*a)⁻¹ • (y-x)
    have hz : ‖z‖ < 1 := by
      unfold z
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hmul), inv_mul_lt_iff₀ hmul, mul_one]
      exact hy
    have hy' : (2*a) • z = y-x := smul_inv_smul₀ hmul.ne' _
    have hn : radius a t < ‖x+(2*a) • z‖ := by rw [hy',show x+(y-x)=y by abel]; exact ho
    exact ⟨z,in_cap ha ht hx hz hn T he,by change (2*a) • z = -x+y; rw [hy']; abel⟩
  apply (measureReal_mono hs hwf).trans_eq
  rw [Measure.real, hw, hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← oriented_volume ht']
  rfl

open Lean in
run_cmd do
  for result in [``align, ``oriented_volume, ``in_cap, ``outside_bound] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
