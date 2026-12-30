import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileKnots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}
open MeasureTheory

/-- Coefficients in the orthonormal basis 1, √3 (2t-1) on each lag interval. -/
noncomputable def coeff (l r : ℝ) (k : Bool) : ℝ :=
  if k then (l+r)/2 else (r-l)/√12

theorem linear_integral (l r : ℝ) :
    (∫ t in (0:ℝ)..1, ((1-t)*l+t*r)^2) = (l^2+l*r+r^2)/3 := by
  let f (t : ℝ) := t*l^2+t^2*(l*(r-l))+t^3*((r-l)^2/3)
  have hd (t : ℝ) : HasDerivAt f (((1-t)*l+t*r)^2) t := by
    have h := hasDerivAt_id' t
    convert (((h.mul_const (l^2)).add ((h.pow 2).mul_const (l*(r-l)))).add
      ((h.pow 3).mul_const ((r-l)^2/3))) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t : ℝ => ((1-t)*l+t*r)^2)).intervalIntegrable _ _)]
  unfold f
  ring

theorem coeff_sq (l r : ℝ) :
    (∑ k, coeff l r k ^ 2) = (∫ t in (0:ℝ)..1, ((1-t)*l+t*r)^2) := by
  rw [linear_integral,Fintype.sum_bool]
  simp only [coeff,if_true,Bool.false_eq_true,if_false,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
  ring

abbrev Plane (b m : ℕ) := EuclideanSpace ℝ (Fin b × Fin (m+1) × Bool)

noncomputable def signal (δ s : ℝ) (P : Space b m) : Plane b m :=
  WithLp.toLp 2 fun a => √(δ*s) * coeff (knot (P a.1) a.2.1.castSucc)
    (knot (P a.1) a.2.1.succ) a.2.2

theorem signal_continuous (δ s : ℝ) : Continuous (signal (b := b) (m := m) δ s) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  rintro ⟨i,j,k⟩
  have hl := (knot_continuous j.castSucc).comp (continuous_apply (A := fun _ : Fin b => Cell m) i)
  have hr := (knot_continuous j.succ).comp (continuous_apply (A := fun _ : Fin b => Cell m) i)
  cases k
  · exact continuous_const.mul ((hr.sub hl).div_const _)
  · exact continuous_const.mul ((hl.add hr).div_const _)

theorem signal_sq {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (P : Space b m) :
    ‖signal δ s P‖^2 = ∑ i, ∑ j, δ*s*(∫ t in (0:ℝ)..1, interpolate (P i) j t ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [signal,WithLp.ofLp_toLp,mul_pow,sq_sqrt (mul_nonneg hδ hs),← Finset.mul_sum,coeff_sq,
    interpolate]

theorem lag_norm (P : Cell m) (j : Fin (m+1)) :
    (∫ t in (0:ℝ)..1, interpolate P j t ^ 2) ≤ 1 := by
  unfold interpolate
  rw [linear_integral]
  let l := knot P j.castSucc
  let r := knot P j.succ
  have hl : |l| ≤ 1 := knot_bound _ _
  have hr : |r| ≤ 1 := knot_bound _ _
  have ha : l^2 ≤ 1 := by nlinarith [sq_abs l,abs_nonneg l]
  have hb : r^2 ≤ 1 := by nlinarith [sq_abs r,abs_nonneg r]
  change (l^2+l*r+r^2)/3 ≤ 1
  nlinarith [sq_nonneg (l-r)]

theorem signal_bound {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (P : Space b m) :
    ‖signal δ s P‖ ≤ √((b*δ)*((m+1)*s)) := by
  apply Real.le_sqrt_of_sq_le
  rw [signal_sq hδ hs]
  refine le_trans (b := ∑ _i : Fin b, ∑ _j : Fin (m+1), δ*s) ?_ ?_
  · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      mul_le_of_le_one_right (mul_nonneg hδ hs) (lag_norm _ _)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

theorem coeff_sub (l r a c : ℝ) (k : Bool) :
    coeff l r k - coeff a c k = coeff (l-a) (r-c) k := by
  cases k <;> simp [coeff] <;> ring

theorem signal_distance {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (P Q : Space b m) :
    ‖signal δ s P - signal δ s Q‖^2 =
      ∑ i, ∑ j, δ*s*(∫ t in (0:ℝ)..1, (interpolate (P i) j t - interpolate (Q i) j t)^2) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [signal,PiLp.sub_apply,WithLp.ofLp_toLp,← mul_sub,coeff_sub,mul_pow,
    sq_sqrt (mul_nonneg hδ hs),← Finset.mul_sum,coeff_sq,interpolate]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

run_cmd do
  for result in #[``linear_integral, ``coeff_sq, ``signal_continuous, ``signal_sq, ``lag_norm, ``signal_bound, ``coeff_sub, ``signal_distance] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
