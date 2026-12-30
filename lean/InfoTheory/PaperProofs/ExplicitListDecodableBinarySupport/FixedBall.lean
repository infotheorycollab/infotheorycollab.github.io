import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedTilt

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]

lemma scalar_estimate {θ n u t d w z : ℝ} (ht : 0 ≤ θ) (hn : 0 < n) (hu : 0 < u)
    (hb : n*(d+u) ≤ t) :
    let D := (n*u)^2
    let M := exp (n*(z+θ*(d-u)))
    let a := exp (-θ*w-n*z)
    D*a ≤ a*(w-n*d)^2 + (if w ≤ t then D/M else 0) := by
  dsimp
  have h := mul_pos hn hu
  by_cases hw : (w-n*d)^2 < (n*u)^2
  · have h1 : n*(d-u) ≤ w := by nlinarith [sq_lt_sq.mp hw,abs_of_pos h,neg_le_abs (w-n*d)]
    have h2 : w ≤ t := by nlinarith [sq_lt_sq.mp hw,abs_of_pos h,le_abs_self (w-n*d)]
    rw [if_pos h2]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_one_div,one_div,← exp_neg]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h1 ht]))
      (sq_nonneg _)
  · rw [mul_comm]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_of_not_gt hw) (exp_pos _).le) ?_
    split <;> positivity

lemma volume_bound (w : X → ℝ) {θ u t : ℝ} (ht : 0 ≤ θ) (hu : 0 < u)
    (hn : 0 < (Fintype.card I : ℝ))
    (hk : 2*bound w θ ≤ (Fintype.card I : ℝ)*u^2)
    (hb : (Fintype.card I : ℝ)*(mean w θ+u) ≤ t) :
    exp ((Fintype.card I : ℝ)*(log (Z w θ)+θ*(mean w θ-u)))/2 ≤
      ((ball I w t).card : ℝ) := by
  let n := (Fintype.card I : ℝ)
  let D := (n*u)^2
  let M := exp (n*(log (Z w θ)+θ*(mean w θ-u)))
  have hs (x : I → X) : D*mass (law w θ) x ≤
      mass (law w θ) x*(cost w x-n*mean w θ)^2 + (if cost w x ≤ t then D/M else 0) := by
    rw [prod_law]
    exact scalar_estimate ht hn hu hb
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hs x)
  rw [← Finset.mul_sum,mass_total (total w θ),mul_one,Finset.sum_add_distrib,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at h
  have hv : n * bound w θ ≤ D/2 := by
    dsimp [D,n]; nlinarith [mul_le_mul_of_nonneg_left hk hn.le]
  have h' : D ≤ n * bound w θ + ((ball I w t).card : ℝ)*(D/M) :=
    h.trans (add_le_add_left (moment_bound w θ) _)
  have hM : 0 < M := exp_pos _
  have hD : 0 < D := by unfold D n; positivity
  change M/2 ≤ _
  apply le_of_mul_le_mul_right _ (div_pos hD hM)
  rw [show M/2*(D/M) = D/2 by field_simp]
  linarith


open Lean in
run_cmd do
  for n in #[``scalar_estimate, ``volume_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
