import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.QuadraticStein

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (A : Form ι) (p : Bias ι)

theorem interp_deriv (C D : ℝ → ℝ) (hC : ∀ z, HasDerivAt C (D z) z)
    (f : Outcome ι → ℝ) (v t : ℝ) :
    HasDerivAt (fun u => exp (v*(u^2-1)/2)*avg p (fun y => C (u*f y)))
      (exp (v*(t^2-1)/2)*(avg p (fun y => f y * D (t*f y)) +
        v*t*avg p (fun y => C (t*f y)))) t := by
  have h := (((((hasDerivAt_id' t).pow 2).sub_const 1).const_mul v).div_const 2).exp
  have hm : HasDerivAt (fun u => avg p (fun y => C (u*f y)))
      (avg p (fun y => f y * D (t*f y))) t := by
    unfold avg
    apply HasDerivAt.fun_sum (A := fun y u => weight p y * C (u*f y))
    intro y _
    apply HasDerivAt.const_mul
    convert (hC (t*f y)).comp t ((hasDerivAt_id' t).mul_const (f y)) using 1
    · rfl
    · ring
  convert h.mul hm using 1
  simp only [Pi.pow_apply]
  ring

theorem energy_nonneg : 0 ≤ energy A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem phase_limit_error {R ρ : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ∑ j, |A.c i j| ≤ R)
    (hr0 : 0 ≤ ρ) (hr : ∀ i, |p.r i| ≤ ρ)
    {C D : ℝ → ℝ} (hC : ∀ z, HasDerivAt C (D z) z) (hD : ∀ z, HasDerivAt D (-C z) z)
    (hL : ∀ x y, |C x-C y| ≤ |x-y|) (hB : ∀ x, |C x| ≤ 1) :
    |avg p (fun y => C (Z A p y)) - exp (-(energy A/2)/2)*C 0| ≤
      3/2*(ρ+8*R)*energy A := by
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |exp (energy A/2*(t^2-1)/2)*(avg p (fun y => Z A p y * D (t*Z A p y)) +
        energy A/2*t*avg p (fun y => C (t*Z A p y)))| ≤ 3/2*(ρ+8*R)*energy A := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (show energy A/2*(t^2-1)/2 ≤ 0 by
        have : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (energy_nonneg A) (by norm_num)) (sub_nonpos.mpr this)) (by norm_num))))
    exact quadratic_phase A p hR0 hR hr0 hr hD hL hB ht
  have h := Bridge.unit_mvt (interp_deriv p C D hC (Z A p) (energy A/2)) hderiv
  simpa [avg_const] using h

theorem avg_second (f : Outcome ι → ℝ) :
    avg p (fun y => |f y|)^2 ≤ avg p (fun y => (f y)^2) := by
  let m := avg p (fun y => |f y|)
  have h : avg p (fun y => 2*m*|f y| - m^2) ≤ avg p (fun y => (f y)^2) :=
    avg_mono p fun y => by nlinarith [sq_nonneg (|f y| - m),sq_abs (f y)]
  rw [avg_sub,avg_mul,avg_const] at h
  change 2*m*m-m^2 ≤ _ at h
  change m^2 ≤ _
  linarith

noncomputable def statistic (y : Outcome ι) := quad A (fun i => sign (y i)) - quad A p.r

theorem expansion (y : Outcome ι) :
    statistic A p y - Z A p y = dot (field A p.r) (X p y) := by
  have he (i : ι) : sign (y i) = X p y i + p.r i := by simp [X]
  have h1 : dot (fun i => sign (y i)) (field A (fun i => sign (y i))) =
      dot (X p y) (field A (X p y)) + dot (X p y) (field A p.r) +
      dot p.r (field A (X p y)) + dot p.r (field A p.r) := by
    simp only [he,dot,field,mul_add,add_mul,Finset.sum_add_distrib]
    ring
  have h2 : dot (field A p.r) (X p y) = dot (X p y) (field A p.r) :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  unfold statistic Z quad
  rw [h1,h2,dot_symm A p.r (X p y)]
  ring

run_cmd do
  for result in #[``interp_deriv, ``energy_nonneg, ``phase_limit_error, ``avg_second, ``expansion] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
