import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.StationaryTest

/-! A bounded potential turns the root derivative into a bounded functional in the uniform quadratic norm. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Stretch

theorem pair_energy (D : Word n → Word n → ℂ) (g : Word (n+n) → ℂ)
    (hg : ∀ i j, g (Fin.append i j) = D i j) : energy D = rms g ^ 2 := by
  rw [energy,rms_sq,← Equiv.sum_comp (joinEquiv n n),Fintype.sum_prod_type]
  simp only [rms_sq,joinEquiv,Equiv.coe_fn_mk,← sum_div,div_div,hg]
  simp [Word,pow_add]

theorem tested_bound {v : Word n → ℂ} (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    {a : ℝ} (ha : ∀ i, ‖v i‖ ≤ a) (g : Word n → ℂ) :
    ‖tested v g‖ ≤ 4 * exp (n*a) * (n * rms g) := by
  let f := fun x => Complex.exp (sweep v x) * sweep g x
  have hf : rms f ≤ exp (n*a) * rms (sweep g) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (exp_pos _).le (rms_nonneg _))
    rw [rms_sq,mul_pow,rms_sq,← mul_div_assoc,mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
    intro x _
    have hh : (sweep v x).re ≤ n*a := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      refine (sum_le_sum (g := fun _ => a) (fun _ _ => ha _)).trans ?_
      simp
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold f
    rw [norm_mul,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hh) (norm_nonneg _)
  have ht := sweep_norm g (by norm_num : (1:ℝ) ≤ 2)
  rw [two_norm,two_norm] at ht
  refine (sandwich_bound hv (insertion v g)).trans ?_
  rw [pair_energy (insertion v g) f (fun _ _ => rfl),Real.sqrt_sq (rms_nonneg _),mul_assoc 4]
  exact mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left ht (exp_pos _).le))
    (by norm_num)

open Lean in
run_cmd do
  for nm in #[``pair_energy,``tested_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
