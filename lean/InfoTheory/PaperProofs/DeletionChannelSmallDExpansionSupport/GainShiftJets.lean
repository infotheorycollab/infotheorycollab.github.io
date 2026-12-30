import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainShift

/-! Extract shortened run coefficients from a finite list of contributing input lengths. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Singular (coeff_add)
open Gevrey

theorem monomial_coeff (c : ℂ) (k m : ℕ) :
    coefficient (fun z => c*z^k) m = if m=k then c else 0 := by
  rw [coefficient,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  split
  · subst m
    have hp : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  · ring

def shiftedCoeff (a : Direction) (n k j m : ℕ) : ℂ :=
  (1/2:ℂ)^j * (k+j).choose k *
    ((if m=j then 1 else 0) + (if m=j+1 then (centered center (j+n):ℂ) else 0) +
      (if m=j+2 then (a.val (j+n):ℂ) else 0))

theorem shiftTerm_coeff (a : Direction) (n k j m : ℕ) :
    coefficient (shiftTerm a n k j) m = shiftedCoeff a n k j m := by
  let c := (1/2:ℂ)^j * (k+j).choose k
  let f := fun z : ℂ => c*z^j
  let g := fun z : ℂ => (c*centered center (j+n))*z^(j+1)
  let h := fun z : ℂ => (c*a.val (j+n))*z^(j+2)
  have he : shiftTerm a n k j = f+g+h := by
    ext z : 1
    simp only [shiftTerm,tiltScore,Pi.add_apply,f,g,h,c,fairRun]
    push_cast
    rw [show j+n+1 = j+(n+1) by omega,pow_add (1/2:ℂ) j (n+1)]
    have hh : (2:ℂ)^(n+1)*(1/2:ℂ)^(n+1) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (z^j * ((k+j).choose k:ℂ) * (1/2:ℂ)^j *
      (1+z*((centered center (j+n):ℂ)+z*(a.val (j+n):ℂ)))) * hh
  have hf : AnalyticAt ℂ f 0 := by unfold f; fun_prop
  have hg : AnalyticAt ℂ g 0 := by unfold g; fun_prop
  have hh : AnalyticAt ℂ h 0 := by unfold h; fun_prop
  rw [he,coeff_add (hf.add hg) hh,coeff_add hf hg]
  unfold f g h
  rw [monomial_coeff,monomial_coeff,monomial_coeff,shiftedCoeff]
  unfold c
  split_ifs <;> ring

theorem shifted_coeff (a : Direction) (n k m : ℕ) :
    coefficient (shifted a n k) m = ∑ j ∈ range (m+1), shiftedCoeff a n k j m := by
  rw [← ((shifted_series a n k).2 m).tsum_eq]
  simp_rw [shiftTerm_coeff]
  apply tsum_eq_sum
  intro j hj
  rw [mem_range] at hj
  simp [shiftedCoeff,show m ≠ j by omega,show m ≠ j+1 by omega,show m ≠ j+2 by omega]

open Lean in
run_cmd do
  for nm in #[``monomial_coeff,``shiftTerm_coeff,``shifted_coeff] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
