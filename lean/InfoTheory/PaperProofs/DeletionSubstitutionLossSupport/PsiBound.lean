import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Psi
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Scalar

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
open Real
open MeasureTheory

theorem term_closed (k : ℕ) :
    term k = (-1:ℝ)^k * 3^(k+1) * Gamma (1+((k+1:ℕ):ℝ)/2) /
      (2^(k+1) * (k+2).factorial) := by
  let s := (((k+1:ℕ):ℝ)+1)/2
  have he : s+1/2 = 1+((k+1:ℕ):ℝ)/2 := by unfold s; ring
  have hd : 2*s = ((k+1:ℕ):ℝ)+1 := by unfold s; ring
  have hp := Gamma_mul_Gamma_add_half s
  rw [he,hd,Gamma_nat_eq_factorial,show 1-(((k+1:ℕ):ℝ)+1) = -((k+1:ℕ):ℝ) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] at hp
  unfold term factor coeff
  rw [show 2+((k+1:ℕ):ℝ) = ((k+2:ℕ):ℝ)+1 by push_cast; ring,Gamma_nat_eq_factorial]
  calc
    _ = ((-1:ℝ)^k * 3^(k+1)*Gamma (1+((k+1:ℕ):ℝ)/2)) *
        (Gamma s*Gamma (1+((k+1:ℕ):ℝ)/2)) /
        ((k+1).factorial*√π*(k+2).factorial) := by unfold s; ring
    _ = _ := by
      rw [hp]
      have h1 : (0:ℝ) < (k+1).factorial := by positivity
      have h2 : (0:ℝ) < (k+2).factorial := by positivity
      field_simp

theorem paired_terms (j : ℕ) :
    term (2*j) + term (2*j+1) = paired j := by
  have he := Gamma_mul_Gamma_add_half ((j:ℝ)+3/2)
  rw [show (j:ℝ)+3/2+1/2 = ((j+1:ℕ):ℝ)+1 by push_cast; ring,
    show 2*((j:ℝ)+3/2) = ((2*j+2:ℕ):ℝ)+1 by push_cast; ring,
    Gamma_nat_eq_factorial,Gamma_nat_eq_factorial,
    show 1-(((2*j+2:ℕ):ℝ)+1) = -((2*j+2:ℕ):ℝ) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] at he
  have h1 : (0:ℝ) < (j+1).factorial := by positivity
  have h2 : (0:ℝ) < (2*j+2).factorial := by positivity
  have h3 : (0:ℝ) < (2*j+3).factorial := by positivity
  rw [term_closed,term_closed,
    show 1+((2*j+1:ℕ):ℝ)/2 = (j:ℝ)+3/2 by push_cast; ring,
    show 1+((2*j+1+1:ℕ):ℝ)/2 = ((j+1:ℕ):ℝ)+1 by push_cast; ring,
    Gamma_nat_eq_factorial,(eq_div_iff h1.ne').mpr he,paired,
    pow_succ (-1:ℝ) (2*j),pow_mul (-1:ℝ),show (-1:ℝ)^2 = 1 by norm_num,one_pow]
  simp only [show (4:ℝ) = 2^2 by norm_num,← pow_mul,show 2*j+1+1=2*j+2 by omega,
    show 2*j+1+2=2*j+3 by omega]
  rw [sub_eq_add_neg]
  congr 1
  · rw [show 2*(2*j+2) = 2*j+2+(2*j+1)+1 by omega,pow_succ,pow_add]
    field_simp
    rw [← pow_add,← pow_add]
    congr 1
    omega
  · rw [show 2*(j+1) = 2*j+2 by omega]
    ring

theorem psi_lower : (5:ℝ)/12 < ∫ x in Set.Ioc 0 1, psi x := by
  apply lt_of_lt_of_le _ psi_integral
  have h := paired_lower
  simp_rw [← paired_terms] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

run_cmd do
  for result in #[``term_closed, ``paired_terms, ``psi_lower] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
