import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterTwirl
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Choi

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical


/-- Reconstruct the output map from a normalized Choi matrix. -/
def act (J : Joint) (ρ : Single) : Single := Matrix.of fun b c =>
  2 * ∑ x, ∑ y, ρ x y * J (x,b) (y,c)

lemma act_choi {E : Type} [Fintype E] (N : Chan Qb Qb E) (ρ : Single) :
    act N.choi ρ = N.out ρ := by
  ext b c
  simp only [act,Chan.choi,Chan.out,trR,Matrix.of_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def,Fintype.card_fin,Nat.cast_ofNat,
    Fin.sum_univ_two,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma act_add (J Y : Joint) (ρ : Single) : act (J+Y) ρ = act J ρ + act Y ρ := by
  ext
  simp [act,mul_add,Finset.sum_add_distrib]

lemma act_scale (z : ℂ) (J : Joint) (ρ : Single) : act (z • J) ρ = z • act J ρ := by
  ext
  simp [act,Fin.sum_univ_two]
  ring

lemma act_scale_input (J : Joint) (z : ℂ) (ρ : Single) : act J (z • ρ) = z • act J ρ := by
  ext
  simp [act,Fin.sum_univ_two]
  ring

lemma act_reference (A : Single) (J : Joint) (ρ : Single) :
    act (loc A 1 J) ρ = act J (sandwich Aᵀ ρ) := by
  ext b c
  simp [act,loc,sandwich,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    conjTranspose_kronecker,Fin.sum_univ_two]
  ring

lemma act_receiver (W : Single) (J : Joint) (ρ : Single) :
    act (loc 1 W J) ρ = sandwich W (act J ρ) := by
  ext b c
  simp [act,loc,sandwich,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    conjTranspose_kronecker,Fin.sum_univ_two]
  ring

lemma act_loc (A W : Single) (J : Joint) (ρ : Single) :
    act (loc A W J) ρ = sandwich W (act J (sandwich Aᵀ ρ)) := by
  rw [← act_reference,← act_receiver,loc_mul,Matrix.one_mul,Matrix.mul_one]

def branch (A : Single) (j : Fin 4) := (2:ℂ)⁻¹ • (σ j * A)ᵀ
def receiver (V : Single) (j : Fin 4) := σ j * V

lemma branch_sum (A : Single) (ha : (Aᴴ * A).trace = 2) :
    ∑ j, (branch A j)ᴴ * branch A j = 1 := by
  have h (j : Fin 4) : (branch A j)ᴴ * branch A j =
      (4:ℂ)⁻¹ • (σ j * (A*Aᴴ) * σ j)ᵀ := by
    rw [branch,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      conjTranspose_transpose_eq_transpose_conjTranspose,← transpose_mul,conjTranspose_mul,
      sigma_star,← Matrix.mul_assoc,Matrix.mul_assoc (σ j) A Aᴴ]
    norm_num
  simp_rw [h]
  rw [← Finset.smul_sum,← Matrix.transpose_sum,sigma_twirl,trace_mul_comm,ha,
    transpose_smul,transpose_one,smul_smul]
  norm_num

lemma receiver_unitary {V : Single} (hv : Vᴴ*V=1) (j : Fin 4) :
    (receiver V j)ᴴ * receiver V j = 1 := unit_prod (unit_sigma j) hv

lemma act_branch (J : Joint) (A V ρ : Single) (j : Fin 4) :
    (4:ℂ)⁻¹ • act (loc (σ j * A) (σ j * V) J) ρ =
      sandwich (receiver V j) (act J (sandwich (branch A j) ρ)) := by
  rw [act_loc,branch,receiver]
  simp only [sandwich,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    act_scale_input]
  norm_num

lemma act_twist (J : Joint) (A V ρ : Single) :
    act (twist A V J) ρ = ∑ j, sandwich (receiver V j) (act J (sandwich (branch A j) ρ)) := by
  simp only [twist,dephase,Fin.sum_univ_four,act_scale,act_add,smul_add,loc_mul,act_branch]

theorem instrument {E G : Type} [Fintype E] [Fintype G] (N : Chan Qb Qb E)
    (P : Chan Qb Qb G) (A V : Single) (h : P.choi = twist A V N.choi) :
    P.out = fun ρ => ∑ j, receiver V j * N.out (branch A j * ρ * (branch A j)ᴴ) *
      (receiver V j)ᴴ := by
  funext ρ
  rw [← act_choi,h,act_twist]
  simp only [act_choi,sandwich]

open Lean in
run_cmd do
  for n in #[``act_choi, ``act_add, ``act_scale, ``act_scale_input, ``act_reference, ``act_receiver, ``act_loc, ``branch_sum, ``receiver_unitary, ``act_branch, ``act_twist, ``instrument] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
