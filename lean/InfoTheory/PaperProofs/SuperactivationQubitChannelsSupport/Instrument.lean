import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Simulation
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Damping
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {E : Type} [Fintype E] [DecidableEq E] (N : Chan Bit Bit E) (K W : Fin 4 → Op Bit)
    (hk : ∑ j, (K j)ᴴ * K j = 1) (hw : ∀ j, (W j)ᴴ * W j = 1)

def arm (j : Fin 4) := (W j ⊗ₖ (1 : Op E)) * N.V * K j

include hw in
lemma arm_iso (j : Fin 4) : (arm N K W j)ᴴ * arm N K W j = (K j)ᴴ * K j := by
  have ht : (W j ⊗ₖ (1 : Op E))ᴴ * (W j ⊗ₖ (1 : Op E)) = 1 := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hw,conjTranspose_one,Matrix.one_mul,
      one_kronecker_one]
  rw [arm,conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (K j),← Matrix.mul_assoc _ _ N.V,ht,Matrix.one_mul,
    ← Matrix.mul_assoc _ N.V,N.iso,Matrix.one_mul]

def flagged (_hk : ∑ j, (K j)ᴴ * K j = 1) (_hw : ∀ j, (W j)ᴴ * W j = 1) :
    Chan Bit (Bit × Fin 4) (Fin 4 × E) where
  V := Matrix.of fun i x => if i.1.2 = i.2.1 then arm N K W i.1.2 (i.1.1,i.2.2) x else 0
  iso := by
    ext x y
    have he : ∑ j, (arm N K W j)ᴴ * arm N K W j = 1 := by simp_rw [arm_iso N K W _hw]; exact _hk
    rw [← he,Matrix.sum_apply]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Fintype.sum_prod_type,
      apply_ite (star : ℂ → ℂ),star_zero,ite_mul,zero_mul,ite_true,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    simp [← Finset.ite_sum_zero]

lemma arm_joint (ρ : Op Bit) (j : Fin 4) :
    arm N K W j * ρ * (arm N K W j)ᴴ =
    (W j ⊗ₖ (1 : Op E)) * (N.V * (K j * ρ * (K j)ᴴ) * N.Vᴴ) * (W j ⊗ₖ (1 : Op E))ᴴ := by
  simp only [arm,conjTranspose_mul,Matrix.mul_assoc]

include hk hw in
lemma flag_joint (ρ : Op Bit) (y z : Bit) (e f : E) (j k l m : Fin 4) :
    let T := (flagged N K W hk hw).V
    (T * ρ * Tᴴ) ((y,j),(l,e)) ((z,k),(m,f)) =
      if j=l ∧ k=m then (arm N K W j * ρ * (arm N K W k)ᴴ) (y,e) (z,f) else 0 := by
  by_cases h : j = l <;> by_cases g : k = m <;>
    simp only [flagged,Matrix.mul_apply,Matrix.of_apply,Matrix.conjTranspose_apply,h,g,
      ite_false,ite_true,and_true,and_false,star_zero,mul_zero,zero_mul,Finset.sum_const_zero]

include hk hw in
lemma flagged_out (ρ : Op Bit) (y z : Bit) (j k : Fin 4) :
    (flagged N K W hk hw).out ρ (y,j) (z,k) =
      if j=k then (W j * N.out (K j * ρ * (K j)ᴴ) * (W j)ᴴ) y z else 0 := by
  simp only [Chan.out,trR,Matrix.of_apply,Fintype.sum_prod_type,flag_joint]
  by_cases h : j = k
  · subst k
    simp only [and_self,← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,arm_joint]
    exact congrArg (fun M => M y z) (trR_map (W j) (N.V * (K j * ρ * (K j)ᴴ) * N.Vᴴ))
  have ne (l : Fin 4) : ¬ (j=l ∧ k=l) := fun a => h (a.1.trans a.2.symm)
  simp [h, ne]

include hk hw in
lemma flagged_env (ρ : Op Bit) (e f : E) (j k : Fin 4) :
    (flagged N K W hk hw).env ρ (j,e) (k,f) =
      if j=k then N.env (K j * ρ * (K j)ᴴ) e f else 0 := by
  simp only [Chan.env,trL,Matrix.of_apply,Fintype.sum_prod_type,flag_joint]
  by_cases h : j = k
  · subst k
    simp only [and_self,Finset.sum_ite_eq',Finset.mem_univ,ite_true,arm_joint]
    have he := trL_iso (W j) (1 : Op E) (hw j) (N.V * (K j * ρ * (K j)ᴴ) * N.Vᴴ)
    rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at he
    exact congrArg (fun M => M e f) he
  have ne (l : Fin 4) : ¬ (l=j ∧ l=k) := fun a => h (a.1.symm.trans a.2)
  simp [h,ne]


open Lean in
run_cmd do
  for n in #[``arm, ``arm_iso, ``flagged, ``arm_joint, ``flag_joint, ``flagged_out, ``flagged_env] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
