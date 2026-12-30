import Mathlib.Analysis.Matrix.Order
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieModel

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



abbrev Env := Op (Qb × Four)
abbrev Small := Op Four

def control : Env := Matrix.of fun i j => if i.2 = j.2 then σ i.2 j.1 i.1 else 0

lemma control_star : controlᴴ = control := by
  ext ⟨r,i⟩ ⟨s,j⟩
  by_cases h : i = j
  · subst j
    have he := congrArg (fun B : Single => B s r) (sigma_star i)
    simpa [control] using he
  · simp [control,h,Ne.symm h]

lemma control_pair (B : Small) (r s : Qb) (i j : Four) :
    (control * ((1:Single) ⊗ₖ B) * control) (r,i) (s,j) =
      B i j * (σ j * σ i) s r := by
  simp [control,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  ring

lemma control_unit : control * control = 1 := by
  ext ⟨r,i⟩ ⟨s,j⟩
  have h := control_pair 1 r s i j
  rw [one_kronecker_one,Matrix.mul_one] at h
  rw [h]
  by_cases e : i=j
  · subst j
    simp [sigma_sq,Matrix.one_apply,eq_comm]
  · simp [Matrix.one_apply,e]

def rep (B : Small) : Env := control * ((1:Single) ⊗ₖ B) * control

lemma rep_scale (a : ℂ) (B : Small) : rep (a • B) = a • rep B := by
  rw [rep,rep,kronecker_smul,Matrix.mul_smul,Matrix.smul_mul]

lemma rep_add (A B : Small) : rep (A+B) = rep A + rep B := by
  simp only [rep,kronecker_add,Matrix.mul_add,Matrix.add_mul]

lemma rep_mul (A B : Small) : rep A * rep B = rep (A*B) := by
  have he (Y : Env) : control * (control * Y) = Y := by
    rw [← Matrix.mul_assoc,control_unit,Matrix.one_mul]
  simp only [rep,Matrix.mul_assoc,he]
  rw [← Matrix.mul_assoc ((1:Single) ⊗ₖ A),← mul_kronecker_mul,Matrix.one_mul]

lemma rep_star (A : Small) : (rep A)ᴴ = rep Aᴴ := by
  simp only [rep,conjTranspose_mul,conjTranspose_kronecker,control_star,conjTranspose_one,
    Matrix.mul_assoc]

lemma rep_trace (A : Small) : (rep A).trace = 2*A.trace := by
  rw [rep,trace_mul_cycle,control_unit,Matrix.one_mul,trace_kronecker,trace_one]
  norm_num [Qb]

lemma rep_pd {A : Small} (ha : A.PosDef) : (rep A).PosDef := by
  have hu : IsUnit control := ⟨⟨control,control,control_unit,control_unit⟩,rfl⟩
  have h := (Matrix.PosDef.one (n:=Qb) (R:=ℂ)).kronecker ha
  have hh := h.mul_mul_conjTranspose_same (B:=control) (vecMul_injective_iff_isUnit.mpr hu)
  rw [control_star] at hh
  exact hh

open Lean in
run_cmd do
  for n in #[``control_star, ``control_pair, ``control_unit, ``rep_scale, ``rep_add, ``rep_mul, ``rep_star, ``rep_trace, ``rep_pd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
