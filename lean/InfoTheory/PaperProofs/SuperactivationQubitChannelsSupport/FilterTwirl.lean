import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterExtension
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Pauli

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical


def dephase (X : Joint) := (4:ℂ)⁻¹ • ∑ j, loc (σ j) (σ j) X

def twist (A V : Single) (X : Joint) := dephase (loc A V X)

lemma unit_sigma (j : Fin 4) : (σ j)ᴴ * σ j = 1 := by rw [sigma_star,sigma_sq]

lemma unit_prod {A B : Single} (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) : (A*B)ᴴ*(A*B)=1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul,hb]

lemma quarter : 0 ≤ (4:ℂ)⁻¹ := inv_nonneg.mpr (by norm_num)

lemma loc_psd {X : Joint} (hx : X.PosSemidef) (A V : Single) : (loc A V X).PosSemidef :=
  hx.mul_mul_conjTranspose_same _

lemma dephase_psd {X : Joint} (hx : X.PosSemidef) : (dephase X).PosSemidef :=
  (posSemidef_sum _ (x := fun j => loc (σ j) (σ j) X)
    (fun j _ => loc_psd hx _ _)).smul quarter

lemma Ext.dephase_mem {X : Joint} (hx : Ext X) : Ext (dephase X) := by
  have h (i : Fin 4) := hx.localize (σ i) (unit_sigma i)
  rw [dephase,Fin.sum_univ_four]
  apply Ext.scale _ quarter
  simpa only [add_assoc] using ((h 0).add ((h 1).add ((h 2).add (h 3))))

lemma Ext.twist_mem {X : Joint} (hx : Ext X) (A : Single) {V : Single} (hv : Vᴴ*V=1) :
    Ext (twist A V X) := (hx.localize A hv).dephase_mem

lemma dephase_trace (X : Joint) : (dephase X).trace = X.trace := by
  have h (j : Fin 4) : (loc (σ j) (σ j) X).trace = X.trace := by
    apply trace_sandwich
    rw [conjTranspose_kronecker,← mul_kronecker_mul,unit_sigma,one_kronecker_one]
  rw [dephase,trace_smul,trace_sum,smul_eq_mul]
  simp only [h,Fin.sum_univ_four]
  ring

lemma twist_ne {X : Joint} (hx : IsState X) {A V : Single} (ha : IsUnit A)
    (hv : Vᴴ * V = 1) : twist A V X ≠ 0 := by
  intro he
  have ht := congrArg Matrix.trace he
  rw [twist,dephase_trace,trace_zero] at ht
  have hz := (loc_psd hx.1 A V).trace_eq_zero_iff.mp ht
  have h := congrArg (loc A⁻¹ Vᴴ) hz
  rw [loc_mul,nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp ha),hv,loc_unit] at h
  have hh := hx.2
  rw [h] at hh
  simp [loc,sandwich] at hh

lemma sigma_twirl (B : Single) :
    ∑ j, σ j * B * σ j = (2*B.trace) • (1:Single) := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [σ,pauliI,pauliX,pauliY,pauliZ,Fin.sum_univ_four,Matrix.mul_apply,
      Matrix.trace,Fin.sum_univ_two,Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma dephase_tensor (B : Single) :
    dephase (B ⊗ₖ (1:Single)) = (4:ℂ)⁻¹ • ((2*B.trace) • (1:Joint)) := by
  have h (j : Fin 4) :
      loc (σ j) (σ j) (B ⊗ₖ (1:Single)) = (σ j * B * σ j) ⊗ₖ (1:Single) := by
    rw [loc,sandwich,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
      sigma_star,Matrix.mul_one,sigma_sq]
  rw [dephase]
  simp_rw [h]
  have ht := sigma_twirl B
  rw [Fin.sum_univ_four] at ht
  rw [Fin.sum_univ_four,← add_kronecker,← add_kronecker,← add_kronecker,
    ht,smul_kronecker,one_kronecker_one]

lemma loc_scale (A V : Single) (z : ℂ) (X : Joint) : loc A V (z • X) = z • loc A V X := by
  simp only [loc,sandwich,Matrix.mul_smul,Matrix.smul_mul]

lemma loc_add (A V : Single) (X Y : Joint) : loc A V (X+Y) = loc A V X + loc A V Y := by
  simp only [loc,sandwich,Matrix.mul_add,Matrix.add_mul]

lemma dephase_scale (z : ℂ) (X : Joint) : dephase (z • X) = z • dephase X := by
  simp only [dephase,loc_scale,← Finset.smul_sum]
  exact smul_comm _ _ _

lemma dephase_add (X Y : Joint) : dephase (X+Y) = dephase X + dephase Y := by
  simp only [dephase,loc_add,Finset.sum_add_distrib,smul_add]

lemma twist_white {A V : Single} (ha : (Aᴴ*A).trace=2) (hv : Vᴴ*V=1) :
    twist A V white = white := by
  have h : loc A V 1 = (A*Aᴴ) ⊗ₖ (1:Single) := by
    rw [loc,sandwich,Matrix.mul_one,conjTranspose_kronecker,← mul_kronecker_mul,
      mul_eq_one_comm.mp hv]
  rw [twist,white,loc_scale,h,dephase_scale,dephase_tensor,trace_mul_comm,ha,smul_smul,smul_smul]
  norm_num

lemma twist_mix {A V : Single} (ha : (Aᴴ*A).trace=2) (hv : Vᴴ*V=1)
    (J : Joint) (s : ℝ) : twist A V (mix J s) = mix (twist A V J) s := by
  have h := twist_white ha hv
  unfold twist at *
  simp only [mix,loc_add,loc_scale,dephase_add,dephase_scale,h]

lemma twist_state {A V : Single} (ha : (Aᴴ*A).trace=2) (hv : Vᴴ*V=1)
    {J : Joint} (hj : IsState J) (hm : trR J = (2:ℂ)⁻¹ • (1:Single)) :
    IsState (twist A V J) := by
  refine ⟨dephase_psd (loc_psd hj.1 A V),?_⟩
  rw [twist,dephase_trace,loc_trace _ hv,hm,Matrix.mul_smul,Matrix.mul_one,trace_smul,
    smul_eq_mul,ha]
  norm_num

open Lean in
run_cmd do
  for n in #[``unit_sigma, ``unit_prod, ``quarter, ``loc_psd, ``dephase_psd, ``Ext.dephase_mem, ``Ext.twist_mem, ``dephase_trace, ``twist_ne, ``sigma_twirl, ``dephase_tensor, ``loc_scale, ``loc_add, ``dephase_scale, ``dephase_add, ``twist_white, ``twist_mix, ``twist_state] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
