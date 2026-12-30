import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Mub

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Mub
open Matrix
open scoped Matrix ComplexConjugate
variable {D I : Type} [Fintype D] [Nonempty D] [Fintype I] [Nonempty I]

lemma bell_sq (D : Type) [Fintype D] [Nonempty D] : bell D * bell D = bell D := by
  have he := bell_trace D
  rw [bell,Matrix.trace_smul,Matrix.trace_vecMulVec] at he
  rw [bell,Matrix.smul_mul,Matrix.mul_smul,Matrix.vecMulVec_mul_vecMulVec,
      Matrix.vecMulVec_smul]
  rw [smul_eq_mul] at he
  rw [← mul_smul _ (eyeVec D ⬝ᵥ eyeVec D),he,one_smul]

lemma residual_project (A : Basis D) (ha : A*Aᴴ = 1) (ha' : Aᴴ*A = 1) :
    residual A * residual A = residual A ∧ (residual A)ᴴ = residual A ∧
    residual A * bell D = 0 ∧ bell D * residual A = 0 ∧
    (residual A).trace = (Fintype.card D : ℂ) - 1 := by
  obtain ⟨hl,hr⟩ := bell_project A ha ha'
  have hs : (plane A)ᴴ = plane A := by simp [plane]
  simp [residual,sub_mul,mul_sub,plane_sq A ha',hl,hr,bell_sq,hs,self_bell,
    plane_trace A ha',bell_trace]

lemma orthogonal (A B : Basis D) (ha : A*Aᴴ = 1) (hb : B*Bᴴ = 1)
    (ha' : Aᴴ*A = 1) (hb' : Bᴴ*B = 1)
    (hm : ∀ i j, conj ((Aᴴ * B) i j) * ((Aᴴ * B) i j) = (Fintype.card D : ℂ)⁻¹) :
    residual A * residual B = 0 := by
  simp [residual,sub_mul,mul_sub,mixed A B ha hb hm,(bell_project A ha ha').1,
    (bell_project B hb hb').2,bell_sq]

theorem spectrum (A : I → Basis D) :
    ((Fintype.card I : ℂ) * Fintype.card D)⁻¹ • (∑ i, plane (A i)) =
    (Fintype.card D : ℂ)⁻¹ • bell D +
    ((Fintype.card I : ℂ) * Fintype.card D)⁻¹ • (∑ i, residual (A i)) := by
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : ((Fintype.card I : ℂ) * Fintype.card D)⁻¹ * Fintype.card I =
      (Fintype.card D : ℂ)⁻¹ := by rw [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ hc,mul_one]
  simp only [residual,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_sub,← mul_smul,he,add_sub_cancel]

lemma gain {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    log t + log d - (-(1/d)*log (1/d) - t*(d-1)*(1/(t*d))*log (1/(t*d))) =
      log t / d := by
  rw [one_div,one_div,log_inv,log_inv,log_mul ht.ne' hd.ne']
  field_simp
  ring

end Mub

open Lean in
run_cmd do
  for n in #[``Mub.residual_project, ``Mub.orthogonal, ``Mub.spectrum, ``Mub.gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
