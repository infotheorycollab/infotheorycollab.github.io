import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.ProductDual
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTValues

/-! Compressing the unrestricted multiplier by two local filters. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β]

lemma filter_transfer {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U)
    {ρ σ : Matrix (α × β) (α × β) ℂ} {A B C : ChoiSpace α β}
    (h : PPTDual ρ A B C) (he : dualValue U B = pptValue U)
    {T : Matrix (α × α) (α × α) ℂ} {S : Matrix (β × β) (β × β) ℂ}
    (ht : T.IsHermitian) (hs : S.IsHermitian) (hf : T * realign U * S = realign U)
    (hp : IsDensityMatrix σ)
    (hd : (inputLift σ - kron T S * inputLift ρ * (kron T S)ᴴ).PosSemidef) :
    (∃ X Y Z, PPTDual σ X Y Z ∧ dualValue U Y = pptValue U) ∧
      sInf (PPTCorrections U false) = sInf (PPTCorrections U true) := by
  obtain ⟨_,_,ha,hb,hc,heq⟩ := h
  let F := kron T S
  let G := kron T (entrywiseConj S)
  have hF : F.IsHermitian := by rw [Matrix.IsHermitian,kron_conjTranspose,ht.eq,hs.eq]
  have h1 := hd.add (ha.mul_mul_conjTranspose_same F)
  have h2 := hb.mul_mul_conjTranspose_same F
  have h3 := hc.mul_mul_conjTranspose_same G
  have h4 : PPTDual σ _ _ _ := ⟨hp.1.isHermitian,hp.2,h1,h2,h3,by
    have hi : entrywiseConj (entrywiseConj S) = S := by ext i j; simp [entrywiseConj]
    unfold G F
    rw [tb_local,hi,add_assoc,add_assoc,← Matrix.add_mul,← Matrix.mul_add,
      ← Matrix.add_mul,← Matrix.mul_add,← add_assoc A,heq,sub_add_cancel]⟩
  have h5 : dualValue U (F*B*Fᴴ) = pptValue U := by
    have h0 : ptKet (T * realign U * Sᴴ) = F * ptKet (realign U) * Fᴴ := pt_local T S _
    rw [hs.eq,hf,hF.eq] at h0
    rw [← he,dualValue,dualValue,hF.eq,← pt_choi,trace_rotate,← h0]
  exact ⟨⟨_,_,_,h4,h5⟩,ppt_relaxed_eq hu h4 hp.1 h5⟩
end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
