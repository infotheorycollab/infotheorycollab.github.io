import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.FilterTransfer

/-! Diagonal dual multipliers obtained by a local Choi support compression. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def diagMask (α : Type*) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  Matrix.diagonal fun a => if a.1 = a.2 then 1 else 0

lemma mask_herm : (diagMask α).IsHermitian := by
  rw [Matrix.IsHermitian,diagMask,Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp

lemma mask_realign (M : α → β → ℂ) :
    diagMask α * realign (diagUnitary M) * diagMask β = realign (diagUnitary M) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [diagMask,Matrix.mul_diagonal,Matrix.diagonal_mul,realign,diagUnitary,Matrix.diagonal_apply]
  split_ifs <;> simp_all

lemma mask_slack {ρ : Matrix (α × β) (α × β) ℂ} (hp : ∀ i, 0 ≤ ρ i i) :
    (inputLift (Matrix.diagonal (fun i => ρ i i)) -
      kron (diagMask α) (diagMask β) * inputLift ρ * (kron (diagMask α) (diagMask β))ᴴ).PosSemidef := by
  let test := fun i : (α × α) × (β × β) => i.1.1 = i.1.2 ∧ i.2.1 = i.2.2
  letI : DecidablePred test := fun i => by unfold test; infer_instance
  have h : kron (diagMask α) (diagMask β) =
      Matrix.diagonal (fun i => if test i then (1:ℂ) else 0) := by
    ext i j
    by_cases he : i = j
    · subst j; by_cases ha : i.1.1 = i.1.2 <;> simp [kron,diagMask,test,ha]
    simp [kron,diagMask,Matrix.diagonal_apply,he]
    intro h2 _ h1; exact (he (Prod.ext h1 h2)).elim
  rw [kron_conjTranspose,mask_herm.eq,mask_herm.eq,h]
  let f := fun i : (α × α) × (β × β) =>
    if test i then 0 else ρ (i.1.1,i.2.1) (i.1.1,i.2.1)
  have h0 : (Matrix.diagonal f).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => by unfold f; split; exact le_rfl; exact hp _
  convert h0 using 1
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,j⟩,⟨g,k⟩⟩
  simp only [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,inputLift,Matrix.of_apply,
    Matrix.one_apply,Matrix.diagonal_apply,Prod.mk.injEq,test,f]
  by_cases hb : b = j
  · subst j
    by_cases hd : d = k
    · subst k; simp; split_ifs <;> simp_all <;> grind
    simp [hd]
  simp [hb]

theorem thm_ppt_diagonal [Nonempty α] [Nonempty β] {M : α → β → ℂ}
    (hu : IsUnitary (diagUnitary M)) :
    let U := diagUnitary M
    (∃ p : α × β → ℂ, (∀ i, 0 ≤ p i) ∧ IsDensityMatrix (Matrix.diagonal p) ∧
      ∃ X Y Z, PPTDual (Matrix.diagonal p) X Y Z ∧ dualValue U Y = pptValue U) ∧
      sInf (PPTCorrections U false) = sInf (PPTCorrections U true) := by
  obtain ⟨ρ,A,B,C,h,he⟩ := thm_ppt_dual hu
  have hp : ∀ i, 0 ≤ ρ i i := by
    rintro ⟨a,b⟩
    let i := ((a,a),(b,b))
    have h0 : 0 ≤ (inputLift ρ) i i := by
      rw [← h.2.2.2.2.2,Matrix.add_apply]
      exact add_nonneg (h.2.2.1.add h.2.2.2.1).diag_nonneg (h.2.2.2.2.1.diag_nonneg (i := i))
    simpa [inputLift,i] using h0
  have hρ : IsDensityMatrix (Matrix.diagonal fun i => ρ i i) :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr hp,by rw [Matrix.trace_diagonal]; exact h.2.1⟩
  have h1 := filter_transfer hu h he mask_herm mask_herm (mask_realign M) hρ (mask_slack hp)
  exact ⟨⟨_,hp,hρ,h1.1⟩,h1.2⟩
end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
