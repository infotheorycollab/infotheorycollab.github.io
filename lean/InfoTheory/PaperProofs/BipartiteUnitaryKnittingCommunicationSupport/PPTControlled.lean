import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.ControlFilter
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.FilterTransfer
/-! The controlled normal form for the dual variable without integration. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
variable {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι]

noncomputable def ctrlBlock (P : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :=
  P.trace⁻¹ • partBlock P ρ

lemma ctrl_compressed {P : ι → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    let F := kron (∑ i, ctrlFilter (P i)) (1 : Matrix (β × β) (β × β) ℂ)
    F * inputLift ρ * F =
      ∑ i, kron (ctrlFilter (P i)) (kron (ctrlBlock (P i) ρ) (1 : Matrix β β ℂ)) := by
  let W := fun i => controlCol β (P i)
  let X := fun i => (P i).trace⁻¹ • (W i * (W i)ᴴ)
  have hF : kron (∑ i, ctrlFilter (P i)) (1 : Matrix (β × β) (β × β) ℂ) = ∑ i, X i := by
    have h : ∀ i, X i = (P i).trace⁻¹ • kron (krausChoi (P i)) (1 : Matrix (β × β) (β × β) ℂ) := by
      intro i; rw [← col_sandwich,Matrix.mul_one]
    simp_rw [h]
    ext a b; simp [kron,ctrlFilter,Matrix.sum_apply,Finset.sum_mul,mul_assoc]
  dsimp only
  rw [hF,Matrix.sum_mul,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ j, X i * inputLift ρ * X j =
      (P i).trace⁻¹ • (P j).trace⁻¹ • (W i *
      kron (partBlock ((P i)ᴴ * P j) ρ) (1 : Matrix β β ℂ) * (W j)ᴴ) := by
    intro j
    unfold X W
    rw [← col_lift,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sum,Finset.sum_eq_single i]
  · rw [h,(hp.1 i).eq,hp.2.1,ite_eq_left rfl]
    unfold W
    rw [col_sandwich]
    ext a b; simp [ctrlBlock,ctrlFilter,kron]; ring
  · intro j _ hj
    rw [h,(hp.1 i).eq,hp.2.1,ite_eq_right (Ne.symm hj),partBlock_zero,
      show kron (0 : Matrix β β ℂ) (1 : Matrix β β ℂ) = 0 by ext a b; simp [kron]]
    simp
  · simp

variable [Nonempty α] [Nonempty β]

theorem thm_ppt_controlled {r : ℕ} {P : Fin r → Matrix α α ℂ} {V : Fin r → Matrix β β ℂ}
    (hp : IsOrthogonalProjectors P) (hv : ∀ i, IsUnitary (V i)) :
    let U := controlledUnitary P V
    (∃ σ : Fin r → Matrix β β ℂ, (∀ i, (σ i).PosSemidef) ∧
      IsDensityMatrix (∑ i, kron (P i)ᵀ (σ i)) ∧
      ∃ X Y Z, PPTDual (∑ i, kron (P i)ᵀ (σ i)) X Y Z ∧ dualValue U Y = pptValue U) ∧
      sInf (PPTCorrections U false) = sInf (PPTCorrections U true) := by
  have hu := controlled_unitary P V hp hv
  obtain ⟨ρ,A,B,C,h,he⟩ := thm_ppt_dual hu
  let σ := fun i => ctrlBlock (P i) ρ
  have hi : ∀ i, P i * P i = P i := fun i => by simp [hp.2.1]
  have hx : ∀ i, (P i).PosSemidef := fun i => proj_psd (hp.1 i) (hi i)
  have hs : ∀ i, (σ i).PosSemidef := fun i =>
    (partBlock_psd (hp.1 i) (hi i) h).smul (ctrl_nonneg (hx i))
  have ht : IsDensityMatrix (∑ i, kron (P i)ᵀ (σ i)) := by
    refine ⟨posSemidef_sum _ _ fun i _ => kron_posSemidef (hx i).transpose (hs i),?_⟩
    rw [Matrix.trace_sum,← h.2.1,← partBlock_sum hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold σ ctrlBlock
    rw [kron_trace,Matrix.trace_transpose,Matrix.trace_smul,smul_eq_mul,← mul_assoc]
    by_cases hz : (P i).trace = 0
    · rw [ctrl_zero (hx i) hz,partBlock_zero]; simp
    rw [mul_inv_cancel₀ hz,one_mul]
  have hf := (posSemidef_sum Finset.univ (fun i => ctrlFilter (P i))
    (fun i _ => (krausChoi_posSemidef _).smul (ctrl_nonneg (hx i)))).isHermitian
  have h1 : (1 : Matrix (β × β) (β × β) ℂ).IsHermitian := Matrix.isHermitian_one
  have h2 := filter_transfer hu h he hf h1 (by rw [Matrix.mul_one,filter_realign hp]) ht (by
    rw [kron_conjTranspose,hf.eq,h1.eq,ctrl_compressed hp]
    rw [show inputLift (∑ i, kron (P i)ᵀ (σ i)) = ∑ i, inputLift (kron (P i)ᵀ (σ i)) by
      ext a b; simp [inputLift,Matrix.sum_apply,Finset.sum_mul],← Finset.sum_sub_distrib]
    refine posSemidef_sum _ _ fun i _ => ?_
    rw [lift_product]
    convert kron_posSemidef (ctrl_slack (hp.1 i) (hi i))
      (kron_posSemidef (hs i) (Matrix.PosSemidef.one : (1 : Matrix β β ℂ).PosSemidef)) using 1
    ext a b; simp [σ,kron,sub_mul])
  exact ⟨⟨σ,hs,ht,h2.1⟩,h2.2⟩
end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
