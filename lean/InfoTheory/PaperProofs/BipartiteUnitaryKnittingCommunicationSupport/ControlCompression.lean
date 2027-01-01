import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTFilter

/-! Compression of a PPT dual multiplier to the Choi vectors of the controls. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι]

def controlCol (β : Type*) [DecidableEq β] (P : Matrix α α ℂ) :
    Matrix ((α × α) × (β × β)) (β × β) ℂ :=
  Matrix.of fun i j => krausVec P i.1 * (1 : Matrix (β × β) (β × β) ℂ) i.2 j

lemma col_sandwich (P : Matrix α α ℂ) (Y : Matrix (β × β) (β × β) ℂ) :
    controlCol β P * Y * (controlCol β P)ᴴ = kron (krausChoi P) Y := by
  ext i j
  simp [Matrix.mul_apply,controlCol,kron,Matrix.one_apply,krausChoi,ketbra,vecOuter,
    ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]; ring

lemma col_compression (P Q : Matrix α α ℂ) (X : ChoiSpace α β) (i j : β × β) :
    ((controlCol β P)ᴴ * X * controlCol β Q) i j =
    ∑ a, ∑ b, star (krausVec P a) * X (a,i) (b,j) * krausVec Q b := by
  have hs : ∀ f : ((α × α) × (β × β)) → ℂ, (∑ x, f x) = ∑ a, ∑ b, f (a,b) :=
    fun f => Fintype.sum_prod_type f
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,controlCol,Matrix.of_apply,
    Matrix.one_apply,hs]
  simp [ite_mul,mul_ite,Finset.sum_mul,apply_ite (starRingEnd ℂ)]
  <;> rw [Finset.sum_comm]

lemma col_tb (P : Matrix α α ℂ) (X : ChoiSpace α β) :
    (controlCol β P)ᴴ * partialTransposeB X * controlCol β P =
      ((controlCol β P)ᴴ * X * controlCol β P)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply,col_compression,col_compression]
  rfl

def partBlock (P : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix β β ℂ := Matrix.of fun i j => ∑ a, ∑ b, P a b * ρ (a,i) (b,j)

lemma col_lift (P Q : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    (controlCol β P)ᴴ * inputLift ρ * controlCol β Q =
      kron (partBlock (Pᴴ * Q) ρ) (1 : Matrix β β ℂ) := by
  ext i j
  rw [col_compression]
  simp only [Fintype.sum_prod_type,inputLift,Matrix.of_apply,kron,partBlock,Matrix.mul_apply,
    Matrix.conjTranspose_apply,krausVec,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.one_apply,mul_ite,ite_mul]; ring

lemma partBlock_zero (ρ : Matrix (α × β) (α × β) ℂ) :
    partBlock (0 : Matrix α α ℂ) ρ = 0 := by ext i j; simp [partBlock]

lemma partBlock_sum {P : ι → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    ∑ i, (partBlock (P i) ρ).trace = ρ.trace := by
  have h : ∑ i, partBlock (P i) ρ = partBlock (1 : Matrix α α ℂ) ρ := by
    rw [← hp.2.2]
    ext i j
    simp only [Matrix.sum_apply,partBlock,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [← Matrix.trace_sum,h]
  simp only [Matrix.trace,Matrix.diag,partBlock,Matrix.of_apply,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma partBlock_psd [Nonempty β] {P : Matrix α α ℂ} (hp : P.IsHermitian) (hp2 : P*P = P)
    {ρ : Matrix (α × β) (α × β) ℂ} {A B C : ChoiSpace α β} (h : PPTDual ρ A B C) :
    (partBlock P ρ).PosSemidef := by
  obtain ⟨_,_,ha,hb,hc,he⟩ := h
  let F := controlCol β P
  have h0 := ((ha.add hb).conjTranspose_mul_mul_same F).add
    (hc.conjTranspose_mul_mul_same F).transpose
  rw [← col_tb,← Matrix.add_mul,← Matrix.mul_add,he,col_lift,hp.eq,hp2] at h0
  let b := Classical.arbitrary β
  convert h0.submatrix (fun i => (i,b)) using 1
  ext i j; simp [kron]

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
