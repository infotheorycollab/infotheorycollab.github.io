import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PurePPT
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTWeak

/-! Local congruences, including singular input filters. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma tb_local (X : Matrix α α ℂ) (Y : Matrix β β ℂ)
    (T : Matrix (α × β) (α × β) ℂ) :
    partialTransposeB (kron X Y * T * (kron X Y)ᴴ) =
      kron X (entrywiseConj Y) * partialTransposeB T * (kron X (entrywiseConj Y))ᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [partialTransposeB,kron,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    entrywiseConj,Fintype.sum_prod_type,Finset.sum_mul,star_mul,star_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma local_outer {ι κ : Type*} [Fintype κ] (L : Matrix ι κ ℂ) (u v : κ → ℂ) :
    L * vecOuter u v * Lᴴ = vecOuter (L.mulVec u) (L.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply,vecOuter,Matrix.of_apply,Matrix.mulVec,dotProduct,
    star_sum,star_mul,Matrix.conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma pt_local (X : Matrix α α ℂ) (Y : Matrix β β ℂ) (M : Matrix α β ℂ) :
    ptKet (X*M*Yᴴ) = kron X Y * ptKet M * (kron X Y)ᴴ := by
  have he : (kron X (entrywiseConj Y)).mulVec (fun p : α × β => M p.1 p.2) =
      fun p : α × β => (X*M*Yᴴ) p.1 p.2 := by
    funext ⟨a,b⟩
    simp only [kron,Matrix.mulVec,dotProduct,Matrix.of_apply,Matrix.mul_apply,entrywiseConj,
      Matrix.conjTranspose_apply,Fintype.sum_prod_type,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hY : entrywiseConj (entrywiseConj Y) = Y := by ext i j; simp [entrywiseConj]
  unfold ptKet ketbra
  rw [← he,← local_outer,tb_local,hY]

lemma lift_product (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    inputLift (kron A B) =
      kron (kron A (1 : Matrix α α ℂ)) (kron B (1 : Matrix β β ℂ)) := by
  ext i j; simp only [inputLift,kron,Matrix.of_apply]; ring

lemma root_filter {A : Matrix α α ℂ} (ha : A.PosSemidef) :
    let X := kron (posSemidefSqrt ha) (1 : Matrix α α ℂ)
    X.IsHermitian ∧ X * X = kron A (1 : Matrix α α ℂ) := by
  dsimp only
  rw [Matrix.IsHermitian,kron_conjTranspose,(posSemidefSqrt_isHermitian _).eq,
    Matrix.conjTranspose_one,kron_mul,posSemidefSqrt_mul_self,Matrix.one_mul]
  exact ⟨rfl,rfl⟩

lemma pt_choi {U : Matrix (α × β) (α × β) ℂ} :
    ptKet (realign U) = partialTransposeB (choiMat U) := rfl

lemma pt_trace_pair {M W : Matrix α β ℂ} :
    (ptKet W * ptKet M).trace.re = ‖(Wᴴ * M).trace‖^2 := by
  rw [ptKet,ptKet,← trace_partialTransposeB_mul]
  let w := fun p : α × β => W p.1 p.2
  let x := fun p : α × β => M p.1 p.2
  have h : star w ⬝ᵥ x = (Wᴴ * M).trace := by
    simp only [dotProduct, Matrix.trace,Matrix.diag,Matrix.mul_apply,
      Matrix.conjTranspose_apply,w,x,Pi.star_apply]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have h1 : star x ⬝ᵥ (ketbra w).mulVec x = star (star w ⬝ᵥ x) * (star w ⬝ᵥ x) := by
    simp only [dotProduct,Matrix.mulVec,ketbra,vecOuter,Matrix.of_apply,Pi.star_apply,
      star_sum,star_mul,star_star,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  change (ketbra w * ketbra x).trace.re = _
  rw [trace_mul_ketbra,h1,h,complex_star_mul_self,← Complex.ofReal_pow,Complex.ofReal_re]

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
