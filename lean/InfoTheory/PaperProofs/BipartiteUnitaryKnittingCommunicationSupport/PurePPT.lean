import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTPrimal

/-! The product-state dual bound by pairing the Schmidt cross terms. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def ptKet (M : Matrix α β ℂ) := partialTransposeB (ketbra (fun p : α × β => M p.1 p.2))

lemma pt_trace (M : Matrix α β ℂ) :
    (ptKet M).trace.re = ∑ i, svdSigma M i ^ 2 := by
  have he : (ptKet M).trace = (Mᴴ*M).trace := by
    simp only [ptKet,partialTransposeB,Matrix.trace,Matrix.diag,Matrix.of_apply,ketbra,
      vecOuter,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  let h := Matrix.posSemidef_conjTranspose_mul_self M
  rw [he,h.isHermitian.trace_eq_sum_eigenvalues,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [svdSigma,Real.sq_sqrt (h.eigenvalues_nonneg i)]

private lemma pt_decomp (M : Matrix α β ℂ) :
    let v := fun i j => tensorVec (svdLeft M i) (svdRight M j)
    ptKet M = ∑ i, ∑ j, ((svdSigma M i * svdSigma M j : ℝ):ℂ) •
      vecOuter (v i j) (v j i) := by
  dsimp only
  ext ⟨a,b⟩ ⟨c,d⟩
  have he := (matrix_svd M).2.2
  change M a d * star (M c b) = _
  conv_lhs => rw [he]
  simp only [Matrix.sum_apply,Matrix.smul_apply,vecOuter,Matrix.of_apply,tensorVec,
    smul_eq_mul,star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp; ring

private lemma schmidt_cross {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hh : H.PosSemidef) {x y : ι → ℂ}
    (hx : (H*ketbra x).trace.re ≤ 1) (hy : (H*ketbra y).trace.re ≤ 1) :
    -2 ≤ (H*vecOuter x y).trace.re + (H*vecOuter y x).trace.re := by
  have h := trace_mul_posSemidef_nonneg hh (ketbra_posSemidef (x+y))
  rw [show ketbra (x+y) = ketbra x + ketbra y + vecOuter x y + vecOuter y x by
    ext i j; simp [ketbra,vecOuter]; ring] at h
  simp only [Matrix.mul_add,Matrix.trace_add,Complex.add_re] at h
  linarith

private lemma schmidt_sum (s : β → ℝ) (hs : ∀ i, 0 ≤ s i) (f : β → β → ℝ)
    (hf : ∀ i j, (if i=j then 0 else -2) ≤ f i j + f j i) :
    (∑ i, s i^2) - (∑ i, s i)^2 ≤ ∑ i, ∑ j, s i * s j * f i j := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hf i j) (mul_nonneg (hs i) (hs j))))
  have he : ∀ i j, s i * s j * (if i=j then 0 else -2) =
      (if i=j then 2*s i^2 else 0) - 2*s i*s j := by
    intro i j; split
    · subst j; ring
    · ring
  have he2 : (∑ i, ∑ j, s i * s j * f j i) = ∑ i, ∑ j, s i * s j * f i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
    mul_add,Finset.sum_add_distrib,he2] at h
  simp only [← Finset.mul_sum,← Finset.sum_mul] at h
  linarith

private lemma ketbra_dot {ι : Type*} [Fintype ι] (x : ι → ℂ) : (ketbra x).trace = star x ⬝ᵥ x := by
  simp only [Matrix.trace,Matrix.diag,ketbra,vecOuter,Matrix.of_apply,dotProduct,Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma pure_dual_bound (M : Matrix α β ℂ) {H : Matrix (α × β) (α × β) ℂ}
    (hh : H.PosSemidef)
    (hd : ∀ u v, (H * kron (ketbra u) (ketbra v)).trace.re ≤
      ((ketbra u).trace * (ketbra v).trace).re) :
    (ptKet M).trace.re - (traceNorm M)^2 ≤ (H * ptKet M).trace.re := by
  let v := fun i j => tensorVec (svdLeft M i) (svdRight M j)
  have hdiag : ∀ i j, (H * ketbra (v i j)).trace.re ≤ 1 := by
    intro i j
    have h := hd (svdLeft M i) (svdRight M j)
    rw [kron_ketbra,ketbra_dot,ketbra_dot,(matrix_svd M).1,(matrix_svd M).2.1,ite_eq_left rfl,mul_one] at h
    exact h.trans (by split <;> simp)
  rw [pt_trace,pt_decomp]
  simp only [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply schmidt_sum (svdSigma M) (fun i => Real.sqrt_nonneg _)
    (fun i j => (H * vecOuter (v i j) (v j i)).trace.re)
  intro i j
  split
  · subst j
    exact add_nonneg (trace_mul_posSemidef_nonneg hh (ketbra_posSemidef _))
      (trace_mul_posSemidef_nonneg hh (ketbra_posSemidef _))
  · exact schmidt_cross hh (hdiag i j) (hdiag j i)

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
