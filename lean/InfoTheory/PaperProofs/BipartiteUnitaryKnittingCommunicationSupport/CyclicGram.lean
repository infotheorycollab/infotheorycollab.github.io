import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Leakage

/-! A permutation-pairing estimate. Averaging over all cyclic pairs works
also when the permutation has odd cycles. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma trace_slack {A : Matrix α α ℂ} (ha : A.PosSemidef) :
    ((A.trace.re : ℂ) • (1 : Matrix α α ℂ) - A).PosSemidef := by
  apply posSemidef_le_smul_one_of_eig ha
  intro i
  have h : A.trace.re = ∑ i, ha.isHermitian.eigenvalues i := by
    simpa [Complex.re_sum] using congr_arg Complex.re ha.isHermitian.trace_eq_sum_eigenvalues
  rw [h]
  exact Finset.single_le_sum (fun j _ => ha.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma gram_range {A B : Matrix α α ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (Aᵀ*B).trace.re ∧ (Aᵀ*B).trace.re ≤ A.trace.re * B.trace.re := by
  have h := trace_mul_posSemidef_nonneg (trace_slack ha.transpose) hb
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,
    Matrix.trace_transpose,smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at h
  exact ⟨trace_mul_posSemidef_nonneg ha.transpose hb,sub_nonneg.mp h⟩

lemma gram_unit {A : Matrix α α ℂ} (ha : A.PosSemidef) (had : ∀ i, (A i i).re ≤ 1)
    (i j : α) : ‖A i j‖ ≤ 1 := by
  let X := fun k : α => Matrix.single i k (1:ℂ)
  have hxy : ∀ k l, (X k*A*(X l)ᴴ).trace = A k l := by
    intro k l
    rw [Matrix.mul_assoc, Matrix.trace_single_mul,one_smul]
    simp [Matrix.mul_apply,X,Matrix.single_apply]
  have h := trace_young ha (X i) (X j) 1
  rw [hxy,hxy,hxy] at h
  linarith [had i,had j]

private lemma cyclic_rank_one (σ : Equiv.Perm α) (x : α → ℂ) :
    2 * (∑ i, ∑ j, ketbra x i j).re ≤
      (Fintype.card α : ℝ) * ∑ i, ((ketbra x i i).re + (ketbra x i (σ i)).re) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : α => (1:ℝ))
    (fun i => ‖x i + x (σ i)‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcs
  have hnorm := norm_sum_le Finset.univ (fun i => x i + x (σ i))
  rw [Finset.sum_add_distrib,Equiv.sum_comp σ x,← two_smul ℝ,norm_smul,Real.norm_of_nonneg zero_le_two] at hnorm
  have h1 : ∀ a b : ℂ, ‖a+b‖^2 = (a*star a).re + (b*star b).re + 2*(a*star b).re := by
    intro a b
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp; ring
  have he : (∑ i, ∑ j, ketbra x i j).re = ‖∑ i, x i‖^2 := by
    simp only [ketbra,vecOuter,Matrix.of_apply,← Finset.mul_sum,← Finset.sum_mul,
      ← star_sum,complex_mul_star_self]
    norm_cast
  rw [he]
  have h := (sq_le_sq₀ (by positivity) (by positivity)).mpr hnorm |>.trans hcs
  simp_rw [h1,Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [Equiv.sum_comp σ (fun i => (x i * star (x i)).re)] at h
  simp only [ketbra,vecOuter,Matrix.of_apply,Finset.sum_add_distrib]
  linarith

private lemma cyclic_psd (σ : Equiv.Perm α) {C : Matrix α α ℂ} (hc : C.PosSemidef) :
    2 * (∑ i, ∑ j, C i j).re ≤
      (Fintype.card α : ℝ) * ∑ i, ((C i i).re + (C i (σ i)).re) := by
  let v := fun k i => (hc.isHermitian.eigenvectorUnitary : Matrix α α ℂ) i k
  let a := hc.isHermitian.eigenvalues
  have he : ∀ i j, (C i j).re = ∑ k, a k * (ketbra (v k) i j).re := by
    intro i j
    conv_lhs => rw [posSemidef_eq_sum_ketbra hc]
    simp only [Matrix.sum_apply,Complex.re_sum,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  simp only [Complex.re_sum,he,← Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i k => a k * (ketbra (v k) i i).re +
      a k * (ketbra (v k) i (σ i)).re)]
  conv_lhs => arg 2; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [← mul_add,← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (cyclic_rank_one σ (v k)) (hc.eigenvalues_nonneg k)
  simp only [Complex.re_sum] at h
  unfold a
  linarith

lemma cyclic_gram (σ : Equiv.Perm α) {A B : Matrix α α ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (had : ∀ i, (A i i).re ≤ 1)
    {e : ℝ} (he : ∀ i, ‖B i (σ i)‖ ≤ e) :
    2 * (Aᵀ*B).trace.re ≤ (Fintype.card α : ℝ) *
      (B.trace.re + (Fintype.card α : ℝ)*e) := by
  let f := fun i : α => (i,i)
  let C := (kron A B).submatrix f f
  have hc : C.PosSemidef := (kron_posSemidef ha hb).submatrix f
  have ht : (Aᵀ*B).trace = ∑ i, ∑ j, C i j := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
    rw [Finset.sum_comm]
    rfl
  rw [ht]
  apply (cyclic_psd σ hc).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Matrix.trace,Complex.re_sum,show (Fintype.card α : ℝ)*e = ∑ _i : α, e by simp,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
  · have h : 0 ≤ B i i := hb.diag_nonneg
    obtain ⟨h0,h1⟩ := Complex.le_def.mp h
    change (A i i * B i i).re ≤ (B i i).re
    rw [Complex.mul_re,← h1,Complex.zero_im,mul_zero,sub_zero]
    exact mul_le_of_le_one_left h0 (had i)
  · change (A i (σ i) * B i (σ i)).re ≤ _
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (gram_unit ha had _ _)).trans (he i)

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
