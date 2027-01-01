import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.JointTail

/-! Rotate each real/imaginary off-diagonal pair by 45 degrees.
Now a single formula covers all d² indices, including the diagonal. -/
noncomputable section
open Matrix Real Finset InfoTheory
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
variable {d : ℕ}

def c : ℂ := (1+Complex.I)/2
lemma two_star : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]

def basisOp (p : Fin d × Fin d) : Mat d :=
  Matrix.single p.1 p.2 c + Matrix.single p.2 p.1 (conj c)

lemma basis_herm (p : Fin d × Fin d) : (basisOp p).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [basisOp,Matrix.single,and_comm,add_comm,apply_ite star]

lemma basis_sq (i j : Fin d) :
    basisOp (i,j)*basisOp (i,j) = Matrix.single i i (1/2) + Matrix.single j j (1/2) := by
  have h : c*conj c=1/2 := by
    unfold c;apply Complex.ext <;> norm_num [two_star,Complex.div_ofNat_re,Complex.div_ofNat_im]
  have h' : c+conj c=1 := by simp [c,two_star];ring
  by_cases hij : i=j
  · subst j
    simp only [basisOp,← Matrix.single_add,h']
    norm_num
  simp [basisOp,Matrix.add_mul,Matrix.mul_add,hij,Ne.symm hij,h,mul_comm (conj c),add_comm]

lemma half_norm (i : Fin d) : ‖Matrix.single i i (1/2:ℂ)‖ ≤ 1/2 := by
  have he : Matrix.single i i (1/2:ℂ) = diagonal (fun j => if i=j then 1/2 else 0) := by
    ext a b
    by_cases h : a=b
    · subst b; simp [Matrix.single,Matrix.diagonal_apply]
    simp [Matrix.single,Matrix.diagonal_apply,h]
    grind
  rw [he,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  intro j
  split <;> norm_num

lemma basis_norm (p : Fin d × Fin d) : ‖basisOp p‖ ≤ 1 := by
  obtain ⟨i,j⟩ := p
  have hh := l2_opNorm_conjTranspose_mul_self (basisOp (i,j))
  rw [(basis_herm _).eq,basis_sq] at hh
  have ht := (norm_add_le (Matrix.single i i (1/2:ℂ)) _).trans (add_le_add (half_norm i) (half_norm j))
  nlinarith

lemma basis_orth (p r : Fin d × Fin d) :
    hs (basisOp p) (basisOp r) = if p=r then 1 else 0 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := r
  rw [hs,(basis_herm _).eq,basisOp,Matrix.add_mul,trace_add,trace_single_mul,trace_single_mul]
  simp only [basisOp,Matrix.add_apply,Matrix.single,Matrix.of_apply,smul_eq_mul,Prod.mk.injEq]
  split_ifs <;> try grind
  all_goals norm_num [c,two_star,Complex.div_ofNat_re,Complex.div_ofNat_im]

lemma basis_variance (d : ℕ) :
    ∑ p : Fin d × Fin d, basisOp p*basisOp p = (d:ℝ) • (1 : Mat d) := by
  rw [Fintype.sum_prod_type]
  simp_rw [basis_sq]
  ext i j
  simp only [Matrix.sum_apply,Matrix.add_apply,Finset.sum_add_distrib,Matrix.single,Matrix.of_apply,
    Matrix.smul_apply,Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simp [Complex.real_smul];ring
  have he (k : Fin d) : ¬(k=i ∧ k=j) := by grind
  simp [he,h]

def frame (d : ℕ) : Frame d (Fin d × Fin d) :=
  ⟨basisOp,by simp [sq],basis_herm,basis_orth,basis_norm,basis_variance d⟩

lemma reconstruct (ρ : DensityMatrix d) :
    ρ.mat = ∑ p, ((frame d).B p*ρ.mat).trace.re • (frame d).B p := by
  rw [Fintype.sum_prod_type]
  ext i j
  simp only [frame,basisOp,Matrix.add_mul,trace_add,trace_single_mul,smul_eq_mul,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,smul_add,Finset.sum_add_distrib]
  simp only [Matrix.single,Matrix.of_apply,ite_and,smul_ite,smul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  have he := congrFun (congrFun ρ.posSemidef.isHermitian.eq i) j
  rw [conjTranspose_apply,Complex.star_def] at he
  have hh : ρ.mat j i=conj (ρ.mat i j) := by rw [← he];simp
  rw [Finset.sum_comm]
  simp only [sum_ite_eq',mem_univ,↓reduceIte]
  rw [hh]
  generalize ρ.mat i j = z
  apply Complex.ext <;> norm_num [c,two_star,Complex.real_smul,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
