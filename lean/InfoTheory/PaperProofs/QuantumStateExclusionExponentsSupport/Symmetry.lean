module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.RankOne

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset
open scoped ComplexOrder MatrixOrder
variable {J X : Type} {n : ℕ}

def tensor (n : ℕ) (A : Op J) : Op (Fin n → J) :=
  Matrix.of fun i j => ∏ k, A (i k) (j k)

def copies (n : ℕ) (a : J → ℂ) (i : Fin n → J) := ∏ k, a (i k)

theorem tensor_ket (a : J → ℂ) :
    tensor n (ket a) = ket (copies n a) := by
  ext i j
  simp [tensor, vecMulVec_apply, ket, copies, prod_mul_distrib]

theorem tensor_adjoint (A : Op J) :
    tensor n (Aᴴ) = (tensor n A)ᴴ := by
  ext i j
  simp [tensor]

variable [Fintype J]

theorem tensor_mul (A B : Op J) : tensor n (A * B) = tensor n A * tensor n B := by
  ext i j
  simp only [tensor, Matrix.mul_apply, of_apply, ← prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ : Fin n => J) fun k x => A (i k) x * B x (j k)

theorem tensor_psd {A : Op J} (hA : A.PosSemidef) : (tensor n A).PosSemidef := by
  classical
  let S := CFC.sqrt A
  have h : A = Sᴴ * S := by
    rw [show Sᴴ = S from (CFC.sqrt_nonneg A).isSelfAdjoint, CFC.sqrt_mul_sqrt_self _ hA.nonneg]
  rw [h, tensor_mul, tensor_adjoint]
  exact posSemidef_conjTranspose_mul_self _

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def shuffle (σ : Perm n) : Equiv.Perm (Fin n → J) where
  toFun i := i ∘ σ
  invFun i := i ∘ σ.symm
  left_inv i := by ext; simp
  right_inv i := by ext; simp

def symmetric (v : (Fin n → J) → ℂ) := ∀ σ : Perm n, ∀ i, v (shuffle σ i) = v i

omit [Fintype J] in
theorem symmetric_copies (a : J → ℂ) : symmetric (copies n a) :=
  fun σ i => Equiv.prod_comp σ (fun k => a (i k))

omit [Fintype J] in
theorem tensor_fixed (A : Op J) (σ : Perm n) :
    (tensor n A).submatrix (shuffle σ) (shuffle σ) = tensor n A := by
  ext i j
  exact Equiv.prod_comp σ (fun k => A (i k) (j k))

def twirl (M : Op (Fin n → J)) :=
  (Fintype.card (Perm n) : ℂ)⁻¹ • ∑ σ : Perm n, M.submatrix (shuffle σ) (shuffle σ)

omit [Fintype J] in
theorem twirl_fixed (M : Op (Fin n → J)) (σ : Perm n) (i j : Fin n → J) :
    twirl M (shuffle σ i) (shuffle σ j) = twirl M i j := by
  simp only [twirl, Matrix.smul_apply, Matrix.sum_apply, submatrix_apply]
  exact congrArg (fun z : ℂ => (Fintype.card (Perm n) : ℂ)⁻¹ • z)
    (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => M (shuffle τ i) (shuffle τ j)))

theorem twirl_vec (M : Op (Fin n → J)) (a : J → ℂ) :
    symmetric (twirl M *ᵥ copies n a) := by
  intro σ i
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp (shuffle (J := J) σ)
    (fun j => twirl M (shuffle σ i) j * copies n a j)]
  exact sum_congr rfl fun j _ => by rw [twirl_fixed, symmetric_copies a σ j]

theorem twirl_trace (M : Op (Fin n → J)) (A : Op J) :
    (twirl M * tensor n A).trace = (M * tensor n A).trace := by
  have h (σ : Perm n) :
      (M.submatrix (shuffle σ) (shuffle σ) * tensor n A).trace =
        (M * tensor n A).trace := by
    have k := submatrix_mul_equiv M (tensor n A) (shuffle σ) (shuffle σ) (shuffle σ)
    rw [tensor_fixed] at k
    rw [k]
    exact Equiv.sum_comp (shuffle (J := J) σ) (fun i => (M * tensor n A) i i)
  rw [twirl, Matrix.smul_mul, trace_smul, sum_mul, trace_sum]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, smul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

variable [DecidableEq J] [Fintype X]

omit [DecidableEq J] [Fintype J] in
theorem twirl_pos {M : Op (Fin n → J)} (h : M.PosSemidef) : (twirl M).PosSemidef := by
  have hs : 0 ≤ ∑ σ : Perm n, M.submatrix (shuffle σ) (shuffle σ) :=
    sum_nonneg fun σ _ => (h.submatrix (shuffle σ)).nonneg
  exact hs.posSemidef.smul (by positivity : 0 ≤ (Fintype.card (Perm n) : ℂ)⁻¹)

omit [Fintype J] in
theorem twirl_remainder (M : X → Op (Fin n → J)) :
    twirl (remainder M) = remainder (fun x => twirl (M x)) := by
  have h σ : (remainder M).submatrix (shuffle (n := n) σ) (shuffle σ) =
      1 - ∑ x, (M x).submatrix (shuffle σ) (shuffle σ) := by
    ext i j
    simp [remainder, Matrix.sum_apply, Matrix.one_apply]
  unfold twirl
  simp_rw [h]
  unfold remainder
  rw [sum_sub_distrib, smul_sub, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (by positivity), one_smul, sum_comm, smul_sum]

omit [Fintype J] in
theorem twirl_feasible {M : X → Op (Fin n → J)} (hM : M ∈ feasible X (Fin n → J)) :
    (fun x => twirl (M x)) ∈ feasible X (Fin n → J) := by
  rw [feasible_iff] at hM ⊢
  refine ⟨?_, fun x => twirl_pos (hM.2.1 x), sub_add_cancel _ _⟩
  rw [← twirl_remainder]
  exact twirl_pos hM.1

theorem twirl_risk (M : X → Op (Fin n → J)) (a : J → ℂ) (ρ : X → Op J)
    (w : ℝ) (p : X → ℝ) :
    risk (copies n a) (tensor n ∘ ρ) w p (fun x => twirl (M x)) =
    risk (copies n a) (tensor n ∘ ρ) w p M := by
  simp only [risk, Function.comp_apply, ← twirl_remainder, ← trace_ket, ← tensor_ket,
    twirl_trace]

omit [DecidableEq J] in
/-- Every range vector of a trimmed averaged effect is permutation invariant. -/
theorem twirl_trim_symmetric (M : Op (Fin n → J)) (a : J → ℂ)
    (v : (Fin n → J) → ℂ) :
    symmetric (trim (twirl M) (copies n a) *ᵥ v) := by
  rw [trim, smul_mulVec, ket_act]
  intro σ i
  simp only [Pi.smul_apply, twirl_vec M a σ i]

/-- Lemma 1(a). Joint optimization over all POVMs on the tensor product.
The weights include arbitrary priors as well as the unweighted problem. -/
theorem optimal_symmetric_rank_one (n : ℕ) (a : J → ℂ) (ρ : X → Op J)
    (hρ : ∀ x, (ρ x).PosSemidef) (w : ℝ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∃ M : X → Op (Fin n → J), IsMeasurement (remainder M) M ∧
      (∀ x, (M x).rank ≤ 1) ∧ (∀ x v, symmetric (M x *ᵥ v)) ∧
      ∀ N ∈ feasible X (Fin n → J), risk (copies n a) (tensor n ∘ ρ) w p M ≤
        risk (copies n a) (tensor n ∘ ρ) w p N := by
  obtain ⟨M, hM, hmin⟩ := risk_min (copies n a) (tensor n ∘ ρ) w p
  refine ⟨_, (feasible_iff _).mp (trim_feasible (twirl_feasible hM) (copies n a)),
    fun x => ket_scaled_rank _ _, fun x v => twirl_trim_symmetric _ _ _, fun N hN => ?_⟩
  exact (trim_risk (twirl_feasible hM) _ (ρ := tensor n ∘ ρ)
    (fun x => tensor_psd (hρ x)) w hp).trans ((twirl_risk M a ρ w p).le.trans (hmin N hN))

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
