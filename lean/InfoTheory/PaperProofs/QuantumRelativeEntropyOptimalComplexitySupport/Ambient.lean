import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Toss

/-! Exact dimensional padding for the rare-block lower bounds. -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Ambient
open Recovery (Op Hist power power_mul power_adj power_one)
variable {d D : ℕ}

def incl (h : d ≤ D) : Matrix (Fin D) (Fin d) ℂ :=
  Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0

lemma iso (h : d ≤ D) : (incl h)ᴴ * incl h = 1 := by
  ext i j
  simp [incl,Matrix.mul_apply,Matrix.one_apply,eq_comm]

def lift (h : d ≤ D) (A : DensityMatrix d) : DensityMatrix D where
  mat := incl h * A.mat * (incl h)ᴴ
  posSemidef := A.posSemidef.mul_mul_conjTranspose_same _
  trace_one := by rw [trace_mul_comm,← Matrix.mul_assoc,iso,one_mul,A.trace_one]

lemma rank (h : d ≤ D) (A : DensityMatrix d) : (lift h A).mat.rank ≤ d :=
  (rank_mul_le_left _ _).trans (rank_le_width _)

lemma order (h : d ≤ D) {A B : DensityMatrix d} {κ : ℝ} (hk : A.mat ≤ (κ:ℂ) • B.mat) :
    (lift h A).mat ≤ (κ:ℂ) • (lift h B).mat := by
  have ht := ((sub_nonneg.mpr hk).posSemidef.mul_mul_conjTranspose_same (incl h)).nonneg
  simpa only [lift,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,sub_nonneg] using ht

lemma log_intertwine (A : DensityMatrix d) (B : DensityMatrix D)
    (V : Matrix (Fin D) (Fin d) ℂ) (h : B.mat*V = V*A.mat) :
    stateLog B * V = V * stateLog A := by
  let X := (basis B)ᴴ * V * basis A
  have hp : diagR (eig B) * X = X * diagR (eig A) := by
    have ht := congrArg (fun P => (basis B)ᴴ * P * basis A) h
    rw [basis_diag A,basis_diag B,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      basis_left,one_mul] at ht
    simpa only [X, Matrix.mul_assoc,basis_left,Matrix.mul_one] using ht
  have hs : diagR (fun i => log (eig B i)) * X = X * diagR (fun i => log (eig A i)) := by
    ext i j
    have ht := congrFun (congrFun hp i) j
    simp only [diagR, Matrix.diagonal_mul, Matrix.mul_diagonal] at ht ⊢
    by_cases hx : X i j = 0
    · simp [hx]
    rw [mul_comm (X i j)] at ht ⊢
    have he : eig B i = eig A j := Complex.ofReal_injective (mul_right_cancel₀ hx ht)
    rw [he]
  have ht := congrArg (fun P => basis B * P * (basis A)ᴴ) hs
  dsimp only [X] at ht
  simp only [Matrix.mul_assoc,basis_right,Matrix.mul_one] at ht
  simp only [← Matrix.mul_assoc,basis_right,Matrix.one_mul] at ht
  simpa only [stateLog,Matrix.mul_assoc] using ht

lemma entropy (h : d ≤ D) (A B : DensityMatrix d) :
    entropyD (lift h A) (lift h B) = entropyD A B := by
  have hl (C : DensityMatrix d) : stateLog (lift h C) * incl h = incl h * stateLog C :=
    log_intertwine C _ _ (by simp [lift, Matrix.mul_assoc,iso])
  unfold entropyD
  change ((incl h * A.mat * (incl h)ᴴ * _).trace.re) = _
  rw [Matrix.mul_assoc (incl h) A.mat, Matrix.mul_assoc,trace_mul_comm (incl h),
    Matrix.mul_assoc,Matrix.mul_assoc, Matrix.sub_mul,hl,hl,← Matrix.mul_sub,
    ← Matrix.mul_assoc (incl h)ᴴ,iso,Matrix.one_mul]

variable {I J ι : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype ι]

theorem pull (m : ℕ) (V : Matrix J I ℂ) (hv : Vᴴ*V=1)
    (M : ι → Op (Hist m J)) (hp : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1) :
    ∃ N : ι → Op (Hist m I), (∀ i, (N i).PosSemidef) ∧ ∑ i, N i = 1 ∧
      ∀ i (B : Op I), (N i * power m B).trace = (M i * power m (V*B*Vᴴ)).trace := by
  refine ⟨fun i => (power m V)ᴴ * M i * power m V,
    fun i => (hp i).conjTranspose_mul_mul_same _,?_,?_⟩
  · dsimp only
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hs,Matrix.mul_one,← power_adj,← power_mul,hv,power_one]
  intro i B
  dsimp only
  rw [power_mul,power_mul,power_adj,Matrix.mul_assoc (power m V)ᴴ,Matrix.mul_assoc (power m V)ᴴ,trace_mul_comm (power m V)ᴴ] <;>
    simp only [Matrix.mul_assoc]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Ambient
