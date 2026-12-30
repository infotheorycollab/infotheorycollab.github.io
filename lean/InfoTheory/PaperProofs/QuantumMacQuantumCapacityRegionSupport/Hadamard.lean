module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# A degrading map for a classical-quantum complement

Index the two senders' product basis by X. The matrix V x has receiver rows
and environment columns. Thus on |x⟩⟨y| the receiver sees V x * (V y)ᴴ,
while the environment sees ((V y)ᴴ * V x)ᵀ. No commutativity, full-rank or
minimal-dilation hypothesis is needed.
-/
public section
noncomputable section

open Matrix
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

variable {X B E : Type} [Fintype X] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq B] [DecidableEq E]

def receiver (V : X → Matrix B E ℂ) (ρ : Matrix X X ℂ) : Matrix B B ℂ :=
  ∑ x, ∑ y, ρ x y • (V x * (V y)ᴴ)

def environment (V : X → Matrix B E ℂ) (ρ : Matrix X X ℂ) : Matrix E E ℂ :=
  ∑ x, ∑ y, ρ x y • ((V y)ᴴ * V x)ᵀ

/-- The diagonal measure-and-prepare form in the product basis. -/
def ClassicalComplement (V : X → Matrix B E ℂ) (σ : X → Matrix E E ℂ) : Prop :=
  ∀ ρ, environment V ρ = ∑ x, ρ x x • σ x

omit [Fintype E] [DecidableEq B] [DecidableEq E] in
theorem hadamard_branch_orthogonality {V : X → Matrix B E ℂ} {σ : X → Matrix E E ℂ}
    (hc : ClassicalComplement V σ) {x y : X} (hne : x ≠ y) :
    (V y)ᴴ * V x = 0 := by
  have h := hc (Matrix.single x y 1)
  have hd : ∀ z, (Matrix.single x y (1 : ℂ)) z z = 0 := by
    intro z
    simp [Matrix.single_apply]
    grind
  simp only [hd, zero_smul, Finset.sum_const_zero] at h
  have h' : ((V y)ᴴ * V x)ᵀ = 0 := by
    simpa [environment, Matrix.single_apply, ite_and, ite_smul] using h
  simpa using congrArg Matrix.transpose h'

omit [DecidableEq B] in
/-- A reflexive identity for a possibly singular Gram matrix, obtained
by inverting its nonzero eigenvalues. -/
private lemma gram_inner_inverse (A : Matrix B E ℂ) :
    ∃ Z : Matrix E E ℂ, (Aᴴ * A) * Z * (Aᴴ * A) = Aᴴ * A := by
  have h := isHermitian_conjTranspose_mul_self A
  let f : E → ℂ := RCLike.ofReal ∘ h.eigenvalues
  let U := Unitary.conjStarAlgAut ℂ (Matrix E E ℂ) h.eigenvectorUnitary
  have hd : Aᴴ * A = U (diagonal f) := h.spectral_theorem
  refine ⟨U (diagonal fun i => (f i)⁻¹), ?_⟩
  rw [hd, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 2
  funext i
  simp

omit [DecidableEq B] in
private lemma branch_projection (A : Matrix B E ℂ) :
    ∃ Q : Matrix B B ℂ, Qᴴ = Q ∧ Q * A = A ∧
      (∀ C : Matrix B E ℂ, Aᴴ * C = 0 → Q * C = 0) ∧
      ∃ L : Matrix E B ℂ, Q = A * L := by
  obtain ⟨Z, hZ⟩ := gram_inner_inverse A
  let L := Z * Aᴴ
  let Q := A * L
  have hfix : Q * A = A := by
    have hzero : A * (Z * (Aᴴ * A) - 1) = 0 := by
      apply (conjTranspose_mul_self_mul_eq_zero A _).mp
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hZ, sub_self]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero
    simpa only [Q, L, Matrix.mul_assoc] using hzero
  have hstar : Qᴴ = Q := by
    have h' : Aᴴ * Qᴴ = Aᴴ := by rw [← conjTranspose_mul, hfix]
    have h : Q * Qᴴ = Q := by
      change A * L * Qᴴ = A * L
      simp only [L, Matrix.mul_assoc, h']
    calc Qᴴ = (Q * Qᴴ)ᴴ := (congrArg Matrix.conjTranspose h).symm
         _ = Q * Qᴴ := by simp
         _ = Q := h
  refine ⟨Q, hstar, hfix, ?_, L, rfl⟩
  intro C hC
  simp [Q, L, Matrix.mul_assoc, hC]

/-- Orthogonal projections onto the branch ranges, including the unused subspace. -/
theorem branch_measurement {V : X → Matrix B E ℂ} {σ : X → Matrix E E ℂ}
    (hc : ClassicalComplement V σ) :
    ∃ Q : Option X → Matrix B B ℂ, (∑ i, (Q i)ᴴ * Q i) = 1 ∧
      ∀ i x, Q i * V x = if i = some x then V x else 0 := by
  choose P hP hfix hkill hL using fun x => branch_projection (V x)
  have hsel : ∀ i x, P i * V x = if i = x then V x else 0 := by
    intro i x
    split
    · subst i; exact hfix x
    · exact hkill i _ (hadamard_branch_orthogonality hc (by grind))
  have hpair : ∀ i x, P i * P x = if i = x then P x else 0 := by
    intro i x
    obtain ⟨L,h⟩ := hL x
    rw [h, ← Matrix.mul_assoc, hsel]
    split <;> simp
  let S := ∑ i, P i
  have hs : Sᴴ = S := by simp [S, Matrix.conjTranspose_sum, hP]
  have hs2 : S * S = S := by simp [S, Matrix.sum_mul, Matrix.mul_sum, hpair]
  refine ⟨fun i => Option.elim i (1 - S) P, ?_, ?_⟩
  · rw [Fintype.sum_option]
    change (1 - S)ᴴ * (1 - S) + (∑ i, (P i)ᴴ * P i) = 1
    simp only [conjTranspose_sub, conjTranspose_one, hs, hP, hpair, ite_true,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hs2]
    change 1 - S - (S - S) + S = 1
    abel
  · rintro (_ | i) x
    · change (1 - S) * V x = _
      simp [S, Matrix.sub_mul, Matrix.sum_mul, hsel]
    · simpa using hsel i x

/-- Prepare the bth row of W after selecting the cth row of Q. -/
private def rankOne (W : Matrix B E ℂ) (Q : Matrix B B ℂ) (bc : B × B) :
    Matrix E B ℂ :=
  Matrix.of fun i j => W bc.1 i * Q bc.2 j

omit [DecidableEq B] [DecidableEq E] in
private lemma rankOne_mass (W : Matrix B E ℂ) (Q : Matrix B B ℂ)
    (hn : (Wᴴ * W).trace = 1) :
    (∑ bc : B × B, (rankOne W Q bc)ᴴ * rankOne W Q bc) = Qᴴ * Q := by
  ext i j
  rw [← one_mul ((Qᴴ * Q) i j), ← hn]
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, trace, diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, rankOne, of_apply, star_mul]
  rw [Finset.sum_comm (f := fun k b => star (W b k) * W b k)]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

omit [Fintype E] [DecidableEq B] [DecidableEq E] in
private lemma rankOne_apply (W : Matrix B E ℂ) (Q : Matrix B B ℂ)
    (A : Matrix B E ℂ) (bc : B × B) (i j : E) :
    (rankOne W Q bc * A) i j = W bc.1 i * (Q * A) bc.2 j := by
  simp [rankOne, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

omit [Fintype E] [DecidableEq B] [DecidableEq E] in
private lemma rankOne_kill (W : Matrix B E ℂ) (Q : Matrix B B ℂ)
    (A : Matrix B E ℂ) (bc : B × B) (h : Q * A = 0) :
    rankOne W Q bc * A = 0 := by
  ext i j
  simp [rankOne_apply, h]

omit [DecidableEq B] [DecidableEq E] in
private lemma rankOne_prepare (W : Matrix B E ℂ) (Q : Matrix B B ℂ)
    (hn : (Wᴴ * W).trace = 1) (h : Q * W = W) :
    (∑ bc : B × B, (rankOne W Q bc * W) * (rankOne W Q bc * W)ᴴ) = (Wᴴ * W)ᵀ := by
  ext i j
  rw [← mul_one ((Wᴴ * W)ᵀ i j), ← hn]
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, trace, diag_apply, transpose_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, ↓rankOne_apply, ↓h, star_mul]
  rw [Finset.sum_comm (f := fun k b => star (W b k) * W b k)]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit [DecidableEq B] [DecidableEq E] in
/-- The output of the constructed map on a receiver matrix unit image. -/
private lemma recover_unit {V : X → Matrix B E ℂ} {σ : X → Matrix E E ℂ}
    (hc : ClassicalComplement V σ) (hn : ∀ x, ((V x)ᴴ * V x).trace = 1)
    (Q : Option X → Matrix B B ℂ)
    (hq : ∀ i x, Q i * V x = if i = some x then V x else 0)
    (t : Option X → X) (ht : ∀ x, t (some x) = x) (x y : X) :
    (∑ i, ∑ bc, rankOne (V (t i)) (Q i) bc * (V x * (V y)ᴴ) *
      (rankOne (V (t i)) (Q i) bc)ᴴ) = ((V y)ᴴ * V x)ᵀ := by
  simp_rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (V y)ᴴ, ← Matrix.conjTranspose_mul]
  rw [Finset.sum_eq_single (some x)]
  · rw [ht]
    by_cases he : x = y
    · subst y
      exact rankOne_prepare _ _ (hn x) (by simp [hq])
    · have hz : Q (some x) * V y = 0 := by simp [hq, he]
      simp [rankOne_kill _ _ _ _ hz, hadamard_branch_orthogonality hc he]
  · intro i _ hi
    have hz : Q i * V x = 0 := by simp [hq, hi]
    simp [rankOne_kill _ _ _ _ hz]
  · simp

/-- A Kraus family proving degradability on all input matrices, including
off-diagonal units. The unused output space prepares any fixed branch. -/
theorem hadamard_degrading [Nonempty X] {V : X → Matrix B E ℂ}
    {σ : X → Matrix E E ℂ} (hc : ClassicalComplement V σ)
    (hn : ∀ x, ((V x)ᴴ * V x).trace = 1) :
    ∃ K : Option X × B × B → Matrix E B ℂ, (∑ i, (K i)ᴴ * K i) = 1 ∧
      ∀ ρ, (∑ i, K i * receiver V ρ * (K i)ᴴ) = environment V ρ := by
  obtain ⟨Q,hQ,hq⟩ := branch_measurement hc
  let t : Option X → X := fun i => i.getD (Classical.arbitrary X)
  let K : Option X × B × B → Matrix E B ℂ :=
    fun i => rankOne (V (t i.1)) (Q i.1) i.2
  refine ⟨K, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun i _ => rankOne_mass _ _ (hn (t i))).trans hQ
  · intro ρ
    have hu : ∀ x y, (∑ i, K i * (V x * (V y)ᴴ) * (K i)ᴴ) = ((V y)ᴴ * V x)ᵀ := by
      intro x y
      rw [Fintype.sum_prod_type]
      exact recover_unit hc hn Q hq t (fun _ => rfl) x y
    unfold receiver environment
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, hu]

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion
