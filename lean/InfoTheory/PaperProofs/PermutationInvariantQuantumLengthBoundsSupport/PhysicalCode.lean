module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.PhaseReduction
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Permutation-invariant codes on `n` qubits

Definitions of Section I of the paper: an `n`-qubit Pauli operator and its weight, a PI
`((n, K, d))` code (orthogonal projector with permutation-invariant range and the
Knill--Laflamme conditions), and the transversal implementation of `Z^{1/m}` by `U^{⊗n}`.

The forward direction takes such a code to the collective Dicke equations
`DickeKnillLaflamme` with a diagonal gate: local operators of weight `< d` are spanned by
Paulis, `U` is diagonalized by a single-qubit unitary, and `J₊ˢ Wʳ` is a combination of
products of at most `s + r` single-qubit operators.
-/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset Matrix

/-! ### Definitions -/

/-- Computational-basis labels of `n` qubits. -/
abbrev Qubits (n : ℕ) := Fin n → Fin 2

/-- The single-qubit Pauli matrices `I, X, Y, Z`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The product operator `A₁ ⊗ ⋯ ⊗ Aₙ` in the computational basis. -/
def productOp {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun a b => ∏ i, A i (a i) (b i)

/-- The `n`-qubit Pauli operator with letters `P`. -/
def pauliString {n : ℕ} (P : Fin n → Fin 4) : Matrix (Qubits n) (Qubits n) ℂ :=
  productOp fun i => pauli (P i)

/-- Number of qubits on which a Pauli operator acts nontrivially. -/
def pauliWeight {n : ℕ} (P : Fin n → Fin 4) : ℕ := #{i | P i ≠ 0}

/-- Invariance of an `n`-qubit vector under all permutations of the qubits. -/
def IsPermInvariant {n : ℕ} (ψ : Qubits n → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (a : Qubits n), ψ (a ∘ σ) = ψ a

/-- `Q` is the orthogonal projector of a permutation-invariant `((n, K, d))` qubit code:
its range has dimension `K`, lies in `Sym^n(ℂ²)`, and satisfies the Knill--Laflamme
conditions for every Pauli operator of weight `< d`. -/
structure IsPICode (n K d : ℕ) (Q : Matrix (Qubits n) (Qubits n) ℂ) : Prop where
  hermitian : Qᴴ = Q
  idempotent : Q * Q = Q
  dimension : Q.trace = K
  symmetric : ∀ ψ, IsPermInvariant (Q *ᵥ ψ)
  knill_laflamme : ∀ P : Fin n → Fin 4, pauliWeight P < d →
    ∃ α : ℂ, Q * pauliString P * Q = α • Q

/-- `U^{⊗n}`. -/
def tensorPower (n : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qubits n) (Qubits n) ℂ :=
  productOp fun _ => U

/-- The code with projector `Q` implements `Z^{1/m}` transversally: there are a single-qubit
unitary `U`, a global phase `φ`, and an orthonormal basis `u, v` of the code with
`U^{⊗n} u = e^{iφ} u` and `U^{⊗n} v = e^{iφ} e^{iπ/m} v`. -/
def ImplementsPhaseGate {n : ℕ} (m : ℕ) (Q : Matrix (Qubits n) (Qubits n) ℂ) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ (φ : ℝ) (u v : Qubits n → ℂ),
    star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧
    Q = vecMulVec u (star u) + vecMulVec v (star v) ∧
    tensorPower n U *ᵥ u = Complex.exp (φ * Complex.I) • u ∧
    tensorPower n U *ᵥ v =
      (Complex.exp (φ * Complex.I) * Complex.exp (Real.pi / m * Complex.I)) • v

/-- Existence of a PI `((n, K, d))` qubit code. -/
def HasPICode (n K d : ℕ) : Prop := ∃ Q, IsPICode n K d Q

/-- Existence of a PI `((n, 2, d))` qubit code that implements `Z^{1/m}` transversally. -/
def HasTransversalPICode (n d m : ℕ) : Prop :=
  ∃ Q : Matrix (Qubits n) (Qubits n) ℂ, IsPICode n 2 d Q ∧ ImplementsPhaseGate m Q

/-- `n_min^PI(K, d)` (`eq:nmin_K`). -/
def nMinPICode (K d : ℕ) : ℕ := sInf {n | HasPICode n K d}

/-- `n_min^PI(d; m)` (`eq:nmin_m`). -/
def nMinTransversal (d m : ℕ) : ℕ := sInf {n | HasTransversalPICode n d m}

/-! ### Product operators -/

variable {n : ℕ}

lemma productOp_apply (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (a b : Qubits n) :
    productOp A a b = ∏ i, A i (a i) (b i) := rfl

lemma productOp_mul (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    productOp A * productOp B = productOp fun i => A i * B i := by
  ext a b
  simp only [Matrix.mul_apply, productOp_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib.symm

lemma productOp_one : productOp (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext a b
  rw [productOp_apply, Matrix.one_apply]
  simp only [Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : a = b
  · rw [if_pos h, if_pos (congrFun h)]
  · rw [if_neg h, if_neg fun hc => h (funext hc)]

lemma productOp_conjTranspose (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (productOp A)ᴴ = productOp fun i => (A i)ᴴ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, productOp_apply, star_prod]

/-- Multilinear expansion of a product operator. -/
lemma productOp_expand {C : Type*} [Fintype C] [DecidableEq C]
    (k : Fin n → C → ℂ) (B : C → Matrix (Fin 2) (Fin 2) ℂ) :
    productOp (fun i => ∑ c, k i c • B c) =
      ∑ f : Fin n → C, (∏ i, k i (f i)) • productOp fun i => B (f i) := by
  ext a b
  simp only [productOp_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib

/-- Number of sites on which a product operator is not the identity. -/
def opWeight (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : ℕ := #{i | A i ≠ 1}

private def pauliCoeff (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2, Complex.I * (M 0 1 - M 1 0) / 2,
    (M 0 0 - M 1 1) / 2]

private lemma pauli_expand (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = ∑ p, pauliCoeff M p • pauli p := by
  ext i j
  rw [Matrix.sum_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [pauliCoeff, pauli] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

private lemma pauliCoeff_one {p : Fin 4} (hp : p ≠ 0) : pauliCoeff 1 p = 0 := by
  fin_cases p <;> simp_all [pauliCoeff]

/-- A product operator is a combination of Pauli operators supported where it is nontrivial. -/
lemma productOp_mem_of_pauli {S : Submodule ℂ (Matrix (Qubits n) (Qubits n) ℂ)} {d : ℕ}
    (hS : ∀ P : Fin n → Fin 4, pauliWeight P < d → pauliString P ∈ S)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hA : opWeight A < d) : productOp A ∈ S := by
  have h : productOp A = ∑ f : Fin n → Fin 4, (∏ i, pauliCoeff (A i) (f i)) •
      productOp fun i => pauli (f i) := by
    rw [← productOp_expand (fun i => pauliCoeff (A i)) pauli]
    exact congrArg productOp (funext fun i => pauli_expand (A i))
  rw [h]
  refine S.sum_mem fun f _ => ?_
  by_cases hf : ∃ i, A i = 1 ∧ f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := hf
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, pauliCoeff_one hfi]), zero_smul]
    exact S.zero_mem
  · push Not at hf
    refine S.smul_mem _ (hS f (lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) hA))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h1 => hi (hf i h1)

/-! ### Knill--Laflamme conditions for a pair of vectors -/

/-- Operators whose compression to `span {u, v}` is scalar. -/
def klSpace (u v : Qubits n → ℂ) : Submodule ℂ (Matrix (Qubits n) (Qubits n) ℂ) where
  carrier := {E | star u ⬝ᵥ (E *ᵥ u) = star v ⬝ᵥ (E *ᵥ v) ∧
    star v ⬝ᵥ (E *ᵥ u) = 0 ∧ star u ⬝ᵥ (E *ᵥ v) = 0}
  add_mem' := by
    rintro E F ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    simp only [Set.mem_setOf_eq, Matrix.add_mulVec, dotProduct_add, h1, h2, h3, k1, k2, k3,
      add_zero, and_self]
  zero_mem' := by simp
  smul_mem' := by
    rintro c E ⟨h1, h2, h3⟩
    simp only [Set.mem_setOf_eq, Matrix.smul_mulVec, dotProduct_smul, h1, h2, h3, smul_zero,
      and_self]

lemma mem_klSpace {u v : Qubits n → ℂ} {E : Matrix (Qubits n) (Qubits n) ℂ} :
    E ∈ klSpace u v ↔ star u ⬝ᵥ (E *ᵥ u) = star v ⬝ᵥ (E *ᵥ v) ∧
      star v ⬝ᵥ (E *ᵥ u) = 0 ∧ star u ⬝ᵥ (E *ᵥ v) = 0 := Iff.rfl

private lemma star_dot_swap (u v : Qubits n → ℂ) : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  rw [Matrix.star_dotProduct]

private lemma rank_one_sandwich (a b c e : Qubits n → ℂ)
    (E : Matrix (Qubits n) (Qubits n) ℂ) :
    vecMulVec a b * E * vecMulVec c e = (b ⬝ᵥ (E *ᵥ c)) • vecMulVec a e := by
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma rank_one_mulVec (a b c : Qubits n → ℂ) :
    vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  rw [Matrix.vecMulVec_mulVec]
  ext i
  simp [mul_comm]

/-- For an orthonormal pair, scalar compression of `E` is membership in `klSpace`. -/
lemma compression_iff {u v : Qubits n → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (huv : star u ⬝ᵥ v = 0) (E : Matrix (Qubits n) (Qubits n) ℂ) :
    (∃ α : ℂ, (vecMulVec u (star u) + vecMulVec v (star v)) * E *
        (vecMulVec u (star u) + vecMulVec v (star v)) =
          α • (vecMulVec u (star u) + vecMulVec v (star v))) ↔ E ∈ klSpace u v := by
  have hvu : star v ⬝ᵥ u = 0 := by rw [star_dot_swap, huv, star_zero]
  have hexp : (vecMulVec u (star u) + vecMulVec v (star v)) * E *
      (vecMulVec u (star u) + vecMulVec v (star v)) =
      (star u ⬝ᵥ (E *ᵥ u)) • vecMulVec u (star u) + (star u ⬝ᵥ (E *ᵥ v)) • vecMulVec u (star v) +
      ((star v ⬝ᵥ (E *ᵥ u)) • vecMulVec v (star u) +
        (star v ⬝ᵥ (E *ᵥ v)) • vecMulVec v (star v)) := by
    rw [add_mul, add_mul, mul_add, mul_add, rank_one_sandwich, rank_one_sandwich,
      rank_one_sandwich, rank_one_sandwich]
  constructor
  · rintro ⟨α, h⟩
    rw [hexp] at h
    have key (p q : Qubits n → ℂ) := congrArg (fun M => star p ⬝ᵥ (M *ᵥ q)) h
    have h1 := key u u
    have h2 := key v v
    have h3 := key v u
    have h4 := key u v
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, rank_one_mulVec, dotProduct_add,
      dotProduct_smul, hu, hv, huv, hvu, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      at h1 h2 h3 h4
    exact ⟨h1.trans h2.symm, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨star u ⬝ᵥ (E *ᵥ u), ?_⟩
    rw [hexp, h2, h3, ← h1, zero_smul, zero_smul, add_zero, zero_add, smul_add]

lemma klSpace_adjoint {u v : Qubits n → ℂ} {E : Matrix (Qubits n) (Qubits n) ℂ}
    (h : Eᴴ ∈ klSpace u v) : E ∈ klSpace u v := by
  have hadj (p q : Qubits n → ℂ) : star p ⬝ᵥ (E *ᵥ q) = star (star q ⬝ᵥ (Eᴴ *ᵥ p)) := by
    rw [Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [hadj, hadj, h1], by rw [hadj, h3, star_zero], by rw [hadj, h2, star_zero]⟩

/-! ### Collective operators are local -/

/-- Combinations of product operators that are nontrivial on at most `k` sites. -/
def localSpan (n k : ℕ) : Submodule ℂ (Matrix (Qubits n) (Qubits n) ℂ) :=
  Submodule.span ℂ {E | ∃ A : Fin n → Matrix (Fin 2) (Fin 2) ℂ, opWeight A ≤ k ∧ productOp A = E}

/-- `M` acting on qubit `i`. -/
def siteOp (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qubits n) (Qubits n) ℂ :=
  productOp (Function.update (fun _ => 1) i M)

/-- The collective operator `∑ᵢ Mᵢ`. -/
def collective (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qubits n) (Qubits n) ℂ :=
  ∑ i, siteOp i M

private lemma localSpan_mul_siteOp {k : ℕ} {E : Matrix (Qubits n) (Qubits n) ℂ}
    (hE : E ∈ localSpan n k) (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    E * siteOp i M ∈ localSpan n (k + 1) := by
  refine Submodule.span_induction (p := fun E _ => E * siteOp i M ∈ localSpan n (k + 1))
    ?_ ?_ ?_ ?_ hE
  · rintro _ ⟨A, hA, rfl⟩
    let B : Fin n → Matrix (Fin 2) (Fin 2) ℂ := Function.update (fun _ => 1) i M
    refine Submodule.subset_span ⟨fun j => A j * B j, ?_, (productOp_mul A B).symm⟩
    refine (Finset.card_le_card (t := insert i ({j | A j ≠ 1} : Finset (Fin n))) fun j hj => ?_).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hA))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
    by_cases hji : j = i
    · exact Or.inl hji
    · right
      intro h
      exact hj (by rw [h, one_mul]; exact Function.update_of_ne hji _ _)
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro E F _ _ h1 h2
    rw [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro c E _ h
    rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h

lemma localSpan_mul_collective {k : ℕ} {E : Matrix (Qubits n) (Qubits n) ℂ}
    (hE : E ∈ localSpan n k) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    E * collective n M ∈ localSpan n (k + 1) := by
  rw [collective, Finset.mul_sum]
  exact Submodule.sum_mem _ fun i _ => localSpan_mul_siteOp hE i M

private lemma localSpan_mul_collective_pow {k : ℕ} {E : Matrix (Qubits n) (Qubits n) ℂ}
    (hE : E ∈ localSpan n k) (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℕ) :
    E * collective n M ^ r ∈ localSpan n (k + r) := by
  induction r with
  | zero => simpa using hE
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact localSpan_mul_collective ih M

lemma collective_pow_mem_localSpan (M N : Matrix (Fin 2) (Fin 2) ℂ) (s r : ℕ) :
    collective n M ^ s * collective n N ^ r ∈ localSpan n (s + r) := by
  have h1 : (1 : Matrix (Qubits n) (Qubits n) ℂ) ∈ localSpan n 0 :=
    Submodule.subset_span ⟨fun _ => 1, by simp [opWeight], productOp_one⟩
  have h2 := localSpan_mul_collective_pow h1 M s
  rw [one_mul, zero_add] at h2
  exact localSpan_mul_collective_pow h2 N r

/-- `|1⟩⟨0|`. -/
def raiseQubit : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
/-- `|1⟩⟨1|`. -/
def numberQubit : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-! ### Hamming weight and symmetric vectors -/

/-- Hamming weight of a label. -/
def qWeight (a : Qubits n) : ℕ := #{i | a i = 1}

lemma qWeight_le (a : Qubits n) : qWeight a ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

lemma siteOp_mulVec (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Qubits n → ℂ)
    (a : Qubits n) :
    (siteOp i M *ᵥ ψ) a = ∑ c : Fin 2, M (a i) c * ψ (Function.update a i c) := by
  rw [Matrix.mulVec, dotProduct]
  symm
  refine Finset.sum_of_injOn (fun c : Fin 2 => Function.update a i c)
    (fun c _ e _ h => by simpa using congrFun h i) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    ?_ ?_
  · intro b _ hb
    have hex : ∃ j, j ≠ i ∧ a j ≠ b j := by
      by_contra! h
      refine hb ⟨b i, by simp, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, h j hj]
    obtain ⟨j, hji, hab⟩ := hex
    rw [siteOp, productOp_apply, Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
    rw [Function.update_of_ne hji, Matrix.one_apply_ne hab]
  · intro c _
    congr 1
    rw [siteOp, productOp_apply, Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      rw [Function.update_of_ne hji, Function.update_of_ne hji, Matrix.one_apply_eq]
    · simp

private lemma fin2_ne_one {c : Fin 2} (h : c ≠ 1) : c = 0 := by omega

lemma collective_number_mulVec (ψ : Qubits n → ℂ) (a : Qubits n) :
    (collective n numberQubit *ᵥ ψ) a = (qWeight a : ℂ) * ψ a := by
  have hsite (i : Fin n) : (siteOp i numberQubit *ᵥ ψ) a = if a i = 1 then ψ a else 0 := by
    rw [siteOp_mulVec, Fin.sum_univ_two]
    split_ifs with h
    · have h1 : Function.update a i (1 : Fin 2) = a := by rw [← h]; exact Function.update_eq_self i a
      rw [h, h1]; simp [numberQubit]
    · rw [fin2_ne_one h]; simp [numberQubit]
  rw [collective, Matrix.sum_mulVec, Finset.sum_apply]
  simp_rw [hsite]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma qWeight_update_zero {a : Qubits n} {i : Fin n} (h : a i = 1) :
    qWeight (Function.update a i 0) = qWeight a - 1 := by
  have hset : ({j | Function.update a i (0 : Fin 2) j = 1} : Finset (Fin n)) =
      ({j | a j = 1} : Finset (Fin n)).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [qWeight, hset, Finset.card_erase_of_mem (by simp [h])]
  rfl

lemma collective_raise_mulVec (g : ℕ → ℂ) (a : Qubits n) :
    (collective n raiseQubit *ᵥ fun b => g (qWeight b)) a =
      (qWeight a : ℂ) * g (qWeight a - 1) := by
  have hsite (i : Fin n) : (siteOp i raiseQubit *ᵥ fun b => g (qWeight b)) a =
      if a i = 1 then g (qWeight a - 1) else 0 := by
    rw [siteOp_mulVec, Fin.sum_univ_two]
    split_ifs with h
    · rw [qWeight_update_zero h, h]; simp [raiseQubit]
    · rw [fin2_ne_one h]; simp [raiseQubit]
  rw [collective, Matrix.sum_mulVec, Finset.sum_apply]
  simp_rw [hsite]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma collective_number_pow_mulVec (g : ℕ → ℂ) (r : ℕ) :
    (collective n numberQubit ^ r *ᵥ fun b => g (qWeight b)) =
      fun b => (qWeight b : ℂ) ^ r * g (qWeight b) := by
  induction r with
  | zero => funext b; simp
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext a
    rw [collective_number_mulVec]
    ring

lemma collective_raise_pow_mulVec (g : ℕ → ℂ) (s : ℕ) :
    (collective n raiseQubit ^ s *ᵥ fun b => g (qWeight b)) =
      fun b => ((qWeight b).descFactorial s : ℂ) * g (qWeight b - s) := by
  induction s with
  | zero => funext b; simp
  | succ s ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext a
    rw [collective_raise_mulVec (fun w => ((w.descFactorial s : ℕ) : ℂ) * g (w - s))]
    rcases Nat.eq_zero_or_pos (qWeight a) with h | h
    · rw [h]; simp
    · obtain ⟨w, hw⟩ : ∃ w, qWeight a = w + 1 := ⟨qWeight a - 1, by omega⟩
      rw [hw, Nat.add_sub_cancel, Nat.succ_descFactorial_succ,
        show w + 1 - (s + 1) = w - s by omega]
      push_cast
      ring

/-- A permutation-invariant vector depends only on the Hamming weight. -/
lemma IsPermInvariant.eq_of_weight {ψ : Qubits n → ℂ} (h : IsPermInvariant ψ) {a b : Qubits n}
    (hab : qWeight a = qWeight b) : ψ a = ψ b := by
  have hcard : Fintype.card {i // a i = 1} = Fintype.card {i // b i = 1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact hab
  let e : {i // a i = 1} ≃ {i // b i = 1} := Fintype.equivOfCardEq hcard
  have hσ : b ∘ e.extendSubtype = a := by
    funext i
    by_cases hi : a i = 1
    · rw [Function.comp_apply, hi]; exact e.extendSubtype_mem i hi
    · have h2 : b (e.extendSubtype i) ≠ 1 := e.extendSubtype_not_mem i hi
      rw [Function.comp_apply, fin2_ne_one h2, fin2_ne_one hi]
  rw [← h e.extendSubtype b, hσ]

/-- The label `1ʷ0ⁿ⁻ʷ`. -/
def stdLabel (n w : ℕ) : Qubits n := fun i => if i.val < w then 1 else 0

lemma qWeight_stdLabel {w : ℕ} (hw : w ≤ n) : qWeight (stdLabel n w) = w := by
  have h : ({i | stdLabel n w i = 1} : Finset (Fin n)) =
      Finset.univ.map (Fin.castLEEmb hw) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, stdLabel, Finset.mem_map]
    constructor
    · intro hi
      have hi' : i.val < w := by by_contra hc; simp [hc] at hi
      exact ⟨⟨i.val, hi'⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      simp
  rw [qWeight, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! ### Dicke coordinates -/

/-- Extension by zero of Dicke amplitudes. -/
def extAmp (x : Fin (n + 1) → ℂ) (w : ℕ) : ℂ := if h : w < n + 1 then x ⟨w, h⟩ else 0

/-- Coefficient of a Dicke vector at labels of weight `w`: `x_w / √(n choose w)`. -/
def dickeAmp (x : Fin (n + 1) → ℂ) (w : ℕ) : ℂ := extAmp x w / ((√(n.choose w : ℝ) : ℝ) : ℂ)

/-- `∑_w x_w |D^n_w⟩` in the computational basis. -/
def dickeVec (x : Fin (n + 1) → ℂ) : Qubits n → ℂ := fun a => dickeAmp x (qWeight a)

lemma extAmp_fin (x : Fin (n + 1) → ℂ) (w : Fin (n + 1)) : extAmp x w.val = x w := by
  rw [extAmp, dif_pos w.isLt]

private lemma sqrt_choose_ne {w : ℕ} (hw : w ≤ n) : ((√(n.choose w : ℝ) : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hw
  exact_mod_cast (Real.sqrt_pos.mpr this).ne'

private lemma sqrt_choose_mul_self (w : ℕ) :
    ((√(n.choose w : ℝ) : ℝ) : ℂ) * ((√(n.choose w : ℝ) : ℝ) : ℂ) = (n.choose w : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

/-- Every permutation-invariant vector is a Dicke vector. -/
lemma IsPermInvariant.exists_dicke {ψ : Qubits n → ℂ} (h : IsPermInvariant ψ) :
    ∃ x : Fin (n + 1) → ℂ, ψ = dickeVec x := by
  refine ⟨fun w => ψ (stdLabel n w.val) * ((√(n.choose w.val : ℝ) : ℝ) : ℂ), funext fun a => ?_⟩
  have hw := qWeight_le a
  rw [dickeVec, dickeAmp, extAmp, dif_pos (Nat.lt_succ_of_le hw),
    mul_div_cancel_right₀ _ (sqrt_choose_ne hw)]
  exact h.eq_of_weight (qWeight_stdLabel hw).symm

private lemma qWeight_comp_perm (σ : Equiv.Perm (Fin n)) (a : Qubits n) :
    qWeight (a ∘ σ) = qWeight a := by
  rw [qWeight, qWeight]
  refine Finset.card_bij (fun i _ => σ i) ?_ (fun _ _ _ _ h => σ.injective h) ?_
  · intro i hi; simpa using hi
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩

lemma dickeVec_permInvariant (x : Fin (n + 1) → ℂ) : IsPermInvariant (dickeVec x) :=
  fun σ a => by rw [dickeVec, dickeVec, qWeight_comp_perm]

/-! ### Sums over labels with a prescribed part -/

/-- Summation over labels that agree with `α` on `S`, by the number of ones outside `S`. -/
lemma sum_fixed_on (S : Finset (Fin n)) (α : Qubits n) (Φ : ℕ → ℂ) :
    (∑ a : Qubits n, if ∀ i ∈ S, a i = α i then Φ (#{i ∈ Sᶜ | a i = 1}) else 0) =
      ∑ k ∈ range (n - #S + 1), ((n - #S).choose k : ℂ) * Φ k := by
  have hc : #(Sᶜ) = n - #S := by rw [Finset.card_compl, Fintype.card_fin]
  have h := Finset.sum_powerset_apply_card Φ (x := Sᶜ)
  rw [hc] at h
  simp only [nsmul_eq_mul] at h
  rw [← h, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun a _ => {i ∈ Sᶜ | a i = 1})
    (fun T _ i => if i ∈ S then α i else if i ∈ T then 1 else 0) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro T _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    rw [if_pos hi]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    funext i
    by_cases hi : i ∈ S
    · simp only [hi, if_true]; exact (ha i hi).symm
    · simp only [hi, if_false, Finset.mem_filter, Finset.mem_compl, not_false_eq_true, true_and]
      split_ifs with h1
      · exact h1.symm
      · exact (fin2_ne_one h1).symm
  · intro T hT
    have hT' := Finset.mem_powerset.mp hT
    ext i
    simp only [Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ⟨hi, h1⟩
      rw [if_neg hi] at h1
      by_contra hc
      simp [hc] at h1
    · intro hi
      have hiS := Finset.mem_compl.mp (hT' hi)
      exact ⟨hiS, by simp [hiS, hi]⟩
  · intro a _; rfl

/-- Summation over all labels by Hamming weight. -/
lemma sum_by_weight (Φ : ℕ → ℂ) :
    (∑ a : Qubits n, Φ (qWeight a)) = ∑ k ∈ range (n + 1), (n.choose k : ℂ) * Φ k := by
  have h := sum_fixed_on (n := n) ∅ 0 Φ
  simpa [qWeight] using h

/-! ### Matrix elements of the collective operators -/

private lemma choose_desc_sq {u s : ℕ} (h : u + s ≤ n) :
    (n.choose (u + s) : ℝ) * ((u + s).descFactorial s : ℝ) ^ 2 =
      shiftElemSq n u s * (n.choose u : ℝ) := by
  induction s with
  | zero => simp [shiftElemSq]
  | succ s ih =>
    have ih' := ih (by omega)
    have hc := Nat.choose_succ_right_eq n (u + s)
    have hd : (u + (s + 1)).descFactorial (s + 1) = (u + s + 1) * (u + s).descFactorial s := by
      rw [← add_assoc, Nat.succ_descFactorial_succ]
    have hsq : shiftElemSq n u (s + 1) =
        shiftElemSq n u s * (((u + (s + 1) : ℕ) : ℝ) * ((n - (u + s) : ℕ) : ℝ)) := by
      rw [shiftElemSq, Finset.prod_Icc_succ_top (by omega)]
      congr 3
      omega
    have hc' : (n.choose (u + s + 1) : ℝ) * ((u + s + 1 : ℕ) : ℝ) =
        n.choose (u + s) * ((n - (u + s) : ℕ) : ℝ) := by exact_mod_cast hc
    rw [hd, hsq, ← add_assoc, Nat.cast_mul]
    linear_combination ((u + s + 1 : ℕ) : ℝ) * ((u + s).descFactorial s : ℝ) ^ 2 * hc' +
      (((u + s + 1 : ℕ) : ℝ) * ((n - (u + s) : ℕ) : ℝ)) * ih'

/-- `√(n choose u+s) · (u+s)!/u! = L_s(n, u) √(n choose u)`. -/
lemma sqrt_choose_desc {u s : ℕ} (h : u + s ≤ n) :
    √(n.choose (u + s) : ℝ) * ((u + s).descFactorial s : ℝ) =
      shiftElem n u s * √(n.choose u : ℝ) := by
  have h1 := choose_desc_sq h
  rw [shiftElem, ← Real.sqrt_mul (shiftElemSq_pos h).le, ← h1, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Terms of `collectiveShift` as a function on `ℕ`. -/
def shiftTerm (x y : Fin (n + 1) → ℂ) (s : ℕ) (q : ℕ → ℂ) (w : ℕ) : ℂ :=
  if w + s ≤ n then star (extAmp y (w + s)) * extAmp x w * (shiftElem n w s : ℂ) * q w else 0

lemma collectiveShift_eq_range (x y : Fin (n + 1) → ℂ) (s r : ℕ) :
    collectiveShift x y s r =
      ∑ w ∈ range (n + 1), shiftTerm x y s (fun w => (w : ℂ) ^ r) w := by
  rw [← Fin.sum_univ_eq_sum_range, collectiveShift]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w.val + s ≤ n
  · rw [dif_pos h, shiftTerm, if_pos h, extAmp_fin, extAmp, dif_pos (by omega)]
    simp
  · rw [dif_neg h, shiftTerm, if_neg h]

private lemma sum_range_shift {f : ℕ → ℂ} {s : ℕ} (hf : ∀ w < s, f w = 0) :
    (∑ w ∈ range (n + 1), f w) = ∑ u ∈ range (n + 1), if u + s ≤ n then f (u + s) else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_of_injOn (fun u => u + s) (fun a _ b _ h => by simpa using h) ?_ ?_
    (fun _ _ => rfl)
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hu
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro w hw hnot
    apply hf
    by_contra hc
    refine hnot ⟨w - s, ?_, by simp only; omega⟩
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hw ⊢
    omega

/-- **Matrix elements of `J₊ˢ Wʳ`** between Dicke vectors on `n` qubits. -/
lemma dicke_collective_element (x y : Fin (n + 1) → ℂ) (s r : ℕ) :
    star (dickeVec y) ⬝ᵥ
      ((collective n raiseQubit ^ s * collective n numberQubit ^ r) *ᵥ dickeVec x) =
        collectiveShift x y s r := by
  have hv : (collective n raiseQubit ^ s * collective n numberQubit ^ r) *ᵥ dickeVec x =
      fun b => ((qWeight b).descFactorial s : ℂ) *
        (((qWeight b - s : ℕ) : ℂ) ^ r * dickeAmp x (qWeight b - s)) := by
    rw [← Matrix.mulVec_mulVec]
    change _ *ᵥ (_ *ᵥ fun b => dickeAmp x (qWeight b)) = _
    rw [collective_number_pow_mulVec,
      collective_raise_pow_mulVec (fun w => (w : ℂ) ^ r * dickeAmp x w)]
  rw [hv, dotProduct]
  have hsum := sum_by_weight (n := n) (fun w => star (dickeAmp y w) *
    ((w.descFactorial s : ℂ) * (((w - s : ℕ) : ℂ) ^ r * dickeAmp x (w - s))))
  refine (Eq.trans rfl hsum).trans ?_
  rw [sum_range_shift (s := s) (fun w hw => by
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hw]; simp), collectiveShift_eq_range]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [shiftTerm]
  split_ifs with h
  · rw [Nat.add_sub_cancel, dickeAmp, dickeAmp, star_div₀, ← sqrt_choose_mul_self (u + s)]
    have h1 := sqrt_choose_ne h
    have h2 := sqrt_choose_ne (n := n) (w := u) (by omega)
    have h3 : ((√(n.choose (u + s) : ℝ) : ℝ) : ℂ) * ((u + s).descFactorial s : ℂ) =
        (shiftElem n u s : ℂ) * ((√(n.choose u : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) (sqrt_choose_desc h)
    have h4 : star ((√(n.choose (u + s) : ℝ) : ℝ) : ℂ) = ((√(n.choose (u + s) : ℝ) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [h4]
    field_simp
    linear_combination (star (extAmp y (u + s)) * (u : ℂ) ^ r * extAmp x u) * h3
  · rfl

lemma dicke_inner (x y : Fin (n + 1) → ℂ) :
    star (dickeVec y) ⬝ᵥ dickeVec x = ∑ w, star (y w) * x w := by
  have h := dicke_collective_element x y 0 0
  simp only [pow_zero, mul_one, Matrix.one_mulVec] at h
  rw [h, collectiveShift]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : w.val + 0 ≤ n := by omega
  rw [dif_pos hw]
  simp [shiftElem, shiftElemSq]

lemma collectiveShift_zero (x y : Fin (n + 1) → ℂ) (r : ℕ) :
    collectiveShift x y 0 r = ∑ w, star (y w) * x w * ((w.val : ℝ) : ℂ) ^ r := by
  rw [collectiveShift]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : w.val + 0 ≤ n := by omega
  rw [dif_pos hw]
  simp [shiftElem, shiftElemSq]

/-- The collective Knill--Laflamme equations in uniform form (shift `s = 0` included). -/
lemma dickeKnillLaflamme_iff {d : ℕ} (x y : Fin (n + 1) → ℂ) :
    DickeKnillLaflamme d x y ↔
      star (dickeVec x) ⬝ᵥ dickeVec x = 1 ∧ star (dickeVec y) ⬝ᵥ dickeVec y = 1 ∧
      star (dickeVec y) ⬝ᵥ dickeVec x = 0 ∧
      ∀ s r, s + r < d → collectiveShift x x s r = collectiveShift y y s r ∧
        collectiveShift x y s r = 0 ∧ collectiveShift y x s r = 0 := by
  have hreal (z : Fin (n + 1) → ℂ) (r : ℕ) :
      (∑ w, star (z w) * z w * ((w.val : ℝ) : ℂ) ^ r) =
        ((∑ w : Fin (n + 1), (star (z w) * z w).re * (w.val : ℝ) ^ r : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h : star (z w) * z w = (((star (z w) * z w).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [Complex.mul_im, mul_comm]
    rw [h]
    push_cast
    simp
  have hnorm (z : Fin (n + 1) → ℂ) : star (dickeVec z) ⬝ᵥ dickeVec z =
      ((∑ w : Fin (n + 1), (star (z w) * z w).re : ℝ) : ℂ) := by
    have h := hreal z 0
    simp only [pow_zero, mul_one] at h
    rw [dicke_inner, h]
  constructor
  · intro C
    refine ⟨by rw [hnorm, C.norm_x]; simp, by rw [hnorm, C.norm_y]; simp,
      by rw [dicke_inner, C.orthogonal], fun s r hsr => ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hr : r < d := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [collectiveShift_zero, collectiveShift_zero, hreal, hreal, C.moments r hr]
      · rw [collectiveShift_zero, C.diagonal_off r hr]
      · rw [collectiveShift_zero]
        have h := congrArg (starRingEnd ℂ) (C.diagonal_off r hr)
        rw [map_sum, map_zero] at h
        rw [← h]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_mul, map_mul, map_pow, Complex.conj_ofReal, starRingEnd_apply,
          starRingEnd_apply, star_star]
        ring
    · exact ⟨C.shift_diag s r hs hsr, C.shift_xy s r hs hsr, C.shift_yx s r hs hsr⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun s r _ hsr => (h4 s r hsr).2.1,
      fun s r _ hsr => (h4 s r hsr).2.2, fun s r _ hsr => (h4 s r hsr).1⟩
    · rw [hnorm] at h1; exact_mod_cast h1
    · rw [hnorm] at h2; exact_mod_cast h2
    · rw [dicke_inner] at h3; exact h3
    · have h := (h4 0 r (by omega)).1
      rw [collectiveShift_zero, collectiveShift_zero, hreal, hreal] at h
      exact_mod_cast h
    · have h := (h4 0 r (by omega)).2.1
      rwa [collectiveShift_zero] at h

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
