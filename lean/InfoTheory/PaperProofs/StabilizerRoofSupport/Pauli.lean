import Mathlib

/-!
# Pauli Matrices, Stabilizer Entropy, and Convex-Roof Extensions

Foundational definitions for the formalization of
*Regularization and Nonadditivity of the Convex Roof of Stabilizer Entropy*:
- `n`-qubit pure states, projectors, density matrices, and tensor products;
- single-qubit and `n`-qubit Pauli matrices, orthogonality, and completeness;
- Pauli norm `h(ψ)`, stabilizer Rényi entropy `M(ψ)`, and the three mixed-state
  extensions `C(ρ)`, `B(ρ)` (via `G(ρ)`), and `L(ρ)` (via `G_p(ρ)`);
- subadditivity and existence of the regularizations `C^∞`, `B^∞`, `L^∞`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.StabilizerRoof

/-- Computational basis index for `n` qubits. -/
abbrev QubitIdx (n : ℕ) := Fin n → Bool

/-- State vector on `n` qubits. -/
abbrev QubitVec (n : ℕ) := QubitIdx n → ℂ

/-- Complex matrix on `n` qubits. -/
abbrev QubitMat (n : ℕ) := Matrix (QubitIdx n) (QubitIdx n) ℂ

/-- Standard complex inner product `⟨ψ | φ⟩` on `n`-qubit vectors (conjugate-linear in first arg). -/
def qInner {n : ℕ} (ψ φ : QubitVec n) : ℂ :=
  ∑ x : QubitIdx n, star (ψ x) * φ x

/-- Squared Euclidean norm `‖ψ‖²` of an `n`-qubit vector. -/
def qNormSq {n : ℕ} (ψ : QubitVec n) : ℝ :=
  ∑ x : QubitIdx n, Complex.normSq (ψ x)

lemma complex_mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

lemma complex_star_mul (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, complex_mul_star]

lemma qInner_self {n : ℕ} (ψ : QubitVec n) : qInner ψ ψ = (qNormSq ψ : ℂ) := by
  simp only [qInner, qNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => complex_star_mul (ψ x)

lemma qNormSq_nonneg {n : ℕ} (ψ : QubitVec n) : 0 ≤ qNormSq ψ :=
  Finset.sum_nonneg fun x _ => Complex.normSq_nonneg (ψ x)

lemma qNormSq_eq_zero_iff {n : ℕ} (ψ : QubitVec n) : qNormSq ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    funext x
    have hx : Complex.normSq (ψ x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg (ψ y)).mp h x
        (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.mp hx
  · rintro rfl
    simp [qNormSq]

lemma qInner_conj_symm {n : ℕ} (ψ φ : QubitVec n) : star (qInner ψ φ) = qInner φ ψ := by
  simp only [qInner, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Outer-product projector `|ψ⟩⟨ψ|`. -/
def proj {n : ℕ} (ψ : QubitVec n) : QubitMat n :=
  Matrix.of fun x y => ψ x * star (ψ y)

lemma proj_isHermitian {n : ℕ} (ψ : QubitVec n) : (proj ψ).IsHermitian := by
  ext x y
  simp [proj, Matrix.conjTranspose_apply, mul_comm]

lemma proj_posSemidef {n : ℕ} (ψ : QubitVec n) : (proj ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨proj_isHermitian ψ, fun v => ?_⟩
  have hcalc : star v ⬝ᵥ (proj ψ).mulVec v =
      star (∑ x, star (ψ x) * v x) * (∑ x, star (ψ x) * v x) := by
    simp only [dotProduct, Matrix.mulVec, proj, Matrix.of_apply, star_sum, star_mul', star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Pi.star_apply]
    ring
  rw [hcalc, complex_star_mul]
  exact_mod_cast Complex.normSq_nonneg _

lemma proj_trace {n : ℕ} (ψ : QubitVec n) : (proj ψ).trace = (qNormSq ψ : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, proj, Matrix.of_apply, qNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => complex_mul_star (ψ x)

/-- A normalized pure state on `n` qubits. -/
@[ext]
structure PureState (n : ℕ) where
  vec : QubitVec n
  normSq_eq_one : qNormSq vec = 1

/-- A density matrix (positive semidefinite, trace-one matrix) on `n` qubits. -/
@[ext]
structure DensityMatrix (n : ℕ) where
  mat : QubitMat n
  posSemidef : mat.PosSemidef
  trace_eq_one : mat.trace = 1

/-- Pure state viewed as a rank-one density matrix. -/
def PureState.toDensityMatrix {n : ℕ} (ψ : PureState n) : DensityMatrix n where
  mat := proj ψ.vec
  posSemidef := proj_posSemidef ψ.vec
  trace_eq_one := by rw [proj_trace, ψ.normSq_eq_one, Complex.ofReal_one]

/-- Every density matrix admits a finite pure-state ensemble (via spectral decomposition). -/
structure PureEnsemble {n : ℕ} (ρ : DensityMatrix n) where
  card : ℕ
  prob : Fin card → ℝ
  state : Fin card → PureState n
  prob_nonneg : ∀ i, 0 ≤ prob i
  sum_prob : ∑ i, prob i = 1
  decomp : ∑ i, (prob i : ℂ) • proj (state i).vec = ρ.mat

/-- A pure state gives a singleton ensemble of its density matrix. -/
def PureState.singletonEnsemble {n : ℕ} (ψ : PureState n) : PureEnsemble ψ.toDensityMatrix where
  card := 1
  prob := fun _ => 1
  state := fun _ => ψ
  prob_nonneg := fun _ => by norm_num
  sum_prob := by simp
  decomp := by simp [PureState.toDensityMatrix]

lemma PureEnsemble.nonempty {n : ℕ} (ρ : DensityMatrix n) : Nonempty (PureEnsemble ρ) := by
  classical
  have hH : ρ.mat.IsHermitian := ρ.posSemidef.isHermitian
  let e : QubitIdx n ≃ Fin (Fintype.card (QubitIdx n)) := Fintype.equivFin (QubitIdx n)
  let ev : QubitIdx n → ℝ := hH.eigenvalues
  let U : QubitMat n := (hH.eigenvectorUnitary : QubitMat n)
  have hU_unit : U ∈ Matrix.unitaryGroup (QubitIdx n) ℂ := hH.eigenvectorUnitary.2
  have hU_col_norm : ∀ k : QubitIdx n, qNormSq (fun x => U x k) = 1 := by
    intro k
    have hmul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_unit
    have hkk : (Uᴴ * U) k k = 1 := by rw [hmul]; simp
    rw [Matrix.mul_apply] at hkk
    have hsum : (qNormSq (fun x => U x k) : ℂ) = 1 := by
      rw [← qInner_self]
      simpa [qInner, Matrix.conjTranspose_apply] using hkk
    exact Complex.ofReal_eq_one.mp hsum
  have hev_nonneg : ∀ k, 0 ≤ ev k := ρ.posSemidef.eigenvalues_nonneg
  have hspec : ρ.mat = ∑ k : QubitIdx n, (ev k : ℂ) • proj (fun x => U x k) := by
    have hmat : ρ.mat = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
      simpa [U, ev, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    ext x y
    rw [hmat]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_eq_single a]
    · simp only [↓reduceIte]; ring
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hsum_ev : ∑ k : QubitIdx n, ev k = 1 := by
    have htr := congrArg Matrix.trace hspec
    rw [ρ.trace_eq_one, Matrix.trace_sum] at htr
    simp only [Matrix.trace_smul, smul_eq_mul, proj_trace, hU_col_norm, Complex.ofReal_one,
      mul_one] at htr
    have htr' : (∑ k : QubitIdx n, (ev k : ℂ)) = (1 : ℝ) := by simpa using htr.symm
    rw [← Complex.ofReal_sum] at htr'
    exact Complex.ofReal_inj.mp htr'
  refine ⟨{
    card := Fintype.card (QubitIdx n)
    prob := fun i => ev (e.symm i)
    state := fun i => ⟨fun x => U x (e.symm i), hU_col_norm (e.symm i)⟩
    prob_nonneg := fun i => hev_nonneg (e.symm i)
    sum_prob := by
      rw [← hsum_ev]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    decomp := by
      rw [hspec]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  }⟩

/-! ### Single-qubit and `n`-qubit Pauli matrices -/

/-- Single-qubit Pauli labels `I, X, Y, Z`. -/
inductive Pauli1 : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete := fun p => by cases p <;> simp

lemma card_pauli1 : Fintype.card Pauli1 = 4 := rfl

/-- Single-qubit Pauli matrices in the computational basis `Bool`. -/
def pauli1Mat : Pauli1 → Matrix Bool Bool ℂ
  | .I => Matrix.of fun a b => if a = b then 1 else 0
  | .X => Matrix.of fun a b => if a ≠ b then 1 else 0
  | .Y => Matrix.of fun a b =>
      match a, b with
      | false, true => -Complex.I
      | true, false => Complex.I
      | _, _ => 0
  | .Z => Matrix.of fun a b =>
      match a, b with
      | false, false => 1
      | true, true => -1
      | _, _ => 0

lemma pauli1Mat_isHermitian (P : Pauli1) : (pauli1Mat P).IsHermitian := by
  ext a b
  cases P <;> cases a <;> cases b <;> simp [pauli1Mat, Matrix.conjTranspose_apply]

lemma pauli1Mat_mul_self (P : Pauli1) : pauli1Mat P * pauli1Mat P = 1 := by
  ext a b
  cases P <;> cases a <;> cases b <;>
    simp [pauli1Mat, Matrix.mul_apply, Complex.I_mul_I]

lemma pauli1Mat_trace_mul (P Q : Pauli1) :
    (pauli1Mat P * pauli1Mat Q).trace = if P = Q then 2 else 0 := by
  cases P <;> cases Q <;>
    simp [pauli1Mat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.I_mul_I] <;> ring

/-- An `n`-qubit Pauli string. -/
abbrev PauliString (n : ℕ) := Fin n → Pauli1

/-- Identity Pauli string on `n` qubits. -/
def pauliId (n : ℕ) : PauliString n := fun _ => .I

/-- Matrix of an `n`-qubit Pauli string. -/
def pauliMat {n : ℕ} (P : PauliString n) : QubitMat n :=
  Matrix.of fun x y => ∏ i : Fin n, pauli1Mat (P i) (x i) (y i)

lemma pauliMat_id (n : ℕ) : pauliMat (pauliId n) = 1 := by
  ext x y
  simp only [pauliMat, pauliId, pauli1Mat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ i, x i ≠ y i := by
      by_contra hall; push_neg at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma pauliMat_isHermitian {n : ℕ} (P : PauliString n) : (pauliMat P).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliMat, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (pauli1Mat_isHermitian (P i)) (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

lemma pauliMat_mul_apply {n : ℕ} (P Q : PauliString n) (x y : QubitIdx n) :
    (pauliMat P * pauliMat Q) x y =
      ∏ i : Fin n, (pauli1Mat (P i) * pauli1Mat (Q i)) (x i) (y i) := by
  simp only [Matrix.mul_apply, pauliMat, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma pauliMat_mul_self {n : ℕ} (P : PauliString n) : pauliMat P * pauliMat P = 1 := by
  ext x y
  rw [pauliMat_mul_apply]
  simp only [pauli1Mat_mul_self, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ i, x i ≠ y i := by
      by_contra hall; push_neg at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma pauliMat_trace_mul {n : ℕ} (P Q : PauliString n) :
    (pauliMat P * pauliMat Q).trace = if P = Q then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliMat_mul_apply]
  have h := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (pauli1Mat (P i) * pauli1Mat (Q i)) b b)).symm
  rw [h]
  have htr : ∀ i : Fin n, ∑ b : Bool, (pauli1Mat (P i) * pauli1Mat (Q i)) b b =
      if P i = Q i then (2 : ℂ) else 0 := fun i => by
    simpa [Matrix.trace, Matrix.diag] using pauli1Mat_trace_mul (P i) (Q i)
  simp_rw [htr]
  by_cases hPQ : P = Q
  · subst hPQ; simp
  · rw [if_neg hPQ]
    have hex : ∃ i, P i ≠ Q i := by
      by_contra hall; push_neg at hall; exact hPQ (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma pauli1_sum_entries (a b c d : Bool) :
    ∑ P : Pauli1, pauli1Mat P a b * pauli1Mat P c d =
      if a = d ∧ b = c then (2 : ℂ) else 0 := by
  have hsum : ∀ f : Pauli1 → ℂ, ∑ P : Pauli1, f P = f .I + f .X + f .Y + f .Z := by
    intro f
    have hu : (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} := rfl
    rw [hu]
    simp [add_assoc]
  rw [hsum]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [pauli1Mat, Complex.I_mul_I] <;> ring

lemma pauliMat_completeness {n : ℕ} (A : QubitMat n) :
    A = ((2 : ℂ)⁻¹ ^ n) • ∑ P : PauliString n, (pauliMat P * A).trace • pauliMat P := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, pauliMat, Matrix.of_apply]
  have hsum_P : ∀ u v : QubitIdx n,
      ∑ P : PauliString n, (∏ i, pauli1Mat (P i) (u i) (v i)) *
        (∏ i, pauli1Mat (P i) (x i) (y i)) =
        if u = y ∧ v = x then (2 : ℂ) ^ n else 0 := by
    intro u v
    have hprod : ∑ P : PauliString n, (∏ i, pauli1Mat (P i) (u i) (v i)) *
        (∏ i, pauli1Mat (P i) (x i) (y i)) =
        ∏ i : Fin n, ∑ p : Pauli1, pauli1Mat p (u i) (v i) * pauli1Mat p (x i) (y i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [← Finset.prod_mul_distrib]
    rw [hprod]
    simp_rw [pauli1_sum_entries]
    by_cases h : u = y ∧ v = x
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [if_neg h]
      have hex : ∃ i, ¬(u i = y i ∧ v i = x i) := by
        by_contra hall; push_neg at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hrewrite :
      ∑ P : PauliString n,
        (∑ u, ∑ v, (∏ i, pauli1Mat (P i) (u i) (v i)) * A v u) *
          (∏ i, pauli1Mat (P i) (x i) (y i)) =
      ∑ u, ∑ v, A v u *
        ∑ P : PauliString n, (∏ i, pauli1Mat (P i) (u i) (v i)) *
          (∏ i, pauli1Mat (P i) (x i) (y i)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun P _ => by ring
  rw [hrewrite]
  simp_rw [hsum_P]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp only [true_and, ↓reduceIte]
      rw [← mul_assoc, mul_comm ((2 : ℂ)⁻¹ ^ n), mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num),
        one_pow, mul_one]
    · intro v _ hvx; simp [hvx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro u _ huy
    refine Finset.sum_eq_zero fun v _ => by simp [huy]
  · intro hy; exact absurd (Finset.mem_univ y) hy

lemma pauli_parseval_matrix {n : ℕ} (A : QubitMat n) :
    (2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, ‖(pauliMat P * A).trace‖ ^ 2 =
      ∑ x, ∑ y, Complex.normSq (A x y) := by
  have hcomp := pauliMat_completeness A
  have hHS : (Aᴴ * A).trace = ∑ x, ∑ y, ((Complex.normSq (A x y) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => complex_star_mul (A x y)
  have hHS2 : (Aᴴ * A).trace =
      ((2 : ℂ)⁻¹ ^ n) * ∑ P : PauliString n,
        star ((pauliMat P * A).trace) * (pauliMat P * A).trace := by
    conv_lhs => rw [hcomp]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      (pauliMat_isHermitian _).eq]
    have hdiag : ∀ Q : PauliString n,
        ∑ P : PauliString n,
          star ((pauliMat P * A).trace) * (pauliMat P * pauliMat Q).trace =
        (2 : ℂ) ^ n * star ((pauliMat Q * A).trace) := by
      intro Q
      simp_rw [pauliMat_trace_mul]
      rw [Finset.sum_eq_single Q]
      · simp only [↓reduceIte]; ring
      · intro P _ hPQ; simp only [hPQ, ↓reduceIte, mul_zero]
      · intro hQ; exact absurd (Finset.mem_univ Q) hQ
    simp_rw [hdiag]
    have hsum_eq :
        ∑ Q : PauliString n,
          (pauliMat Q * A).trace * ((2 : ℂ) ^ n * star ((pauliMat Q * A).trace)) =
        (2 : ℂ) ^ n * ∑ Q : PauliString n,
          star ((pauliMat Q * A).trace) * (pauliMat Q * A).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => by ring
    rw [hsum_eq]
    have hstar : star ((2 : ℂ)⁻¹ ^ n) = (2 : ℂ)⁻¹ ^ n := by
      rw [star_pow, star_inv₀, Complex.star_def, map_ofNat]
    rw [hstar]
    have h2 : (2 : ℂ)⁻¹ ^ n * (2 : ℂ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    calc
      (2 : ℂ)⁻¹ ^ n * ((2 : ℂ)⁻¹ ^ n * ((2 : ℂ) ^ n * _))
          = (2 : ℂ)⁻¹ ^ n * (((2 : ℂ)⁻¹ ^ n * (2 : ℂ) ^ n) * _) := by ring
      _ = (2 : ℂ)⁻¹ ^ n * _ := by rw [h2, one_mul]
  have hEq : (((2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, ‖(pauliMat P * A).trace‖ ^ 2 : ℝ) : ℂ) =
      ((∑ x, ∑ y, Complex.normSq (A x y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat,
      Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    rw [← hHS, hHS2]
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [complex_star_mul, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact Complex.ofReal_inj.mp hEq

/-! ### Pauli bilinear form, norm `h(ψ)`, and stabilizer entropy `M(ψ)` -/

/-- Pauli matrix element `⟨ψ | P | φ⟩`. -/
def pauliBilinear {n : ℕ} (P : PauliString n) (ψ φ : QubitVec n) : ℂ :=
  ∑ x, ∑ y, star (ψ x) * pauliMat P x y * φ y

lemma pauliBilinear_self_eq_trace {n : ℕ} (P : PauliString n) (ψ : QubitVec n) :
    pauliBilinear P ψ ψ = (pauliMat P * proj ψ).trace := by
  simp only [pauliBilinear, Matrix.trace, Matrix.diag, Matrix.mul_apply, proj, Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma pauliBilinear_self_real {n : ℕ} (P : PauliString n) (ψ : QubitVec n) :
    star (pauliBilinear P ψ ψ) = pauliBilinear P ψ ψ := by
  simp only [pauliBilinear, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hH := congrFun (congrFun (pauliMat_isHermitian P) x) y
  simp only [Matrix.conjTranspose_apply] at hH
  rw [hH]; ring

lemma pauliBilinear_id {n : ℕ} (ψ φ : QubitVec n) :
    pauliBilinear (pauliId n) ψ φ = qInner ψ φ := by
  simp only [pauliBilinear, pauliMat_id, Matrix.one_apply, qInner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [Ne.symm hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

lemma pauliBilinear_norm_le {n : ℕ} (P : PauliString n) (ψ φ : QubitVec n) :
    ‖pauliBilinear P ψ φ‖ ≤ Real.sqrt (qNormSq ψ) * Real.sqrt (qNormSq φ) := by
  let v : QubitVec n := (pauliMat P).mulVec φ
  have h1 : pauliBilinear P ψ φ = ∑ x, star (ψ x) * v x := by
    simp only [pauliBilinear, v, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hv_norm : qNormSq v = qNormSq φ := by
    have hU : (pauliMat P)ᴴ * pauliMat P = 1 := by
      rw [(pauliMat_isHermitian P).eq, pauliMat_mul_self]
    have hinner : qInner v v = qInner φ φ := by
      have hv1 : qInner v v = star v ⬝ᵥ v := rfl
      have hφ1 : qInner φ φ = star φ ⬝ᵥ φ := rfl
      rw [hv1, hφ1]
      calc
        star ((pauliMat P).mulVec φ) ⬝ᵥ (pauliMat P).mulVec φ
            = (star φ ᵥ* (pauliMat P)ᴴ) ⬝ᵥ (pauliMat P).mulVec φ := by
              rw [Matrix.star_mulVec]
        _ = star φ ⬝ᵥ ((pauliMat P)ᴴ * pauliMat P).mulVec φ := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
        _ = star φ ⬝ᵥ φ := by rw [hU, Matrix.one_mulVec]
    rw [qInner_self, qInner_self] at hinner
    exact Complex.ofReal_inj.mp hinner
  rw [h1, ← hv_norm]
  have hcs := norm_sum_le (Finset.univ : Finset (QubitIdx n)) (fun x => star (ψ x) * v x)
  have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (QubitIdx n))
    (fun x => ‖ψ x‖) (fun x => ‖v x‖)
  calc
    ‖∑ x, star (ψ x) * v x‖
        ≤ ∑ x, ‖star (ψ x) * v x‖ := hcs
    _ = ∑ x, ‖ψ x‖ * ‖v x‖ := by
        refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ x, ‖ψ x‖ ^ 2) * Real.sqrt (∑ x, ‖v x‖ ^ 2) := hcs2
    _ = Real.sqrt (qNormSq ψ) * Real.sqrt (qNormSq v) := by
        simp only [qNormSq, Complex.normSq_eq_norm_sq]

lemma pauli_parseval_vec {n : ℕ} (ψ : QubitVec n) :
    (2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, ‖pauliBilinear P ψ ψ‖ ^ 2 = (qNormSq ψ) ^ 2 := by
  have h := pauli_parseval_matrix (proj ψ)
  simp_rw [← pauliBilinear_self_eq_trace] at h
  rw [h]
  simp only [proj, Matrix.of_apply, Complex.normSq_mul, qNormSq, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, Complex.normSq_conj, mul_comm]

/-- Normalized `p`-th moment `h(ψ)^p = 2^{-n} ∑_P |⟨ψ|P|ψ⟩|^{2α}`. -/
noncomputable def pauliPowerSum (α : ℝ) {n : ℕ} (ψ : QubitVec n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, ‖pauliBilinear P ψ ψ‖ ^ (2 * α)

/-- Stabilizer Pauli norm `h(ψ) = (2^{-n} ∑_P |⟨ψ|P|ψ⟩|^{2α})^{1/(2α)}`. -/
noncomputable def pauliNorm (α : ℝ) {n : ℕ} (ψ : QubitVec n) : ℝ :=
  (pauliPowerSum α ψ) ^ ((2 * α)⁻¹)

/-- Constant `K = 2α / (α - 1)` in `M(ψ) = -K log₂ h(ψ)`. -/
noncomputable def stabK (α : ℝ) : ℝ := (2 * α) / (α - 1)

/-- Stabilizer Rényi entropy `M(ψ) = -K log₂ h(ψ)`. -/
noncomputable def stabEntropy (α : ℝ) {n : ℕ} (ψ : QubitVec n) : ℝ :=
  -stabK α * Real.logb 2 (pauliNorm α ψ)

lemma stabK_pos {α : ℝ} (hα : 1 < α) : 0 < stabK α := by
  unfold stabK; exact div_pos (by linarith) (by linarith)

lemma pauliPowerSum_nonneg (α : ℝ) {n : ℕ} (ψ : QubitVec n) : 0 ≤ pauliPowerSum α ψ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (norm_nonneg _) _)

lemma pauliNorm_nonneg (α : ℝ) {n : ℕ} (ψ : QubitVec n) : 0 ≤ pauliNorm α ψ :=
  Real.rpow_nonneg (pauliPowerSum_nonneg α ψ) _

lemma pauliPowerSum_pos_of_unit {α : ℝ} {n : ℕ} (ψ : PureState n) :
    (2 : ℝ)⁻¹ ^ n ≤ pauliPowerSum α ψ.vec := by
  unfold pauliPowerSum
  have hid : (1 : ℝ) ≤ ∑ P : PauliString n, ‖pauliBilinear P ψ.vec ψ.vec‖ ^ (2 * α) := by
    calc
      (1 : ℝ) = ‖pauliBilinear (pauliId n) ψ.vec ψ.vec‖ ^ (2 * α) := by
        rw [pauliBilinear_id, qInner_self, ψ.normSq_eq_one, Complex.ofReal_one, norm_one,
          Real.one_rpow]
      _ ≤ ∑ P : PauliString n, ‖pauliBilinear P ψ.vec ψ.vec‖ ^ (2 * α) :=
        Finset.single_le_sum (fun P _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_univ (pauliId n))
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n]

lemma pauliPowerSum_pos {α : ℝ} {n : ℕ} (ψ : PureState n) : 0 < pauliPowerSum α ψ.vec :=
  lt_of_lt_of_le (by positivity) (pauliPowerSum_pos_of_unit ψ)

lemma pauliNorm_pos {α : ℝ} {n : ℕ} (ψ : PureState n) : 0 < pauliNorm α ψ.vec :=
  Real.rpow_pos_of_pos (pauliPowerSum_pos ψ) _

lemma pauliNorm_rpow_p {α : ℝ} (hα : 0 < α) {n : ℕ} (ψ : QubitVec n) :
    (pauliNorm α ψ) ^ (2 * α) = pauliPowerSum α ψ := by
  unfold pauliNorm
  rw [← Real.rpow_mul (pauliPowerSum_nonneg α ψ), inv_mul_cancel₀ (by linarith), Real.rpow_one]

lemma pauliPowerSum_le_one {α : ℝ} (hα : 1 < α) {n : ℕ} (ψ : PureState n) :
    pauliPowerSum α ψ.vec ≤ 1 := by
  have hle : ∀ P : PauliString n, ‖pauliBilinear P ψ.vec ψ.vec‖ ≤ 1 := fun P => by
    have h := pauliBilinear_norm_le P ψ.vec ψ.vec
    rw [ψ.normSq_eq_one, Real.sqrt_one, mul_one] at h
    exact h
  have hsum : ∑ P : PauliString n, ‖pauliBilinear P ψ.vec ψ.vec‖ ^ (2 * α) ≤
      ∑ P : PauliString n, ‖pauliBilinear P ψ.vec ψ.vec‖ ^ 2 := by
    refine Finset.sum_le_sum fun P _ => ?_
    have h0 : 0 ≤ ‖pauliBilinear P ψ.vec ψ.vec‖ := norm_nonneg _
    have h1 : ‖pauliBilinear P ψ.vec ψ.vec‖ ≤ 1 := hle P
    calc
      ‖pauliBilinear P ψ.vec ψ.vec‖ ^ (2 * α)
          ≤ ‖pauliBilinear P ψ.vec ψ.vec‖ ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by positivity) (by linarith)
      _ = ‖pauliBilinear P ψ.vec ψ.vec‖ ^ 2 := Real.rpow_two _
  have hp := pauli_parseval_vec ψ.vec
  rw [ψ.normSq_eq_one, one_pow] at hp
  unfold pauliPowerSum
  calc
    (2 : ℝ)⁻¹ ^ n * ∑ P, ‖pauliBilinear P ψ.vec ψ.vec‖ ^ (2 * α)
        ≤ (2 : ℝ)⁻¹ ^ n * ∑ P, ‖pauliBilinear P ψ.vec ψ.vec‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := hp

lemma pauliNorm_le_one {α : ℝ} (hα : 1 < α) {n : ℕ} (ψ : PureState n) :
    pauliNorm α ψ.vec ≤ 1 := by
  unfold pauliNorm
  calc
    (pauliPowerSum α ψ.vec) ^ ((2 * α)⁻¹) ≤ (1 : ℝ) ^ ((2 * α)⁻¹) :=
      Real.rpow_le_rpow (pauliPowerSum_nonneg α ψ.vec) (pauliPowerSum_le_one hα ψ) (by positivity)
    _ = 1 := Real.one_rpow _

lemma stabEntropy_nonneg {α : ℝ} (hα : 1 < α) {n : ℕ} (ψ : PureState n) :
    0 ≤ stabEntropy α ψ.vec := by
  unfold stabEntropy
  have hlog : Real.logb 2 (pauliNorm α ψ.vec) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (pauliNorm_nonneg α ψ.vec) (pauliNorm_le_one hα ψ)
  have hK : 0 < stabK α := stabK_pos hα
  nlinarith

lemma stabEntropy_eq_log_powerSum {α : ℝ} (hα : 1 < α) {n : ℕ} (ψ : PureState n) :
    stabEntropy α ψ.vec = -(1 / (α - 1)) * Real.logb 2 (pauliPowerSum α ψ.vec) := by
  unfold stabEntropy pauliNorm stabK
  rw [Real.logb_rpow_eq_mul_logb_of_pos (pauliPowerSum_pos ψ)]
  have hα0 : (2 * α) ≠ 0 := by linarith
  field_simp

/-! ### Tensor products and qubit permutations -/

/-- Split `Fin (n₁ + n₂) → β` into its left and right parts. -/
def splitIdx {n₁ n₂ : ℕ} {β : Type*} (x : Fin (n₁ + n₂) → β) :
    (Fin n₁ → β) × (Fin n₂ → β) :=
  (fun i => x (Fin.castAdd n₂ i), fun j => x (Fin.natAdd n₁ j))

/-- Join `(Fin n₁ → β)` and `(Fin n₂ → β)` into `Fin (n₁ + n₂) → β`. -/
def joinIdx {n₁ n₂ : ℕ} {β : Type*} (x₁ : Fin n₁ → β) (x₂ : Fin n₂ → β) :
    Fin (n₁ + n₂) → β :=
  Fin.addCases x₁ x₂

/-- Equivalence between `Fin (n₁ + n₂) → β` and `(Fin n₁ → β) × (Fin n₂ → β)`. -/
def splitEquiv (n₁ n₂ : ℕ) (β : Type*) :
    (Fin (n₁ + n₂) → β) ≃ (Fin n₁ → β) × (Fin n₂ → β) where
  toFun := splitIdx
  invFun p := joinIdx p.1 p.2
  left_inv x := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [joinIdx, splitIdx]
    · simp [joinIdx, splitIdx]
  right_inv p := by
    rcases p with ⟨x₁, x₂⟩
    ext i <;> simp [splitIdx, joinIdx]

/-- Tensor product of two state vectors. -/
def vecTensor {n₁ n₂ : ℕ} (ψ₁ : QubitVec n₁) (ψ₂ : QubitVec n₂) : QubitVec (n₁ + n₂) :=
  fun x => ψ₁ (splitIdx x).1 * ψ₂ (splitIdx x).2

/-- Tensor product of two matrices. -/
def matTensor {n₁ n₂ : ℕ} (A : QubitMat n₁) (B : QubitMat n₂) : QubitMat (n₁ + n₂) :=
  Matrix.of fun x y => A (splitIdx x).1 (splitIdx y).1 * B (splitIdx x).2 (splitIdx y).2

lemma qNormSq_vecTensor {n₁ n₂ : ℕ} (ψ₁ : QubitVec n₁) (ψ₂ : QubitVec n₂) :
    qNormSq (vecTensor ψ₁ ψ₂) = qNormSq ψ₁ * qNormSq ψ₂ := by
  unfold qNormSq vecTensor
  have h := Fintype.sum_equiv (splitEquiv n₁ n₂ Bool)
    (fun x => Complex.normSq (ψ₁ (splitIdx x).1 * ψ₂ (splitIdx x).2))
    (fun p => Complex.normSq (ψ₁ p.1 * ψ₂ p.2))
    (fun _ => rfl)
  rw [h]
  simp_rw [Complex.normSq_mul]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]

/-- Tensor product of two pure states. -/
def PureState.tensor {n₁ n₂ : ℕ} (ψ₁ : PureState n₁) (ψ₂ : PureState n₂) :
    PureState (n₁ + n₂) where
  vec := vecTensor ψ₁.vec ψ₂.vec
  normSq_eq_one := by rw [qNormSq_vecTensor, ψ₁.normSq_eq_one, ψ₂.normSq_eq_one, mul_one]

lemma proj_vecTensor {n₁ n₂ : ℕ} (ψ₁ : QubitVec n₁) (ψ₂ : QubitVec n₂) :
    proj (vecTensor ψ₁ ψ₂) = matTensor (proj ψ₁) (proj ψ₂) := by
  ext x y
  simp only [proj, vecTensor, matTensor, Matrix.of_apply, star_mul']
  ring

lemma matTensor_trace {n₁ n₂ : ℕ} (A : QubitMat n₁) (B : QubitMat n₂) :
    (matTensor A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, matTensor, Matrix.of_apply]
  have h := Fintype.sum_equiv (splitEquiv n₁ n₂ Bool)
    (fun x => A (splitIdx x).1 (splitIdx x).1 * B (splitIdx x).2 (splitIdx x).2)
    (fun p => A p.1 p.1 * B p.2 p.2)
    (fun _ => rfl)
  rw [h, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]

lemma matTensor_posSemidef {n₁ n₂ : ℕ} {A : QubitMat n₁} {B : QubitMat n₂}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (matTensor A B).PosSemidef := by
  have hK : (Matrix.kroneckerMap (· * ·) A B).PosSemidef := Matrix.PosSemidef.kronecker hA hB
  have hsub := hK.submatrix (splitEquiv n₁ n₂ Bool)
  convert hsub using 1
  ext x y
  rfl

/-- Tensor product of two density matrices. -/
def dmTensor {n₁ n₂ : ℕ} (ρ₁ : DensityMatrix n₁) (ρ₂ : DensityMatrix n₂) :
    DensityMatrix (n₁ + n₂) where
  mat := matTensor ρ₁.mat ρ₂.mat
  posSemidef := matTensor_posSemidef ρ₁.posSemidef ρ₂.posSemidef
  trace_eq_one := by rw [matTensor_trace, ρ₁.trace_eq_one, ρ₂.trace_eq_one, mul_one]

/-- Unique 0-qubit density matrix. -/
def dmZero : DensityMatrix 0 where
  mat := 1
  posSemidef := Matrix.PosSemidef.one
  trace_eq_one := by simp [Matrix.trace, Matrix.diag]

/-- `j`-fold tensor power `ρ^{⊗ j}` on `n * j` qubits (definitionally `n * 0 = 0` and
`n * (j + 1) = n * j + n`). -/
def dmPow {n : ℕ} (ρ : DensityMatrix n) : (j : ℕ) → DensityMatrix (n * j)
  | 0 => dmZero
  | j + 1 => dmTensor (dmPow ρ j) ρ

lemma pauliMat_split {n₁ n₂ : ℕ} (P : PauliString (n₁ + n₂)) (x y : QubitIdx (n₁ + n₂)) :
    pauliMat P x y =
      pauliMat (splitIdx P).1 (splitIdx x).1 (splitIdx y).1 *
        pauliMat (splitIdx P).2 (splitIdx x).2 (splitIdx y).2 := by
  simp only [pauliMat, Matrix.of_apply, splitIdx]
  exact Fin.prod_univ_add (fun i => pauli1Mat (P i) (x i) (y i))

lemma pauliBilinear_vecTensor {n₁ n₂ : ℕ} (P : PauliString (n₁ + n₂))
    (ψ₁ φ₁ : QubitVec n₁) (ψ₂ φ₂ : QubitVec n₂) :
    pauliBilinear P (vecTensor ψ₁ ψ₂) (vecTensor φ₁ φ₂) =
      pauliBilinear (splitIdx P).1 ψ₁ φ₁ * pauliBilinear (splitIdx P).2 ψ₂ φ₂ := by
  let P₁ := (splitIdx P).1
  let P₂ := (splitIdx P).2
  change ∑ x : QubitIdx (n₁ + n₂), ∑ y : QubitIdx (n₁ + n₂),
      star (ψ₁ (splitIdx x).1 * ψ₂ (splitIdx x).2) * pauliMat P x y *
        (φ₁ (splitIdx y).1 * φ₂ (splitIdx y).2) =
    (∑ x₁, ∑ y₁, star (ψ₁ x₁) * pauliMat P₁ x₁ y₁ * φ₁ y₁) *
      (∑ x₂, ∑ y₂, star (ψ₂ x₂) * pauliMat P₂ x₂ y₂ * φ₂ y₂)
  have hterm : ∀ x y : QubitIdx (n₁ + n₂),
      star (ψ₁ (splitIdx x).1 * ψ₂ (splitIdx x).2) * pauliMat P x y *
        (φ₁ (splitIdx y).1 * φ₂ (splitIdx y).2) =
      (star (ψ₁ (splitIdx x).1) * pauliMat P₁ (splitIdx x).1 (splitIdx y).1 * φ₁ (splitIdx y).1) *
        (star (ψ₂ (splitIdx x).2) * pauliMat P₂ (splitIdx x).2 (splitIdx y).2 * φ₂ (splitIdx y).2) := by
    intro x y
    rw [pauliMat_split P x y, star_mul']
    change _ = _
    ring
  simp_rw [hterm]
  have hy : ∀ x : QubitIdx (n₁ + n₂),
      ∑ y : QubitIdx (n₁ + n₂),
        (star (ψ₁ (splitIdx x).1) * pauliMat P₁ (splitIdx x).1 (splitIdx y).1 * φ₁ (splitIdx y).1) *
          (star (ψ₂ (splitIdx x).2) * pauliMat P₂ (splitIdx x).2 (splitIdx y).2 * φ₂ (splitIdx y).2) =
      (∑ y₁, star (ψ₁ (splitIdx x).1) * pauliMat P₁ (splitIdx x).1 y₁ * φ₁ y₁) *
        (∑ y₂, star (ψ₂ (splitIdx x).2) * pauliMat P₂ (splitIdx x).2 y₂ * φ₂ y₂) := by
    intro x
    have h := Fintype.sum_equiv (splitEquiv n₁ n₂ Bool)
      (fun y : QubitIdx (n₁ + n₂) =>
        (star (ψ₁ (splitIdx x).1) * pauliMat P₁ (splitIdx x).1 (splitIdx y).1 * φ₁ (splitIdx y).1) *
          (star (ψ₂ (splitIdx x).2) * pauliMat P₂ (splitIdx x).2 (splitIdx y).2 * φ₂ (splitIdx y).2))
      (fun q : QubitIdx n₁ × QubitIdx n₂ =>
        (star (ψ₁ (splitIdx x).1) * pauliMat P₁ (splitIdx x).1 q.1 * φ₁ q.1) *
          (star (ψ₂ (splitIdx x).2) * pauliMat P₂ (splitIdx x).2 q.2 * φ₂ q.2))
      (fun _ => rfl)
    rw [h, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
  simp_rw [hy]
  have hx := Fintype.sum_equiv (splitEquiv n₁ n₂ Bool)
    (fun x : QubitIdx (n₁ + n₂) =>
      (∑ y₁, star (ψ₁ (splitIdx x).1) * pauliMat P₁ (splitIdx x).1 y₁ * φ₁ y₁) *
        (∑ y₂, star (ψ₂ (splitIdx x).2) * pauliMat P₂ (splitIdx x).2 y₂ * φ₂ y₂))
    (fun p : QubitIdx n₁ × QubitIdx n₂ =>
      (∑ y₁, star (ψ₁ p.1) * pauliMat P₁ p.1 y₁ * φ₁ y₁) *
        (∑ y₂, star (ψ₂ p.2) * pauliMat P₂ p.2 y₂ * φ₂ y₂))
    (fun _ => rfl)
  rw [hx, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]

lemma pauliPowerSum_vecTensor (α : ℝ) {n₁ n₂ : ℕ} (ψ₁ : QubitVec n₁) (ψ₂ : QubitVec n₂) :
    pauliPowerSum α (vecTensor ψ₁ ψ₂) = pauliPowerSum α ψ₁ * pauliPowerSum α ψ₂ := by
  unfold pauliPowerSum
  have h := Fintype.sum_equiv (splitEquiv n₁ n₂ Pauli1)
    (fun P => ‖pauliBilinear P (vecTensor ψ₁ ψ₂) (vecTensor ψ₁ ψ₂)‖ ^ (2 * α))
    (fun p => ‖pauliBilinear p.1 ψ₁ ψ₁ * pauliBilinear p.2 ψ₂ ψ₂‖ ^ (2 * α))
    (fun P => by rw [pauliBilinear_vecTensor]; rfl)
  rw [h]
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, pow_add]
  ring

lemma pauliNorm_vecTensor (α : ℝ) {n₁ n₂ : ℕ} (ψ₁ : QubitVec n₁) (ψ₂ : QubitVec n₂) :
    pauliNorm α (vecTensor ψ₁ ψ₂) = pauliNorm α ψ₁ * pauliNorm α ψ₂ := by
  unfold pauliNorm
  rw [pauliPowerSum_vecTensor,
    Real.mul_rpow (pauliPowerSum_nonneg α ψ₁) (pauliPowerSum_nonneg α ψ₂)]

lemma stabEntropy_vecTensor {α : ℝ} {n₁ n₂ : ℕ} (ψ₁ : PureState n₁) (ψ₂ : PureState n₂) :
    stabEntropy α (vecTensor ψ₁.vec ψ₂.vec) = stabEntropy α ψ₁.vec + stabEntropy α ψ₂.vec := by
  unfold stabEntropy
  rw [pauliNorm_vecTensor,
    Real.logb_mul (ne_of_gt (pauliNorm_pos ψ₁)) (ne_of_gt (pauliNorm_pos ψ₂))]
  ring

/-- Product of two pure ensembles for `dmTensor ρ₁ ρ₂`. -/
def PureEnsemble.tensor {n₁ n₂ : ℕ} {ρ₁ : DensityMatrix n₁} {ρ₂ : DensityMatrix n₂}
    (E₁ : PureEnsemble ρ₁) (E₂ : PureEnsemble ρ₂) : PureEnsemble (dmTensor ρ₁ ρ₂) :=
  let e : Fin E₁.card × Fin E₂.card ≃ Fin (E₁.card * E₂.card) := finProdFinEquiv
  { card := E₁.card * E₂.card
    prob := fun k => E₁.prob (e.symm k).1 * E₂.prob (e.symm k).2
    state := fun k => (E₁.state (e.symm k).1).tensor (E₂.state (e.symm k).2)
    prob_nonneg := fun k => mul_nonneg (E₁.prob_nonneg _) (E₂.prob_nonneg _)
    sum_prob := by
      have h := Fintype.sum_equiv e.symm
        (fun k => E₁.prob (e.symm k).1 * E₂.prob (e.symm k).2)
        (fun p => E₁.prob p.1 * E₂.prob p.2)
        (fun _ => rfl)
      rw [h, Fintype.sum_prod_type, ← Finset.sum_mul_sum, E₁.sum_prob, E₂.sum_prob, mul_one]
    decomp := by
      have h := Fintype.sum_equiv e.symm
        (fun k => ((E₁.prob (e.symm k).1 * E₂.prob (e.symm k).2 : ℝ) : ℂ) •
          proj ((E₁.state (e.symm k).1).tensor (E₂.state (e.symm k).2)).vec)
        (fun p => ((E₁.prob p.1 * E₂.prob p.2 : ℝ) : ℂ) •
          proj ((E₁.state p.1).tensor (E₂.state p.2)).vec)
        (fun _ => rfl)
      rw [h]
      ext x y
      simp only [dmTensor, matTensor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        PureState.tensor, proj_vecTensor, Matrix.of_apply, Complex.ofReal_mul]
      rw [Fintype.sum_prod_type, ← E₁.decomp, ← E₂.decomp]
      dsimp only
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring }

/-- Permute qubits of a state vector along an equivalence `σ : Fin m ≃ Fin n`. -/
def permVec {m n : ℕ} (σ : Fin m ≃ Fin n) (ψ : QubitVec n) : QubitVec m :=
  fun x => ψ (fun i => x (σ.symm i))

/-- Permute qubits of a matrix along `σ : Fin m ≃ Fin n`. -/
def permMat {m n : ℕ} (σ : Fin m ≃ Fin n) (A : QubitMat n) : QubitMat m :=
  Matrix.of fun x y => A (fun i => x (σ.symm i)) (fun i => y (σ.symm i))

lemma permVec_qNormSq {m n : ℕ} (σ : Fin m ≃ Fin n) (ψ : QubitVec n) :
    qNormSq (permVec σ ψ) = qNormSq ψ := by
  unfold qNormSq permVec
  exact Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => Bool) σ) _ _ (fun _ => rfl)

def PureState.perm {m n : ℕ} (σ : Fin m ≃ Fin n) (ψ : PureState n) : PureState m where
  vec := permVec σ ψ.vec
  normSq_eq_one := by rw [permVec_qNormSq, ψ.normSq_eq_one]

def DensityMatrix.perm {m n : ℕ} (σ : Fin m ≃ Fin n) (ρ : DensityMatrix n) : DensityMatrix m where
  mat := permMat σ ρ.mat
  posSemidef := by
    have h := ρ.posSemidef.submatrix (fun (x : QubitIdx m) (i : Fin n) => x (σ.symm i))
    convert h using 1
    ext x y; rfl
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag, permMat, Matrix.of_apply]
    have h := Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => Bool) σ)
      (fun x : QubitIdx m => ρ.mat (fun i => x (σ.symm i)) (fun i => x (σ.symm i)))
      (fun x : QubitIdx n => ρ.mat x x)
      (fun _ => rfl)
    rw [h]
    exact ρ.trace_eq_one

lemma DensityMatrix.perm_symm_perm {m n : ℕ} (σ : Fin m ≃ Fin n) (ρ : DensityMatrix n) :
    (ρ.perm σ).perm σ.symm = ρ := by
  ext x y
  simp [DensityMatrix.perm, permMat]

lemma pauliBilinear_perm {m n : ℕ} (σ : Fin m ≃ Fin n) (P : PauliString m) (ψ φ : QubitVec n) :
    pauliBilinear P (permVec σ ψ) (permVec σ φ) =
      pauliBilinear (fun i => P (σ.symm i)) ψ φ := by
  let eIdx : QubitIdx m ≃ QubitIdx n := Equiv.piCongrLeft' (fun _ => Bool) σ
  unfold pauliBilinear permVec
  refine Fintype.sum_equiv eIdx _ _ fun x => ?_
  refine Fintype.sum_equiv eIdx _ _ fun y => ?_
  simp only [pauliMat, Matrix.of_apply, eIdx, Equiv.piCongrLeft'_apply]
  congr 1; congr 1
  exact Fintype.prod_equiv σ
    (fun i : Fin m => pauli1Mat (P i) (x i) (y i))
    (fun j : Fin n => pauli1Mat (P (σ.symm j)) (x (σ.symm j)) (y (σ.symm j)))
    (fun i => by simp)

lemma pauliPowerSum_perm (α : ℝ) {m n : ℕ} (σ : Fin m ≃ Fin n) (ψ : QubitVec n) :
    pauliPowerSum α (permVec σ ψ) = pauliPowerSum α ψ := by
  unfold pauliPowerSum
  have hmn : m = n := by simpa using Fintype.card_congr σ
  congr 1
  · rw [hmn]
  · refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => Pauli1) σ)
      (fun P : PauliString m => ‖pauliBilinear P (permVec σ ψ) (permVec σ ψ)‖ ^ (2 * α))
      (fun Q : PauliString n => ‖pauliBilinear Q ψ ψ‖ ^ (2 * α))
      (fun P => ?_)
    rw [pauliBilinear_perm]
    rfl

lemma pauliNorm_perm (α : ℝ) {m n : ℕ} (σ : Fin m ≃ Fin n) (ψ : QubitVec n) :
    pauliNorm α (permVec σ ψ) = pauliNorm α ψ := by
  unfold pauliNorm; rw [pauliPowerSum_perm]

lemma stabEntropy_perm (α : ℝ) {m n : ℕ} (σ : Fin m ≃ Fin n) (ψ : QubitVec n) :
    stabEntropy α (permVec σ ψ) = stabEntropy α ψ := by
  unfold stabEntropy; rw [pauliNorm_perm]

/-! ### Convex-roof extensions `C`, `G`, `B`, `G_p`, `L` -/

/-- Set of ensemble averages of `M(ψ)` for `ρ`. -/
def roofCSet (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : Set ℝ :=
  { v : ℝ | ∃ E : PureEnsemble ρ, v = ∑ i, E.prob i * stabEntropy α (E.state i).vec }

/-- Set of ensemble averages of `h(ψ)` for `ρ`. -/
def roofGSet (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : Set ℝ :=
  { v : ℝ | ∃ E : PureEnsemble ρ, v = ∑ i, E.prob i * pauliNorm α (E.state i).vec }

/-- Set of ensemble averages of `h(ψ)^p` for `ρ`. -/
def roofGpSet (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : Set ℝ :=
  { v : ℝ | ∃ E : PureEnsemble ρ, v = ∑ i, E.prob i * pauliPowerSum α (E.state i).vec }

/-- Convex roof `C(ρ) = inf E[M(ψ)]`. -/
noncomputable def roofC (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : ℝ := sInf (roofCSet α ρ)

/-- Maximum average Pauli norm `G(ρ) = sup E[h(ψ)]`. -/
noncomputable def roofG (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : ℝ := sSup (roofGSet α ρ)

/-- Norm-roof entropy `B(ρ) = -K log₂ G(ρ)`. -/
noncomputable def roofB (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : ℝ :=
  -stabK α * Real.logb 2 (roofG α ρ)

/-- Maximum average stabilizer purity `G_p(ρ) = sup E[h(ψ)^p]`. -/
noncomputable def roofGp (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : ℝ := sSup (roofGpSet α ρ)

/-- Log-purity roof `L(ρ) = -1/(α-1) log₂ G_p(ρ)`. -/
noncomputable def roofL (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : ℝ :=
  -(1 / (α - 1)) * Real.logb 2 (roofGp α ρ)

lemma roofCSet_nonempty (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : (roofCSet α ρ).Nonempty := by
  rcases PureEnsemble.nonempty ρ with ⟨E⟩; exact ⟨_, E, rfl⟩

lemma roofGSet_nonempty (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : (roofGSet α ρ).Nonempty := by
  rcases PureEnsemble.nonempty ρ with ⟨E⟩; exact ⟨_, E, rfl⟩

lemma roofGpSet_nonempty (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : (roofGpSet α ρ).Nonempty := by
  rcases PureEnsemble.nonempty ρ with ⟨E⟩; exact ⟨_, E, rfl⟩

lemma roofCSet_bddBelow {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    BddBelow (roofCSet α ρ) := by
  refine ⟨0, ?_⟩
  rintro v ⟨E, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (E.prob_nonneg i) (stabEntropy_nonneg hα (E.state i))

lemma roofGSet_bddAbove {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    BddAbove (roofGSet α ρ) := by
  refine ⟨1, ?_⟩
  rintro v ⟨E, rfl⟩
  calc
    ∑ i, E.prob i * pauliNorm α (E.state i).vec
        ≤ ∑ i, E.prob i * 1 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (pauliNorm_le_one hα (E.state i)) (E.prob_nonneg i)
    _ = 1 := by simp [E.sum_prob]

lemma roofGpSet_bddAbove {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    BddAbove (roofGpSet α ρ) := by
  refine ⟨1, ?_⟩
  rintro v ⟨E, rfl⟩
  calc
    ∑ i, E.prob i * pauliPowerSum α (E.state i).vec
        ≤ ∑ i, E.prob i * 1 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (pauliPowerSum_le_one hα (E.state i)) (E.prob_nonneg i)
    _ = 1 := by simp [E.sum_prob]

lemma roofG_pos {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) : 0 < roofG α ρ := by
  rcases PureEnsemble.nonempty ρ with ⟨E⟩
  have hmem : (∑ i, E.prob i * pauliNorm α (E.state i).vec) ∈ roofGSet α ρ := ⟨E, rfl⟩
  have hpos : 0 < ∑ i, E.prob i * pauliNorm α (E.state i).vec := by
    have hex : ∃ i, 0 < E.prob i := by
      by_contra hall
      have h0 : ∑ i, E.prob i = 0 := Finset.sum_eq_zero fun i _ =>
        le_antisymm (not_lt.mp fun hi => hall ⟨i, hi⟩) (E.prob_nonneg i)
      linarith [E.sum_prob]
    rcases hex with ⟨i₀, hi₀⟩
    have hterm : 0 < E.prob i₀ * pauliNorm α (E.state i₀).vec :=
      mul_pos hi₀ (pauliNorm_pos (α := α) (E.state i₀))
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun i => E.prob i * pauliNorm α (E.state i).vec)
        (fun i _ => mul_nonneg (E.prob_nonneg i) (pauliNorm_nonneg α _))
        (Finset.mem_univ i₀))
  exact lt_of_lt_of_le hpos (le_csSup (roofGSet_bddAbove hα ρ) hmem)

lemma roofG_le_one {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) : roofG α ρ ≤ 1 :=
  csSup_le (roofGSet_nonempty α ρ) fun v ⟨E, hv⟩ => by
    rw [hv]
    calc
      ∑ i, E.prob i * pauliNorm α (E.state i).vec
          ≤ ∑ i, E.prob i * 1 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (pauliNorm_le_one hα (E.state i)) (E.prob_nonneg i)
      _ = 1 := by simp [E.sum_prob]

lemma roofGp_pos {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) : 0 < roofGp α ρ := by
  rcases PureEnsemble.nonempty ρ with ⟨E⟩
  have hmem : (∑ i, E.prob i * pauliPowerSum α (E.state i).vec) ∈ roofGpSet α ρ := ⟨E, rfl⟩
  have hpos : 0 < ∑ i, E.prob i * pauliPowerSum α (E.state i).vec := by
    have hex : ∃ i, 0 < E.prob i := by
      by_contra hall
      have h0 : ∑ i, E.prob i = 0 := Finset.sum_eq_zero fun i _ =>
        le_antisymm (not_lt.mp fun hi => hall ⟨i, hi⟩) (E.prob_nonneg i)
      linarith [E.sum_prob]
    rcases hex with ⟨i₀, hi₀⟩
    have hterm : 0 < E.prob i₀ * pauliPowerSum α (E.state i₀).vec :=
      mul_pos hi₀ (pauliPowerSum_pos (α := α) (E.state i₀))
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun i => E.prob i * pauliPowerSum α (E.state i).vec)
        (fun i _ => mul_nonneg (E.prob_nonneg i) (pauliPowerSum_nonneg α _))
        (Finset.mem_univ i₀))
  exact lt_of_lt_of_le hpos (le_csSup (roofGpSet_bddAbove hα ρ) hmem)

lemma roofGp_le_one {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) : roofGp α ρ ≤ 1 :=
  csSup_le (roofGpSet_nonempty α ρ) fun v ⟨E, hv⟩ => by
    rw [hv]
    calc
      ∑ i, E.prob i * pauliPowerSum α (E.state i).vec
          ≤ ∑ i, E.prob i * 1 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (pauliPowerSum_le_one hα (E.state i)) (E.prob_nonneg i)
      _ = 1 := by simp [E.sum_prob]

lemma roofC_nonneg {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) : 0 ≤ roofC α ρ :=
  le_csInf (roofCSet_nonempty α ρ) fun v ⟨E, hv⟩ => by
    rw [hv]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (E.prob_nonneg i) (stabEntropy_nonneg hα _)

lemma roofB_nonneg {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) : 0 ≤ roofB α ρ := by
  unfold roofB
  have hlog : Real.logb 2 (roofG α ρ) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (le_of_lt (roofG_pos hα ρ)) (roofG_le_one hα ρ)
  have hK := stabK_pos hα
  nlinarith

lemma roofL_nonneg {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) : 0 ≤ roofL α ρ := by
  unfold roofL
  have hlog : Real.logb 2 (roofGp α ρ) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (le_of_lt (roofGp_pos hα ρ)) (roofGp_le_one hα ρ)
  have h1 : 0 < 1 / (α - 1) := by positivity
  nlinarith

lemma roofC_le_of_ensemble {α : ℝ} (hα : 1 < α) {n : ℕ} {ρ : DensityMatrix n}
    (E : PureEnsemble ρ) :
    roofC α ρ ≤ ∑ i, E.prob i * stabEntropy α (E.state i).vec :=
  csInf_le (roofCSet_bddBelow hα ρ) ⟨E, rfl⟩

lemma le_roofG_of_ensemble {α : ℝ} (hα : 1 < α) {n : ℕ} {ρ : DensityMatrix n}
    (E : PureEnsemble ρ) :
    ∑ i, E.prob i * pauliNorm α (E.state i).vec ≤ roofG α ρ :=
  le_csSup (roofGSet_bddAbove hα ρ) ⟨E, rfl⟩

lemma le_roofGp_of_ensemble {α : ℝ} (hα : 1 < α) {n : ℕ} {ρ : DensityMatrix n}
    (E : PureEnsemble ρ) :
    ∑ i, E.prob i * pauliPowerSum α (E.state i).vec ≤ roofGp α ρ :=
  le_csSup (roofGpSet_bddAbove hα ρ) ⟨E, rfl⟩

/-! ### Invariance under qubit permutations and subadditivity -/

def PureEnsemble.perm {m n : ℕ} (σ : Fin m ≃ Fin n) {ρ : DensityMatrix n}
    (E : PureEnsemble ρ) : PureEnsemble (ρ.perm σ) where
  card := E.card
  prob := E.prob
  state := fun i => (E.state i).perm σ
  prob_nonneg := E.prob_nonneg
  sum_prob := E.sum_prob
  decomp := by
    ext x y
    have h := congrFun (congrFun E.decomp (fun i => x (σ.symm i))) (fun i => y (σ.symm i))
    simpa [DensityMatrix.perm, permMat, PureState.perm, permVec, proj, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] using h

def PureEnsemble.cast {n : ℕ} {ρ₁ ρ₂ : DensityMatrix n} (h : ρ₁ = ρ₂)
    (E : PureEnsemble ρ₁) : PureEnsemble ρ₂ :=
  h ▸ E

lemma roofC_perm (α : ℝ) {m n : ℕ} (σ : Fin m ≃ Fin n) (ρ : DensityMatrix n) :
    roofC α (ρ.perm σ) = roofC α ρ := by
  unfold roofC
  congr 1
  ext v
  constructor
  · rintro ⟨E, rfl⟩
    refine ⟨(E.perm σ.symm).cast (DensityMatrix.perm_symm_perm σ ρ), ?_⟩
    have hE : ∀ (ρ' : DensityMatrix n) (h : ρ' = ρ) (E' : PureEnsemble ρ'),
        ∑ i, (E'.cast h).prob i * stabEntropy α ((E'.cast h).state i).vec =
          ∑ i, E'.prob i * stabEntropy α (E'.state i).vec := by
      rintro _ rfl _; rfl
    rw [hE]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PureEnsemble.perm, PureState.perm, stabEntropy_perm]
  · rintro ⟨E, rfl⟩
    refine ⟨E.perm σ, ?_⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PureEnsemble.perm, PureState.perm, stabEntropy_perm]

lemma roofG_perm (α : ℝ) {m n : ℕ} (σ : Fin m ≃ Fin n) (ρ : DensityMatrix n) :
    roofG α (ρ.perm σ) = roofG α ρ := by
  unfold roofG
  congr 1
  ext v
  constructor
  · rintro ⟨E, rfl⟩
    refine ⟨(E.perm σ.symm).cast (DensityMatrix.perm_symm_perm σ ρ), ?_⟩
    have hE : ∀ (ρ' : DensityMatrix n) (h : ρ' = ρ) (E' : PureEnsemble ρ'),
        ∑ i, (E'.cast h).prob i * pauliNorm α ((E'.cast h).state i).vec =
          ∑ i, E'.prob i * pauliNorm α (E'.state i).vec := by
      rintro _ rfl _; rfl
    rw [hE]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PureEnsemble.perm, PureState.perm, pauliNorm_perm]
  · rintro ⟨E, rfl⟩
    refine ⟨E.perm σ, ?_⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PureEnsemble.perm, PureState.perm, pauliNorm_perm]

lemma roofB_perm (α : ℝ) {m n : ℕ} (σ : Fin m ≃ Fin n) (ρ : DensityMatrix n) :
    roofB α (ρ.perm σ) = roofB α ρ := by
  unfold roofB; rw [roofG_perm]

lemma roofGp_perm (α : ℝ) {m n : ℕ} (σ : Fin m ≃ Fin n) (ρ : DensityMatrix n) :
    roofGp α (ρ.perm σ) = roofGp α ρ := by
  unfold roofGp
  congr 1
  ext v
  constructor
  · rintro ⟨E, rfl⟩
    refine ⟨(E.perm σ.symm).cast (DensityMatrix.perm_symm_perm σ ρ), ?_⟩
    have hE : ∀ (ρ' : DensityMatrix n) (h : ρ' = ρ) (E' : PureEnsemble ρ'),
        ∑ i, (E'.cast h).prob i * pauliPowerSum α ((E'.cast h).state i).vec =
          ∑ i, E'.prob i * pauliPowerSum α (E'.state i).vec := by
      rintro _ rfl _; rfl
    rw [hE]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PureEnsemble.perm, PureState.perm, pauliPowerSum_perm]
  · rintro ⟨E, rfl⟩
    refine ⟨E.perm σ, ?_⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PureEnsemble.perm, PureState.perm, pauliPowerSum_perm]

lemma roofL_perm (α : ℝ) {m n : ℕ} (σ : Fin m ≃ Fin n) (ρ : DensityMatrix n) :
    roofL α (ρ.perm σ) = roofL α ρ := by
  unfold roofL; rw [roofGp_perm]

lemma roofC_tensor_le {α : ℝ} (hα : 1 < α) {n₁ n₂ : ℕ}
    (ρ₁ : DensityMatrix n₁) (ρ₂ : DensityMatrix n₂) :
    roofC α (dmTensor ρ₁ ρ₂) ≤ roofC α ρ₁ + roofC α ρ₂ := by
  have hpair : ∀ v₁ ∈ roofCSet α ρ₁, ∀ v₂ ∈ roofCSet α ρ₂,
      roofC α (dmTensor ρ₁ ρ₂) ≤ v₁ + v₂ := by
    rintro v₁ ⟨E₁, rfl⟩ v₂ ⟨E₂, rfl⟩
    calc
      roofC α (dmTensor ρ₁ ρ₂)
          ≤ ∑ k, (E₁.tensor E₂).prob k * stabEntropy α ((E₁.tensor E₂).state k).vec :=
            roofC_le_of_ensemble hα (E₁.tensor E₂)
      _ = ∑ i, E₁.prob i * stabEntropy α (E₁.state i).vec +
          ∑ j, E₂.prob j * stabEntropy α (E₂.state j).vec := by
            have h := Fintype.sum_equiv finProdFinEquiv.symm
              (fun k : Fin (E₁.card * E₂.card) =>
                E₁.prob (finProdFinEquiv.symm k).1 * E₂.prob (finProdFinEquiv.symm k).2 *
                  stabEntropy α ((E₁.state (finProdFinEquiv.symm k).1).tensor
                    (E₂.state (finProdFinEquiv.symm k).2)).vec)
              (fun p : Fin E₁.card × Fin E₂.card =>
                (E₁.prob p.1 * E₂.prob p.2) *
                  stabEntropy α ((E₁.state p.1).tensor (E₂.state p.2)).vec)
              (fun _ => rfl)
            trans (∑ p : Fin E₁.card × Fin E₂.card,
              (E₁.prob p.1 * E₂.prob p.2) *
                stabEntropy α ((E₁.state p.1).tensor (E₂.state p.2)).vec)
            · exact h
            simp_rw [PureState.tensor, stabEntropy_vecTensor, mul_add]
            rw [Fintype.sum_prod_type]
            dsimp only
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · calc
                ∑ i, ∑ j, E₁.prob i * E₂.prob j * stabEntropy α (E₁.state i).vec
                    = ∑ i, (E₁.prob i * stabEntropy α (E₁.state i).vec) * ∑ j, E₂.prob j := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ => by ring
                _ = ∑ i, E₁.prob i * stabEntropy α (E₁.state i).vec := by simp [E₂.sum_prob]
            · calc
                ∑ i, ∑ j, E₁.prob i * E₂.prob j * stabEntropy α (E₂.state j).vec
                    = (∑ i, E₁.prob i) * ∑ j, E₂.prob j * stabEntropy α (E₂.state j).vec := by
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ => by ring
                _ = ∑ j, E₂.prob j * stabEntropy α (E₂.state j).vec := by simp [E₁.sum_prob]
  have h1 : ∀ v₁ ∈ roofCSet α ρ₁, roofC α (dmTensor ρ₁ ρ₂) - v₁ ≤ roofC α ρ₂ := by
    intro v₁ hv₁
    exact le_csInf (roofCSet_nonempty α ρ₂) fun v₂ hv₂ => by linarith [hpair v₁ hv₁ v₂ hv₂]
  have h2 : roofC α (dmTensor ρ₁ ρ₂) - roofC α ρ₂ ≤ roofC α ρ₁ :=
    le_csInf (roofCSet_nonempty α ρ₁) fun v₁ hv₁ => by linarith [h1 v₁ hv₁]
  linarith

lemma roofG_tensor_ge {α : ℝ} (hα : 1 < α) {n₁ n₂ : ℕ}
    (ρ₁ : DensityMatrix n₁) (ρ₂ : DensityMatrix n₂) :
    roofG α ρ₁ * roofG α ρ₂ ≤ roofG α (dmTensor ρ₁ ρ₂) := by
  have hpair : ∀ v₁ ∈ roofGSet α ρ₁, ∀ v₂ ∈ roofGSet α ρ₂,
      v₁ * v₂ ≤ roofG α (dmTensor ρ₁ ρ₂) := by
    rintro v₁ ⟨E₁, rfl⟩ v₂ ⟨E₂, rfl⟩
    calc
      (∑ i, E₁.prob i * pauliNorm α (E₁.state i).vec) *
          (∑ j, E₂.prob j * pauliNorm α (E₂.state j).vec)
          = ∑ k, (E₁.tensor E₂).prob k * pauliNorm α ((E₁.tensor E₂).state k).vec := by
            have h := Fintype.sum_equiv finProdFinEquiv.symm
              (fun k : Fin (E₁.card * E₂.card) =>
                E₁.prob (finProdFinEquiv.symm k).1 * E₂.prob (finProdFinEquiv.symm k).2 *
                  pauliNorm α ((E₁.state (finProdFinEquiv.symm k).1).tensor
                    (E₂.state (finProdFinEquiv.symm k).2)).vec)
              (fun p : Fin E₁.card × Fin E₂.card =>
                (E₁.prob p.1 * E₂.prob p.2) *
                  pauliNorm α ((E₁.state p.1).tensor (E₂.state p.2)).vec)
              (fun _ => rfl)
            trans (∑ p : Fin E₁.card × Fin E₂.card,
              (E₁.prob p.1 * E₂.prob p.2) *
                pauliNorm α ((E₁.state p.1).tensor (E₂.state p.2)).vec)
            · simp_rw [PureState.tensor, pauliNorm_vecTensor]
              rw [Fintype.sum_prod_type]
              dsimp only
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            · exact h.symm
      _ ≤ roofG α (dmTensor ρ₁ ρ₂) := le_roofG_of_ensemble hα (E₁.tensor E₂)
  have hG2 : 0 < roofG α ρ₂ := roofG_pos hα ρ₂
  have h1 : ∀ v₁ ∈ roofGSet α ρ₁, 0 ≤ v₁ → v₁ * roofG α ρ₂ ≤ roofG α (dmTensor ρ₁ ρ₂) := by
    intro v₁ hv₁ hv1nn
    rcases eq_or_lt_of_le hv1nn with rfl | hv1pos
    · rw [zero_mul]; exact le_of_lt (roofG_pos hα _)
    · have hle : roofG α ρ₂ ≤ roofG α (dmTensor ρ₁ ρ₂) / v₁ :=
        csSup_le (roofGSet_nonempty α ρ₂) fun v₂ hv₂ =>
          (le_div_iff₀ hv1pos).mpr (by rw [mul_comm]; exact hpair v₁ hv₁ v₂ hv₂)
      exact (le_div_iff₀ hv1pos).mp hle |> fun h => by rwa [mul_comm] at h
  have h2 : roofG α ρ₁ ≤ roofG α (dmTensor ρ₁ ρ₂) / roofG α ρ₂ :=
    csSup_le (roofGSet_nonempty α ρ₁) fun v₁ ⟨E₁, hv₁⟩ => by
      have hv1nn : 0 ≤ v₁ := by
        rw [hv₁]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (E₁.prob_nonneg i) (pauliNorm_nonneg α _)
      exact (le_div_iff₀ hG2).mpr (h1 v₁ ⟨E₁, hv₁⟩ hv1nn)
  exact (le_div_iff₀ hG2).mp h2

lemma roofB_tensor_le {α : ℝ} (hα : 1 < α) {n₁ n₂ : ℕ}
    (ρ₁ : DensityMatrix n₁) (ρ₂ : DensityMatrix n₂) :
    roofB α (dmTensor ρ₁ ρ₂) ≤ roofB α ρ₁ + roofB α ρ₂ := by
  unfold roofB
  have hmul := roofG_tensor_ge hα ρ₁ ρ₂
  have hlog : Real.logb 2 (roofG α ρ₁ * roofG α ρ₂) ≤ Real.logb 2 (roofG α (dmTensor ρ₁ ρ₂)) :=
    Real.logb_le_logb_of_le (by norm_num) (mul_pos (roofG_pos hα ρ₁) (roofG_pos hα ρ₂)) hmul
  rw [Real.logb_mul (ne_of_gt (roofG_pos hα ρ₁)) (ne_of_gt (roofG_pos hα ρ₂))] at hlog
  have hK := stabK_pos hα
  nlinarith

lemma roofGp_tensor_ge {α : ℝ} (hα : 1 < α) {n₁ n₂ : ℕ}
    (ρ₁ : DensityMatrix n₁) (ρ₂ : DensityMatrix n₂) :
    roofGp α ρ₁ * roofGp α ρ₂ ≤ roofGp α (dmTensor ρ₁ ρ₂) := by
  have hpair : ∀ v₁ ∈ roofGpSet α ρ₁, ∀ v₂ ∈ roofGpSet α ρ₂,
      v₁ * v₂ ≤ roofGp α (dmTensor ρ₁ ρ₂) := by
    rintro v₁ ⟨E₁, rfl⟩ v₂ ⟨E₂, rfl⟩
    calc
      (∑ i, E₁.prob i * pauliPowerSum α (E₁.state i).vec) *
          (∑ j, E₂.prob j * pauliPowerSum α (E₂.state j).vec)
          = ∑ k, (E₁.tensor E₂).prob k * pauliPowerSum α ((E₁.tensor E₂).state k).vec := by
            have h := Fintype.sum_equiv finProdFinEquiv.symm
              (fun k : Fin (E₁.card * E₂.card) =>
                E₁.prob (finProdFinEquiv.symm k).1 * E₂.prob (finProdFinEquiv.symm k).2 *
                  pauliPowerSum α ((E₁.state (finProdFinEquiv.symm k).1).tensor
                    (E₂.state (finProdFinEquiv.symm k).2)).vec)
              (fun p : Fin E₁.card × Fin E₂.card =>
                (E₁.prob p.1 * E₂.prob p.2) *
                  pauliPowerSum α ((E₁.state p.1).tensor (E₂.state p.2)).vec)
              (fun _ => rfl)
            trans (∑ p : Fin E₁.card × Fin E₂.card,
              (E₁.prob p.1 * E₂.prob p.2) *
                pauliPowerSum α ((E₁.state p.1).tensor (E₂.state p.2)).vec)
            · simp_rw [PureState.tensor, pauliPowerSum_vecTensor]
              rw [Fintype.sum_prod_type]
              dsimp only
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            · exact h.symm
      _ ≤ roofGp α (dmTensor ρ₁ ρ₂) := le_roofGp_of_ensemble hα (E₁.tensor E₂)
  have hG2 : 0 < roofGp α ρ₂ := roofGp_pos hα ρ₂
  have h1 : ∀ v₁ ∈ roofGpSet α ρ₁, 0 ≤ v₁ → v₁ * roofGp α ρ₂ ≤ roofGp α (dmTensor ρ₁ ρ₂) := by
    intro v₁ hv₁ hv1nn
    rcases eq_or_lt_of_le hv1nn with rfl | hv1pos
    · rw [zero_mul]; exact le_of_lt (roofGp_pos hα _)
    · have hle : roofGp α ρ₂ ≤ roofGp α (dmTensor ρ₁ ρ₂) / v₁ :=
        csSup_le (roofGpSet_nonempty α ρ₂) fun v₂ hv₂ =>
          (le_div_iff₀ hv1pos).mpr (by rw [mul_comm]; exact hpair v₁ hv₁ v₂ hv₂)
      exact (le_div_iff₀ hv1pos).mp hle |> fun h => by rwa [mul_comm] at h
  have h2 : roofGp α ρ₁ ≤ roofGp α (dmTensor ρ₁ ρ₂) / roofGp α ρ₂ :=
    csSup_le (roofGpSet_nonempty α ρ₁) fun v₁ ⟨E₁, hv₁⟩ => by
      have hv1nn : 0 ≤ v₁ := by
        rw [hv₁]
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (E₁.prob_nonneg i) (pauliPowerSum_nonneg α _)
      exact (le_div_iff₀ hG2).mpr (h1 v₁ ⟨E₁, hv₁⟩ hv1nn)
  exact (le_div_iff₀ hG2).mp h2

lemma roofL_tensor_le {α : ℝ} (hα : 1 < α) {n₁ n₂ : ℕ}
    (ρ₁ : DensityMatrix n₁) (ρ₂ : DensityMatrix n₂) :
    roofL α (dmTensor ρ₁ ρ₂) ≤ roofL α ρ₁ + roofL α ρ₂ := by
  unfold roofL
  have hmul := roofGp_tensor_ge hα ρ₁ ρ₂
  have hlog : Real.logb 2 (roofGp α ρ₁ * roofGp α ρ₂) ≤ Real.logb 2 (roofGp α (dmTensor ρ₁ ρ₂)) :=
    Real.logb_le_logb_of_le (by norm_num) (mul_pos (roofGp_pos hα ρ₁) (roofGp_pos hα ρ₂)) hmul
  rw [Real.logb_mul (ne_of_gt (roofGp_pos hα ρ₁)) (ne_of_gt (roofGp_pos hα ρ₂))] at hlog
  have h1 : 0 < 1 / (α - 1) := by positivity
  nlinarith

/-! ### Regularizations `C^∞`, `B^∞`, `L^∞` via Fekete's subadditive lemma -/

lemma dmPow_add_perm {n : ℕ} (ρ : DensityMatrix n) (a b : ℕ) :
    dmPow ρ (a + b) =
      (dmTensor (dmPow ρ a) (dmPow ρ b)).perm (finCongr (Nat.mul_add n a b)) := by
  induction b with
  | zero =>
    apply DensityMatrix.ext
    ext x y
    simp only [Nat.add_zero, dmPow, dmTensor, dmZero, DensityMatrix.perm, permMat, matTensor,
      Matrix.of_apply, Matrix.one_apply, splitIdx]
    have h0 : (fun j : Fin (n * 0) => x ((finCongr (Nat.mul_add n a 0)).symm (Fin.natAdd (n * a) j))) =
        (fun j : Fin (n * 0) => y ((finCongr (Nat.mul_add n a 0)).symm (Fin.natAdd (n * a) j))) :=
      funext fun j => j.elim0
    simp only [h0, ↓reduceIte, mul_one]
    congr 1 <;> funext i <;> congr 1 <;> exact Fin.ext rfl
  | succ b ih =>
    apply DensityMatrix.ext
    ext x y
    change (dmTensor (dmPow ρ (a + b)) ρ).mat x y = _
    rw [ih]
    simp only [dmPow, dmTensor, DensityMatrix.perm, permMat, matTensor, Matrix.of_apply, splitIdx]
    rw [mul_assoc]
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
    · refine congrArg₂ (dmPow ρ a).mat
        (funext fun i => congrArg x (Fin.ext rfl))
        (funext fun i => congrArg y (Fin.ext rfl))
    · refine congrArg₂ (dmPow ρ b).mat
        (funext fun i => congrArg x (Fin.ext rfl))
        (funext fun i => congrArg y (Fin.ext rfl))
    · refine congrArg₂ ρ.mat
        (funext fun i => congrArg x (Fin.ext (by simp [finCongr, Fin.natAdd, Nat.mul_add, Nat.add_assoc])))
        (funext fun i => congrArg y (Fin.ext (by simp [finCongr, Fin.natAdd, Nat.mul_add, Nat.add_assoc])))

lemma roofC_pow_subadditive {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    Subadditive (fun j => roofC α (dmPow ρ j)) := by
  intro a b
  dsimp only
  rw [dmPow_add_perm ρ a b, roofC_perm]
  exact roofC_tensor_le hα (dmPow ρ a) (dmPow ρ b)

lemma roofB_pow_subadditive {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    Subadditive (fun j => roofB α (dmPow ρ j)) := by
  intro a b
  dsimp only
  rw [dmPow_add_perm ρ a b, roofB_perm]
  exact roofB_tensor_le hα (dmPow ρ a) (dmPow ρ b)

lemma roofL_pow_subadditive {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    Subadditive (fun j => roofL α (dmPow ρ j)) := by
  intro a b
  dsimp only
  rw [dmPow_add_perm ρ a b, roofL_perm]
  exact roofL_tensor_le hα (dmPow ρ a) (dmPow ρ b)

/-- Regularization `C^∞(ρ) = lim_{j → ∞} C(ρ^{⊗ j}) / j`. -/
noncomputable def regC (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : ℝ :=
  Filter.limUnder Filter.atTop (fun j : ℕ => roofC α (dmPow ρ j) / (j : ℝ))

/-- Regularization `B^∞(ρ) = lim_{j → ∞} B(ρ^{⊗ j}) / j`. -/
noncomputable def regB (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : ℝ :=
  Filter.limUnder Filter.atTop (fun j : ℕ => roofB α (dmPow ρ j) / (j : ℝ))

/-- Regularization `L^∞(ρ) = lim_{j → ∞} L(ρ^{⊗ j}) / j`. -/
noncomputable def regL (α : ℝ) {n : ℕ} (ρ : DensityMatrix n) : ℝ :=
  Filter.limUnder Filter.atTop (fun j : ℕ => roofL α (dmPow ρ j) / (j : ℝ))

lemma tendsto_regC {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    Tendsto (fun j : ℕ => roofC α (dmPow ρ j) / (j : ℝ)) atTop (𝓝 (regC α ρ)) := by
  have hsub := roofC_pow_subadditive hα ρ
  have hbdd : BddBelow (Set.range fun j : ℕ => roofC α (dmPow ρ j) / (j : ℝ)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact div_nonneg (roofC_nonneg hα _) (Nat.cast_nonneg j)⟩
  have ht := hsub.tendsto_lim hbdd
  have hlim : regC α ρ = hsub.lim := ht.limUnder_eq
  rwa [hlim]

lemma tendsto_regB {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    Tendsto (fun j : ℕ => roofB α (dmPow ρ j) / (j : ℝ)) atTop (𝓝 (regB α ρ)) := by
  have hsub := roofB_pow_subadditive hα ρ
  have hbdd : BddBelow (Set.range fun j : ℕ => roofB α (dmPow ρ j) / (j : ℝ)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact div_nonneg (roofB_nonneg hα _) (Nat.cast_nonneg j)⟩
  have ht := hsub.tendsto_lim hbdd
  have hlim : regB α ρ = hsub.lim := ht.limUnder_eq
  rwa [hlim]

lemma tendsto_regL {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    Tendsto (fun j : ℕ => roofL α (dmPow ρ j) / (j : ℝ)) atTop (𝓝 (regL α ρ)) := by
  have hsub := roofL_pow_subadditive hα ρ
  have hbdd : BddBelow (Set.range fun j : ℕ => roofL α (dmPow ρ j) / (j : ℝ)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact div_nonneg (roofL_nonneg hα _) (Nat.cast_nonneg j)⟩
  have ht := hsub.tendsto_lim hbdd
  have hlim : regL α ρ = hsub.lim := ht.limUnder_eq
  rwa [hlim]

lemma regC_le_div {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) {j : ℕ} (hj : 0 < j) :
    regC α ρ ≤ roofC α (dmPow ρ j) / (j : ℝ) := by
  have hsub := roofC_pow_subadditive hα ρ
  have hbdd : BddBelow (Set.range fun k : ℕ => roofC α (dmPow ρ k) / (k : ℝ)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact div_nonneg (roofC_nonneg hα _) (Nat.cast_nonneg k)⟩
  have ht := hsub.tendsto_lim hbdd
  have hlim : regC α ρ = hsub.lim := ht.limUnder_eq
  rw [hlim]
  exact hsub.lim_le_div hbdd (by omega)

lemma dmPow_one_perm {n : ℕ} (ρ : DensityMatrix n) :
    dmPow ρ 1 = ρ.perm (finCongr (Nat.mul_one n)) := by
  apply DensityMatrix.ext
  ext x y
  change (dmTensor dmZero ρ).mat x y = _
  simp only [dmTensor, dmZero, DensityMatrix.perm, permMat, matTensor, Matrix.of_apply,
    Matrix.one_apply, splitIdx]
  have h0 : (fun i : Fin 0 => x (Fin.castAdd n i)) =
      (fun i : Fin 0 => y (Fin.castAdd n i)) := funext fun i => i.elim0
  simp only [h0, ↓reduceIte, one_mul]
  congr 1 <;> funext i <;> congr 1 <;> exact Fin.ext (by simp [finCongr, Fin.natAdd])

lemma regC_le_roofC {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    regC α ρ ≤ roofC α ρ := by
  have h := regC_le_div hα ρ (j := 1) (by omega)
  rw [dmPow_one_perm, roofC_perm, Nat.cast_one, div_one] at h
  exact h

end InfoTheory.PaperProofs.StabilizerRoof
