import InfoTheory.Bridge.Quantum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pauli Hashing Gap: Core Definitions and Pauli Channel Algebra

Core definitions for the manuscript *"The Hashing Gap of Low-Noise Qubit Pauli Channels"*:
- Natural-logarithm Shannon entropy, binary entropy, KL divergence, and von Neumann entropy
  (`binEntNat`, `shannonEntNat`, `klDivNat`, `klScalar`, `vnEntropyNat`, `relEntropyNat`).
- Qubit Pauli labels `Fin 4` (`0 = I`, `1 = X`, `2 = Z`, `3 = Y`), XOR group law, Hamming weight,
  Pauli matrices, BB84 and general Pauli noise laws, Pauli multipliers, and the hashing rate.
- Receiver channel `pauliB`, complementary environment channel `pauliE`, and exact Pauli actions
  (`B(P_k) = λ_k P_k`, `B(π) = π`, `E(π) = diag(p)`).
- Spectral quadratic forms `bkmForm` (`H_W(J)`) and `arithForm` (`T_W(J)`), and the scalar weight
  functions `gFn` and `fFn`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Natural-logarithm entropies and divergences -/

/-- Binary entropy in nats: `h(x) = -x ln x - (1 - x) ln(1 - x)` with `0 ln 0 = 0`. -/
def binEntNat (x : ℝ) : ℝ :=
  -(x * Real.log x) - (1 - x) * Real.log (1 - x)

/-- Shannon entropy in nats on a finite type: `H(p) = -∑ i, p i * ln(p i)`. -/
def shannonEntNat {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i : ι, -(p i * Real.log (p i))

/-- Classical KL divergence in nats: `D(p ‖ q) = ∑ i, p i * ln(p i / q i)`. -/
def klDivNat {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

/-- Scalar Bregman/KL generator `F(x) = x ln x - x + 1` (Section V). -/
def klScalar (x : ℝ) : ℝ :=
  x * Real.log x - x + 1

/-- Von Neumann entropy in nats: `S(M) = (ln 2) · matEntropy(M)` (so `-∑ λ_i ln λ_i` for
Hermitian `M` with nonnegative eigenvalues). -/
def vnEntropyNat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.log 2 * matEntropy M

theorem binEntNat_zero : binEntNat 0 = 0 := by
  simp [binEntNat]

theorem binEntNat_one : binEntNat 1 = 0 := by
  simp [binEntNat]

theorem binEntNat_symm (x : ℝ) : binEntNat (1 - x) = binEntNat x := by
  simp [binEntNat]
  ring

theorem binEntNat_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEntNat x := by
  unfold binEntNat
  have h1' : 0 ≤ 1 - x := sub_nonneg.mpr h1
  have t1 : 0 ≤ -(x * Real.log x) := by
    by_cases hx : x = 0
    · subst hx; simp
    · have hxpos : 0 < x := lt_of_le_of_ne h0 (Ne.symm hx)
      have hlog : Real.log x ≤ 0 := Real.log_nonpos h0 h1
      nlinarith
  have t2 : 0 ≤ -((1 - x) * Real.log (1 - x)) := by
    by_cases hx : 1 - x = 0
    · rw [hx]; simp
    · have hxpos : 0 < 1 - x := lt_of_le_of_ne h1' (Ne.symm hx)
      have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1' (by linarith)
      nlinarith
  linarith

theorem binEntNat_le_log_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    binEntNat x ≤ Real.log 2 := by
  by_cases hx0 : x = 0
  · subst hx0; rw [binEntNat_zero]; exact Real.log_nonneg (by norm_num)
  by_cases hx1 : x = 1
  · subst hx1; rw [binEntNat_one]; exact Real.log_nonneg (by norm_num)
  have hxp : 0 < x := lt_of_le_of_ne h0 (Ne.symm hx0)
  have h1xp : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne h1 hx1)
  have hlog1 : Real.log (1 / (2 * x)) ≤ 1 / (2 * x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log (1 / (2 * (1 - x))) ≤ 1 / (2 * (1 - x)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h1' : x * Real.log (1 / (2 * x)) ≤ 1 / 2 - x := by
    have := mul_le_mul_of_nonneg_left hlog1 h0
    have heq : x * (1 / (2 * x) - 1) = 1 / 2 - x := by field_simp
    linarith
  have h2' : (1 - x) * Real.log (1 / (2 * (1 - x))) ≤ 1 / 2 - (1 - x) := by
    have := mul_le_mul_of_nonneg_left hlog2 h1xp.le
    have heq : (1 - x) * (1 / (2 * (1 - x)) - 1) = 1 / 2 - (1 - x) := by field_simp
    linarith
  have hl1 : Real.log (1 / (2 * x)) = -Real.log 2 - Real.log x := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hxp.ne']; ring
  have hl2 : Real.log (1 / (2 * (1 - x))) = -Real.log 2 - Real.log (1 - x) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1xp.ne']; ring
  rw [hl1] at h1'
  rw [hl2] at h2'
  unfold binEntNat
  linarith

theorem vnEntropyNat_eq_sum_eigenvalues {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (hnn : ∀ i, 0 ≤ hM.eigenvalues i) :
    vnEntropyNat M = ∑ i : Fin d, -(hM.eigenvalues i * Real.log (hM.eigenvalues i)) := by
  unfold vnEntropyNat matEntropy
  rw [dite_eq_left hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hnn i
  by_cases h0 : hM.eigenvalues i = 0
  · simp [h0, negPLogP]
  · have hpos : ¬ hM.eigenvalues i ≤ 0 := not_le.mpr (lt_of_le_of_ne hi (Ne.symm h0))
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [negPLogP, hpos, ↓reduceIte, log2]
    field_simp [hlog2]

theorem vnEntropyNat_diag {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin d, p i = 1) :
    vnEntropyNat (Matrix.diagonal (fun i => (p i : ℂ))) = shannonEntNat p := by
  let P : ProbDist (Fin d) := ⟨p, hp, hsum⟩
  unfold vnEntropyNat shannonEntNat
  have hdiag : matEntropy (Matrix.diagonal (fun i => (P.pmf i : ℂ))) = shannonEntropy P :=
    matEntropy_diag P
  change Real.log 2 * matEntropy (Matrix.diagonal (fun i => (P.pmf i : ℂ))) = _
  rw [hdiag, shannonEntropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hp i
  by_cases h0 : p i = 0
  · simp [P, h0, negPLogP]
  · have hpos : ¬ p i ≤ 0 := not_le.mpr (lt_of_le_of_ne hi (Ne.symm h0))
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [P, negPLogP, hpos, ↓reduceIte, log2]
    field_simp [hlog2]

theorem vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) :
    vnEntropyNat (M * Mᴴ) = vnEntropyNat (Mᴴ * M) := by
  unfold vnEntropyNat
  rw [matEntropy_mul_conjTranspose_eq_conjTranspose_mul]

/-- Concrete finite-dimensional Umegaki relative entropy in nats `D(V ‖ W) = Tr(V (ln V - ln W))`
for Hermitian `V, W` with `W > 0`, computed in the eigenbasis of `W`. -/
def relEntropyNat {d : ℕ} (V W : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  exact if hW : W.IsHermitian then
    -vnEntropyNat V -
      ∑ i : Fin d,
        (((hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * V *
          (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i i).re *
        Real.log (hW.eigenvalues i)
  else 0

/-! ### Qubit Pauli labels, matrices, channels, and noise conventions -/

/-- XOR addition on Pauli labels `Fin 4` (`0=I, 1=X, 2=Z, 3=Y`). -/
def pauliXor (i j : Fin 4) : Fin 4 :=
  ⟨Nat.xor i.1 j.1, by
    have hi := i.2; have hj := j.2
    fin_cases i <;> fin_cases j <;> decide⟩

/-- Hamming weight `|k|` of a Pauli label in `𝔽₂²` (`0↦0, 1↦1, 2↦1, 3↦2`). -/
def pauliWeight : Fin 4 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

/-- Pauli matrix indexed by `Fin 4` in the paper's order `(I, X, Z, Y)`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => pauliI
  | ⟨1, _⟩ => pauliX
  | ⟨2, _⟩ => pauliZ
  | ⟨3, _⟩ => pauliY

/-- Commutation predicate for Pauli labels: `i` and `j` commute iff `i = 0`, `j = 0`, or `i = j`. -/
def pauliCommute (i j : Fin 4) : Bool :=
  i == 0 || j == 0 || i == j

theorem pauliXor_comm (i j : Fin 4) : pauliXor i j = pauliXor j i := by
  fin_cases i <;> fin_cases j <;> decide

theorem pauliXor_self (i : Fin 4) : pauliXor i i = 0 := by
  fin_cases i <;> decide

theorem pauliXor_zero_left (i : Fin 4) : pauliXor 0 i = i := by
  fin_cases i <;> decide

theorem pauliXor_zero_right (i : Fin 4) : pauliXor i 0 = i := by
  fin_cases i <;> decide

theorem pauliXor_assoc (i j k : Fin 4) :
    pauliXor (pauliXor i j) k = pauliXor i (pauliXor j k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem pauliMat_isHermitian (i : Fin 4) : (pauliMat i).IsHermitian := by
  fin_cases i <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

theorem pauliMat_mul_self (i : Fin 4) : pauliMat i * pauliMat i = 1 := by
  fin_cases i <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]

theorem pauliMat_conj_eq (i k : Fin 4) :
    pauliMat i * pauliMat k * pauliMat i =
      if pauliCommute i k then pauliMat k else -pauliMat k := by
  fin_cases i <;> fin_cases k <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliCommute, pauliI, pauliX, pauliY, pauliZ,
        Fin.sum_univ_two, Matrix.mul_apply]

theorem pauliMat_trace_mul (i j : Fin 4) :
    (pauliMat i * pauliMat j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num

/-- BB84 error law `p = ((1-q)^2, q(1-q), q(1-q), q^2)` in the order `(I, X, Z, Y)`. -/
def bb84Law (q : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (1 - q) ^ 2
  | ⟨1, _⟩ => q * (1 - q)
  | ⟨2, _⟩ => q * (1 - q)
  | ⟨3, _⟩ => q ^ 2

/-- General Pauli error law `p_0 = 1 - q`, `p_k = q u_k` for `k ∈ {1, 2, 3}`. -/
def genPauliLaw (q : ℝ) (u : Fin 3 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 1 - q
  | ⟨1, _⟩ => q * u 0
  | ⟨2, _⟩ => q * u 1
  | ⟨3, _⟩ => q * u 2

/-- Pauli multiplier `λ_k = 2(p_0 + p_k) - 1` for `k ≠ 0` (and `1` for `k = 0`). -/
def pauliMultiplier (p : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then 1 else 2 * (p 0 + p k) - 1

/-- Hashing rate in nats: `R_hash(p) = ln 2 - H(p)`. -/
def hashingRate (p : Fin 4 → ℝ) : ℝ :=
  Real.log 2 - shannonEntNat p

theorem bb84Law_sum (q : ℝ) : ∑ i : Fin 4, bb84Law q i = 1 := by
  rw [Fin.sum_univ_four]
  simp [bb84Law]
  ring

theorem bb84Law_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (i : Fin 4) :
    0 ≤ bb84Law q i := by
  fin_cases i <;> simp [bb84Law] <;> nlinarith

theorem bb84Law_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (i : Fin 4) :
    0 < bb84Law q i := by
  fin_cases i <;> simp [bb84Law] <;> nlinarith

theorem genPauliLaw_sum {q : ℝ} {u : Fin 3 → ℝ} (hu : ∑ j : Fin 3, u j = 1) :
    ∑ i : Fin 4, genPauliLaw q u i = 1 := by
  rw [Fin.sum_univ_four]
  rw [Fin.sum_univ_three] at hu
  simp only [genPauliLaw]
  linear_combination q * hu

theorem genPauliLaw_nonneg {q : ℝ} {u : Fin 3 → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hu : ∀ j, 0 ≤ u j) (i : Fin 4) :
    0 ≤ genPauliLaw q u i := by
  fin_cases i <;> simp [genPauliLaw]
  · linarith
  · exact mul_nonneg hq0 (hu 0)
  · exact mul_nonneg hq0 (hu 1)
  · exact mul_nonneg hq0 (hu 2)

theorem pauliMultiplier_bb84 (q : ℝ) (k : Fin 4) :
    pauliMultiplier (bb84Law q) k = (1 - 2 * q) ^ pauliWeight k := by
  fin_cases k <;> simp [pauliMultiplier, bb84Law, pauliWeight] <;> ring

theorem pauliMultiplier_gen {q : ℝ} {u : Fin 3 → ℝ} (k : Fin 3) :
    pauliMultiplier (genPauliLaw q u) k.succ = 1 - 2 * q * (1 - u k) := by
  fin_cases k <;> simp [pauliMultiplier, genPauliLaw] <;> ring

theorem shannonEntNat_bb84 {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    shannonEntNat (bb84Law q) = 2 * binEntNat q := by
  have h1q : 0 < 1 - q := sub_pos.mpr h1
  unfold shannonEntNat binEntNat
  rw [Fin.sum_univ_four]
  simp only [bb84Law]
  rw [Real.log_pow, Real.log_mul h0.ne' h1q.ne', Real.log_pow]
  push_cast
  ring

theorem hashingRate_bb84 {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    hashingRate (bb84Law q) = Real.log 2 - 2 * binEntNat q := by
  rw [hashingRate, shannonEntNat_bb84 h0 h1]

/-- Receiver Pauli channel `B(M) = ∑_i p_i P_i M P_i` (eq. (1)). -/
def pauliB (p : Fin 4 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i : Fin 4, (p i : ℂ) • (pauliMat i * M * pauliMat i)

/-- Complementary environment channel `E(M)_{ij} = √(p_i p_j) Tr(P_j P_i M)` (eq. (1)). -/
def pauliE (p : Fin 4 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    ((Real.sqrt (p i * p j) : ℝ) : ℂ) * (pauliMat j * pauliMat i * M).trace

/-- Maximally mixed qubit state `π = I / 2`. -/
def maxMixed2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem pauliB_pauliMat {p : Fin 4 → ℝ} (hp : ∑ i : Fin 4, p i = 1) (k : Fin 4) :
    pauliB p (pauliMat k) = (pauliMultiplier p k : ℂ) • pauliMat k := by
  rw [Fin.sum_univ_four] at hp
  have hsum : (p 0 : ℂ) + (p 1 : ℂ) + (p 2 : ℂ) + (p 3 : ℂ) = 1 := by exact_mod_cast hp
  fin_cases k <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliB, pauliMat, pauliMultiplier, pauliI, pauliX, pauliY, pauliZ,
        Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply] <;>
      first
        | linear_combination hsum
        | linear_combination -hsum
        | linear_combination Complex.I * hsum
        | linear_combination -Complex.I * hsum

theorem pauliB_maxMixed2 {p : Fin 4 → ℝ} (hp : ∑ i : Fin 4, p i = 1) :
    pauliB p maxMixed2 = maxMixed2 := by
  have hB0 : pauliB p 1 = 1 := by
    have h := pauliB_pauliMat hp 0
    simpa [pauliMat, pauliI, pauliMultiplier] using h
  have hlin : ∀ (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      pauliB p (c • M) = c • pauliB p M := by
    intro c M
    unfold pauliB
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  unfold maxMixed2
  rw [hlin, hB0]

theorem pauliE_maxMixed2 {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) :
    pauliE p maxMixed2 = Matrix.diagonal (fun i => (p i : ℂ)) := by
  ext i j
  simp only [pauliE, maxMixed2, Matrix.of_apply, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_one, pauliMat_trace_mul, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    have hsq : Real.sqrt (p i * p i) = p i := Real.sqrt_mul_self (hp i)
    rw [hsq]
    push_cast
    ring
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-! ### Spectral weight functions and quadratic forms -/

/-- Logarithmic-mean weight `g(z) = z / (1 - e^{-z})` with `g(0) = 1`. -/
def gFn (z : ℝ) : ℝ :=
  if z = 0 then 1 else z / (1 - Real.exp (-z))

/-- Reciprocal arithmetic-mean weight `f(z) = 2 / (1 + e^{-z})`. -/
def fFn (z : ℝ) : ℝ :=
  2 / (1 + Real.exp (-z))

/-- Divided difference `(ln a - ln b) / (a - b)` with `1 / a` on the diagonal `a = b`. -/
def logDivDiff (a b : ℝ) : ℝ :=
  if a = b then 1 / a else (Real.log a - Real.log b) / (a - b)

/-- Logarithmic-mean (BKM) quadratic form `H_W(J)` in an eigenbasis of `W` (Lemma 2). -/
def bkmForm {d : ℕ} (w : Fin d → ℝ) (J : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (J i j) * logDivDiff (w i) (w j)

/-- Arithmetic-mean quadratic form `T_W(J)` in an eigenbasis of `W` (Lemma 2). -/
def arithForm {d : ℕ} (w : Fin d → ℝ) (J : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, 2 * Complex.normSq (J i j) / (w i + w j)

theorem logDivDiff_symm (a b : ℝ) : logDivDiff a b = logDivDiff b a := by
  unfold logDivDiff
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp only [h, h', ↓reduceIte]
    rw [← neg_sub (Real.log a) (Real.log b), ← neg_sub a b, neg_div_neg_eq]

theorem logDivDiff_eq_gFn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logDivDiff a b = gFn (Real.log (b / a)) / b := by
  unfold logDivDiff gFn
  by_cases h : a = b
  · subst h
    simp [div_self ha.ne']
  · have hne : Real.log (b / a) ≠ 0 := by
      intro hlog
      have hba : b / a = 1 := by
        have := congrArg Real.exp hlog
        rw [Real.exp_log (div_pos hb ha), Real.exp_zero] at this
        exact this
      exact h ((div_eq_one_iff_eq ha.ne').mp hba).symm
    simp only [h, hne, ↓reduceIte]
    rw [Real.exp_neg, Real.exp_log (div_pos hb ha), inv_div, Real.log_div hb.ne' ha.ne']
    have hsub : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hsub' : a - b ≠ 0 := sub_ne_zero.mpr h
    have h1 : 1 - a / b = (b - a) / b := by field_simp
    rw [h1]
    field_simp [hb.ne', hsub, hsub']
    ring

theorem arithWeight_eq_fFn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 / (a + b) = fFn (Real.log (b / a)) / b := by
  unfold fFn
  rw [Real.exp_neg, Real.exp_log (div_pos hb ha), inv_div]
  have hab : a + b ≠ 0 := by linarith
  field_simp [hb.ne', hab]
  ring

end

end InfoTheory.PaperProofs.PauliHashingGap
