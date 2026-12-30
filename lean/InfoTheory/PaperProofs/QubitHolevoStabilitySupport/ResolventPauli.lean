import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.ResolventEntropy
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.NormalForm

/-!
# Pauli-Dephasing Algebra and Resolvent Comparison (Support for Lemma 2)

Provides:
1. `kronMat` linearity helpers and `tensorChannelApplyDensity`.
2. `qubitIdx`, `qubitEquiv`, `pauliUnitary`, `pauliKet`, `blockDiag2`, `diagBlock2`, `pauliBlock`.
3. `pauliDephase_eq_unitary_blockDiag2`, `pauliBlock_sum_eq_partialTraceA`.
4. `pauliDephase_le_one_sub_lam` (two-sided sandwich `P_j Z ≤ (1 - λ) (I_2 ⊗ τ)`).
5. `resolventFormR_pauli_orth` (Pauli orthogonality under `Q_R(I_2 ⊗ τ, ·)`).
6. `relEntropyPosDef_pauli_resolvent_le` and `relEntropyPosDef_blockDiag2`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-! ### Elementary `kronMat`, `PosSemidef`, and `tensorChannelApply` Helpers -/

lemma kronMat_add_left {m n p q : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    kronMat (A₁ + A₂) B = kronMat A₁ B + kronMat A₂ B := by
  ext i j; simp only [kronMat, Matrix.of_apply, Matrix.add_apply, add_mul]

lemma kronMat_add_right {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B₁ B₂ : Matrix (Fin p) (Fin q) ℂ) :
    kronMat A (B₁ + B₂) = kronMat A B₁ + kronMat A B₂ := by
  ext i j; simp only [kronMat, Matrix.of_apply, Matrix.add_apply, mul_add]

lemma kronMat_sub_left {m n p q : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    kronMat (A₁ - A₂) B = kronMat A₁ B - kronMat A₂ B := by
  ext i j; simp only [kronMat, Matrix.of_apply, Matrix.sub_apply, sub_mul]

lemma kronMat_sub_right {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B₁ B₂ : Matrix (Fin p) (Fin q) ℂ) :
    kronMat A (B₁ - B₂) = kronMat A B₁ - kronMat A B₂ := by
  ext i j; simp only [kronMat, Matrix.of_apply, Matrix.sub_apply, mul_sub]

lemma kronMat_smul_left {m n p q : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    kronMat (c • A) B = c • kronMat A B := by
  ext i j; simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma kronMat_smul_right {m n p q : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    kronMat A (c • B) = c • kronMat A B := by
  ext i j; simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma kronMat_zero_left {m n p q : ℕ} (B : Matrix (Fin p) (Fin q) ℂ) :
    kronMat (0 : Matrix (Fin m) (Fin n) ℂ) B = 0 := by
  ext i j; simp [kronMat]

lemma kronMat_sum_left {ι : Type*} {m n p q : ℕ} (s : Finset ι)
    (A : ι → Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    kronMat (∑ i ∈ s, A i) B = ∑ i ∈ s, kronMat (A i) B := by
  ext r c; simp only [kronMat, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

lemma kronMat_sum_right {ι : Type*} {m n p q : ℕ} (s : Finset ι)
    (A : Matrix (Fin m) (Fin n) ℂ) (B : ι → Matrix (Fin p) (Fin q) ℂ) :
    kronMat A (∑ i ∈ s, B i) = ∑ i ∈ s, kronMat A (B i) := by
  ext r c; simp only [kronMat, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]

lemma posSemidef_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    {F : ι → Matrix (Fin d) (Fin d) ℂ} (hF : ∀ i ∈ s, (F i).PosSemidef) :
    (∑ i ∈ s, F i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma densityMatrix_ext {d : ℕ} {ρ σ : DensityMatrix d} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; congr

lemma tensorChannelApply_kron {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin e₁) (Fin e₁) ℂ) :
    tensorChannelApply N₁ N₂ (kronMat A B) = kronMat (N₁.applyMat A) (N₂.applyMat B) := by
  unfold tensorChannelApply QuantumChannel.applyMat
  simp only [kronMat_conjTranspose, kronMat_mul]
  rw [kronMat_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kronMat_sum_right]

lemma tensorChannelApply_sum {ι : Type*} {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (s : Finset ι) (F : ι → Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) :
    tensorChannelApply N₁ N₂ (∑ i ∈ s, F i) = ∑ i ∈ s, tensorChannelApply N₁ N₂ (F i) := by
  unfold tensorChannelApply
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  calc ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus, ∑ i ∈ s,
        kronMat (N₁.kraus a) (N₂.kraus b) * F i * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ
      = ∑ a : Fin N₁.numKraus, ∑ i ∈ s, ∑ b : Fin N₂.numKraus,
        kronMat (N₁.kraus a) (N₂.kraus b) * F i * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
        kronMat (N₁.kraus a) (N₂.kraus b) * F i * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ :=
        Finset.sum_comm

/-- Apply `N₁ ⊗ N₂` to a bipartite density matrix, returning a `DensityMatrix`. -/
def tensorChannelApplyDensity {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (ρ : DensityMatrix (d₁ * e₁)) : DensityMatrix (d₂ * e₂) where
  mat := tensorChannelApply N₁ N₂ ρ.mat
  posSemidef := by
    unfold tensorChannelApply
    exact posSemidef_finset_sum _ fun a _ => posSemidef_finset_sum _ fun b _ =>
      ρ.posSemidef.mul_mul_conjTranspose_same _
  trace_one := by
    unfold tensorChannelApply
    have hsum : (∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
        kronMat (N₁.kraus a) (N₂.kraus b) * ρ.mat * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ).trace =
        ((∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
          (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * kronMat (N₁.kraus a) (N₂.kraus b)) * ρ.mat).trace := by
      simp only [Matrix.trace_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.trace_mul_cycle]
    rw [hsum]
    have htp : ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
        (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * kronMat (N₁.kraus a) (N₂.kraus b) = 1 := by
      simp only [kronMat_conjTranspose, kronMat_mul]
      have h1 : ∀ a : Fin N₁.numKraus,
          ∑ b : Fin N₂.numKraus, kronMat ((N₁.kraus a)ᴴ * N₁.kraus a) ((N₂.kraus b)ᴴ * N₂.kraus b) =
          kronMat ((N₁.kraus a)ᴴ * N₁.kraus a) 1 := fun a => by
        rw [← kronMat_sum_right, N₂.tracePreserving]
      simp_rw [h1, ← kronMat_sum_left, N₁.tracePreserving, kronMat_one]
    rw [htp, Matrix.one_mul, ρ.trace_one]

/-! ### Row-Major Qubit Indexing `qubitIdx` & `qubitEquiv` -/

lemma nat_lt_two_iff (n : ℕ) (h : n < 2) : n = 0 ∨ n = 1 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => exact absurd h (by omega)

/-- Row-major index `(a, r) ↦ a * d + r` for `a : Fin 2`, `r : Fin d`. -/
def qubitIdx {d : ℕ} (a : Fin 2) (r : Fin d) : Fin (2 * d) :=
  ⟨a.1 * d + r.1, by
    calc a.1 * d + r.1 < a.1 * d + d := Nat.add_lt_add_left r.2 _
      _ = (a.1 + 1) * d := by ring
      _ ≤ 2 * d := Nat.mul_le_mul_right d a.2⟩

lemma qubitIdx_div {d : ℕ} (a : Fin 2) (r : Fin d) : (qubitIdx a r).1 / d = a.1 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ r.2
  change (a.1 * d + r.1) / d = a.1
  rw [mul_comm a.1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt r.2, add_zero]

lemma qubitIdx_mod {d : ℕ} (a : Fin 2) (r : Fin d) : (qubitIdx a r).1 % d = r.1 := by
  change (a.1 * d + r.1) % d = r.1
  rw [mul_comm a.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]

/-- Row-major equivalence `Fin 2 × Fin d ≃ Fin (2 * d)`. -/
def qubitEquiv (d : ℕ) : Fin 2 × Fin d ≃ Fin (2 * d) where
  toFun p := qubitIdx p.1 p.2
  invFun idx :=
    have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ idx.2
    (⟨idx.1 / d, Nat.div_lt_of_lt_mul (by have := idx.2; linarith)⟩,
     ⟨idx.1 % d, Nat.mod_lt _ hd⟩)
  left_inv p := by ext <;> simp [qubitIdx_div, qubitIdx_mod]
  right_inv idx := by
    ext; dsimp [qubitIdx]; rw [mul_comm (idx.1 / d) d, Nat.div_add_mod]

lemma qubitIdx_surj {d : ℕ} (i : Fin (2 * d)) : ∃ (a : Fin 2) (r : Fin d), i = qubitIdx a r :=
  ⟨((qubitEquiv d).symm i).1, ((qubitEquiv d).symm i).2, ((qubitEquiv d).right_inv i).symm⟩

lemma kronMat_one_mul_apply {d : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (W : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (a : Fin 2) (r : Fin d) (y : Fin (2 * d)) :
    (kronMat A (1 : Matrix (Fin d) (Fin d) ℂ) * W) (qubitIdx a r) y =
      ∑ a' : Fin 2, A a a' * W (qubitIdx a' r) y := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ r.2
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp (qubitEquiv d), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single r]
  · have h1 : (⟨(qubitIdx a r).1 / d, Nat.div_lt_of_lt_mul (by have := (qubitIdx a r).2; linarith)⟩ : Fin 2) = a :=
      Fin.ext (qubitIdx_div a r)
    have h2 : (⟨(qubitIdx a' r).1 / d, Nat.div_lt_of_lt_mul (by have := (qubitIdx a' r).2; linarith)⟩ : Fin 2) = a' :=
      Fin.ext (qubitIdx_div a' r)
    have h3 : (⟨(qubitIdx a r).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext (qubitIdx_mod a r)
    have h4 : (⟨(qubitIdx a' r).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext (qubitIdx_mod a' r)
    simp only [qubitEquiv, Equiv.coe_fn_mk, h1, h2, h3, h4, ↓reduceIte, mul_one]
  · intro x' _ hx'
    have hne : (⟨(qubitIdx a' x').1 % d, Nat.mod_lt _ hd⟩ : Fin d) ≠ r := by
      intro h; apply hx'; ext; simpa [qubitIdx_mod] using congrArg Fin.val h
    have h3 : (⟨(qubitIdx a r).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext (qubitIdx_mod a r)
    simp only [qubitEquiv, Equiv.coe_fn_mk, h3, if_neg hne.symm, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_kronMat_one_apply {d : ℕ} (W : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin (2 * d)) (b : Fin 2) (c : Fin d) :
    (W * kronMat B (1 : Matrix (Fin d) (Fin d) ℂ)) x (qubitIdx b c) =
      ∑ b' : Fin 2, W x (qubitIdx b' c) * B b' b := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ c.2
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp (qubitEquiv d), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single c]
  · have h1 : (⟨(qubitIdx b' c).1 / d, Nat.div_lt_of_lt_mul (by have := (qubitIdx b' c).2; linarith)⟩ : Fin 2) = b' :=
      Fin.ext (qubitIdx_div b' c)
    have h2 : (⟨(qubitIdx b c).1 / d, Nat.div_lt_of_lt_mul (by have := (qubitIdx b c).2; linarith)⟩ : Fin 2) = b :=
      Fin.ext (qubitIdx_div b c)
    have h3 : (⟨(qubitIdx b' c).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = c := Fin.ext (qubitIdx_mod b' c)
    have h4 : (⟨(qubitIdx b c).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = c := Fin.ext (qubitIdx_mod b c)
    simp only [qubitEquiv, Equiv.coe_fn_mk, h1, h2, h3, h4, ↓reduceIte, mul_one]
  · intro x' _ hx'
    have hne : (⟨(qubitIdx b' x').1 % d, Nat.mod_lt _ hd⟩ : Fin d) ≠ c := by
      intro h; apply hx'; ext; simpa [qubitIdx_mod] using congrArg Fin.val h
    have h4 : (⟨(qubitIdx b c).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = c := Fin.ext (qubitIdx_mod b c)
    simp only [qubitEquiv, Equiv.coe_fn_mk, h4, if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Pauli Dephasings, Eigenbases, and `blockDiag2` -/

/-- The three Pauli-dephasing channels `P_j(W) = (1/2) (W + (σ_j ⊗ I) W (σ_j ⊗ I))`. -/
def pauliDephase {dB' : ℕ} (j : Fin 3) (W : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) :
    Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (W + kronMat (pauli j) 1 * W * kronMat (pauli j) 1)

lemma pauli_sq (j : Fin 3) : pauli j * pauli j = 1 := by
  fin_cases j <;> (ext i k; fin_cases i <;> fin_cases k <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two])

lemma pauli_mul_trace (j k : Fin 3) :
    (pauli j * pauli k).trace = if j = k then 2 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- Unitary matrix whose columns are the `|+_j⟩` and `|-_j⟩` eigenstates of `pauli j`. -/
def pauliUnitary (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  match j with
  | ⟨0, _⟩ => !![s, s; s, -s]
  | ⟨1, _⟩ => !![s, s; Complex.I * s, -Complex.I * s]
  | ⟨2, _⟩ => !![1, 0; 0, 1]

lemma pauliUnitary_conjTranspose_mul (j : Fin 3) :
    (pauliUnitary j)ᴴ * pauliUnitary j = 1 := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  fin_cases j <;> (ext r c; fin_cases r <;> fin_cases c <;>
    simp [pauliUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    try ring_nf <;> simp [Complex.I_sq, hsq] <;> try norm_num)

lemma pauliUnitary_mul_conjTranspose (j : Fin 3) :
    pauliUnitary j * (pauliUnitary j)ᴴ = 1 :=
  mul_eq_one_comm.mp (pauliUnitary_conjTranspose_mul j)

lemma pauliUnitary_diag_pauli (j : Fin 3) :
    (pauliUnitary j)ᴴ * pauli j * pauliUnitary j = pauliZ := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  fin_cases j <;> (ext r c; fin_cases r <;> fin_cases c <;>
    simp [pauliUnitary, pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    try ring_nf <;> simp [Complex.I_sq, hsq] <;> try norm_num)

/-- Eigenket `|s_j⟩` (`s = 0` for `+1`, `s = 1` for `-1`) of `pauli j`. -/
def pauliKet (j : Fin 3) (s : Fin 2) : Fin 2 → ℂ :=
  fun i => pauliUnitary j i s

lemma pauliKet_projector_sum (j : Fin 3) :
    ketBra (pauliKet j 0) (pauliKet j 0) + ketBra (pauliKet j 1) (pauliKet j 1) = 1 := by
  ext r c
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M r c) (pauliUnitary_mul_conjTranspose j)
  simpa [ketBra, pauliKet, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h

/-- Block-diagonal matrix `|0⟩⟨0| ⊗ A₀ + |1⟩⟨1| ⊗ A₁` on `Fin (2 * dB')`. -/
def blockDiag2 {dB' : ℕ} (A₀ A₁ : Matrix (Fin dB') (Fin dB') ℂ) :
    Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ :=
  kronMat (Matrix.of ![![1, 0], ![0, 0]]) A₀ + kronMat (Matrix.of ![![0, 0], ![0, 1]]) A₁

/-- Extract the `(s, s)` `dB' × dB'` block of a `2 dB' × 2 dB'` matrix `M`. -/
def diagBlock2 {dB' : ℕ} (s : Fin 2) (M : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) :
    Matrix (Fin dB') (Fin dB') ℂ :=
  Matrix.of fun r c => M (qubitIdx s r) (qubitIdx s c)

lemma pauliZ_dephase_eq_blockDiag2 {dB' : ℕ} (M : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) :
    ((1 / 2 : ℝ) : ℂ) • (M + kronMat pauliZ 1 * M * kronMat pauliZ 1) =
      blockDiag2 (diagBlock2 0 M) (diagBlock2 1 M) := by
  ext i j
  rcases qubitIdx_surj i with ⟨a, r, rfl⟩
  rcases qubitIdx_surj j with ⟨b, c, rfl⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_kronMat_one_apply,
    kronMat_one_mul_apply]
  simp only [blockDiag2, Matrix.add_apply, kronMat, diagBlock2, Matrix.of_apply,
    qubitIdx_div, qubitIdx_mod]
  fin_cases a <;> fin_cases b <;>
    simp [pauliZ, Fin.sum_univ_two] <;> ring

/-- The `s`-th Pauli-projected block `⟨s_j | W | s_j⟩ ∈ M_{dB'}(ℂ)`. -/
def pauliBlock {dB' : ℕ} (j : Fin 3) (s : Fin 2)
    (W : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) : Matrix (Fin dB') (Fin dB') ℂ :=
  diagBlock2 s (kronMat ((pauliUnitary j)ᴴ) 1 * W * kronMat (pauliUnitary j) 1)

private lemma dephase_conj_aux {dB' : ℕ} (U P W : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ)
    (hUr : U * Uᴴ = 1) (hP : P = U * kronMat pauliZ 1 * Uᴴ) :
    ((1 / 2 : ℝ) : ℂ) • (W + P * W * P) =
      U * blockDiag2 (diagBlock2 0 (Uᴴ * W * U)) (diagBlock2 1 (Uᴴ * W * U)) * Uᴴ := by
  rw [← pauliZ_dephase_eq_blockDiag2, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul]
  congr 1
  have hW : U * (Uᴴ * W * U) * Uᴴ = W := by
    calc U * (Uᴴ * W * U) * Uᴴ = (U * Uᴴ) * W * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = W := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
  have hW2 : U * (kronMat pauliZ 1 * (Uᴴ * W * U) * kronMat pauliZ 1) * Uᴴ = P * W * P := by
    rw [hP]; simp only [Matrix.mul_assoc]
  rw [hW, hW2]

lemma pauliDephase_eq_unitary_blockDiag2 {dB' : ℕ} (j : Fin 3)
    (W : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) :
    let Uj := kronMat (pauliUnitary j) (1 : Matrix (Fin dB') (Fin dB') ℂ)
    pauliDephase j W = Uj * blockDiag2 (pauliBlock j 0 W) (pauliBlock j 1 W) * Ujᴴ := by
  intro Uj
  have hUr : Uj * Ujᴴ = 1 := by
    rw [kronMat_conjTranspose, kronMat_mul, pauliUnitary_mul_conjTranspose,
      Matrix.conjTranspose_one, Matrix.mul_one, kronMat_one]
  have hUj_ct : Ujᴴ = kronMat ((pauliUnitary j)ᴴ) (1 : Matrix (Fin dB') (Fin dB') ℂ) := by
    simp [Uj, kronMat_conjTranspose]
  have hPZ : kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ) = Uj * kronMat pauliZ 1 * Ujᴴ := by
    have h := pauliUnitary_diag_pauli j
    have hp : pauli j = pauliUnitary j * pauliZ * (pauliUnitary j)ᴴ := by
      calc pauli j = 1 * pauli j * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (pauliUnitary j * (pauliUnitary j)ᴴ) * pauli j * (pauliUnitary j * (pauliUnitary j)ᴴ) := by
            rw [pauliUnitary_mul_conjTranspose]
        _ = pauliUnitary j * ((pauliUnitary j)ᴴ * pauli j * pauliUnitary j) * (pauliUnitary j)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = pauliUnitary j * pauliZ * (pauliUnitary j)ᴴ := by rw [h]
    rw [hp]
    simp only [Uj, kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, Matrix.mul_one]
  unfold pauliDephase pauliBlock
  rw [← hUj_ct]
  exact dephase_conj_aux Uj (kronMat (pauli j) 1) W hUr hPZ

lemma pauliBlock_sum_eq_partialTraceA {dB' : ℕ} (j : Fin 3)
    (W : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) :
    pauliBlock j 0 W + pauliBlock j 1 W = partialTraceA W := by
  ext r c
  simp only [Matrix.add_apply, pauliBlock, diagBlock2, Matrix.of_apply, partialTraceA]
  have hstep : ∀ s : Fin 2,
      (kronMat ((pauliUnitary j)ᴴ) (1 : Matrix (Fin dB') (Fin dB') ℂ) * W *
        kronMat (pauliUnitary j) (1 : Matrix (Fin dB') (Fin dB') ℂ)) (qubitIdx s r) (qubitIdx s c) =
      ∑ a : Fin 2, ∑ b : Fin 2, (pauliUnitary j)ᴴ s a * W (qubitIdx a r) (qubitIdx b c) * pauliUnitary j b s := by
    intro s
    rw [mul_kronMat_one_apply]
    simp_rw [kronMat_one_mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have h01 : ∑ s : Fin 2, (kronMat ((pauliUnitary j)ᴴ) (1 : Matrix (Fin dB') (Fin dB') ℂ) * W *
      kronMat (pauliUnitary j) (1 : Matrix (Fin dB') (Fin dB') ℂ)) (qubitIdx s r) (qubitIdx s c) =
      ∑ a : Fin 2, W (qubitIdx a r) (qubitIdx a c) := by
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single a]
    · have hU := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a a) (pauliUnitary_mul_conjTranspose j)
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hU
      have : ∑ s : Fin 2, (pauliUnitary j)ᴴ s a * W (qubitIdx a r) (qubitIdx a c) * pauliUnitary j a s =
          W (qubitIdx a r) (qubitIdx a c) * ∑ s : Fin 2, pauliUnitary j a s * (pauliUnitary j)ᴴ s a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, hU, mul_one]
    · intro b _ hba
      have hU := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M b a) (pauliUnitary_mul_conjTranspose j)
      simp only [Matrix.mul_apply, Matrix.one_apply_ne hba] at hU
      have : ∑ s : Fin 2, (pauliUnitary j)ᴴ s a * W (qubitIdx a r) (qubitIdx b c) * pauliUnitary j b s =
          W (qubitIdx a r) (qubitIdx b c) * ∑ s : Fin 2, pauliUnitary j b s * (pauliUnitary j)ᴴ s a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, hU, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simpa [Fin.sum_univ_two, qubitIdx] using h01

lemma blockDiag2_posSemidef {dB' : ℕ} {A₀ A₁ : Matrix (Fin dB') (Fin dB') ℂ}
    (h₀ : A₀.PosSemidef) (h₁ : A₁.PosSemidef) :
    (blockDiag2 A₀ A₁).PosSemidef := by
  have hE0 : (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]).PosSemidef := by
    have heq : Matrix.of ![![(1 : ℂ), 0], ![0, 0]] = ketBra ![1, 0] ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ketBra]
    rw [heq]; exact ketBra_posSemidef _
  have hE1 : (Matrix.of ![![(0 : ℂ), 0], ![0, 1]]).PosSemidef := by
    have heq : Matrix.of ![![(0 : ℂ), 0], ![0, 1]] = ketBra ![0, 1] ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ketBra]
    rw [heq]; exact ketBra_posSemidef _
  exact (kronMat_posSemidef hE0 h₀).add (kronMat_posSemidef hE1 h₁)

lemma diagBlock2_posSemidef {dB' : ℕ} {M : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ}
    (hM : M.PosSemidef) (s : Fin 2) : (diagBlock2 s M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian]; ext r c
    have hH := congrArg (fun K : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ =>
      K (qubitIdx s r) (qubitIdx s c)) hM.isHermitian.eq
    simpa [diagBlock2, Matrix.conjTranspose_apply] using hH
  · let v : Fin (2 * dB') → ℂ := fun idx =>
      have hdB' : 0 < dB' := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ idx.2
      if idx.1 / dB' = s.1 then x ⟨idx.1 % dB', Nat.mod_lt _ hdB'⟩ else 0
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
    convert hv using 1
    by_cases hd0 : dB' = 0
    · subst hd0; simp [dotProduct]
    simp only [dotProduct, Matrix.mulVec, diagBlock2, Matrix.of_apply, Pi.star_apply]
    symm
    rw [← Equiv.sum_comp (qubitEquiv dB'), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hvr : v (qubitEquiv dB' (s, r)) = x r := by simp [v, qubitEquiv, qubitIdx_div, qubitIdx_mod]
      rw [hvr]; congr 1
      rw [← Equiv.sum_comp (qubitEquiv dB'), Fintype.sum_prod_type, Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun c _ => ?_
        have hvc : v (qubitEquiv dB' (s, c)) = x c := by simp [v, qubitEquiv, qubitIdx_div, qubitIdx_mod]
        rw [hvc]; rfl
      · intro a _ has
        refine Finset.sum_eq_zero fun c _ => ?_
        have hva : v (qubitEquiv dB' (a, c)) = 0 := by
          simp [v, qubitEquiv, qubitIdx_div]; intro h; exact absurd (Fin.ext h) has
        rw [hva, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ has
      refine Finset.sum_eq_zero fun r _ => ?_
      have hva : v (qubitEquiv dB' (a, r)) = 0 := by
        simp [v, qubitEquiv, qubitIdx_div]; intro h; exact absurd (Fin.ext h) has
      rw [hva, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliDephase_posDef {dB' : ℕ} {Z : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ}
    (hZ : Z.PosDef) (j : Fin 3) : (pauliDephase j Z).PosDef := by
  unfold pauliDephase
  have hU_r : kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ) *
      (kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ))ᴴ = 1 := by
    rw [kronMat_conjTranspose, Matrix.conjTranspose_one, (pauli_isHermitian j).eq,
      kronMat_mul, pauli_sq, Matrix.mul_one, kronMat_one]
  have h2 : (kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ) * Z *
      kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ)).PosDef := by
    have hH : (kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ))ᴴ =
        kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ) := by
      rw [kronMat_conjTranspose, (pauli_isHermitian j).eq, Matrix.conjTranspose_one]
    have h2' := posDef_conj_unitary hZ (kronMat (pauli j) 1) hU_r
    rwa [hH] at h2'
  exact posDef_smul_real (hZ.add h2) (by norm_num)

lemma pauliDephase_trace {dB' : ℕ} (j : Fin 3)
    (W : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) :
    (pauliDephase j W).trace = W.trace := by
  unfold pauliDephase
  have hsq : kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ) *
      kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ) = 1 := by
    rw [kronMat_mul, pauli_sq, Matrix.mul_one, kronMat_one]
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_cycle, hsq, Matrix.one_mul,
    smul_eq_mul]
  norm_num; ring

lemma pauliDephase_sub {dB' : ℕ} (j : Fin 3)
    (A B : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) :
    pauliDephase j (A - B) = pauliDephase j A - pauliDephase j B := by
  unfold pauliDephase
  rw [Matrix.mul_sub, Matrix.sub_mul, ← smul_sub]
  congr 1; abel

lemma pauliDephase_add_smul {dB' : ℕ} (j : Fin 3)
    (A B : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) (t : ℂ) :
    pauliDephase j (A + t • B) = pauliDephase j A + t • pauliDephase j B := by
  ext i k
  simp only [pauliDephase, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Two-sided sandwich**: if `Tr_A(Z) = τ` and `Z ≥ λ (I_2 ⊗ τ)`, then
`P_j Z ≤ (1 - λ) (I_2 ⊗ τ)` for each `j ∈ {0, 1, 2}`. -/
lemma pauliDephase_le_one_sub_lam {dB' : ℕ}
    {Z : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ} {τ : Matrix (Fin dB') (Fin dB') ℂ}
    {lam : ℝ} (hZ_ge : (Z - (lam : ℂ) • kronMat 1 τ).PosSemidef)
    (htrA : partialTraceA Z = τ) (j : Fin 3) :
    (((1 - lam : ℝ) : ℂ) • kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ - pauliDephase j Z).PosSemidef := by
  let Uj := kronMat (pauliUnitary j) (1 : Matrix (Fin dB') (Fin dB') ℂ)
  have hT_conj : Ujᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ * Uj = kronMat 1 τ := by
    simp only [Uj, kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul,
      Matrix.mul_one, Matrix.one_mul, pauliUnitary_conjTranspose_mul]
  have hZ'_ge : (Ujᴴ * Z * Uj - (lam : ℂ) • kronMat 1 τ).PosSemidef := by
    have h1 : Ujᴴ * (Z - (lam : ℂ) • kronMat 1 τ) * Uj = Ujᴴ * Z * Uj - (lam : ℂ) • kronMat 1 τ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hT_conj]
    rw [← h1]
    exact hZ_ge.conjTranspose_mul_mul_same Uj
  have hblock_ge : ∀ s : Fin 2, (pauliBlock j s Z - (lam : ℂ) • τ).PosSemidef := by
    intro s
    have hdiag := diagBlock2_posSemidef hZ'_ge s
    have heq : diagBlock2 s (Ujᴴ * Z * Uj - (lam : ℂ) • kronMat 1 τ) = pauliBlock j s Z - (lam : ℂ) • τ := by
      have hUj_ct : Ujᴴ = kronMat ((pauliUnitary j)ᴴ) (1 : Matrix (Fin dB') (Fin dB') ℂ) := by
        simp [Uj, kronMat_conjTranspose]
      rw [hUj_ct]
      ext r c
      simp only [diagBlock2, pauliBlock, Uj, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
        kronMat, Matrix.one_apply, qubitIdx_div, qubitIdx_mod, ↓reduceIte, one_mul]
    rwa [heq] at hdiag
  have hsum : pauliBlock j 0 Z + pauliBlock j 1 Z = τ := by
    rw [pauliBlock_sum_eq_partialTraceA, htrA]
  have h0_le : (((1 - lam : ℝ) : ℂ) • τ - pauliBlock j 0 Z).PosSemidef := by
    have heq : ((1 - lam : ℝ) : ℂ) • τ - pauliBlock j 0 Z = pauliBlock j 1 Z - (lam : ℂ) • τ := by
      rw [← hsum, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
    rw [heq]; exact hblock_ge 1
  have h1_le : (((1 - lam : ℝ) : ℂ) • τ - pauliBlock j 1 Z).PosSemidef := by
    have heq : ((1 - lam : ℝ) : ℂ) • τ - pauliBlock j 1 Z = pauliBlock j 0 Z - (lam : ℂ) • τ := by
      rw [← hsum, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
    rw [heq]; exact hblock_ge 0
  have hT_block : kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ = blockDiag2 τ τ := by
    unfold blockDiag2
    rw [← kronMat_add_left]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  have hT_conj2 : kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ = Uj * blockDiag2 τ τ * Ujᴴ := by
    rw [← hT_block]
    simp only [Uj, kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul,
      Matrix.mul_one, Matrix.one_mul, pauliUnitary_mul_conjTranspose]
  have hdiff : ((1 - lam : ℝ) : ℂ) • kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ - pauliDephase j Z =
      Uj * blockDiag2 (((1 - lam : ℝ) : ℂ) • τ - pauliBlock j 0 Z)
        (((1 - lam : ℝ) : ℂ) • τ - pauliBlock j 1 Z) * Ujᴴ := by
    rw [pauliDephase_eq_unitary_blockDiag2, hT_conj2, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    apply congrArg (· * Ujᴴ); apply congrArg (Uj * ·)
    unfold blockDiag2
    rw [smul_add, kronMat_sub_right, kronMat_sub_right, kronMat_smul_right, kronMat_smul_right]
    abel
  rw [hdiff]
  exact (blockDiag2_posSemidef h0_le h1_le).mul_mul_conjTranspose_same Uj

/-! ### Pauli Orthogonality under `resolventFormR (I_2 ⊗ τ) R` -/

lemma kronMat_one_posDef {dB' : ℕ} {τ : Matrix (Fin dB') (Fin dB') ℂ} (hτ : τ.PosDef) :
    (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ).PosDef := by
  let U := eigenUnitary hτ.isHermitian
  have hUr : (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) U) * (kronMat 1 U)ᴴ = 1 := by
    rw [kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, Matrix.mul_one,
      eigenUnitary_mul_conjTranspose, kronMat_one]
  have hdiag : kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ =
      kronMat 1 U * Matrix.diagonal (fun idx : Fin (2 * dB') =>
        let hdB' : 0 < dB' := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ idx.2
        (hτ.isHermitian.eigenvalues ⟨idx.1 % dB', Nat.mod_lt _ hdB'⟩ : ℂ)) * (kronMat 1 U)ᴴ := by
    conv_lhs => rw [eigenUnitary_spectral hτ.isHermitian]
    calc kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (U * Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) * Uᴴ)
        = kronMat 1 U * kronMat 1 (Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ))) * (kronMat 1 U)ᴴ := by
          simp only [kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, Matrix.mul_one]
      _ = _ := by
          apply congrArg (· * (kronMat 1 U)ᴴ); apply congrArg (kronMat 1 U * ·)
          ext i k; by_cases hik : i = k
          · subst hik; simp [kronMat]
          · have hdB' : 0 < dB' := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ i.2
            have hne : (i.1 / dB' ≠ k.1 / dB') ∨ (i.1 % dB' ≠ k.1 % dB') := by
              by_contra h; push Not at h; apply hik; ext
              rw [← Nat.div_add_mod i.1 dB', ← Nat.div_add_mod k.1 dB', h.1, h.2]
            simp only [kronMat, Matrix.of_apply, Matrix.diagonal_apply_ne _ hik]
            rcases hne with h1 | h2
            · have hneA : (⟨i.1 / dB', Nat.div_lt_of_lt_mul (by have := i.2; linarith)⟩ : Fin 2) ≠
                  ⟨k.1 / dB', Nat.div_lt_of_lt_mul (by have := k.2; linarith)⟩ := fun he => h1 (congrArg Fin.val he)
              rw [Matrix.one_apply_ne hneA, zero_mul]
            · have hneB : (⟨i.1 % dB', Nat.mod_lt _ hdB'⟩ : Fin dB') ≠ ⟨k.1 % dB', Nat.mod_lt _ hdB'⟩ :=
                fun he => h2 (congrArg Fin.val he)
              rw [Matrix.diagonal_apply_ne _ hneB, mul_zero]
  rw [hdiag]
  have hD : (Matrix.diagonal (fun idx : Fin (2 * dB') =>
      let hdB' : 0 < dB' := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ idx.2
      (hτ.isHermitian.eigenvalues ⟨idx.1 % dB', Nat.mod_lt _ hdB'⟩ : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro idx
    exact Complex.zero_lt_real.mpr (hτ.eigenvalues_pos _)
  exact posDef_conj_unitary hD _ hUr

lemma kronMat_one_add_inv {dB' : ℕ} {τ : Matrix (Fin dB') (Fin dB') ℂ}
    (hτ : τ.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ + (u : ℂ) • 1)⁻¹ =
      kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (τ + (u : ℂ) • 1)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have h1 : (u : ℂ) • (1 : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) =
      kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) ((u : ℂ) • (1 : Matrix (Fin dB') (Fin dB') ℂ)) := by
    rw [kronMat_smul_right, kronMat_one]
  rw [h1, ← kronMat_add_right, kronMat_mul, Matrix.mul_one,
    posDef_mul_inv (posDef_add_smul_one hτ hu), kronMat_one]

/-- Pauli component `X_j = (1/2) Tr_A((σ_j ⊗ I) X)` of a `2 dB' × 2 dB'` matrix `X`. -/
def pauliComponent {dB' : ℕ} (j : Fin 3) (X : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) :
    Matrix (Fin dB') (Fin dB') ℂ :=
  ((1 / 2 : ℝ) : ℂ) • partialTraceA (kronMat (pauli j) 1 * X)

lemma pauliDephase_eq_kron_component {dB' : ℕ}
    {X : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ} (htrA : partialTraceA X = 0) (j : Fin 3) :
    pauliDephase j X = kronMat (pauli j) (pauliComponent j X) := by
  ext i k
  rcases qubitIdx_surj i with ⟨a, r, rfl⟩
  rcases qubitIdx_surj k with ⟨b, c, rfl⟩
  have htr_rc : X (qubitIdx 0 r) (qubitIdx 0 c) + X (qubitIdx 1 r) (qubitIdx 1 c) = 0 := by
    have h := congrArg (fun M : Matrix (Fin dB') (Fin dB') ℂ => M r c) htrA
    simpa [partialTraceA, Fin.sum_univ_two, qubitIdx] using h
  simp only [pauliDephase, pauliComponent, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    mul_kronMat_one_apply, kronMat_one_mul_apply]
  simp only [kronMat, partialTraceA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    qubitIdx_div, qubitIdx_mod]
  have htr_comp : ∑ s : Fin 2, (kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ) * X) (qubitIdx s r) (qubitIdx s c) =
      ∑ s : Fin 2, ∑ s' : Fin 2, pauli j s s' * X (qubitIdx s' r) (qubitIdx s c) :=
    Finset.sum_congr rfl fun s _ => kronMat_one_mul_apply (pauli j) X s r (qubitIdx s c)
  have htr_comp' : ∑ s : Fin 2,
      (Matrix.of (fun i k : Fin (2 * dB') =>
        pauli j ⟨i.1 / dB', Nat.div_lt_of_lt_mul (by have := i.2; linarith)⟩
          ⟨k.1 / dB', Nat.div_lt_of_lt_mul (by have := k.2; linarith)⟩ *
        (1 : Matrix (Fin dB') (Fin dB') ℂ) ⟨i.1 % dB', Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ i.2)⟩
          ⟨k.1 % dB', Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ i.2)⟩) * X)
        (qubitIdx s r) (qubitIdx s c) =
      ∑ s : Fin 2, ∑ s' : Fin 2, pauli j s s' * X (qubitIdx s' r) (qubitIdx s c) := htr_comp
  simp only [show ∀ s : Fin 2, (⟨s.1 * dB' + r.1, _⟩ : Fin (2 * dB')) = qubitIdx s r from fun _ => rfl,
    show ∀ s : Fin 2, (⟨s.1 * dB' + c.1, _⟩ : Fin (2 * dB')) = qubitIdx s c from fun _ => rfl,
    htr_comp']
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Fin.sum_univ_two] <;>
    (try ring_nf; simp only [Complex.I_sq]) <;>
    first | linear_combination htr_rc | linear_combination -htr_rc | linear_combination (1 / 2 : ℂ) * htr_rc | linear_combination -(1 / 2 : ℂ) * htr_rc | ring

lemma sum_pauliDephase_eq_self {dB' : ℕ}
    {X : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ} (htrA : partialTraceA X = 0) :
    ∑ j : Fin 3, pauliDephase j X = X := by
  ext i k
  rcases qubitIdx_surj i with ⟨a, r, rfl⟩
  rcases qubitIdx_surj k with ⟨b, c, rfl⟩
  have htr_rc : X (qubitIdx 0 r) (qubitIdx 0 c) + X (qubitIdx 1 r) (qubitIdx 1 c) = 0 := by
    have h := congrArg (fun M : Matrix (Fin dB') (Fin dB') ℂ => M r c) htrA
    simpa [partialTraceA, Fin.sum_univ_two, qubitIdx] using h
  simp_rw [pauliDephase_eq_kron_component htrA]
  simp only [Matrix.sum_apply, Fin.sum_univ_three, pauliComponent]
  have hleft : ∀ (j : Fin 3) (s : Fin 2),
      (kronMat (pauli j) (1 : Matrix (Fin dB') (Fin dB') ℂ) * X) (qubitIdx s r) (qubitIdx s c) =
        ∑ s' : Fin 2, pauli j s s' * X (qubitIdx s' r) (qubitIdx s c) := fun j s =>
    kronMat_one_mul_apply (pauli j) X s r (qubitIdx s c)
  simp only [kronMat, partialTraceA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    qubitIdx_div, qubitIdx_mod]
  simp only [show ∀ s : Fin 2, (⟨s.1 * dB' + r.1, _⟩ : Fin (2 * dB')) = qubitIdx s r from fun _ => rfl,
    show ∀ s : Fin 2, (⟨s.1 * dB' + c.1, _⟩ : Fin (2 * dB')) = qubitIdx s c from fun _ => rfl]
  have hleft' : ∀ (j : Fin 3) (s : Fin 2),
      (Matrix.of (fun i k : Fin (2 * dB') =>
        pauli j ⟨i.1 / dB', Nat.div_lt_of_lt_mul (by have := i.2; linarith)⟩
          ⟨k.1 / dB', Nat.div_lt_of_lt_mul (by have := k.2; linarith)⟩ *
        (1 : Matrix (Fin dB') (Fin dB') ℂ) ⟨i.1 % dB', Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ i.2)⟩
          ⟨k.1 % dB', Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ i.2)⟩) * X)
        (qubitIdx s r) (qubitIdx s c) =
      ∑ s' : Fin 2, pauli j s s' * X (qubitIdx s' r) (qubitIdx s c) := hleft
  simp only [hleft']
  fin_cases a <;> fin_cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Fin.sum_univ_two] <;>
    (try ring_nf; simp only [Complex.I_sq]; ring) <;>
    first | linear_combination htr_rc | linear_combination -htr_rc | linear_combination (1 / 2 : ℂ) * htr_rc | linear_combination -(1 / 2 : ℂ) * htr_rc | ring

/-- **Pauli orthogonality under `resolventFormR (I_2 ⊗ τ) R`**:
for `X` with `Tr_A(X) = 0` and `τ > 0`, `Q_R(I_2 ⊗ τ, X) = ∑_{j=1}^3 Q_R(I_2 ⊗ τ, P_j X)`. -/
lemma resolventFormR_pauli_orth {dB' : ℕ} {τ : Matrix (Fin dB') (Fin dB') ℂ}
    (hτ : τ.PosDef) {X : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ}
    (htrA : partialTraceA X = 0) {R : ℝ} (hR : 0 ≤ R) :
    resolventFormR (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ) R X =
      ∑ j : Fin 3, resolventFormR (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ) R (pauliDephase j X) := by
  unfold resolventFormR
  have hpt : ∀ u ∈ Set.uIcc (0 : ℝ) R,
      (X * (kronMat 1 τ + (u : ℂ) • 1)⁻¹ * X * (kronMat 1 τ + (u : ℂ) • 1)⁻¹).trace.re =
      ∑ j : Fin 3, (pauliDephase j X * (kronMat 1 τ + (u : ℂ) • 1)⁻¹ *
        pauliDephase j X * (kronMat 1 τ + (u : ℂ) • 1)⁻¹).trace.re := by
    intro u hu
    rw [Set.uIcc_of_le hR] at hu
    rw [kronMat_one_add_inv hτ hu.1]
    generalize (τ + (u : ℂ) • 1)⁻¹ = Ru
    have hX : X = ∑ j : Fin 3, kronMat (pauli j) (pauliComponent j X) := by
      conv_lhs => rw [← sum_pauliDephase_eq_self htrA]
      simp_rw [pauliDephase_eq_kron_component htrA]
    have htr : (X * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru * X * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru).trace =
        ∑ j : Fin 3, (pauliDephase j X * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru *
          pauliDephase j X * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru).trace := by
      have hterm : ∀ j k : Fin 3,
          (kronMat (pauli j) (pauliComponent j X) * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru *
            kronMat (pauli k) (pauliComponent k X) * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru).trace =
          (pauli j * pauli k).trace * (pauliComponent j X * Ru * pauliComponent k X * Ru).trace := by
        intro j k
        rw [kronMat_mul, kronMat_mul, kronMat_mul, Matrix.mul_one, Matrix.mul_one, kronMat_trace]
      conv_lhs => rw [hX]
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [pauliDephase_eq_kron_component htrA j]
      · intro k _ hkj
        rw [hterm k j, pauli_mul_trace k j, ite_eq_right_iff.mpr (fun h => absurd h hkj), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc (X * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru * X * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru).trace.re
        = (∑ j : Fin 3, (pauliDephase j X * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru *
            pauliDephase j X * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Ru).trace).re := congrArg Complex.re htr
      _ = _ := by simp [Fin.sum_univ_three]
  rw [intervalIntegral.integral_congr hpt]
  have hT := kronMat_one_posDef hτ
  have hcont : ∀ j : Fin 3, IntervalIntegrable (fun u : ℝ =>
      (pauliDephase j X * (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ + (u : ℂ) • 1)⁻¹ *
        pauliDephase j X * (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ + (u : ℂ) • 1)⁻¹).trace.re) volume 0 R := by
    intro j
    have hRcont := continuousOn_resolvent_u hT R hR
    have hmul : ContinuousOn (fun u : ℝ =>
        pauliDephase j X * (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ + (u : ℂ) • 1)⁻¹ *
          pauliDephase j X * (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ + (u : ℂ) • 1)⁻¹) (Set.Icc 0 R) :=
      (((continuousOn_const (c := pauliDephase j X)).mul hRcont).mul (continuousOn_const (c := pauliDephase j X))).mul hRcont
    have htr : ContinuousOn (fun u : ℝ =>
        (pauliDephase j X * (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ + (u : ℂ) • 1)⁻¹ *
          pauliDephase j X * (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ + (u : ℂ) • 1)⁻¹).trace.re) (Set.Icc 0 R) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      simp only [Matrix.trace, Matrix.diag]
      have hsum : ∀ s : Finset (Fin (2 * dB')), ContinuousOn (fun u : ℝ => ∑ i ∈ s,
          (pauliDephase j X * (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ + (u : ℂ) • 1)⁻¹ *
            pauliDephase j X * (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ + (u : ℂ) • 1)⁻¹) i i) (Set.Icc 0 R) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((continuous_apply a).comp_continuousOn ((continuous_apply a).comp_continuousOn hmul)).add ih
      exact hsum Finset.univ
    exact htr.intervalIntegrable_of_Icc hR
  simp only [Fin.sum_univ_three]
  rw [intervalIntegral.integral_add ((hcont 0).add (hcont 1)) (hcont 2),
    intervalIntegral.integral_add (hcont 0) (hcont 1)]

/-! ### First Inequality of Lemma 2 on Strictly Positive Definite States -/

set_option maxHeartbeats 400000 in
lemma relEntropyPosDef_pauli_resolvent_le {dB' : ℕ}
    {ω σ : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ} {τ : Matrix (Fin dB') (Fin dB') ℂ}
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hω : ω.PosDef) (hσ : σ.PosDef) (hτ : τ.PosDef)
    (hω_tr : ω.trace = 1) (hσ_tr : σ.trace = 1)
    (hω_trA : partialTraceA ω = τ) (hσ_trA : partialTraceA σ = τ)
    (hω_ge : (ω - (lam : ℂ) • kronMat 1 τ).PosSemidef)
    (hσ_ge : (σ - (lam : ℂ) • kronMat 1 τ).PosSemidef) :
    relEntropyPosDef hω hσ ≤
      ((1 - lam) / lam) * ∑ j : Fin 3, relEntropyPosDef (pauliDephase_posDef hω j) (pauliDephase_posDef hσ j) := by
  let T := kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τ
  have hT_pd : T.PosDef := kronMat_one_posDef hτ
  let X := ω - σ
  have hX_H : X.IsHermitian := hω.isHermitian.sub hσ.isHermitian
  have hX_trA : partialTraceA X = 0 := by
    ext r c; simp only [X, partialTraceA, Matrix.of_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    have h1 := congrArg (fun M : Matrix (Fin dB') (Fin dB') ℂ => M r c) hω_trA
    have h2 := congrArg (fun M : Matrix (Fin dB') (Fin dB') ℂ => M r c) hσ_trA
    simp only [partialTraceA, Matrix.of_apply] at h1 h2
    rw [h1, h2, sub_self, Matrix.zero_apply]
  have hPX_H : ∀ j : Fin 3, (pauliDephase j X).IsHermitian := fun j => by
    unfold pauliDephase
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      kronMat_conjTranspose, (pauli_isHermitian j).eq, Matrix.conjTranspose_one, hX_H.eq,
      Matrix.mul_assoc]
  have h1lam : 0 < 1 - lam := by linarith
  have hL : Tendsto (fun R : ℝ =>
      ∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (σ + (t : ℂ) • X) (lam * R) X)
      atTop (nhds (Real.log 2 * relEntropyPosDef hω hσ)) :=
    (tendsto_integral_resolventFormR hω hσ hω_tr hσ_tr).comp (tendsto_id.const_mul_atTop hlam0)
  have hR_each : ∀ j : Fin 3, Tendsto (fun R : ℝ =>
      ∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
        ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ))
      atTop (nhds (Real.log 2 * relEntropyPosDef (pauliDephase_posDef hω j) (pauliDephase_posDef hσ j))) := fun j =>
    (tendsto_integral_resolventFormR (pauliDephase_posDef hω j) (pauliDephase_posDef hσ j)
      (by rw [pauliDephase_trace, hω_tr]) (by rw [pauliDephase_trace, hσ_tr])).comp
      (tendsto_id.const_mul_atTop h1lam)
  have hR : Tendsto (fun R : ℝ => ((1 - lam) / lam) * ∑ j : Fin 3,
      ∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
        ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ))
      atTop (nhds (((1 - lam) / lam) * ∑ j : Fin 3,
        Real.log 2 * relEntropyPosDef (pauliDephase_posDef hω j) (pauliDephase_posDef hσ j))) := by
    have hsum : Tendsto (fun R : ℝ => ∑ j : Fin 3,
        ∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
          ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ))
        atTop (nhds (∑ j : Fin 3, Real.log 2 * relEntropyPosDef (pauliDephase_posDef hω j) (pauliDephase_posDef hσ j))) := by
      simp only [Fin.sum_univ_three]
      exact ((hR_each 0).add (hR_each 1)).add (hR_each 2)
    exact hsum.const_mul ((1 - lam) / lam)
  have hle_lim : Real.log 2 * relEntropyPosDef hω hσ ≤
      ((1 - lam) / lam) * ∑ j : Fin 3, Real.log 2 * relEntropyPosDef (pauliDephase_posDef hω j) (pauliDephase_posDef hσ j) := by
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR0
    have hpt_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * resolventFormR (σ + (t : ℂ) • X) (lam * R) X ≤
        ((1 - lam) / lam) * ∑ j : Fin 3,
          (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
            ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ) := by
      intro t ht
      have hZt_pd := posDef_segment hσ hω ht.1 ht.2
      have hZt_ge : ((σ + (t : ℂ) • X) - (lam : ℂ) • T).PosSemidef := by
        have heq : (σ + (t : ℂ) • X) - (lam : ℂ) • T =
            ((1 - t : ℝ) : ℂ) • (σ - (lam : ℂ) • T) + (t : ℂ) • (ω - (lam : ℂ) • T) := by
          simp only [X, Complex.ofReal_sub, Complex.ofReal_one, smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        exact (hσ_ge.smul (Complex.zero_le_real.mpr (by linarith [ht.2]))).add
          (hω_ge.smul (Complex.zero_le_real.mpr ht.1))
      have hZt_trA : partialTraceA (σ + (t : ℂ) • X) = τ := by
        ext r c
        have h1 := congrArg (fun M : Matrix (Fin dB') (Fin dB') ℂ => M r c) hσ_trA
        have h2 := congrArg (fun M : Matrix (Fin dB') (Fin dB') ℂ => M r c) hX_trA
        simp only [partialTraceA, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.zero_apply] at h1 h2 ⊢
        rw [h1, h2, mul_zero, add_zero]
      have h1 : resolventFormR (σ + (t : ℂ) • X) (lam * R) X ≤
          resolventFormR ((lam : ℂ) • T) (lam * R) X :=
        resolventFormR_anti (posDef_smul_real hT_pd hlam0) hZt_pd hX_H hZt_ge (mul_nonneg (le_of_lt hlam0) hR0)
      have h2 : resolventFormR ((lam : ℂ) • T) (lam * R) X = lam⁻¹ * resolventFormR T R X :=
        resolventFormR_smul hT_pd hlam0 hR0
      have h3 : resolventFormR T R X = ∑ j : Fin 3, resolventFormR T R (pauliDephase j X) :=
        resolventFormR_pauli_orth hτ hX_trA hR0
      have h4 : ∀ j : Fin 3, resolventFormR T R (pauliDephase j X) =
          (1 - lam) * resolventFormR (((1 - lam : ℝ) : ℂ) • T) ((1 - lam) * R) (pauliDephase j X) := by
        intro j
        rw [resolventFormR_smul hT_pd h1lam hR0, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1lam), one_mul]
      have h5 : ∀ j : Fin 3,
          resolventFormR (((1 - lam : ℝ) : ℂ) • T) ((1 - lam) * R) (pauliDephase j X) ≤
          resolventFormR (pauliDephase j (σ + (t : ℂ) • X)) ((1 - lam) * R) (pauliDephase j X) := by
        intro j
        exact resolventFormR_anti (pauliDephase_posDef hZt_pd j) (posDef_smul_real hT_pd h1lam)
          (hPX_H j) (pauliDephase_le_one_sub_lam hZt_ge hZt_trA j) (mul_nonneg (le_of_lt h1lam) hR0)
      have hQ_le : resolventFormR (σ + (t : ℂ) • X) (lam * R) X ≤
          ((1 - lam) / lam) * ∑ j : Fin 3,
            resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
              ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ) := by
        calc resolventFormR (σ + (t : ℂ) • X) (lam * R) X
            ≤ resolventFormR ((lam : ℂ) • T) (lam * R) X := h1
          _ = lam⁻¹ * ∑ j : Fin 3, resolventFormR T R (pauliDephase j X) := by rw [h2, h3]
          _ = ((1 - lam) / lam) * ∑ j : Fin 3,
                resolventFormR (((1 - lam : ℝ) : ℂ) • T) ((1 - lam) * R) (pauliDephase j X) := by
              simp_rw [h4, ← Finset.mul_sum]; ring
          _ ≤ ((1 - lam) / lam) * ∑ j : Fin 3,
                resolventFormR (pauliDephase j (σ + (t : ℂ) • X)) ((1 - lam) * R) (pauliDephase j X) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h5 j) (div_nonneg (le_of_lt h1lam) (le_of_lt hlam0))
          _ = _ := by
              apply congrArg (((1 - lam) / lam) * ·)
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [pauliDephase_add_smul, pauliDephase_sub]
      calc (1 - t) * resolventFormR (σ + (t : ℂ) • X) (lam * R) X
          ≤ (1 - t) * (((1 - lam) / lam) * ∑ j : Fin 3,
              resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
                ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ)) :=
            mul_le_mul_of_nonneg_left hQ_le (by linarith [ht.2])
        _ = ((1 - lam) / lam) * ∑ j : Fin 3,
              (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
                ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hcont_seg : ∀ {A B : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ} {R' : ℝ},
        A.PosDef → B.PosDef → 0 ≤ R' →
        IntervalIntegrable (fun t : ℝ => (1 - t) * resolventFormR (A + (t : ℂ) • (B - A)) R' (B - A)) volume 0 1 := by
      intro A B R' hA hB hR'
      have hcont2 : ContinuousOn (fun p : ℝ × ℝ =>
          (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • (1 : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ))⁻¹)
          (Set.Icc 0 1 ×ˢ Set.Icc 0 R') := by
        have hcont_mat : Continuous (fun p : ℝ × ℝ =>
            A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • (1 : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ)) := by
          refine continuous_pi fun i => continuous_pi fun j => ?_
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
        have hinv_eq : ∀ p : ℝ × ℝ, (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1)⁻¹ =
            ((A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1).det)⁻¹ •
              (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1).adjugate := fun p => by
          rw [Matrix.inv_def, Ring.inverse_eq_inv']
        simp_rw [hinv_eq]
        have hdet_ne : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) R',
            (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1).det ≠ 0 := by
          intro p hp
          have hpd := posDef_add_smul_one (posDef_segment hA hB hp.1.1 hp.1.2) hp.2.1
          rw [hpd.isHermitian.det_eq_prod_eigenvalues]
          exact Finset.prod_ne_zero_iff.mpr fun i _ =>
            Complex.ofReal_ne_zero.mpr (ne_of_gt (hpd.eigenvalues_pos i))
        exact (hcont_mat.matrix_det.continuousOn.inv₀ hdet_ne).smul hcont_mat.matrix_adjugate.continuousOn
      let F : ℝ × ℝ → ℝ := fun p =>
        (1 - p.1) * ((B - A) * (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1)⁻¹ * (B - A) *
          (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1)⁻¹).trace.re
      have hFcont : ContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc 0 R') := by
        refine (continuous_const.sub continuous_fst).continuousOn.mul ?_
        have hmul : ContinuousOn (fun p : ℝ × ℝ =>
            (B - A) * (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1)⁻¹ * (B - A) *
            (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1)⁻¹) (Set.Icc 0 1 ×ˢ Set.Icc 0 R') :=
          (((continuousOn_const (c := B - A)).mul hcont2).mul (continuousOn_const (c := B - A))).mul hcont2
        refine Complex.continuous_re.comp_continuousOn ?_
        simp only [Matrix.trace, Matrix.diag]
        have hsum : ∀ s : Finset (Fin (2 * dB')), ContinuousOn (fun p : ℝ × ℝ => ∑ i ∈ s,
            ((B - A) * (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1)⁻¹ * (B - A) *
              (A + (p.1 : ℂ) • (B - A) + (p.2 : ℂ) • 1)⁻¹) i i) (Set.Icc 0 1 ×ˢ Set.Icc 0 R') := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact ((continuous_apply a).comp_continuousOn ((continuous_apply a).comp_continuousOn hmul)).add ih
        exact hsum Finset.univ
      have hFint : Integrable F ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 R'))) := by
        have h := (hFcont.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        rwa [Measure.prod_restrict]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hFint.integral_prod_left.congr (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [F]
      rw [← intervalIntegral.integral_of_le hR']
      unfold resolventFormR
      rw [← intervalIntegral.integral_const_mul]
    have hL_int := hcont_seg hσ hω (mul_nonneg (le_of_lt hlam0) hR0)
    have hR_int_each : ∀ j : Fin 3, IntervalIntegrable (fun t : ℝ =>
        (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
          ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ)) volume 0 1 := fun j =>
      hcont_seg (pauliDephase_posDef hσ j) (pauliDephase_posDef hω j) (mul_nonneg (le_of_lt h1lam) hR0)
    have hR_int : IntervalIntegrable (fun t : ℝ => ((1 - lam) / lam) * ∑ j : Fin 3,
        (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
          ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ)) volume 0 1 := by
      have hsum := IntervalIntegrable.sum Finset.univ fun j _ => hR_int_each j
      have hsum' : IntervalIntegrable (fun t : ℝ => ∑ j : Fin 3,
          (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
            ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ)) volume 0 1 := by
        convert hsum using 1; ext t; simp
      exact hsum'.const_mul _
    calc (∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (σ + (t : ℂ) • X) (lam * R) X)
        ≤ ∫ t in (0 : ℝ)..1, ((1 - lam) / lam) * ∑ j : Fin 3,
            (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
              ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ) :=
          intervalIntegral.integral_mono_on zero_le_one hL_int hR_int hpt_t
      _ = ((1 - lam) / lam) * ∑ j : Fin 3,
            ∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (pauliDephase j σ + (t : ℂ) • (pauliDephase j ω - pauliDephase j σ))
              ((1 - lam) * R) (pauliDephase j ω - pauliDephase j σ) := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          simp only [Fin.sum_univ_three]
          rw [intervalIntegral.integral_add ((hR_int_each 0).add (hR_int_each 1)) (hR_int_each 2),
            intervalIntegral.integral_add (hR_int_each 0) (hR_int_each 1)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Finset.mul_sum] at hle_lim
  nlinarith

/-! ### Block-Diagonal Relative Entropy Identity -/

lemma relEntropyPosDef_blockDiag2 {dB' : ℕ}
    {A₀ A₁ B₀ B₁ : Matrix (Fin dB') (Fin dB') ℂ} (j : Fin 3)
    (hA₀ : A₀.PosDef) (hA₁ : A₁.PosDef) (hB₀ : B₀.PosDef) (hB₁ : B₁.PosDef)
    {W₁ W₂ : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef)
    (heq₁ : W₁ = kronMat (pauliUnitary j) 1 * blockDiag2 A₀ A₁ * (kronMat (pauliUnitary j) 1)ᴴ)
    (heq₂ : W₂ = kronMat (pauliUnitary j) 1 * blockDiag2 B₀ B₁ * (kronMat (pauliUnitary j) 1)ᴴ) :
    relEntropyPosDef hW₁ hW₂ =
      ((A₀ * (matLog hA₀ - matLog hB₀)).trace.re + (A₁ * (matLog hA₁ - matLog hB₁)).trace.re) / Real.log 2 := by
  let Uj := kronMat (pauliUnitary j) (1 : Matrix (Fin dB') (Fin dB') ℂ)
  have hUj_l : Ujᴴ * Uj = 1 := by
    rw [kronMat_conjTranspose, kronMat_mul, pauliUnitary_conjTranspose_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, kronMat_one]
  have hbd_mul : ∀ (X₀ X₁ Y₀ Y₁ : Matrix (Fin dB') (Fin dB') ℂ),
      blockDiag2 X₀ X₁ * blockDiag2 Y₀ Y₁ = blockDiag2 (X₀ * Y₀) (X₁ * Y₁) := by
    intro X₀ X₁ Y₀ Y₁
    unfold blockDiag2
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, kronMat_mul, kronMat_mul, kronMat_mul, kronMat_mul]
    have h00 : Matrix.of ![![(1 : ℂ), 0], ![0, 0]] * Matrix.of ![![(1 : ℂ), 0], ![0, 0]] = Matrix.of ![![1, 0], ![0, 0]] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : Matrix.of ![![(1 : ℂ), 0], ![0, 0]] * Matrix.of ![![(0 : ℂ), 0], ![0, 1]] = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : Matrix.of ![![(0 : ℂ), 0], ![0, 1]] * Matrix.of ![![(1 : ℂ), 0], ![0, 0]] = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : Matrix.of ![![(0 : ℂ), 0], ![0, 1]] * Matrix.of ![![(0 : ℂ), 0], ![0, 1]] = Matrix.of ![![0, 0], ![0, 1]] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, h01, h10, h11, kronMat_zero_left, kronMat_zero_left, add_zero, zero_add]
  have hlog_block : ∀ {P₀ P₁ : Matrix (Fin dB') (Fin dB') ℂ} (hP₀ : P₀.PosDef) (hP₁ : P₁.PosDef)
      {W : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ} (hW : W.PosDef)
      (heq : W = Uj * blockDiag2 P₀ P₁ * Ujᴴ),
      matLog hW = Uj * blockDiag2 (matLog hP₀) (matLog hP₁) * Ujᴴ := by
    intro P₀ P₁ hP₀ hP₁ W hW heq
    let U₀ := eigenUnitary hP₀.isHermitian
    let U₁ := eigenUnitary hP₁.isHermitian
    let V := Uj * blockDiag2 U₀ U₁
    have hbd_ct : ∀ (X₀ X₁ : Matrix (Fin dB') (Fin dB') ℂ),
        (blockDiag2 X₀ X₁)ᴴ = blockDiag2 X₀ᴴ X₁ᴴ := by
      intro X₀ X₁
      unfold blockDiag2
      rw [Matrix.conjTranspose_add, kronMat_conjTranspose, kronMat_conjTranspose]
      congr 2 <;> (ext a b; fin_cases a <;> fin_cases b <;> simp)
    have hbd_one : blockDiag2 (1 : Matrix (Fin dB') (Fin dB') ℂ) 1 = 1 := by
      unfold blockDiag2; rw [← kronMat_add_left]
      have h : Matrix.of ![![(1 : ℂ), 0], ![0, 0]] + Matrix.of ![![(0 : ℂ), 0], ![0, 1]] = 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      rw [h, kronMat_one]
    have hVl : Vᴴ * V = 1 := by
      simp only [V, Matrix.conjTranspose_mul, hbd_ct]
      calc blockDiag2 U₀ᴴ U₁ᴴ * Ujᴴ * (Uj * blockDiag2 U₀ U₁)
          = blockDiag2 U₀ᴴ U₁ᴴ * (Ujᴴ * Uj) * blockDiag2 U₀ U₁ := by simp only [Matrix.mul_assoc]
        _ = blockDiag2 (U₀ᴴ * U₀) (U₁ᴴ * U₁) := by rw [hUj_l, Matrix.mul_one, hbd_mul]
        _ = 1 := by rw [eigenUnitary_conjTranspose_mul, eigenUnitary_conjTranspose_mul, hbd_one]
    have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
    let μ : Fin (2 * dB') → ℝ := fun idx =>
      let hdB' : 0 < dB' := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ idx.2
      if idx.1 / dB' = 0 then hP₀.isHermitian.eigenvalues ⟨idx.1 % dB', Nat.mod_lt _ hdB'⟩
      else hP₁.isHermitian.eigenvalues ⟨idx.1 % dB', Nat.mod_lt _ hdB'⟩
    have hμ_pos : ∀ idx, 0 < μ idx := fun idx => by
      dsimp [μ]; split_ifs
      · exact hP₀.eigenvalues_pos _
      · exact hP₁.eigenvalues_pos _
    have hbd_diag : ∀ (f₀ f₁ : Fin dB' → ℂ),
        blockDiag2 (Matrix.diagonal f₀) (Matrix.diagonal f₁) =
        Matrix.diagonal (fun idx : Fin (2 * dB') =>
          let hdB' : 0 < dB' := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ idx.2
          if idx.1 / dB' = 0 then f₀ ⟨idx.1 % dB', Nat.mod_lt _ hdB'⟩
          else f₁ ⟨idx.1 % dB', Nat.mod_lt _ hdB'⟩) := by
      intro f₀ f₁; ext i k
      rcases qubitIdx_surj i with ⟨a, r, rfl⟩
      rcases qubitIdx_surj k with ⟨b, c, rfl⟩
      simp only [blockDiag2, Matrix.add_apply, kronMat, Matrix.of_apply, Matrix.diagonal_apply,
        qubitIdx_div, qubitIdx_mod]
      by_cases hrc : r = c
      · subst hrc
        have h01 : qubitIdx 0 r ≠ qubitIdx 1 r := by
          intro h
          have hd := congrArg (fun x : Fin (2 * dB') => x.1 / dB') h
          rw [qubitIdx_div, qubitIdx_div] at hd; omega
        fin_cases a <;> fin_cases b <;> simp [h01, h01.symm]
      · have hne : qubitIdx a r ≠ qubitIdx b c := by
          intro h; apply hrc
          have hm := congrArg (fun x : Fin (2 * dB') => x.1 % dB') h
          rw [qubitIdx_mod, qubitIdx_mod] at hm; exact Fin.ext hm
        have hrc' : (⟨r.1, r.2⟩ : Fin dB') ≠ ⟨c.1, c.2⟩ := hrc
        simp [hne, hrc']
    have hdiag : W = V * Matrix.diagonal (fun idx => (μ idx : ℂ)) * Vᴴ := by
      rw [heq]
      conv_lhs => rw [eigenUnitary_spectral hP₀.isHermitian, eigenUnitary_spectral hP₁.isHermitian]
      have hmid : blockDiag2 (U₀ * Matrix.diagonal (fun i => (hP₀.isHermitian.eigenvalues i : ℂ)) * U₀ᴴ)
          (U₁ * Matrix.diagonal (fun i => (hP₁.isHermitian.eigenvalues i : ℂ)) * U₁ᴴ) =
          blockDiag2 U₀ U₁ * Matrix.diagonal (fun idx => (μ idx : ℂ)) * blockDiag2 U₀ᴴ U₁ᴴ := by
        rw [← hbd_mul, ← hbd_mul, hbd_diag]
        apply congrArg (· * blockDiag2 U₀ᴴ U₁ᴴ); apply congrArg (blockDiag2 U₀ U₁ * ·)
        congr 1; ext idx; dsimp [μ]; split_ifs <;> rfl
      rw [hmid]
      simp only [V, Matrix.conjTranspose_mul, hbd_ct, Matrix.mul_assoc]
    rw [matLog_eq_of_unitary_diag hW V hVl hVr μ hμ_pos hdiag, matLog_def hP₀, matLog_def hP₁]
    simp only [V, Matrix.conjTranspose_mul, hbd_ct]
    have hlog_diag : Matrix.diagonal (fun idx : Fin (2 * dB') => (Real.log (μ idx) : ℂ)) =
        blockDiag2 (Matrix.diagonal (fun i => (Real.log (hP₀.isHermitian.eigenvalues i) : ℂ)))
          (Matrix.diagonal (fun i => (Real.log (hP₁.isHermitian.eigenvalues i) : ℂ))) := by
      rw [hbd_diag]; congr 1; ext idx; dsimp [μ]; split_ifs <;> rfl
    rw [hlog_diag]
    calc Uj * blockDiag2 U₀ U₁ *
          blockDiag2 (Matrix.diagonal fun i => ↑(Real.log (hP₀.isHermitian.eigenvalues i)))
            (Matrix.diagonal fun i => ↑(Real.log (hP₁.isHermitian.eigenvalues i))) *
          (blockDiag2 U₀ᴴ U₁ᴴ * Ujᴴ)
        = Uj * (blockDiag2 U₀ U₁ *
          blockDiag2 (Matrix.diagonal fun i => ↑(Real.log (hP₀.isHermitian.eigenvalues i)))
            (Matrix.diagonal fun i => ↑(Real.log (hP₁.isHermitian.eigenvalues i))) *
          blockDiag2 U₀ᴴ U₁ᴴ) * Ujᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hbd_mul, hbd_mul]
  unfold relEntropyPosDef
  rw [hlog_block hA₀ hA₁ hW₁ heq₁, hlog_block hB₀ hB₁ hW₂ heq₂, heq₁]
  have hsub : Uj * blockDiag2 (matLog hA₀) (matLog hA₁) * Ujᴴ -
      Uj * blockDiag2 (matLog hB₀) (matLog hB₁) * Ujᴴ =
      Uj * blockDiag2 (matLog hA₀ - matLog hB₀) (matLog hA₁ - matLog hB₁) * Ujᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    apply congrArg (· * Ujᴴ); apply congrArg (Uj * ·)
    unfold blockDiag2
    rw [kronMat_sub_right, kronMat_sub_right]; abel
  rw [hsub]
  have htr : (Uj * blockDiag2 A₀ A₁ * Ujᴴ *
      (Uj * blockDiag2 (matLog hA₀ - matLog hB₀) (matLog hA₁ - matLog hB₁) * Ujᴴ)).trace =
      (blockDiag2 A₀ A₁ * blockDiag2 (matLog hA₀ - matLog hB₀) (matLog hA₁ - matLog hB₁)).trace := by
    calc (Uj * blockDiag2 A₀ A₁ * Ujᴴ *
          (Uj * blockDiag2 (matLog hA₀ - matLog hB₀) (matLog hA₁ - matLog hB₁) * Ujᴴ)).trace
        = (Uj * (blockDiag2 A₀ A₁ * (Ujᴴ * Uj) *
            blockDiag2 (matLog hA₀ - matLog hB₀) (matLog hA₁ - matLog hB₁)) * Ujᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hUj_l, Matrix.mul_one, Matrix.trace_mul_cycle, hUj_l, Matrix.one_mul]
  rw [htr, hbd_mul]
  unfold blockDiag2
  rw [Matrix.trace_add, kronMat_trace, kronMat_trace]
  have htr0 : (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]).trace = 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have htr1 : (Matrix.of ![![(0 : ℂ), 0], ![0, 1]]).trace = 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  rw [htr0, htr1, one_mul, one_mul, Complex.add_re]

end

end InfoTheory.PaperProofs.QubitHolevoStability
