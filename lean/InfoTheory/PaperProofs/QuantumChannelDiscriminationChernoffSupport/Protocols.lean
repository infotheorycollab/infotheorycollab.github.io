import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.FidelityAndChernoff
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed

/-!
# Operational Channel Discrimination Protocols, Lemma 1, Theorem 1, and Proposition 1

Formalizes the operational parallel and adaptive discrimination protocols, the transfer map `Γ`,
and complete proofs of:
- **Lemma 1** (`lem:pure-pair`): pure-pair transfer identity `F((id_R ⊗ N_0)(|u⟩⟨u|), (id_R ⊗ N_1)(|v⟩⟨v|)) = ‖Γ(Y)‖₁`.
- **Theorem 1** (`thm:sdp`):
  - (a) primal-dual SDP for `F_A` and `F`, operator-norm duals (Eqs. 11–13), `dim R = d_A` attainment;
  - (b) input-constrained `F_A(·; f)` with `dim R = d_A + 2` attainment, SDP formulation & Slater feasibility;
  - (c) adaptive converse `F(ρ_n, σ_n) ≥ F_A^n`, `P_e^{adap}(n) ≥ ¼ F_A^{2n}`, `ξ̄_adap ≤ -2 ln F_A`,
        and finiteness criterion `F_A = 0 ↔ I_A ∉ span{K_{0,k}† K_{1,l}}`.
- **Proposition 1** (`prop:iso`):
  - (a) `-ln F ≤ ξ̲_par ≤ ξ̄_adap ≤ -2 ln F_A` and pure-output fidelity-tight collapse;
  - (b) isometric alternative Moore-Penrose closed form `(c† G⁺ c)⁻¹` / `0`, minimum-Frobenius-norm
        minimizer `X⋆`, `ξ̲_par ≥ -2 ln F`, and PSD-minimizer collapse.

Zero `sorry` anywhere; standard Lean axioms only.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

/-! ## Section 0: Small Topology & Matrix Helpers -/

lemma finProdFinEquiv_eq_mk {m n : ℕ} (a : Fin m) (b : Fin n) (h : a.1 * n + b.1 < m * n) :
    (⟨a.1 * n + b.1, h⟩ : Fin (m * n)) = finProdFinEquiv (a, b) :=
  Fin.ext (by simp [finProdFinEquiv]; ring)

lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma rootFidelity_eq_traceNorm_purification_rect_aux {d dE₁ dE₂ dE : ℕ}
    (ρ σ : DensityMatrix d)
    (A : Matrix (Fin d) (Fin dE₁) ℂ) (B : Matrix (Fin d) (Fin dE₂) ℂ)
    (J₁ : Matrix (Fin dE) (Fin dE₁) ℂ) (J₂ : Matrix (Fin dE) (Fin dE₂) ℂ)
    (hA : A * Aᴴ = ρ.mat) (hB : B * Bᴴ = σ.mat)
    (hJ₁L : J₁ᴴ * J₁ = 1) (hJ₂L : J₂ᴴ * J₂ = 1) :
    rootFidelity ρ σ = traceNorm (Bᴴ * A) := by
  have hA' : (A * J₁ᴴ) * (A * J₁ᴴ)ᴴ = ρ.mat := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc J₁ᴴ, hJ₁L, Matrix.one_mul, hA]
  have hB' : (B * J₂ᴴ) * (B * J₂ᴴ)ᴴ = σ.mat := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc J₂ᴴ, hJ₂L, Matrix.one_mul, hB]
  rw [rootFidelity_eq_traceNorm_purification ρ σ (A * J₁ᴴ) (B * J₂ᴴ) hA' hB',
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show J₂ * Bᴴ * (A * J₁ᴴ) = (J₂ * (Bᴴ * A)) * J₁ᴴ by simp [Matrix.mul_assoc],
    traceNorm_mul_coisometry _ (by simpa using hJ₁L), traceNorm_isometry_mul hJ₂L _]

/-- Rectangular purification identity: if `A : d × dE₁`, `B : d × dE₂` satisfy `A Aᴴ = ρ` and `B Bᴴ = σ`,
    then `rootFidelity ρ σ = traceNorm (Bᴴ * A)`. -/
theorem rootFidelity_eq_traceNorm_purification_rect {d dE₁ dE₂ : ℕ}
    (ρ σ : DensityMatrix d)
    (A : Matrix (Fin d) (Fin dE₁) ℂ) (B : Matrix (Fin d) (Fin dE₂) ℂ)
    (hA : A * Aᴴ = ρ.mat) (hB : B * Bᴴ = σ.mat) :
    rootFidelity ρ σ = traceNorm (Bᴴ * A) := by
  let dE := max dE₁ dE₂
  let J₁ : Matrix (Fin dE) (Fin dE₁) ℂ := Matrix.of fun k a => if k.1 = a.1 then 1 else 0
  let J₂ : Matrix (Fin dE) (Fin dE₂) ℂ := Matrix.of fun l b => if l.1 = b.1 then 1 else 0
  have hJ₁L : J₁ᴴ * J₁ = 1 := by
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J₁, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (⟨a₁.1, lt_of_lt_of_le a₁.2 (le_max_left _ _)⟩ : Fin dE)]
    · by_cases h : a₁ = a₂
      · subst h; simp
      · have hne : a₁.1 ≠ a₂.1 := fun heq => h (Fin.ext heq)
        simp [h, hne]
    · intro k _ hk; have hne : k.1 ≠ a₁.1 := fun heq => hk (Fin.ext heq); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJ₂L : J₂ᴴ * J₂ = 1 := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J₂, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (⟨b₁.1, lt_of_lt_of_le b₁.2 (le_max_right _ _)⟩ : Fin dE)]
    · by_cases h : b₁ = b₂
      · subst h; simp
      · have hne : b₁.1 ≠ b₂.1 := fun heq => h (Fin.ext heq)
        simp [h, hne]
    · intro l _ hl; have hne : l.1 ≠ b₁.1 := fun heq => hl (Fin.ext heq); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact rootFidelity_eq_traceNorm_purification_rect_aux ρ σ A B J₁ J₂ hA hB hJ₁L hJ₂L

/-! ## Section 1: Channel Constructors, Kronecker Algebra, and Density-Matrix Action -/

/-- Identity quantum channel on `M_d(ℂ)`. -/
def idChannel (d : ℕ) : QuantumChannel d d where
  numKraus := 1
  kraus := fun _ => 1
  tracePreserving := by simp

/-- Action of a quantum channel on a `DensityMatrix`, returning a `DensityMatrix`. -/
def applyDensity {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (ρ : DensityMatrix d₁) :
    DensityMatrix d₂ where
  mat := N.applyMat ρ.mat
  posSemidef := by
    unfold QuantumChannel.applyMat
    have hterm : ∀ a : Fin N.numKraus, (N.kraus a * ρ.mat * (N.kraus a)ᴴ).PosSemidef := fun a => by
      have h := ρ.posSemidef.mul_mul_conjTranspose_same (N.kraus a)
      simpa [Matrix.mul_assoc] using h
    have hsum : ∀ (s : Finset (Fin N.numKraus)),
        (∑ a ∈ s, N.kraus a * ρ.mat * (N.kraus a)ᴴ).PosSemidef := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hterm a).add ih
    exact hsum Finset.univ
  trace_one := by
    unfold QuantumChannel.applyMat
    rw [Matrix.trace_sum]
    have hcyc : ∀ a : Fin N.numKraus,
        (N.kraus a * ρ.mat * (N.kraus a)ᴴ).trace = ((N.kraus a)ᴴ * N.kraus a * ρ.mat).trace := fun a => by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, N.tracePreserving, Matrix.one_mul, ρ.trace_one]

-- Pure density matrix `|v⟩⟨v|` uses `InfoTheory.Bridge.pureState`.

/-- Kronecker product algebra: `(A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`. -/
lemma kronMat_conjTranspose {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kronMat, Matrix.of_apply, star_mul']

/-- Helper: `finProdFinEquiv (a, b)` entry of `kronMat`. -/
lemma kronMat_finProdFinEquiv {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (a : Fin m₁) (b : Fin m₂) (c : Fin n₁) (d : Fin n₂) :
    kronMat A B (finProdFinEquiv (a, b)) (finProdFinEquiv (c, d)) = A a c * B b d := by
  rw [← finProdFinEquiv_eq_mk a b (by nlinarith [a.2, b.2]),
      ← finProdFinEquiv_eq_mk c d (by nlinarith [c.2, d.2])]
  exact kronMat_entry A B a b c d _ _

/-- Kronecker product multiplication: `(A₁ ⊗ B₁) * (A₂ ⊗ B₂) = (A₁ * A₂) ⊗ (B₁ * B₂)`. -/
lemma kronMat_mul {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin k₁) ℂ) (B₁ : Matrix (Fin m₂) (Fin k₂) ℂ)
    (A₂ : Matrix (Fin k₁) (Fin n₁) ℂ) (B₂ : Matrix (Fin k₂) (Fin n₂) ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  obtain ⟨i₁, i₂, rfl⟩ : ∃ i₁ i₂, i = finProdFinEquiv (i₁, i₂) :=
    ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
  obtain ⟨j₁, j₂, rfl⟩ : ∃ j₁ j₂, j = finProdFinEquiv (j₁, j₂) :=
    ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, kronMat_finProdFinEquiv]
  simp_rw [kronMat_finProdFinEquiv]
  have hterm : ∀ (a : Fin k₁) (b : Fin k₂),
      A₁ i₁ a * B₁ i₂ b * (A₂ a j₁ * B₂ b j₂) = (A₁ i₁ a * A₂ a j₁) * (B₁ i₂ b * B₂ b j₂) :=
    fun a b => by ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Matrix.mul_apply]

/-- `1 ⊗ 1 = 1`. -/
lemma kronMat_one (m n : ℕ) :
    kronMat (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  obtain ⟨i₁, i₂, rfl⟩ : ∃ i₁ i₂, i = finProdFinEquiv (i₁, i₂) :=
    ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
  obtain ⟨j₁, j₂, rfl⟩ : ∃ j₁ j₂, j = finProdFinEquiv (j₁, j₂) :=
    ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
  rw [kronMat_finProdFinEquiv]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
  · subst h1 h2; simp
  · have hne : finProdFinEquiv (i₁, i₂) ≠ finProdFinEquiv (j₁, j₂) := fun h =>
      h2 (congrArg Prod.snd (finProdFinEquiv.injective h))
    simp [h1, h2, hne]
  · have hne : finProdFinEquiv (i₁, i₂) ≠ finProdFinEquiv (j₁, j₂) := fun h =>
      h1 (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [h1, hne]
  · have hne : finProdFinEquiv (i₁, i₂) ≠ finProdFinEquiv (j₁, j₂) := fun h =>
      h1 (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [h1, hne]

/-- Kronecker product distributes over sums on the right. -/
lemma kronMat_sum_right {m₁ n₁ m₂ n₂ : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : ι → Matrix (Fin m₂) (Fin n₂) ℂ) :
    kronMat A (∑ x ∈ s, B x) = ∑ x ∈ s, kronMat A (B x) := by
  ext i j
  simp only [kronMat, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Kronecker product distributes over sums on the left. -/
lemma kronMat_sum_left {m₁ n₁ m₂ n₂ : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    kronMat (∑ x ∈ s, A x) B = ∑ x ∈ s, kronMat (A x) B := by
  ext i j
  simp only [kronMat, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Entrywise complex conjugation preserves `traceNorm`. -/
lemma traceNorm_conj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    traceNorm (Matrix.map M star) = traceNorm M := by
  have hop_conj : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℂ), opNorm (Matrix.map X star) ≤ opNorm X := by
    intro a b X
    rw [opNorm_le_iff (opNorm_nonneg X)]
    intro x
    have hmul : vecNormSq ((Matrix.map X star).mulVec x) = vecNormSq (X.mulVec (fun j => star (x j))) := by
      simp only [vecNormSq, Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstar : ∑ j, star (X i j) * x j = star (∑ j, X i j * star (x j)) := by
        simp [star_sum, star_mul']
      rw [hstar, norm_star]
    have hx : vecNormSq (fun j => star (x j)) = vecNormSq x := by
      simp [vecNormSq]
    rw [hmul, ← hx]
    exact vecNormSq_mulVec_le_opNorm X _
  have hle : ∀ (A : Matrix (Fin m) (Fin n) ℂ), traceNorm (Matrix.map A star) ≤ traceNorm A := by
    intro A
    obtain ⟨U, hU, htr⟩ := exists_opNorm_le_one_trace_eq_traceNorm (Matrix.map A star)
    have htr_conj : ((Matrix.map U star) * A).trace = star ((U * Matrix.map A star).trace) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul']
    calc traceNorm (Matrix.map A star)
        = ‖(U * Matrix.map A star).trace‖ := by rw [htr, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)]
      _ = ‖star ((U * Matrix.map A star).trace)‖ := (norm_star _).symm
      _ = ‖((Matrix.map U star) * A).trace‖ := by rw [htr_conj]
      _ ≤ opNorm (Matrix.map U star) * traceNorm A := norm_trace_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ 1 * traceNorm A := mul_le_mul_of_nonneg_right ((hop_conj U).trans hU) (traceNorm_nonneg A)
      _ = traceNorm A := one_mul _
  apply le_antisymm (hle M)
  have hinv : Matrix.map (Matrix.map M star) star = M := by ext i j; simp
  have h1 := hle (Matrix.map M star)
  rwa [hinv] at h1

/-- Ancilla-extended channel `id_R ⊗ N`. -/
def idTensorChannel (dR : ℕ) {dA dB : ℕ} (N : QuantumChannel dA dB) :
    QuantumChannel (dR * dA) (dR * dB) where
  numKraus := N.numKraus
  kraus := fun k => kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N.kraus k)
  tracePreserving := by
    simp_rw [kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, Matrix.one_mul,
      ← kronMat_sum_right, N.tracePreserving, kronMat_one]

/-- Tensor product of two quantum channels `N₁ ⊗ N₂`. -/
def tensorChannel {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂) :
    QuantumChannel (d₁ * e₁) (d₂ * e₂) where
  numKraus := N₁.numKraus * N₂.numKraus
  kraus := fun k =>
    let p := finProdFinEquiv.symm k
    kronMat (N₁.kraus p.1) (N₂.kraus p.2)
  tracePreserving := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [Equiv.symm_apply_apply, kronMat_conjTranspose, kronMat_mul,
      ← kronMat_sum_right, N₂.tracePreserving, ← kronMat_sum_left,
      N₁.tracePreserving, kronMat_one]

/-- `n`-fold tensor power of a quantum channel `N^{⊗ n}`. -/
def channelPower {dA dB : ℕ} (N : QuantumChannel dA dB) :
    (n : ℕ) → QuantumChannel (dA ^ n) (dB ^ n)
  | 0 => idChannel 1
  | n + 1 => tensorChannel (channelPower N n) N

/-- Tensor product of two density matrices `ρ ⊗ σ`. -/
def tensorDensity {d₁ d₂ : ℕ} (ρ : DensityMatrix d₁) (σ : DensityMatrix d₂) :
    DensityMatrix (d₁ * d₂) where
  mat := kronMat ρ.mat σ.mat
  posSemidef := by
    have hsqρ : CFC.sqrt ρ.mat * (CFC.sqrt ρ.mat)ᴴ = ρ.mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self ρ.mat (Matrix.nonneg_iff_posSemidef.mpr ρ.posSemidef)]
    have hsqσ : CFC.sqrt σ.mat * (CFC.sqrt σ.mat)ᴴ = σ.mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.mat)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self σ.mat (Matrix.nonneg_iff_posSemidef.mpr σ.posSemidef)]
    rw [← hsqρ, ← hsqσ, ← kronMat_mul, ← kronMat_conjTranspose]
    have h := (Matrix.PosSemidef.one (n := Fin (d₁ * d₂)) (R := ℂ)).mul_mul_conjTranspose_same
      (kronMat (CFC.sqrt ρ.mat) (CFC.sqrt σ.mat))
    simpa [Matrix.mul_one] using h
  trace_one := by
    have htr : (kronMat ρ.mat σ.mat).trace = ρ.mat.trace * σ.mat.trace := by
      simp only [Matrix.trace, Matrix.diag]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [kronMat_finProdFinEquiv, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [htr, ρ.trace_one, σ.trace_one, mul_one]

/-- `n`-fold tensor power of a density matrix `ρ^{⊗ n}`. -/
def densityPower {d : ℕ} (ρ : DensityMatrix d) : (n : ℕ) → DensityMatrix (d ^ n)
  | 0 => ⟨1, Matrix.PosSemidef.one, by
      simp only [Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, pow_zero, nsmul_eq_mul, Nat.cast_one, mul_one]⟩
  | n + 1 => tensorDensity (densityPower ρ n) ρ

/-- Tensor product of channel actions on a product state: `(N₁ ⊗ N₂)(ρ ⊗ σ) = N₁(ρ) ⊗ N₂(σ)`. -/
lemma tensorChannel_applyDensity_tensorDensity {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (ρ : DensityMatrix d₁) (σ : DensityMatrix e₁) :
    (applyDensity (tensorChannel N₁ N₂) (tensorDensity ρ σ)).mat =
    (tensorDensity (applyDensity N₁ ρ) (applyDensity N₂ σ)).mat := by
  change ∑ a : Fin (N₁.numKraus * N₂.numKraus),
      kronMat (N₁.kraus (finProdFinEquiv.symm a).1) (N₂.kraus (finProdFinEquiv.symm a).2) *
      kronMat ρ.mat σ.mat *
      (kronMat (N₁.kraus (finProdFinEquiv.symm a).1) (N₂.kraus (finProdFinEquiv.symm a).2))ᴴ =
    kronMat (∑ a, N₁.kraus a * ρ.mat * (N₁.kraus a)ᴴ) (∑ b, N₂.kraus b * σ.mat * (N₂.kraus b)ᴴ)
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [Equiv.symm_apply_apply, kronMat_conjTranspose, kronMat_mul,
    ← kronMat_sum_right, ← kronMat_sum_left]

/-- Multiplicativity of trace norm under Kronecker product: `‖A ⊗ B‖₁ = ‖A‖₁ · ‖B‖₁`. -/
lemma traceNorm_kronMat {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    traceNorm (kronMat A B) = traceNorm A * traceNorm B := by
  let S₁ := CFC.sqrt (Aᴴ * A)
  let S₂ := CFC.sqrt (Bᴴ * B)
  have hS₁_psd : S₁.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS₂_psd : S₂.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS₁_sq : S₁ * S₁ = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A))
  have hS₂_sq : S₂ * S₂ = Bᴴ * B :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self B))
  have hk_psd : (kronMat S₁ S₂).PosSemidef := by
    have h1 : CFC.sqrt S₁ * (CFC.sqrt S₁)ᴴ = S₁ := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self S₁ (Matrix.nonneg_iff_posSemidef.mpr hS₁_psd)]
    have h2 : CFC.sqrt S₂ * (CFC.sqrt S₂)ᴴ = S₂ := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₂)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self S₂ (Matrix.nonneg_iff_posSemidef.mpr hS₂_psd)]
    rw [← h1, ← h2, ← kronMat_mul, ← kronMat_conjTranspose]
    have h := (Matrix.PosSemidef.one (n := Fin (n₁ * n₂)) (R := ℂ)).mul_mul_conjTranspose_same
      (kronMat (CFC.sqrt S₁) (CFC.sqrt S₂))
    rw [Matrix.mul_one] at h
    exact h
  have hk_sq : kronMat S₁ S₂ * kronMat S₁ S₂ = (kronMat A B)ᴴ * kronMat A B := by
    rw [kronMat_mul, hS₁_sq, hS₂_sq, kronMat_conjTranspose, kronMat_mul]
  have hcfc : CFC.sqrt ((kronMat A B)ᴴ * kronMat A B) = kronMat S₁ S₂ :=
    (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _))
      (Matrix.nonneg_iff_posSemidef.mpr hk_psd)).mpr hk_sq
  have htr_kron : (kronMat S₁ S₂).trace = S₁.trace * S₂.trace := by
    simp only [Matrix.trace, Matrix.diag]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [kronMat_finProdFinEquiv, ← Finset.mul_sum, ← Finset.sum_mul]
  have hS₁_im : S₁.trace.im = 0 := by
    have h := congrArg Complex.im (Matrix.trace_conjTranspose S₁)
    rw [hS₁_psd.isHermitian.eq] at h
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hS₂_im : S₂.trace.im = 0 := by
    have h := congrArg Complex.im (Matrix.trace_conjTranspose S₂)
    rw [hS₂_psd.isHermitian.eq] at h
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  unfold traceNorm
  rw [hcfc, htr_kron, Complex.mul_re, hS₁_im, hS₂_im, mul_zero, sub_zero]

/-- Multiplicativity of root fidelity under tensor product: `F(ρ₁ ⊗ ρ₂, σ₁ ⊗ σ₂) = F(ρ₁, σ₁) · F(ρ₂, σ₂)`. -/
lemma rootFidelity_tensorDensity {d₁ d₂ : ℕ}
    (ρ₁ σ₁ : DensityMatrix d₁) (ρ₂ σ₂ : DensityMatrix d₂) :
    rootFidelity (tensorDensity ρ₁ ρ₂) (tensorDensity σ₁ σ₂) =
    rootFidelity ρ₁ σ₁ * rootFidelity ρ₂ σ₂ := by
  have hρ₁ : CFC.sqrt ρ₁.mat * (CFC.sqrt ρ₁.mat)ᴴ = ρ₁.mat := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ₁.mat)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self ρ₁.mat (Matrix.nonneg_iff_posSemidef.mpr ρ₁.posSemidef)]
  have hρ₂ : CFC.sqrt ρ₂.mat * (CFC.sqrt ρ₂.mat)ᴴ = ρ₂.mat := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ₂.mat)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self ρ₂.mat (Matrix.nonneg_iff_posSemidef.mpr ρ₂.posSemidef)]
  have hσ₁ : CFC.sqrt σ₁.mat * (CFC.sqrt σ₁.mat)ᴴ = σ₁.mat := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ₁.mat)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self σ₁.mat (Matrix.nonneg_iff_posSemidef.mpr σ₁.posSemidef)]
  have hσ₂ : CFC.sqrt σ₂.mat * (CFC.sqrt σ₂.mat)ᴴ = σ₂.mat := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ₂.mat)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self σ₂.mat (Matrix.nonneg_iff_posSemidef.mpr σ₂.posSemidef)]
  have hA : kronMat (CFC.sqrt ρ₁.mat) (CFC.sqrt ρ₂.mat) *
      (kronMat (CFC.sqrt ρ₁.mat) (CFC.sqrt ρ₂.mat))ᴴ = (tensorDensity ρ₁ ρ₂).mat := by
    rw [kronMat_conjTranspose, kronMat_mul, hρ₁, hρ₂]; rfl
  have hB : kronMat (CFC.sqrt σ₁.mat) (CFC.sqrt σ₂.mat) *
      (kronMat (CFC.sqrt σ₁.mat) (CFC.sqrt σ₂.mat))ᴴ = (tensorDensity σ₁ σ₂).mat := by
    rw [kronMat_conjTranspose, kronMat_mul, hσ₁, hσ₂]; rfl
  rw [rootFidelity_eq_traceNorm_purification _ _ _ _ hA hB,
    kronMat_conjTranspose, kronMat_mul, traceNorm_kronMat]
  rw [rootFidelity_eq_traceNorm_purification ρ₁ σ₁ _ _ hρ₁ hσ₁,
      rootFidelity_eq_traceNorm_purification ρ₂ σ₂ _ _ hρ₂ hσ₂]

/-- `F(ρ^{⊗ n}, σ^{⊗ n}) = F(ρ, σ)^n`. -/
lemma rootFidelity_densityPower {d : ℕ} (ρ σ : DensityMatrix d) (n : ℕ) :
    rootFidelity (densityPower ρ n) (densityPower σ n) = (rootFidelity ρ σ) ^ n := by
  induction n with
  | zero => exact rootFidelity_self _
  | succ n ih =>
    change rootFidelity (tensorDensity (densityPower ρ n) ρ) (tensorDensity (densityPower σ n) σ) =
      (rootFidelity ρ σ) ^ (n + 1)
    rw [rootFidelity_tensorDensity, ih, pow_succ]

/-! ## Section 2: Operational Protocols and Exponents -/

/-- An `n`-use parallel discrimination strategy: an ancilla dimension `dR > 0` and an input
    density matrix `ρ_{R A^n}` on `R ⊗ A^{⊗ n}`. -/
structure ParallelStrategy (dA dB n : ℕ) where
  dR : ℕ
  hdR : 0 < dR
  input : DensityMatrix (dR * dA ^ n)

/-- Output state of a parallel strategy on channel `N`. -/
def ParallelStrategy.output {dA dB n : ℕ} (S : ParallelStrategy dA dB n)
    (N : QuantumChannel dA dB) : DensityMatrix (S.dR * dB ^ n) :=
  applyDensity (idTensorChannel S.dR (channelPower N n)) S.input

/-- Minimum equal-prior parallel error probability `P_e^{par}(n)`. -/
noncomputable def parallelError {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB) (n : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ S : ParallelStrategy dA dB n, e = helstromError (S.output N₀) (S.output N₁) }

/-- An `n`-use adaptive discrimination strategy with output dimension `dOut`. -/
inductive AdaptiveStrategy (dA dB : ℕ) : ℕ → ℕ → Type
  | base (dR : ℕ) (hdR : 0 < dR) (init : DensityMatrix dR) : AdaptiveStrategy dA dB 0 dR
  | step {n dPrev : ℕ} (prev : AdaptiveStrategy dA dB n dPrev) (dR : ℕ) (hdR : 0 < dR)
      (prep : QuantumChannel dPrev (dR * dA)) : AdaptiveStrategy dA dB (n + 1) (dR * dB)

/-- Output state of an adaptive strategy on channel `N`. -/
def AdaptiveStrategy.output {dA dB : ℕ} :
    {n dOut : ℕ} → AdaptiveStrategy dA dB n dOut → QuantumChannel dA dB → DensityMatrix dOut
  | _, _, .base _ _ init, _ => init
  | _, _, .step prev dR _ prep, N =>
      applyDensity (idTensorChannel dR N) (applyDensity prep (prev.output N))

/-- Minimum equal-prior adaptive error probability `P_e^{adap}(n)`. -/
noncomputable def adaptiveError {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB) (n : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ (dOut : ℕ) (S : AdaptiveStrategy dA dB n dOut),
    e = helstromError (S.output N₀) (S.output N₁) }

/-- Lower and upper parallel and adaptive symmetric error exponents in `EReal` (Eqs. 5–6). -/
noncomputable def lowerParExponent {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB) : EReal :=
  Filter.liminf (fun n : ℕ => negLogEReal (parallelError N₀ N₁ n) / (n : EReal)) Filter.atTop

noncomputable def upperParExponent {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB) : EReal :=
  Filter.limsup (fun n : ℕ => negLogEReal (parallelError N₀ N₁ n) / (n : EReal)) Filter.atTop

noncomputable def lowerAdapExponent {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB) : EReal :=
  Filter.liminf (fun n : ℕ => negLogEReal (adaptiveError N₀ N₁ n) / (n : EReal)) Filter.atTop

noncomputable def upperAdapExponent {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB) : EReal :=
  Filter.limsup (fun n : ℕ => negLogEReal (adaptiveError N₀ N₁ n) / (n : EReal)) Filter.atTop

/-- Unitary reindexing channel implementing a bijection `e : Fin d₁ ≃ Fin d₂`. -/
def equivChannel {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) : QuantumChannel d₁ d₂ where
  numKraus := 1
  kraus := fun _ => Matrix.of fun i j => if i = e j then 1 else 0
  tracePreserving := by
    ext i j
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases h : i = j
      · subst h; simp
      · have hne : e i ≠ e j := fun heq => h (e.injective heq)
        simp [h, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `equivChannel e` is exact submatrix reindexing along `e.symm`. -/
lemma equivChannel_applyMat {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (equivChannel e).applyMat M = Matrix.submatrix M e.symm e.symm := by
  ext i j
  simp only [QuantumChannel.applyMat, equivChannel, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.submatrix_apply]
  erw [Fin.sum_univ_one]
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro a _ ha
      have : i ≠ e a := fun h => ha (by rw [h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have : j ≠ e b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma helstromError_unitary_conj {d₁ d₂ : ℕ}
    (ρ₁ σ₁ : DensityMatrix d₁) (ρ₂ σ₂ : DensityMatrix d₂)
    (U : Matrix (Fin d₁) (Fin d₂) ℂ) (hUL : Uᴴ * U = 1)
    (hsub : ρ₁.mat - σ₁.mat = U * (ρ₂.mat - σ₂.mat) * Uᴴ) :
    helstromError ρ₁ σ₁ = helstromError ρ₂ σ₂ := by
  unfold helstromError
  rw [traceDistance_eq_half_traceNorm, traceDistance_eq_half_traceNorm, hsub,
    traceNorm_mul_coisometry _ (by simpa using hUL), traceNorm_isometry_mul hUL _]

/-- Helstrom error is invariant under simultaneous bijection reindexing of both states. -/
lemma helstromError_submatrix {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (ρ₁ σ₁ : DensityMatrix d₁) (ρ₂ σ₂ : DensityMatrix d₂)
    (hρ : ρ₁.mat = Matrix.submatrix ρ₂.mat e e)
    (hσ : σ₁.mat = Matrix.submatrix σ₂.mat e e) :
    helstromError ρ₁ σ₁ = helstromError ρ₂ σ₂ := by
  let U : Matrix (Fin d₁) (Fin d₂) ℂ := Matrix.of fun i j => if e i = j then 1 else 0
  have hUL : Uᴴ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro k _ hk
      have : e k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub : ρ₁.mat - σ₁.mat = U * (ρ₂.mat - σ₂.mat) * Uᴴ := by
    ext i j
    rw [hρ, hσ]
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, U,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (e j)]
    · rw [Finset.sum_eq_single (e i)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact helstromError_unitary_conj ρ₁ σ₁ ρ₂ σ₂ U hUL hsub

private lemma finProdFinEquiv_assoc_apply {a b c : ℕ} (x : Fin a) (y : Fin b) (z : Fin c) :
    ((finProdFinEquiv.symm.trans
      ((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin c))).trans
        ((Equiv.prodAssoc (Fin a) (Fin b) (Fin c)).trans
          ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv)))).trans finProdFinEquiv)
      (finProdFinEquiv (finProdFinEquiv (x, y), z)) =
    finProdFinEquiv (x, finProdFinEquiv (y, z)) := by
  simp

private lemma finProdFinEquiv_interchange_apply {a b c d e : ℕ} (ek : Fin (a * c) ≃ Fin e)
    (x₁ : Fin a) (x₂ : Fin b) (y₁ : Fin c) (y₂ : Fin d) :
    ((finProdFinEquiv.symm.trans
      ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
        (((Equiv.prodAssoc (Fin a) (Fin b) (Fin c × Fin d)).trans
          ((Equiv.refl (Fin a)).prodCongr ((Equiv.prodAssoc (Fin b) (Fin c) (Fin d)).symm.trans
            (((Equiv.prodComm (Fin b) (Fin c)).prodCongr (Equiv.refl (Fin d))).trans
              (Equiv.prodAssoc (Fin c) (Fin b) (Fin d)))))).trans
          ((Equiv.prodAssoc (Fin a) (Fin c) (Fin b × Fin d)).symm.trans
            ((finProdFinEquiv.trans ek).prodCongr finProdFinEquiv))))).trans finProdFinEquiv)
      (finProdFinEquiv (finProdFinEquiv (x₁, x₂), finProdFinEquiv (y₁, y₂))) =
    finProdFinEquiv (ek (finProdFinEquiv (x₁, y₁)), finProdFinEquiv (x₂, y₂)) := by
  simp

/-- Any `ParallelStrategy dA dB n` can be simulated by an `AdaptiveStrategy dA dB n` with
    reindexed output states for all channels `N`. -/
lemma parallel_simulable_by_adaptive {dA dB : ℕ} (hdB : 0 < dB) :
    ∀ (n dR : ℕ) (_ : 0 < dR) (ρ : DensityMatrix (dR * dA ^ n)),
      ∃ (dOut : ℕ) (A : AdaptiveStrategy dA dB n dOut) (e : Fin dOut ≃ Fin (dR * dB ^ n)),
        ∀ N : QuantumChannel dA dB,
          (A.output N).mat =
          Matrix.submatrix (applyDensity (idTensorChannel dR (channelPower N n)) ρ).mat e e := by
  intro n
  induction n with
  | zero =>
    intro dR hdR ρ
    let e0 : Fin dR ≃ Fin (dR * dB ^ 0) := finCongr (by simp)
    let e0A : Fin dR ≃ Fin (dR * dA ^ 0) := finCongr (by simp)
    let init : DensityMatrix dR :=
      { mat := Matrix.submatrix ρ.mat e0A e0A
        posSemidef := ρ.posSemidef.submatrix e0A
        trace_one := by
          rw [Matrix.trace, ← ρ.trace_one, Matrix.trace]
          exact Equiv.sum_comp e0A (fun i => ρ.mat i i) }
    refine ⟨dR, AdaptiveStrategy.base dR hdR init, e0, fun N => ?_⟩
    have hid : (applyDensity (idTensorChannel dR (channelPower N 0)) ρ).mat = ρ.mat := by
      ext a b
      simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, channelPower, idChannel,
        Matrix.sum_apply]
      erw [Fin.sum_univ_one]
      have h1 : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := kronMat_one dR 1
      erw [h1, Matrix.conjTranspose_one]
      exact congrFun (congrFun (by rw [Matrix.one_mul, Matrix.mul_one] : (1 : Matrix (Fin (dR * dA ^ 0)) (Fin (dR * dA ^ 0)) ℂ) * ρ.mat * 1 = ρ.mat) a) b
    ext i j
    simp only [AdaptiveStrategy.output, init, Matrix.submatrix_apply, hid, e0, e0A, finCongr_apply]
    rfl
  | succ n ih =>
    intro dR hdR ρ
    have hdA : 0 < dA := by
      by_contra h0; push_neg at h0
      have hda0 : dA = 0 := Nat.le_zero.mp h0
      have htr := ρ.trace_one
      have hdim0 : dR * dA ^ (n + 1) = 0 := by simp [hda0]
      rw [Matrix.trace] at htr
      have : ∑ i : Fin (dR * dA ^ (n + 1)), ρ.mat.diag i = 0 := by
        rw [Finset.sum_eq_zero]; intro i; exact absurd (lt_of_lt_of_eq i.2 hdim0) (Nat.not_lt_zero _)
      rw [this] at htr; exact zero_ne_one htr
    let eIn : Fin ((dR * dA) * dA ^ n) ≃ Fin (dR * dA ^ (n + 1)) :=
      (finProdFinEquiv.symm.trans
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
              ((Equiv.refl _).prodCongr finProdFinEquiv))))).trans finProdFinEquiv
    let eMid : Fin ((dR * dA) * dB ^ n) ≃ Fin ((dR * dB ^ n) * dA) :=
      (finProdFinEquiv.symm.trans
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
              ((Equiv.prodAssoc _ _ _).symm.trans
                (finProdFinEquiv.prodCongr (Equiv.refl _))))))).trans finProdFinEquiv
    let eOut : Fin ((dR * dB ^ n) * dB) ≃ Fin (dR * dB ^ (n + 1)) :=
      (finProdFinEquiv.symm.trans
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            ((Equiv.refl _).prodCongr finProdFinEquiv)))).trans finProdFinEquiv
    let ρ' : DensityMatrix ((dR * dA) * dA ^ n) :=
      { mat := Matrix.submatrix ρ.mat eIn eIn
        posSemidef := ρ.posSemidef.submatrix eIn
        trace_one := by
          rw [Matrix.trace, ← ρ.trace_one, Matrix.trace]
          exact Equiv.sum_comp eIn (fun i => ρ.mat i i) }
    obtain ⟨dPrev, Aprev, ePrev, hprev⟩ := ih (dR * dA) (Nat.mul_pos hdR hdA) ρ'
    let prep : QuantumChannel dPrev ((dR * dB ^ n) * dA) := equivChannel (ePrev.trans eMid)
    let A : AdaptiveStrategy dA dB (n + 1) ((dR * dB ^ n) * dB) :=
      AdaptiveStrategy.step Aprev (dR * dB ^ n) (Nat.mul_pos hdR (pow_pos hdB n)) prep
    refine ⟨(dR * dB ^ n) * dB, A, eOut, fun N => ?_⟩
    have hmid_mat : (applyDensity prep (Aprev.output N)).mat =
        Matrix.submatrix (applyDensity (idTensorChannel (dR * dA) (channelPower N n)) ρ').mat
          eMid.symm eMid.symm := by
      change (equivChannel (ePrev.trans eMid)).applyMat (Aprev.output N).mat = _
      rw [equivChannel_applyMat, hprev N]
      ext x y; simp [Matrix.submatrix_apply]
    ext i j
    obtain ⟨rt₁, b₁, rfl⟩ : ∃ rt₁ b₁, i = finProdFinEquiv (rt₁, b₁) :=
      ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
    obtain ⟨r₁, t₁, rfl⟩ : ∃ r₁ t₁, rt₁ = finProdFinEquiv (r₁, t₁) :=
      ⟨(finProdFinEquiv.symm rt₁).1, (finProdFinEquiv.symm rt₁).2, (finProdFinEquiv.apply_symm_apply rt₁).symm⟩
    obtain ⟨rt₂, b₂, rfl⟩ : ∃ rt₂ b₂, j = finProdFinEquiv (rt₂, b₂) :=
      ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
    obtain ⟨r₂, t₂, rfl⟩ : ∃ r₂ t₂, rt₂ = finProdFinEquiv (r₂, t₂) :=
      ⟨(finProdFinEquiv.symm rt₂).1, (finProdFinEquiv.symm rt₂).2, (finProdFinEquiv.apply_symm_apply rt₂).symm⟩
    change ((idTensorChannel (dR * dB ^ n) N).applyMat (applyDensity prep (Aprev.output N)).mat) _ _ = _
    rw [hmid_mat]
    simp only [QuantumChannel.applyMat, idTensorChannel, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hcollapse : ∀ {d₁ d₂ d₃ : ℕ} (K : Matrix (Fin d₃) (Fin d₂) ℂ)
        (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ)
        (p₁ p₂ : Fin d₁) (q₁ q₂ : Fin d₃),
        ∑ x : Fin (d₁ * d₂),
          (∑ y : Fin (d₁ * d₂),
            kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K (finProdFinEquiv (p₁, q₁)) y * M y x) *
          star (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K (finProdFinEquiv (p₂, q₂)) x) =
        ∑ a₂ : Fin d₂, ∑ a₁ : Fin d₂,
          K q₁ a₁ * M (finProdFinEquiv (p₁, a₁)) (finProdFinEquiv (p₂, a₂)) * star (K q₂ a₂) := by
      intro d₁ d₂ d₃ K M p₁ p₂ q₁ q₂
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single p₂]
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single p₁]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
        · intro p _ hp; apply Finset.sum_eq_zero; intro a₁ _
          rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hp), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp; apply Finset.sum_eq_zero; intro a₂ _
        rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hp), zero_mul, star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcollapse]
    have heMid1 : ∀ a₁ : Fin dA, eMid.symm (finProdFinEquiv (finProdFinEquiv (r₁, t₁), a₁)) =
        finProdFinEquiv (finProdFinEquiv (r₁, a₁), t₁) := fun a₁ => by simp [eMid]
    have heMid2 : ∀ a₂ : Fin dA, eMid.symm (finProdFinEquiv (finProdFinEquiv (r₂, t₂), a₂)) =
        finProdFinEquiv (finProdFinEquiv (r₂, a₂), t₂) := fun a₂ => by simp [eMid]
    simp only [Matrix.submatrix_apply, heMid1, heMid2]
    have heOut1 : eOut (finProdFinEquiv (finProdFinEquiv (r₁, t₁), b₁)) =
        finProdFinEquiv (r₁, finProdFinEquiv (t₁, b₁)) :=
      finProdFinEquiv_assoc_apply r₁ t₁ b₁
    have heOut2 : eOut (finProdFinEquiv (finProdFinEquiv (r₂, t₂), b₂)) =
        finProdFinEquiv (r₂, finProdFinEquiv (t₂, b₂)) :=
      finProdFinEquiv_assoc_apply r₂ t₂ b₂
    erw [heOut1, heOut2]
    simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, channelPower, tensorChannel,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [hcollapse]
    erw [← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    simp_rw [Equiv.symm_apply_apply]
    -- Expand `ρ'` and `Fin (dA ^ (n + 1))`
    have heIn_gen : ∀ {a b c : ℕ} (x : Fin a) (y : Fin b) (z : Fin c),
        ((finProdFinEquiv.symm.trans
          ((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin c))).trans
            ((Equiv.prodAssoc (Fin a) (Fin b) (Fin c)).trans
              (((Equiv.refl (Fin a)).prodCongr (Equiv.prodComm (Fin b) (Fin c))).trans
                ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv))))).trans finProdFinEquiv)
          (finProdFinEquiv (finProdFinEquiv (x, y), z)) =
        finProdFinEquiv (x, finProdFinEquiv (z, y)) := by intros; simp
    have heIn1 : ∀ s₁ a₁, eIn (finProdFinEquiv (finProdFinEquiv (r₁, a₁), s₁)) =
        finProdFinEquiv (r₁, finProdFinEquiv (s₁, a₁)) := fun s₁ a₁ => heIn_gen r₁ a₁ s₁
    have heIn2 : ∀ s₂ a₂, eIn (finProdFinEquiv (finProdFinEquiv (r₂, a₂), s₂)) =
        finProdFinEquiv (r₂, finProdFinEquiv (s₂, a₂)) := fun s₂ a₂ => heIn_gen r₂ a₂ s₂
    simp only [ρ', Matrix.submatrix_apply, heIn1, heIn2, Finset.mul_sum, Finset.sum_mul]
    have hrhs_expand : ∀ l k,
        ∑ x₂ : Fin (dA ^ (n + 1)), ∑ x₁ : Fin (dA ^ (n + 1)),
          kronMat ((channelPower N n).kraus l) (N.kraus k) (finProdFinEquiv (t₁, b₁)) x₁ *
          ρ.mat (finProdFinEquiv (r₁, x₁)) (finProdFinEquiv (r₂, x₂)) *
          star (kronMat ((channelPower N n).kraus l) (N.kraus k) (finProdFinEquiv (t₂, b₂)) x₂) =
        ∑ a₂ : Fin dA, ∑ a₁ : Fin dA, ∑ s₂ : Fin (dA ^ n), ∑ s₁ : Fin (dA ^ n),
          N.kraus k b₁ a₁ *
          ((channelPower N n).kraus l t₁ s₁ *
           ρ.mat (finProdFinEquiv (r₁, finProdFinEquiv (s₁, a₁)))
                 (finProdFinEquiv (r₂, finProdFinEquiv (s₂, a₂))) *
           star ((channelPower N n).kraus l t₂ s₂)) *
          star (N.kraus k b₂ a₂) := by
      intro l k
      erw [← Equiv.sum_comp (finProdFinEquiv (m := dA ^ n) (n := dA))]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ s₂ a₂,
          ∑ x₁ : Fin (dA ^ (n + 1)),
            kronMat ((channelPower N n).kraus l) (N.kraus k) (finProdFinEquiv (t₁, b₁)) x₁ *
            ρ.mat (finProdFinEquiv (r₁, x₁)) (finProdFinEquiv (r₂, finProdFinEquiv (s₂, a₂))) *
            star (kronMat ((channelPower N n).kraus l) (N.kraus k) (finProdFinEquiv (t₂, b₂)) (finProdFinEquiv (s₂, a₂))) =
          ∑ a₁ : Fin dA, ∑ s₁ : Fin (dA ^ n),
            N.kraus k b₁ a₁ *
            ((channelPower N n).kraus l t₁ s₁ *
             ρ.mat (finProdFinEquiv (r₁, finProdFinEquiv (s₁, a₁)))
                   (finProdFinEquiv (r₂, finProdFinEquiv (s₂, a₂))) *
             star ((channelPower N n).kraus l t₂ s₂)) *
            star (N.kraus k b₂ a₂) := fun s₂ a₂ => by
        erw [← Equiv.sum_comp (finProdFinEquiv (m := dA ^ n) (n := dA))]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun s₁ _ => ?_
        rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, star_mul']; ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_comm]
    let K_lk (l : Fin (channelPower N n).numKraus) (k : Fin N.numKraus) :
        Matrix (Fin (dB ^ (n + 1))) (Fin (dA ^ (n + 1))) ℂ := kronMat ((channelPower N n).kraus l) (N.kraus k)
    have hrhs_term : ∀ l k,
        (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (K_lk l k) * ρ.mat *
          (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (K_lk l k))ᴴ)
          (finProdFinEquiv (r₁, finProdFinEquiv (t₁, b₁))) (finProdFinEquiv (r₂, finProdFinEquiv (t₂, b₂))) =
        ∑ a₂ : Fin dA, ∑ a₁ : Fin dA, ∑ s₂ : Fin (dA ^ n), ∑ s₁ : Fin (dA ^ n),
          N.kraus k b₁ a₁ *
          ((channelPower N n).kraus l t₁ s₁ *
           ρ.mat (finProdFinEquiv (r₁, finProdFinEquiv (s₁, a₁)))
                 (finProdFinEquiv (r₂, finProdFinEquiv (s₂, a₂))) *
           star ((channelPower N n).kraus l t₂ s₂)) *
          star (N.kraus k b₂ a₂) := fun l k => by
      have h1 := hcollapse (K_lk l k) ρ.mat r₁ r₂ (finProdFinEquiv (t₁, b₁)) (finProdFinEquiv (t₂, b₂))
      have h2 := hrhs_expand l k
      exact h1.trans h2
    have hrhs_eq :
        (∑ l : Fin (channelPower N n).numKraus, ∑ k : Fin N.numKraus,
          kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (K_lk l k) * ρ.mat *
          (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (K_lk l k))ᴴ)
          (finProdFinEquiv (r₁, finProdFinEquiv (t₁, b₁))) (finProdFinEquiv (r₂, finProdFinEquiv (t₂, b₂))) =
        ∑ l : Fin (channelPower N n).numKraus, ∑ k : Fin N.numKraus,
          ∑ a₂ : Fin dA, ∑ a₁ : Fin dA, ∑ s₂ : Fin (dA ^ n), ∑ s₁ : Fin (dA ^ n),
            N.kraus k b₁ a₁ *
            ((channelPower N n).kraus l t₁ s₁ *
             ρ.mat (finProdFinEquiv (r₁, finProdFinEquiv (s₁, a₁)))
                   (finProdFinEquiv (r₂, finProdFinEquiv (s₂, a₂))) *
             star ((channelPower N n).kraus l t₂ s₂)) *
            star (N.kraus k b₂ a₂) := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ => hrhs_term l k
    refine Eq.trans ?_ hrhs_eq.symm
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs =>
      arg 2; ext a₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a₂ _ =>
      Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun s₂ _ =>
      Finset.sum_congr rfl fun s₁ _ => by ac_rfl

/-- `P_e^{adap}(n) ≤ P_e^{par}(n)` for all `n` (when `dA > 0`). -/
lemma adaptiveError_le_parallelError {dA dB : ℕ} (hdA : 0 < dA)
    (N₀ N₁ : QuantumChannel dA dB) (n : ℕ) :
    adaptiveError N₀ N₁ n ≤ parallelError N₀ N₁ n := by
  have hdB : 0 < dB := by
    by_contra h0; push_neg at h0
    have hdb0 : dB = 0 := Nat.le_zero.mp h0
    have htp := congrFun (congrFun N₀.tracePreserving ⟨0, hdA⟩) ⟨0, hdA⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply_eq] at htp
    have : ∑ a : Fin N₀.numKraus, ∑ k : Fin dB, (N₀.kraus a)ᴴ ⟨0, hdA⟩ k * N₀.kraus a k ⟨0, hdA⟩ = 0 := by
      apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro k _
      exact absurd (lt_of_lt_of_eq k.2 hdb0) (Nat.not_lt_zero _)
    rw [this] at htp; exact zero_ne_one htp
  let init : DensityMatrix (1 * dA ^ n) :=
    ⟨((1 / ((1 * dA ^ n : ℕ) : ℝ) : ℝ) : ℂ) • 1,
     Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity),
     by
       simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, one_mul,
         Nat.cast_pow, one_div, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
       exact inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hdA.ne'))⟩
  refine le_csInf ⟨helstromError ((⟨1, one_pos, init⟩ : ParallelStrategy dA dB n).output N₀)
                                 ((⟨1, one_pos, init⟩ : ParallelStrategy dA dB n).output N₁),
                   ⟨1, one_pos, init⟩, rfl⟩ ?_
  rintro e ⟨S, rfl⟩
  obtain ⟨dOut, A, e_eq, hA⟩ := parallel_simulable_by_adaptive hdB n S.dR S.hdR S.input
  have hhel : helstromError (A.output N₀) (A.output N₁) =
      helstromError (S.output N₀) (S.output N₁) :=
    helstromError_submatrix e_eq (A.output N₀) (A.output N₁) (S.output N₀) (S.output N₁)
      (hA N₀) (hA N₁)
  rw [← hhel]
  exact csInf_le ⟨0, by rintro _ ⟨_, A', rfl⟩; exact helstromError_nonneg _ _⟩ ⟨dOut, A, rfl⟩

/-! ## Section 3: Transfer Map `Γ`, Channel Fidelities, and Lemma 1 -/

/-- The linear transfer map `Γ(X)_{l,k} = Tr(K_{0,k}† K_{1,l} X)` (Eq. 8). -/
def transferMap {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB)
    (X : Matrix (Fin dA) (Fin dA) ℂ) : Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ :=
  Matrix.of fun l k => ((N₀.kraus k)ᴴ * N₁.kraus l * X).trace

/-- The adjoint (dual) map `A(U) = ∑_{k,l} U_{kl} K_{0,k}† K_{1,l}`. -/
def dualTransferMap {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB)
    (U : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  ∑ k : Fin N₀.numKraus, ∑ l : Fin N₁.numKraus, U k l • ((N₀.kraus k)ᴴ * N₁.kraus l)

lemma transferMap_add {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB)
    (X Y : Matrix (Fin dA) (Fin dA) ℂ) :
    transferMap N₀ N₁ (X + Y) = transferMap N₀ N₁ X + transferMap N₀ N₁ Y := by
  ext l k; simp [transferMap, mul_add, Matrix.trace_add]

lemma transferMap_smul {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB)
    (c : ℂ) (X : Matrix (Fin dA) (Fin dA) ℂ) :
    transferMap N₀ N₁ (c • X) = c • transferMap N₀ N₁ X := by
  ext l k; simp [transferMap, Matrix.mul_smul, Matrix.trace_smul]

/-- Trace duality between `transferMap` and `dualTransferMap`:
    `Tr(U * Γ(X)) = Tr(A(U) * X)`. -/
lemma trace_mul_transferMap {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB)
    (U : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ)
    (X : Matrix (Fin dA) (Fin dA) ℂ) :
    (U * transferMap N₀ N₁ X).trace = (dualTransferMap N₀ N₁ U * X).trace := by
  simp only [dualTransferMap, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transferMap, Matrix.of_apply]

/-- Channel root fidelity `F(N₀, N₁)` (Eq. 7). -/
noncomputable def channelRootFidelity {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB) : ℝ :=
  sInf { f : ℝ | ∃ (dR : ℕ) (_ : 0 < dR) (u : Fin (dR * dA) → ℂ) (hu : vecNormSq u = 1),
    f = rootFidelity (applyDensity (idTensorChannel dR N₀) (pureState u hu))
                     (applyDensity (idTensorChannel dR N₁) (pureState u hu)) }

/-- Amortized root fidelity `F_A(N₀, N₁)` (Eq. 8). -/
noncomputable def amortizedRootFidelity {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB) : ℝ :=
  sInf { r : ℝ | ∃ (dR : ℕ) (_ : 0 < dR) (ρ σ : DensityMatrix (dR * dA)),
    0 < rootFidelity ρ σ ∧
    r = rootFidelity (applyDensity (idTensorChannel dR N₀) ρ)
                     (applyDensity (idTensorChannel dR N₁) σ) / rootFidelity ρ σ }

/-- Input-constrained minimum relative root fidelity `F_A(N₀, N₁; f)` (Eq. 9). -/
noncomputable def relativeRootFidelity {dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB) (f : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ (dR : ℕ) (_ : 0 < dR) (ρ σ : DensityMatrix (dR * dA)),
    f ≤ rootFidelity ρ σ ∧ 0 < rootFidelity ρ σ ∧
    r = rootFidelity (applyDensity (idTensorChannel dR N₀) ρ)
                     (applyDensity (idTensorChannel dR N₁) σ) / rootFidelity ρ σ }

/-- **Lemma 1 (Pure-Pair Transfer Identity, `lem:pure-pair`)**:
    For unit vectors `u, v ∈ ℂ^{d_R} ⊗ ℂ^{d_A}` and `Y = Tr_R(|v⟩⟨u|)`,
    `F((id_R ⊗ N₀)(|u⟩⟨u|), (id_R ⊗ N₁)(|v⟩⟨v|)) = ‖Γ(Y)‖₁`. -/
theorem purePair_transfer_identity {dR dA dB : ℕ}
    (N₀ N₁ : QuantumChannel dA dB)
    (u v : Fin (dR * dA) → ℂ) (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    rootFidelity (applyDensity (idTensorChannel dR N₀) (pureState u hu))
                 (applyDensity (idTensorChannel dR N₁) (pureState v hv)) =
    traceNorm (transferMap N₀ N₁ (partialTraceA (vecOuter v u))) := by
  let A : Matrix (Fin (dR * dB)) (Fin N₀.numKraus) ℂ :=
    Matrix.of fun i k => ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N₀.kraus k)).mulVec u) i
  let B : Matrix (Fin (dR * dB)) (Fin N₁.numKraus) ℂ :=
    Matrix.of fun i l => ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N₁.kraus l)).mulVec v) i
  have hA : A * Aᴴ = (applyDensity (idTensorChannel dR N₀) (pureState u hu)).mat := by
    ext i j
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      applyDensity, QuantumChannel.applyMat, idTensorChannel, pureState, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul']
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hB : B * Bᴴ = (applyDensity (idTensorChannel dR N₁) (pureState v hv)).mat := by
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      applyDensity, QuantumChannel.applyMat, idTensorChannel, pureState, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul']
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [rootFidelity_eq_traceNorm_purification_rect _ _ A B hA hB, ← traceNorm_conj]
  congr 1
  ext l k
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A, B, Matrix.of_apply,
    star_sum, star_mul', star_star, transferMap, Matrix.trace, Matrix.diag]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hmul_u : ∀ (r : Fin dR) (b : Fin dB),
      ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N₀.kraus k)).mulVec u) (finProdFinEquiv (r, b)) =
      ∑ a : Fin dA, N₀.kraus k b a * u (finProdFinEquiv (r, a)) := by
    intro r b
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun a _ => by rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a _
      rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul_v : ∀ (r : Fin dR) (b : Fin dB),
      ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N₁.kraus l)).mulVec v) (finProdFinEquiv (r, b)) =
      ∑ a : Fin dA, N₁.kraus l b a * v (finProdFinEquiv (r, a)) := by
    intro r b
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun a _ => by rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a _
      rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hmul_u, hmul_v, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  have hrhs :
      ∑ a₁ : Fin dA, ∑ a₂ : Fin dA, ∑ b : Fin dB,
        star (N₀.kraus k b a₁) * N₁.kraus l b a₂ * partialTraceA (vecOuter v u) a₂ a₁ =
      ∑ a₁ : Fin dA, ∑ a₂ : Fin dA, ∑ b : Fin dB, ∑ r : Fin dR,
        star (N₀.kraus k b a₁) * N₁.kraus l b a₂ *
        v (finProdFinEquiv (r, a₂)) * star (u (finProdFinEquiv (r, a₁))) := by
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [partialTraceA, vecOuter, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]; ring
  rw [hrhs]
  -- LHS: ∑ r, ∑ b, ∑ a₁, ∑ a₂; RHS: ∑ a₁, ∑ a₂, ∑ b, ∑ r
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a₁; rw [Finset.sum_comm]
    arg 2; ext r; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a₁; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a₁; arg 2; ext a₂; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by ring

/-! ## Section 4: Continuity of `traceNorm`, Attainment, and Theorem 1 (`thm:sdp`) -/

/-- Each entry of a matrix is bounded by its trace norm: `‖M i j‖ ≤ traceNorm M`. -/
lemma norm_entry_le_traceNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    ‖M i j‖ ≤ traceNorm M := by
  let E : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun a b => if a = j ∧ b = i then 1 else 0
  have htr : (E * M).trace = M i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hop : opNorm E ≤ 1 := by
    rw [opNorm_le_iff zero_le_one]
    intro x
    have hmul : vecNormSq (E.mulVec x) = ‖x i‖ ^ 2 := by
      simp only [vecNormSq, Matrix.mulVec, dotProduct, E, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        have : ∑ b : Fin m, (if a = j ∧ b = i then (1 : ℂ) else 0) * x b = 0 := by
          apply Finset.sum_eq_zero; intro b _; simp [ha]
        rw [this, norm_zero, zero_pow two_ne_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul, one_pow, one_mul]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ i)
  calc ‖M i j‖ = ‖(E * M).trace‖ := by rw [htr]
    _ ≤ opNorm E * traceNorm M := norm_trace_mul_le_opNorm_mul_traceNorm E M
    _ ≤ 1 * traceNorm M := mul_le_mul_of_nonneg_right hop (traceNorm_nonneg M)
    _ = traceNorm M := one_mul _

lemma traceNorm_sum_le {m n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin n) ℂ) :
    traceNorm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, traceNorm (f x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : traceNorm (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
      simpa using traceNorm_smul (0 : ℂ) (0 : Matrix (Fin m) (Fin n) ℂ)
    linarith
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [traceNorm_add_le (f a) (∑ x ∈ s, f x), ih]

/-- Trace of `partialTraceA (vecOuter v u)` equals `vecInner u v`. -/
lemma partialTraceA_vecOuter_trace {dR dA : ℕ} (v u : Fin (dR * dA) → ℂ) :
    (partialTraceA (vecOuter v u)).trace = vecInner u v := by
  rw [partialTraceA_trace, vecOuter_trace]

/-- Standard matrix unit `E_{i,j}`. -/
def unitMatrix {m n : ℕ} (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

private lemma traceNorm_unitMatrix {m n : ℕ} (i : Fin m) (j : Fin n) :
    traceNorm (unitMatrix i j) = 1 := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun b : Fin n => if b = j then (1 : ℂ) else 0)
  have hEE : (unitMatrix i j)ᴴ * unitMatrix i j = Dᴴ * D := by
    ext a b
    simp only [unitMatrix, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; by_cases h : a = j <;> simp [h]
      · by_cases ha : a = j
        · have hb : b ≠ j := fun h => hab (ha.trans h.symm)
          simp [ha, hb, Ne.symm hb]
        · simp [hab, ha]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [traceNorm_of_conjTranspose_mul_eq hEE, traceNorm_diagonal, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trace norm is bounded by the `ℓ₁` sum of entries: `traceNorm M ≤ ∑ i, ∑ j, ‖M i j‖`. -/
lemma traceNorm_le_sum_norm_entries {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    traceNorm M ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ := by
  have hM : M = ∑ i : Fin m, ∑ j : Fin n, M i j • unitMatrix i j := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unitMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc traceNorm M
      = traceNorm (∑ i : Fin m, ∑ j : Fin n, M i j • unitMatrix i j) := by rw [← hM]
    _ ≤ ∑ i : Fin m, traceNorm (∑ j : Fin n, M i j • unitMatrix i j) := traceNorm_sum_le _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, traceNorm (M i j • unitMatrix i j) :=
        Finset.sum_le_sum fun i _ => traceNorm_sum_le _ _
    _ = ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [traceNorm_smul, traceNorm_unitMatrix i j, mul_one]

/-- `traceNorm` is continuous on `Matrix (Fin m) (Fin n) ℂ`. -/
lemma continuous_traceNorm {m n : ℕ} : Continuous (traceNorm : Matrix (Fin m) (Fin n) ℂ → ℝ) := by
  refine Metric.continuous_iff.mpr fun M ε hε => ?_
  let C : ℝ := ((m * n : ℕ) : ℝ) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun N hN => ?_⟩
  have hdiff : |traceNorm N - traceNorm M| ≤ traceNorm (N - M) := by
    rw [abs_le]
    have h1 : traceNorm N ≤ traceNorm (N - M) + traceNorm M := by
      have := traceNorm_add_le (N - M) M; rwa [sub_add_cancel] at this
    have h2 : traceNorm M ≤ traceNorm (M - N) + traceNorm N := by
      have := traceNorm_add_le (M - N) N; rwa [sub_add_cancel] at this
    have hneg : traceNorm (M - N) = traceNorm (N - M) := by
      have h : M - N = (-1 : ℂ) • (N - M) := by ext i j; simp
      rw [h, traceNorm_smul, norm_neg, norm_one, one_mul]
    constructor <;> linarith
  have hle : traceNorm (N - M) ≤ ∑ i : Fin m, ∑ j : Fin n, ‖(N - M) i j‖ :=
    traceNorm_le_sum_norm_entries (N - M)
  have hentry : ∀ (i : Fin m) (j : Fin n), ‖(N - M) i j‖ < ε / C := fun i j => by
    have hd : dist (N i j) (M i j) ≤ dist N M := by
      calc dist (N i j) (M i j) ≤ dist (N i) (M i) := dist_le_pi_dist (N i) (M i) j
        _ ≤ dist N M := dist_le_pi_dist N M i
    rw [Matrix.sub_apply, ← dist_eq_norm]
    exact lt_of_le_of_lt hd hN
  have hsum : ∑ i : Fin m, ∑ j : Fin n, ‖(N - M) i j‖ ≤ ((m * n : ℕ) : ℝ) * (ε / C) := by
    calc ∑ i : Fin m, ∑ j : Fin n, ‖(N - M) i j‖
        ≤ ∑ _i : Fin m, ∑ _j : Fin n, (ε / C) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_of_lt (hentry i j)
      _ = ((m * n : ℕ) : ℝ) * (ε / C) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [Real.dist_eq]
  have hlt : ((m * n : ℕ) : ℝ) * (ε / C) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hC]
    have : ((m * n : ℕ) : ℝ) < C := by dsimp [C]; linarith
    nlinarith
  linarith

/-- Attainment of `inf { ‖Γ(X)‖₁ | Tr X = 1 }` in finite dimensions. -/
lemma exists_min_transferMap {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB) :
    ∃ Xstar : Matrix (Fin dA) (Fin dA) ℂ, Xstar.trace = 1 ∧
      ∀ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 →
        traceNorm (transferMap N₀ N₁ Xstar) ≤ traceNorm (transferMap N₀ N₁ X) := by
  let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℂ))) • (1 : Matrix (Fin dA) (Fin dA) ℂ)
  have hX₀ : X₀.trace = 1 := by
    simp [X₀, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]
  let Γlin : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ :=
    { toFun := transferMap N₀ N₁
      map_add' := transferMap_add N₀ N₁
      map_smul' := transferMap_smul N₀ N₁ }
  let kerTr : Submodule ℂ (Matrix (Fin dA) (Fin dA) ℂ) :=
    LinearMap.ker (Matrix.traceLinearMap (Fin dA) ℂ ℂ)
  let L : Submodule ℂ (Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ) := kerTr.map Γlin
  have hL_closed : IsClosed (L : Set (Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ)) :=
    Submodule.closed_of_finiteDimensional L
  let S : Set (Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ) :=
    { M | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧ M = transferMap N₀ N₁ X }
  have hS_eq : S = (fun M => M - transferMap N₀ N₁ X₀) ⁻¹' (L : Set _) := by
    ext M
    simp only [S, Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, L, Submodule.mem_map,
      kerTr, LinearMap.mem_ker, Matrix.traceLinearMap_apply, Γlin, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨X - X₀, by rw [Matrix.trace_sub, hX, hX₀, sub_self], ?_⟩
      have : X = (X - X₀) + X₀ := by abel
      conv_rhs => rw [this, transferMap_add]
      abel
    · rintro ⟨Z, hZ, hMZ⟩
      refine ⟨Z + X₀, by rw [Matrix.trace_add, hZ, hX₀, zero_add], ?_⟩
      rw [transferMap_add, hMZ, sub_add_cancel]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact hL_closed.preimage (continuous_id.sub continuous_const)
  let R : ℝ := traceNorm (transferMap N₀ N₁ X₀) + 1
  let K : Set (Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ) := S ∩ { M | traceNorm M ≤ R }
  have hK_closed : IsClosed K :=
    hS_closed.inter (isClosed_le continuous_traceNorm continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun M hM => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hR0 : 0 ≤ R := by dsimp [R]; linarith [traceNorm_nonneg (transferMap N₀ N₁ X₀)]
    rw [Matrix.norm_le_iff hR0]
    intro i j
    exact (norm_entry_le_traceNorm M i j).trans hM.2
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨transferMap N₀ N₁ X₀, ⟨X₀, hX₀, rfl⟩, by dsimp [R]; linarith⟩
  obtain ⟨Mstar, hMstar_mem, hMstar_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_traceNorm.continuousOn
  obtain ⟨Xstar, hXstar_tr, rfl⟩ := hMstar_mem.1
  refine ⟨Xstar, hXstar_tr, fun X hX => ?_⟩
  by_cases hle : traceNorm (transferMap N₀ N₁ X) ≤ R
  · exact hMstar_min ⟨⟨X, hX, rfl⟩, hle⟩
  · push_neg at hle
    have h0 : traceNorm (transferMap N₀ N₁ Xstar) ≤ traceNorm (transferMap N₀ N₁ X₀) :=
      hMstar_min ⟨⟨X₀, hX₀, rfl⟩, by dsimp [R]; linarith⟩
    dsimp [R] at hle; linarith

/-- SVD purification realization for any trace-one matrix `X` with reference dimension `dR = dA`. -/
lemma svd_purification_realize {dA : ℕ} (X : Matrix (Fin dA) (Fin dA) ℂ) (hX : X.trace = 1) :
    ∃ (u v : Fin (dA * dA) → ℂ) (hu : vecNormSq u = 1) (hv : vecNormSq v = 1),
      0 < traceNorm X ∧
      partialTraceA (vecOuter v u) = ((1 / traceNorm X : ℝ) : ℂ) • X ∧
      rootFidelity (pureState u hu) (pureState v hv) = 1 / traceNorm X := by
  have hm_ge : 1 ≤ traceNorm X := by
    have h1 := abs_trace_le_traceNorm X; rw [hX, norm_one] at h1; exact h1
  have hm_pos : 0 < traceNorm X := by linarith
  obtain ⟨s, u_s, v_s, hs, hv_orth, _, hu_orth, _, hsvd, hsum_s⟩ := matrix_svd X
  let u : Fin (dA * dA) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    (Real.sqrt (s p.1 / traceNorm X) : ℂ) * v_s p.1 p.2
  let v : Fin (dA * dA) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    (Real.sqrt (s p.1 / traceNorm X) : ℂ) * u_s p.1 p.2
  have hu : vecNormSq u = 1 := by
    unfold vecNormSq
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ i : Fin dA, ∑ a : Fin dA, ‖u (finProdFinEquiv (i, a))‖ ^ 2 = s i / traceNorm X := by
      intro i
      have hcol : ∑ a : Fin dA, ‖v_s i a‖ ^ 2 = 1 := by
        have h := hv_orth i i; simp only [↓reduceIte, vecInner_self] at h; exact_mod_cast h
      simp only [u, Equiv.symm_apply_apply, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (hs i) hm_pos.le)]
      rw [← Finset.mul_sum, hcol, mul_one]
    simp_rw [hterm, ← Finset.sum_div, ← hsum_s, div_self hm_pos.ne']
  have hv : vecNormSq v = 1 := by
    unfold vecNormSq
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ i : Fin dA, ∑ a : Fin dA, ‖v (finProdFinEquiv (i, a))‖ ^ 2 = s i / traceNorm X := by
      intro i
      by_cases hsi : s i = 0
      · have h0 : ∀ a : Fin dA, ‖v (finProdFinEquiv (i, a))‖ ^ 2 = 0 := fun a => by
          simp only [v, Equiv.symm_apply_apply, hsi, zero_div, Real.sqrt_zero, Complex.ofReal_zero,
            zero_mul, norm_zero, zero_pow two_ne_zero]
        simp_rw [h0, Finset.sum_const_zero, hsi, zero_div]
      · have hsi_pos : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hsi)
        have hcol : ∑ a : Fin dA, ‖u_s i a‖ ^ 2 = 1 := by
          have h := hu_orth i i hsi_pos hsi_pos; simp only [↓reduceIte, vecInner_self] at h; exact_mod_cast h
        simp only [v, Equiv.symm_apply_apply, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (hs i) hm_pos.le)]
        rw [← Finset.mul_sum, hcol, mul_one]
    simp_rw [hterm, ← Finset.sum_div, ← hsum_s, div_self hm_pos.ne']
  have hpt : partialTraceA (vecOuter v u) = ((1 / traceNorm X : ℝ) : ℂ) • X := by
    ext a b
    conv_rhs => rw [Matrix.smul_apply, smul_eq_mul]; arg 2; rw [hsvd]
    simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]
    simp only [v, u, Equiv.symm_apply_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (s i / traceNorm X) : ℂ) * (Real.sqrt (s i / traceNorm X) : ℂ) =
        ((s i / traceNorm X : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hs i) hm_pos.le)]
    have hcomm : (Real.sqrt (s i / traceNorm X) : ℂ) * u_s i a *
          ((Real.sqrt (s i / traceNorm X) : ℂ) * (starRingEnd ℂ) (v_s i b)) =
        ((Real.sqrt (s i / traceNorm X) : ℂ) * (Real.sqrt (s i / traceNorm X) : ℂ)) *
          (u_s i a * (starRingEnd ℂ) (v_s i b)) := by ring
    rw [hcomm, hsq]; simp only [Complex.ofReal_div, Complex.ofReal_inv, one_div]; ring
  have hfid : rootFidelity (pureState u hu) (pureState v hv) = 1 / traceNorm X := by
    rw [rootFidelity_pure_pure]
    have hinner : vecInner u v = ((1 / traceNorm X : ℝ) : ℂ) := by
      rw [← partialTraceA_vecOuter_trace v u, hpt, Matrix.trace_smul, hX, smul_eq_mul, mul_one]
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hm_pos.le)]
  exact ⟨u, v, hu, hv, hm_pos, hpt, hfid⟩

/-- Helper: data-processing step linking `F((id_R ⊗ N₀)(ρ), (id_R ⊗ N₁)(σ))` to `‖Γ(Tr_{R'R}(|v'⟩⟨u'|))‖₁`
    for Uhlmann purifications `u, v` of `ρ, σ`. -/
private lemma uhlmann_transfer_le {dR dA dB : ℕ} (N₀ N₁ : QuantumChannel dA dB)
    (ρ σ : DensityMatrix (dR * dA))
    (u v : Fin ((2 * (dR * dA)) * (dR * dA)) → ℂ)
    (hu_pt : partialTraceA (vecOuter u u) = ρ.mat)
    (hv_pt : partialTraceA (vecOuter v v) = σ.mat)
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    let d := dR * dA
    let e : Fin ((2 * d * dR) * dA) ≃ Fin ((2 * d) * (dR * dA)) :=
      (finProdFinEquiv.symm.trans
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            ((Equiv.refl _).prodCongr finProdFinEquiv)))).trans finProdFinEquiv
    traceNorm (transferMap N₀ N₁ (partialTraceA (vecOuter (v ∘ e) (u ∘ e)))) ≤
    rootFidelity (applyDensity (idTensorChannel dR N₀) ρ)
                 (applyDensity (idTensorChannel dR N₁) σ) := by
  intro d e
  let u' : Fin ((2 * d * dR) * dA) → ℂ := u ∘ e
  let v' : Fin ((2 * d * dR) * dA) → ℂ := v ∘ e
  have hu' : vecNormSq u' = 1 := by
    unfold vecNormSq; rw [← hu]; exact Equiv.sum_comp e (fun i => ‖u i‖ ^ 2)
  have hv' : vecNormSq v' = 1 := by
    unfold vecNormSq; rw [← hv]; exact Equiv.sum_comp e (fun i => ‖v i‖ ^ 2)
  rw [← purePair_transfer_identity N₀ N₁ u' v' hu' hv']
  let eB : Fin ((2 * d) * (dR * dB)) ≃ Fin ((2 * d * dR) * dB) :=
    (finProdFinEquiv.symm.trans
      (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          (finProdFinEquiv.prodCongr (Equiv.refl _))))).trans finProdFinEquiv
  let out₀ : DensityMatrix ((2 * d) * (dR * dB)) :=
    { mat := Matrix.submatrix (applyDensity (idTensorChannel (2 * d * dR) N₀) (pureState u' hu')).mat eB eB
      posSemidef := (applyDensity _ _).posSemidef.submatrix eB
      trace_one := by
        rw [Matrix.trace, ← (applyDensity (idTensorChannel (2 * d * dR) N₀) (pureState u' hu')).trace_one, Matrix.trace]
        exact Equiv.sum_comp eB (fun i => (applyDensity (idTensorChannel (2 * d * dR) N₀) (pureState u' hu')).mat i i) }
  let out₁ : DensityMatrix ((2 * d) * (dR * dB)) :=
    { mat := Matrix.submatrix (applyDensity (idTensorChannel (2 * d * dR) N₁) (pureState v' hv')).mat eB eB
      posSemidef := (applyDensity _ _).posSemidef.submatrix eB
      trace_one := by
        rw [Matrix.trace, ← (applyDensity (idTensorChannel (2 * d * dR) N₁) (pureState v' hv')).trace_one, Matrix.trace]
        exact Equiv.sum_comp eB (fun i => (applyDensity (idTensorChannel (2 * d * dR) N₁) (pureState v' hv')).mat i i) }
  have hfid_eq : rootFidelity (applyDensity (idTensorChannel (2 * d * dR) N₀) (pureState u' hu'))
                              (applyDensity (idTensorChannel (2 * d * dR) N₁) (pureState v' hv')) =
                 rootFidelity out₀ out₁ := by
    let U : Matrix (Fin ((2 * d) * (dR * dB))) (Fin ((2 * d * dR) * dB)) ℂ :=
      Matrix.of fun i j => if eB i = j then 1 else 0
    have hUL : Uᴴ * U = 1 := by
      ext i j
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eB.symm i)]
      · by_cases h : i = j <;> simp [h]
      · intro k _ hk; have : eB k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply]); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsub : ∀ (M : Matrix (Fin ((2 * d * dR) * dB)) (Fin ((2 * d * dR) * dB)) ℂ),
        Matrix.submatrix M eB eB = U * M * Uᴴ := fun M => by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, U, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (eB j)]
      · rw [Finset.sum_eq_single (eB i)]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsq₀ : CFC.sqrt (applyDensity (idTensorChannel (2 * d * dR) N₀) (pureState u' hu')).mat *
        (CFC.sqrt (applyDensity (idTensorChannel (2 * d * dR) N₀) (pureState u' hu')).mat)ᴴ =
        (applyDensity (idTensorChannel (2 * d * dR) N₀) (pureState u' hu')).mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (applyDensity _ _).posSemidef)]
    have hsq₁ : CFC.sqrt (applyDensity (idTensorChannel (2 * d * dR) N₁) (pureState v' hv')).mat *
        (CFC.sqrt (applyDensity (idTensorChannel (2 * d * dR) N₁) (pureState v' hv')).mat)ᴴ =
        (applyDensity (idTensorChannel (2 * d * dR) N₁) (pureState v' hv')).mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (applyDensity _ _).posSemidef)]
    have hout₀ : (U * CFC.sqrt (applyDensity (idTensorChannel (2 * d * dR) N₀) (pureState u' hu')).mat) *
        (U * CFC.sqrt (applyDensity (idTensorChannel (2 * d * dR) N₀) (pureState u' hu')).mat)ᴴ = out₀.mat := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt _), hsq₀, ← Matrix.mul_assoc]
      exact (hsub _).symm
    have hout₁ : (U * CFC.sqrt (applyDensity (idTensorChannel (2 * d * dR) N₁) (pureState v' hv')).mat) *
        (U * CFC.sqrt (applyDensity (idTensorChannel (2 * d * dR) N₁) (pureState v' hv')).mat)ᴴ = out₁.mat := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt _), hsq₁, ← Matrix.mul_assoc]
      exact (hsub _).symm
    rw [rootFidelity_eq_traceNorm_purification out₀ out₁ _ _ hout₀ hout₁,
        rootFidelity_eq_traceNorm_purification _ _ _ _ hsq₀ hsq₁]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUL, Matrix.one_mul]
  have hpt_out : ∀ (N : QuantumChannel dA dB) (w : Fin ((2 * d) * (dR * dA)) → ℂ)
      (hw : vecNormSq w = 1) (τ : DensityMatrix (dR * dA))
      (hpur : partialTraceA (vecOuter w w) = τ.mat),
      partialTraceA (Matrix.submatrix (applyDensity (idTensorChannel (2 * d * dR) N)
        (pureState (w ∘ e) (by show ∑ i, ‖w (e i)‖ ^ 2 = 1; rw [← hw]; exact Equiv.sum_comp e (fun i => ‖w i‖ ^ 2)))).mat eB eB) =
      (applyDensity (idTensorChannel dR N) τ).mat := by
    intro N w hw τ hpur
    ext i j
    obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, i = finProdFinEquiv (r₁, b₁) :=
      ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
    obtain ⟨r₂, b₂, rfl⟩ : ∃ r₂ b₂, j = finProdFinEquiv (r₂, b₂) :=
      ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
    simp only [partialTraceA, Matrix.of_apply, Matrix.submatrix_apply, applyDensity,
      QuantumChannel.applyMat, idTensorChannel, pureState, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, vecOuter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrhs_k :
        ∑ x : Fin (dR * dA),
          (∑ y : Fin (dR * dA),
            kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N.kraus k) (finProdFinEquiv (r₁, b₁)) y *
            τ.mat y x) *
          star (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N.kraus k) (finProdFinEquiv (r₂, b₂)) x) =
        ∑ a₂ : Fin dA, ∑ a₁ : Fin dA,
          N.kraus k b₁ a₁ * τ.mat (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) *
          star (N.kraus k b₂ a₂) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => by rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
        · intro r _ hr; apply Finset.sum_eq_zero; intro a₁ _
          rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hr), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr; apply Finset.sum_eq_zero; intro a₂ _
        rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hr), zero_mul, star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs_k, ← hpur]
    have hlhs_q : ∀ q : Fin (2 * d),
        ∑ x : Fin ((2 * d * dR) * dA),
          (∑ y : Fin ((2 * d * dR) * dA),
            kronMat (1 : Matrix (Fin (2 * d * dR)) (Fin (2 * d * dR)) ℂ) (N.kraus k)
              (eB (finProdFinEquiv (q, finProdFinEquiv (r₁, b₁)))) y *
            (w (e y) * star (w (e x)))) *
          star (kronMat (1 : Matrix (Fin (2 * d * dR)) (Fin (2 * d * dR)) ℂ) (N.kraus k)
            (eB (finProdFinEquiv (q, finProdFinEquiv (r₂, b₂)))) x) =
        ∑ a₂ : Fin dA, ∑ a₁ : Fin dA,
          N.kraus k b₁ a₁ *
          (w (finProdFinEquiv (q, finProdFinEquiv (r₁, a₁))) *
           star (w (finProdFinEquiv (q, finProdFinEquiv (r₂, a₂))))) *
          star (N.kraus k b₂ a₂) := by
      intro q
      have heB1 : eB (finProdFinEquiv (q, finProdFinEquiv (r₁, b₁))) =
          finProdFinEquiv (finProdFinEquiv (q, r₁), b₁) := by simp [eB]
      have heB2 : eB (finProdFinEquiv (q, finProdFinEquiv (r₂, b₂))) =
          finProdFinEquiv (finProdFinEquiv (q, r₂), b₂) := by simp [eB]
      rw [heB1, heB2, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
        Finset.sum_eq_single (finProdFinEquiv (q, r₂))]
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
          Finset.sum_eq_single (finProdFinEquiv (q, r₁))]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
          have he1 : e (finProdFinEquiv (finProdFinEquiv (q, r₁), a₁)) =
              finProdFinEquiv (q, finProdFinEquiv (r₁, a₁)) := by simp [e]
          have he2 : e (finProdFinEquiv (finProdFinEquiv (q, r₂), a₂)) =
              finProdFinEquiv (q, finProdFinEquiv (r₂, a₂)) := by simp [e]
          rw [he1, he2]
        · intro qr _ hqr; apply Finset.sum_eq_zero; intro a₁ _
          rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hqr), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro qr _ hqr; apply Finset.sum_eq_zero; intro a₂ _
        rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hqr), zero_mul, star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ q : Fin (2 * d), ∑ a₂ : Fin dA, ∑ a₁ : Fin dA,
        N.kraus k b₁ a₁ *
        (w (finProdFinEquiv (q, finProdFinEquiv (r₁, a₁))) *
         star (w (finProdFinEquiv (q, finProdFinEquiv (r₂, a₂))))) *
        star (N.kraus k b₂ a₂))
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [finProdFinEquiv_eq_mk q (finProdFinEquiv (r₁, b₁)),
          finProdFinEquiv_eq_mk q (finProdFinEquiv (r₂, b₂))]
      exact hlhs_q q
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    simp only [partialTraceA, vecOuter, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]
  rw [hfid_eq]
  have hdp := rootFidelity_data_processing_partialTraceA out₀ out₁
  have h0 : (⟨partialTraceA out₀.mat, partialTraceA_posSemidef out₀.posSemidef,
      by rw [partialTraceA_trace, out₀.trace_one]⟩ : DensityMatrix (dR * dB)) =
      applyDensity (idTensorChannel dR N₀) ρ := by
    cases h : applyDensity (idTensorChannel dR N₀) ρ
    congr 1
    have hmat : partialTraceA out₀.mat = (applyDensity (idTensorChannel dR N₀) ρ).mat :=
      hpt_out N₀ u hu ρ hu_pt
    simpa [h] using hmat
  have h1 : (⟨partialTraceA out₁.mat, partialTraceA_posSemidef out₁.posSemidef,
      by rw [partialTraceA_trace, out₁.trace_one]⟩ : DensityMatrix (dR * dB)) =
      applyDensity (idTensorChannel dR N₁) σ := by
    cases h : applyDensity (idTensorChannel dR N₁) σ
    congr 1
    have hmat : partialTraceA out₁.mat = (applyDensity (idTensorChannel dR N₁) σ).mat :=
      hpt_out N₁ v hv σ hv_pt
    simpa [h] using hmat
  rwa [h0, h1] at hdp

/-- **Theorem 1(a) Primal SDP (`thm:sdp`, Eq. 10)**:
    `F_A(N₀, N₁) = min { ‖Γ(X)‖₁ : Tr X = 1 }`, attained on pure inputs with `dim R = d_A`. -/
theorem theorem1_primal {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB) :
    amortizedRootFidelity N₀ N₁ =
      sInf { r : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧ r = traceNorm (transferMap N₀ N₁ X) } ∧
    (∃ Xstar : Matrix (Fin dA) (Fin dA) ℂ, Xstar.trace = 1 ∧
      traceNorm (transferMap N₀ N₁ Xstar) = amortizedRootFidelity N₀ N₁) ∧
    (∃ (u v : Fin (dA * dA) → ℂ) (hu : vecNormSq u = 1) (hv : vecNormSq v = 1),
      0 < rootFidelity (pureState u hu) (pureState v hv) ∧
      rootFidelity (applyDensity (idTensorChannel dA N₀) (pureState u hu))
                   (applyDensity (idTensorChannel dA N₁) (pureState v hv)) /
        rootFidelity (pureState u hu) (pureState v hv) = amortizedRootFidelity N₀ N₁) := by
  obtain ⟨Xstar, hXstar_tr, hXstar_min⟩ := exists_min_transferMap hdA N₀ N₁
  let φ := traceNorm (transferMap N₀ N₁ Xstar)
  have hS_inf : sInf { r : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
      r = traceNorm (transferMap N₀ N₁ X) } = φ := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨X, _, rfl⟩; exact traceNorm_nonneg _⟩ ⟨Xstar, hXstar_tr, rfl⟩
    · refine le_csInf ⟨φ, Xstar, hXstar_tr, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩; exact hXstar_min X hX
  have hlb : ∀ (dR : ℕ) (_ : 0 < dR) (ρ σ : DensityMatrix (dR * dA)),
      0 < rootFidelity ρ σ →
      φ ≤ rootFidelity (applyDensity (idTensorChannel dR N₀) ρ)
                       (applyDensity (idTensorChannel dR N₁) σ) / rootFidelity ρ σ := by
    intro dR _ ρ σ hz
    let d := dR * dA
    obtain ⟨u, v, hu_pt, hv_pt, hu, hv, huv⟩ := uhlmann_exists ρ σ
    let e : Fin ((2 * d * dR) * dA) ≃ Fin ((2 * d) * (dR * dA)) :=
      (finProdFinEquiv.symm.trans
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            ((Equiv.refl _).prodCongr finProdFinEquiv)))).trans finProdFinEquiv
    have hdp := uhlmann_transfer_le N₀ N₁ ρ σ u v hu_pt hv_pt hu hv
    let Y := partialTraceA (vecOuter (v ∘ e) (u ∘ e))
    have htrY : Y.trace = (rootFidelity ρ σ : ℂ) := by
      have h1 : Y.trace = vecInner (u ∘ e) (v ∘ e) := partialTraceA_vecOuter_trace (v ∘ e) (u ∘ e)
      rw [h1]
      have h2 : vecInner (u ∘ e) (v ∘ e) = vecInner u v :=
        Equiv.sum_comp e (fun i => star (u i) * v i)
      rw [h2, huv]
    have hnormY : ‖Y.trace‖ = rootFidelity ρ σ := by
      rw [htrY, Complex.norm_real, Real.norm_of_nonneg hz.le]
    have htrY_ne : Y.trace ≠ 0 := by intro h0; rw [h0, norm_zero] at hnormY; linarith
    let X : Matrix (Fin dA) (Fin dA) ℂ := (Y.trace)⁻¹ • Y
    have hX_tr : X.trace = 1 := by rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htrY_ne]
    have hGX : traceNorm (transferMap N₀ N₁ X) = traceNorm (transferMap N₀ N₁ Y) / rootFidelity ρ σ := by
      rw [transferMap_smul, traceNorm_smul, norm_inv, hnormY, inv_mul_eq_div]
    calc φ ≤ traceNorm (transferMap N₀ N₁ X) := hXstar_min X hX_tr
      _ = traceNorm (transferMap N₀ N₁ Y) / rootFidelity ρ σ := hGX
      _ ≤ rootFidelity (applyDensity (idTensorChannel dR N₀) ρ)
                       (applyDensity (idTensorChannel dR N₁) σ) / rootFidelity ρ σ :=
          div_le_div_of_nonneg_right hdp hz.le
  obtain ⟨u, v, hu, hv, hm_pos, hpt, hfid⟩ := svd_purification_realize Xstar hXstar_tr
  have hfid_pos : 0 < rootFidelity (pureState u hu) (pureState v hv) := by rw [hfid]; exact div_pos one_pos hm_pos
  have hratio :
      rootFidelity (applyDensity (idTensorChannel dA N₀) (pureState u hu))
                   (applyDensity (idTensorChannel dA N₁) (pureState v hv)) /
        rootFidelity (pureState u hu) (pureState v hv) = φ := by
    rw [purePair_transfer_identity N₀ N₁ u v hu hv, hpt, transferMap_smul, traceNorm_smul,
      hfid, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hm_pos.le),
      mul_div_cancel_left₀ _ (div_ne_zero one_ne_zero hm_pos.ne')]
  have hFA_eq : amortizedRootFidelity N₀ N₁ = φ := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩; rintro _ ⟨_, _, ρ, σ, hz, rfl⟩; exact div_nonneg (rootFidelity_nonneg _ _) hz.le
      · exact ⟨dA, hdA, pureState u hu, pureState v hv, hfid_pos, hratio.symm⟩
    · refine le_csInf ⟨φ, dA, hdA, pureState u hu, pureState v hv, hfid_pos, hratio.symm⟩ ?_
      rintro _ ⟨dR, hdR, ρ, σ, hz, rfl⟩; exact hlb dR hdR ρ σ hz
  exact ⟨hFA_eq.trans hS_inf.symm, ⟨Xstar, hXstar_tr, hFA_eq.symm⟩,
    ⟨u, v, hu, hv, hfid_pos, hratio.trans hFA_eq.symm⟩⟩

/-- **Theorem 1(a) Channel Root Fidelity (`thm:sdp`, Eq. 13)**:
    `F(N₀, N₁) = min { ‖Γ(ρ)‖₁ : ρ ∈ D(A) }`, attained at some `ρ⋆ ∈ D(A)`. -/
theorem theorem1_channelFidelity {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB) :
    channelRootFidelity N₀ N₁ =
      sInf { r : ℝ | ∃ ρ : DensityMatrix dA, r = traceNorm (transferMap N₀ N₁ ρ.mat) } ∧
    (∃ ρstar : DensityMatrix dA,
      traceNorm (transferMap N₀ N₁ ρstar.mat) = channelRootFidelity N₀ N₁) := by
  let D : Set (Matrix (Fin dA) (Fin dA) ℂ) := { M | M.PosSemidef ∧ M.trace = 1 }
  have hD_closed : IsClosed D := by
    have hpsd : IsClosed { M : Matrix (Fin dA) (Fin dA) ℂ | M.PosSemidef } := by
      have heq : { M : Matrix (Fin dA) (Fin dA) ℂ | M.PosSemidef } =
          (⋂ i : Fin dA, ⋂ j : Fin dA, { M | star (M j i) = M i j }) ∩
          ⋂ x : Fin dA → ℂ, { M | 0 ≤ (star x ⬝ᵥ M.mulVec x).re } := by
        ext M
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec]
        constructor
        · rintro ⟨hH, hpos⟩
          exact ⟨fun i j => by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j,
            fun x => (RCLike.nonneg_iff.mp (hpos x)).1⟩
        · rintro ⟨hH, hpos⟩
          refine ⟨by ext i j; simpa [Matrix.conjTranspose_apply] using hH i j, fun x => ?_⟩
          rw [RCLike.nonneg_iff]
          refine ⟨hpos x, ?_⟩
          have hreal : star (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ M.mulVec x := by
            simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hH i j]; ring
          have := congrArg Complex.im hreal
          simp only [Complex.star_def, Complex.conj_im] at this
          change (star x ⬝ᵥ M.mulVec x).im = 0
          linarith
      rw [heq]
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
          ((continuous_apply j).comp (continuous_apply i))) ?_
      refine isClosed_iInter fun x => isClosed_le continuous_const ?_
      simp only [dotProduct, Matrix.mulVec]
      exact Complex.continuous_re.comp (continuous_finset_sum' Finset.univ _ fun i _ =>
        continuous_const.mul (continuous_finset_sum' Finset.univ _ fun j _ =>
          ((continuous_apply j).comp (continuous_apply i) : Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => M i j)).mul continuous_const))
    have htr : IsClosed { M : Matrix (Fin dA) (Fin dA) ℂ | M.trace = 1 } :=
      isClosed_eq (continuous_finset_sum' Finset.univ _ fun i _ =>
        (continuous_apply i).comp (continuous_apply i)) continuous_const
    exact hpsd.inter htr
  have hD_bdd : Bornology.IsBounded D := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun M hM => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
    intro i j
    have htn : traceNorm M = 1 := by
      rw [traceNorm_posSemidef hM.1, hM.2, Complex.one_re]
    exact (norm_entry_le_traceNorm M i j).trans htn.le
  have hD_compact : IsCompact D := Metric.isCompact_of_isClosed_isBounded hD_closed hD_bdd
  let I_norm : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
  have hI_mem : I_norm ∈ D := by
    refine ⟨Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity), ?_⟩
    simp [I_norm, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]
  have hcont : Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => traceNorm (transferMap N₀ N₁ M)) := by
    refine continuous_traceNorm.comp (continuous_pi fun l => continuous_pi fun k => ?_)
    simp only [transferMap, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_finset_sum' Finset.univ _ fun i _ =>
      continuous_finset_sum' Finset.univ _ fun j _ =>
        continuous_const.mul ((continuous_apply i).comp (continuous_apply j))
  obtain ⟨Mstar, hMstar_mem, hMstar_min⟩ := hD_compact.exists_isMinOn ⟨I_norm, hI_mem⟩ hcont.continuousOn
  let ρstar : DensityMatrix dA := ⟨Mstar, hMstar_mem.1, hMstar_mem.2⟩
  have hpur_of_density : ∀ ρ : DensityMatrix dA,
      ∃ (u : Fin (dA * dA) → ℂ) (hu : vecNormSq u = 1),
        partialTraceA (vecOuter u u) = ρ.mat := by
    intro ρ
    let S := CFC.sqrt ρ.mat
    have hS_sq : S * Sᴴ = ρ.mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self ρ.mat (Matrix.nonneg_iff_posSemidef.mpr ρ.posSemidef)]
    let u : Fin (dA * dA) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; S p.2 p.1
    have hpt : partialTraceA (vecOuter u u) = ρ.mat := by
      ext a b; rw [← hS_sq]
      simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => by
        rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]
        simp only [u, Equiv.symm_apply_apply]
    have hu : vecNormSq u = 1 := by
      have htr : (partialTraceA (vecOuter u u)).trace = (vecNormSq u : ℂ) := by rw [partialTraceA_vecOuter_trace, vecInner_self]
      rw [hpt, ρ.trace_one] at htr; exact_mod_cast htr.symm
    exact ⟨u, hu, hpt⟩
  have heq : channelRootFidelity N₀ N₁ = traceNorm (transferMap N₀ N₁ ρstar.mat) := by
    apply le_antisymm
    · obtain ⟨u, hu, hpt⟩ := hpur_of_density ρstar
      apply csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact rootFidelity_nonneg _ _⟩
      exact ⟨dA, hdA, u, hu, by rw [purePair_transfer_identity N₀ N₁ u u hu hu, hpt]⟩
    · apply le_csInf
      · obtain ⟨u, hu, _⟩ := hpur_of_density ρstar; exact ⟨_, dA, hdA, u, hu, rfl⟩
      · rintro _ ⟨dR, _, u, hu, rfl⟩
        rw [purePair_transfer_identity N₀ N₁ u u hu hu]
        exact hMstar_min ⟨partialTraceA_posSemidef (pureState u hu).posSemidef,
          by rw [partialTraceA_trace, vecOuter_trace, vecInner_self, hu, Complex.ofReal_one]⟩
  refine ⟨?_, ⟨ρstar, heq.symm⟩⟩
  rw [heq]
  apply le_antisymm
  · refine le_csInf ⟨_, ρstar, rfl⟩ ?_
    rintro _ ⟨ρ, rfl⟩; exact hMstar_min ⟨ρ.posSemidef, ρ.trace_one⟩
  · exact csInf_le ⟨0, by rintro _ ⟨ρ, rfl⟩; exact traceNorm_nonneg _⟩ ⟨ρstar, rfl⟩

/-- **Theorem 1(a) Operator-Norm Dual 1 (`thm:sdp`, Eq. 11)**:
    `F_A(N₀, N₁) = max { Re λ : ‖U‖_op ≤ 1, A(U) = λ I_A }`. -/
theorem theorem1_dual1 {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB) :
    amortizedRootFidelity N₀ N₁ =
      sSup { r : ℝ | ∃ (U : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ) (lam : ℂ),
        opNorm U ≤ 1 ∧ dualTransferMap N₀ N₁ U = lam • (1 : Matrix (Fin dA) (Fin dA) ℂ) ∧ r = lam.re } ∧
    (∃ (U : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ) (lam : ℂ),
      opNorm U ≤ 1 ∧ dualTransferMap N₀ N₁ U = lam • (1 : Matrix (Fin dA) (Fin dA) ℂ) ∧
      lam.re = amortizedRootFidelity N₀ N₁) := by
  obtain ⟨hprimal, ⟨Xstar, hXstar_tr, hXstar_eq⟩, _⟩ := theorem1_primal hdA N₀ N₁
  set φ := amortizedRootFidelity N₀ N₁
  have hweak : ∀ (U : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ) (lam : ℂ),
      opNorm U ≤ 1 → dualTransferMap N₀ N₁ U = lam • (1 : Matrix (Fin dA) (Fin dA) ℂ) →
      lam.re ≤ φ := by
    intro U lam hU hAU
    have htr : (U * transferMap N₀ N₁ Xstar).trace = lam := by
      rw [trace_mul_transferMap, hAU, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        hXstar_tr, smul_eq_mul, mul_one]
    calc lam.re ≤ ‖lam‖ := Complex.re_le_norm lam
      _ = ‖(U * transferMap N₀ N₁ Xstar).trace‖ := by rw [htr]
      _ ≤ opNorm U * traceNorm (transferMap N₀ N₁ Xstar) :=
          norm_trace_mul_le_opNorm_mul_traceNorm U _
      _ ≤ 1 * φ := by
          rw [hXstar_eq]
          exact mul_le_mul_of_nonneg_right hU (hXstar_eq ▸ traceNorm_nonneg _)
      _ = φ := one_mul _
  have hstrong : ∃ (U : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ) (lam : ℂ),
      opNorm U ≤ 1 ∧ dualTransferMap N₀ N₁ U = lam • (1 : Matrix (Fin dA) (Fin dA) ℂ) ∧
      lam.re = φ := by
    have hφ_nonneg : 0 ≤ φ := hXstar_eq ▸ traceNorm_nonneg _
    by_cases hφ0 : φ = 0
    · refine ⟨0, 0, ?_, by simp [dualTransferMap], by simp [hφ0]⟩
      rw [opNorm_le_iff zero_le_one]; intro x; simp [vecNormSq]; exact vecNormSq_nonneg x
    · have hφ_pos : 0 < φ := lt_of_le_of_ne hφ_nonneg (Ne.symm hφ0)
      let B : Set (Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ) := { M | traceNorm M < φ }
      let S : Set (Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ) :=
        { M | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧ M = transferMap N₀ N₁ X }
      have hB_open : IsOpen B := isOpen_lt continuous_traceNorm continuous_const
      have hB_conv : Convex ℝ B := by
        intro M₁ hM₁ M₂ hM₂ a b ha hb hab
        show traceNorm (a • M₁ + b • M₂) < φ
        have h1 : a • M₁ = (a : ℂ) • M₁ := rfl
        have h2 : b • M₂ = (b : ℂ) • M₂ := rfl
        rw [h1, h2]
        calc traceNorm ((a : ℂ) • M₁ + (b : ℂ) • M₂)
            ≤ traceNorm ((a : ℂ) • M₁) + traceNorm ((b : ℂ) • M₂) := traceNorm_add_le _ _
          _ = a * traceNorm M₁ + b * traceNorm M₂ := by
              rw [traceNorm_smul, traceNorm_smul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ < a * φ + b * φ := by
              by_cases ha0 : a = 0
              · subst ha0; have hb1 : b = 1 := by linarith
                subst hb1; linarith [show traceNorm M₂ < φ from hM₂]
              · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                have hlt1 : a * traceNorm M₁ < a * φ := mul_lt_mul_of_pos_left hM₁ ha_pos
                have hle2 : b * traceNorm M₂ ≤ b * φ := mul_le_mul_of_nonneg_left (le_of_lt hM₂) hb
                linarith
          _ = φ := by rw [← add_mul, hab, one_mul]
      have hS_conv : Convex ℝ S := by
        rintro _ ⟨X₁, hX₁, rfl⟩ _ ⟨X₂, hX₂, rfl⟩ a b _ _ hab
        refine ⟨(a : ℂ) • X₁ + (b : ℂ) • X₂, ?_, ?_⟩
        · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX₁, hX₂]
          simp only [smul_eq_mul, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
        · rw [transferMap_add, transferMap_smul, transferMap_smul]; rfl
      have hdisj : Disjoint B S := by
        rw [Set.disjoint_left]
        rintro M hMB ⟨X, hX, rfl⟩
        have hle : φ ≤ traceNorm (transferMap N₀ N₁ X) := by
          rw [hprimal]
          exact csInf_le ⟨0, by rintro _ ⟨Y, _, rfl⟩; exact traceNorm_nonneg _⟩ ⟨X, hX, rfl⟩
        linarith [show traceNorm (transferMap N₀ N₁ X) < φ from hMB]
      obtain ⟨f, c, hfB, hfS⟩ := geometric_hahn_banach_open hB_conv hB_open hS_conv hdisj
      have h0B : (0 : Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ) ∈ B := by
        show traceNorm (0 : Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ) < φ
        have : traceNorm (0 : Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ) = 0 := by
          simpa using traceNorm_smul (0 : ℂ) (0 : Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ)
        linarith
      have hc_pos : 0 < c := by have := hfB 0 h0B; rwa [map_zero] at this
      let g : Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ →ₗ[ℝ] ℝ := (φ / c) • f.toLinearMap
      have hg_le : ∀ M, g M ≤ traceNorm M := by
        intro M
        by_cases hM0 : traceNorm M = 0
        · have ht : ∀ t : ℝ, t * f M < c := fun t => by
            have hmem : t • M ∈ B := by
              show traceNorm (t • M) < φ
              have : t • M = (t : ℂ) • M := rfl
              rw [this, traceNorm_smul, hM0, mul_zero]; exact hφ_pos
            have := hfB (t • M) hmem; rwa [map_smul, smul_eq_mul] at this
          have hfM0 : f M = 0 := by
            by_contra hne
            have := ht (c / f M); rw [div_mul_cancel₀ _ hne] at this; exact lt_irrefl c this
          simp [g, hfM0, hM0]
        · have hM_pos : 0 < traceNorm M := lt_of_le_of_ne (traceNorm_nonneg M) (Ne.symm hM0)
          have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 → g M ≤ traceNorm M / (1 - ε) := by
            intro ε hε0 hε1
            let t : ℝ := (1 - ε) * φ / traceNorm M
            have ht_pos : 0 < t := div_pos (mul_pos (by linarith) hφ_pos) hM_pos
            have hmem : t • M ∈ B := by
              show traceNorm (t • M) < φ
              have : t • M = (t : ℂ) • M := rfl
              rw [this, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
              dsimp [t]; rw [div_mul_cancel₀ _ hM_pos.ne']; nlinarith
            have hlt : f (t • M) < c := hfB _ hmem
            rw [map_smul, smul_eq_mul] at hlt
            have hgM : g M = (φ / c) * f M := rfl
            rw [hgM, le_div_iff₀ (by linarith : 0 < 1 - ε)]
            have h3 : (1 - ε) * φ * f M < c * traceNorm M := by
              dsimp [t] at hlt; rwa [div_mul_eq_mul_div, div_lt_iff₀ hM_pos] at hlt
            have h4 : (φ / c) * f M * (1 - ε) < traceNorm M := by
              rw [show (φ / c) * f M * (1 - ε) = ((1 - ε) * φ * f M) / c by ring, div_lt_iff₀ hc_pos]
              linarith
            linarith
          by_contra hgt; push_neg at hgt
          let δ := g M - traceNorm M
          have hδ : 0 < δ := by linarith
          have hgM_pos : 0 < g M := by linarith
          let ε := min (1 / 2 : ℝ) (δ / (2 * g M))
          have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
          have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          have hle := hbound ε hε0 hε1
          rw [le_div_iff₀ (by linarith)] at hle
          have hmul : g M * ε ≤ δ / 2 := by
            calc g M * ε ≤ g M * (δ / (2 * g M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hgM_pos.le
              _ = δ / 2 := by field_simp
          linarith
      have hgS : ∀ M ∈ S, φ ≤ g M := fun M hM => by
        have : g M = (φ / c) * f M := rfl
        rw [this]
        have h1 := mul_le_mul_of_nonneg_left (hfS M hM) (div_nonneg hφ_pos.le hc_pos.le)
        rwa [div_mul_cancel₀ _ hc_pos.ne'] at h1
      let E (l : Fin N₁.numKraus) (k : Fin N₀.numKraus) : Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ :=
        Matrix.of fun a b => if a = l ∧ b = k then 1 else 0
      let U : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ :=
        Matrix.of fun k l => Complex.ofReal (g (E l k)) - Complex.I * Complex.ofReal (g (Complex.I • E l k))
      have hg_eq : ∀ M, g M = (U * M).trace.re := by
        intro M
        have hM : M = ∑ l : Fin N₁.numKraus, ∑ k : Fin N₀.numKraus,
            ((M l k).re • E l k + (M l k).im • (Complex.I • E l k)) := by
          ext a b
          simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, E, Matrix.of_apply]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp only [true_and, ↓reduceIte, Complex.real_smul, smul_eq_mul, mul_one]
              linear_combination -Complex.re_add_im (M a b)
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro l _ hl; apply Finset.sum_eq_zero; intro k _; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        conv_lhs => rw [hM]
        simp only [map_sum, map_add, map_smul, smul_eq_mul]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, U, Matrix.of_apply, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hU_op : opNorm U ≤ 1 := by
        rw [opNorm_le_iff zero_le_one]
        intro x
        rw [one_pow, one_mul]
        by_cases hx : vecNormSq x = 0
        · rw [vecNormSq_eq_zero_iff.mp hx]; simp [vecNormSq]
        · let y := U.mulVec x
          by_cases hy : vecNormSq y = 0
          · rw [hy]; exact vecNormSq_nonneg x
          · have hx_pos : 0 < vecNormSq x := lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm hx)
            have hy_pos : 0 < vecNormSq y := lt_of_le_of_ne (vecNormSq_nonneg y) (Ne.symm hy)
            let M : Matrix (Fin N₁.numKraus) (Fin N₀.numKraus) ℂ := vecOuter x y
            have htrM : (U * M).trace.re = vecNormSq y := by
              have htr : (U * M).trace = vecInner y y := by
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M, vecOuter,
                  Matrix.of_apply, vecInner, y, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
              rw [htr, vecInner_self, Complex.ofReal_re]
            have htnM : traceNorm M = Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq y) := by
              let u₀ : Fin N₁.numKraus → ℂ := fun i => ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) * x i
              let v₀ : Fin N₀.numKraus → ℂ := fun j => ((1 / Real.sqrt (vecNormSq y) : ℝ) : ℂ) * y j
              have hM_eq : M = ((Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq y) : ℝ) : ℂ) • vecOuter u₀ v₀ := by
                ext i j
                simp only [M, vecOuter, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, u₀, v₀,
                  star_mul', Complex.star_def, Complex.conj_ofReal]
                have h1 : (Real.sqrt (vecNormSq x) : ℂ) * ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) = 1 := by
                  rw [← Complex.ofReal_mul, mul_one_div_cancel (Real.sqrt_ne_zero'.mpr hx_pos), Complex.ofReal_one]
                have h2 : (Real.sqrt (vecNormSq y) : ℂ) * ((1 / Real.sqrt (vecNormSq y) : ℝ) : ℂ) = 1 := by
                  rw [← Complex.ofReal_mul, mul_one_div_cancel (Real.sqrt_ne_zero'.mpr hy_pos), Complex.ofReal_one]
                calc x i * star (y j)
                    = ((Real.sqrt (vecNormSq x) : ℂ) * ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ)) *
                      ((Real.sqrt (vecNormSq y) : ℂ) * ((1 / Real.sqrt (vecNormSq y) : ℝ) : ℂ)) *
                      (x i * star (y j)) := by rw [h1, h2, one_mul, one_mul]
                  _ = _ := by simp only [Complex.ofReal_mul, Complex.star_def]; ring
              have hu₀ : vecNormSq u₀ = 1 := by
                have hterm : ∀ i, ‖u₀ i‖ ^ 2 = (vecNormSq x)⁻¹ * ‖x i‖ ^ 2 := fun i => by
                  simp only [u₀, norm_mul, mul_pow, Complex.norm_real, one_div]
                  rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hx_pos.le]
                have hsum : vecNormSq u₀ = (vecNormSq x)⁻¹ * vecNormSq x := by
                  change ∑ i, ‖u₀ i‖ ^ 2 = (vecNormSq x)⁻¹ * ∑ i, ‖x i‖ ^ 2
                  simp_rw [hterm, ← Finset.mul_sum]
                rw [hsum, inv_mul_cancel₀ hx_pos.ne']
              have hv₀ : vecNormSq v₀ = 1 := by
                have hterm : ∀ j, ‖v₀ j‖ ^ 2 = (vecNormSq y)⁻¹ * ‖y j‖ ^ 2 := fun j => by
                  simp only [v₀, norm_mul, mul_pow, Complex.norm_real, one_div]
                  rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hy_pos.le]
                have hsum : vecNormSq v₀ = (vecNormSq y)⁻¹ * vecNormSq y := by
                  change ∑ j, ‖v₀ j‖ ^ 2 = (vecNormSq y)⁻¹ * ∑ j, ‖y j‖ ^ 2
                  simp_rw [hterm, ← Finset.mul_sum]
                rw [hsum, inv_mul_cancel₀ hy_pos.ne']
              have htn1 : traceNorm (vecOuter u₀ v₀) = 1 := by
                have h : (vecOuter u₀ v₀)ᴴ * vecOuter u₀ v₀ = (vecOuter v₀ v₀)ᴴ * vecOuter v₀ v₀ := by
                  ext i j
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter, Matrix.of_apply,
                    star_mul', star_star]
                  have h1 : ∑ k : Fin N₁.numKraus, star (u₀ k) * v₀ i * (u₀ k * star (v₀ j)) =
                      vecInner u₀ u₀ * (v₀ i * star (v₀ j)) := by
                    simp only [vecInner, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
                  have h2 : ∑ k : Fin N₀.numKraus, star (v₀ k) * v₀ i * (v₀ k * star (v₀ j)) =
                      vecInner v₀ v₀ * (v₀ i * star (v₀ j)) := by
                    simp only [vecInner, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
                  rw [h1, h2, vecInner_self, vecInner_self, hu₀, hv₀]
                rw [traceNorm_of_conjTranspose_mul_eq h, traceNorm_posSemidef (vecOuter_posSemidef v₀),
                  vecOuter_trace, vecInner_self, hv₀, Complex.ofReal_one, Complex.one_re]
              rw [hM_eq, traceNorm_smul, htn1, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
            have hle := hg_le M; rw [hg_eq, htrM, htnM] at hle
            have hsqrt_le : Real.sqrt (vecNormSq y) ≤ Real.sqrt (vecNormSq x) := by
              have hsq : Real.sqrt (vecNormSq y) * Real.sqrt (vecNormSq y) ≤
                  Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq y) := by rwa [Real.mul_self_sqrt hy_pos.le]
              exact le_of_mul_le_mul_right hsq (Real.sqrt_pos.mpr hy_pos)
            have := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
            rwa [Real.mul_self_sqrt hy_pos.le, Real.mul_self_sqrt hx_pos.le] at this
      have hconst : ∀ Z : Matrix (Fin dA) (Fin dA) ℂ, Z.trace = 0 →
          (dualTransferMap N₀ N₁ U * Z).trace = 0 := by
        intro Z hZ
        have hre0 : ∀ W : Matrix (Fin dA) (Fin dA) ℂ, W.trace = 0 →
            (dualTransferMap N₀ N₁ U * W).trace.re = 0 := by
          intro W hW; by_contra hne
          let t : ℝ := (φ - 1 - (dualTransferMap N₀ N₁ U * Xstar).trace.re) /
            (dualTransferMap N₀ N₁ U * W).trace.re
          let X : Matrix (Fin dA) (Fin dA) ℂ := Xstar + (t : ℂ) • W
          have hX : X.trace = 1 := by simp [X, Matrix.trace_add, Matrix.trace_smul, hXstar_tr, hW]
          have hge := hgS (transferMap N₀ N₁ X) ⟨X, hX, rfl⟩
          rw [hg_eq, trace_mul_transferMap] at hge
          have hval : (dualTransferMap N₀ N₁ U * X).trace.re = φ - 1 := by
            simp only [X, mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
              Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
            dsimp [t]; rw [div_mul_cancel₀ _ hne]; ring
          linarith
        have h1 := hre0 Z hZ
        have h2 := hre0 (Complex.I • Z) (by rw [Matrix.trace_smul, hZ, smul_zero])
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_eq_zero] at h2
        exact Complex.ext h1 h2
      let lam : ℂ := ((1 / (dA : ℂ))) * (dualTransferMap N₀ N₁ U).trace
      have hAU : dualTransferMap N₀ N₁ U = lam • (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
        let A := dualTransferMap N₀ N₁ U - lam • (1 : Matrix (Fin dA) (Fin dA) ℂ)
        have hAtr : A.trace = 0 := by
          simp only [A, lam, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
            smul_eq_mul, one_div]
          have hd : (dA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)
          field_simp [hd]; ring
        have hA_ct_tr : Aᴴ.trace = 0 := by rw [Matrix.trace_conjTranspose, hAtr, star_zero]
        have hAA : (A * Aᴴ).trace = 0 := by
          calc (A * Aᴴ).trace
              = (dualTransferMap N₀ N₁ U * Aᴴ).trace - lam * Aᴴ.trace := by
                simp [A, sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul]
            _ = 0 := by rw [hconst Aᴴ hA_ct_tr, hA_ct_tr, mul_zero, sub_zero]
        have hA0 : A = 0 := by
          ext i j
          have hsum : (A * Aᴴ).trace.re = ∑ a : Fin dA, ∑ b : Fin dA, ‖A a b‖ ^ 2 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          have h0 : ∑ a : Fin dA, ∑ b : Fin dA, ‖A a b‖ ^ 2 = 0 := by rw [← hsum, hAA, Complex.zero_re]
          have hle1 := Finset.single_le_sum (f := fun a : Fin dA => ∑ b : Fin dA, ‖A a b‖ ^ 2)
            (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖A a b‖) (Finset.mem_univ i)
          have hle2 := Finset.single_le_sum (f := fun b : Fin dA => ‖A i b‖ ^ 2)
            (fun b _ => sq_nonneg ‖A i b‖) (Finset.mem_univ j)
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A i j)])
        exact sub_eq_zero.mp hA0
      have hlam_ge : φ ≤ lam.re := by
        have hge := hgS (transferMap N₀ N₁ Xstar) ⟨Xstar, hXstar_tr, rfl⟩
        rw [hg_eq, trace_mul_transferMap, hAU, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, hXstar_tr, smul_eq_mul, mul_one] at hge
        exact hge
      exact ⟨U, lam, hU_op, hAU, le_antisymm (hweak U lam hU_op hAU) hlam_ge⟩
  obtain ⟨Ustar, lamstar, hUstar, hAUstar, hlamstar⟩ := hstrong
  refine ⟨?_, ⟨Ustar, lamstar, hUstar, hAUstar, hlamstar⟩⟩
  apply le_antisymm
  · rw [← hlamstar]
    exact le_csSup ⟨φ, by rintro _ ⟨U, lam, hU, hAU, rfl⟩; exact hweak U lam hU hAU⟩
      ⟨Ustar, lamstar, hUstar, hAUstar, rfl⟩
  · refine csSup_le ⟨lamstar.re, Ustar, lamstar, hUstar, hAUstar, rfl⟩ ?_
    rintro _ ⟨U, lam, hU, hAU, rfl⟩; exact hweak U lam hU hAU

/-- **Theorem 1(a) Operator-Norm Dual 2 (`thm:sdp`, Eq. 12)**:
    When `F_A(N₀, N₁) > 0`, `F_A(N₀, N₁) = (min { ‖M‖_op : A(M) = I_A })⁻¹`;
    and `F_A(N₀, N₁) = 0` iff `{ M : A(M) = I_A }` is empty. -/
theorem theorem1_dual2 {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB) :
    (amortizedRootFidelity N₀ N₁ = 0 ↔
      ¬ ∃ M : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ,
        dualTransferMap N₀ N₁ M = (1 : Matrix (Fin dA) (Fin dA) ℂ)) ∧
    (0 < amortizedRootFidelity N₀ N₁ →
      amortizedRootFidelity N₀ N₁ =
        (sInf { m : ℝ | ∃ M : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ,
          dualTransferMap N₀ N₁ M = (1 : Matrix (Fin dA) (Fin dA) ℂ) ∧ m = opNorm M })⁻¹ ∧
      ∃ Mstar : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ,
        dualTransferMap N₀ N₁ Mstar = (1 : Matrix (Fin dA) (Fin dA) ℂ) ∧
        (opNorm Mstar)⁻¹ = amortizedRootFidelity N₀ N₁) := by
  obtain ⟨hdual1, ⟨Ustar, lamstar, hUstar, hAUstar, hlamstar⟩⟩ := theorem1_dual1 hdA N₀ N₁
  obtain ⟨_, ⟨Xstar, hXstar_tr, hXstar_eq⟩, _⟩ := theorem1_primal hdA N₀ N₁
  set φ := amortizedRootFidelity N₀ N₁
  have hφ_nonneg : 0 ≤ φ := hXstar_eq ▸ traceNorm_nonneg _
  have hM_le : ∀ M : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ,
      dualTransferMap N₀ N₁ M = (1 : Matrix (Fin dA) (Fin dA) ℂ) →
      0 < opNorm M ∧ (opNorm M)⁻¹ ≤ φ := by
    intro M hM
    have hM_pos : 0 < opNorm M := by
      by_contra h0
      have hle : opNorm M ≤ 0 := not_lt.mp h0
      have hM0 : M = 0 := by
        ext k l
        have hvec := (opNorm_le_iff (le_refl 0)).mp hle (fun j => if j = l then 1 else 0)
        simp only [zero_pow two_ne_zero, zero_mul] at hvec
        have h1 : ‖M k l‖ ^ 2 ≤ vecNormSq (M.mulVec (fun j => if j = l then 1 else 0)) := by
          have := Finset.single_le_sum (fun i _ => sq_nonneg ‖(M.mulVec (fun j => if j = l then 1 else 0)) i‖) (Finset.mem_univ k)
          have hmk : (M.mulVec (fun j => if j = l then 1 else 0)) k = M k l := by simp [Matrix.mulVec, dotProduct]
          rwa [hmk] at this
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M k l)])
      rw [hM0] at hM
      have h10 : (0 : Matrix (Fin dA) (Fin dA) ℂ) = 1 := by simpa [dualTransferMap] using hM
      have h00 := congrFun (congrFun h10 ⟨0, hdA⟩) ⟨0, hdA⟩; simp at h00
    have htr : (M * transferMap N₀ N₁ Xstar).trace = 1 := by
      rw [trace_mul_transferMap, hM, Matrix.one_mul, hXstar_tr]
    have h1 : (1 : ℝ) ≤ opNorm M * φ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖(M * transferMap N₀ N₁ Xstar).trace‖ := by rw [htr]
        _ ≤ opNorm M * traceNorm (transferMap N₀ N₁ Xstar) := norm_trace_mul_le_opNorm_mul_traceNorm M _
        _ = opNorm M * φ := by rw [hXstar_eq]
    exact ⟨hM_pos, (inv_le_iff_one_le_mul₀ hM_pos).mpr (by linarith)⟩
  constructor
  · constructor
    · rintro hφ0 ⟨M, hM⟩
      obtain ⟨hM_pos, hle⟩ := hM_le M hM
      linarith [inv_pos.mpr hM_pos]
    · intro hno; by_contra hne
      have hφ_pos : 0 < φ := lt_of_le_of_ne hφ_nonneg (Ne.symm hne)
      have hlam_ne : lamstar ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hlamstar; linarith
      refine hno ⟨lamstar⁻¹ • Ustar, ?_⟩
      have hlin : dualTransferMap N₀ N₁ (lamstar⁻¹ • Ustar) = lamstar⁻¹ • dualTransferMap N₀ N₁ Ustar := by
        simp only [dualTransferMap, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
      rw [hlin, hAUstar, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
  · intro hφ_pos
    have hlam_ne : lamstar ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hlamstar; linarith
    have hlam_norm_ge : φ ≤ ‖lamstar‖ := hlamstar ▸ Complex.re_le_norm lamstar
    let Mstar : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ := lamstar⁻¹ • Ustar
    have hAMstar : dualTransferMap N₀ N₁ Mstar = (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
      have hlin : dualTransferMap N₀ N₁ (lamstar⁻¹ • Ustar) = lamstar⁻¹ • dualTransferMap N₀ N₁ Ustar := by
        simp only [dualTransferMap, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
      rw [hlin, hAUstar, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    have hMstar_op_le : opNorm Mstar ≤ φ⁻¹ := by
      rw [opNorm_le_iff (inv_nonneg.mpr hφ_pos.le)]
      intro x
      have hmul : vecNormSq (Mstar.mulVec x) = ‖lamstar‖⁻¹ ^ 2 * vecNormSq (Ustar.mulVec x) := by
        simp only [vecNormSq, Mstar, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul,
          mul_pow, norm_inv, ← Finset.mul_sum]
      rw [hmul]
      have hux := (opNorm_le_iff zero_le_one).mp hUstar x; rw [one_pow, one_mul] at hux
      have hinv : ‖lamstar‖⁻¹ ≤ φ⁻¹ := inv_anti₀ hφ_pos hlam_norm_ge
      have hsq : ‖lamstar‖⁻¹ ^ 2 ≤ φ⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2
      calc ‖lamstar‖⁻¹ ^ 2 * vecNormSq (Ustar.mulVec x)
          ≤ ‖lamstar‖⁻¹ ^ 2 * vecNormSq x := mul_le_mul_of_nonneg_left hux (sq_nonneg _)
        _ ≤ φ⁻¹ ^ 2 * vecNormSq x := mul_le_mul_of_nonneg_right hsq (vecNormSq_nonneg x)
    obtain ⟨hMstar_pos, hMstar_inv_le⟩ := hM_le Mstar hAMstar
    have hMstar_op_eq : opNorm Mstar = φ⁻¹ := by
      apply le_antisymm hMstar_op_le
      have := inv_anti₀ (inv_pos.mpr hMstar_pos) hMstar_inv_le; rwa [inv_inv] at this
    have hinf : sInf { m : ℝ | ∃ M : Matrix (Fin N₀.numKraus) (Fin N₁.numKraus) ℂ,
        dualTransferMap N₀ N₁ M = (1 : Matrix (Fin dA) (Fin dA) ℂ) ∧ m = opNorm M } = φ⁻¹ := by
      apply le_antisymm
      · exact csInf_le ⟨0, by rintro _ ⟨M, _, rfl⟩; exact opNorm_nonneg M⟩ ⟨Mstar, hAMstar, hMstar_op_eq.symm⟩
      · refine le_csInf ⟨φ⁻¹, Mstar, hAMstar, hMstar_op_eq.symm⟩ ?_
        rintro _ ⟨M, hM, rfl⟩
        obtain ⟨hMp, hle⟩ := hM_le M hM
        have := inv_anti₀ (inv_pos.mpr hMp) hle; rwa [inv_inv] at this
    exact ⟨by rw [hinf, inv_inv], ⟨Mstar, hAMstar, by rw [hMstar_op_eq, inv_inv]⟩⟩

/-- **Theorem 1(b) Input-Constrained Relative Root Fidelity (`thm:sdp`, Eq. 14)**:
    For every `f ∈ (0, 1]`, `F_A(N₀, N₁; f) = min { ‖Γ(X)‖₁ : Tr X = 1, ‖X‖₁ ≤ 1/f }`,
    attained on pure inputs with `dim R = d_A + 2` and exact input fidelity `f`. -/
theorem theorem1_relativeFidelity {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB)
    (f : ℝ) (hf0 : 0 < f) (hf1 : f ≤ 1) :
    relativeRootFidelity N₀ N₁ f =
      sInf { r : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ,
        X.trace = 1 ∧ traceNorm X ≤ 1 / f ∧ r = traceNorm (transferMap N₀ N₁ X) } ∧
    (∃ Xstar : Matrix (Fin dA) (Fin dA) ℂ, Xstar.trace = 1 ∧ traceNorm Xstar ≤ 1 / f ∧
      traceNorm (transferMap N₀ N₁ Xstar) = relativeRootFidelity N₀ N₁ f) ∧
    (∃ (u v : Fin ((dA + 2) * dA) → ℂ) (hu : vecNormSq u = 1) (hv : vecNormSq v = 1),
      rootFidelity (pureState u hu) (pureState v hv) = f ∧
      rootFidelity (applyDensity (idTensorChannel (dA + 2) N₀) (pureState u hu))
                   (applyDensity (idTensorChannel (dA + 2) N₁) (pureState v hv)) / f =
        relativeRootFidelity N₀ N₁ f) := by
  let K : Set (Matrix (Fin dA) (Fin dA) ℂ) := { X | X.trace = 1 ∧ traceNorm X ≤ 1 / f }
  have hK_closed : IsClosed K :=
    (isClosed_eq (continuous_finset_sum' Finset.univ _ fun i _ =>
      (continuous_apply i).comp (continuous_apply i)) continuous_const).inter
      (isClosed_le continuous_traceNorm continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 / f, fun X hX => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (div_nonneg zero_le_one hf0.le)]
    intro i j; exact (norm_entry_le_traceNorm X i j).trans hX.2
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  let I_norm : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
  have hI_mem : I_norm ∈ K := by
    have htr : I_norm.trace = 1 := by
      simp [I_norm, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]
    have htn : traceNorm I_norm = 1 := by
      rw [traceNorm_posSemidef (Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity)),
        htr, Complex.one_re]
    exact ⟨htr, by rw [htn]; exact (one_le_div hf0).mpr hf1⟩
  have hcont : Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => traceNorm (transferMap N₀ N₁ M)) := by
    refine continuous_traceNorm.comp (continuous_pi fun l => continuous_pi fun k => ?_)
    simp only [transferMap, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_finset_sum' Finset.univ _ fun i _ =>
      continuous_finset_sum' Finset.univ _ fun j _ =>
        continuous_const.mul ((continuous_apply i).comp (continuous_apply j))
  obtain ⟨Xstar, hXstar_mem, hXstar_min⟩ := hK_compact.exists_isMinOn ⟨I_norm, hI_mem⟩ hcont.continuousOn
  set φf := traceNorm (transferMap N₀ N₁ Xstar)
  obtain ⟨s, u_s, v_s, hs, hv_orth, _, hu_orth, _, hsvd, hsum_s⟩ := matrix_svd Xstar
  have hrem_nonneg : 0 ≤ 1 - f * traceNorm Xstar := by
    have := mul_le_mul_of_nonneg_left hXstar_mem.2 hf0.le
    rw [mul_one_div_cancel hf0.ne'] at this; linarith
  let e0 : Fin dA := ⟨0, hdA⟩
  let u : Fin ((dA + 2) * dA) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    if h : p.1.1 < dA then (Real.sqrt (f * s ⟨p.1.1, h⟩) : ℂ) * v_s ⟨p.1.1, h⟩ p.2
    else if p.1.1 = dA ∧ p.2 = e0 then (Real.sqrt (1 - f * traceNorm Xstar) : ℂ)
    else 0
  let v : Fin ((dA + 2) * dA) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    if h : p.1.1 < dA then (Real.sqrt (f * s ⟨p.1.1, h⟩) : ℂ) * u_s ⟨p.1.1, h⟩ p.2
    else if p.1.1 = dA + 1 ∧ p.2 = e0 then (Real.sqrt (1 - f * traceNorm Xstar) : ℂ)
    else 0
  have hu : vecNormSq u = 1 := by
    unfold vecNormSq
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsplit : ∑ i : Fin (dA + 2), ∑ a : Fin dA, ‖u (finProdFinEquiv (i, a))‖ ^ 2 =
        (∑ i : Fin dA, ∑ a : Fin dA, ‖u (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2) +
        (∑ a : Fin dA, ‖u (finProdFinEquiv (⟨dA, by omega⟩, a))‖ ^ 2) +
        (∑ a : Fin dA, ‖u (finProdFinEquiv (⟨dA + 1, by omega⟩, a))‖ ^ 2) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
    rw [hsplit]
    have h1 : ∑ i : Fin dA, ∑ a : Fin dA, ‖u (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 =
        f * traceNorm Xstar := by
      rw [hsum_s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcol : ∑ a : Fin dA, ‖v_s i a‖ ^ 2 = 1 := by
        have h := hv_orth i i; simp only [↓reduceIte, vecInner_self] at h; exact_mod_cast h
      have hterm : ∀ a : Fin dA, ‖u (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 = (f * s i) * ‖v_s i a‖ ^ 2 := fun a => by
        simp only [u, Equiv.symm_apply_apply, i.2, ↓reduceDIte, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hf0.le (hs i))]
      simp_rw [hterm, ← Finset.mul_sum, hcol, mul_one]
    have h2 : ∑ a : Fin dA, ‖u (finProdFinEquiv (⟨dA, by omega⟩, a))‖ ^ 2 = 1 - f * traceNorm Xstar := by
      rw [Finset.sum_eq_single e0]
      · simp only [u, Equiv.symm_apply_apply, lt_irrefl, ↓reduceDIte, true_and, ↓reduceIte,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrem_nonneg]
      · intro a _ ha; simp only [u, Equiv.symm_apply_apply, lt_irrefl, ↓reduceDIte, ha, and_false,
          ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h3 : ∑ a : Fin dA, ‖u (finProdFinEquiv (⟨dA + 1, by omega⟩, a))‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro a _
      simp only [u, Equiv.symm_apply_apply, show ¬ (dA + 1 < dA) by omega, ↓reduceDIte,
        show ¬ (dA + 1 = dA ∧ a = e0) by omega, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    rw [h1, h2, h3]; ring
  have hv : vecNormSq v = 1 := by
    unfold vecNormSq
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsplit : ∑ i : Fin (dA + 2), ∑ a : Fin dA, ‖v (finProdFinEquiv (i, a))‖ ^ 2 =
        (∑ i : Fin dA, ∑ a : Fin dA, ‖v (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2) +
        (∑ a : Fin dA, ‖v (finProdFinEquiv (⟨dA, by omega⟩, a))‖ ^ 2) +
        (∑ a : Fin dA, ‖v (finProdFinEquiv (⟨dA + 1, by omega⟩, a))‖ ^ 2) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
    rw [hsplit]
    have h1 : ∑ i : Fin dA, ∑ a : Fin dA, ‖v (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 =
        f * traceNorm Xstar := by
      rw [hsum_s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hsi : s i = 0
      · have h0 : ∀ a : Fin dA, ‖v (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 = 0 := fun a => by
          simp only [v, Equiv.symm_apply_apply, i.2, ↓reduceDIte, hsi, mul_zero, Real.sqrt_zero,
            Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
        simp_rw [h0, Finset.sum_const_zero, hsi, mul_zero]
      · have hsi_pos : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hsi)
        have hcol : ∑ a : Fin dA, ‖u_s i a‖ ^ 2 = 1 := by
          have h := hu_orth i i hsi_pos hsi_pos; simp only [↓reduceIte, vecInner_self] at h; exact_mod_cast h
        have hterm : ∀ a : Fin dA, ‖v (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 = (f * s i) * ‖u_s i a‖ ^ 2 := fun a => by
          simp only [v, Equiv.symm_apply_apply, i.2, ↓reduceDIte, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hf0.le (hs i))]
        simp_rw [hterm, ← Finset.mul_sum, hcol, mul_one]
    have h2 : ∑ a : Fin dA, ‖v (finProdFinEquiv (⟨dA, by omega⟩, a))‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro a _
      simp only [v, Equiv.symm_apply_apply, lt_irrefl, ↓reduceDIte,
        show ¬ (dA = dA + 1 ∧ a = e0) by omega, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    have h3 : ∑ a : Fin dA, ‖v (finProdFinEquiv (⟨dA + 1, by omega⟩, a))‖ ^ 2 = 1 - f * traceNorm Xstar := by
      rw [Finset.sum_eq_single e0]
      · simp only [v, Equiv.symm_apply_apply, show ¬ (dA + 1 < dA) by omega, ↓reduceDIte,
          true_and, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hrem_nonneg]
      · intro a _ ha; simp only [v, Equiv.symm_apply_apply, show ¬ (dA + 1 < dA) by omega, ↓reduceDIte,
          ha, and_false, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, h3]; ring
  have hpt : partialTraceA (vecOuter v u) = (f : ℂ) • Xstar := by
    ext a b
    conv_rhs => rw [hsvd]
    simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast1 : v ⟨dA * dA + a.1, by nlinarith [a.2]⟩ * star (u ⟨dA * dA + b.1, by nlinarith [b.2]⟩) = 0 := by
      rw [finProdFinEquiv_eq_mk (⟨dA, by omega⟩ : Fin (dA + 2)) a,
          finProdFinEquiv_eq_mk (⟨dA, by omega⟩ : Fin (dA + 2)) b]
      simp only [v, Equiv.symm_apply_apply, lt_irrefl, ↓reduceDIte,
        show ¬ (dA = dA + 1 ∧ a = e0) by omega, ↓reduceIte, zero_mul]
    have hlast2 : v ⟨(dA + 1) * dA + a.1, by nlinarith [a.2]⟩ * star (u ⟨(dA + 1) * dA + b.1, by nlinarith [b.2]⟩) = 0 := by
      rw [finProdFinEquiv_eq_mk (⟨dA + 1, by omega⟩ : Fin (dA + 2)) a,
          finProdFinEquiv_eq_mk (⟨dA + 1, by omega⟩ : Fin (dA + 2)) b]
      simp only [u, Equiv.symm_apply_apply, show ¬ (dA + 1 < dA) by omega, ↓reduceDIte,
        show ¬ (dA + 1 = dA ∧ b = e0) by omega, ↓reduceIte, star_zero, mul_zero]
    change (∑ i : Fin dA, v ⟨i.1 * dA + a.1, by nlinarith [i.2, a.2]⟩ * star (u ⟨i.1 * dA + b.1, by nlinarith [i.2, b.2]⟩)) +
      v ⟨dA * dA + a.1, by nlinarith [a.2]⟩ * star (u ⟨dA * dA + b.1, by nlinarith [b.2]⟩) +
      v ⟨(dA + 1) * dA + a.1, by nlinarith [a.2]⟩ * star (u ⟨(dA + 1) * dA + b.1, by nlinarith [b.2]⟩) = _
    rw [hlast1, hlast2, add_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finProdFinEquiv_eq_mk (⟨i.1, by omega⟩ : Fin (dA + 2)) a,
        finProdFinEquiv_eq_mk (⟨i.1, by omega⟩ : Fin (dA + 2)) b]
    simp only [v, u, Equiv.symm_apply_apply, i.2, ↓reduceDIte, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (f * s i) : ℂ) * (Real.sqrt (f * s i) : ℂ) = ((f * s i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hf0.le (hs i))]
    have hcomm : (Real.sqrt (f * s i) : ℂ) * u_s i a * ((Real.sqrt (f * s i) : ℂ) * (starRingEnd ℂ) (v_s i b)) =
        ((Real.sqrt (f * s i) : ℂ) * (Real.sqrt (f * s i) : ℂ)) * (u_s i a * (starRingEnd ℂ) (v_s i b)) := by ring
    rw [hcomm, hsq]; simp only [Complex.ofReal_mul]; ring
  have hfid : rootFidelity (pureState u hu) (pureState v hv) = f := by
    rw [rootFidelity_pure_pure]
    have htr : (partialTraceA (vecOuter v u)).trace = vecInner u v := partialTraceA_vecOuter_trace v u
    rw [← htr, hpt, Matrix.trace_smul, hXstar_mem.1, smul_eq_mul, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hf0.le]
  have hratio :
      rootFidelity (applyDensity (idTensorChannel (dA + 2) N₀) (pureState u hu))
                   (applyDensity (idTensorChannel (dA + 2) N₁) (pureState v hv)) / f = φf := by
    rw [purePair_transfer_identity N₀ N₁ u v hu hv, hpt, transferMap_smul, traceNorm_smul,
      Complex.norm_real, Real.norm_of_nonneg hf0.le, mul_div_cancel_left₀ _ hf0.ne']
  have hlb : ∀ (dR : ℕ) (_ : 0 < dR) (ρ σ : DensityMatrix (dR * dA)),
      f ≤ rootFidelity ρ σ → 0 < rootFidelity ρ σ →
      φf ≤ rootFidelity (applyDensity (idTensorChannel dR N₀) ρ)
                        (applyDensity (idTensorChannel dR N₁) σ) / rootFidelity ρ σ := by
    intro dR _ ρ σ hfz hz
    let d := dR * dA
    obtain ⟨u', v', hu_pt, hv_pt, hu', hv', huv'⟩ := uhlmann_exists ρ σ
    let e : Fin ((2 * d * dR) * dA) ≃ Fin ((2 * d) * (dR * dA)) :=
      (finProdFinEquiv.symm.trans
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans
            ((Equiv.refl _).prodCongr finProdFinEquiv)))).trans finProdFinEquiv
    let u'' : Fin ((2 * d * dR) * dA) → ℂ := u' ∘ e
    let v'' : Fin ((2 * d * dR) * dA) → ℂ := v' ∘ e
    have hu'' : vecNormSq u'' = 1 := by unfold vecNormSq; rw [← hu']; exact Equiv.sum_comp e (fun i => ‖u' i‖ ^ 2)
    have hv'' : vecNormSq v'' = 1 := by unfold vecNormSq; rw [← hv']; exact Equiv.sum_comp e (fun i => ‖v' i‖ ^ 2)
    let Y := partialTraceA (vecOuter v'' u'')
    have hY_tn : traceNorm Y ≤ 1 := by
      have h1 := traceNorm_partialTraceA_le (vecOuter v'' u'')
      have h2 : traceNorm (vecOuter v'' u'') = 1 := by
        have h : (vecOuter v'' u'')ᴴ * vecOuter v'' u'' = (vecOuter u'' u'')ᴴ * vecOuter u'' u'' := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter, Matrix.of_apply, star_mul', star_star]
          have ha : ∑ k, star (v'' k) * u'' i * (v'' k * star (u'' j)) = vecInner v'' v'' * (u'' i * star (u'' j)) := by
            simp only [vecInner, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          have hb : ∑ k, star (u'' k) * u'' i * (u'' k * star (u'' j)) = vecInner u'' u'' * (u'' i * star (u'' j)) := by
            simp only [vecInner, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [ha, hb, vecInner_self, vecInner_self, hu'', hv'']
        rw [traceNorm_of_conjTranspose_mul_eq h, traceNorm_posSemidef (vecOuter_posSemidef u''),
          vecOuter_trace, vecInner_self, hu'', Complex.ofReal_one, Complex.one_re]
      exact h1.trans h2.le
    have htrY : Y.trace = (rootFidelity ρ σ : ℂ) := by
      have h1 : Y.trace = vecInner u'' v'' := partialTraceA_vecOuter_trace v'' u''
      rw [h1, show vecInner u'' v'' = vecInner u' v' from Equiv.sum_comp e (fun i => star (u' i) * v' i), huv']
    have hnormY : ‖Y.trace‖ = rootFidelity ρ σ := by
      rw [htrY, Complex.norm_real, Real.norm_of_nonneg hz.le]
    have htrY_ne : Y.trace ≠ 0 := by intro h0; rw [h0, norm_zero] at hnormY; linarith
    let X : Matrix (Fin dA) (Fin dA) ℂ := (Y.trace)⁻¹ • Y
    have hX_mem : X ∈ K := by
      refine ⟨by rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htrY_ne], ?_⟩
      rw [traceNorm_smul, norm_inv, hnormY, inv_mul_eq_div]
      calc traceNorm Y / rootFidelity ρ σ ≤ 1 / rootFidelity ρ σ := div_le_div_of_nonneg_right hY_tn hz.le
        _ ≤ 1 / f := one_div_le_one_div_of_le hf0 hfz
    have hGX : traceNorm (transferMap N₀ N₁ X) = traceNorm (transferMap N₀ N₁ Y) / rootFidelity ρ σ := by
      rw [transferMap_smul, traceNorm_smul, norm_inv, hnormY, inv_mul_eq_div]
    have hdp := uhlmann_transfer_le N₀ N₁ ρ σ u' v' hu_pt hv_pt hu' hv'
    calc φf ≤ traceNorm (transferMap N₀ N₁ X) := hXstar_min hX_mem
      _ = traceNorm (transferMap N₀ N₁ Y) / rootFidelity ρ σ := hGX
      _ ≤ rootFidelity (applyDensity (idTensorChannel dR N₀) ρ)
                       (applyDensity (idTensorChannel dR N₁) σ) / rootFidelity ρ σ :=
          div_le_div_of_nonneg_right hdp hz.le
  have hrel_eq : relativeRootFidelity N₀ N₁ f = φf := by
    apply le_antisymm
    · apply csInf_le ⟨0, by rintro _ ⟨_, _, ρ, σ, _, hz, rfl⟩; exact div_nonneg (rootFidelity_nonneg _ _) hz.le⟩
      exact ⟨dA + 2, by omega, pureState u hu, pureState v hv, hfid.ge, hfid.symm ▸ hf0, by rw [hfid, hratio]⟩
    · refine le_csInf ⟨φf, dA + 2, by omega, pureState u hu, pureState v hv, hfid.ge, hfid.symm ▸ hf0, by rw [hfid, hratio]⟩ ?_
      rintro _ ⟨dR, hdR, ρ, σ, hfz, hz, rfl⟩; exact hlb dR hdR ρ σ hfz hz
  have hS_eq : sInf { r : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ,
      X.trace = 1 ∧ traceNorm X ≤ 1 / f ∧ r = traceNorm (transferMap N₀ N₁ X) } = φf := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact traceNorm_nonneg _⟩
        ⟨Xstar, hXstar_mem.1, hXstar_mem.2, rfl⟩
    · refine le_csInf ⟨φf, Xstar, hXstar_mem.1, hXstar_mem.2, rfl⟩ ?_
      rintro _ ⟨X, hXtr, hXtn, rfl⟩; exact hXstar_min ⟨hXtr, hXtn⟩
  exact ⟨hrel_eq.trans hS_eq.symm, ⟨Xstar, hXstar_mem.1, hXstar_mem.2, hrel_eq.symm⟩,
    ⟨u, v, hu, hv, hfid, hratio.trans hrel_eq.symm⟩⟩

/-- **Theorem 1(b) SDP Slater Feasibility (`thm:sdp`)**:
    At `X = I_A / d_A` and `P = Q = (‖Γ(I_A/d_A)‖_op + 1) I`, the SDP block matrix is strictly
    positive definite (`PosDef`), and `‖I_A / d_A‖₁ = 1 < 1 / f` whenever `f < 1`. -/
theorem theorem1_sdp_slater {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB) :
    let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
    let M₀ := transferMap N₀ N₁ X₀
    let c : ℝ := opNorm M₀ + 1
    X₀.trace = 1 ∧ traceNorm X₀ = 1 ∧
    (Matrix.fromBlocks ((c : ℂ) • (1 : Matrix (Fin N₁.numKraus) (Fin N₁.numKraus) ℂ)) M₀
      M₀ᴴ ((c : ℂ) • (1 : Matrix (Fin N₀.numKraus) (Fin N₀.numKraus) ℂ))).PosDef ∧
    (∀ f : ℝ, 0 < f → f < 1 → traceNorm X₀ < 1 / f) := by
  intro X₀ M₀ c
  have htr : X₀.trace = 1 := by
    simp [X₀, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]
  have htn : traceNorm X₀ = 1 := by
    rw [traceNorm_posSemidef (Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity)),
      htr, Complex.one_re]
  refine ⟨htr, htn, ?_, fun f hf0 hf1 => by rw [htn]; exact (one_lt_div hf0).mpr hf1⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hB_herm : (Matrix.fromBlocks ((c : ℂ) • (1 : Matrix (Fin N₁.numKraus) (Fin N₁.numKraus) ℂ)) M₀
      M₀ᴴ ((c : ℂ) • (1 : Matrix (Fin N₀.numKraus) (Fin N₀.numKraus) ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_conjTranspose]
    congr 1 <;> simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  refine ⟨hB_herm, fun z hz => ?_⟩
  let u : Fin N₁.numKraus → ℂ := z ∘ Sum.inl
  let v : Fin N₀.numKraus → ℂ := z ∘ Sum.inr
  have hz_pos : 0 < vecNormSq u + vecNormSq v := by
    by_contra h0
    have hle : vecNormSq u + vecNormSq v ≤ 0 := not_lt.mp h0
    have hu0 : vecNormSq u = 0 := le_antisymm (by linarith [vecNormSq_nonneg v]) (vecNormSq_nonneg u)
    have hv0 : vecNormSq v = 0 := le_antisymm (by linarith) (vecNormSq_nonneg v)
    apply hz; ext x
    cases x with
    | inl i => exact congrFun (vecNormSq_eq_zero_iff.mp hu0) i
    | inr j => exact congrFun (vecNormSq_eq_zero_iff.mp hv0) j
  have hqf : star z ⬝ᵥ (Matrix.fromBlocks ((c : ℂ) • 1) M₀ M₀ᴴ ((c : ℂ) • 1)).mulVec z =
      ((c * (vecNormSq u + vecNormSq v) + 2 * (vecInner u (M₀.mulVec v)).re : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Pi.star_apply]
    have h11 : ∑ i : Fin N₁.numKraus, star (z (Sum.inl i)) *
        ∑ i' : Fin N₁.numKraus, ((c : ℂ) * if i = i' then 1 else 0) * z (Sum.inl i') =
        (c : ℂ) * (vecNormSq u : ℂ) := by
      have : ∀ i, ∑ i' : Fin N₁.numKraus, ((c : ℂ) * if i = i' then 1 else 0) * z (Sum.inl i') =
          (c : ℂ) * u i := fun i => by
        rw [Finset.sum_eq_single i]
        · simp [u]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [this, ← vecInner_self, vecInner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [u]; ring
    have h22 : ∑ j : Fin N₀.numKraus, star (z (Sum.inr j)) *
        ∑ j' : Fin N₀.numKraus, ((c : ℂ) * if j = j' then 1 else 0) * z (Sum.inr j') =
        (c : ℂ) * (vecNormSq v : ℂ) := by
      have : ∀ j, ∑ j' : Fin N₀.numKraus, ((c : ℂ) * if j = j' then 1 else 0) * z (Sum.inr j') =
          (c : ℂ) * v j := fun j => by
        rw [Finset.sum_eq_single j]
        · simp [v]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [this, ← vecInner_self, vecInner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [v]; ring
    have h12 : ∑ i : Fin N₁.numKraus, star (z (Sum.inl i)) * ∑ j : Fin N₀.numKraus, M₀ i j * z (Sum.inr j) =
        vecInner u (M₀.mulVec v) := by simp [vecInner, Matrix.mulVec, dotProduct, u, v]
    have h21 : ∑ j : Fin N₀.numKraus, star (z (Sum.inr j)) * ∑ i : Fin N₁.numKraus, M₀ᴴ j i * z (Sum.inl i) =
        star (vecInner u (M₀.mulVec v)) := by
      simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, u, v,
        Function.comp_apply, star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h11, h22, h12, h21]
    have hadd : vecInner u (M₀.mulVec v) + star (vecInner u (M₀.mulVec v)) =
        (2 : ℂ) * ((vecInner u (M₀.mulVec v)).re : ℂ) := by apply Complex.ext <;> simp [two_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]; linear_combination hadd
  rw [hqf, RCLike.pos_iff]
  refine ⟨?_, by simp [RCLike.im_to_complex]⟩
  rw [RCLike.re_to_complex, Complex.ofReal_re]
  have hcs := vecInner_cauchy_schwarz u (M₀.mulVec v)
  have hmv := vecNormSq_mulVec_le_opNorm M₀ v
  have h1 : ‖vecInner u (M₀.mulVec v)‖ ^ 2 ≤ opNorm M₀ ^ 2 * (vecNormSq u * vecNormSq v) := by
    calc ‖vecInner u (M₀.mulVec v)‖ ^ 2
        ≤ vecNormSq u * vecNormSq (M₀.mulVec v) := hcs
      _ ≤ vecNormSq u * (opNorm M₀ ^ 2 * vecNormSq v) := mul_le_mul_of_nonneg_left hmv (vecNormSq_nonneg u)
      _ = opNorm M₀ ^ 2 * (vecNormSq u * vecNormSq v) := by ring
  have h2 : 2 * ‖vecInner u (M₀.mulVec v)‖ ≤ opNorm M₀ * (vecNormSq u + vecNormSq v) := by
    have hsq : (2 * ‖vecInner u (M₀.mulVec v)‖) ^ 2 ≤ (opNorm M₀ * (vecNormSq u + vecNormSq v)) ^ 2 := by
      have ham : 4 * (vecNormSq u * vecNormSq v) ≤ (vecNormSq u + vecNormSq v) ^ 2 := by
        nlinarith [sq_nonneg (vecNormSq u - vecNormSq v)]
      calc (2 * ‖vecInner u (M₀.mulVec v)‖) ^ 2 = 4 * ‖vecInner u (M₀.mulVec v)‖ ^ 2 := by ring
        _ ≤ 4 * (opNorm M₀ ^ 2 * (vecNormSq u * vecNormSq v)) := by linarith
        _ = opNorm M₀ ^ 2 * (4 * (vecNormSq u * vecNormSq v)) := by ring
        _ ≤ opNorm M₀ ^ 2 * (vecNormSq u + vecNormSq v) ^ 2 := mul_le_mul_of_nonneg_left ham (sq_nonneg _)
        _ = (opNorm M₀ * (vecNormSq u + vecNormSq v)) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (opNorm_nonneg M₀) hz_pos.le)
  have hre : -(vecInner u (M₀.mulVec v)).re ≤ ‖vecInner u (M₀.mulVec v)‖ := by
    have := Complex.abs_re_le_norm (vecInner u (M₀.mulVec v))
    linarith [neg_abs_le (vecInner u (M₀.mulVec v)).re]
  dsimp [c]; nlinarith

/-- **Theorem 1(c) Adaptive Converse and Finiteness Criterion (`thm:sdp`, Eq. 15)**:
    1. Every `n`-use adaptive strategy satisfies `F(ρ_n, σ_n) ≥ F_A^n`.
    2. `P_e^{adap}(n) ≥ (1/4) F_A^{2n}`.
    3. `ξ̄_adap ≤ -2 ln F_A`.
    4. `F_A = 0 ↔ I_A ∉ span_ℂ { K_{0,k}† K_{1,l} }`. -/
theorem theorem1_adaptive_converse {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB) :
    (∀ (n dOut : ℕ) (S : AdaptiveStrategy dA dB n dOut),
      (amortizedRootFidelity N₀ N₁) ^ n ≤ rootFidelity (S.output N₀) (S.output N₁)) ∧
    (∀ n : ℕ, (1 / 4 : ℝ) * (amortizedRootFidelity N₀ N₁) ^ (2 * n) ≤ adaptiveError N₀ N₁ n) ∧
    (upperAdapExponent N₀ N₁ ≤ 2 * negLogEReal (amortizedRootFidelity N₀ N₁)) ∧
    (amortizedRootFidelity N₀ N₁ = 0 ↔
      (1 : Matrix (Fin dA) (Fin dA) ℂ) ∉
        Submodule.span ℂ (Set.range fun kl : Fin N₀.numKraus × Fin N₁.numKraus =>
          (N₀.kraus kl.1)ᴴ * N₁.kraus kl.2)) := by
  set FA := amortizedRootFidelity N₀ N₁
  have hFA_nonneg : 0 ≤ FA := by
    obtain ⟨_, ⟨Xstar, _, hXstar_eq⟩, _⟩ := theorem1_primal hdA N₀ N₁
    rw [show FA = traceNorm (transferMap N₀ N₁ Xstar) from hXstar_eq.symm]
    exact traceNorm_nonneg _
  have h1 : ∀ (n dOut : ℕ) (S : AdaptiveStrategy dA dB n dOut),
      FA ^ n ≤ rootFidelity (S.output N₀) (S.output N₁) := by
    intro n dOut S
    induction S with
    | base dR hdR init =>
      simp only [AdaptiveStrategy.output, pow_zero, rootFidelity_self, le_refl]
    | step prev dR hdR prep ih =>
      rename_i m dPrev
      simp only [AdaptiveStrategy.output, pow_succ]
      let ρ' := applyDensity prep (prev.output N₀)
      let σ' := applyDensity prep (prev.output N₁)
      have hdp : rootFidelity (prev.output N₀) (prev.output N₁) ≤ rootFidelity ρ' σ' :=
        rootFidelity_data_processing_channel prep (prev.output N₀) (prev.output N₁)
      by_cases h0 : rootFidelity ρ' σ' = 0
      · have hFA0 : FA ^ m = 0 := le_antisymm (ih.trans (hdp.trans h0.le)) (pow_nonneg hFA_nonneg m)
        rw [hFA0, zero_mul]; exact rootFidelity_nonneg _ _
      · have hz : 0 < rootFidelity ρ' σ' := lt_of_le_of_ne (rootFidelity_nonneg _ _) (Ne.symm h0)
        have hstep : FA ≤ rootFidelity (applyDensity (idTensorChannel dR N₀) ρ')
                                       (applyDensity (idTensorChannel dR N₁) σ') / rootFidelity ρ' σ' :=
          csInf_le ⟨0, by rintro _ ⟨_, _, ρ, σ, hpos, rfl⟩; exact div_nonneg (rootFidelity_nonneg _ _) hpos.le⟩
            ⟨dR, hdR, ρ', σ', hz, rfl⟩
        have hmul := (le_div_iff₀ hz).mp hstep
        calc FA ^ m * FA = FA * FA ^ m := mul_comm _ _
          _ ≤ FA * rootFidelity ρ' σ' := mul_le_mul_of_nonneg_left (ih.trans hdp) hFA_nonneg
          _ ≤ _ := hmul
  have h2 : ∀ n : ℕ, (1 / 4 : ℝ) * FA ^ (2 * n) ≤ adaptiveError N₀ N₁ n := by
    intro n
    have hne : ∃ dOut, Nonempty (AdaptiveStrategy dA dB n dOut) := by
      let init1 : DensityMatrix 1 := ⟨1, Matrix.PosSemidef.one, by simp⟩
      have hmk : ∀ k : ℕ, ∃ (dOut : ℕ) (_ : AdaptiveStrategy dA dB k dOut), 0 < dOut := by
        intro k
        induction k with
        | zero => exact ⟨1, AdaptiveStrategy.base 1 one_pos init1, one_pos⟩
        | succ k ihk =>
          obtain ⟨dPrev, Sprev, hpos⟩ := ihk
          let prep0 : QuantumChannel dPrev (1 * dA) :=
            { numKraus := dPrev
              kraus := fun j => Matrix.of fun i l => if i.1 = 0 ∧ l = j then 1 else 0
              tracePreserving := by
                ext a b
                simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Matrix.of_apply, Matrix.one_apply]
                rw [Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (1 * dA))]
                  · by_cases h : a = b <;> simp [h, Ne.symm]
                  · intro i _ hi; have : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0); simp [this]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro j _ hj; apply Finset.sum_eq_zero; intro i _; simp [Ne.symm hj]
                · intro h; exact absurd (Finset.mem_univ _) h }
          have hdB : 0 < dB := by
            by_contra h0; push_neg at h0
            have hdb0 : dB = 0 := Nat.le_zero.mp h0
            have htp := congrFun (congrFun N₀.tracePreserving ⟨0, hdA⟩) ⟨0, hdA⟩
            simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply_eq] at htp
            have : ∑ a : Fin N₀.numKraus, ∑ k : Fin dB, (N₀.kraus a)ᴴ ⟨0, hdA⟩ k * N₀.kraus a k ⟨0, hdA⟩ = 0 := by
              apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro k _
              exact absurd (lt_of_lt_of_eq k.2 hdb0) (Nat.not_lt_zero _)
            rw [this] at htp; exact zero_ne_one htp
          exact ⟨1 * dB, AdaptiveStrategy.step Sprev 1 one_pos prep0, by omega⟩
      obtain ⟨dOut, S, _⟩ := hmk n; exact ⟨dOut, ⟨S⟩⟩
    obtain ⟨dOut0, ⟨S0⟩⟩ := hne
    refine le_csInf ⟨helstromError (S0.output N₀) (S0.output N₁), dOut0, S0, rfl⟩ ?_
    rintro _ ⟨dOut, S, rfl⟩
    have hf := h1 n dOut S
    have hfvg := (fuchs_van_de_graaf (S.output N₀) (S.output N₁)).1.trans
      (fuchs_van_de_graaf (S.output N₀) (S.output N₁)).2.1
    have hsq : (FA ^ n) ^ 2 ≤ (rootFidelity (S.output N₀) (S.output N₁)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hFA_nonneg n) hf 2
    rw [← pow_mul, mul_comm n 2] at hsq
    linarith
  have h3 : upperAdapExponent N₀ N₁ ≤ 2 * negLogEReal FA := by
    by_cases hFA0 : FA = 0
    · rw [hFA0, negLogEReal, if_pos le_rfl]
      rw [EReal.mul_top_of_pos (by norm_num)]; exact le_top
    · have hFA_pos : 0 < FA := lt_of_le_of_ne hFA_nonneg (Ne.symm hFA0)
      rw [negLogEReal, if_neg (not_le.mpr hFA_pos)]
      have hbound : ∀ᶠ n : ℕ in Filter.atTop,
          negLogEReal (adaptiveError N₀ N₁ n) / (n : EReal) ≤
          (((Real.log 4 / (n : ℝ) + 2 * (-Real.log FA)) : ℝ) : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have he_pos : 0 < adaptiveError N₀ N₁ n := by
          have := h2 n
          have hpos : 0 < (1 / 4 : ℝ) * FA ^ (2 * n) := by positivity
          linarith
        rw [negLogEReal, if_neg (not_le.mpr he_pos)]
        have hlog : Real.log ((1 / 4 : ℝ) * FA ^ (2 * n)) ≤ Real.log (adaptiveError N₀ N₁ n) :=
          Real.log_le_log (by positivity) (h2 n)
        rw [Real.log_mul (by norm_num) (pow_pos hFA_pos _).ne', Real.log_pow, one_div, Real.log_inv] at hlog
        have hdiv : -Real.log (adaptiveError N₀ N₁ n) / (n : ℝ) ≤ Real.log 4 / (n : ℝ) + 2 * (-Real.log FA) := by
          rw [div_le_iff₀ hn_pos]
          have h1' : (Real.log 4 / (n : ℝ) + 2 * -Real.log FA) * (n : ℝ) =
              Real.log 4 + 2 * (n : ℝ) * (-Real.log FA) := by
            rw [add_mul, div_mul_cancel₀ _ hn_pos.ne']; ring
          rw [h1']; push_cast at hlog; linarith
        have hcast_div : ((-Real.log (adaptiveError N₀ N₁ n) : ℝ) : EReal) / (n : EReal) =
            (((-Real.log (adaptiveError N₀ N₁ n) / (n : ℝ)) : ℝ) : EReal) := by
          rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div]
        rw [hcast_div]; exact EReal.coe_le_coe_iff.mpr hdiv
      have hlim_rhs : Filter.Tendsto (fun n : ℕ => (((Real.log 4 / (n : ℝ) + 2 * (-Real.log FA)) : ℝ) : EReal))
          Filter.atTop (nhds (((2 * (-Real.log FA) : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => Real.log 4 / (n : ℝ) + 2 * (-Real.log FA))
            Filter.atTop (nhds (0 + 2 * (-Real.log FA))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hls := Filter.limsup_le_limsup hbound
      rw [hlim_rhs.limsup_eq] at hls
      have h2eq : (2 : EReal) * ((-Real.log FA : ℝ) : EReal) = ((2 * (-Real.log FA) : ℝ) : EReal) := by
        rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul]
      rw [h2eq]; exact hls
  have h4 : FA = 0 ↔
      (1 : Matrix (Fin dA) (Fin dA) ℂ) ∉
        Submodule.span ℂ (Set.range fun kl : Fin N₀.numKraus × Fin N₁.numKraus =>
          (N₀.kraus kl.1)ᴴ * N₁.kraus kl.2) := by
    rw [(theorem1_dual2 hdA N₀ N₁).1]
    apply not_congr
    constructor
    · rintro ⟨M, hM⟩
      rw [← hM, dualTransferMap]
      refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ (M k l) (Submodule.subset_span ⟨(k, l), rfl⟩)
    · intro hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      refine ⟨Matrix.of fun k l => c (k, l), ?_⟩
      simp only [dualTransferMap, Matrix.of_apply]
      rw [Fintype.sum_prod_type] at hc; exact hc
  exact ⟨h1, h2, h3, h4⟩

/-! ## Section 5: Proposition 1 (`prop:iso`) -/

/-- Helper: `F_A(N₀, N₁) ≤ F(N₀, N₁)`. -/
lemma amortizedRootFidelity_le_channelRootFidelity {dA dB : ℕ} (hdA : 0 < dA)
    (N₀ N₁ : QuantumChannel dA dB) :
    amortizedRootFidelity N₀ N₁ ≤ channelRootFidelity N₀ N₁ := by
  obtain ⟨hprimal, _, _⟩ := theorem1_primal hdA N₀ N₁
  obtain ⟨_, ⟨ρstar, hρstar⟩⟩ := theorem1_channelFidelity hdA N₀ N₁
  rw [hprimal, ← hρstar]
  exact csInf_le ⟨0, by rintro _ ⟨X, _, rfl⟩; exact traceNorm_nonneg _⟩ ⟨ρstar.mat, ρstar.trace_one, rfl⟩

/-- Helper: for any single-shot input `ρ_{RA}`, using `n` i.i.d. copies yields a parallel strategy
    achieving `P_e(((id_R ⊗ N₀)(ρ))^{⊗ n}, ((id_R ⊗ N₁)(ρ))^{⊗ n})`. -/
lemma parallelError_le_iid {dA dB dR : ℕ} (hdR : 0 < dR) (N₀ N₁ : QuantumChannel dA dB)
    (ρ : DensityMatrix (dR * dA)) (n : ℕ) :
    parallelError N₀ N₁ n ≤
    helstromError (densityPower (applyDensity (idTensorChannel dR N₀) ρ) n)
                  (densityPower (applyDensity (idTensorChannel dR N₁) ρ) n) := by
  have hiid : ∀ (k : ℕ), ∃ (ρk : DensityMatrix (dR ^ k * dA ^ k))
      (e : Fin (dR ^ k * dB ^ k) ≃ Fin ((dR * dB) ^ k)),
      ∀ N : QuantumChannel dA dB,
        (applyDensity (idTensorChannel (dR ^ k) (channelPower N k)) ρk).mat =
        Matrix.submatrix (densityPower (applyDensity (idTensorChannel dR N) ρ) k).mat e e := by
    intro k
    induction k with
    | zero =>
      let ρ0 : DensityMatrix (dR ^ 0 * dA ^ 0) :=
        ⟨1, Matrix.PosSemidef.one, by
          simp only [Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, pow_zero, mul_one, nsmul_eq_mul, Nat.cast_one]⟩
      refine ⟨ρ0, finCongr (by simp), fun N => ?_⟩
      have hid : (applyDensity (idTensorChannel (dR ^ 0) (channelPower N 0)) ρ0).mat = ρ0.mat := by
        ext a b
        simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, channelPower, idChannel,
          Matrix.sum_apply]
        erw [Fin.sum_univ_one]
        have h1 : kronMat (1 : Matrix (Fin (dR ^ 0)) (Fin (dR ^ 0)) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := kronMat_one (dR ^ 0) 1
        erw [h1, Matrix.conjTranspose_one]
        exact congrFun (congrFun (by rw [Matrix.one_mul, Matrix.mul_one] : (1 : Matrix (Fin (dR ^ 0 * dA ^ 0)) (Fin (dR ^ 0 * dA ^ 0)) ℂ) * ρ0.mat * 1 = ρ0.mat) a) b
      rw [hid]
      ext i j
      have hdim : dR ^ 0 * dB ^ 0 = 1 := by simp
      have h0 : 0 < dR ^ 0 * dB ^ 0 := by omega
      have hi : i = ⟨0, h0⟩ := Fin.ext (Nat.lt_one_iff.mp (hdim ▸ i.2))
      have hj : j = ⟨0, h0⟩ := Fin.ext (Nat.lt_one_iff.mp (hdim ▸ j.2))
      subst hi hj
      change (1 : Matrix (Fin (dR ^ 0 * dA ^ 0)) (Fin (dR ^ 0 * dA ^ 0)) ℂ) ⟨0, by simp⟩ ⟨0, by simp⟩ =
        (Matrix.submatrix (1 : Matrix (Fin ((dR * dB) ^ 0)) (Fin ((dR * dB) ^ 0)) ℂ)
          (finCongr (by simp)) (finCongr (by simp))) ⟨0, h0⟩ ⟨0, h0⟩
      rw [Matrix.submatrix_apply, Matrix.one_apply_eq, Matrix.one_apply_eq]
    | succ k ih =>
      obtain ⟨ρk, ek, hk⟩ := ih
      let eIn : Fin (dR ^ (k + 1) * dA ^ (k + 1)) ≃ Fin ((dR ^ k * dA ^ k) * (dR * dA)) :=
        (finProdFinEquiv.symm.trans
          ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
            (((Equiv.prodAssoc _ _ _).trans
              ((Equiv.refl _).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
                (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
                  (Equiv.prodAssoc _ _ _))))).trans
              ((Equiv.prodAssoc _ _ _).symm.trans
                (finProdFinEquiv.prodCongr finProdFinEquiv))))).trans finProdFinEquiv
      let eOut : Fin (dR ^ (k + 1) * dB ^ (k + 1)) ≃ Fin ((dR * dB) ^ (k + 1)) :=
        (finProdFinEquiv.symm.trans
          ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
            (((Equiv.prodAssoc _ _ _).trans
              ((Equiv.refl _).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
                (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
                  (Equiv.prodAssoc _ _ _))))).trans
              ((Equiv.prodAssoc _ _ _).symm.trans
                ((finProdFinEquiv.trans ek).prodCongr finProdFinEquiv))))).trans finProdFinEquiv
      let ρ' : DensityMatrix (dR ^ (k + 1) * dA ^ (k + 1)) :=
        { mat := Matrix.submatrix (tensorDensity ρk ρ).mat eIn eIn
          posSemidef := (tensorDensity ρk ρ).posSemidef.submatrix eIn
          trace_one := by
            rw [Matrix.trace, ← (tensorDensity ρk ρ).trace_one, Matrix.trace]
            exact Equiv.sum_comp eIn (fun i => (tensorDensity ρk ρ).mat i i) }
      refine ⟨ρ', eOut, fun N => ?_⟩
      ext i j
      obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, i = finProdFinEquiv (r₁, b₁) :=
        ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
      obtain ⟨r₁k, r₁s, rfl⟩ : ∃ r₁k r₁s, r₁ = finProdFinEquiv (r₁k, r₁s) :=
        ⟨(finProdFinEquiv.symm r₁).1, (finProdFinEquiv.symm r₁).2, (finProdFinEquiv.apply_symm_apply r₁).symm⟩
      obtain ⟨b₁k, b₁s, rfl⟩ : ∃ b₁k b₁s, b₁ = finProdFinEquiv (b₁k, b₁s) :=
        ⟨(finProdFinEquiv.symm b₁).1, (finProdFinEquiv.symm b₁).2, (finProdFinEquiv.apply_symm_apply b₁).symm⟩
      obtain ⟨r₂, b₂, rfl⟩ : ∃ r₂ b₂, j = finProdFinEquiv (r₂, b₂) :=
        ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
      obtain ⟨r₂k, r₂s, rfl⟩ : ∃ r₂k r₂s, r₂ = finProdFinEquiv (r₂k, r₂s) :=
        ⟨(finProdFinEquiv.symm r₂).1, (finProdFinEquiv.symm r₂).2, (finProdFinEquiv.apply_symm_apply r₂).symm⟩
      obtain ⟨b₂k, b₂s, rfl⟩ : ∃ b₂k b₂s, b₂ = finProdFinEquiv (b₂k, b₂s) :=
        ⟨(finProdFinEquiv.symm b₂).1, (finProdFinEquiv.symm b₂).2, (finProdFinEquiv.apply_symm_apply b₂).symm⟩
      have heOut1 : eOut (finProdFinEquiv (finProdFinEquiv (r₁k, r₁s), finProdFinEquiv (b₁k, b₁s))) =
          finProdFinEquiv (ek (finProdFinEquiv (r₁k, b₁k)), finProdFinEquiv (r₁s, b₁s)) :=
        finProdFinEquiv_interchange_apply ek r₁k r₁s b₁k b₁s
      have heOut2 : eOut (finProdFinEquiv (finProdFinEquiv (r₂k, r₂s), finProdFinEquiv (b₂k, b₂s))) =
          finProdFinEquiv (ek (finProdFinEquiv (r₂k, b₂k)), finProdFinEquiv (r₂s, b₂s)) :=
        finProdFinEquiv_interchange_apply ek r₂k r₂s b₂k b₂s
      rw [Matrix.submatrix_apply]
      erw [heOut1, heOut2]
      simp only [densityPower, tensorDensity]
      rw [kronMat_finProdFinEquiv]
      have hk_eq : (densityPower (applyDensity (idTensorChannel dR N) ρ) k).mat
            (ek (finProdFinEquiv (r₁k, b₁k))) (ek (finProdFinEquiv (r₂k, b₂k))) =
            (applyDensity (idTensorChannel (dR ^ k) (channelPower N k)) ρk).mat
            (finProdFinEquiv (r₁k, b₁k)) (finProdFinEquiv (r₂k, b₂k)) := by
        rw [hk N]; rfl
      rw [hk_eq]
      simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, channelPower, tensorChannel,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      erw [← Equiv.sum_comp finProdFinEquiv]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      simp only [Equiv.symm_apply_apply]
      have hcollapse : ∀ {d₁ d₂ d₃ : ℕ} (K : Matrix (Fin d₃) (Fin d₂) ℂ)
          (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ)
          (p₁ p₂ : Fin d₁) (q₁ q₂ : Fin d₃),
          ∑ x : Fin (d₁ * d₂),
            (∑ y : Fin (d₁ * d₂),
              kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K (finProdFinEquiv (p₁, q₁)) y * M y x) *
            star (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K (finProdFinEquiv (p₂, q₂)) x) =
          ∑ a₂ : Fin d₂, ∑ a₁ : Fin d₂,
            K q₁ a₁ * M (finProdFinEquiv (p₁, a₁)) (finProdFinEquiv (p₂, a₂)) * star (K q₂ a₂) := by
        intro d₁ d₂ d₃ K M p₁ p₂ q₁ q₂
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single p₂]
        · refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single p₁]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁ _ => by rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
          · intro p _ hp; apply Finset.sum_eq_zero; intro a₁ _
            rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hp), zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hp; apply Finset.sum_eq_zero; intro a₂ _
          rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hp), zero_mul, star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcollapse, hcollapse]
      erw [hcollapse]
      erw [← Equiv.sum_comp (finProdFinEquiv (m := dA ^ k) (n := dA))]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      erw [← Equiv.sum_comp (finProdFinEquiv (m := dA ^ k) (n := dA))]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
      rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv]
      have heIn1 : eIn (finProdFinEquiv (finProdFinEquiv (r₁k, r₁s), finProdFinEquiv (s₁, a₁))) =
          finProdFinEquiv (finProdFinEquiv (r₁k, s₁), finProdFinEquiv (r₁s, a₁)) :=
        finProdFinEquiv_interchange_apply (Equiv.refl _) r₁k r₁s s₁ a₁
      have heIn2 : eIn (finProdFinEquiv (finProdFinEquiv (r₂k, r₂s), finProdFinEquiv (s₂, a₂))) =
          finProdFinEquiv (finProdFinEquiv (r₂k, s₂), finProdFinEquiv (r₂s, a₂)) :=
        finProdFinEquiv_interchange_apply (Equiv.refl _) r₂k r₂s s₂ a₂
      simp only [ρ', Matrix.submatrix_apply, tensorDensity, star_mul']
      erw [heIn1, heIn2]
      rw [kronMat_finProdFinEquiv]; ring
  obtain ⟨ρn, en, hn⟩ := hiid n
  let S : ParallelStrategy dA dB n := ⟨dR ^ n, pow_pos hdR n, ρn⟩
  have hhel : helstromError (S.output N₀) (S.output N₁) =
      helstromError (densityPower (applyDensity (idTensorChannel dR N₀) ρ) n)
                    (densityPower (applyDensity (idTensorChannel dR N₁) ρ) n) :=
    helstromError_submatrix en (S.output N₀) (S.output N₁) _ _ (hn N₀) (hn N₁)
  rw [← hhel]
  exact csInf_le ⟨0, by rintro _ ⟨S', rfl⟩; exact helstromError_nonneg _ _⟩ ⟨S, rfl⟩

/-- **Proposition 1(a) Exponent Sandwich and Pure-Output Fidelity-Tight Collapse (`prop:iso`)**:
    1. `-ln F(N₀, N₁) ≤ ξ̲_par ≤ ξ̄_adap ≤ -2 ln F_A(N₀, N₁)`.
    2. If a pure input `|ψ⟩_{RA}` achieves `F((id_R ⊗ N₀)(ψ), (id_R ⊗ N₁)(ψ)) = F_A(N₀, N₁)`
       and at least one of the two outputs is pure, then
       `ξ̲_par = ξ̄_par = ξ̲_adap = ξ̄_adap = -2 ln F_A(N₀, N₁)`. -/
theorem proposition1_a {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB) :
    (negLogEReal (channelRootFidelity N₀ N₁) ≤ lowerParExponent N₀ N₁ ∧
     lowerParExponent N₀ N₁ ≤ upperAdapExponent N₀ N₁ ∧
     upperAdapExponent N₀ N₁ ≤ 2 * negLogEReal (amortizedRootFidelity N₀ N₁)) ∧
    (∀ (dR : ℕ) (_ : 0 < dR) (u : Fin (dR * dA) → ℂ) (hu : vecNormSq u = 1),
      let ρ := applyDensity (idTensorChannel dR N₀) (pureState u hu)
      let σ := applyDensity (idTensorChannel dR N₁) (pureState u hu)
      rootFidelity ρ σ = amortizedRootFidelity N₀ N₁ →
      ((∃ v : Fin (dR * dB) → ℂ, vecNormSq v = 1 ∧ σ.mat = vecOuter v v) ∨
       (∃ v : Fin (dR * dB) → ℂ, vecNormSq v = 1 ∧ ρ.mat = vecOuter v v)) →
      lowerParExponent N₀ N₁ = 2 * negLogEReal (amortizedRootFidelity N₀ N₁) ∧
      upperParExponent N₀ N₁ = 2 * negLogEReal (amortizedRootFidelity N₀ N₁) ∧
      lowerAdapExponent N₀ N₁ = 2 * negLogEReal (amortizedRootFidelity N₀ N₁) ∧
      upperAdapExponent N₀ N₁ = 2 * negLogEReal (amortizedRootFidelity N₀ N₁)) := by
  have hnegLog_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → negLogEReal b ≤ negLogEReal a := by
    intro a b ha hab; unfold negLogEReal
    by_cases hb0 : b ≤ 0
    · have ha0 : a ≤ 0 := hab.trans hb0
      simp [hb0, ha0]
    · by_cases ha0 : a ≤ 0
      · simp [hb0, ha0]
      · simp only [hb0, ha0, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log (lt_of_not_ge ha0) hab))
  have hpar_nonneg : ∀ n : ℕ, 0 ≤ parallelError N₀ N₁ n := fun n =>
    Real.sInf_nonneg fun _ ⟨_, h⟩ => h ▸ helstromError_nonneg _ _
  have hadap_nonneg : ∀ n : ℕ, 0 ≤ adaptiveError N₀ N₁ n := fun n =>
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ helstromError_nonneg _ _
  have hseq_le : ∀ n : ℕ,
      negLogEReal (parallelError N₀ N₁ n) / (n : EReal) ≤
      negLogEReal (adaptiveError N₀ N₁ n) / (n : EReal) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · exact EReal.div_le_div_right_of_nonneg (by exact_mod_cast Nat.zero_le n)
        (hnegLog_anti (hadap_nonneg n) (adaptiveError_le_parallelError hdA N₀ N₁ n))
  have hliminf_par_adap : lowerParExponent N₀ N₁ ≤ lowerAdapExponent N₀ N₁ :=
    Filter.liminf_le_liminf (Filter.Eventually.of_forall hseq_le)
  have hlimsup_par_adap : upperParExponent N₀ N₁ ≤ upperAdapExponent N₀ N₁ :=
    Filter.limsup_le_limsup (Filter.Eventually.of_forall hseq_le)
  have hpar_liminf_le_limsup : lowerParExponent N₀ N₁ ≤ upperParExponent N₀ N₁ := Filter.liminf_le_limsup
  have hadap_liminf_le_limsup : lowerAdapExponent N₀ N₁ ≤ upperAdapExponent N₀ N₁ := Filter.liminf_le_limsup
  have hlower_of_exp : ∀ (c : ℝ), 0 ≤ c →
      (∀ n : ℕ, parallelError N₀ N₁ n ≤ (1 / 2 : ℝ) * c ^ n) →
      negLogEReal c ≤ lowerParExponent N₀ N₁ := by
    intro c hc hbound
    by_cases hc0 : c = 0
    · rw [hc0, negLogEReal, if_pos le_rfl]
      have htop : ∀ᶠ n : ℕ in Filter.atTop, negLogEReal (parallelError N₀ N₁ n) / (n : EReal) = ⊤ := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have he0 : parallelError N₀ N₁ n = 0 := by
          have h1 := hbound n; rw [hc0, zero_pow (by omega), mul_zero] at h1
          exact le_antisymm h1 (hpar_nonneg n)
        rw [he0, negLogEReal, if_pos le_rfl]
        exact EReal.top_div_of_pos_ne_top (by exact_mod_cast (by omega : 0 < n)) (EReal.coe_ne_top _)
      rw [lowerParExponent, Filter.liminf_congr htop, Filter.liminf_const]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [negLogEReal, if_neg (not_le.mpr hc_pos)]
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          (((Real.log 2 / (n : ℝ) + (-Real.log c)) : ℝ) : EReal) ≤
          negLogEReal (parallelError N₀ N₁ n) / (n : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 := hnegLog_anti (hpar_nonneg n) (hbound n)
        have hpos_rhs : 0 < (1 / 2 : ℝ) * c ^ n := by positivity
        rw [negLogEReal, if_neg (not_le.mpr hpos_rhs)] at h1
        have hlog : -Real.log ((1 / 2 : ℝ) * c ^ n) / (n : ℝ) = Real.log 2 / (n : ℝ) + (-Real.log c) := by
          rw [Real.log_mul (by norm_num) (pow_pos hc_pos n).ne', Real.log_pow, one_div, Real.log_inv]
          field_simp [hn_pos.ne']; ring
        have hdiv_le := EReal.div_le_div_right_of_nonneg (show (0 : EReal) ≤ (n : EReal) by exact_mod_cast Nat.zero_le n) h1
        have hcast : (((-Real.log ((1 / 2 : ℝ) * c ^ n) : ℝ) : EReal)) / (n : EReal) =
            (((Real.log 2 / (n : ℝ) + (-Real.log c)) : ℝ) : EReal) := by
          rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, hlog]
        rwa [hcast] at hdiv_le
      have hlim : Filter.Tendsto (fun n : ℕ => (((Real.log 2 / (n : ℝ) + (-Real.log c)) : ℝ) : EReal))
          Filter.atTop (nhds (((-Real.log c : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) + (-Real.log c))
            Filter.atTop (nhds (0 + (-Real.log c))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hli := Filter.liminf_le_liminf hev
      rwa [hlim.liminf_eq] at hli
  have hF_lower : negLogEReal (channelRootFidelity N₀ N₁) ≤ lowerParExponent N₀ N₁ := by
    obtain ⟨_, ⟨ρstar, hρstar⟩⟩ := theorem1_channelFidelity hdA N₀ N₁
    let S := CFC.sqrt ρstar.mat
    have hS_sq : S * Sᴴ = ρstar.mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρstar.mat)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self ρstar.mat (Matrix.nonneg_iff_posSemidef.mpr ρstar.posSemidef)]
    let u : Fin (dA * dA) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; S p.2 p.1
    have hpt : partialTraceA (vecOuter u u) = ρstar.mat := by
      ext a b; rw [← hS_sq]
      simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => by
        rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]
        simp only [u, Equiv.symm_apply_apply]
    have hu : vecNormSq u = 1 := by
      have htr : (partialTraceA (vecOuter u u)).trace = (vecNormSq u : ℂ) := by rw [partialTraceA_vecOuter_trace, vecInner_self]
      rw [hpt, ρstar.trace_one] at htr; exact_mod_cast htr.symm
    have hF_att : rootFidelity (applyDensity (idTensorChannel dA N₀) (pureState u hu))
                               (applyDensity (idTensorChannel dA N₁) (pureState u hu)) =
                  channelRootFidelity N₀ N₁ := by
      rw [purePair_transfer_identity N₀ N₁ u u hu hu, hpt, hρstar]
    apply hlower_of_exp (channelRootFidelity N₀ N₁) (hρstar ▸ traceNorm_nonneg _)
    intro n
    calc parallelError N₀ N₁ n
        ≤ helstromError (densityPower (applyDensity (idTensorChannel dA N₀) (pureState u hu)) n)
                        (densityPower (applyDensity (idTensorChannel dA N₁) (pureState u hu)) n) :=
          parallelError_le_iid hdA N₀ N₁ (pureState u hu) n
      _ ≤ (1 / 2 : ℝ) * rootFidelity (densityPower (applyDensity (idTensorChannel dA N₀) (pureState u hu)) n)
                                     (densityPower (applyDensity (idTensorChannel dA N₁) (pureState u hu)) n) :=
          (fuchs_van_de_graaf _ _).2.2
      _ = (1 / 2 : ℝ) * (channelRootFidelity N₀ N₁) ^ n := by rw [rootFidelity_densityPower, hF_att]
  have hconverse := (theorem1_adaptive_converse hdA N₀ N₁).2.2.1
  refine ⟨⟨hF_lower, hpar_liminf_le_limsup.trans hlimsup_par_adap, hconverse⟩, ?_⟩
  intro dR hdR u hu ρ σ hfid hpure
  have hpow_pure : ∀ {d : ℕ} (v : Fin d → ℂ) (hv : vecNormSq v = 1) (n : ℕ),
      ∃ (vn : Fin (d ^ n) → ℂ), vecNormSq vn = 1 ∧ (densityPower (pureState v hv) n).mat = vecOuter vn vn := by
    intro d v hv n
    induction n with
    | zero =>
      refine ⟨fun _ => 1, by
        unfold vecNormSq
        simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, nsmul_eq_mul, Nat.cast_one, mul_one], ?_⟩
      ext i j
      have h0 : d ^ 0 = 1 := pow_zero d
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
      subst hi hj; simp only [densityPower, vecOuter, Matrix.of_apply, Matrix.one_apply_eq, star_one, mul_one]
    | succ n ihn =>
      obtain ⟨vn, hvn, hmat⟩ := ihn
      let vn1 : Fin (d ^ (n + 1)) → ℂ := fun idx =>
        let p := (finProdFinEquiv (m := d ^ n) (n := d)).symm idx
        vn p.1 * v p.2
      have hvn1 : vecNormSq vn1 = 1 := by
        change ∑ idx : Fin (d ^ n * d), ‖vn1 idx‖ ^ 2 = 1
        rw [← Equiv.sum_comp (finProdFinEquiv (m := d ^ n) (n := d)), Fintype.sum_prod_type]
        simp_rw [vn1, Equiv.symm_apply_apply, norm_mul, mul_pow, ← Finset.mul_sum]
        have hv' : ∑ b : Fin d, ‖v b‖ ^ 2 = 1 := hv
        have hvn' : ∑ a : Fin (d ^ n), ‖vn a‖ ^ 2 = 1 := hvn
        simp_rw [hv', mul_one, hvn']
      refine ⟨vn1, hvn1, ?_⟩
      ext i j
      obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, i = (finProdFinEquiv (m := d ^ n) (n := d)) (a₁, b₁) :=
        ⟨((finProdFinEquiv (m := d ^ n) (n := d)).symm i).1,
         ((finProdFinEquiv (m := d ^ n) (n := d)).symm i).2,
         ((finProdFinEquiv (m := d ^ n) (n := d)).apply_symm_apply i).symm⟩
      obtain ⟨a₂, b₂, rfl⟩ : ∃ a₂ b₂, j = (finProdFinEquiv (m := d ^ n) (n := d)) (a₂, b₂) :=
        ⟨((finProdFinEquiv (m := d ^ n) (n := d)).symm j).1,
         ((finProdFinEquiv (m := d ^ n) (n := d)).symm j).2,
         ((finProdFinEquiv (m := d ^ n) (n := d)).apply_symm_apply j).symm⟩
      change (kronMat (densityPower (pureState v hv) n).mat (pureState v hv).mat)
          ((finProdFinEquiv (m := d ^ n) (n := d)) (a₁, b₁))
          ((finProdFinEquiv (m := d ^ n) (n := d)) (a₂, b₂)) =
        vn1 ((finProdFinEquiv (m := d ^ n) (n := d)) (a₁, b₁)) *
        star (vn1 ((finProdFinEquiv (m := d ^ n) (n := d)) (a₂, b₂)))
      rw [kronMat_finProdFinEquiv, hmat]
      simp only [pureState, vecOuter, Matrix.of_apply, vn1, Equiv.symm_apply_apply, star_mul']
      ring
  have hpe_sq : ∀ n : ℕ, parallelError N₀ N₁ n ≤ (1 / 2 : ℝ) * (amortizedRootFidelity N₀ N₁ ^ 2) ^ n := by
    intro n
    have hle_iid := parallelError_le_iid hdR N₀ N₁ (pureState u hu) n
    rcases hpure with ⟨v, hv, hσv⟩ | ⟨v, hv, hρv⟩
    · have hσeq : σ = pureState v hv := by
        cases h : σ; congr; have := congrArg DensityMatrix.mat h; exact this.symm.trans hσv
      obtain ⟨vn, hvn, hmat⟩ := hpow_pure v hv n
      have hpm := (pure_mixed_helstrom_sandwich (densityPower ρ n) vn hvn).2.2
      have hpow_eq : densityPower σ n = pureState vn hvn := by
        rw [hσeq]; cases h : densityPower (pureState v hv) n; congr
        have := congrArg DensityMatrix.mat h; exact this.symm.trans hmat
      have hfid_n : (vecInner vn ((densityPower ρ n).mat.mulVec vn)).re =
          (rootFidelity (densityPower ρ n) (densityPower σ n)) ^ 2 := by
        rw [hpow_eq, rootFidelity_symm, rootFidelity_pure_mixed vn hvn (densityPower ρ n),
          Real.sq_sqrt (by
            have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (densityPower ρ n).posSemidef).2 vn
            exact (RCLike.nonneg_iff.mp this).1)]
      rw [hpow_eq] at hle_iid
      have h1 : helstromError (densityPower ρ n) (pureState vn hvn) ≤
          (1 / 2 : ℝ) * (rootFidelity (densityPower ρ n) (densityPower σ n)) ^ 2 := by
        rw [← hfid_n]; exact hpm
      rw [rootFidelity_densityPower, hfid, ← pow_mul, mul_comm n 2, pow_mul] at h1
      exact hle_iid.trans h1
    · have hρeq : ρ = pureState v hv := by
        cases h : ρ; congr; have := congrArg DensityMatrix.mat h; exact this.symm.trans hρv
      obtain ⟨vn, hvn, hmat⟩ := hpow_pure v hv n
      have hpm := (pure_mixed_helstrom_sandwich (densityPower σ n) vn hvn).2.2
      have hpow_eq : densityPower ρ n = pureState vn hvn := by
        rw [hρeq]; cases h : densityPower (pureState v hv) n; congr
        have := congrArg DensityMatrix.mat h; exact this.symm.trans hmat
      have hsymm : helstromError (densityPower ρ n) (densityPower σ n) =
          helstromError (densityPower σ n) (densityPower ρ n) := by
        unfold helstromError
        rw [traceDistance_eq_half_traceNorm, traceDistance_eq_half_traceNorm]
        have hneg : (densityPower ρ n).mat - (densityPower σ n).mat =
            (-1 : ℂ) • ((densityPower σ n).mat - (densityPower ρ n).mat) := by ext i j; simp
        rw [hneg, traceNorm_smul, norm_neg, norm_one, one_mul]
      have hfid_n : (vecInner vn ((densityPower σ n).mat.mulVec vn)).re =
          (rootFidelity (densityPower ρ n) (densityPower σ n)) ^ 2 := by
        rw [hpow_eq, rootFidelity_pure_mixed vn hvn (densityPower σ n),
          Real.sq_sqrt (by
            have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (densityPower σ n).posSemidef).2 vn
            exact (RCLike.nonneg_iff.mp this).1)]
      rw [hsymm, hpow_eq] at hle_iid
      have h1 : helstromError (densityPower σ n) (pureState vn hvn) ≤
          (1 / 2 : ℝ) * (rootFidelity (densityPower ρ n) (densityPower σ n)) ^ 2 := by
        rw [← hfid_n]; exact hpm
      rw [rootFidelity_densityPower, hfid, ← pow_mul, mul_comm n 2, pow_mul] at h1
      exact hle_iid.trans h1
  have hFA_nonneg : 0 ≤ amortizedRootFidelity N₀ N₁ := hfid ▸ rootFidelity_nonneg ρ σ
  have hlower2 : 2 * negLogEReal (amortizedRootFidelity N₀ N₁) ≤ lowerParExponent N₀ N₁ := by
    have hsq_nl : negLogEReal (amortizedRootFidelity N₀ N₁ ^ 2) =
        2 * negLogEReal (amortizedRootFidelity N₀ N₁) := by
      by_cases h0 : amortizedRootFidelity N₀ N₁ = 0
      · simp only [h0, zero_pow two_ne_zero, negLogEReal, le_refl, ↓reduceIte]
        exact (EReal.mul_top_of_pos (by norm_num)).symm
      · have hpos : 0 < amortizedRootFidelity N₀ N₁ := lt_of_le_of_ne hFA_nonneg (Ne.symm h0)
        simp only [negLogEReal, not_le.mpr hpos, not_le.mpr (pow_pos hpos 2), ↓reduceIte]
        rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
          Real.log_pow]
        push_cast; ring
    rw [← hsq_nl]
    exact hlower_of_exp (amortizedRootFidelity N₀ N₁ ^ 2) (sq_nonneg _) hpe_sq
  refine ⟨le_antisymm (hpar_liminf_le_limsup.trans (hlimsup_par_adap.trans hconverse)) hlower2,
    le_antisymm (hlimsup_par_adap.trans hconverse) (hlower2.trans hpar_liminf_le_limsup),
    le_antisymm (hadap_liminf_le_limsup.trans hconverse) (hlower2.trans hliminf_par_adap),
    le_antisymm hconverse (hlower2.trans (hpar_liminf_le_limsup.trans hlimsup_par_adap))⟩

/-- Spectral Moore-Penrose pseudoinverse of a Hermitian matrix `G`. -/
noncomputable def pinvHermitian {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian) :
    Matrix (Fin n) (Fin n) ℂ :=
  hG.eigenvectorUnitary.val *
  Matrix.diagonal (fun i => if hG.eigenvalues i = 0 then 0 else ((hG.eigenvalues i)⁻¹ : ℂ)) *
  (hG.eigenvectorUnitary.val)ᴴ

/-- Basic Moore-Penrose identities for `pinvHermitian`. -/
lemma pinvHermitian_props {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (hG : G.IsHermitian) :
    let Gp := pinvHermitian G hG
    Gp.IsHermitian ∧
    G * Gp * G = G ∧
    Gp * G * Gp = Gp ∧
    (G * Gp)ᴴ = G * Gp ∧
    (Gp * G)ᴴ = Gp * G := by
  intro Gp
  let U := hG.eigenvectorUnitary.val
  have hUL : Uᴴ * U = 1 := hermitian_eigenvector_unitary_left hG
  have hspec : G = U * Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ)) * Uᴴ :=
    hermitian_spectral_eq hG
  have hGp_herm : Gp.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [Gp, pinvHermitian]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  have hGGp : G * Gp = U * Matrix.diagonal (fun i => if hG.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ := by
    conv_lhs => rw [hspec]
    dsimp [Gp, pinvHermitian]
    rw [unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal]
    congr 2; apply congrArg Matrix.diagonal; ext i; split_ifs with h0
    · simp [h0]
    · exact_mod_cast mul_inv_cancel₀ h0
  have hGpG : Gp * G = U * Matrix.diagonal (fun i => if hG.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ := by
    conv_lhs => arg 2; rw [hspec]
    dsimp [Gp, pinvHermitian]
    rw [unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal]
    congr 2; apply congrArg Matrix.diagonal; ext i; split_ifs with h0
    · simp [h0]
    · exact_mod_cast inv_mul_cancel₀ h0
  have hP_herm : (U * Matrix.diagonal (fun i => if hG.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => if hG.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  refine ⟨hGp_herm, ?_, ?_, by rw [hGGp, hP_herm], by rw [hGpG, hP_herm]⟩
  · rw [hGGp]; conv_lhs => arg 2; rw [hspec]
    rw [unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal]
    conv_rhs => rw [hspec]
    congr 2; apply congrArg Matrix.diagonal; ext i; split_ifs with h0 <;> simp [h0]
  · rw [hGpG]; dsimp [Gp, pinvHermitian]
    rw [unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal]
    congr 2; apply congrArg Matrix.diagonal; ext i; split_ifs with h0 <;> simp [h0]

/-- Moving a matrix from the left argument of `vecInner` to the right: `⟨A u, v⟩ = ⟨u, Aᴴ v⟩`. -/
lemma vecInner_mulVec_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    vecInner (A.mulVec u) v = vecInner u (Aᴴ.mulVec v) := by
  have h := vecInner_mulVec u Aᴴ v
  rw [Matrix.conjTranspose_conjTranspose] at h
  exact h.symm

/-- Gram matrix `∑ k, |a_k⟩⟨a_k|` is positive semidefinite (and hence Hermitian). -/
lemma sum_vecOuter_posSemidef {m d : ℕ} (a : Fin m → (Fin d → ℂ)) :
    (∑ k : Fin m, vecOuter (a k) (a k)).PosSemidef := by
  have hsum : ∀ s : Finset (Fin m), (∑ k ∈ s, vecOuter (a k) (a k)).PosSemidef := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert k s hk ih => rw [Finset.sum_insert hk]; exact (vecOuter_posSemidef (a k)).add ih
  exact hsum Finset.univ

/-- **Proposition 1(b) Isometric Alternative Closed Form (`prop:iso`, Eq. 16)**. -/
theorem proposition1_b {dA dB : ℕ} (hdA : 0 < dA)
    (N₀ N₁ : QuantumChannel dA dB) (hiso : N₁.numKraus = 1) :
    let V : Matrix (Fin dB) (Fin dA) ℂ := N₁.kraus ⟨0, by omega⟩
    let a : Fin N₀.numKraus → (Fin (dA * dA) → ℂ) := fun k => matToVec (Vᴴ * N₀.kraus k)
    let G : Matrix (Fin (dA * dA)) (Fin (dA * dA)) ℂ := ∑ k : Fin N₀.numKraus, vecOuter (a k) (a k)
    let hG : G.IsHermitian := (sum_vecOuter_posSemidef a).isHermitian
    let c : Fin (dA * dA) → ℂ := matToVec (1 : Matrix (Fin dA) (Fin dA) ℂ)
    let Gp := pinvHermitian G hG
    ((∃ y, G.mulVec y = c) →
      let g := Gp.mulVec c
      let denom := (vecInner c g).re
      0 < denom ∧
      amortizedRootFidelity N₀ N₁ ^ 2 = denom⁻¹ ∧
      let Xstar : Matrix (Fin dA) (Fin dA) ℂ := ((denom⁻¹ : ℝ) : ℂ) • vecToMat g
      Xstar.trace = 1 ∧
      traceNorm (transferMap N₀ N₁ Xstar) = amortizedRootFidelity N₀ N₁ ∧
      (∀ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 →
        traceNorm (transferMap N₀ N₁ X) = amortizedRootFidelity N₀ N₁ →
        vecNormSq (matToVec Xstar) ≤ vecNormSq (matToVec X))) ∧
    ((¬ ∃ y, G.mulVec y = c) → amortizedRootFidelity N₀ N₁ = 0) ∧
    (2 * negLogEReal (channelRootFidelity N₀ N₁) ≤ lowerParExponent N₀ N₁) ∧
    ((∃ ρ : DensityMatrix dA, traceNorm (transferMap N₀ N₁ ρ.mat) = amortizedRootFidelity N₀ N₁) →
      lowerParExponent N₀ N₁ = 2 * negLogEReal (amortizedRootFidelity N₀ N₁) ∧
      upperParExponent N₀ N₁ = 2 * negLogEReal (amortizedRootFidelity N₀ N₁) ∧
      lowerAdapExponent N₀ N₁ = 2 * negLogEReal (amortizedRootFidelity N₀ N₁) ∧
      upperAdapExponent N₀ N₁ = 2 * negLogEReal (amortizedRootFidelity N₀ N₁)) := by
  intro V a G hG c Gp
  have hG_psd : G.PosSemidef := by
    have hsum : ∀ s : Finset (Fin N₀.numKraus), (∑ k ∈ s, vecOuter (a k) (a k)).PosSemidef := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert k s hk ih => rw [Finset.sum_insert hk]; exact (vecOuter_posSemidef (a k)).add ih
    exact hsum Finset.univ
  have htr_eq : ∀ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = vecInner c (matToVec X) := fun X => by
    rw [vecInner_matToVec, Matrix.conjTranspose_one, Matrix.mul_one]
  have hgamma_sq : ∀ X : Matrix (Fin dA) (Fin dA) ℂ,
      traceNorm (transferMap N₀ N₁ X) ^ 2 = (vecInner (matToVec X) (G.mulVec (matToVec X))).re := by
    intro X
    let e1 : Fin N₁.numKraus ≃ Fin 1 := finCongr hiso
    let row : Matrix (Fin 1) (Fin N₀.numKraus) ℂ := Matrix.of fun _ k => transferMap N₀ N₁ X ⟨0, by omega⟩ k
    have htn_eq : traceNorm (transferMap N₀ N₁ X) = traceNorm row := by
      apply traceNorm_of_conjTranspose_mul_eq
      ext k₁ k₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, row, Matrix.of_apply]
      rw [← Equiv.sum_comp e1.symm]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have h0 : e1.symm 0 = ⟨0, by omega⟩ := Fin.ext (by simp [e1])
      rw [h0]
    rw [htn_eq, traceNorm_row, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    have hrow_k : ∀ k : Fin N₀.numKraus, row 0 k = vecInner (a k) (matToVec X) := fun k => by
      rw [vecInner_matToVec]
      simp only [row, transferMap, Matrix.of_apply, V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      exact Matrix.trace_mul_comm _ _
    have hGx : (vecInner (matToVec X) (G.mulVec (matToVec X))).re =
        ∑ k : Fin N₀.numKraus, ‖vecInner (a k) (matToVec X)‖ ^ 2 := by
      simp only [G, Matrix.sum_mulVec, vecInner, Finset.sum_apply, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ∑ i : Fin (dA * dA), star (matToVec X i) * ((vecOuter (a k) (a k)).mulVec (matToVec X) i) =
          star (vecInner (a k) (matToVec X)) * vecInner (a k) (matToVec X) := by
        simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply, vecInner,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [← Complex.re_sum, hk, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rfl
    rw [hGx]
    exact Finset.sum_congr rfl fun k _ => by rw [hrow_k k]
  have hprimal := (theorem1_primal hdA N₀ N₁).1
  have hFA_nonneg : 0 ≤ amortizedRootFidelity N₀ N₁ := by
    obtain ⟨_, ⟨Xstar, _, hXstar_eq⟩, _⟩ := theorem1_primal hdA N₀ N₁
    exact hXstar_eq ▸ traceNorm_nonneg _
  have hV_iso : Vᴴ * V = 1 := by
    have htp := N₁.tracePreserving
    have hsum : ∑ k : Fin N₁.numKraus, (N₁.kraus k)ᴴ * N₁.kraus k = Vᴴ * V := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · intro k _ hk; exfalso; apply hk; apply Fin.ext; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hsum] at htp
  have hGp_props := pinvHermitian_props G hG
  have hGp_psd : Gp.PosSemidef := by
    have h := hG_psd.mul_mul_conjTranspose_same Gp
    rw [hGp_props.1.eq, hGp_props.2.2.1] at h
    exact h
  have hrange_eq : ∀ y, G.mulVec y = c → G.mulVec (Gp.mulVec c) = c := fun y hy => by
    rw [← hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGp_props.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    intro g denom
    have hGg : G.mulVec g = c := hrange_eq y hy
    have hc_ne : c ≠ 0 := by
      intro h0
      have htr1 : vecInner c c = (dA : ℂ) := by
        rw [vecInner_matToVec, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
      rw [h0] at htr1
      simp only [vecInner, Pi.zero_apply, star_zero, mul_zero, Finset.sum_const_zero] at htr1
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA) htr1.symm
    have hdenom_pos : 0 < denom := by
      have hnonneg : 0 ≤ denom :=
        (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hGp_psd).2 c)).1
      refine lt_of_le_of_ne hnonneg ?_
      intro h0
      have hg0 : g = 0 := by
        let S := CFC.sqrt Gp
        have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Gp)).isHermitian
        have hS_sq : S * S = Gp := CFC.sqrt_mul_sqrt_self Gp (Matrix.nonneg_iff_posSemidef.mpr hGp_psd)
        have hnorm : vecNormSq (S.mulVec c) = 0 := by
          have h1 : (vecNormSq (S.mulVec c) : ℂ) = vecInner c g := by
            rw [← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hS_herm.eq, hS_sq]
          have hre := congrArg Complex.re h1
          rw [Complex.ofReal_re] at hre; exact hre.trans h0.symm
        have hSc0 : S.mulVec c = 0 := vecNormSq_eq_zero_iff.mp hnorm
        change Gp.mulVec c = 0
        rw [← hS_sq, ← Matrix.mulVec_mulVec, hSc0, Matrix.mulVec_zero]
      rw [hg0, Matrix.mulVec_zero] at hGg
      exact hc_ne hGg.symm
    have hcs_G : ∀ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 →
        denom⁻¹ ≤ traceNorm (transferMap N₀ N₁ X) ^ 2 := by
      intro X hX; rw [hgamma_sq X]
      let x := matToVec X
      have hcx : vecInner c x = 1 := by rw [← htr_eq X, hX]
      have hgx : vecInner g (G.mulVec x) = 1 := by
        rw [vecInner_mulVec, hG.eq, hGg, hcx]
      let S := CFC.sqrt G
      have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
      have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.mpr hG_psd)
      have hinner_eq : ∀ u v : Fin (dA * dA) → ℂ, vecInner (S.mulVec u) (S.mulVec v) = vecInner u (G.mulVec v) :=
        fun u v => by rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, hS_herm.eq, hS_sq]
      have h1 : (1 : ℝ) ≤ vecNormSq (S.mulVec g) * vecNormSq (S.mulVec x) := by
        have hcs := vecInner_cauchy_schwarz (S.mulVec g) (S.mulVec x)
        rw [hinner_eq, hgx, norm_one, one_pow] at hcs; exact hcs
      have hng : vecNormSq (S.mulVec g) = denom := by
        have h := congrArg Complex.re (vecInner_self (S.mulVec g))
        rw [Complex.ofReal_re, hinner_eq, hGg] at h
        have hsymm : (vecInner g c).re = (vecInner c g).re := by
          rw [← vecInner_conj_symm]; simp
        linarith
      have hnx : vecNormSq (S.mulVec x) = (vecInner x (G.mulVec x)).re := by
        have h := congrArg Complex.re (vecInner_self (S.mulVec x))
        rw [Complex.ofReal_re, hinner_eq] at h; exact h.symm
      rw [hng, hnx] at h1; exact (inv_le_iff_one_le_mul₀ hdenom_pos).mpr (by linarith)
    let Xstar : Matrix (Fin dA) (Fin dA) ℂ := ((denom⁻¹ : ℝ) : ℂ) • vecToMat g
    have hmat_vec : matToVec Xstar = ((denom⁻¹ : ℝ) : ℂ) • g := by
      have hsmul : matToVec (((denom⁻¹ : ℝ) : ℂ) • vecToMat g) = ((denom⁻¹ : ℝ) : ℂ) • matToVec (vecToMat g) := by
        ext idx; simp [matToVec, Matrix.smul_apply]
      rw [hsmul, matToVec_vecToMat]
    have hXstar_tr : Xstar.trace = 1 := by
      rw [htr_eq, hmat_vec, vecInner_smul_right]
      have hreal : vecInner c g = (denom : ℂ) :=
        Complex.ext rfl (by
          have h := (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hGp_psd).2 c)).2
          simpa [RCLike.im_to_complex, vecInner, dotProduct] using h)
      rw [hreal, ← Complex.ofReal_mul, inv_mul_cancel₀ hdenom_pos.ne', Complex.ofReal_one]
    have hXstar_sq : traceNorm (transferMap N₀ N₁ Xstar) ^ 2 = denom⁻¹ := by
      rw [hgamma_sq Xstar, hmat_vec, Matrix.mulVec_smul, hGg, vecInner_smul_left, vecInner_smul_right]
      have hcg : vecInner c g = (denom : ℂ) :=
        Complex.ext rfl (by
          have h := (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hGp_psd).2 c)).2
          simpa [RCLike.im_to_complex, vecInner, dotProduct] using h)
      have hgc : vecInner g c = (denom : ℂ) := by rw [← vecInner_conj_symm, hcg]; simp
      rw [hgc]; simp only [Complex.star_def, Complex.conj_ofReal]
      have hd : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
      have : ((denom⁻¹ : ℝ) : ℂ) * (((denom⁻¹ : ℝ) : ℂ) * (denom : ℂ)) = ((denom⁻¹ : ℝ) : ℂ) := by
        push_cast; field_simp [hd]
      rw [this, Complex.ofReal_re]
    have hFA_sq : amortizedRootFidelity N₀ N₁ ^ 2 = denom⁻¹ := by
      apply le_antisymm
      · have hle : amortizedRootFidelity N₀ N₁ ≤ traceNorm (transferMap N₀ N₁ Xstar) := by
          rw [hprimal]
          exact csInf_le ⟨0, by rintro _ ⟨X, _, rfl⟩; exact traceNorm_nonneg _⟩ ⟨Xstar, hXstar_tr, rfl⟩
        calc amortizedRootFidelity N₀ N₁ ^ 2 ≤ traceNorm (transferMap N₀ N₁ Xstar) ^ 2 :=
              pow_le_pow_left₀ hFA_nonneg hle 2
          _ = denom⁻¹ := hXstar_sq
      · obtain ⟨_, ⟨Xmin, hXmin_tr, hXmin_eq⟩, _⟩ := theorem1_primal hdA N₀ N₁
        rw [← hXmin_eq]; exact hcs_G Xmin hXmin_tr
    have hXstar_att : traceNorm (transferMap N₀ N₁ Xstar) = amortizedRootFidelity N₀ N₁ := by
      have hsq : traceNorm (transferMap N₀ N₁ Xstar) ^ 2 = amortizedRootFidelity N₀ N₁ ^ 2 :=
        hXstar_sq.trans hFA_sq.symm
      nlinarith [traceNorm_nonneg (transferMap N₀ N₁ Xstar), hFA_nonneg]
    have hmin_frob : ∀ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 →
        traceNorm (transferMap N₀ N₁ X) = amortizedRootFidelity N₀ N₁ →
        vecNormSq (matToVec Xstar) ≤ vecNormSq (matToVec X) := by
      intro X hX hXatt
      let x := matToVec X; let xs := matToVec Xstar; let z := x - xs
      have hGx_eq : (vecInner x (G.mulVec x)).re = denom⁻¹ := by rw [← hgamma_sq X, hXatt, hFA_sq]
      have hGxs : G.mulVec xs = ((denom⁻¹ : ℝ) : ℂ) • c := by
        dsimp [xs]; rw [hmat_vec, Matrix.mulVec_smul, hGg]
        ext i; simp [Complex.real_smul]
      have hzGz : (vecInner z (G.mulVec z)).re = 0 := by
        have h1 : vecInner z (G.mulVec z) =
            vecInner x (G.mulVec x) - vecInner x (G.mulVec xs) -
            vecInner xs (G.mulVec x) + vecInner xs (G.mulVec xs) := by
          simp only [z, Matrix.mulVec_sub, vecInner, Pi.sub_apply, star_sub, sub_mul, mul_sub,
            Finset.sum_sub_distrib]; ring
        have hcx : vecInner c x = 1 := by rw [← htr_eq X, hX]
        have hxc : vecInner x c = 1 := by rw [← vecInner_conj_symm, hcx, star_one]
        have hxGxs : vecInner x (G.mulVec xs) = ((denom⁻¹ : ℝ) : ℂ) := by
          rw [hGxs, vecInner_smul_right, hxc, mul_one]
        have hxsGx : vecInner xs (G.mulVec x) = ((denom⁻¹ : ℝ) : ℂ) := by
          rw [vecInner_mulVec, hG.eq, ← vecInner_conj_symm, hxGxs]; simp
        have hxsGxs : (vecInner xs (G.mulVec xs)).re = denom⁻¹ := by rw [← hgamma_sq Xstar, hXstar_sq]
        have hre := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.sub_re, hGx_eq, hxGxs, hxsGx, Complex.ofReal_re, hxsGxs] at hre
        linarith
      have hGz0 : G.mulVec z = 0 := by
        let S := CFC.sqrt G
        have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
        have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.mpr hG_psd)
        have hnorm : vecNormSq (S.mulVec z) = 0 := by
          have h1 : (vecNormSq (S.mulVec z) : ℂ) = vecInner z (G.mulVec z) := by
            rw [← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hS_herm.eq, hS_sq]
          have hre := congrArg Complex.re h1; rw [Complex.ofReal_re] at hre; exact hre.trans hzGz
        rw [← hS_sq, ← Matrix.mulVec_mulVec, vecNormSq_eq_zero_iff.mp hnorm, Matrix.mulVec_zero]
      have horth : vecInner xs z = 0 := by
        have hg_eq : g = Gp.mulVec (G.mulVec g) := by
          change Gp.mulVec c = Gp.mulVec (G.mulVec (Gp.mulVec c))
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGp_props.2.2.1]
        have hcomm : G * Gp = Gp * G := by
          rw [← hGp_props.2.2.2.1, Matrix.conjTranspose_mul, hGp_props.1.eq, hG.eq]
        have hxs_eq : xs = G.mulVec (((denom⁻¹ : ℝ) : ℂ) • (Gp.mulVec g)) := by
          have hGg' : (G * Gp).mulVec g = g := by rw [hcomm, ← Matrix.mulVec_mulVec]; exact hg_eq.symm
          dsimp [xs]; rw [hmat_vec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGg']
          ext i; simp [Complex.real_smul]
        rw [hxs_eq, vecInner_mulVec_left, hG.eq, hGz0]; simp [vecInner]
      have hpyth : vecNormSq x = vecNormSq xs + vecNormSq z := by
        have hx_eq : x = xs + z := by ext i; simp [z]
        have h1 : (vecNormSq x : ℂ) = (vecNormSq xs : ℂ) + vecInner xs z + star (vecInner xs z) + (vecNormSq z : ℂ) := by
          rw [← vecInner_self, ← vecInner_self, ← vecInner_self, hx_eq, vecInner_add_left,
            vecInner_add_right, vecInner_add_right, ← vecInner_conj_symm xs z]; ring
        rw [horth, star_zero, add_zero, add_zero] at h1; exact_mod_cast h1
      linarith [vecNormSq_nonneg z]
    exact ⟨hdenom_pos, hFA_sq, hXstar_tr, hXstar_att, hmin_frob⟩
  · intro hnot
    let z := c - G.mulVec (Gp.mulVec c)
    have hGz : G.mulVec z = 0 := by
      have hcomm : G * Gp = Gp * G := by
        rw [← hGp_props.2.2.2.1, Matrix.conjTranspose_mul, hGp_props.1.eq, hG.eq]
      dsimp [z]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hGp_props.2.1, sub_self]
    have hz_ne : z ≠ 0 := fun h0 => hnot ⟨Gp.mulVec c, (sub_eq_zero.mp h0).symm⟩
    have hz_pos : 0 < vecNormSq z := lt_of_le_of_ne (vecNormSq_nonneg z) (fun h => hz_ne (vecNormSq_eq_zero_iff.mp h.symm))
    have hcz : vecInner c z = (vecNormSq z : ℂ) := by
      have hc_eq : c = z + G.mulVec (Gp.mulVec c) := by ext i; simp [z]
      rw [hc_eq, vecInner_add_left, vecInner_mulVec_left, hG.eq, hGz, vecInner_self]; simp [vecInner]
    let X : Matrix (Fin dA) (Fin dA) ℂ := ((vecNormSq z)⁻¹ : ℂ) • vecToMat z
    have hX_vec : matToVec X = ((vecNormSq z)⁻¹ : ℂ) • z := by
      have h1 : matToVec (((vecNormSq z)⁻¹ : ℂ) • vecToMat z) = ((vecNormSq z)⁻¹ : ℂ) • matToVec (vecToMat z) := by
        ext idx; simp [matToVec, Matrix.smul_apply]
      rw [h1, matToVec_vecToMat]
    have hX_tr : X.trace = 1 := by
      rw [htr_eq, hX_vec, vecInner_smul_right, hcz, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
    have hGX0 : traceNorm (transferMap N₀ N₁ X) = 0 := by
      have hsq : traceNorm (transferMap N₀ N₁ X) ^ 2 = 0 := by
        rw [hgamma_sq X, hX_vec, Matrix.mulVec_smul, hGz, smul_zero]; simp [vecInner]
      nlinarith [traceNorm_nonneg (transferMap N₀ N₁ X)]
    apply le_antisymm _ hFA_nonneg
    rw [hprimal]
    have hle_X : sInf {r : ℝ | ∃ Y : Matrix (Fin dA) (Fin dA) ℂ, Y.trace = 1 ∧ r = traceNorm (transferMap N₀ N₁ Y)} ≤
        traceNorm (transferMap N₀ N₁ X) :=
      csInf_le ⟨0, by rintro _ ⟨Y, _, rfl⟩; exact traceNorm_nonneg _⟩ ⟨X, hX_tr, rfl⟩
    exact hle_X.trans hGX0.le
  · obtain ⟨_, ⟨ρstar, hρstar⟩⟩ := theorem1_channelFidelity hdA N₀ N₁
    let S := CFC.sqrt ρstar.mat
    have hS_sq : S * Sᴴ = ρstar.mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρstar.mat)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self ρstar.mat (Matrix.nonneg_iff_posSemidef.mpr ρstar.posSemidef)]
    let u : Fin (dA * dA) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; S p.2 p.1
    have hpt : partialTraceA (vecOuter u u) = ρstar.mat := by
      ext a b; rw [← hS_sq]
      simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => by
        rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]
        simp only [u, Equiv.symm_apply_apply]
    have hu : vecNormSq u = 1 := by
      have htr : (partialTraceA (vecOuter u u)).trace = (vecNormSq u : ℂ) := by rw [partialTraceA_vecOuter_trace, vecInner_self]
      rw [hpt, ρstar.trace_one] at htr; exact_mod_cast htr.symm
    let w : Fin (dA * dB) → ℂ := (kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) V).mulVec u
    have hw : vecNormSq w = 1 := by
      have h1 : (vecNormSq w : ℂ) = vecInner u ((kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (Vᴴ * V)).mulVec u) := by
        rw [← vecInner_self]; dsimp [w]
        rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, kronMat_conjTranspose, Matrix.conjTranspose_one,
          kronMat_mul, Matrix.one_mul]
      rw [hV_iso, kronMat_one, Matrix.one_mulVec, vecInner_self, hu] at h1; exact_mod_cast h1
    have hσ_pure : (applyDensity (idTensorChannel dA N₁) (pureState u hu)).mat = vecOuter w w := by
      ext i j
      simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, pureState, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter, Matrix.of_apply, w, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [V, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      · intro k _ hk; exfalso; apply hk; apply Fin.ext; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hF_att : rootFidelity (applyDensity (idTensorChannel dA N₀) (pureState u hu))
                               (applyDensity (idTensorChannel dA N₁) (pureState u hu)) =
                  channelRootFidelity N₀ N₁ := by
      rw [purePair_transfer_identity N₀ N₁ u u hu hu, hpt, hρstar]
    have hpe_sq : ∀ n : ℕ, parallelError N₀ N₁ n ≤ (1 / 2 : ℝ) * (channelRootFidelity N₀ N₁ ^ 2) ^ n := by
      intro n
      have hpow_pure : ∀ (k : ℕ), ∃ (wk : Fin ((dA * dB) ^ k) → ℂ),
          vecNormSq wk = 1 ∧ (densityPower (pureState w hw) k).mat = vecOuter wk wk := by
        intro k
        induction k with
        | zero =>
          refine ⟨fun _ => 1, by
            unfold vecNormSq
            simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, nsmul_eq_mul, Nat.cast_one, mul_one], ?_⟩
          ext i j
          have h0 : (dA * dB) ^ 0 = 1 := pow_zero (dA * dB)
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
          have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
          subst hi hj; simp only [densityPower, vecOuter, Matrix.of_apply, Matrix.one_apply_eq, star_one, mul_one]
        | succ k ihk =>
          obtain ⟨wk, hwk, hmat⟩ := ihk
          let wk1 : Fin ((dA * dB) ^ (k + 1)) → ℂ := fun idx =>
            let p := (finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)).symm idx
            wk p.1 * w p.2
          have hwk1 : vecNormSq wk1 = 1 := by
            change ∑ idx : Fin ((dA * dB) ^ k * (dA * dB)), ‖wk1 idx‖ ^ 2 = 1
            rw [← Equiv.sum_comp (finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)), Fintype.sum_prod_type]
            simp_rw [wk1, Equiv.symm_apply_apply, norm_mul, mul_pow, ← Finset.mul_sum]
            have hw' : ∑ b : Fin (dA * dB), ‖w b‖ ^ 2 = 1 := hw
            have hwk' : ∑ a : Fin ((dA * dB) ^ k), ‖wk a‖ ^ 2 = 1 := hwk
            simp_rw [hw', mul_one, hwk']
          refine ⟨wk1, hwk1, ?_⟩
          ext i j
          obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, i = (finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)) (a₁, b₁) :=
            ⟨((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)).symm i).1,
             ((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)).symm i).2,
             ((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)).apply_symm_apply i).symm⟩
          obtain ⟨a₂, b₂, rfl⟩ : ∃ a₂ b₂, j = (finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)) (a₂, b₂) :=
            ⟨((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)).symm j).1,
             ((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)).symm j).2,
             ((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)).apply_symm_apply j).symm⟩
          change (kronMat (densityPower (pureState w hw) k).mat (pureState w hw).mat)
              ((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)) (a₁, b₁))
              ((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)) (a₂, b₂)) =
            wk1 ((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)) (a₁, b₁)) *
            star (wk1 ((finProdFinEquiv (m := (dA * dB) ^ k) (n := dA * dB)) (a₂, b₂)))
          rw [kronMat_finProdFinEquiv, hmat]
          simp only [pureState, vecOuter, Matrix.of_apply, wk1, Equiv.symm_apply_apply, star_mul']
          ring
      obtain ⟨wn, hwn, hmat⟩ := hpow_pure n
      have hσeq : applyDensity (idTensorChannel dA N₁) (pureState u hu) = pureState w hw := by
        cases h : applyDensity (idTensorChannel dA N₁) (pureState u hu); congr
        have := congrArg DensityMatrix.mat h; exact this.symm.trans hσ_pure
      have hpow_eq : densityPower (applyDensity (idTensorChannel dA N₁) (pureState u hu)) n = pureState wn hwn := by
        rw [hσeq]; cases h : densityPower (pureState w hw) n; congr
        have := congrArg DensityMatrix.mat h; exact this.symm.trans hmat
      have hle_iid := parallelError_le_iid hdA N₀ N₁ (pureState u hu) n
      rw [hpow_eq] at hle_iid
      have hpm := (pure_mixed_helstrom_sandwich (densityPower (applyDensity (idTensorChannel dA N₀) (pureState u hu)) n) wn hwn).2.2
      have hfid_n : (vecInner wn ((densityPower (applyDensity (idTensorChannel dA N₀) (pureState u hu)) n).mat.mulVec wn)).re =
          (channelRootFidelity N₀ N₁ ^ 2) ^ n := by
        have := rootFidelity_pure_mixed wn hwn (densityPower (applyDensity (idTensorChannel dA N₀) (pureState u hu)) n)
        rw [← hpow_eq, rootFidelity_symm, rootFidelity_densityPower, hF_att] at this
        have hsq := congrArg (fun x => x ^ 2) this
        rw [Real.sq_sqrt (by
          have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (densityPower (applyDensity (idTensorChannel dA N₀) (pureState u hu)) n).posSemidef).2 wn
          exact (RCLike.nonneg_iff.mp this).1)] at hsq
        rw [← pow_mul, mul_comm n 2, pow_mul] at hsq; exact hsq.symm
      rw [hfid_n] at hpm; exact hle_iid.trans hpm
    have hF_nonneg : 0 ≤ channelRootFidelity N₀ N₁ := hρstar ▸ traceNorm_nonneg _
    have hpar_nonneg : ∀ n : ℕ, 0 ≤ parallelError N₀ N₁ n := fun n =>
      Real.sInf_nonneg fun _ ⟨_, h⟩ => h ▸ helstromError_nonneg _ _
    have hnegLog_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → negLogEReal b ≤ negLogEReal a := by
      intro a b ha hab; unfold negLogEReal
      by_cases hb0 : b ≤ 0
      · have ha0 : a ≤ 0 := hab.trans hb0; simp [hb0, ha0]
      · by_cases ha0 : a ≤ 0
        · simp [hb0, ha0]
        · simp only [hb0, ha0, ↓reduceIte]
          exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log (lt_of_not_ge ha0) hab))
    by_cases hF0 : channelRootFidelity N₀ N₁ = 0
    · rw [hF0, negLogEReal, if_pos le_rfl, EReal.mul_top_of_pos (by norm_num)]
      have htop : ∀ᶠ n : ℕ in Filter.atTop, negLogEReal (parallelError N₀ N₁ n) / (n : EReal) = ⊤ := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have he0 : parallelError N₀ N₁ n = 0 := by
          have h1 := hpe_sq n; rw [hF0, zero_pow two_ne_zero, zero_pow (by omega), mul_zero] at h1
          exact le_antisymm h1 (hpar_nonneg n)
        rw [he0, negLogEReal, if_pos le_rfl]
        exact EReal.top_div_of_pos_ne_top (by exact_mod_cast (by omega : 0 < n)) (EReal.coe_ne_top _)
      rw [lowerParExponent, Filter.liminf_congr htop, Filter.liminf_const]
    · have hF_pos : 0 < channelRootFidelity N₀ N₁ := lt_of_le_of_ne hF_nonneg (Ne.symm hF0)
      rw [negLogEReal, if_neg (not_le.mpr hF_pos)]
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          (((Real.log 2 / (n : ℝ) + 2 * (-Real.log (channelRootFidelity N₀ N₁))) : ℝ) : EReal) ≤
          negLogEReal (parallelError N₀ N₁ n) / (n : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 := hnegLog_anti (hpar_nonneg n) (hpe_sq n)
        have hpos_rhs : 0 < (1 / 2 : ℝ) * (channelRootFidelity N₀ N₁ ^ 2) ^ n := by positivity
        rw [negLogEReal, if_neg (not_le.mpr hpos_rhs)] at h1
        have hlog : -Real.log ((1 / 2 : ℝ) * (channelRootFidelity N₀ N₁ ^ 2) ^ n) / (n : ℝ) =
            Real.log 2 / (n : ℝ) + 2 * (-Real.log (channelRootFidelity N₀ N₁)) := by
          rw [Real.log_mul (by norm_num) (pow_pos (pow_pos hF_pos 2) n).ne', Real.log_pow,
            Real.log_pow, one_div, Real.log_inv]
          push_cast; field_simp [hn_pos.ne']; ring
        have hdiv_le := EReal.div_le_div_right_of_nonneg (show (0 : EReal) ≤ (n : EReal) by exact_mod_cast Nat.zero_le n) h1
        have hcast : (((-Real.log ((1 / 2 : ℝ) * (channelRootFidelity N₀ N₁ ^ 2) ^ n) : ℝ) : EReal)) / (n : EReal) =
            (((Real.log 2 / (n : ℝ) + 2 * (-Real.log (channelRootFidelity N₀ N₁))) : ℝ) : EReal) := by
          rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, hlog]
        rwa [hcast] at hdiv_le
      have hlim : Filter.Tendsto (fun n : ℕ => (((Real.log 2 / (n : ℝ) + 2 * (-Real.log (channelRootFidelity N₀ N₁))) : ℝ) : EReal))
          Filter.atTop (nhds (((2 * (-Real.log (channelRootFidelity N₀ N₁)) : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) + 2 * (-Real.log (channelRootFidelity N₀ N₁)))
            Filter.atTop (nhds (0 + 2 * (-Real.log (channelRootFidelity N₀ N₁)))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hli := Filter.liminf_le_liminf hev
      rw [hlim.liminf_eq] at hli
      have h2eq : (2 : EReal) * ((-Real.log (channelRootFidelity N₀ N₁) : ℝ) : EReal) =
          ((2 * (-Real.log (channelRootFidelity N₀ N₁)) : ℝ) : EReal) := by
        rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul]
      rw [h2eq]; exact hli
  · rintro ⟨ρ, hρ⟩
    let S := CFC.sqrt ρ.mat
    have hS_sq : S * Sᴴ = ρ.mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self ρ.mat (Matrix.nonneg_iff_posSemidef.mpr ρ.posSemidef)]
    let u : Fin (dA * dA) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; S p.2 p.1
    have hpt : partialTraceA (vecOuter u u) = ρ.mat := by
      ext a b; rw [← hS_sq]
      simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => by
        rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]
        simp only [u, Equiv.symm_apply_apply]
    have hu : vecNormSq u = 1 := by
      have htr : (partialTraceA (vecOuter u u)).trace = (vecNormSq u : ℂ) := by rw [partialTraceA_vecOuter_trace, vecInner_self]
      rw [hpt, ρ.trace_one] at htr; exact_mod_cast htr.symm
    let w : Fin (dA * dB) → ℂ := (kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) V).mulVec u
    have hw : vecNormSq w = 1 := by
      have h1 : (vecNormSq w : ℂ) = vecInner u ((kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (Vᴴ * V)).mulVec u) := by
        rw [← vecInner_self]; dsimp [w]
        rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, kronMat_conjTranspose, Matrix.conjTranspose_one,
          kronMat_mul, Matrix.one_mul]
      rw [hV_iso, kronMat_one, Matrix.one_mulVec, vecInner_self, hu] at h1; exact_mod_cast h1
    have hσ_pure : (applyDensity (idTensorChannel dA N₁) (pureState u hu)).mat = vecOuter w w := by
      ext i j
      simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, pureState, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter, Matrix.of_apply, w, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [V, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      · intro k _ hk; exfalso; apply hk; apply Fin.ext; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (proposition1_a hdA N₀ N₁).2 dA hdA u hu
      (by rw [purePair_transfer_identity N₀ N₁ u u hu hu, hpt, hρ])
      (Or.inl ⟨w, hw, hσ_pure⟩)

end InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
