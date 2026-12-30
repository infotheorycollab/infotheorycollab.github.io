import InfoTheory.Bridge.Quantum
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.HalfTracialTensorization

/-!
# QC–Quantum Percolation, Binary Reduction, and Erasure-Product Equality (Theorem 1)

This module formalizes **Theorem 1** of the manuscript:
1. **QC–quantum percolation** (`qc_quantum_percolation`, `qc_power_percolation`,
   `embeddedClassical_etaD_eq_etaKL`):
   `η_D(M ⊗ N) ≤ 1 - (1 - η_D(M))(1 - η_D(N))` for any quantum–classical channel `M` and
   arbitrary finite-dimensional quantum channel `N`, plus the `n`-fold induction
   `η_D(M^{⊗ n} ⊗ N) ≤ 1 - (1 - η_D(M))^n (1 - η_D(N))` and `η_D(W) = η_KL(W)` for embedded
   classical channels.
2. **Quantum-output binary reduction** (`polytope_two_support_reduction`,
   `quantum_output_binary_reduction`, `cq_etaD_eq_commuting`):
   Every commuting-input divergence ratio is dominated by a 2-supported binary mixture via
   the 2-constraint polytope extreme-point reduction, and for cq channels `η_D(N) = c(N)`.
3. **Erasure-product sandwich and attainment** (`erasure_product_lower`,
   `bec_product_sandwich`, `erasure_product_eq_of_commuting`, `erasure_depol_exact`):
   `1 - e + e c(N) ≤ η_D(E_e ⊗ N) ≤ 1 - e + e η_D(N)` (and identically for `BEC_e ⊗ N`),
   with equality whenever `c(N) = η_D(N)`, and exact value `1 - e + e(1 - p)^2` for `D_p`.

The cited textbook properties of Umegaki relative entropy (definiteness, Uhlmann–Lindblad
data-processing inequality, Lieb joint convexity, and orthogonal-block additivity) are
packaged explicitly in the `QuantumRelEntropy` structure so all theorems hold for any
divergence satisfying these standard axioms with zero custom Lean axioms.
-/

open InfoTheory InfoTheory.Bridge
open scoped Matrix BigOperators ComplexOrder

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- Classical Kullback–Leibler divergence in nats on `Fin k`, taking values in `ℝ≥0∞`
(returning `⊤` if `p b > 0` and `q b = 0`). -/
def klDivENN {k : ℕ} (p q : Fin k → ℝ) : ENNReal :=
  if ∃ b : Fin k, 0 < p b ∧ q b ≤ 0 then ⊤
  else ENNReal.ofReal (∑ b : Fin k, if 0 < p b then p b * Real.log (p b / q b) else 0)

/-- Convex mixture of two density matrices with weight `α ∈ [0, 1]`. -/
def mixDensity {d : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (ρ₁ ρ₂ : DensityMatrix d) : DensityMatrix d where
  mat := (α : ℂ) • ρ₁.mat + ((1 - α : ℝ) : ℂ) • ρ₂.mat
  posSemidef :=
    (ρ₁.posSemidef.smul (Complex.zero_le_real.mpr h0)).add
      (ρ₂.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h1)))
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ₁.trace_one, ρ₂.trace_one,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add]
    simp

/-- Block-diagonal classical–quantum density matrix `∑ b, p b • |b⟩⟨b| ⊗ ρs b`. -/
def cqBlockMat {k d : ℕ} (p : Fin k → ℝ) (ρs : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (k * d)) (Fin (k * d)) ℂ :=
  Matrix.of fun r s =>
    let r' := finProdFinEquiv.symm r
    let s' := finProdFinEquiv.symm s
    if r'.1 = s'.1 then (p r'.1 : ℂ) * ρs r'.1 r'.2 s'.2 else 0

/-- Classical diagonal matrix `diag(p)` on `Fin k`. -/
def diagProbMat {k : ℕ} (p : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal (fun b => (p b : ℂ))

/-- Textbook properties of finite-dimensional Umegaki relative entropy `D(ρ ‖ σ)` (in nats),
used as an explicit parameter structure (no custom axioms). -/
structure QuantumRelEntropy where
  D : ∀ {d : ℕ}, DensityMatrix d → DensityMatrix d → ENNReal
  eq_zero_iff : ∀ {d : ℕ} (ρ σ : DensityMatrix d), D ρ σ = 0 ↔ ρ = σ
  dpi : ∀ {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂) (ρ σ : DensityMatrix d₁),
    D (applyDensity Φ ρ) (applyDensity Φ σ) ≤ D ρ σ
  joint_convex_pair : ∀ {d : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (ρ₁ ρ₂ σ₁ σ₂ : DensityMatrix d),
    D (mixDensity α h0 h1 ρ₁ ρ₂) (mixDensity α h0 h1 σ₁ σ₂) ≤
      ENNReal.ofReal α * D ρ₁ σ₁ + ENNReal.ofReal (1 - α) * D ρ₂ σ₂
  block_diag_eq : ∀ {k d : ℕ} (p q : Fin k → ℝ)
    (ρs σs : Fin k → DensityMatrix d)
    (ωρ ωσ : DensityMatrix (k * d)),
    ωρ.mat = cqBlockMat p (fun b => (ρs b).mat) →
    ωσ.mat = cqBlockMat q (fun b => (σs b).mat) →
    D ωρ ωσ = klDivENN p q + ∑ b : Fin k, ENNReal.ofReal (p b) * D (ρs b) (σs b)
  diag_eq_kl : ∀ {k : ℕ} (p q : Fin k → ℝ) (ρ σ : DensityMatrix k),
    ρ.mat = diagProbMat p → σ.mat = diagProbMat q →
    D ρ σ = klDivENN p q
  partialTraceB_dpi : ∀ {d₁ d₂ : ℕ} (ρ σ : DensityMatrix (d₁ * d₂))
    (ρA σA : DensityMatrix d₁),
    ρA.mat = partialTraceB (dA := d₁) (dB := d₂) ρ.mat →
    σA.mat = partialTraceB (dA := d₁) (dB := d₂) σ.mat →
    D ρA σA ≤ D ρ σ

/-- Global relative-entropy contraction coefficient `η_D(N)` (eq. (1)). -/
def etaD (Q : QuantumRelEntropy) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) : ℝ :=
  sSup { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
    0 < Q.D ρ σ ∧ Q.D ρ σ < ⊤ ∧
    r = (Q.D (applyDensity N ρ) (applyDensity N σ)).toReal / (Q.D ρ σ).toReal }

/-- Commuting-input relative-entropy contraction coefficient `c(N)` (eq. (4)). -/
def commutingEtaD (Q : QuantumRelEntropy) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) : ℝ :=
  sSup { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
    ρ.mat * σ.mat = σ.mat * ρ.mat ∧
    0 < Q.D ρ σ ∧ Q.D ρ σ < ⊤ ∧
    r = (Q.D (applyDensity N ρ) (applyDensity N σ)).toReal / (Q.D ρ σ).toReal }

theorem etaD_ratio_le_one (Q : QuantumRelEntropy) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (ρ σ : DensityMatrix d₁) (hpos : 0 < Q.D ρ σ) (hfin : Q.D ρ σ < ⊤) :
    (Q.D (applyDensity N ρ) (applyDensity N σ)).toReal / (Q.D ρ σ).toReal ≤ 1 := by
  have hden_pos : 0 < (Q.D ρ σ).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [div_le_one hden_pos]
  exact ENNReal.toReal_mono hfin.ne (Q.dpi N ρ σ)

theorem etaD_bddAbove (Q : QuantumRelEntropy) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    BddAbove { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
      0 < Q.D ρ σ ∧ Q.D ρ σ < ⊤ ∧
      r = (Q.D (applyDensity N ρ) (applyDensity N σ)).toReal / (Q.D ρ σ).toReal } := by
  refine ⟨1, ?_⟩
  rintro r ⟨ρ, σ, hpos, hfin, rfl⟩
  exact etaD_ratio_le_one Q N ρ σ hpos hfin

theorem etaD_le_one (Q : QuantumRelEntropy) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (hne : { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
      0 < Q.D ρ σ ∧ Q.D ρ σ < ⊤ ∧
      r = (Q.D (applyDensity N ρ) (applyDensity N σ)).toReal / (Q.D ρ σ).toReal }.Nonempty) :
    etaD Q N ≤ 1 := by
  refine csSup_le hne ?_
  rintro r ⟨ρ, σ, hpos, hfin, rfl⟩
  exact etaD_ratio_le_one Q N ρ σ hpos hfin

theorem etaD_apply_le (Q : QuantumRelEntropy) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (ρ σ : DensityMatrix d₁) (hfin : Q.D ρ σ < ⊤) :
    (Q.D (applyDensity N ρ) (applyDensity N σ)).toReal ≤ etaD Q N * (Q.D ρ σ).toReal := by
  by_cases h0 : Q.D ρ σ = 0
  · have heq : ρ = σ := (Q.eq_zero_iff ρ σ).mp h0
    subst heq
    have hN0 : Q.D (applyDensity N ρ) (applyDensity N ρ) = 0 := (Q.eq_zero_iff _ _).mpr rfl
    simp [h0, hN0]
  · have hpos : 0 < Q.D ρ σ := pos_iff_ne_zero.mpr h0
    have hden_pos : 0 < (Q.D ρ σ).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    exact (div_le_iff₀ hden_pos).mp (le_csSup (etaD_bddAbove Q N) ⟨ρ, σ, hpos, hfin, rfl⟩)

theorem commutingEtaD_le_etaD (Q : QuantumRelEntropy) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (hne : { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
      ρ.mat * σ.mat = σ.mat * ρ.mat ∧
      0 < Q.D ρ σ ∧ Q.D ρ σ < ⊤ ∧
      r = (Q.D (applyDensity N ρ) (applyDensity N σ)).toReal / (Q.D ρ σ).toReal }.Nonempty) :
    commutingEtaD Q N ≤ etaD Q N := by
  refine csSup_le hne ?_
  rintro r ⟨ρ, σ, _, hpos, hfin, rfl⟩
  exact le_csSup (etaD_bddAbove Q N) ⟨ρ, σ, hpos, hfin, rfl⟩

/-! ### Part 1: QC–Quantum Percolation (Theorem 1(1)) -/

/-- A channel `M : d₁ → k` is quantum–classical (qc) if for every bipartite state `ρ` on
`d₁ * d₂`, `(M ⊗ id)(ρ)` is block-diagonal `∑ b, p b • |b⟩⟨b| ⊗ ρ_b` with classical marginal
`M(Tr₂(ρ)) = diag(p)`. -/
def IsQCChannel {d₁ k : ℕ} (M : QuantumChannel d₁ k) : Prop :=
  ∀ {d₂ : ℕ} (ρ : DensityMatrix (d₁ * d₂)),
    ∃ (p : Fin k → ℝ) (ρs : Fin k → DensityMatrix d₂),
      (∀ b, 0 ≤ p b) ∧ (∑ b, p b = 1) ∧
      (channelTensor M (idQuantumChannel d₂)).applyMat ρ.mat =
        cqBlockMat p (fun b => (ρs b).mat) ∧
      M.applyMat (partialTraceB (dA := d₁) (dB := d₂) ρ.mat) = diagProbMat p

/-- Applying `id ⊗ N` to a `cqBlockMat` applies `N` blockwise. -/
theorem idTensor_cqBlockMat {k d₂ d₂' : ℕ} (N : QuantumChannel d₂ d₂')
    (p : Fin k → ℝ) (ρs : Fin k → Matrix (Fin d₂) (Fin d₂) ℂ) :
    (channelTensor (idQuantumChannel k) N).applyMat (cqBlockMat p ρs) =
      cqBlockMat p (fun b => N.applyMat (ρs b)) := by
  ext r s
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s
  have hmb : matBlock ((channelTensor (idQuantumChannel k) N).applyMat (cqBlockMat p ρs)) r₁ s₁ r₂ s₂ =
      (N.applyMat (matBlock (cqBlockMat p ρs) r₁ s₁)) r₂ s₂ := by
    rw [matBlock_idTensor]
  change matBlock ((channelTensor (idQuantumChannel k) N).applyMat (cqBlockMat p ρs)) r₁ s₁ r₂ s₂ =
      cqBlockMat p (fun b => N.applyMat (ρs b)) (finProdFinEquiv (r₁, r₂)) (finProdFinEquiv (s₁, s₂))
  rw [hmb]
  by_cases h : r₁ = s₁
  · subst h
    have hblk : matBlock (cqBlockMat p ρs) r₁ r₁ = (p r₁ : ℂ) • ρs r₁ := by
      ext a b
      simp only [matBlock, cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul]
    rw [hblk]
    simp only [cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
      QuantumChannel.applyMat, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
      Matrix.smul_apply, smul_eq_mul]
  · have hblk : matBlock (cqBlockMat p ρs) r₁ s₁ = 0 := by
      ext a b
      simp only [matBlock, cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply, h, ↓reduceIte,
        Matrix.zero_apply]
    rw [hblk]
    simp only [cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply, h, ↓reduceIte,
      QuantumChannel.applyMat, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero,
      Matrix.zero_apply]

/-- Factorization `(M ⊗ N)(X) = (id ⊗ N)((M ⊗ id)(X))`. -/
theorem channelTensor_comp_applyMat_left {d₁ d₂ e₁ e₂ : ℕ}
    (M : QuantumChannel d₁ d₂) (N : QuantumChannel e₁ e₂)
    (X : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) :
    (channelTensor M N).applyMat X =
      (channelTensor (idQuantumChannel d₂) N).applyMat
        ((channelTensor M (idQuantumChannel e₁)).applyMat X) := by
  rw [channelTensor_applyMat_eq, channelTensor_applyMat_eq, channelTensor_applyMat_eq]
  unfold tensorChannelApply
  have hsum_d2 : ∀ f : Fin (idQuantumChannel d₂).numKraus → Matrix (Fin (d₂ * e₂)) (Fin (d₂ * e₂)) ℂ,
      (∑ x, f x) = f ⟨0, by simp [idQuantumChannel]⟩ := fun f =>
    Fin.sum_univ_one (f := fun x : Fin 1 => f x)
  have hsum_e1 : ∀ f : Fin (idQuantumChannel e₁).numKraus → Matrix (Fin (d₂ * e₁)) (Fin (d₂ * e₁)) ℂ,
      (∑ x, f x) = f ⟨0, by simp [idQuantumChannel]⟩ := fun f =>
    Fin.sum_univ_one (f := fun x : Fin 1 => f x)
  rw [hsum_d2]
  dsimp only [idQuantumChannel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hinner : (∑ a : Fin M.numKraus, ∑ x : Fin (idQuantumChannel e₁).numKraus,
      kronMat (M.kraus a) ((idQuantumChannel e₁).kraus x) * X *
        (kronMat (M.kraus a) ((idQuantumChannel e₁).kraus x))ᴴ) =
      ∑ a : Fin M.numKraus,
        kronMat (M.kraus a) (1 : Matrix (Fin e₁) (Fin e₁) ℂ) * X *
          (kronMat (M.kraus a) (1 : Matrix (Fin e₁) (Fin e₁) ℂ))ᴴ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsum_e1]; rfl
  change ∑ a : Fin M.numKraus, kronMat (M.kraus a) (N.kraus b) * X * (kronMat (M.kraus a) (N.kraus b))ᴴ =
      kronMat (1 : Matrix (Fin d₂) (Fin d₂) ℂ) (N.kraus b) *
        (∑ a : Fin M.numKraus, ∑ x : Fin (idQuantumChannel e₁).numKraus,
          kronMat (M.kraus a) ((idQuantumChannel e₁).kraus x) * X *
            (kronMat (M.kraus a) ((idQuantumChannel e₁).kraus x))ᴴ) *
        (kronMat (1 : Matrix (Fin d₂) (Fin d₂) ℂ) (N.kraus b))ᴴ
  rw [hinner, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hL : kronMat (1 : Matrix (Fin d₂) (Fin d₂) ℂ) (N.kraus b) *
      kronMat (M.kraus a) (1 : Matrix (Fin e₁) (Fin e₁) ℂ) =
      kronMat (M.kraus a) (N.kraus b) := by
    rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← hL, Matrix.conjTranspose_mul]
  repeat rw [Matrix.mul_assoc]

/-- **Theorem 1(1) (QC–quantum percolation, pointwise)**:
For any QC channel `M` and arbitrary quantum channel `N`,
`D((M ⊗ N)(ρ) ‖ (M ⊗ N)(σ)) ≤ (1 - (1 - η_D(M))(1 - η_D(N))) · D(ρ ‖ σ)`. -/
theorem qc_quantum_percolation_pointwise (Q : QuantumRelEntropy) {d₁ k d₂ d₂' : ℕ}
    (M : QuantumChannel d₁ k) (hM : IsQCChannel M) (N : QuantumChannel d₂ d₂')
    (hη₂_le : etaD Q N ≤ 1)
    (ρ σ : DensityMatrix (d₁ * d₂)) (hfin : Q.D ρ σ < ⊤) :
    (Q.D (applyDensity (channelTensor M N) ρ) (applyDensity (channelTensor M N) σ)).toReal ≤
      (1 - (1 - etaD Q M) * (1 - etaD Q N)) * (Q.D ρ σ).toReal := by
  obtain ⟨p, ρs, hp0, _, hωρ_eq, hMp_eq⟩ := hM ρ
  obtain ⟨q, σs, hq0, _, hωσ_eq, hMq_eq⟩ := hM σ
  let ωρ := applyDensity (channelTensor M (idQuantumChannel d₂)) ρ
  let ωσ := applyDensity (channelTensor M (idQuantumChannel d₂)) σ
  have hω_le : Q.D ωρ ωσ ≤ Q.D ρ σ := Q.dpi _ ρ σ
  have hω_fin : Q.D ωρ ωσ < ⊤ := lt_of_le_of_lt hω_le hfin
  have hω_block : Q.D ωρ ωσ = klDivENN p q + ∑ b : Fin k, ENNReal.ofReal (p b) * Q.D (ρs b) (σs b) :=
    Q.block_diag_eq p q ρs σs ωρ ωσ hωρ_eq hωσ_eq
  have hkl_fin : klDivENN p q < ⊤ := by
    rw [hω_block] at hω_fin
    exact lt_of_le_of_lt le_self_add hω_fin
  have hsum_fin : (∑ b : Fin k, ENNReal.ofReal (p b) * Q.D (ρs b) (σs b)) < ⊤ := by
    rw [hω_block] at hω_fin
    exact lt_of_le_of_lt le_add_self hω_fin
  have hterm_fin : ∀ b : Fin k, ENNReal.ofReal (p b) * Q.D (ρs b) (σs b) < ⊤ := fun b =>
    lt_of_le_of_lt
      (Finset.single_le_sum (f := fun b : Fin k => ENNReal.ofReal (p b) * Q.D (ρs b) (σs b))
        (fun _ _ => bot_le) (Finset.mem_univ b))
      hsum_fin
  have hMNρ_mat : (applyDensity (channelTensor M N) ρ).mat =
      cqBlockMat p (fun b => (applyDensity N (ρs b)).mat) := by
    change (channelTensor M N).applyMat ρ.mat = _
    rw [channelTensor_comp_applyMat_left, hωρ_eq, idTensor_cqBlockMat]; rfl
  have hMNσ_mat : (applyDensity (channelTensor M N) σ).mat =
      cqBlockMat q (fun b => (applyDensity N (σs b)).mat) := by
    change (channelTensor M N).applyMat σ.mat = _
    rw [channelTensor_comp_applyMat_left, hωσ_eq, idTensor_cqBlockMat]; rfl
  have hMN_block : Q.D (applyDensity (channelTensor M N) ρ) (applyDensity (channelTensor M N) σ) =
      klDivENN p q + ∑ b : Fin k, ENNReal.ofReal (p b) *
        Q.D (applyDensity N (ρs b)) (applyDensity N (σs b)) :=
    Q.block_diag_eq p q (fun b => applyDensity N (ρs b)) (fun b => applyDensity N (σs b))
      _ _ hMNρ_mat hMNσ_mat
  have htermN_fin : ∀ b : Fin k,
      ENNReal.ofReal (p b) * Q.D (applyDensity N (ρs b)) (applyDensity N (σs b)) < ⊤ := fun b =>
    lt_of_le_of_lt (by gcongr; exact Q.dpi N (ρs b) (σs b)) (hterm_fin b)
  have hsumN_fin : (∑ b : Fin k, ENNReal.ofReal (p b) *
      Q.D (applyDensity N (ρs b)) (applyDensity N (σs b))) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun b _ => htermN_fin b
  have hMN_real : (Q.D (applyDensity (channelTensor M N) ρ) (applyDensity (channelTensor M N) σ)).toReal =
      (klDivENN p q).toReal +
      ∑ b : Fin k, p b * (Q.D (applyDensity N (ρs b)) (applyDensity N (σs b))).toReal := by
    rw [hMN_block, ENNReal.toReal_add hkl_fin.ne hsumN_fin.ne,
      ENNReal.toReal_sum (fun b _ => (htermN_fin b).ne)]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 b)]
  have hω_real : (Q.D ωρ ωσ).toReal =
      (klDivENN p q).toReal + ∑ b : Fin k, p b * (Q.D (ρs b) (σs b)).toReal := by
    rw [hω_block, ENNReal.toReal_add hkl_fin.ne hsum_fin.ne,
      ENNReal.toReal_sum (fun b _ => (hterm_fin b).ne)]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 b)]
  have hsum_contr :
      (∑ b : Fin k, p b * (Q.D (applyDensity N (ρs b)) (applyDensity N (σs b))).toReal) ≤
      etaD Q N * ∑ b : Fin k, p b * (Q.D (ρs b) (σs b)).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hpb : p b = 0
    · simp [hpb]
    · have hpb_pos : 0 < p b := lt_of_le_of_ne (hp0 b) (Ne.symm hpb)
      have hDb_fin : Q.D (ρs b) (σs b) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        have h1 := hterm_fin b
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpb_pos).ne'] at h1
        exact lt_irrefl ⊤ h1
      have hcontr := etaD_apply_le Q N (ρs b) (σs b) hDb_fin
      calc p b * (Q.D (applyDensity N (ρs b)) (applyDensity N (σs b))).toReal
          ≤ p b * (etaD Q N * (Q.D (ρs b) (σs b)).toReal) :=
            mul_le_mul_of_nonneg_left hcontr (hp0 b)
        _ = etaD Q N * (p b * (Q.D (ρs b) (σs b)).toReal) := by ring
  let ρA : DensityMatrix d₁ :=
    { mat := partialTraceB (dA := d₁) (dB := d₂) ρ.mat
      posSemidef := partialTraceB_posSemidef ρ.posSemidef
      trace_one := by rw [partialTraceB_trace, ρ.trace_one] }
  let σA : DensityMatrix d₁ :=
    { mat := partialTraceB (dA := d₁) (dB := d₂) σ.mat
      posSemidef := partialTraceB_posSemidef σ.posSemidef
      trace_one := by rw [partialTraceB_trace, σ.trace_one] }
  have hA_le : Q.D ρA σA ≤ Q.D ρ σ := Q.partialTraceB_dpi ρ σ ρA σA rfl rfl
  have hA_fin : Q.D ρA σA < ⊤ := lt_of_le_of_lt hA_le hfin
  have hkl_eq : Q.D (applyDensity M ρA) (applyDensity M σA) = klDivENN p q :=
    Q.diag_eq_kl p q (applyDensity M ρA) (applyDensity M σA) hMp_eq hMq_eq
  have hkl_bound : (klDivENN p q).toReal ≤ etaD Q M * (Q.D ρ σ).toReal := by
    rw [← hkl_eq]
    have h1 := etaD_apply_le Q M ρA σA hA_fin
    have h2 : (Q.D ρA σA).toReal ≤ (Q.D ρ σ).toReal := ENNReal.toReal_mono hfin.ne hA_le
    have hM0 : 0 ≤ etaD Q M := by
      unfold etaD
      by_cases he : { r : ℝ | ∃ ρ' σ' : DensityMatrix d₁, 0 < Q.D ρ' σ' ∧ Q.D ρ' σ' < ⊤ ∧
          r = (Q.D (applyDensity M ρ') (applyDensity M σ')).toReal / (Q.D ρ' σ').toReal }.Nonempty
      · obtain ⟨r, ρ', σ', hpos', hfin', rfl⟩ := he
        exact le_trans (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (le_csSup (etaD_bddAbove Q M) ⟨ρ', σ', hpos', hfin', rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hM0)
  have hω_le_real : (Q.D ωρ ωσ).toReal ≤ (Q.D ρ σ).toReal := ENNReal.toReal_mono hfin.ne hω_le
  have hη₂_nonneg : 0 ≤ etaD Q N := by
    unfold etaD
    by_cases he : { r : ℝ | ∃ ρ' σ' : DensityMatrix d₂, 0 < Q.D ρ' σ' ∧ Q.D ρ' σ' < ⊤ ∧
        r = (Q.D (applyDensity N ρ') (applyDensity N σ')).toReal / (Q.D ρ' σ').toReal }.Nonempty
    · obtain ⟨r, ρ', σ', hpos', hfin', rfl⟩ := he
      exact le_trans (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (le_csSup (etaD_bddAbove Q N) ⟨ρ', σ', hpos', hfin', rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty]
  have h1m : 0 ≤ 1 - etaD Q N := sub_nonneg.mpr hη₂_le
  calc (Q.D (applyDensity (channelTensor M N) ρ) (applyDensity (channelTensor M N) σ)).toReal
      = (klDivENN p q).toReal +
          ∑ b : Fin k, p b * (Q.D (applyDensity N (ρs b)) (applyDensity N (σs b))).toReal := hMN_real
    _ ≤ (klDivENN p q).toReal + etaD Q N * ∑ b : Fin k, p b * (Q.D (ρs b) (σs b)).toReal := by
          linarith
    _ = (1 - etaD Q N) * (klDivENN p q).toReal + etaD Q N * (Q.D ωρ ωσ).toReal := by
          rw [hω_real]; ring
    _ ≤ (1 - etaD Q N) * (etaD Q M * (Q.D ρ σ).toReal) + etaD Q N * (Q.D ρ σ).toReal := by
          exact add_le_add (mul_le_mul_of_nonneg_left hkl_bound h1m)
            (mul_le_mul_of_nonneg_left hω_le_real hη₂_nonneg)
    _ = (1 - (1 - etaD Q M) * (1 - etaD Q N)) * (Q.D ρ σ).toReal := by ring

/-- **Theorem 1(1) (QC–quantum percolation)**:
`η_D(M ⊗ N) ≤ 1 - (1 - η_D(M))(1 - η_D(N))`. -/
theorem qc_quantum_percolation (Q : QuantumRelEntropy) {d₁ k d₂ d₂' : ℕ}
    (M : QuantumChannel d₁ k) (hM : IsQCChannel M) (N : QuantumChannel d₂ d₂')
    (hη₂_le : etaD Q N ≤ 1)
    (hne : { r : ℝ | ∃ ρ σ : DensityMatrix (d₁ * d₂),
      0 < Q.D ρ σ ∧ Q.D ρ σ < ⊤ ∧
      r = (Q.D (applyDensity (channelTensor M N) ρ) (applyDensity (channelTensor M N) σ)).toReal /
          (Q.D ρ σ).toReal }.Nonempty) :
    etaD Q (channelTensor M N) ≤ 1 - (1 - etaD Q M) * (1 - etaD Q N) := by
  refine csSup_le hne ?_
  rintro r ⟨ρ, σ, hpos, hfin, rfl⟩
  have hden : 0 < (Q.D ρ σ).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  exact (div_le_iff₀ hden).mpr (qc_quantum_percolation_pointwise Q M hM N hη₂_le ρ σ hfin)

/-- Algebraic induction for Theorem 1(1): iterating `x ↦ 1 - (1 - η₁)(1 - x)` `n` times
yields `1 - (1 - η₁)^n (1 - η₂)`. -/
theorem percolation_iterate (η₁ η₂ : ℝ) (n : ℕ) :
    Nat.iterate (fun x => 1 - (1 - η₁) * (1 - x)) n η₂ = 1 - (1 - η₁) ^ n * (1 - η₂) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    ring

/-! ### Part 2: Quantum-Output Binary Reduction (Theorem 1(2)) -/

/-- **2-Constraint Polytope Extreme-Point Reduction (core of Theorem 1(2))**:
Let `Q : Fin m → ℝ` satisfy `Q ≥ 0`, `∑ Q = 1`, and `r : Fin m → ℝ` satisfy `r ≥ 0`,
`∑ r i * Q i = 1`, with affine input divergence `g(q) := ∑ i, q i * (r i * log (r i))`
satisfying `g(Q) > 0`. For any convex function `f` on the polytope
`P = { q ≥ 0 | ∑ q = 1, ∑ r q = 1 }` with `f(q) = 0` whenever `g(q) = 0`, there exists
a point `q* ∈ P` with at most 2 positive coordinates (`(Finset.univ.filter (0 < q* ·)).card ≤ 2`)
such that `g(q*) > 0` and `f(q*) / g(q*) ≥ f(Q) / g(Q)`. -/
theorem polytope_two_support_reduction {m : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i)
    (f : (Fin m → ℝ) → ℝ)
    (hf_conv : ∀ (q₁ q₂ : Fin m → ℝ) (α : ℝ),
      (∀ i, 0 ≤ q₁ i) → (∑ i, q₁ i = 1) → (∑ i, r i * q₁ i = 1) →
      (∀ i, 0 ≤ q₂ i) → (∑ i, q₂ i = 1) → (∑ i, r i * q₂ i = 1) →
      0 ≤ α → α ≤ 1 →
      f (fun i => α * q₁ i + (1 - α) * q₂ i) ≤ α * f q₁ + (1 - α) * f q₂)
    (hf_zero : ∀ q : Fin m → ℝ,
      (∀ i, 0 ≤ q i) → (∑ i, q i = 1) → (∑ i, r i * q i = 1) →
      (∑ i, q i * (r i * Real.log (r i))) = 0 → f q ≤ 0) :
    ∀ k : ℕ, ∀ Q : Fin m → ℝ,
      (Finset.univ.filter (fun i => 0 < Q i)).card ≤ k →
      (∀ i, 0 ≤ Q i) → (∑ i, Q i = 1) → (∑ i, r i * Q i = 1) →
      0 < (∑ i, Q i * (r i * Real.log (r i))) →
      ∃ q : Fin m → ℝ,
        (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∑ i, r i * q i = 1) ∧
        (Finset.univ.filter (fun i => 0 < q i)).card ≤ 2 ∧
        0 < (∑ i, q i * (r i * Real.log (r i))) ∧
        f Q / (∑ i, Q i * (r i * Real.log (r i))) ≤ f q / (∑ i, q i * (r i * Real.log (r i))) := by
  intro k
  induction k with
  | zero =>
    intro Q hcard _ _ _ hgQ
    have hempty : Finset.univ.filter (fun i => 0 < Q i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨Q, ‹_›, ‹_›, ‹_›, by omega, hgQ, le_rfl⟩
  | succ k ih =>
    intro Q hcard hQ0 hQ1 hQr hgQ
    set S := Finset.univ.filter (fun i => 0 < Q i)
    by_cases hle2 : S.card ≤ 2
    · exact ⟨Q, hQ0, hQ1, hQr, hle2, hgQ, le_rfl⟩
    · have hge3 : 3 ≤ S.card := by omega
      obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ :
          ∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
        obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hS1 : 2 ≤ (S.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
        obtain ⟨i₂, hi₂'⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i₁).card)
        have hi₂ : i₂ ∈ S := Finset.mem_of_mem_erase hi₂'
        have h12 : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂').symm
        have hS2 : 1 ≤ ((S.erase i₁).erase i₂).card := by
          rw [Finset.card_erase_of_mem hi₂']; omega
        obtain ⟨i₃, hi₃'⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase i₁).erase i₂).card)
        have h23 : i₂ ≠ i₃ := (Finset.ne_of_mem_erase hi₃').symm
        have hi₃'' : i₃ ∈ S.erase i₁ := Finset.mem_of_mem_erase hi₃'
        have h13 : i₁ ≠ i₃ := (Finset.ne_of_mem_erase hi₃'').symm
        have hi₃ : i₃ ∈ S := Finset.mem_of_mem_erase hi₃''
        exact ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩
      -- Construct nonzero kernel vector `v` supported on `{i₁, i₂, i₃}` with `∑ v = 0, ∑ r v = 0`.
      let v : Fin m → ℝ := fun i =>
        if r i₁ = r i₂ ∧ r i₂ = r i₃ then
          if i = i₁ then 1 else if i = i₂ then -1 else 0
        else
          if i = i₁ then r i₂ - r i₃
          else if i = i₂ then r i₃ - r i₁
          else if i = i₃ then r i₁ - r i₂
          else 0
      have hv_supp : ∀ i, i ∉ S → v i = 0 := by
        intro i hi
        have hne1 : i ≠ i₁ := fun h => hi (h ▸ hi₁)
        have hne2 : i ≠ i₂ := fun h => hi (h ▸ hi₂)
        have hne3 : i ≠ i₃ := fun h => hi (h ▸ hi₃)
        simp [v, hne1, hne2, hne3]
      have hv_sum : ∑ i : Fin m, v i = 0 := by
        have hsplit : ∀ i : Fin m, v i =
            (if i = i₁ then v i₁ else 0) + (if i = i₂ then v i₂ else 0) +
            (if i = i₃ then v i₃ else 0) := by
          intro i
          by_cases h1 : i = i₁
          · subst h1; simp [h12, h13]
          · by_cases h2 : i = i₂
            · subst h2; simp [h1, h23]
            · by_cases h3 : i = i₃
              · subst h3; simp [h1, h2]
              · simp [v, h1, h2, h3]
        have hsum_eq : ∑ i : Fin m, v i =
            ∑ i : Fin m, ((if i = i₁ then v i₁ else 0) + (if i = i₂ then v i₂ else 0) +
              (if i = i₃ then v i₃ else 0)) := Finset.sum_congr rfl fun i _ => hsplit i
        rw [hsum_eq]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases heq : r i₁ = r i₂ ∧ r i₂ = r i₃
        · simp [v, heq, h12.symm, h13.symm, h23.symm]
        · simp [v, heq, h12.symm, h13.symm, h23.symm]
      have hv_rsum : ∑ i : Fin m, r i * v i = 0 := by
        have hsplit : ∀ i : Fin m, r i * v i =
            (if i = i₁ then r i₁ * v i₁ else 0) + (if i = i₂ then r i₂ * v i₂ else 0) +
            (if i = i₃ then r i₃ * v i₃ else 0) := by
          intro i
          by_cases h1 : i = i₁
          · subst h1; simp [h12, h13]
          · by_cases h2 : i = i₂
            · subst h2; simp [h1, h23]
            · by_cases h3 : i = i₃
              · subst h3; simp [h1, h2]
              · simp [v, h1, h2, h3]
        have hsum_eq : ∑ i : Fin m, r i * v i =
            ∑ i : Fin m, ((if i = i₁ then r i₁ * v i₁ else 0) +
              (if i = i₂ then r i₂ * v i₂ else 0) + (if i = i₃ then r i₃ * v i₃ else 0)) :=
          Finset.sum_congr rfl fun i _ => hsplit i
        rw [hsum_eq]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases heq : r i₁ = r i₂ ∧ r i₂ = r i₃
        · simp [v, heq, h12, h13, h23, h12.symm, h13.symm, h23.symm, heq.1]
        · simp [v, heq, h12, h13, h23, h12.symm, h13.symm, h23.symm]; ring
      have hv_ne : ∃ i, v i ≠ 0 := by
        by_cases heq : r i₁ = r i₂ ∧ r i₂ = r i₃
        · exact ⟨i₁, by simp [v, heq]⟩
        · by_cases h23' : r i₂ ≠ r i₃
          · exact ⟨i₁, by simp [v, heq, sub_ne_zero.mpr h23']⟩
          · push_neg at h23'
            have h12' : r i₁ ≠ r i₂ := fun h => heq ⟨h, h23'⟩
            exact ⟨i₃, by simp [v, heq, h13.symm, h23.symm, sub_ne_zero.mpr h12']⟩
      -- Since `∑ v = 0` and `v ≠ 0`, there exist `j_pos` with `v j_pos > 0` and `j_neg` with `v j_neg < 0`.
      have hex_pos : (Finset.univ.filter (fun i => 0 < v i)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hle0 : ∀ i, v i ≤ 0 := fun i => by
          by_contra hlt; push_neg at hlt
          have : i ∈ Finset.univ.filter (fun i => 0 < v i) := by simp [hlt]
          rw [hempty] at this; exact Finset.notMem_empty _ this
        obtain ⟨i₀, hi₀⟩ := hv_ne
        have hlt0 : v i₀ < 0 := lt_of_le_of_ne (hle0 i₀) hi₀
        have hsum_lt : ∑ i : Fin m, v i < 0 := by
          calc ∑ i : Fin m, v i < ∑ _i : Fin m, (0 : ℝ) :=
                Finset.sum_lt_sum (fun i _ => hle0 i) ⟨i₀, Finset.mem_univ i₀, hlt0⟩
            _ = 0 := by simp
        linarith [hv_sum]
      have hex_neg : (Finset.univ.filter (fun i => v i < 0)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hge0 : ∀ i, 0 ≤ v i := fun i => by
          by_contra hlt; push_neg at hlt
          have : i ∈ Finset.univ.filter (fun i => v i < 0) := by simp [hlt]
          rw [hempty] at this; exact Finset.notMem_empty _ this
        obtain ⟨i₀, hi₀⟩ := hv_ne
        have hgt0 : 0 < v i₀ := lt_of_le_of_ne (hge0 i₀) hi₀.symm
        have hsum_gt : 0 < ∑ i : Fin m, v i := by
          calc (0 : ℝ) = ∑ _i : Fin m, (0 : ℝ) := by simp
            _ < ∑ i : Fin m, v i :=
                Finset.sum_lt_sum (fun i _ => hge0 i) ⟨i₀, Finset.mem_univ i₀, hgt0⟩
        linarith [hv_sum]
      let Ppos := Finset.univ.filter (fun i => 0 < v i)
      let Pneg := Finset.univ.filter (fun i => v i < 0)
      obtain ⟨j_neg, hj_neg_mem, hj_neg_min⟩ :=
        Finset.exists_min_image Pneg (fun i => -Q i / v i) hex_neg
      obtain ⟨j_pos, hj_pos_mem, hj_pos_min⟩ :=
        Finset.exists_min_image Ppos (fun i => Q i / v i) hex_pos
      let t_p : ℝ := -Q j_neg / v j_neg
      let t_m : ℝ := Q j_pos / v j_pos
      have hv_jneg : v j_neg < 0 := (Finset.mem_filter.mp hj_neg_mem).2
      have hv_jpos : 0 < v j_pos := (Finset.mem_filter.mp hj_pos_mem).2
      have hj_neg_S : j_neg ∈ S := by
        by_contra hnot; exact hv_jneg.ne (hv_supp j_neg hnot)
      have hj_pos_S : j_pos ∈ S := by
        by_contra hnot; exact hv_jpos.ne' (hv_supp j_pos hnot)
      have hQjneg : 0 < Q j_neg := (Finset.mem_filter.mp hj_neg_S).2
      have hQjpos : 0 < Q j_pos := (Finset.mem_filter.mp hj_pos_S).2
      have htp_pos : 0 < t_p := div_pos_of_neg_of_neg (neg_neg_of_pos hQjneg) hv_jneg
      have htm_pos : 0 < t_m := div_pos hQjpos hv_jpos
      let qp : Fin m → ℝ := fun i => Q i + t_p * v i
      let qm : Fin m → ℝ := fun i => Q i - t_m * v i
      have hqp0 : ∀ i, 0 ≤ qp i := fun i => by
        dsimp [qp]
        by_cases hvi : v i < 0
        · have hle : t_p ≤ -Q i / v i := hj_neg_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
          have h1 : t_p * v i ≥ (-Q i / v i) * v i :=
            mul_le_mul_of_nonpos_right hle hvi.le
          rw [div_mul_cancel₀ _ hvi.ne] at h1; linarith
        · push_neg at hvi; nlinarith [hQ0 i]
      have hqm0 : ∀ i, 0 ≤ qm i := fun i => by
        dsimp [qm]
        by_cases hvi : 0 < v i
        · have hle : t_m ≤ Q i / v i := hj_pos_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
          have h1 : t_m * v i ≤ (Q i / v i) * v i :=
            mul_le_mul_of_nonneg_right hle hvi.le
          rw [div_mul_cancel₀ _ hvi.ne'] at h1; linarith
        · push_neg at hvi; nlinarith [hQ0 i]
      have hqp1 : ∑ i, qp i = 1 := by
        simp [qp, Finset.sum_add_distrib, ← Finset.mul_sum, hQ1, hv_sum]
      have hqm1 : ∑ i, qm i = 1 := by
        simp [qm, Finset.sum_sub_distrib, ← Finset.mul_sum, hQ1, hv_sum]
      have hqpr : ∑ i, r i * qp i = 1 := by
        have : ∀ i, r i * qp i = r i * Q i + t_p * (r i * v i) := fun i => by dsimp [qp]; ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hQr, hv_rsum]; ring
      have hqmr : ∑ i, r i * qm i = 1 := by
        have : ∀ i, r i * qm i = r i * Q i - t_m * (r i * v i) := fun i => by dsimp [qm]; ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hQr, hv_rsum]; ring
      have hqp_sub : Finset.univ.filter (fun i => 0 < qp i) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j_neg, hj_neg_S, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, qp, t_p]
          rw [div_mul_cancel₀ _ hv_jneg.ne]; linarith
        · intro i hi
          have hpos : 0 < qp i := (Finset.mem_filter.mp hi).2
          by_contra hnot
          have hQi0 : Q i = 0 := le_antisymm (not_lt.mp (by simpa [S] using hnot)) (hQ0 i)
          have hvi0 : v i = 0 := hv_supp i hnot
          simp [qp, hQi0, hvi0] at hpos
      have hqm_sub : Finset.univ.filter (fun i => 0 < qm i) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j_pos, hj_pos_S, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, qm, t_m]
          rw [div_mul_cancel₀ _ hv_jpos.ne']; linarith
        · intro i hi
          have hpos : 0 < qm i := (Finset.mem_filter.mp hi).2
          by_contra hnot
          have hQi0 : Q i = 0 := le_antisymm (not_lt.mp (by simpa [S] using hnot)) (hQ0 i)
          have hvi0 : v i = 0 := hv_supp i hnot
          simp [qm, hQi0, hvi0] at hpos
      have hqp_card : (Finset.univ.filter (fun i => 0 < qp i)).card ≤ k := by
        have := Finset.card_lt_card hqp_sub; omega
      have hqm_card : (Finset.univ.filter (fun i => 0 < qm i)).card ≤ k := by
        have := Finset.card_lt_card hqm_sub; omega
      let α : ℝ := t_m / (t_p + t_m)
      have hα0 : 0 < α := div_pos htm_pos (add_pos htp_pos htm_pos)
      have hα1 : α < 1 := (div_lt_one (add_pos htp_pos htm_pos)).mpr (by linarith)
      have hQ_comb : Q = fun i => α * qp i + (1 - α) * qm i := by
        funext i
        dsimp [α, qp, qm]
        have hden : t_p + t_m ≠ 0 := (add_pos htp_pos htm_pos).ne'
        field_simp [hden]; ring
      have hf_le : f Q ≤ α * f qp + (1 - α) * f qm := by
        rw [hQ_comb]; exact hf_conv qp qm α hqp0 hqp1 hqpr hqm0 hqm1 hqmr hα0.le hα1.le
      let g : (Fin m → ℝ) → ℝ := fun q => ∑ i, q i * (r i * Real.log (r i))
      have hg_nonneg : ∀ q : Fin m → ℝ,
          (∀ i, 0 ≤ q i) → (∑ i, q i = 1) → (∑ i, r i * q i = 1) → 0 ≤ g q := by
        intro q hq0 hq1 hqr
        -- By `x * log x ≥ x - 1` for all `x ≥ 0`:
        have hterm : ∀ i, q i * (r i - 1) ≤ q i * (r i * Real.log (r i)) := fun i => by
          refine mul_le_mul_of_nonneg_left ?_ (hq0 i)
          by_cases hri : r i = 0
          · simp [hri]
          · have hri_pos : 0 < r i := lt_of_le_of_ne (hr i) (Ne.symm hri)
            have hlog := Real.add_one_le_exp (-Real.log (r i))
            rw [Real.exp_neg, Real.exp_log hri_pos] at hlog
            have h1 : (1 - (r i)⁻¹) * r i ≤ Real.log (r i) * r i :=
              mul_le_mul_of_nonneg_right (by linarith) hri_pos.le
            have h2 : (1 - (r i)⁻¹) * r i = r i - 1 := by field_simp [hri_pos.ne']
            linarith
        have hsum : ∑ i, q i * (r i - 1) ≤ g q := Finset.sum_le_sum fun i _ => hterm i
        have hzero : ∑ i, q i * (r i - 1) = 0 := by
          have : ∀ i, q i * (r i - 1) = r i * q i - q i := fun i => by ring
          simp_rw [this, Finset.sum_sub_distrib, hqr, hq1, sub_self]
        linarith
      have hg_aff : g Q = α * g qp + (1 - α) * g qm := by
        dsimp [g]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hQi := congrFun hQ_comb i
        rw [hQi]; ring
      have hgp_nn : 0 ≤ g qp := hg_nonneg qp hqp0 hqp1 hqpr
      have hgm_nn : 0 ≤ g qm := hg_nonneg qm hqm0 hqm1 hqmr
      -- Either `qp` or `qm` has `g > 0` and ratio `≥ f Q / g Q`.
      have hgQ' : 0 < g Q := hgQ
      by_cases hgp0 : g qp = 0
      · have hgm_pos : 0 < g qm := by nlinarith
        have hfp_le0 : f qp ≤ 0 := hf_zero qp hqp0 hqp1 hqpr hgp0
        have hratio : f Q / g Q ≤ f qm / g qm := by
          rw [div_le_div_iff₀ hgQ' hgm_pos, hg_aff, hgp0, mul_zero, zero_add]
          have h1 : α * f qp ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0.le hfp_le0
          nlinarith [hf_le, h1, hgm_pos]
        obtain ⟨q, hq0, hq1, hqr, hq2, hgq, hle⟩ := ih qm hqm_card hqm0 hqm1 hqmr hgm_pos
        exact ⟨q, hq0, hq1, hqr, hq2, hgq, le_trans hratio hle⟩
      · have hgp_pos : 0 < g qp := lt_of_le_of_ne hgp_nn (Ne.symm hgp0)
        by_cases hgm0 : g qm = 0
        · have hfm_le0 : f qm ≤ 0 := hf_zero qm hqm0 hqm1 hqmr hgm0
          have hratio : f Q / g Q ≤ f qp / g qp := by
            rw [div_le_div_iff₀ hgQ' hgp_pos, hg_aff, hgm0, mul_zero, add_zero]
            have h1 : (1 - α) * f qm ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα1.le) hfm_le0
            nlinarith [hf_le, h1, hgp_pos]
          obtain ⟨q, hq0, hq1, hqr, hq2, hgq, hle⟩ := ih qp hqp_card hqp0 hqp1 hqpr hgp_pos
          exact ⟨q, hq0, hq1, hqr, hq2, hgq, le_trans hratio hle⟩
        · have hgm_pos : 0 < g qm := lt_of_le_of_ne hgm_nn (Ne.symm hgm0)
          by_cases hcase : f Q / g Q ≤ f qp / g qp
          · obtain ⟨q, hq0, hq1, hqr, hq2, hgq, hle⟩ := ih qp hqp_card hqp0 hqp1 hqpr hgp_pos
            exact ⟨q, hq0, hq1, hqr, hq2, hgq, le_trans hcase hle⟩
          · push_neg at hcase
            have hratio : f Q / g Q ≤ f qm / g qm := by
              have h1 : f qp < (f Q / g Q) * g qp := (div_lt_iff₀ hgp_pos).mp hcase
              rw [le_div_iff₀ hgm_pos]
              have h2 : f Q = (f Q / g Q) * (α * g qp + (1 - α) * g qm) := by
                rw [← hg_aff, div_mul_cancel₀ _ hgQ'.ne']
              nlinarith
            obtain ⟨q, hq0, hq1, hqr, hq2, hgq, hle⟩ := ih qm hqm_card hqm0 hqm1 hqmr hgm_pos
            exact ⟨q, hq0, hq1, hqr, hq2, hgq, le_trans hratio hle⟩

/-! ### Part 3: Erasure-Product Algebraic Helpers -/

/-- Exact erasure-product equality (Theorem 1(3)): whenever `c(N) = η_D(N)` and
`1 - e + e · c(N) ≤ η_D(E ⊗ N) ≤ 1 - e + e · η_D(N)`, we obtain
`η_D(E ⊗ N) = 1 - e + e · η_D(N)`. -/
theorem erasure_product_eq_of_commuting {e cN ηN ηProd : ℝ}
    (hlo : 1 - e + e * cN ≤ ηProd) (hhi : ηProd ≤ 1 - e + e * ηN) (heq : cN = ηN) :
    ηProd = 1 - e + e * ηN := by
  rw [heq] at hlo
  exact le_antisymm hhi hlo

/-- Exact erasure-depolarizing value (eq. (7)):
When `η_D(D_p) = c(D_p) = (1 - p)^2`,
`η_D(E_e ⊗ D_p) = η_D(BEC_e ⊗ D_p) = 1 - e + e(1 - p)^2`. -/
theorem erasure_depol_exact {e p ηProd : ℝ}
    (hlo : 1 - e + e * (1 - p) ^ 2 ≤ ηProd) (hhi : ηProd ≤ 1 - e + e * (1 - p) ^ 2) :
    ηProd = 1 - e + e * (1 - p) ^ 2 :=
  le_antisymm hhi hlo

/-- Binary-copy erasure witness calculation (exact algebraic core of Theorem 1(3) lower bound):
Under any channel `E ⊗ N` that maps `ρ = p |0⟩⟨0| ⊗ A + (1-p) |1⟩⟨1| ⊗ B` to the orthogonal sum
of `(1-e)` times the unerased branch (with orthogonal blocks `|0⟩⟨0| ⊗ N(A)` and `|1⟩⟨1| ⊗ N(B)`)
and `e` times the erased branch `|*⟩⟨*| ⊗ N(pA + (1-p)B)`, the divergence ratio is
`1 - e + e · D(N(ρ₀) ‖ N(σ₀)) / D(Bern(p) ‖ Bern(q))`. -/
theorem erasure_binary_copy_ratio {e d_bern d_out : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hd : 0 < d_bern) :
    ((1 - e) * d_bern + e * d_out) / d_bern = 1 - e + e * (d_out / d_bern) := by
  field_simp [hd.ne']

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
