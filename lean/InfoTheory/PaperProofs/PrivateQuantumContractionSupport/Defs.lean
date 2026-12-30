import InfoTheory.Bridge.Quantum
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.FidelityAndChernoff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions and Preliminaries for Private Quantum Contraction

Defines:
- Trace adjoint `adjointMat` of a `QuantumChannel` and its duality/positivity properties
- Pure `ε`-local differential privacy (`IsPurePrivate`)
- Finite Hilbert projective diameter (`HasProjDiameterBound`, `HasExactProjDiameter`)
- Cross-ratio and adjoint projective diameter bounds
- Support-restriction isometry `restrictOutputSupport` and `restrictInputSupport`
- Natural-log Umegaki relative entropy `umegakiRelEnt`, Petz order-2 chi-square `petzChiSq`,
  Petz order-2 Rényi divergence `petzRenyiTwo`, sandwiched order-1/2 Rényi divergence `sandwichedRenyiHalf`
- Symmetric monotone Fisher metric kernels `cKernel`, endpoint metrics `metricG_A`, `metricG_H`,
  BKM metric `metricG_BKM`, and integral metrics `metricG_integral`
- Binary randomized response channel `binaryRRChannel` with proofs of pure `ε`-privacy and exact diameter `2ε`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

namespace InfoTheory.PaperProofs.PrivateQuantumContraction

noncomputable section

/-! ### 1. Matrix PSD Order, Support Inclusion, and Adjoint -/

/-- Support inclusion `ker σ ⊆ ker ρ`, equivalent to `supp(ρ) ⊆ supp(σ)` for Hermitian matrices. -/
def SuppIncluded {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ v : Fin d → ℂ, σ.mulVec v = 0 → ρ.mulVec v = 0

/-- Trace adjoint `T*(E) = ∑_a K_aᴴ E K_a` of a quantum channel `T`. -/
def adjointMat {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    (E : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  ∑ a : Fin T.numKraus, (T.kraus a)ᴴ * E * T.kraus a

lemma adjointMat_one {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) :
    adjointMat T 1 = 1 := by
  simp only [adjointMat, Matrix.mul_one]
  exact T.tracePreserving

lemma adjointMat_add {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    (E F : Matrix (Fin d₂) (Fin d₂) ℂ) :
    adjointMat T (E + F) = adjointMat T E + adjointMat T F := by
  simp only [adjointMat, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma adjointMat_sub {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    (E F : Matrix (Fin d₂) (Fin d₂) ℂ) :
    adjointMat T (E - F) = adjointMat T E - adjointMat T F := by
  simp only [adjointMat, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma adjointMat_smul {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    (c : ℂ) (E : Matrix (Fin d₂) (Fin d₂) ℂ) :
    adjointMat T (c • E) = c • adjointMat T E := by
  simp only [adjointMat, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma adjointMat_sum {d₁ d₂ : ℕ} {ι : Type*} (T : QuantumChannel d₁ d₂)
    (s : Finset ι) (f : ι → Matrix (Fin d₂) (Fin d₂) ℂ) :
    adjointMat T (∑ i ∈ s, f i) = ∑ i ∈ s, adjointMat T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjointMat]
  | @insert i s hi ih => rw [Finset.sum_insert hi, adjointMat_add, ih, Finset.sum_insert hi]

lemma applyMat_add {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    (A B : Matrix (Fin d₁) (Fin d₁) ℂ) :
    T.applyMat (A + B) = T.applyMat A + T.applyMat B := by
  simp only [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma applyMat_sub {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    (A B : Matrix (Fin d₁) (Fin d₁) ℂ) :
    T.applyMat (A - B) = T.applyMat A - T.applyMat B := by
  simp only [QuantumChannel.applyMat, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma applyMat_smul {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    T.applyMat (c • A) = c • T.applyMat A := by
  simp only [QuantumChannel.applyMat, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma applyMat_sum {d₁ d₂ : ℕ} {ι : Type*} (T : QuantumChannel d₁ d₂)
    (s : Finset ι) (f : ι → Matrix (Fin d₁) (Fin d₁) ℂ) :
    T.applyMat (∑ i ∈ s, f i) = ∑ i ∈ s, T.applyMat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [QuantumChannel.applyMat]
  | @insert i s hi ih => rw [Finset.sum_insert hi, applyMat_add, ih, Finset.sum_insert hi]

lemma applyMat_posSemidef {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} (hA : A.PosSemidef) :
    (T.applyMat A).PosSemidef := by
  classical
  unfold QuantumChannel.applyMat
  have hsum : ∀ s : Finset (Fin T.numKraus),
      (∑ a ∈ s, T.kraus a * A * (T.kraus a)ᴴ).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hA.mul_mul_conjTranspose_same (T.kraus a)).add ih
  exact hsum Finset.univ

lemma adjointMat_posSemidef {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    {E : Matrix (Fin d₂) (Fin d₂) ℂ} (hE : E.PosSemidef) :
    (adjointMat T E).PosSemidef := by
  classical
  unfold adjointMat
  have hsum : ∀ s : Finset (Fin T.numKraus),
      (∑ a ∈ s, (T.kraus a)ᴴ * E * T.kraus a).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hE.conjTranspose_mul_mul_same (T.kraus a)).add ih
  exact hsum Finset.univ

lemma trace_mul_applyMat {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    (E : Matrix (Fin d₂) (Fin d₂) ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (E * T.applyMat A).trace = (adjointMat T E * A).trace := by
  simp only [QuantumChannel.applyMat, adjointMat, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc (E * (T.kraus a * A * (T.kraus a)ᴴ)).trace
      = ((E * T.kraus a * A) * (T.kraus a)ᴴ).trace := by simp [Matrix.mul_assoc]
    _ = ((T.kraus a)ᴴ * (E * T.kraus a * A)).trace := Matrix.trace_mul_comm _ _
    _ = ((T.kraus a)ᴴ * E * T.kraus a * A).trace := by simp [Matrix.mul_assoc]

lemma applyMat_trace {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (T.applyMat A).trace = A.trace := by
  have h := trace_mul_applyMat T 1 A
  rw [Matrix.one_mul, adjointMat_one, Matrix.one_mul] at h
  exact h

lemma applyMat_isHermitian {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} (hA : A.IsHermitian) :
    (T.applyMat A).IsHermitian := by
  unfold QuantumChannel.applyMat Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

lemma adjointMat_isHermitian {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂)
    {E : Matrix (Fin d₂) (Fin d₂) ℂ} (hE : E.IsHermitian) :
    (adjointMat T E).IsHermitian := by
  unfold adjointMat Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hE.eq, Matrix.mul_assoc]

lemma trace_posSemidef_mul_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hAh : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hM : (CFC.sqrt A * B * (CFC.sqrt A)ᴴ).PosSemidef :=
    hB.mul_mul_conjTranspose_same (CFC.sqrt A)
  have htr : (A * B).trace = (CFC.sqrt A * B * (CFC.sqrt A)ᴴ).trace := by
    calc (A * B).trace = (CFC.sqrt A * CFC.sqrt A * B).trace := by rw [hsq]
      _ = (CFC.sqrt A * (CFC.sqrt A * B)).trace := by rw [Matrix.mul_assoc]
      _ = (CFC.sqrt A * B * CFC.sqrt A).trace := Matrix.trace_mul_comm _ _
      _ = (CFC.sqrt A * B * (CFC.sqrt A)ᴴ).trace := by rw [hAh.eq]
  rw [htr, hM.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simpa using hM.eigenvalues_nonneg i

lemma trace_posSemidef_mul_im {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

lemma trace_posSemidef_mul_pos {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) (hBne : B ≠ 0) :
    0 < (A * B).trace.re := by
  have hAh : A.IsHermitian := hA.isHermitian
  have hU := hermitian_eigenvector_unitary_left hAh
  have hBtr : 0 < B.trace.re := by
    rw [hB.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    have hex : ∃ i, 0 < hB.isHermitian.eigenvalues i := by
      by_contra hall
      push_neg at hall
      apply hBne
      rw [hermitian_spectral_eq hB.isHermitian]
      have hdiag : Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ)) = 0 := by
        ext i j; by_cases hij : i = j
        · subst hij
          have h0 : hB.isHermitian.eigenvalues i = 0 :=
            le_antisymm (hall i) (hB.eigenvalues_nonneg i)
          simp [h0]
        · simp [hij]
      rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.sum_pos' (fun i _ => by simpa using hB.eigenvalues_nonneg i)
      ⟨i0, Finset.mem_univ i0, by simpa using hi0⟩
  have hmin : ∃ c : ℝ, 0 < c ∧ (A - (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      haveI : IsEmpty (Fin d) := Finset.univ_eq_empty_iff.mp hempty
      exact hBne (Subsingleton.elim B 0)
    let c := (Finset.univ.image hAh.eigenvalues).min' (hne.image _)
    have hc_pos : 0 < c := by
      have hmem := Finset.min'_mem (Finset.univ.image hAh.eigenvalues) (hne.image _)
      rw [Finset.mem_image] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      dsimp [c]
      rw [← hi]
      exact hA.eigenvalues_pos i
    refine ⟨c, hc_pos, ?_⟩
    rw [hermitian_spectral_eq hAh]
    have hdiag_c : Matrix.diagonal (fun _ : Fin d => (c : ℂ)) = (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    have h1 : (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (hAh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun _ => (c : ℂ)) *
        (hAh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
      rw [hdiag_c, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hermitian_eigenvector_unitary_right hAh]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hD : (Matrix.diagonal (fun i => (hAh.eigenvalues i : ℂ)) -
        Matrix.diagonal (fun _ => (c : ℂ))).PosSemidef := by
      have heq : Matrix.diagonal (fun i => (hAh.eigenvalues i : ℂ)) -
          Matrix.diagonal (fun _ => (c : ℂ)) =
          Matrix.diagonal (fun i => ((hAh.eigenvalues i - c : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [heq]
      exact diagonal_real_posSemidef _ fun i =>
        sub_nonneg.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact hD.mul_mul_conjTranspose_same _
  obtain ⟨c, hc_pos, hAc⟩ := hmin
  have hge := trace_posSemidef_mul_nonneg hAc hB
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hge
  nlinarith

lemma posDef_of_posSemidef_of_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) : B.PosDef := by
  have hB : B = A + (B - A) := by abel
  rw [hB]
  exact hA.add_posSemidef hBA

/-! ### 2. Pure Privacy and Hilbert Projective Diameter -/

/-- Pure `ε`-local differential privacy: `T(ρ) ≤ e^ε T(σ)` in PSD order for all states `ρ, σ`. -/
def IsPurePrivate {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ ρ σ : DensityMatrix d₁,
    ((Real.exp ε : ℂ) • T.applyMat σ.mat - T.applyMat ρ.mat).PosSemidef

/-- Finite Hilbert projective diameter bound `Δ(T) ≤ Δ`: for every pair of states `ρ, σ`,
    there exist `0 < l ≤ u` with `u / l ≤ e^Δ` such that `l T(σ) ≤ T(ρ) ≤ u T(σ)`. -/
def HasProjDiameterBound {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∀ ρ σ : DensityMatrix d₁,
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u / l ≤ Real.exp Δ ∧
      (T.applyMat ρ.mat - (l : ℂ) • T.applyMat σ.mat).PosSemidef ∧
      ((u : ℂ) • T.applyMat σ.mat - T.applyMat ρ.mat).PosSemidef

/-- Exact Hilbert projective diameter `Δ(T) = Δ`. -/
def HasExactProjDiameter {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) (Δ : ℝ) : Prop :=
  HasProjDiameterBound T Δ ∧ ∀ Δ' : ℝ, Δ' < Δ → ¬ HasProjDiameterBound T Δ'

lemma isPurePrivate_imp_projDiameter {d₁ d₂ : ℕ} {T : QuantumChannel d₁ d₂} {ε : ℝ}
    (hT : IsPurePrivate T ε) : HasProjDiameterBound T (2 * ε) := by
  refine ⟨by linarith [hT.1], fun ρ σ => ?_⟩
  refine ⟨Real.exp (-ε), Real.exp ε, Real.exp_pos _, Real.exp_le_exp.mpr (by linarith [hT.1]), ?_, ?_, hT.2 ρ σ⟩
  · rw [← Real.exp_sub]; ring_nf; exact le_rfl
  · have hswap := hT.2 σ ρ
    have hsmul := hswap.smul (Complex.zero_le_real.mpr (Real.exp_pos (-ε)).le)
    have heq : (Real.exp (-ε) : ℂ) • ((Real.exp ε : ℂ) • T.applyMat ρ.mat - T.applyMat σ.mat) =
        T.applyMat ρ.mat - (Real.exp (-ε) : ℂ) • T.applyMat σ.mat := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, Complex.ofReal_one, one_smul]
    rwa [heq] at hsmul

/-- Cross-ratio inequality (eq. (4) in Section II): for any states `ρ, σ` and PSD tests `E, J`,
    `Tr(E T ρ) Tr(J T σ) ≤ e^Δ Tr(E T σ) Tr(J T ρ)`. -/
lemma crossRatio_le_exp_diam {d₁ d₂ : ℕ} {T : QuantumChannel d₁ d₂} {Δ : ℝ}
    (hT : HasProjDiameterBound T Δ)
    (ρ σ : DensityMatrix d₁)
    {E J : Matrix (Fin d₂) (Fin d₂) ℂ} (hE : E.PosSemidef) (hJ : J.PosSemidef) :
    (E * T.applyMat ρ.mat).trace.re * (J * T.applyMat σ.mat).trace.re ≤
      Real.exp Δ * ((E * T.applyMat σ.mat).trace.re * (J * T.applyMat ρ.mat).trace.re) := by
  obtain ⟨l, u, hl, _, hul, hlow, hup⟩ := hT.2 ρ σ
  have h1 : (E * T.applyMat ρ.mat).trace.re ≤ u * (E * T.applyMat σ.mat).trace.re := by
    have hnn := trace_posSemidef_mul_nonneg hE hup
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
    linarith
  have h2 : l * (J * T.applyMat σ.mat).trace.re ≤ (J * T.applyMat ρ.mat).trace.re := by
    have hnn := trace_posSemidef_mul_nonneg hJ hlow
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
    linarith
  have hEσ : 0 ≤ (E * T.applyMat σ.mat).trace.re :=
    trace_posSemidef_mul_nonneg hE (applyMat_posSemidef T σ.posSemidef)
  have hJσ : 0 ≤ (J * T.applyMat σ.mat).trace.re :=
    trace_posSemidef_mul_nonneg hJ (applyMat_posSemidef T σ.posSemidef)
  have hu_le : u ≤ Real.exp Δ * l := (div_le_iff₀ hl).mp hul
  have h3 : (E * T.applyMat ρ.mat).trace.re * (J * T.applyMat σ.mat).trace.re ≤
      u * ((E * T.applyMat σ.mat).trace.re * (J * T.applyMat σ.mat).trace.re) := by
    nlinarith
  have h4 : u * ((E * T.applyMat σ.mat).trace.re * (J * T.applyMat σ.mat).trace.re) ≤
      Real.exp Δ * (l * ((E * T.applyMat σ.mat).trace.re * (J * T.applyMat σ.mat).trace.re)) := by
    have hprod : 0 ≤ (E * T.applyMat σ.mat).trace.re * (J * T.applyMat σ.mat).trace.re :=
      mul_nonneg hEσ hJσ
    nlinarith
  have h5 : l * ((E * T.applyMat σ.mat).trace.re * (J * T.applyMat σ.mat).trace.re) ≤
      (E * T.applyMat σ.mat).trace.re * (J * T.applyMat ρ.mat).trace.re := by
    nlinarith
  nlinarith [Real.exp_pos Δ]

/-- Adjoint projective diameter bound: if `T*(E)` and `T*(J)` are positive definite, then
    there exist `0 < l ≤ u` with `u / l ≤ e^Δ` such that `l T*(J) ≤ T*(E) ≤ u T*(J)`. -/
lemma adjoint_projDiameter_bound {d₁ d₂ : ℕ} {T : QuantumChannel d₁ d₂} {Δ : ℝ}
    (hT : HasProjDiameterBound T Δ)
    {E J : Matrix (Fin d₂) (Fin d₂) ℂ} (hE : E.PosSemidef) (hJ : J.PosSemidef)
    (hTE : (adjointMat T E).PosDef) (hTJ : (adjointMat T J).PosDef) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u / l ≤ Real.exp Δ ∧
      (adjointMat T E - (l : ℂ) • adjointMat T J).PosSemidef ∧
      ((u : ℂ) • adjointMat T J - adjointMat T E).PosSemidef := by
  by_cases hd0 : d₁ = 0
  · subst hd0
    refine ⟨1, 1, zero_lt_one, le_rfl, by simp [Real.one_le_exp hT.1], ?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨by ext i; exact Fin.elim0 i, fun x => by simp [dotProduct]⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨by ext i; exact Fin.elim0 i, fun x => by simp [dotProduct]⟩
  · -- For d₁ > 0, use the minimum and maximum eigenvalues of (T*J)^{-1/2} (T*E) (T*J)^{-1/2}.
    have : Nonempty (Fin d₁) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    let TJ := adjointMat T J
    let TE := adjointMat T E
    let UJ : Matrix (Fin d₁) (Fin d₁) ℂ := hTJ.isHermitian.eigenvectorUnitary
    let invSqrtTJ : Matrix (Fin d₁) (Fin d₁) ℂ :=
      UJ * Matrix.diagonal (fun i => (((Real.sqrt (hTJ.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) * UJᴴ
    let sqrtTJ : Matrix (Fin d₁) (Fin d₁) ℂ :=
      UJ * Matrix.diagonal (fun i => (Real.sqrt (hTJ.isHermitian.eigenvalues i) : ℂ)) * UJᴴ
    have hUJ_L : UJᴴ * UJ = 1 := hermitian_eigenvector_unitary_left hTJ.isHermitian
    have hUJ_R : UJ * UJᴴ = 1 := hermitian_eigenvector_unitary_right hTJ.isHermitian
    have hsqrt_h : sqrtTJ.IsHermitian :=
      (diagonal_real_posSemidef _ (fun i => Real.sqrt_nonneg _)).mul_mul_conjTranspose_same UJ |>.isHermitian
    have hinv_h : invSqrtTJ.IsHermitian :=
      (diagonal_real_posSemidef _ (fun i => inv_nonneg.mpr (Real.sqrt_nonneg _))).mul_mul_conjTranspose_same UJ |>.isHermitian
    have hprod_id : sqrtTJ * invSqrtTJ = 1 := by
      dsimp [sqrtTJ, invSqrtTJ]
      rw [unitary_conj_mul hUJ_L, Matrix.diagonal_mul_diagonal]
      have hdiag : Matrix.diagonal (fun i : Fin d₁ =>
          (Real.sqrt (hTJ.isHermitian.eigenvalues i) : ℂ) *
          (((Real.sqrt (hTJ.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij
          have hpos : (Real.sqrt (hTJ.isHermitian.eigenvalues i) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hTJ.eigenvalues_pos i)).ne'
          simp [mul_inv_cancel₀ hpos]
        · simp [hij]
      rw [hdiag, Matrix.mul_one, hUJ_R]
    have hsqrt_sq : sqrtTJ * sqrtTJ = TJ := by
      dsimp [sqrtTJ]
      rw [unitary_conj_mul hUJ_L, Matrix.diagonal_mul_diagonal]
      have hdiag : Matrix.diagonal (fun i : Fin d₁ =>
          (Real.sqrt (hTJ.isHermitian.eigenvalues i) : ℂ) *
          (Real.sqrt (hTJ.isHermitian.eigenvalues i) : ℂ)) =
          Matrix.diagonal (fun i => (hTJ.isHermitian.eigenvalues i : ℂ)) := by
        ext i j; by_cases hij : i = j
        · subst hij
          simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hTJ.eigenvalues_pos i).le]
        · simp [hij]
      rw [hdiag]
      exact (hermitian_spectral_eq hTJ.isHermitian).symm
    let M : Matrix (Fin d₁) (Fin d₁) ℂ := invSqrtTJ * TE * invSqrtTJ
    have hM_pd : M.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · change (invSqrtTJ * TE * invSqrtTJ)ᴴ = invSqrtTJ * TE * invSqrtTJ
        have h1 : (invSqrtTJ * TE * invSqrtTJ)ᴴ = invSqrtTJᴴ * (invSqrtTJ * TE)ᴴ :=
          Matrix.conjTranspose_mul (invSqrtTJ * TE) invSqrtTJ
        have h2 : (invSqrtTJ * TE)ᴴ = TEᴴ * invSqrtTJᴴ := Matrix.conjTranspose_mul invSqrtTJ TE
        rw [h1, h2, hinv_h.eq, hTE.isHermitian.eq, ← Matrix.mul_assoc]
      · have hne : invSqrtTJ.mulVec x ≠ 0 := by
          intro h0
          apply hx
          have := congrArg sqrtTJ.mulVec h0
          rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hprod_id, Matrix.one_mulVec] at this
          exact this
        have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hTE).2 hne
        have heq : star (invSqrtTJ.mulVec x) ⬝ᵥ TE.mulVec (invSqrtTJ.mulVec x) =
            star x ⬝ᵥ M.mulVec x := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, hinv_h.eq]
        rwa [heq] at h
    have hM_h : M.IsHermitian := hM_pd.isHermitian
    let evs := Finset.univ.image hM_h.eigenvalues
    have hevs_ne : evs.Nonempty := Finset.univ_nonempty.image _
    let l := evs.min' hevs_ne
    let u := evs.max' hevs_ne
    obtain ⟨il, _, hil⟩ := Finset.mem_image.mp (Finset.min'_mem evs hevs_ne)
    obtain ⟨iu, _, hiu⟩ := Finset.mem_image.mp (Finset.max'_mem evs hevs_ne)
    have hl_pos : 0 < l := by dsimp [l]; rw [← hil]; exact hM_pd.eigenvalues_pos il
    have hlu : l ≤ u := Finset.min'_le evs u (Finset.max'_mem evs hevs_ne)
    -- Show u / l ≤ exp Δ by testing the pure states corresponding to invSqrtTJ * e_iu and invSqrtTJ * e_il.
    have hul : u / l ≤ Real.exp Δ := by
      have hvec_ratio : ∀ k : Fin d₁,
          ∃ ρ : DensityMatrix d₁,
            (E * T.applyMat ρ.mat).trace.re =
              hM_h.eigenvalues k * (J * T.applyMat ρ.mat).trace.re ∧
            0 < (J * T.applyMat ρ.mat).trace.re := by
        intro k
        let ek : Fin d₁ → ℂ := fun r => (hM_h.eigenvectorUnitary : Matrix (Fin d₁) (Fin d₁) ℂ) r k
        have hek := hermitian_eigenvec_mulVec hM_h k
        let w : Fin d₁ → ℂ := invSqrtTJ.mulVec ek
        have hw_norm_pos : 0 < vecNormSq w := by
          by_contra hle
          push Not at hle
          have hw0 : w = 0 := by
            funext r
            have h0 : ∑ i : Fin d₁, ‖w i‖ ^ 2 = 0 :=
              le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖w i‖)).mp h0 r (Finset.mem_univ r)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr)
          have hek0 : ek = 0 := by
            have := congrArg sqrtTJ.mulVec hw0
            rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hprod_id, Matrix.one_mulVec] at this
            exact this
          have h1 : vecNormSq ek = 1 := hek.2
          rw [hek0] at h1
          simp [vecNormSq] at h1
        let c := (Real.sqrt (vecNormSq w))⁻¹
        let v : Fin d₁ → ℂ := fun r => (c : ℂ) * w r
        have hv_norm : vecNormSq v = 1 := by
          unfold vecNormSq
          have hsum : ∑ r : Fin d₁, ‖v r‖ ^ 2 = c ^ 2 * vecNormSq w := by
            unfold vecNormSq
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp [v, Complex.norm_real, mul_pow, c, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          rw [hsum]
          dsimp [c]
          rw [inv_pow, Real.sq_sqrt hw_norm_pos.le, inv_mul_cancel₀ hw_norm_pos.ne']
        let ρ : DensityMatrix d₁ :=
          ⟨vecOuter v v, vecOuter_posSemidef v, by
            rw [vecOuter_trace, vecInner_self, hv_norm]; simp⟩
        refine ⟨ρ, ?_, ?_⟩
        · have htr_outer : ∀ (A : Matrix (Fin d₁) (Fin d₁) ℂ),
              (A * vecOuter v v).trace = star v ⬝ᵥ A.mulVec v := by
            intro A
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter, Matrix.of_apply,
              dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [trace_mul_applyMat, trace_mul_applyMat]
          change (TE * vecOuter v v).trace.re =
            hM_h.eigenvalues k * (TJ * vecOuter v v).trace.re
          rw [htr_outer TE, htr_outer TJ]
          have hTE_eq : star v ⬝ᵥ TE.mulVec v = ((c ^ 2 : ℝ) : ℂ) * (star ek ⬝ᵥ M.mulVec ek) := by
            have hv_eq : v = (c : ℂ) • invSqrtTJ.mulVec ek := by ext r; simp [v, w]
            rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
            simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
            have hconj : star (invSqrtTJ.mulVec ek) ⬝ᵥ TE.mulVec (invSqrtTJ.mulVec ek) =
                star ek ⬝ᵥ M.mulVec ek := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec, hinv_h.eq]
            rw [hconj]
            push_cast; ring
          have hTJ_eq : star v ⬝ᵥ TJ.mulVec v = ((c ^ 2 : ℝ) : ℂ) * (star ek ⬝ᵥ ek) := by
            have hv_eq : v = (c : ℂ) • invSqrtTJ.mulVec ek := by ext r; simp [v, w]
            rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
            simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
            have hconj : star (invSqrtTJ.mulVec ek) ⬝ᵥ TJ.mulVec (invSqrtTJ.mulVec ek) =
                star ek ⬝ᵥ ek := by
              have hinvTJinv : invSqrtTJ * TJ * invSqrtTJ = 1 := by
                rw [← hsqrt_sq]
                calc invSqrtTJ * (sqrtTJ * sqrtTJ) * invSqrtTJ
                    = (invSqrtTJ * sqrtTJ) * (sqrtTJ * invSqrtTJ) := by simp [Matrix.mul_assoc]
                  _ = 1 * 1 := by
                      have hcomm : invSqrtTJ * sqrtTJ = 1 := by
                        have := congrArg Matrix.conjTranspose hprod_id
                        rw [Matrix.conjTranspose_mul, hinv_h.eq, hsqrt_h.eq, Matrix.conjTranspose_one] at this
                        exact this
                      rw [hcomm, hprod_id]
                  _ = 1 := Matrix.one_mul 1
              have hinvTJinv' : invSqrtTJ * (TJ * invSqrtTJ) = 1 := by
                rw [← Matrix.mul_assoc, hinvTJinv]
              calc star (invSqrtTJ.mulVec ek) ⬝ᵥ TJ.mulVec (invSqrtTJ.mulVec ek)
                  = star ek ⬝ᵥ (invSqrtTJᴴ * (TJ * invSqrtTJ)).mulVec ek := by
                    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                      Matrix.mulVec_mulVec, Matrix.mul_assoc]
                _ = star ek ⬝ᵥ ek := by rw [hinv_h.eq, hinvTJinv', Matrix.one_mulVec]
            rw [hconj]
            push_cast; ring
          rw [hTE_eq, hTJ_eq, hek.1, dotProduct_smul, smul_eq_mul]
          have h1 : star ek ⬝ᵥ ek = 1 := by
            have := hek.2
            have hinner : vecInner ek ek = star ek ⬝ᵥ ek := rfl
            rw [← hinner, vecInner_self, this]; simp
          rw [h1, mul_one, mul_one]
          simp [Complex.mul_re]; ring
        · rw [trace_mul_applyMat]
          exact trace_posSemidef_mul_pos hTJ ρ.posSemidef (fun h0 => by
            have := ρ.trace_one; rw [h0, Matrix.trace_zero] at this; exact zero_ne_one this)
      obtain ⟨ρu, hρu_eq, hρu_pos⟩ := hvec_ratio iu
      obtain ⟨ρl, hρl_eq, hρl_pos⟩ := hvec_ratio il
      have hcr := crossRatio_le_exp_diam hT ρu ρl hE hJ
      rw [hρu_eq, hρl_eq, hiu, hil] at hcr
      rw [div_le_iff₀ hl_pos]
      have hprod_pos : 0 < (J * T.applyMat ρu.mat).trace.re * (J * T.applyMat ρl.mat).trace.re :=
        mul_pos hρu_pos hρl_pos
      nlinarith
    -- Now prove l TJ ≤ TE ≤ u TJ by conjugating l I ≤ M ≤ u I by sqrtTJ.
    have hlowM : (M - (l : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)).PosSemidef := by
      rw [hermitian_spectral_eq hM_h]
      have hdiag_l : Matrix.diagonal (fun _ : Fin d₁ => (l : ℂ)) = (l : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      have h1 : (l : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) =
          (hM_h.eigenvectorUnitary : Matrix (Fin d₁) (Fin d₁) ℂ) *
          Matrix.diagonal (fun _ => (l : ℂ)) *
          (hM_h.eigenvectorUnitary : Matrix (Fin d₁) (Fin d₁) ℂ)ᴴ := by
        rw [hdiag_l, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hermitian_eigenvector_unitary_right hM_h]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hD : (Matrix.diagonal (fun i => (hM_h.eigenvalues i : ℂ)) -
          Matrix.diagonal (fun _ => (l : ℂ))).PosSemidef := by
        have heq : Matrix.diagonal (fun i => (hM_h.eigenvalues i : ℂ)) -
            Matrix.diagonal (fun _ => (l : ℂ)) =
            Matrix.diagonal (fun i => ((hM_h.eigenvalues i - l : ℝ) : ℂ)) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [heq]
        exact diagonal_real_posSemidef _ fun i =>
          sub_nonneg.mpr (Finset.min'_le evs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      exact hD.mul_mul_conjTranspose_same _
    have hupM : ((u : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) - M).PosSemidef := by
      rw [hermitian_spectral_eq hM_h]
      have hdiag_u : Matrix.diagonal (fun _ : Fin d₁ => (u : ℂ)) = (u : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      have h1 : (u : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) =
          (hM_h.eigenvectorUnitary : Matrix (Fin d₁) (Fin d₁) ℂ) *
          Matrix.diagonal (fun _ => (u : ℂ)) *
          (hM_h.eigenvectorUnitary : Matrix (Fin d₁) (Fin d₁) ℂ)ᴴ := by
        rw [hdiag_u, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hermitian_eigenvector_unitary_right hM_h]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hD : (Matrix.diagonal (fun _ => (u : ℂ)) -
          Matrix.diagonal (fun i => (hM_h.eigenvalues i : ℂ))).PosSemidef := by
        have heq : Matrix.diagonal (fun _ => (u : ℂ)) -
            Matrix.diagonal (fun i => (hM_h.eigenvalues i : ℂ)) =
            Matrix.diagonal (fun i => ((u - hM_h.eigenvalues i : ℝ) : ℂ)) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [heq]
        exact diagonal_real_posSemidef _ fun i =>
          sub_nonneg.mpr (Finset.le_max' evs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      exact hD.mul_mul_conjTranspose_same _
    have hconjM : sqrtTJ * M * sqrtTJᴴ = TE := by
      rw [hsqrt_h.eq]
      have hcomm : invSqrtTJ * sqrtTJ = 1 := by
        have := congrArg Matrix.conjTranspose hprod_id
        rw [Matrix.conjTranspose_mul, hinv_h.eq, hsqrt_h.eq, Matrix.conjTranspose_one] at this
        exact this
      dsimp [M]
      calc sqrtTJ * (invSqrtTJ * TE * invSqrtTJ) * sqrtTJ
          = (sqrtTJ * invSqrtTJ) * TE * (invSqrtTJ * sqrtTJ) := by simp [Matrix.mul_assoc]
        _ = 1 * TE * 1 := by rw [hprod_id, hcomm]
        _ = TE := by simp
    refine ⟨l, u, hl_pos, hlu, hul, ?_, ?_⟩
    · have h := hlowM.mul_mul_conjTranspose_same sqrtTJ
      have heq : sqrtTJ * (M - (l : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) * sqrtTJᴴ =
          TE - (l : ℂ) • TJ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hconjM, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hsqrt_h.eq, hsqrt_sq]
      rwa [heq] at h
    · have h := hupM.mul_mul_conjTranspose_same sqrtTJ
      have heq : sqrtTJ * ((u : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) - M) * sqrtTJᴴ =
          (u : ℂ) • TJ - TE := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hconjM, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hsqrt_h.eq, hsqrt_sq]
      rwa [heq] at h

/-! ### 3. Support Restriction Isometries -/

/-- Given a PSD matrix `A` on `Fin d`, construct an isometry `V : Matrix (Fin d) (Fin k) ℂ`
    whose columns are the positive-eigenvalue eigenvectors of `A`, so `Vᴴ * V = 1`,
    `Vᴴ * A * V` is positive definite, and `V * (Vᴴ * A * V) * Vᴴ = A`. -/
lemma exists_support_isometry {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    ∃ (k : ℕ) (V : Matrix (Fin d) (Fin k) ℂ),
      Vᴴ * V = 1 ∧
      (Vᴴ * A * V).PosDef ∧
      V * (Vᴴ * A * V) * Vᴴ = A ∧
      ∀ (B : Matrix (Fin d) (Fin d) ℂ), B.PosSemidef → SuppIncluded B A →
        V * (Vᴴ * B * V) * Vᴴ = B := by
  classical
  let hAh := hA.isHermitian
  let S : Finset (Fin d) := Finset.univ.filter fun i => 0 < hAh.eigenvalues i
  let k := S.card
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let U : Matrix (Fin d) (Fin d) ℂ := hAh.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin k) ℂ := Matrix.of fun r j => U r (e j).1
  have hUL : Uᴴ * U = 1 := hermitian_eigenvector_unitary_left hAh
  have hUR : U * Uᴴ = 1 := hermitian_eigenvector_unitary_right hAh
  have hVV : Vᴴ * V = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply]
    have h := congrFun (congrFun hUL (e i).1) (e j).1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (e i).1 ≠ (e j).1 := fun h1 => hij (e.injective (Subtype.ext h1))
      simp [hij, hne]
  have hVAV : Vᴴ * A * V = Matrix.diagonal (fun j : Fin k => (hAh.eigenvalues (e j).1 : ℂ)) := by
    have hUV : Uᴴ * V = Matrix.of fun r j => if r = (e j).1 then (1 : ℂ) else 0 := by
      ext r j
      have h := congrFun (congrFun hUL r) (e j).1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.one_apply] using h
    have hVU : Vᴴ * U = Matrix.of fun i r => if (e i).1 = r then (1 : ℂ) else 0 := by
      ext i r
      have h := congrFun (congrFun hUL (e i).1) r
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.one_apply] using h
    calc Vᴴ * A * V
        = Vᴴ * (U * Matrix.diagonal (fun i => (hAh.eigenvalues i : ℂ)) * Uᴴ) * V := by
          conv_lhs => arg 1; arg 2; rw [hermitian_spectral_eq hAh]
      _ = (Vᴴ * U) * Matrix.diagonal (fun i => (hAh.eigenvalues i : ℂ)) * (Uᴴ * V) := by
          simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j : Fin k => (hAh.eigenvalues (e j).1 : ℂ)) := by
          rw [hVU, hUV]
          ext i j
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
            ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (e i).1 ≠ (e j).1 := fun h1 => hij (e.injective (Subtype.ext h1))
            simp [hij, hne]
  have hVAV_pd : (Vᴴ * A * V).PosDef := by
    rw [hVAV, Matrix.posDef_diagonal_iff]
    intro j
    have hj : (e j).1 ∈ S := (e j).2
    rw [Finset.mem_filter] at hj
    exact Complex.zero_lt_real.mpr hj.2
  have hP_eq : V * Vᴴ = U * Matrix.diagonal (fun i => if 0 < hAh.eigenvalues i then (1 : ℂ) else 0) * Uᴴ := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
      Matrix.diagonal_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum1 : ∑ x : Fin k, U r (e x).1 * star (U s (e x).1) =
        ∑ y ∈ S, U r y * star (U s y) := by
      rw [← Finset.sum_attach S (fun y => U r y * star (U s y))]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have hPB : ∀ (B : Matrix (Fin d) (Fin d) ℂ), B.PosSemidef → SuppIncluded B A →
      V * (Vᴴ * B * V) * Vᴴ = B := by
    intro B hB hsupp
    have hP_mul : B * (V * Vᴴ) = B := by
      -- Show B * (1 - V Vᴴ) = 0 using SuppIncluded B A
      have h1P : (1 : Matrix (Fin d) (Fin d) ℂ) - V * Vᴴ =
          U * Matrix.diagonal (fun i => if 0 < hAh.eigenvalues i then (0 : ℂ) else 1) * Uᴴ := by
        rw [hP_eq]
        calc (1 : Matrix (Fin d) (Fin d) ℂ) - U * Matrix.diagonal (fun i => if 0 < hAh.eigenvalues i then (1 : ℂ) else 0) * Uᴴ
            = U * (1 - Matrix.diagonal (fun i => if 0 < hAh.eigenvalues i then (1 : ℂ) else 0)) * Uᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUR]
          _ = _ := by
              congr 2; ext a b; by_cases h : a = b
              · subst h; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
                split_ifs <;> simp
              · simp [h]
      have hzero : B * (1 - V * Vᴴ) = 0 := by
        ext a b
        let C : Matrix (Fin d) (Fin d) ℂ := B * (1 - V * Vᴴ)
        have hcol : C.mulVec (Pi.single b 1) a = C a b := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        change C a b = 0
        rw [← hcol]
        dsimp [C]
        rw [← Matrix.mulVec_mulVec]
        have hA0 : A.mulVec ((1 - V * Vᴴ).mulVec (Pi.single b 1)) = 0 := by
          rw [Matrix.mulVec_mulVec, h1P]
          have hAI : A * (U * Matrix.diagonal (fun i => if 0 < hAh.eigenvalues i then (0 : ℂ) else 1) * Uᴴ) = 0 := by
            conv_lhs => arg 1; rw [hermitian_spectral_eq hAh]
            rw [unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal]
            have hdd : Matrix.diagonal (fun i => (hAh.eigenvalues i : ℂ) *
                (if 0 < hAh.eigenvalues i then (0 : ℂ) else 1)) = 0 := by
              ext x y; by_cases h : x = y
              · subst h; by_cases hp : 0 < hAh.eigenvalues x
                · simp [hp]
                · have h0 : hAh.eigenvalues x = 0 :=
                    le_antisymm (not_lt.mp hp) (hA.eigenvalues_nonneg x)
                  simp [h0]
              · simp [h]
            rw [hdd, Matrix.mul_zero, Matrix.zero_mul]
          rw [hAI, Matrix.zero_mulVec]
        rw [hsupp _ hA0]; rfl
      exact (sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.mul_one] using hzero)).symm
    have hP_mul_left : (V * Vᴴ) * B = B := by
      have := congrArg Matrix.conjTranspose hP_mul
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hB.isHermitian.eq] at this
      exact this
    calc V * (Vᴴ * B * V) * Vᴴ = (V * Vᴴ) * (B * (V * Vᴴ)) := by simp [Matrix.mul_assoc]
      _ = (V * Vᴴ) * B := by rw [hP_mul]
      _ = B := hP_mul_left
  exact ⟨k, V, hVV, hVAV_pd, hPB A hA (fun _ h => h), hPB⟩

/-- Restrict a channel `T` of finite projective diameter `Δ` to its common output support,
    obtaining an isometry `V : Matrix (Fin d₂) (Fin k) ℂ` and a channel `T_S : QuantumChannel d₁ k`
    whose outputs are all positive definite, with `V * T_S(ρ) * Vᴴ = T(ρ)` and `HasProjDiameterBound T_S Δ`. -/
lemma restrict_to_output_support {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (T : QuantumChannel d₁ d₂) {Δ : ℝ} (hT : HasProjDiameterBound T Δ) :
    ∃ (k : ℕ) (V : Matrix (Fin d₂) (Fin k) ℂ) (TS : QuantumChannel d₁ k),
      Vᴴ * V = 1 ∧
      (∀ A : Matrix (Fin d₁) (Fin d₁) ℂ, TS.applyMat A = Vᴴ * T.applyMat A * V) ∧
      (∀ ρ : DensityMatrix d₁, V * TS.applyMat ρ.mat * Vᴴ = T.applyMat ρ.mat) ∧
      (∀ ρ : DensityMatrix d₁, (TS.applyMat ρ.mat).PosDef) ∧
      HasProjDiameterBound TS Δ := by
  let σ₀ : DensityMatrix d₁ := maxMixedState d₁ hd₁
  have hA0 : (T.applyMat σ₀.mat).PosSemidef := applyMat_posSemidef T σ₀.posSemidef
  obtain ⟨k, V, hVV, hVAV_pd, _, hPB⟩ := exists_support_isometry hA0
  -- Show (1 - V Vᴴ) * K_a = 0 for every Kraus operator K_a
  have hPK : ∀ a : Fin T.numKraus, (V * Vᴴ) * T.kraus a = T.kraus a := by
    intro a
    have hP0 : (1 - V * Vᴴ) * T.applyMat σ₀.mat * (1 - V * Vᴴ)ᴴ = 0 := by
      have hcomm : (V * Vᴴ) * T.applyMat σ₀.mat = T.applyMat σ₀.mat := by
        have := hPB (T.applyMat σ₀.mat) hA0 (fun _ h => h)
        calc (V * Vᴴ) * T.applyMat σ₀.mat
            = (V * Vᴴ) * (V * (Vᴴ * T.applyMat σ₀.mat * V) * Vᴴ) := by rw [this]
          _ = V * ((Vᴴ * V) * (Vᴴ * T.applyMat σ₀.mat * V)) * Vᴴ := by simp [Matrix.mul_assoc]
          _ = V * (Vᴴ * T.applyMat σ₀.mat * V) * Vᴴ := by rw [hVV, Matrix.one_mul]
          _ = T.applyMat σ₀.mat := this
      rw [Matrix.sub_mul, Matrix.one_mul, hcomm, sub_self, Matrix.zero_mul]
    have hsum0 : ∑ b : Fin T.numKraus,
        ((1 - V * Vᴴ) * T.kraus b) * σ₀.mat * ((1 - V * Vᴴ) * T.kraus b)ᴴ = 0 := by
      rw [← hP0]
      simp only [QuantumChannel.applyMat, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul]
      refine Finset.sum_congr rfl fun b _ => by simp [Matrix.mul_assoc]
    have htr0 : ∑ b : Fin T.numKraus,
        (((1 - V * Vᴴ) * T.kraus b) * σ₀.mat * ((1 - V * Vᴴ) * T.kraus b)ᴴ).trace.re = 0 := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, hsum0, Matrix.trace_zero, Complex.zero_re]
    have hterm_nn : ∀ b : Fin T.numKraus,
        0 ≤ (((1 - V * Vᴴ) * T.kraus b) * σ₀.mat * ((1 - V * Vᴴ) * T.kraus b)ᴴ).trace.re := by
      intro b
      have hpsd := σ₀.posSemidef.mul_mul_conjTranspose_same ((1 - V * Vᴴ) * T.kraus b)
      rw [hpsd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hpsd.eigenvalues_nonneg i
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm_nn b)).mp htr0 a (Finset.mem_univ a)
    -- Since σ₀ = (1/d₁) • 1, trace of M σ₀ Mᴴ = (1/d₁) ∑_{i,j} |M_{ij}|^2 = 0 → M = 0
    let M := (1 - V * Vᴴ) * T.kraus a
    have hσ0_eq : σ₀.mat = (((d₁ : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
      ext i j; simp [σ₀, maxMixedState, Matrix.diagonal_apply, Matrix.one_apply]
    have hMM : (M * Mᴴ).trace.re = 0 := by
      have h1 : (M * σ₀.mat * Mᴴ).trace.re = (d₁ : ℝ)⁻¹ * (M * Mᴴ).trace.re := by
        rw [hσ0_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul,
          smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [h1] at ha0
      have hd1_pos : (0 : ℝ) < (d₁ : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hd₁)
      exact (mul_eq_zero.mp ha0).resolve_left hd1_pos.ne'
    have hM0 : M = 0 := by
      have hsum : (M * Mᴴ).trace.re = ∑ i : Fin d₂, ∑ j : Fin d₁, ‖M i j‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hsum] at hMM
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
        Finset.sum_nonneg fun c _ => sq_nonneg ‖M r c‖)).mp hMM i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg ‖M i c‖)).mp hi j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    exact (sub_eq_zero.mp (by simpa [M, Matrix.sub_mul, Matrix.one_mul] using hM0)).symm
  let TS : QuantumChannel d₁ k :=
    { numKraus := T.numKraus
      kraus := fun a => Vᴴ * T.kraus a
      tracePreserving := by
        calc ∑ a : Fin T.numKraus, (Vᴴ * T.kraus a)ᴴ * (Vᴴ * T.kraus a)
            = ∑ a : Fin T.numKraus, (T.kraus a)ᴴ * ((V * Vᴴ) * T.kraus a) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              simp [Matrix.mul_assoc]
          _ = ∑ a : Fin T.numKraus, (T.kraus a)ᴴ * T.kraus a := by
              refine Finset.sum_congr rfl fun a _ => by rw [hPK a]
          _ = 1 := T.tracePreserving }
  have hTS_apply : ∀ A : Matrix (Fin d₁) (Fin d₁) ℂ, TS.applyMat A = Vᴴ * T.applyMat A * V := by
    intro A
    simp only [TS, QuantumChannel.applyMat, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    refine Finset.sum_congr rfl fun a _ => by simp [Matrix.mul_assoc]
  refine ⟨k, V, TS, hVV, hTS_apply, ?_, ?_, ?_⟩
  · intro ρ
    rw [hTS_apply]
    refine hPB (T.applyMat ρ.mat) (applyMat_posSemidef T ρ.posSemidef) ?_
    -- SuppIncluded (T ρ) (T σ₀) from HasProjDiameterBound
    obtain ⟨l', u', _, _, _, _, hup'⟩ := hT.2 ρ σ₀
    intro v hv
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hup').2 v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hv, smul_zero, zero_sub, dotProduct_neg] at hnn
    have hρv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (applyMat_posSemidef T ρ.posSemidef)).2 v
    have hzero : star v ⬝ᵥ (T.applyMat ρ.mat).mulVec v = 0 := by
      have hre1 : 0 ≤ (star v ⬝ᵥ (T.applyMat ρ.mat).mulVec v).re := (Complex.le_def.mp hρv).1
      have hre2 : 0 ≤ (-(star v ⬝ᵥ (T.applyMat ρ.mat).mulVec v)).re := (Complex.le_def.mp hnn).1
      have him1 : (star v ⬝ᵥ (T.applyMat ρ.mat).mulVec v).im = 0 := (Complex.le_def.mp hρv).2.symm
      rw [Complex.neg_re] at hre2
      exact Complex.ext (by simp; linarith) (by simp [him1])
    -- For PSD matrix M, vᴴ M v = 0 → M v = 0
    have hsq := CFC.sqrt_mul_sqrt_self (T.applyMat ρ.mat) (applyMat_posSemidef T ρ.posSemidef).nonneg
    have hsh : (CFC.sqrt (T.applyMat ρ.mat)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    let w := (CFC.sqrt (T.applyMat ρ.mat)).mulVec v
    have hw0 : w = 0 := by
      have hwnorm : star w ⬝ᵥ w = 0 := by
        dsimp [w]
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hsh.eq, hsq, hzero]
      have hre : ∑ i : Fin d₂, ‖w i‖ ^ 2 = 0 := by
        have h := congrArg Complex.re hwnorm
        rw [Complex.zero_re] at h
        have hsum : (star w ⬝ᵥ w).re = ∑ i : Fin d₂, ‖w i‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re]
        linarith
      funext i
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖w j‖)).mp hre i (Finset.mem_univ i)))
    rw [← hsq, ← Matrix.mulVec_mulVec]
    change (CFC.sqrt (T.applyMat ρ.mat)).mulVec w = 0
    rw [hw0, Matrix.mulVec_zero]
  · intro ρ
    obtain ⟨l, u, hl, _, _, hlow, _⟩ := hT.2 ρ σ₀
    rw [hTS_apply]
    have hconj := hlow.conjTranspose_mul_mul_same V
    have heq : Vᴴ * (T.applyMat ρ.mat - (l : ℂ) • T.applyMat σ₀.mat) * V =
        Vᴴ * T.applyMat ρ.mat * V - (l : ℂ) • (Vᴴ * T.applyMat σ₀.mat * V) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [heq] at hconj
    exact posDef_of_posSemidef_of_le (hVAV_pd.smul (Complex.zero_lt_real.mpr hl)) hconj
  · refine ⟨hT.1, fun ρ σ => ?_⟩
    obtain ⟨l, u, hl, hlu, hul, hlow, hup⟩ := hT.2 ρ σ
    refine ⟨l, u, hl, hlu, hul, ?_, ?_⟩
    · rw [hTS_apply, hTS_apply]
      have h := hlow.conjTranspose_mul_mul_same V
      simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using h
    · rw [hTS_apply, hTS_apply]
      have h := hup.conjTranspose_mul_mul_same V
      simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using h

/-! ### 4. Quantum Divergences and Monotone Fisher Metrics -/

/-- Natural-logarithm matrix function `f(A)` on Hermitian matrices via spectral decomposition. -/
def matRealFunc {d : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact if h : A.IsHermitian then
    (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => (f (h.eigenvalues i) : ℂ)) *
    (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ
  else 0

/-- Matrix natural logarithm `log A` (zero on the kernel). -/
def matNatLog {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  matRealFunc (fun x => if 0 < x then Real.log x else 0) A

/-- Matrix pseudoinverse `A⁺` (zero on the kernel). -/
def matPseudoInv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  matRealFunc (fun x => if 0 < x then x⁻¹ else 0) A

/-- Negative von Neumann entropy in nats: `Φ(A) = Re Tr(A log A) = ∑_i λ_i log λ_i`. -/
def negVonNeumannNat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (A * matNatLog A).trace.re

/-- Umegaki relative entropy in nats: `D(ρ ‖ σ) = Re Tr(ρ (log ρ - log σ))` (for `SuppIncluded ρ σ`). -/
def umegakiRelEnt {d : ℕ} (ρ σ : DensityMatrix d) : ℝ :=
  (ρ.mat * (matNatLog ρ.mat - matNatLog σ.mat)).trace.re

/-- Sandwiched Rényi divergence of order `1/2` in nats: `D_{1/2}(ρ ‖ σ) = -2 log F(ρ, σ)`. -/
def sandwichedRenyiHalf {d : ℕ} (ρ σ : DensityMatrix d) : ℝ :=
  -2 * Real.log (rootFidelity ρ σ)

/-- Petz order-2 chi-square quantity `C(ρ, σ) = Re Tr((ρ - σ) σ⁺ (ρ - σ))`. -/
def petzChiSq {d : ℕ} (ρ σ : DensityMatrix d) : ℝ :=
  ((ρ.mat - σ.mat) * matPseudoInv σ.mat * (ρ.mat - σ.mat)).trace.re

/-- Petz Rényi divergence of order 2 in nats: `D_2(ρ ‖ σ) = log(1 + C(ρ, σ))`. -/
def petzRenyiTwo {d : ℕ} (ρ σ : DensityMatrix d) : ℝ :=
  Real.log (1 + petzChiSq ρ σ)

/-- Quadratic form `G_c(P, X) = ∑_{i,j} c(p_i, p_j) |X̃_{ij}|^2` in the eigenbasis of `P`. -/
def metricForm {d : ℕ} (c : ℝ → ℝ → ℝ) (P : Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  exact if h : P.IsHermitian then
    let U : Matrix (Fin d) (Fin d) ℂ := h.eigenvectorUnitary
    let Xtilde := Uᴴ * X * U
    ∑ i : Fin d, ∑ j : Fin d, c (h.eigenvalues i) (h.eigenvalues j) * Complex.normSq (Xtilde i j)
  else 0

/-- Extremal monotone metric kernel `c_s(u, v) = ((1 + s)/2)(1/(u + s v) + 1/(v + s u))`
    from Hiai–Ruskai Proposition 2.1(ii), Eq. (8). -/
def cKernel (s u v : ℝ) : ℝ :=
  ((1 + s) / 2) * ((u + s * v)⁻¹ + (v + s * u)⁻¹)

/-- Arithmetic mean `A(u, v) = (u + v)/2`. -/
def arithMean (u v : ℝ) : ℝ := (u + v) / 2

/-- Harmonic mean `H(u, v) = 2 u v / (u + v)`. -/
def harmMean (u v : ℝ) : ℝ := u * v / arithMean u v

/-- Logarithmic (BKM) mean `L(u, v) = (u - v) / (log u - log v)` with `L(u, u) = u`. -/
def logMean (u v : ℝ) : ℝ :=
  if u = v then u else (u - v) / (Real.log u - Real.log v)

/-- Symmetric logarithmic derivative (SLD) Fisher metric `G_A` (kernel `1/A`, `s = 1`). -/
def metricG_A {d : ℕ} (P X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  metricForm (fun u v => (arithMean u v)⁻¹) P X

/-- Right logarithmic derivative (RLD) Fisher metric `G_H` (kernel `1/H`, `s = 0`). -/
def metricG_H {d : ℕ} (P X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  metricForm (fun u v => (harmMean u v)⁻¹) P X

/-- Bogoliubov–Kubo–Mori (BKM) Fisher metric `G_BKM` (kernel `1/L`). -/
def metricG_BKM {d : ℕ} (P X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  metricForm (fun u v => (logMean u v)⁻¹) P X

/-- General symmetric monotone Fisher metric parametrized by a probability measure `μ` on `[0, 1]`
    (Hiai–Ruskai Proposition 2.1(ii), Eq. (8)). -/
def metricG_integral (μ : MeasureTheory.Measure ℝ) {d : ℕ}
    (P X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) 1, metricForm (cKernel s) P X ∂μ

lemma cKernel_one {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    cKernel 1 u v = (arithMean u v)⁻¹ := by
  unfold cKernel arithMean
  have h1 : u + v ≠ 0 := (add_pos hu hv).ne'
  field_simp [h1]
  ring

lemma cKernel_zero {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    cKernel 0 u v = (harmMean u v)⁻¹ := by
  unfold cKernel harmMean arithMean
  have h1 : u + v ≠ 0 := (add_pos hu hv).ne'
  field_simp [hu.ne', hv.ne', h1]
  ring

lemma cKernel_symm (s u v : ℝ) : cKernel s u v = cKernel s v u := by
  unfold cKernel; ring

/-! ### 5. Binary Randomized Response Channel -/

/-- Binary randomized response channel on `Fin 2`: measures in the computational basis and flips
    with probability `(1 - a) / 2`, where `a = tanh(ε / 2)`. -/
def binaryRRChannel (ε : ℝ) : QuantumChannel 2 2 where
  numKraus := 4
  kraus := fun k =>
    let a := Real.tanh (ε / 2)
    let p := Real.sqrt ((1 + a) / 2)
    let q := Real.sqrt ((1 - a) / 2)
    match k with
    | ⟨0, _⟩ => !![(p : ℂ), 0; 0, 0]
    | ⟨1, _⟩ => !![0, 0; (q : ℂ), 0]
    | ⟨2, _⟩ => !![0, (q : ℂ); 0, 0]
    | ⟨3, _⟩ => !![0, 0; 0, (p : ℂ)]
  tracePreserving := by
    have hlt : |Real.tanh (ε / 2)| < 1 := by
      rw [abs_lt]
      have h1 := Real.tanh_lt_one (ε / 2)
      have h2 : -1 < Real.tanh (ε / 2) := by
        have := Real.tanh_lt_one (-(ε / 2))
        rw [Real.tanh_neg] at this
        linarith
      exact ⟨h2, h1⟩
    have hp0 : 0 ≤ (1 + Real.tanh (ε / 2)) / 2 := by linarith [(abs_lt.mp hlt).1]
    have hq0 : 0 ≤ (1 - Real.tanh (ε / 2)) / 2 := by linarith [(abs_lt.mp hlt).2]
    have hpq : Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) ^ 2 +
        Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt hp0, Real.sq_sqrt hq0]; ring
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.sum_univ_two,
        Fin.mk_zero, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, mul_zero,
        add_zero, zero_add, Complex.star_def, Complex.conj_ofReal, map_zero, Fin.isValue]
    · calc (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) +
          (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ)
          = ((Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) ^ 2 + Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = 1 := by rw [hpq, Complex.ofReal_one]
    · calc (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) +
          (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ)
          = ((Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) ^ 2 + Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = 1 := by rw [hpq, Complex.ofReal_one]

lemma binaryRRChannel_apply (ε : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let a := Real.tanh (ε / 2)
    (binaryRRChannel ε).applyMat A =
      Matrix.diagonal ![
        (((1 + a) / 2 : ℝ) : ℂ) * A 0 0 + (((1 - a) / 2 : ℝ) : ℂ) * A 1 1,
        (((1 - a) / 2 : ℝ) : ℂ) * A 0 0 + (((1 + a) / 2 : ℝ) : ℂ) * A 1 1] := by
  have hlt : |Real.tanh (ε / 2)| < 1 := by
    rw [abs_lt]
    have h1 := Real.tanh_lt_one (ε / 2)
    have h2 : -1 < Real.tanh (ε / 2) := by
      have := Real.tanh_lt_one (-(ε / 2))
      rw [Real.tanh_neg] at this
      linarith
    exact ⟨h2, h1⟩
  have hp0 : 0 ≤ (1 + Real.tanh (ε / 2)) / 2 := by linarith [(abs_lt.mp hlt).1]
  have hq0 : 0 ≤ (1 - Real.tanh (ε / 2)) / 2 := by linarith [(abs_lt.mp hlt).2]
  have hp2 : (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) =
      (((1 + Real.tanh (ε / 2)) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hq2 : (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) =
      (((1 - Real.tanh (ε / 2)) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
  dsimp only [QuantumChannel.applyMat, binaryRRChannel]
  rw [Fin.sum_univ_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, Fin.sum_univ_two,
      Fin.mk_zero, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul,
      mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal, map_zero]
  · calc (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) * A 0 0 * (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) +
        (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) * A 1 1 * (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ)
        = ((Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ)) * A 0 0 +
          ((Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ)) * A 1 1 := by ring
      _ = _ := by rw [hp2, hq2]
  · calc (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) * A 0 0 * (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) +
        (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) * A 1 1 * (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ)
        = ((Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 - Real.tanh (ε / 2)) / 2) : ℂ)) * A 0 0 +
          ((Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ) * (Real.sqrt ((1 + Real.tanh (ε / 2)) / 2) : ℂ)) * A 1 1 := by ring
      _ = _ := by rw [hp2, hq2]

lemma one_add_tanh_div_one_sub_tanh (x : ℝ) :
    (1 + Real.tanh x) / (1 - Real.tanh x) = Real.exp (2 * x) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h1 : 1 + (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) =
      2 * Real.exp x / (Real.exp x + Real.exp (-x)) := by
    field_simp [hpos.ne']; ring
  have h2 : 1 - (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) =
      2 * Real.exp (-x) / (Real.exp x + Real.exp (-x)) := by
    field_simp [hpos.ne']; ring
  rw [h1, h2, div_div_div_cancel_right₀ hpos.ne', mul_div_mul_left _ _ two_ne_zero,
    ← Real.exp_sub]
  ring_nf

lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_of_nonneg hx) (Real.cosh_pos x).le

lemma binaryRRChannel_isPurePrivate {ε : ℝ} (hε : 0 ≤ ε) :
    IsPurePrivate (binaryRRChannel ε) ε := by
  refine ⟨hε, fun ρ σ => ?_⟩
  rw [binaryRRChannel_apply, binaryRRChannel_apply]
  have hdiag : ∀ (M : DensityMatrix 2),
      0 ≤ (M.mat 0 0).re ∧ 0 ≤ (M.mat 1 1).re ∧
      (M.mat 0 0).im = 0 ∧ (M.mat 1 1).im = 0 ∧
      (M.mat 0 0).re + (M.mat 1 1).re = 1 := by
    intro M
    have h0 := M.posSemidef.diag_nonneg (i := 0)
    have h1 := M.posSemidef.diag_nonneg (i := 1)
    have htr := congrArg Complex.re M.trace_one
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at htr
    exact ⟨(Complex.le_def.mp h0).1, (Complex.le_def.mp h1).1,
      (Complex.le_def.mp h0).2.symm, (Complex.le_def.mp h1).2.symm, htr⟩
  obtain ⟨hρ0, hρ1, hρ0i, hρ1i, hρs⟩ := hdiag ρ
  obtain ⟨hσ0, hσ1, hσ0i, hσ1i, hσs⟩ := hdiag σ
  set a := Real.tanh (ε / 2)
  have ha0 : 0 ≤ a := tanh_nonneg_of_nonneg (by linarith)
  have ha1 : a < 1 := Real.tanh_lt_one (ε / 2)
  have hratio : (1 + a) / (1 - a) = Real.exp ε := by
    have := one_add_tanh_div_one_sub_tanh (ε / 2)
    simpa [a, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hexp_eq : Real.exp ε * ((1 - a) / 2) = (1 + a) / 2 := by
    rw [← hratio]; field_simp [h1a.ne']
  have hmat_eq : (Real.exp ε : ℂ) • Matrix.diagonal ![
        (((1 + a) / 2 : ℝ) : ℂ) * σ.mat 0 0 + (((1 - a) / 2 : ℝ) : ℂ) * σ.mat 1 1,
        (((1 - a) / 2 : ℝ) : ℂ) * σ.mat 0 0 + (((1 + a) / 2 : ℝ) : ℂ) * σ.mat 1 1] -
      Matrix.diagonal ![
        (((1 + a) / 2 : ℝ) : ℂ) * ρ.mat 0 0 + (((1 - a) / 2 : ℝ) : ℂ) * ρ.mat 1 1,
        (((1 - a) / 2 : ℝ) : ℂ) * ρ.mat 0 0 + (((1 + a) / 2 : ℝ) : ℂ) * ρ.mat 1 1] =
      Matrix.diagonal (fun i : Fin 2 =>
        (((Real.exp ε * (if i = 0 then ((1 + a) / 2 * (σ.mat 0 0).re + (1 - a) / 2 * (σ.mat 1 1).re)
            else ((1 - a) / 2 * (σ.mat 0 0).re + (1 + a) / 2 * (σ.mat 1 1).re)) -
          (if i = 0 then ((1 + a) / 2 * (ρ.mat 0 0).re + (1 - a) / 2 * (ρ.mat 1 1).re)
            else ((1 - a) / 2 * (ρ.mat 0 0).re + (1 + a) / 2 * (ρ.mat 1 1).re))) : ℝ) : ℂ)) := by
    have hρ0c : ρ.mat 0 0 = ((ρ.mat 0 0).re : ℂ) := Complex.ext rfl (by simp [hρ0i])
    have hρ1c : ρ.mat 1 1 = ((ρ.mat 1 1).re : ℂ) := Complex.ext rfl (by simp [hρ1i])
    have hσ0c : σ.mat 0 0 = ((σ.mat 0 0).re : ℂ) := Complex.ext rfl (by simp [hσ0i])
    have hσ1c : σ.mat 1 1 = ((σ.mat 1 1).re : ℂ) := Complex.ext rfl (by simp [hσ1i])
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
        Fin.mk_zero, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero, Fin.isValue]
    · rw [hρ0c, hρ1c, hσ0c, hσ1c]; simp only [Complex.ofReal_re]; push_cast; ring
    · rw [hρ0c, hρ1c, hσ0c, hσ1c]; simp only [Complex.ofReal_re]; push_cast; ring
  rw [hmat_eq]
  apply diagonal_real_posSemidef
  intro i
  fin_cases i
  · simp only [Fin.mk_zero, ↓reduceIte, Fin.isValue]
    have hσ_lb : (1 - a) / 2 ≤ (1 + a) / 2 * (σ.mat 0 0).re + (1 - a) / 2 * (σ.mat 1 1).re := by
      nlinarith
    have hρ_ub : (1 + a) / 2 * (ρ.mat 0 0).re + (1 - a) / 2 * (ρ.mat 1 1).re ≤ (1 + a) / 2 := by
      nlinarith
    nlinarith [Real.exp_pos ε]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    have hσ_lb : (1 - a) / 2 ≤ (1 - a) / 2 * (σ.mat 0 0).re + (1 + a) / 2 * (σ.mat 1 1).re := by
      nlinarith
    have hρ_ub : (1 - a) / 2 * (ρ.mat 0 0).re + (1 + a) / 2 * (ρ.mat 1 1).re ≤ (1 + a) / 2 := by
      nlinarith
    nlinarith [Real.exp_pos ε]

lemma binaryRRChannel_exactProjDiameter {ε : ℝ} (hε : 0 ≤ ε) :
    HasExactProjDiameter (binaryRRChannel ε) (2 * ε) := by
  refine ⟨isPurePrivate_imp_projDiameter (binaryRRChannel_isPurePrivate hε), ?_⟩
  intro Δ' hΔ' hbound
  -- Test on |0⟩⟨0| and |1⟩⟨1|
  let f0 : Fin 2 → ℝ := ![1, 0]
  let f1 : Fin 2 → ℝ := ![0, 1]
  have hE0 : (Matrix.diagonal (fun i => (f0 i : ℂ))).PosSemidef :=
    diagonal_real_posSemidef f0 (fun i => by fin_cases i <;> norm_num [f0])
  have hE1 : (Matrix.diagonal (fun i => (f1 i : ℂ))).PosSemidef :=
    diagonal_real_posSemidef f1 (fun i => by fin_cases i <;> norm_num [f1])
  let ρ0 : DensityMatrix 2 := ⟨Matrix.diagonal (fun i => (f0 i : ℂ)), hE0,
    by simp [Matrix.trace_diagonal, f0]⟩
  let ρ1 : DensityMatrix 2 := ⟨Matrix.diagonal (fun i => (f1 i : ℂ)), hE1,
    by simp [Matrix.trace_diagonal, f1]⟩
  have hcr := crossRatio_le_exp_diam hbound ρ0 ρ1 hE0 hE1
  rw [binaryRRChannel_apply, binaryRRChannel_apply] at hcr
  simp only [ρ0, ρ1, f0, f1, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, one_mul, zero_mul,
    add_zero, zero_add, Complex.add_re, Complex.ofReal_re] at hcr
  set a := Real.tanh (ε / 2)
  have ha1 : a < 1 := Real.tanh_lt_one (ε / 2)
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hratio : (1 + a) / (1 - a) = Real.exp ε := by
    have := one_add_tanh_div_one_sub_tanh (ε / 2)
    simpa [a, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
  have hexp_le : Real.exp (2 * ε) ≤ Real.exp Δ' := by
    have hsq : ((1 + a) / 2) * ((1 + a) / 2) = Real.exp (2 * ε) * (((1 - a) / 2) * ((1 - a) / 2)) := by
      have h2 : Real.exp (2 * ε) = Real.exp ε * Real.exp ε := by rw [← Real.exp_add]; ring_nf
      rw [h2, ← hratio]; field_simp [h1a.ne']
    have hpos : 0 < ((1 - a) / 2) * ((1 - a) / 2) := mul_pos (by linarith) (by linarith)
    nlinarith [hcr, hsq]
  have := Real.exp_le_exp.mp hexp_le
  linarith

end

end InfoTheory.PaperProofs.PrivateQuantumContraction
