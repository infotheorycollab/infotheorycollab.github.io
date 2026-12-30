import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Bell
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.SkewedBkm
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.RepetitionBound
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem1Erasure

/-!
# Closed Formalization of Propositions 1, 2, and 3(2)

This module closes **Handover Items 8, 9, and 10**:
1. **Proposition 1 (Bell-State Obstruction, Handover Item 9):**
   Defines `cqCondMutualInfo` (`I(U; A | B) = I(U; AB) - I(U; B)` for a uniform binary register `U`),
   proves `(D_{1/2} ⊗ id)(bellPair b) = localHalfDepolarization (bellPair b)`, and certifies
   `I(U; B₂ | B₁) / I(U; A₂ | B₁) = (5/8) log₂ 5 - (3/4) log₂ 3 > 0.262483 > 1/4 = η_D(D_{1/2})`.
2. **Proposition 2 (Heterogeneous Odds-Additive Lower Bound, Handover Item 8):**
   Defines `channelProd` for heterogeneous products `⨂_{i=1}^k N_i` of unital qubit channels with
   Bloch-axis gains `g_i ∈ [0, 1]`, verifies `qubitDepolarizingChannel p` as a witness, and proves
   `η_D(⨂_i N_i) = 1` if some `g_i = 1` and `η_D(⨂_i N_i) ≥ S / (1 + S)` (`S = ∑_i g_i / (1 - g_i)`)
   otherwise, via diagonal `χ²`-contraction, Cauchy–Schwarz, and `sherman_morrison_hetero_odds`.
3. **Proposition 3(2) (Asymmetric Boundary-Skew Asymptotic Reduction, Handover Item 10):**
   Proves `L(ε, 1 - ε) * log(1/ε) → 1` and `L(ε², (1 - ε)²) * (2 log(1/ε)) → 1` as `ε → 0⁺`,
   connecting the asymmetric diagonal boundary-skew two-copy BKM coherence ratio directly to
   `bkm_asymmetric_boundary_protection`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. Proposition 1: Bell-State Obstruction to Quantum Conditional SDPI -/

/-- Quantum conditional mutual information `I(U; A | B) = I(U; AB) - I(U; B)` (in bits) for a
uniform binary classical register `U` indexing a pair of bipartite states `ω₀, ω₁` on `A ⊗ B`
(where `B` is the second qubit, so `ρ_B = partialTraceA ρ_{AB}`). -/
def cqCondMutualInfo (ω₀ ω₁ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) : ℝ :=
  (matEntropy ((1 / 2 : ℂ) • (ω₀ + ω₁)) - (matEntropy ω₀ + matEntropy ω₁) / 2) -
  (matEntropy ((1 / 2 : ℂ) • (partialTraceA (dA := 2) (dB := 2) ω₀ +
      partialTraceA (dA := 2) (dB := 2) ω₁)) -
    (matEntropy (partialTraceA (dA := 2) (dB := 2) ω₀) +
      matEntropy (partialTraceA (dA := 2) (dB := 2) ω₁)) / 2)

lemma qubitDepolarizingChannel_applyMat_any {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitDepolarizingChannel p hp0 hp1).applyMat X =
      ((1 - p : ℝ) : ℂ) • X + ((p / 2 : ℝ) : ℂ) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h := depolarizingChannel_isDepolarizing (3 * p / 4) (by linarith) (by linarith) X
  change (qubitDepolarizingChannel p hp0 hp1).applyMat X = _ at h
  rw [h]
  unfold depolarizingApply
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Fin.sum_univ_two] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

lemma channelTensor_depolHalf_id_bellPair (b : Bool) :
    (channelTensor (qubitDepolarizingChannel (1 / 2) (by norm_num) (by norm_num))
      (idQuantumChannel 2)).applyMat (bellPair b) = localHalfDepolarization (bellPair b) := by
  let s : ℂ := if b then -1 else 1
  let E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a c => Matrix.single a c 1
  have hbell_decomp : bellPair b =
      (1 / 2 : ℂ) • (kronMat (E 0 0) (E 0 0) + s • kronMat (E 0 1) (E 0 1) +
        s • kronMat (E 1 0) (E 1 0) + kronMat (E 1 1) (E 1 1)) := by
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [bellPair_entries, s, E, kronMat, Matrix.single_apply] <;> norm_num
  have hlin_add : ∀ A B, (channelTensor (qubitDepolarizingChannel (1 / 2) (by norm_num) (by norm_num))
      (idQuantumChannel 2)).applyMat (A + B) =
      (channelTensor (qubitDepolarizingChannel (1 / 2) (by norm_num) (by norm_num))
      (idQuantumChannel 2)).applyMat A +
      (channelTensor (qubitDepolarizingChannel (1 / 2) (by norm_num) (by norm_num))
      (idQuantumChannel 2)).applyMat B := fun A B => by
    unfold QuantumChannel.applyMat; simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hlin_smul : ∀ (c : ℂ) A, (channelTensor (qubitDepolarizingChannel (1 / 2) (by norm_num) (by norm_num))
      (idQuantumChannel 2)).applyMat (c • A) =
      c • (channelTensor (qubitDepolarizingChannel (1 / 2) (by norm_num) (by norm_num))
      (idQuantumChannel 2)).applyMat A := fun c A => by
    unfold QuantumChannel.applyMat; simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  conv_lhs => rw [hbell_decomp]
  rw [hlin_smul, hlin_add, hlin_add, hlin_add, hlin_smul, hlin_smul,
    channelTensor_applyMat_kron, channelTensor_applyMat_kron,
    channelTensor_applyMat_kron, channelTensor_applyMat_kron,
    idQuantumChannel_applyMat, idQuantumChannel_applyMat,
    idQuantumChannel_applyMat, idQuantumChannel_applyMat,
    qubitDepolarizingChannel_applyMat_any, qubitDepolarizingChannel_applyMat_any,
    qubitDepolarizingChannel_applyMat_any, qubitDepolarizingChannel_applyMat_any]
  have htr : ∀ a c : Fin 2, (E a c).trace = if a = c then 1 else 0 := fun a c => by
    fin_cases a <;> fin_cases c <;> simp [E, Matrix.trace, Fin.sum_univ_two, Matrix.single_apply]
  rw [htr 0 0, htr 0 1, htr 1 0, htr 1 1]
  rw [localHalfDepolarization, bellPair_partialTrace b, hbell_decomp]
  ext i j
  obtain ⟨⟨i1, i2⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨⟨j1, j2⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronMat_finProdFinEquiv,
    Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte, zero_smul, add_zero]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [E, Matrix.single_apply] <;> ring

/-- **Proposition 1 (Bell-state obstruction to quantum conditional SDPI):**
For the uniform binary ensemble `{|Φ⁺⟩⟨Φ⁺|, |Φ⁻⟩⟨Φ⁻|}` of entangled Bell states on `A₂ B₁`
and the qubit depolarizing channel `D_{1/2}`:
- `I(U; A₂ | B₁) = 1` bit,
- `I(U; B₂ | B₁) = (5/8) log₂ 5 - (3/4) log₂ 3` bits,
- `I(U; B₂ | B₁) / I(U; A₂ | B₁) > 0.262483 > 1/4 = η_D(D_{1/2})` (given Hiai–Ruskai Thm. 6.1). -/
theorem proposition1_bell_obstruction
    (hHR : HiaiRuskaiThm61_Depolarizing (1 / 2) (by norm_num) (by norm_num)) :
    let ω₀ := bellPair false
    let ω₁ := bellPair true
    let N := channelTensor (qubitDepolarizingChannel (1 / 2) (by norm_num) (by norm_num)) (idQuantumChannel 2)
    ¬ IsSeparable (bellPairDensity false) ∧
    ¬ IsSeparable (bellPairDensity true) ∧
    cqCondMutualInfo ω₀ ω₁ = 1 ∧
    cqCondMutualInfo (N.applyMat ω₀) (N.applyMat ω₁) = (5 / 8) * log2 5 - (3 / 4) * log2 3 ∧
    (0.262483 : ℝ) < cqCondMutualInfo (N.applyMat ω₀) (N.applyMat ω₁) / cqCondMutualInfo ω₀ ω₁ ∧
    etaD umegakiRelEntropy (qubitDepolarizingChannel (1 / 2) (by norm_num) (by norm_num)) < 0.262483 := by
  intro ω₀ ω₁ N
  have hI_in : cqCondMutualInfo ω₀ ω₁ = 1 := by
    unfold cqCondMutualInfo
    rw [bellPair_partialTrace false, bellPair_partialTrace true]
    have havg : (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 / 2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [havg]
    have hgap : matEntropy ((1 / 2 : ℂ) • (ω₀ + ω₁)) - (matEntropy ω₀ + matEntropy ω₁) / 2 = 1 :=
      bell_input_entropy_gap
    linarith
  have hI_out : cqCondMutualInfo (N.applyMat ω₀) (N.applyMat ω₁) = (5 / 8) * log2 5 - (3 / 4) * log2 3 := by
    unfold cqCondMutualInfo
    rw [channelTensor_depolHalf_id_bellPair false, channelTensor_depolHalf_id_bellPair true,
      depolarizedBellPair_partialTrace false, depolarizedBellPair_partialTrace true]
    have havg : (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 / 2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [havg]
    have hgap : matEntropy ((1 / 2 : ℂ) • (localHalfDepolarization (bellPair false) +
          localHalfDepolarization (bellPair true))) -
        (matEntropy (localHalfDepolarization (bellPair false)) +
          matEntropy (localHalfDepolarization (bellPair true))) / 2 =
        (5 / 8) * log2 5 - (3 / 4) * log2 3 :=
      bell_output_entropy_gap
    linarith
  refine ⟨bellPairDensity_not_isSeparable false, bellPairDensity_not_isSeparable true,
    hI_in, hI_out, ?_, ?_⟩
  · rw [hI_in, hI_out, div_one]; exact bellEntropyGap_strict.2
  · rw [hHR.1]; norm_num

/-! ### 2. Proposition 2: Heterogeneous Odds-Additive Lower Bound -/

/-- Recursive heterogeneous tensor product `⨂_{i=0}^{k-1} N_i : QuantumChannel (2^k) (2^k)`
of `k` qubit channels. -/
def channelProd : (k : ℕ) → (Fin k → QuantumChannel 2 2) → QuantumChannel (2 ^ k) (2 ^ k)
  | 0, _ => idQuantumChannel 1
  | k + 1, N => channelTensor (channelProd k (fun i => N i.castSucc)) (N (Fin.last k))

/-- A unital qubit channel `N` with Bloch-axis gain `g ∈ [0, 1]` (corresponding to `‖T‖_{op}^2 = g`
via maximizing singular vectors `T v = √g u`): `N` restricts on an orthonormal input basis
`{v₀, v₁}` to a `BSC_δ` with `1 - 2δ = √g` in an orthonormal output basis `{u₀, u₁}`. -/
def HasBlochAxisGain (N : QuantumChannel 2 2) (g : ℝ) : Prop :=
  ∃ (_hg0 : 0 ≤ g) (hg1 : g ≤ 1) (v₀ v₁ u₀ u₁ : Fin 2 → ℂ)
    (hv₀ : ∑ i, ‖v₀ i‖ ^ 2 = 1) (hv₁ : ∑ i, ‖v₁ i‖ ^ 2 = 1)
    (hu₀ : ∑ i, ‖u₀ i‖ ^ 2 = 1) (hu₁ : ∑ i, ‖u₁ i‖ ^ 2 = 1),
    star v₀ ⬝ᵥ v₁ = 0 ∧ star u₀ ⬝ᵥ u₁ = 0 ∧
    applyDensity N (pureState v₀ hv₀) =
      binaryPureMix u₀ u₁ hu₀ hu₁ ((1 + Real.sqrt g) / 2)
        (by have := Real.sqrt_nonneg g; linarith) (by have := Real.sqrt_le_one.mpr hg1; linarith) ∧
    applyDensity N (pureState v₁ hv₁) =
      binaryPureMix u₀ u₁ hu₀ hu₁ ((1 - Real.sqrt g) / 2)
        (by have := Real.sqrt_le_one.mpr hg1; linarith) (by have := Real.sqrt_nonneg g; linarith)

/-- Witness: `qubitDepolarizingChannel p` has Bloch-axis gain `(1 - p)^2`. -/
theorem qubitDepolarizingChannel_hasBlochAxisGain {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasBlochAxisGain (qubitDepolarizingChannel p hp0 hp1) ((1 - p) ^ 2) := by
  refine ⟨sq_nonneg _, by nlinarith, ![1, 0], ![0, 1], ![1, 0], ![0, 1],
    by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two],
    by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two],
    by simp [dotProduct, Fin.sum_univ_two], by simp [dotProduct, Fin.sum_univ_two], ?_, ?_⟩
  · refine densityMatrix_ext ?_
    change (qubitDepolarizingChannel p hp0 hp1).applyMat _ = _
    have hsq : Real.sqrt ((1 - p) ^ 2) = 1 - p := Real.sqrt_sq (sub_nonneg.mpr hp1)
    rw [qubitDepolarizingChannel_applyMat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pureState, binaryPureMix, mixDensity, hsq] <;> push_cast <;> ring
  · refine densityMatrix_ext ?_
    change (qubitDepolarizingChannel p hp0 hp1).applyMat _ = _
    have hsq : Real.sqrt ((1 - p) ^ 2) = 1 - p := Real.sqrt_sq (sub_nonneg.mpr hp1)
    rw [qubitDepolarizingChannel_applyMat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pureState, binaryPureMix, mixDensity, hsq] <;> push_cast <;> ring

/-- Recursive product probability distribution on `Fin (2 ^ m)` matching `kronMat` (`2^(r+1) = 2^r * 2`). -/
private def prodProb : (m : ℕ) → (Fin m → (Fin 2 → ℝ)) → Fin (2 ^ m) → ℝ
  | 0, _, _ => 1
  | r + 1, d, y =>
    prodProb r (fun i => d i.castSucc) (finProdFinEquiv.symm y).1 *
    d (Fin.last r) (finProdFinEquiv.symm y).2

/-- Recursive bijection `Fin (2 ^ m) ≃ (Fin m → Bool)` matching `kronMat` (`2^(r+1) = 2^r * 2`). -/
private def finPowTwoEquivBits : (m : ℕ) → Fin (2 ^ m) ≃ (Fin m → Bool)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => 0
      left_inv := fun x => Fin.ext (by omega)
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | r + 1 =>
    { toFun := fun y =>
        Fin.snoc (finPowTwoEquivBits r (finProdFinEquiv.symm y).1) ((finProdFinEquiv.symm y).2 == 0)
      invFun := fun f =>
        finProdFinEquiv ((finPowTwoEquivBits r).symm (Fin.init f), if f (Fin.last r) then 0 else 1)
      left_inv := fun y => by
        obtain ⟨⟨y1, y2⟩, rfl⟩ := finProdFinEquiv.surjective y
        simp only [Equiv.symm_apply_apply, Fin.init_snoc, Fin.snoc_last]
        congr 1; ext
        · rfl
        · fin_cases y2 <;> rfl
      right_inv := fun f => by
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          cases f (Fin.last r) <;> rfl
        · simp [Fin.snoc_castSucc, Fin.init] }

private lemma finPowTwoEquivBits_succ (r : ℕ) (y1 : Fin (2 ^ r)) (y2 : Fin 2) :
    finPowTwoEquivBits (r + 1) (finProdFinEquiv (y1, y2)) =
      Fin.snoc (finPowTwoEquivBits r y1) (y2 == 0) := by
  change Fin.snoc (α := fun _ => Bool)
      (finPowTwoEquivBits r ((finProdFinEquiv (m := 2 ^ r) (n := 2)).symm (finProdFinEquiv (y1, y2))).1)
      (((finProdFinEquiv (m := 2 ^ r) (n := 2)).symm (finProdFinEquiv (y1, y2))).2 == 0) = _
  rw [Equiv.symm_apply_apply]

private lemma prodProb_eq_bits : ∀ (m : ℕ) (d : Fin m → (Fin 2 → ℝ)) (y : Fin (2 ^ m)),
    prodProb m d y = ∏ i : Fin m, if finPowTwoEquivBits m y i then d i 0 else d i 1
  | 0, _, _ => by simp [prodProb]
  | r + 1, d, y => by
    obtain ⟨⟨y1, y2⟩, rfl⟩ := (finProdFinEquiv (m := 2 ^ r) (n := 2)).surjective y
    change prodProb r (fun i => d i.castSucc) (finProdFinEquiv.symm (finProdFinEquiv (y1, y2))).1 *
      d (Fin.last r) (finProdFinEquiv.symm (finProdFinEquiv (y1, y2))).2 = _
    rw [Equiv.symm_apply_apply, Fin.prod_univ_castSucc, prodProb_eq_bits r (fun i => d i.castSucc) y1]
    have hsucc := finPowTwoEquivBits_succ r y1 y2
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hsucc, Fin.snoc_castSucc]
    · rw [hsucc, Fin.snoc_last]
      fin_cases y2 <;> simp

/-- Classical `χ²`-contraction lower bound for `k` independent binary symmetric channels
with biases `√(g_i)` (`g_i ∈ [0, 1)`), evaluated via Cauchy–Schwarz + Sherman–Morrison. -/
private lemma bsc_prod_chiSq_ge_sherman_morrison {k : ℕ} (g : Fin k → ℝ)
    (hg0 : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i < 1) :
    let p := prodProb k (fun i => ![(1 + Real.sqrt (g i)) / 2, (1 - Real.sqrt (g i)) / 2])
    let q := prodProb k (fun i => ![(1 - Real.sqrt (g i)) / 2, (1 + Real.sqrt (g i)) / 2])
    let S := ∑ i : Fin k, g i / (1 - g i)
    S / (1 + S) ≤ ∑ y : Fin (2 ^ k), (p y - q y) ^ 2 / (2 * (p y + q y)) := by
  intro p q S
  let eBits : Fin (2 ^ k) ≃ (Fin k → Bool) := finPowTwoEquivBits k
  let pB : (Fin k → Bool) → ℝ := fun b =>
    ∏ i : Fin k, if b i then (1 + Real.sqrt (g i)) / 2 else (1 - Real.sqrt (g i)) / 2
  let qB : (Fin k → Bool) → ℝ := fun b =>
    ∏ i : Fin k, if b i then (1 - Real.sqrt (g i)) / 2 else (1 + Real.sqrt (g i)) / 2
  have hp_eq : ∀ y, p y = pB (eBits y) := fun y => by
    dsimp [p, pB, eBits]; rw [prodProb_eq_bits]; rfl
  have hq_eq : ∀ y, q y = qB (eBits y) := fun y => by
    dsimp [q, qB, eBits]; rw [prodProb_eq_bits]; rfl
  have hsum_eq : ∑ y : Fin (2 ^ k), (p y - q y) ^ 2 / (2 * (p y + q y)) =
      ∑ b : Fin k → Bool, (pB b - qB b) ^ 2 / (2 * (pB b + qB b)) :=
    Fintype.sum_equiv eBits _ _ (fun y => by rw [hp_eq, hq_eq])
  rw [hsum_eq]
  -- Positivity of `pB b` and `qB b`:
  have hpB_pos : ∀ b, 0 < pB b := fun b => Finset.prod_pos fun i _ => by
    have hs : Real.sqrt (g i) < 1 := by
      calc Real.sqrt (g i) < Real.sqrt 1 := Real.sqrt_lt_sqrt (hg0 i) (hg1 i)
        _ = 1 := Real.sqrt_one
    split_ifs <;> linarith [Real.sqrt_nonneg (g i)]
  have hqB_pos : ∀ b, 0 < qB b := fun b => Finset.prod_pos fun i _ => by
    have hs : Real.sqrt (g i) < 1 := by
      calc Real.sqrt (g i) < Real.sqrt 1 := Real.sqrt_lt_sqrt (hg0 i) (hg1 i)
        _ = 1 := Real.sqrt_one
    split_ifs <;> linarith [Real.sqrt_nonneg (g i)]
  -- Linear test function `L(b) = ∑ i, w i * (if b i then √(g i) else -√(g i))` with `w i = 1 / (1 - g i)`:
  let w : Fin k → ℝ := fun i => 1 / (1 - g i)
  let Z : Fin k → (Fin k → Bool) → ℝ := fun i b => if b i then Real.sqrt (g i) else -Real.sqrt (g i)
  let L : (Fin k → Bool) → ℝ := fun b => ∑ i : Fin k, w i * Z i b
  -- Expectation identities under `pB` and `qB` (via `Fintype.prod_sum`):
  have hE_p : ∀ i : Fin k, ∑ b : Fin k → Bool, pB b * Z i b = g i := fun i => by
    have hprod : ∑ b : Fin k → Bool, pB b * Z i b =
        ∏ j : Fin k, ∑ x : Bool,
          (if x then (1 + Real.sqrt (g j)) / 2 else (1 - Real.sqrt (g j)) / 2) *
          (if j = i then (if x then Real.sqrt (g i) else -Real.sqrt (g i)) else 1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
      simp [Z]
    rw [hprod, Finset.prod_eq_single i
      (fun j _ hj => by simp [hj]; ring)
      (fun h => absurd (Finset.mem_univ i) h)]
    simp only [↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]
    have hsq : Real.sqrt (g i) * Real.sqrt (g i) = g i := Real.mul_self_sqrt (hg0 i)
    nlinarith
  have hE_q : ∀ i : Fin k, ∑ b : Fin k → Bool, qB b * Z i b = -g i := fun i => by
    have hprod : ∑ b : Fin k → Bool, qB b * Z i b =
        ∏ j : Fin k, ∑ x : Bool,
          (if x then (1 - Real.sqrt (g j)) / 2 else (1 + Real.sqrt (g j)) / 2) *
          (if j = i then (if x then Real.sqrt (g i) else -Real.sqrt (g i)) else 1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
      simp [Z]
    rw [hprod, Finset.prod_eq_single i
      (fun j _ hj => by simp [hj]; ring)
      (fun h => absurd (Finset.mem_univ i) h)]
    simp only [↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]
    have hsq : Real.sqrt (g i) * Real.sqrt (g i) = g i := Real.mul_self_sqrt (hg0 i)
    nlinarith
  have hE2_p : ∀ i j : Fin k, ∑ b : Fin k → Bool, pB b * (Z i b * Z j b) =
      if i = j then g i else g i * g j := fun i j => by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hsq : ∀ b, Z i b * Z i b = g i := fun b => by
        dsimp [Z]; split_ifs <;> nlinarith [Real.mul_self_sqrt (hg0 i)]
      simp_rw [hsq, ← Finset.sum_mul]
      have hsum1 : ∑ b : Fin k → Bool, pB b = 1 := by
        rw [show (∑ b : Fin k → Bool, pB b) = ∏ r : Fin k, ∑ x : Bool,
            if x then (1 + Real.sqrt (g r)) / 2 else (1 - Real.sqrt (g r)) / 2 from
          (Fintype.prod_sum (fun r (x : Bool) =>
            if x then (1 + Real.sqrt (g r)) / 2 else (1 - Real.sqrt (g r)) / 2)).symm]
        exact Finset.prod_eq_one fun r _ => by simp [Fintype.sum_bool]; ring
      rw [hsum1, one_mul]
    · rw [if_neg hij]
      have hprod : ∑ b : Fin k → Bool, pB b * (Z i b * Z j b) =
          ∏ r : Fin k, ∑ x : Bool,
            (if x then (1 + Real.sqrt (g r)) / 2 else (1 - Real.sqrt (g r)) / 2) *
            (if r = i then (if x then Real.sqrt (g i) else -Real.sqrt (g i))
             else if r = j then (if x then Real.sqrt (g j) else -Real.sqrt (g j)) else 1) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_subset (Finset.subset_univ {i, j})
          (fun r _ hr => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [hr.1, hr.2]),
          Finset.prod_pair hij]
        simp [Z, Ne.symm hij]
      rw [hprod, ← Finset.prod_subset (Finset.subset_univ {i, j})
        (fun r _ hr => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [hr.1, hr.2]; ring),
        Finset.prod_pair hij]
      simp only [↓reduceIte, Ne.symm hij, Fintype.sum_bool, Bool.false_eq_true]
      have hi : ((1 + Real.sqrt (g i)) / 2 * Real.sqrt (g i) + (1 - Real.sqrt (g i)) / 2 * -Real.sqrt (g i)) = g i := by
        nlinarith [Real.mul_self_sqrt (hg0 i)]
      have hj : ((1 + Real.sqrt (g j)) / 2 * Real.sqrt (g j) + (1 - Real.sqrt (g j)) / 2 * -Real.sqrt (g j)) = g j := by
        nlinarith [Real.mul_self_sqrt (hg0 j)]
      rw [hi, hj]
  have hE2_q : ∀ i j : Fin k, ∑ b : Fin k → Bool, qB b * (Z i b * Z j b) =
      if i = j then g i else g i * g j := fun i j => by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hsq : ∀ b, Z i b * Z i b = g i := fun b => by
        dsimp [Z]; split_ifs <;> nlinarith [Real.mul_self_sqrt (hg0 i)]
      simp_rw [hsq, ← Finset.sum_mul]
      have hsum1 : ∑ b : Fin k → Bool, qB b = 1 := by
        rw [show (∑ b : Fin k → Bool, qB b) = ∏ r : Fin k, ∑ x : Bool,
            if x then (1 - Real.sqrt (g r)) / 2 else (1 + Real.sqrt (g r)) / 2 from
          (Fintype.prod_sum (fun r (x : Bool) =>
            if x then (1 - Real.sqrt (g r)) / 2 else (1 + Real.sqrt (g r)) / 2)).symm]
        exact Finset.prod_eq_one fun r _ => by simp [Fintype.sum_bool]; ring
      rw [hsum1, one_mul]
    · rw [if_neg hij]
      have hprod : ∑ b : Fin k → Bool, qB b * (Z i b * Z j b) =
          ∏ r : Fin k, ∑ x : Bool,
            (if x then (1 - Real.sqrt (g r)) / 2 else (1 + Real.sqrt (g r)) / 2) *
            (if r = i then (if x then Real.sqrt (g i) else -Real.sqrt (g i))
             else if r = j then (if x then Real.sqrt (g j) else -Real.sqrt (g j)) else 1) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_subset (Finset.subset_univ {i, j})
          (fun r _ hr => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [hr.1, hr.2]),
          Finset.prod_pair hij]
        simp [Z, Ne.symm hij]
      rw [hprod, ← Finset.prod_subset (Finset.subset_univ {i, j})
        (fun r _ hr => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [hr.1, hr.2]; ring),
        Finset.prod_pair hij]
      simp only [↓reduceIte, Ne.symm hij, Fintype.sum_bool, Bool.false_eq_true]
      have hi : ((1 - Real.sqrt (g i)) / 2 * Real.sqrt (g i) + (1 + Real.sqrt (g i)) / 2 * -Real.sqrt (g i)) = -g i := by
        nlinarith [Real.mul_self_sqrt (hg0 i)]
      have hj : ((1 - Real.sqrt (g j)) / 2 * Real.sqrt (g j) + (1 + Real.sqrt (g j)) / 2 * -Real.sqrt (g j)) = -g j := by
        nlinarith [Real.mul_self_sqrt (hg0 j)]
      rw [hi, hj]; ring
  -- Now compute `∑ b, ((pB b - qB b) / 2) * L b = ∑ i, w i * g i` and `∑ b, ((pB b + qB b) / 2) * (L b)^2`:
  have hnum : ∑ b : Fin k → Bool, ((pB b - qB b) / 2) * L b = ∑ i : Fin k, w i * g i := by
    simp only [L, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ b, (pB b - qB b) / 2 * (w i * Z i b) = w i * ((pB b * Z i b - qB b * Z i b) / 2) := fun b => by ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, hE_p i, hE_q i]
    ring
  have hden : ∑ b : Fin k → Bool, ((pB b + qB b) / 2) * (L b) ^ 2 =
      (∑ i : Fin k, w i ^ 2 * (g i * (1 - g i))) + (∑ i : Fin k, w i * g i) ^ 2 := by
    have hsq : ∀ b, ((pB b + qB b) / 2) * (L b) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, w i * w j * (((pB b * (Z i b * Z j b) + qB b * (Z i b * Z j b)) / 2)) := fun b => by
      simp only [L, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have h1 : (∑ i : Fin k, ∑ b : Fin k → Bool, ∑ j : Fin k,
        w i * w j * ((pB b * (Z i b * Z j b) + qB b * (Z i b * Z j b)) / 2)) =
        ∑ i : Fin k, ∑ j : Fin k, w i * w j * (if i = j then g i else g i * g j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hE2_p i j, hE2_q i j]
      ring
    rw [h1]
    have hsplit : ∀ i j : Fin k, w i * w j * (if i = j then g i else g i * g j) =
        (if i = j then w i ^ 2 * (g i * (1 - g i)) else 0) + (w i * g i) * (w j * g j) := fun i j => by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, ↓reduceIte, zero_add]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp
    · simp only [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
  -- Apply Cauchy–Schwarz: `(∑ b, ((pB b - qB b) / 2) * L b)^2 ≤ (∑ b, (pB b - qB b)^2 / (2*(pB b + qB b))) * (∑ b, ((pB b + qB b) / 2) * (L b)^2)`:
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun b : Fin k → Bool => (pB b - qB b) / Real.sqrt (2 * (pB b + qB b)))
    (fun b : Fin k → Bool => Real.sqrt ((pB b + qB b) / 2) * L b)
  have hL_eq : ∑ b : Fin k → Bool,
      ((pB b - qB b) / Real.sqrt (2 * (pB b + qB b))) * (Real.sqrt ((pB b + qB b) / 2) * L b) =
      ∑ b : Fin k → Bool, ((pB b - qB b) / 2) * L b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have hpos : 0 < pB b + qB b := add_pos (hpB_pos b) (hqB_pos b)
    have hrat : Real.sqrt ((pB b + qB b) / 2) / Real.sqrt (2 * (pB b + qB b)) = 1 / 2 := by
      rw [← Real.sqrt_div (by positivity)]
      have : (pB b + qB b) / 2 / (2 * (pB b + qB b)) = (1 / 2 : ℝ) ^ 2 := by field_simp [hpos.ne']
      rw [this, Real.sqrt_sq (by norm_num)]
    calc (pB b - qB b) / Real.sqrt (2 * (pB b + qB b)) * (Real.sqrt ((pB b + qB b) / 2) * L b)
        = (pB b - qB b) * (Real.sqrt ((pB b + qB b) / 2) / Real.sqrt (2 * (pB b + qB b))) * L b := by ring
      _ = ((pB b - qB b) / 2) * L b := by rw [hrat]; ring
  have hR1 : ∑ b : Fin k → Bool, ((pB b - qB b) / Real.sqrt (2 * (pB b + qB b))) ^ 2 =
      ∑ b : Fin k → Bool, (pB b - qB b) ^ 2 / (2 * (pB b + qB b)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [div_pow, Real.sq_sqrt (by linarith [hpB_pos b, hqB_pos b])]
  have hR2 : ∑ b : Fin k → Bool, (Real.sqrt ((pB b + qB b) / 2) * L b) ^ 2 =
      ∑ b : Fin k → Bool, ((pB b + qB b) / 2) * (L b) ^ 2 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_pow, Real.sq_sqrt (by linarith [hpB_pos b, hqB_pos b])]
  rw [hL_eq, hR1, hR2, hnum, hden] at hcs
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => div_nonneg (hg0 i) (sub_pos.mpr (hg1 i)).le
  by_cases hS0 : S = 0
  · rw [hS0, zero_div]
    exact Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (by linarith [hpB_pos b, hqB_pos b])
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hw_eq : ∑ i : Fin k, w i * g i = S :=
      Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
    have hw2_eq : ∑ i : Fin k, w i ^ 2 * (g i * (1 - g i)) = S :=
      Finset.sum_congr rfl fun i _ => by
        dsimp [w]
        have h1m : 1 - g i ≠ 0 := (sub_pos.mpr (hg1 i)).ne'
        field_simp [h1m]
    rw [hw_eq, hw2_eq] at hcs
    have hden_pos : 0 < S + S ^ 2 := by nlinarith
    have hdiv : S ^ 2 / (S + S ^ 2) ≤ ∑ b : Fin k → Bool, (pB b - qB b) ^ 2 / (2 * (pB b + qB b)) :=
      (div_le_iff₀ hden_pos).mpr hcs
    have hsm' : S ^ 2 / (S + S ^ 2) = S / (1 + S) := by
      have h1S : 1 + S ≠ 0 := by linarith
      field_simp [hS_pos.ne', h1S]
    rwa [hsm'] at hdiv

private def prodVec : (m : ℕ) → (Fin m → (Fin 2 → ℂ)) → (Fin (2 ^ m) → ℂ)
  | 0, _, _ => 1
  | r + 1, f, j =>
      prodVec r (fun i => f i.castSucc) (finProdFinEquiv.symm j).1 * f (Fin.last r) (finProdFinEquiv.symm j).2

private def prodMat : (m : ℕ) → (Fin m → Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ
  | 0, _ => 1
  | r + 1, A => kronMat (prodMat r (fun i => A i.castSucc)) (A (Fin.last r))

private def P_at : (m : ℕ) → (j : Fin m) → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ
  | 0, j, _ => Fin.elim0 j
  | r + 1, j, A =>
      if h : j.val = r then kronMat 1 A else kronMat (P_at r ⟨j.val, by omega⟩ A) 1

private lemma unitary_mul_conjTranspose_of_left {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (h : Uᴴ * U = 1) :
    U * Uᴴ = 1 := by
  have hdet : U.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv h
  rw [← hinv]
  exact Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hdet)

private lemma hprodVec_norm : ∀ (m : ℕ) (f : Fin m → (Fin 2 → ℂ)),
    (∀ i, ∑ a : Fin 2, ‖f i a‖ ^ 2 = 1) → ∑ j : Fin (2 ^ m), ‖prodVec m f j‖ ^ 2 = 1
  | 0, _, _ => by simp [prodVec]
  | r + 1, f, hf => by
    have h1 : ∑ j : Fin (2 ^ (r + 1)), ‖prodVec (r + 1) f j‖ ^ 2 =
        ∑ q : Fin (2 ^ r) × Fin 2, ‖prodVec r (fun i => f i.castSucc) q.1‖ ^ 2 * ‖f (Fin.last r) q.2‖ ^ 2 :=
      Fintype.sum_equiv (finProdFinEquiv (m := 2 ^ r) (n := 2)).symm _ _ (fun j => by
        simp [prodVec, norm_mul, mul_pow])
    rw [h1, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hf (Fin.last r), mul_one]
    exact hprodVec_norm r (fun i => f i.castSucc) (fun i => hf i.castSucc)

private lemma hprodVec_inner : ∀ (m : ℕ) (f₁ f₂ : Fin m → (Fin 2 → ℂ)),
    star (prodVec m f₁) ⬝ᵥ prodVec m f₂ = ∏ i : Fin m, (star (f₁ i) ⬝ᵥ f₂ i)
  | 0, _, _ => by simp [prodVec, dotProduct]
  | r + 1, f₁, f₂ => by
    rw [Fin.prod_univ_castSucc, ← hprodVec_inner r (fun i => f₁ i.castSucc) (fun i => f₂ i.castSucc)]
    unfold dotProduct
    have h1 : ∑ j : Fin (2 ^ (r + 1)), star (prodVec (r + 1) f₁) j * prodVec (r + 1) f₂ j =
        ∑ q : Fin (2 ^ r) × Fin 2,
          (star (prodVec r (fun i => f₁ i.castSucc) q.1) * prodVec r (fun i => f₂ i.castSucc) q.1) *
          (star (f₁ (Fin.last r) q.2) * f₂ (Fin.last r) q.2) :=
      Fintype.sum_equiv (finProdFinEquiv (m := 2 ^ r) (n := 2)).symm _ _ (fun j => by
        change star (prodVec r (fun i => f₁ i.castSucc) (finProdFinEquiv.symm j).1 *
            f₁ (Fin.last r) (finProdFinEquiv.symm j).2) *
          (prodVec r (fun i => f₂ i.castSucc) (finProdFinEquiv.symm j).1 *
            f₂ (Fin.last r) (finProdFinEquiv.symm j).2) = _
        rw [star_mul']; ring)
    rw [h1, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; rfl

private lemma hprod_apply : ∀ (m : ℕ) (M : Fin m → QuantumChannel 2 2) (f : Fin m → (Fin 2 → ℂ))
    (hf : ∀ i, ∑ a : Fin 2, ‖f i a‖ ^ 2 = 1) (U : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (_hMU : ∀ i, (M i).applyMat (pureState (f i) (hf i)).mat = U i),
    (channelProd m M).applyMat (pureState (prodVec m f) (hprodVec_norm m f hf)).mat = prodMat m U
  | 0, _, _, _, _, _ => by
    change (idQuantumChannel 1).applyMat _ = 1
    rw [idQuantumChannel_applyMat]
    ext i j; fin_cases i; fin_cases j; simp [pureState, prodVec]
  | r + 1, M, f, hf, U, hMU => by
    have hpure_kron : (pureState (prodVec (r + 1) f) (hprodVec_norm (r + 1) f hf)).mat =
        kronMat (pureState (prodVec r (fun i => f i.castSucc)) (hprodVec_norm r _ (fun i => hf i.castSucc))).mat
          (pureState (f (Fin.last r)) (hf (Fin.last r))).mat := by
      ext a b
      obtain ⟨⟨a1, a2⟩, rfl⟩ := (finProdFinEquiv (m := 2 ^ r) (n := 2)).surjective a
      obtain ⟨⟨b1, b2⟩, rfl⟩ := (finProdFinEquiv (m := 2 ^ r) (n := 2)).surjective b
      rw [kronMat_finProdFinEquiv]
      change (prodVec r (fun i => f i.castSucc) (finProdFinEquiv.symm (finProdFinEquiv (a1, a2))).1 *
          f (Fin.last r) (finProdFinEquiv.symm (finProdFinEquiv (a1, a2))).2) *
        star (prodVec r (fun i => f i.castSucc) (finProdFinEquiv.symm (finProdFinEquiv (b1, b2))).1 *
          f (Fin.last r) (finProdFinEquiv.symm (finProdFinEquiv (b1, b2))).2) = _
      simp only [Equiv.symm_apply_apply, pureState, Matrix.of_apply, star_mul']
      ring
    change (channelTensor (channelProd r (fun i => M i.castSucc)) (M (Fin.last r))).applyMat _ = _
    rw [hpure_kron, channelTensor_applyMat_kron,
      hprod_apply r (fun i => M i.castSucc) (fun i => f i.castSucc) (fun i => hf i.castSucc)
        (fun i => U i.castSucc) (fun i => hMU i.castSucc),
      hMU (Fin.last r)]
    rfl

private lemma hP_psd : ∀ (m : ℕ) (j : Fin m) (A : Matrix (Fin 2) (Fin 2) ℂ), A.PosSemidef → (P_at m j A).PosSemidef
  | 0, j, _, _ => Fin.elim0 j
  | r + 1, j, A, hA => by
    rw [P_at]
    by_cases h : j.val = r
    · simp only [h, ↓reduceDIte]; exact kronMat_posSemidef Matrix.PosSemidef.one hA
    · simp only [h, ↓reduceDIte]; exact kronMat_posSemidef (hP_psd r ⟨j.val, by omega⟩ A hA) Matrix.PosSemidef.one

private lemma hP_add : ∀ (m : ℕ) (j : Fin m) (A B : Matrix (Fin 2) (Fin 2) ℂ),
    P_at m j A + P_at m j B = P_at m j (A + B)
  | 0, j, _, _ => Fin.elim0 j
  | r + 1, j, A, B => by
    rw [P_at, P_at, P_at]
    by_cases h : j.val = r
    · simp only [h, ↓reduceDIte]
      exact (by ext a b; simp [kronMat]; ring :
        kronMat (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ) A + kronMat 1 B = kronMat 1 (A + B))
    · simp only [h, ↓reduceDIte, ← hP_add r ⟨j.val, by omega⟩ A B]
      exact (by ext a b; simp [kronMat]; ring :
        kronMat (P_at r ⟨j.val, by omega⟩ A) (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          kronMat (P_at r ⟨j.val, by omega⟩ B) 1 =
          kronMat (P_at r ⟨j.val, by omega⟩ A + P_at r ⟨j.val, by omega⟩ B) 1)

private lemma hP_one : ∀ (m : ℕ) (j : Fin m), P_at m j 1 = 1
  | 0, j => Fin.elim0 j
  | r + 1, j => by
    rw [P_at]
    by_cases h : j.val = r
    · simp only [h, ↓reduceDIte]; exact kronMat_one (2 ^ r) 2
    · simp only [h, ↓reduceDIte, hP_one r ⟨j.val, by omega⟩]; exact kronMat_one (2 ^ r) 2

private lemma prodMat_trace_one : ∀ (n : ℕ) (V : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i, (V i).trace = 1) → (prodMat n V).trace = 1
  | 0, _, _ => by simp [prodMat]
  | s + 1, V, hV => by
    change (kronMat (prodMat s (fun i => V i.castSucc)) (V (Fin.last s))).trace = 1
    rw [kronMat_trace, prodMat_trace_one s _ (fun i => hV i.castSucc), hV (Fin.last s), mul_one]

private lemma hP_trace : ∀ (m : ℕ) (j : Fin m) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Fin m → Matrix (Fin 2) (Fin 2) ℂ), (∀ i, (U i).trace = 1) →
    (P_at m j A * prodMat m U).trace = (A * U j).trace
  | 0, j, _, _, _ => Fin.elim0 j
  | r + 1, j, A, U, hU => by
    rw [P_at, prodMat]
    by_cases h : j.val = r
    · simp only [h, ↓reduceDIte]
      have hj : j = Fin.last r := Fin.ext h
      have hmul : kronMat (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ) A *
          kronMat (prodMat r (fun i => U i.castSucc)) (U (Fin.last r)) =
          kronMat (1 * prodMat r (fun i => U i.castSucc)) (A * U (Fin.last r)) :=
        kronMat_mul _ _ _ _
      rw [hj]
      refine (congrArg Matrix.trace hmul).trans ?_
      rw [Matrix.one_mul]
      exact (kronMat_trace _ _).trans (by
        rw [prodMat_trace_one r (fun i => U i.castSucc) (fun i => hU i.castSucc), one_mul])
    · simp only [h, ↓reduceDIte]
      have hj : (⟨j.val, by omega⟩ : Fin r).castSucc = j := Fin.ext rfl
      have hmul : kronMat (P_at r ⟨j.val, by omega⟩ A) (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          kronMat (prodMat r (fun i => U i.castSucc)) (U (Fin.last r)) =
          kronMat (P_at r ⟨j.val, by omega⟩ A * prodMat r (fun i => U i.castSucc)) (1 * U (Fin.last r)) :=
        kronMat_mul _ _ _ _
      refine (congrArg Matrix.trace hmul).trans ?_
      rw [Matrix.one_mul]
      exact (kronMat_trace _ _).trans (by
        rw [hP_trace r ⟨j.val, by omega⟩ A (fun i => U i.castSucc) (fun i => hU i.castSucc),
          hj, hU (Fin.last r), mul_one])

private lemma prodMat_unit : ∀ (m : ℕ) (A : Fin m → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i, (A i)ᴴ * A i = 1) → (prodMat m A)ᴴ * prodMat m A = 1
  | 0, _, _ => by simp [prodMat]
  | r + 1, A, hA => by
    change (kronMat (prodMat r (fun i => A i.castSucc)) (A (Fin.last r)))ᴴ *
      kronMat (prodMat r (fun i => A i.castSucc)) (A (Fin.last r)) = 1
    rw [kronMat_conjTranspose, kronMat_mul, prodMat_unit r _ (fun i => hA i.castSucc),
      hA (Fin.last r), kronMat_one]

private lemma prodMat_diag : ∀ (m : ℕ) (d : Fin m → (Fin 2 → ℝ)) (A : Fin m → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i, (A i)ᴴ * A i = 1) →
    (prodMat m A)ᴴ * prodMat m (fun i => A i * Matrix.diagonal (fun b => (d i b : ℂ)) * (A i)ᴴ) * prodMat m A =
    Matrix.diagonal (fun y : Fin (2 ^ m) => (prodProb m d y : ℂ))
  | 0, d, A, _ => by ext a b; fin_cases a; fin_cases b; simp [prodMat, prodProb]
  | r + 1, d, A, hA => by
    have hstep : (kronMat (prodMat r (fun i => A i.castSucc)) (A (Fin.last r)))ᴴ *
        kronMat (prodMat r (fun i => A i.castSucc * Matrix.diagonal (fun b => (d i.castSucc b : ℂ)) * (A i.castSucc)ᴴ))
          (A (Fin.last r) * Matrix.diagonal (fun b => (d (Fin.last r) b : ℂ)) * (A (Fin.last r))ᴴ) *
        kronMat (prodMat r (fun i => A i.castSucc)) (A (Fin.last r)) =
        kronMat ((prodMat r (fun i => A i.castSucc))ᴴ *
          prodMat r (fun i => A i.castSucc * Matrix.diagonal (fun b => (d i.castSucc b : ℂ)) * (A i.castSucc)ᴴ) *
          prodMat r (fun i => A i.castSucc))
          (Matrix.diagonal (fun b => (d (Fin.last r) b : ℂ))) := by
      rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul]
      congr 1
      calc (A (Fin.last r))ᴴ * (A (Fin.last r) * Matrix.diagonal (fun b => (d (Fin.last r) b : ℂ)) * (A (Fin.last r))ᴴ) * A (Fin.last r)
          = ((A (Fin.last r))ᴴ * A (Fin.last r)) * Matrix.diagonal (fun b => (d (Fin.last r) b : ℂ)) * ((A (Fin.last r))ᴴ * A (Fin.last r)) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun b => (d (Fin.last r) b : ℂ)) := by rw [hA (Fin.last r), Matrix.one_mul, Matrix.mul_one]
    change (kronMat (prodMat r (fun i => A i.castSucc)) (A (Fin.last r)))ᴴ *
        kronMat (prodMat r (fun i => A i.castSucc * Matrix.diagonal (fun b => (d i.castSucc b : ℂ)) * (A i.castSucc)ᴴ))
          (A (Fin.last r) * Matrix.diagonal (fun b => (d (Fin.last r) b : ℂ)) * (A (Fin.last r))ᴴ) *
        kronMat (prodMat r (fun i => A i.castSucc)) (A (Fin.last r)) = _
    rw [hstep, prodMat_diag r (fun i => d i.castSucc) (fun i => A i.castSucc) (fun i => hA i.castSucc)]
    ext a b
    obtain ⟨⟨a1, a2⟩, rfl⟩ := (finProdFinEquiv (m := 2 ^ r) (n := 2)).surjective a
    obtain ⟨⟨b1, b2⟩, rfl⟩ := (finProdFinEquiv (m := 2 ^ r) (n := 2)).surjective b
    change kronMat (Matrix.diagonal fun y : Fin (2 ^ r) => (prodProb r (fun i => d i.castSucc) y : ℂ))
        (Matrix.diagonal fun b : Fin 2 => (d (Fin.last r) b : ℂ))
        (finProdFinEquiv (a1, a2)) (finProdFinEquiv (b1, b2)) =
      (Matrix.diagonal fun y : Fin (2 ^ r * 2) => (prodProb (r + 1) d y : ℂ))
        (finProdFinEquiv (a1, a2)) (finProdFinEquiv (b1, b2))
    rw [kronMat_finProdFinEquiv]
    by_cases h1 : a1 = b1
    · subst h1
      by_cases h2 : a2 = b2
      · subst h2
        simp only [Matrix.diagonal_apply_eq, prodProb, Equiv.symm_apply_apply, Complex.ofReal_mul]
      · have hab : (finProdFinEquiv (a1, a2) : Fin (2 ^ r * 2)) ≠ finProdFinEquiv (a1, b2) :=
          fun h => h2 (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [Matrix.diagonal_apply, hab, h2]
    · have hab : (finProdFinEquiv (a1, a2) : Fin (2 ^ r * 2)) ≠ finProdFinEquiv (b1, b2) :=
        fun h => h1 (congrArg Prod.fst (finProdFinEquiv.injective h))
      simp [Matrix.diagonal_apply, hab, h1]

private lemma orthBasis_unitary {u₀ u₁ : Fin 2 → ℂ} (hu₀ : ∑ i, ‖u₀ i‖ ^ 2 = 1)
    (hu₁ : ∑ i, ‖u₁ i‖ ^ 2 = 1) (hu_orth : star u₀ ⬝ᵥ u₁ = 0) :
    let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => if b = 0 then u₀ a else u₁ a
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  have hU_l : Uᴴ * U = 1 := by
    ext a b; fin_cases a <;> fin_cases b
    · have h1 : (Uᴴ * U) 0 0 = ∑ x : Fin 2, star (u₀ x) * u₀ x := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
      change (Uᴴ * U) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
      rw [h1]
      simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, hu₀,
        Complex.ofReal_one, Matrix.one_apply_eq]
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, U, dotProduct] using hu_orth
    · have h := congrArg star hu_orth
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, U, dotProduct, map_sum, map_mul, mul_comm] using h
    · have h1 : (Uᴴ * U) 1 1 = ∑ x : Fin 2, star (u₁ x) * u₁ x := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
      change (Uᴴ * U) 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
      rw [h1]
      simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, hu₁,
        Complex.ofReal_one, Matrix.one_apply_eq]
  exact ⟨hU_l, unitary_mul_conjTranspose_of_left U hU_l⟩

private lemma proposition2_part1 {k : ℕ} (hk : 1 ≤ k) (N : Fin k → QuantumChannel 2 2)
    (g : Fin k → ℝ) (hgain : ∀ i, HasBlochAxisGain (N i) (g i))
    (i₀ : Fin k) (hi₀ : g i₀ = 1) :
    etaD umegakiRelEntropy (channelProd k N) = 1 := by
  have hd2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  choose hg0 hg1 v₀ v₁ u₀ u₁ hv₀ hv₁ hu₀ hu₁ hv_orth hu_orth hN_v₀ hN_v₁ using fun i => hgain i
  refine le_antisymm (etaD_le_one umegakiRelEntropy _ (etaD_set_nonempty hd2 _)) ?_
  let f₀ : Fin k → (Fin 2 → ℂ) := fun i => v₀ i
  let f₁ : Fin k → (Fin 2 → ℂ) := fun i => if i = i₀ then v₁ i else v₀ i
  have hf₀ : ∀ i, ∑ a : Fin 2, ‖f₀ i a‖ ^ 2 = 1 := hv₀
  have hf₁ : ∀ i, ∑ a : Fin 2, ‖f₁ i a‖ ^ 2 = 1 := fun i => by dsimp [f₁]; split_ifs; exacts [hv₁ i, hv₀ i]
  have hforth : star (prodVec k f₀) ⬝ᵥ prodVec k f₁ = 0 := by
    rw [hprodVec_inner]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [f₀, f₁, hv_orth i₀])
  let ρ := binaryPureMix (prodVec k f₀) (prodVec k f₁) (hprodVec_norm k f₀ hf₀) (hprodVec_norm k f₁ hf₁)
    (1 / 3) (by norm_num) (by norm_num)
  let σ := binaryPureMix (prodVec k f₀) (prodVec k f₁) (hprodVec_norm k f₀ hf₀) (hprodVec_norm k f₁ hf₁)
    (2 / 3) (by norm_num) (by norm_num)
  have hD_in := umegakiD_binaryPureMix (prodVec k f₀) (prodVec k f₁)
    (hprodVec_norm k f₀ hf₀) (hprodVec_norm k f₁ hf₁) hforth
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
  have hbk_pos : 0 < bernKl (1 / 3) (2 / 3) := bernKl_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hU_sum : (pureState (u₀ i₀) (hu₀ i₀)).mat + (pureState (u₁ i₀) (hu₁ i₀)).mat = 1 := by
    have hU_r := (orthBasis_unitary (hu₀ i₀) (hu₁ i₀) (hu_orth i₀)).2
    rw [← hU_r]
    ext a b; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pureState]
  let M : QuantumChannel (2 ^ k) 2 :=
    povmChannel ![P_at k i₀ (pureState (u₀ i₀) (hu₀ i₀)).mat, P_at k i₀ (pureState (u₁ i₀) (hu₁ i₀)).mat]
      (fun b => by fin_cases b <;> exact hP_psd k i₀ _ (pureState _ _).posSemidef)
      (by rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          rw [hP_add, hU_sum, hP_one])
  have hM_out : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (applyDensity M (applyDensity (channelProd k N)
        (binaryPureMix (prodVec k f₀) (prodVec k f₁) (hprodVec_norm k f₀ hf₀) (hprodVec_norm k f₁ hf₁) t ht0 ht1))).mat =
      diagProbMat ![t, 1 - t] := by
    intro t ht0 ht1
    change M.applyMat ((channelProd k N).applyMat _) = _
    have hlin_add : ∀ M₁ M₂, (channelProd k N).applyMat (M₁ + M₂) =
        (channelProd k N).applyMat M₁ + (channelProd k N).applyMat M₂ := fun M₁ M₂ => by
      unfold QuantumChannel.applyMat; simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    have hlin_smul : ∀ (a : ℂ) M₁, (channelProd k N).applyMat (a • M₁) =
        a • (channelProd k N).applyMat M₁ := fun a M₁ => by
      unfold QuantumChannel.applyMat; simp [Finset.smul_sum]
    simp only [binaryPureMix, mixDensity]
    rw [hlin_add, hlin_smul, hlin_smul, povmChannel_applyMat]
    let U₀ : Fin k → Matrix (Fin 2) (Fin 2) ℂ := fun i => (applyDensity (N i) (pureState (f₀ i) (hf₀ i))).mat
    let U₁ : Fin k → Matrix (Fin 2) (Fin 2) ℂ := fun i => (applyDensity (N i) (pureState (f₁ i) (hf₁ i))).mat
    rw [hprod_apply k N f₀ hf₀ U₀ (fun _ => rfl), hprod_apply k N f₁ hf₁ U₁ (fun _ => rfl)]
    have hU₀_i0 : U₀ i₀ = (pureState (u₀ i₀) (hu₀ i₀)).mat := by
      dsimp [U₀, f₀]; rw [hN_v₀ i₀]; simp [hi₀, binaryPureMix, mixDensity]
    have hU₁_i0 : U₁ i₀ = (pureState (u₁ i₀) (hu₁ i₀)).mat := by
      dsimp [U₁, f₁]; simp only [↓reduceIte]; rw [hN_v₁ i₀]; simp [hi₀, binaryPureMix, mixDensity]
    have htr00 : ((pureState (u₀ i₀) (hu₀ i₀)).mat * (pureState (u₀ i₀) (hu₀ i₀)).mat).trace = 1 := by
      rw [pureState_mul_self, (pureState _ _).trace_one]
    have htr11 : ((pureState (u₁ i₀) (hu₁ i₀)).mat * (pureState (u₁ i₀) (hu₁ i₀)).mat).trace = 1 := by
      rw [pureState_mul_self, (pureState _ _).trace_one]
    have htr01 : ((pureState (u₀ i₀) (hu₀ i₀)).mat * (pureState (u₁ i₀) (hu₁ i₀)).mat).trace = 0 := by
      have h0 : (pureState (u₀ i₀) (hu₀ i₀)).mat * (pureState (u₁ i₀) (hu₁ i₀)).mat = 0 := by
        ext a b
        simp only [pureState, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
        have h1 : (∑ x : Fin 2, u₀ i₀ a * star (u₀ i₀ x) * (u₁ i₀ x * star (u₁ i₀ b))) =
            u₀ i₀ a * (star (u₀ i₀) ⬝ᵥ u₁ i₀) * star (u₁ i₀ b) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [h1, hu_orth i₀, mul_zero, zero_mul]
      rw [h0, Matrix.trace_zero]
    have htr10 : ((pureState (u₁ i₀) (hu₁ i₀)).mat * (pureState (u₀ i₀) (hu₀ i₀)).mat).trace = 0 := by
      rw [Matrix.trace_mul_comm, htr01]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [diagProbMat, Matrix.diagonal_apply_eq, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      fin_cases a
      · change (t : ℂ) * (P_at k i₀ (pureState (u₀ i₀) (hu₀ i₀)).mat * prodMat k U₀).trace +
            ((1 - t : ℝ) : ℂ) * (P_at k i₀ (pureState (u₀ i₀) (hu₀ i₀)).mat * prodMat k U₁).trace = (t : ℂ)
        rw [hP_trace k i₀ _ U₀ (fun i => (applyDensity _ _).trace_one),
          hP_trace k i₀ _ U₁ (fun i => (applyDensity _ _).trace_one), hU₀_i0, hU₁_i0, htr00, htr01]
        ring
      · change (t : ℂ) * (P_at k i₀ (pureState (u₁ i₀) (hu₁ i₀)).mat * prodMat k U₀).trace +
            ((1 - t : ℝ) : ℂ) * (P_at k i₀ (pureState (u₁ i₀) (hu₁ i₀)).mat * prodMat k U₁).trace = ((1 - t : ℝ) : ℂ)
        rw [hP_trace k i₀ _ U₀ (fun i => (applyDensity _ _).trace_one),
          hP_trace k i₀ _ U₁ (fun i => (applyDensity _ _).trace_one), hU₀_i0, hU₁_i0, htr10, htr11]
        ring
    · simp [diagProbMat, hab]
  have hdpi := umegakiD_dpi M (applyDensity (channelProd k N) ρ) (applyDensity (channelProd k N) σ)
  have hD_M : umegakiRelEntropy.D (applyDensity M (applyDensity (channelProd k N) ρ))
      (applyDensity M (applyDensity (channelProd k N) σ)) = ENNReal.ofReal (bernKl (1 / 3) (2 / 3)) := by
    have hMρ : (applyDensity M (applyDensity (channelProd k N) ρ)).mat = diagProbMat ![1 / 3, 2 / 3] := by
      rw [hM_out (1 / 3) (by norm_num) (by norm_num)]
      congr 1; ext i; fin_cases i <;> simp <;> norm_num
    have hMσ : (applyDensity M (applyDensity (channelProd k N) σ)).mat = diagProbMat ![2 / 3, 1 / 3] := by
      rw [hM_out (2 / 3) (by norm_num) (by norm_num)]
      congr 1; ext i; fin_cases i <;> simp <;> norm_num
    rw [umegakiRelEntropy.diag_eq_kl ![1 / 3, 2 / 3] ![2 / 3, 1 / 3] _ _ hMρ hMσ]
    unfold klDivENN bernKl
    have hno : ¬ ∃ b : Fin 2, 0 < (![1 / 3, 2 / 3] : Fin 2 → ℝ) b ∧ (![2 / 3, 1 / 3] : Fin 2 → ℝ) b ≤ 0 := by
      rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
    rw [if_neg hno, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    congr 1; norm_num
  have hD_out_ge : ENNReal.ofReal (bernKl (1 / 3) (2 / 3)) ≤
      umegakiRelEntropy.D (applyDensity (channelProd k N) ρ) (applyDensity (channelProd k N) σ) :=
    hD_M ▸ hdpi
  have hD_out_fin : umegakiRelEntropy.D (applyDensity (channelProd k N) ρ)
      (applyDensity (channelProd k N) σ) < ⊤ :=
    lt_of_le_of_lt (umegakiRelEntropy.dpi _ ρ σ) (by change umegakiD _ _ < ⊤; rw [hD_in]; exact ENNReal.ofReal_lt_top)
  have hrat_ge : 1 ≤ (umegakiRelEntropy.D (applyDensity (channelProd k N) ρ)
      (applyDensity (channelProd k N) σ)).toReal / (umegakiRelEntropy.D ρ σ).toReal := by
    have hden : (umegakiRelEntropy.D ρ σ).toReal = bernKl (1 / 3) (2 / 3) := by
      change (umegakiD _ _).toReal = _; rw [hD_in, ENNReal.toReal_ofReal hbk_pos.le]
    rw [hden, le_div_iff₀ hbk_pos, one_mul, ← ENNReal.toReal_ofReal hbk_pos.le]
    exact ENNReal.toReal_mono hD_out_fin.ne hD_out_ge
  exact hrat_ge.trans (le_csSup (etaD_bddAbove umegakiRelEntropy _)
    ⟨ρ, σ, by change 0 < umegakiD _ _; rw [hD_in]; exact ENNReal.ofReal_pos.mpr hbk_pos,
      by change umegakiD _ _ < ⊤; rw [hD_in]; exact ENNReal.ofReal_lt_top, rfl⟩)

private lemma proposition2_part2 {k : ℕ} (hk : 1 ≤ k) (N : Fin k → QuantumChannel 2 2)
    (g : Fin k → ℝ) (hgain : ∀ i, HasBlochAxisGain (N i) (g i))
    (hg1 : ∀ i, g i < 1) :
    let S := ∑ i : Fin k, g i / (1 - g i)
    S / (1 + S) ≤ etaD umegakiRelEntropy (channelProd k N) := by
    intro S
    choose hg0 _hg1 v₀ v₁ u₀ u₁ hv₀ hv₁ hu₀ hu₁ hv_orth hu_orth hN_v₀ hN_v₁ using fun i => hgain i
    have hchi := bsc_prod_chiSq_ge_sherman_morrison g hg0 hg1
    refine hchi.trans ?_
    let U_i : Fin k → Matrix (Fin 2) (Fin 2) ℂ := fun i =>
      Matrix.of fun a b => if b = 0 then u₀ i a else u₁ i a
    have hU_i_unit : ∀ i, (U_i i)ᴴ * U_i i = 1 := fun i => (orthBasis_unitary (hu₀ i) (hu₁ i) (hu_orth i)).1
    let U := prodMat k U_i
    have hU_l : Uᴴ * U = 1 := prodMat_unit k U_i hU_i_unit
    have hU_r : U * Uᴴ = 1 := unitary_mul_conjTranspose_of_left U hU_l
    let dp : Fin k → (Fin 2 → ℝ) := fun i => ![(1 + Real.sqrt (g i)) / 2, (1 - Real.sqrt (g i)) / 2]
    let dq : Fin k → (Fin 2 → ℝ) := fun i => ![(1 - Real.sqrt (g i)) / 2, (1 + Real.sqrt (g i)) / 2]
    let p : Fin (2 ^ k) → ℝ := prodProb k dp
    let q : Fin (2 ^ k) → ℝ := prodProb k dq
    have hN_v0_diag : ∀ i : Fin k,
        (N i).applyMat (pureState (v₀ i) (hv₀ i)).mat =
          U_i i * Matrix.diagonal (fun b => (dp i b : ℂ)) * (U_i i)ᴴ := fun i => by
      have h := congrArg DensityMatrix.mat (hN_v₀ i)
      change (N i).applyMat (pureState (v₀ i) (hv₀ i)).mat = _ at h
      rw [h]
      ext a b
      simp only [binaryPureMix, mixDensity, pureState, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        U_i, dp, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]
      push_cast; ring
    have hN_v1_diag : ∀ i : Fin k,
        (N i).applyMat (pureState (v₁ i) (hv₁ i)).mat =
          U_i i * Matrix.diagonal (fun b => (dq i b : ℂ)) * (U_i i)ᴴ := fun i => by
      have h := congrArg DensityMatrix.mat (hN_v₁ i)
      change (N i).applyMat (pureState (v₁ i) (hv₁ i)).mat = _ at h
      rw [h]
      ext a b
      simp only [binaryPureMix, mixDensity, pureState, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        U_i, dq, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]
      push_cast; ring
    have hout0 : (channelProd k N).applyMat (pureState (prodVec k v₀) (hprodVec_norm k v₀ hv₀)).mat =
        U * Matrix.diagonal (fun y => (p y : ℂ)) * Uᴴ := by
      rw [hprod_apply k N v₀ hv₀ (fun i => U_i i * Matrix.diagonal (fun b => (dp i b : ℂ)) * (U_i i)ᴴ) hN_v0_diag]
      have hd := prodMat_diag k dp U_i hU_i_unit
      calc prodMat k (fun i => U_i i * Matrix.diagonal (fun b => (dp i b : ℂ)) * (U_i i)ᴴ)
          = (U * Uᴴ) * prodMat k (fun i => U_i i * Matrix.diagonal (fun b => (dp i b : ℂ)) * (U_i i)ᴴ) * (U * Uᴴ) := by
            rw [hU_r, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * prodMat k (fun i => U_i i * Matrix.diagonal (fun b => (dp i b : ℂ)) * (U_i i)ᴴ) * U) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun y => (p y : ℂ)) * Uᴴ := by rw [hd]
    have hout1 : (channelProd k N).applyMat (pureState (prodVec k v₁) (hprodVec_norm k v₁ hv₁)).mat =
        U * Matrix.diagonal (fun y => (q y : ℂ)) * Uᴴ := by
      rw [hprod_apply k N v₁ hv₁ (fun i => U_i i * Matrix.diagonal (fun b => (dq i b : ℂ)) * (U_i i)ᴴ) hN_v1_diag]
      have hd := prodMat_diag k dq U_i hU_i_unit
      calc prodMat k (fun i => U_i i * Matrix.diagonal (fun b => (dq i b : ℂ)) * (U_i i)ᴴ)
          = (U * Uᴴ) * prodMat k (fun i => U_i i * Matrix.diagonal (fun b => (dq i b : ℂ)) * (U_i i)ᴴ) * (U * Uᴴ) := by
            rw [hU_r, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * prodMat k (fun i => U_i i * Matrix.diagonal (fun b => (dq i b : ℂ)) * (U_i i)ᴴ) * U) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun y => (q y : ℂ)) * Uᴴ := by rw [hd]
    have hforth : star (prodVec k v₀) ⬝ᵥ prodVec k v₁ = 0 := by
      rw [hprodVec_inner]
      let i0 : Fin k := ⟨0, by omega⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (hv_orth i0)
    let σ := binaryPureMix (prodVec k v₀) (prodVec k v₁) (hprodVec_norm k v₀ hv₀) (hprodVec_norm k v₁ hv₁)
      (1 / 2) (by norm_num) (by norm_num)
    let σ_out := applyDensity (channelProd k N) σ
    let X_out := (channelProd k N).applyMat ((pureState (prodVec k v₀) (hprodVec_norm k v₀ hv₀)).mat -
      (pureState (prodVec k v₁) (hprodVec_norm k v₁ hv₁)).mat)
    have hlin_add : ∀ M₁ M₂, (channelProd k N).applyMat (M₁ + M₂) =
        (channelProd k N).applyMat M₁ + (channelProd k N).applyMat M₂ := fun M₁ M₂ => by
      unfold QuantumChannel.applyMat; simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    have hlin_sub : ∀ M₁ M₂, (channelProd k N).applyMat (M₁ - M₂) =
        (channelProd k N).applyMat M₁ - (channelProd k N).applyMat M₂ := fun M₁ M₂ => by
      unfold QuantumChannel.applyMat; simp [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
    have hlin_smul : ∀ (a : ℂ) M₁, (channelProd k N).applyMat (a • M₁) =
        a • (channelProd k N).applyMat M₁ := fun a M₁ => by
      unfold QuantumChannel.applyMat; simp [Finset.smul_sum]
    have hσ_out_diag : Uᴴ * σ_out.mat * U = Matrix.diagonal (fun y => (((p y + q y) / 2 : ℝ) : ℂ)) := by
      change Uᴴ * (channelProd k N).applyMat _ * U = _
      simp only [σ, binaryPureMix, mixDensity]
      rw [hlin_add, hlin_smul, hlin_smul, hout0, hout1]
      calc Uᴴ * (((1 / 2 : ℝ) : ℂ) • (U * Matrix.diagonal (fun y => (p y : ℂ)) * Uᴴ) +
              ((1 - 1 / 2 : ℝ) : ℂ) • (U * Matrix.diagonal (fun y => (q y : ℂ)) * Uᴴ)) * U
          = ((1 / 2 : ℝ) : ℂ) • ((Uᴴ * U) * Matrix.diagonal (fun y => (p y : ℂ)) * (Uᴴ * U)) +
            ((1 - 1 / 2 : ℝ) : ℂ) • ((Uᴴ * U) * Matrix.diagonal (fun y => (q y : ℂ)) * (Uᴴ * U)) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((1 / 2 : ℝ) : ℂ) • Matrix.diagonal (fun y => (p y : ℂ)) +
            ((1 - 1 / 2 : ℝ) : ℂ) • Matrix.diagonal (fun y => (q y : ℂ)) := by
              simp only [hU_l, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal (fun y => (((p y + q y) / 2 : ℝ) : ℂ)) := by
              ext a b; by_cases hab : a = b
              · subst hab; simp; push_cast; ring
              · simp [hab]
    have hX_out_diag : Uᴴ * X_out * U = Matrix.diagonal (fun y => ((p y - q y : ℝ) : ℂ)) := by
      dsimp [X_out]
      rw [hlin_sub, hout0, hout1]
      calc Uᴴ * (U * Matrix.diagonal (fun y => (p y : ℂ)) * Uᴴ -
              U * Matrix.diagonal (fun y => (q y : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun y => (p y : ℂ)) * (Uᴴ * U) -
            (Uᴴ * U) * Matrix.diagonal (fun y => (q y : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun y => (p y : ℂ)) - Matrix.diagonal (fun y => (q y : ℂ)) := by
              simp only [hU_l, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal (fun y => ((p y - q y : ℝ) : ℂ)) := by
              ext a b; by_cases hab : a = b
              · subst hab; simp
              · simp [hab]
    have hp_pos : ∀ y, 0 < p y := fun y => by
      dsimp [p]; rw [prodProb_eq_bits]
      exact Finset.prod_pos fun i _ => by
        have hs : Real.sqrt (g i) < 1 := by
          calc Real.sqrt (g i) < Real.sqrt 1 := Real.sqrt_lt_sqrt (hg0 i) (hg1 i)
            _ = 1 := Real.sqrt_one
        split_ifs <;> simp [dp] <;> linarith [Real.sqrt_nonneg (g i)]
    have hq_pos : ∀ y, 0 < q y := fun y => by
      dsimp [q]; rw [prodProb_eq_bits]
      exact Finset.prod_pos fun i _ => by
        have hs : Real.sqrt (g i) < 1 := by
          calc Real.sqrt (g i) < Real.sqrt 1 := Real.sqrt_lt_sqrt (hg0 i) (hg1 i)
            _ = 1 := Real.sqrt_one
        split_ifs <;> simp [dq] <;> linarith [Real.sqrt_nonneg (g i)]
    have hσ_out_pd : σ_out.mat.PosDef := by
      have hD_pd : (Matrix.diagonal (fun y : Fin (2 ^ k) => (((p y + q y) / 2 : ℝ) : ℂ))).PosDef :=
        Matrix.PosDef.diagonal fun y => Complex.zero_lt_real.mpr (by linarith [hp_pos y, hq_pos y])
      have heq : σ_out.mat = U * Matrix.diagonal (fun y => (((p y + q y) / 2 : ℝ) : ℂ)) * Uᴴ := by
        rw [← hσ_out_diag]
        calc σ_out.mat = (U * Uᴴ) * σ_out.mat * (U * Uᴴ) := by rw [hU_r, Matrix.one_mul, Matrix.mul_one]
          _ = U * (Uᴴ * σ_out.mat * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      rw [heq]
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hD_pd.isHermitian.eq, Matrix.mul_assoc], fun v hv => ?_⟩
      have hUv : Uᴴ.mulVec v ≠ 0 := fun h0 => hv (by
        calc v = (U * Uᴴ).mulVec v := by rw [hU_r, Matrix.one_mulVec]
          _ = U.mulVec (Uᴴ.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero])
      have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun y => (((p y + q y) / 2 : ℝ) : ℂ)) * Uᴴ).mulVec v =
          star (Uᴴ.mulVec v) ⬝ᵥ (Matrix.diagonal (fun y => (((p y + q y) / 2 : ℝ) : ℂ))).mulVec (Uᴴ.mulVec v) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [h1]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hUv
    have hpos_out : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → (σ_out.mat + (t : ℂ) • X_out).PosDef := fun t ht0 ht4 => by
      have hD_pd : (Matrix.diagonal (fun y : Fin (2 ^ k) =>
          ((((1 / 2 + t) * p y + (1 / 2 - t) * q y : ℝ) : ℂ)))).PosDef :=
        Matrix.PosDef.diagonal fun y => Complex.zero_lt_real.mpr (by nlinarith [hp_pos y, hq_pos y])
      have heq : σ_out.mat + (t : ℂ) • X_out =
          U * Matrix.diagonal (fun y => ((((1 / 2 + t) * p y + (1 / 2 - t) * q y : ℝ) : ℂ))) * Uᴴ := by
        have h1 : Uᴴ * (σ_out.mat + (t : ℂ) • X_out) * U =
            Matrix.diagonal (fun y => ((((1 / 2 + t) * p y + (1 / 2 - t) * q y : ℝ) : ℂ))) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hσ_out_diag, hX_out_diag]
          ext a b; by_cases hab : a = b
          · subst hab; simp; push_cast; ring
          · simp [hab]
        rw [← h1]
        calc σ_out.mat + (t : ℂ) • X_out = (U * Uᴴ) * (σ_out.mat + (t : ℂ) • X_out) * (U * Uᴴ) := by
              rw [hU_r, Matrix.one_mul, Matrix.mul_one]
          _ = U * (Uᴴ * (σ_out.mat + (t : ℂ) • X_out) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      rw [heq, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hD_pd.isHermitian.eq, Matrix.mul_assoc], fun v hv => ?_⟩
      have hUv : Uᴴ.mulVec v ≠ 0 := fun h0 => hv (by
        calc v = (U * Uᴴ).mulVec v := by rw [hU_r, Matrix.one_mulVec]
          _ = U.mulVec (Uᴴ.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero])
      have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun y => ((((1 / 2 + t) * p y + (1 / 2 - t) * q y : ℝ) : ℂ))) * Uᴴ).mulVec v =
          star (Uᴴ.mulVec v) ⬝ᵥ (Matrix.diagonal (fun y => ((((1 / 2 + t) * p y + (1 / 2 - t) * q y : ℝ) : ℂ)))).mulVec (Uᴴ.mulVec v) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [h1]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hUv
    have hX_out_H : X_out.IsHermitian :=
      applyMat_isHermitian _ ((pureState _ _).posSemidef.isHermitian.sub (pureState _ _).posSemidef.isHermitian)
    have hX_out_tr : X_out.trace = 0 := by
      dsimp [X_out]
      rw [hlin_sub, Matrix.trace_sub]
      have htr0 : ((channelProd k N).applyMat (pureState (prodVec k v₀) (hprodVec_norm k v₀ hv₀)).mat).trace = 1 :=
        (applyDensity (channelProd k N) (pureState (prodVec k v₀) (hprodVec_norm k v₀ hv₀))).trace_one
      have htr1 : ((channelProd k N).applyMat (pureState (prodVec k v₁) (hprodVec_norm k v₁ hv₁)).mat).trace = 1 :=
        (applyDensity (channelProd k N) (pureState (prodVec k v₁) (hprodVec_norm k v₁ hv₁))).trace_one
      rw [htr0, htr1, sub_self]
    have hlim_out := umegaki_bkm_local_limit σ_out hσ_out_pd X_out hX_out_H hX_out_tr (by norm_num : (0 : ℝ) < 1 / 4) hpos_out
    have hnorm_out : petzPrimalNormSq bkmMean σ_out.mat hσ_out_pd X_out =
        4 * ∑ y : Fin (2 ^ k), (p y - q y) ^ 2 / (2 * (p y + q y)) := by
      unfold petzPrimalNormSq
      rw [weightedMatrixForm_unitary_diag (fun a b => (bkmMean.m a b)⁻¹) hσ_out_pd.isHermitian
        hU_l hU_r (fun y => (p y + q y) / 2) hσ_out_diag X_out]
      unfold weightedMatrixForm
      rw [hX_out_diag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y (fun z _ hz => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hz)])
        (fun h => absurd (Finset.mem_univ y) h)]
      simp only [Matrix.diagonal_apply_eq, Complex.normSq_ofReal, bkmMean, logMean_self]
      have hpos : 0 < p y + q y := add_pos (hp_pos y) (hq_pos y)
      field_simp [hpos.ne']; ring
    rw [hnorm_out] at hlim_out
    -- Input `2 * bernKl (1/2 + t) (1/2) / t^2 → 4` as `t → 0⁺`:
    have hlim_in : Tendsto (fun t : ℝ => 2 * bernKl (1 / 2 + t) (1 / 2) / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 4) := by
      let σ2 : DensityMatrix 2 :=
        { mat := diagProbMat ![1 / 2, 1 / 2]
          posSemidef := Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> exact Complex.zero_le_real.mpr (by norm_num)
          trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num }
      have hσ2 : σ2.mat.PosDef := Matrix.PosDef.diagonal fun i => by
        fin_cases i <;> exact Complex.zero_lt_real.mpr (by norm_num)
      let X2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
      have hX2_H : X2.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [X2]
      have hX2_tr : X2.trace = 0 := by simp [X2, Matrix.trace_diagonal, Fin.sum_univ_two]
      have hpos2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → (σ2.mat + (t : ℂ) • X2).PosDef := fun t ht0 ht4 => by
        have hmat : σ2.mat + (t : ℂ) • X2 = diagProbMat (![1 / 2 + t, 1 / 2 - t] : Fin 2 → ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, X2, diagProbMat] <;> push_cast <;> ring
        rw [hmat]
        exact Matrix.PosDef.diagonal fun i => by
          fin_cases i
          · exact Complex.zero_lt_real.mpr (by simp; linarith)
          · exact Complex.zero_lt_real.mpr (by simp; linarith)
      have hlim2 := umegaki_bkm_local_limit σ2 hσ2 X2 hX2_H hX2_tr (by norm_num : (0 : ℝ) < 1 / 4) hpos2
      have hnorm2 : petzPrimalNormSq bkmMean σ2.mat hσ2 X2 = 4 := by
        have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * σ2.mat * 1 =
            Matrix.diagonal (fun i : Fin 2 => (((![1 / 2, 1 / 2] : Fin 2 → ℝ) i : ℝ) : ℂ)) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, diagProbMat]
        unfold petzPrimalNormSq
        rw [weightedMatrixForm_unitary_diag (fun a b => (bkmMean.m a b)⁻¹) hσ2.isHermitian
          (by simp : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1) (by simp) (![1 / 2, 1 / 2] : Fin 2 → ℝ) h1 X2]
        unfold weightedMatrixForm
        simp [Fin.sum_univ_two, X2, bkmMean, logMean_self]; norm_num
      rw [hnorm2] at hlim2
      refine hlim2.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht0 ht4
      have ht : 0 < t ∧ t ≤ 1 / 4 := ⟨ht0, ht4.le⟩
      simp only [ht, and_self, ↓reduceDIte]
      have hmat : σ2.mat + (t : ℂ) • X2 = diagProbMat ![1 / 2 + t, 1 - (1 / 2 + t)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, X2, diagProbMat] <;> ring
      have hD2 := umegakiRelEntropy.diag_eq_kl ![1 / 2 + t, 1 - (1 / 2 + t)] ![1 / 2, 1 - 1 / 2]
        ⟨σ2.mat + (t : ℂ) • X2, (hpos2 t ht0.le ht4.le).posSemidef, by
          rw [Matrix.trace_add, Matrix.trace_smul, σ2.trace_one, hX2_tr, smul_zero, add_zero]⟩
        σ2 hmat (by ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, diagProbMat] <;> norm_num)
      rw [hD2]
      unfold klDivENN bernKl
      have hno : ¬ ∃ b : Fin 2, 0 < (![1 / 2 + t, 1 - (1 / 2 + t)] : Fin 2 → ℝ) b ∧ (![1 / 2, 1 - 1 / 2] : Fin 2 → ℝ) b ≤ 0 := by
        rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
      have hsum : (∑ b : Fin 2, if 0 < (![1 / 2 + t, 1 - (1 / 2 + t)] : Fin 2 → ℝ) b then
          (![1 / 2 + t, 1 - (1 / 2 + t)] : Fin 2 → ℝ) b *
            Real.log ((![1 / 2 + t, 1 - (1 / 2 + t)] : Fin 2 → ℝ) b / (![1 / 2, 1 - 1 / 2] : Fin 2 → ℝ) b) else 0) =
          bernKl (1 / 2 + t) (1 / 2) := by
        rw [Fin.sum_univ_two]; rfl
      rw [if_neg hno, hsum]
      have hbk_nn := (bernKl_pos (by linarith : (0 : ℝ) ≤ 1 / 2 + t) (by linarith : 1 / 2 + t ≤ 1)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by linarith)).le
      rw [ENNReal.toReal_ofReal hbk_nn]; rfl
    have hdiv := hlim_out.div hlim_in (by norm_num : (4 : ℝ) ≠ 0)
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at hdiv
    refine le_of_tendsto hdiv ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht0 ht4
    have ht : 0 < t ∧ t ≤ 1 / 4 := ⟨ht0, ht4.le⟩
    simp only [Pi.div_apply, ht, and_self, ↓reduceDIte]
    let ρt := binaryPureMix (prodVec k v₀) (prodVec k v₁) (hprodVec_norm k v₀ hv₀) (hprodVec_norm k v₁ hv₁)
      (1 / 2 + t) (by linarith) (by linarith)
    have hD_in := umegakiD_binaryPureMix (prodVec k v₀) (prodVec k v₁)
      (hprodVec_norm k v₀ hv₀) (hprodVec_norm k v₁ hv₁) hforth
      (by linarith : (0 : ℝ) ≤ 1 / 2 + t) (by linarith : 1 / 2 + t ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hbk_pos : 0 < bernKl (1 / 2 + t) (1 / 2) :=
      bernKl_pos (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith)
    have hdens_out : (⟨σ_out.mat + (t : ℂ) • X_out, (hpos_out t ht0.le ht4.le).posSemidef, by
        rw [Matrix.trace_add, Matrix.trace_smul, σ_out.trace_one, hX_out_tr, smul_zero, add_zero]⟩ : DensityMatrix _) =
        applyDensity (channelProd k N) ρt := by
      refine densityMatrix_ext ?_
      change (channelProd k N).applyMat σ.mat + (t : ℂ) • X_out = (channelProd k N).applyMat ρt.mat
      dsimp [X_out]
      have hlin_r : t • (channelProd k N).applyMat
          ((pureState (prodVec k v₀) (hprodVec_norm k v₀ hv₀)).mat -
            (pureState (prodVec k v₁) (hprodVec_norm k v₁ hv₁)).mat) =
          (channelProd k N).applyMat ((t : ℂ) •
            ((pureState (prodVec k v₀) (hprodVec_norm k v₀ hv₀)).mat -
              (pureState (prodVec k v₁) (hprodVec_norm k v₁ hv₁)).mat)) := by
        rw [hlin_smul (t : ℂ) _]
        ext a b; simp [Complex.real_smul]
      rw [hlin_r, ← hlin_add]
      congr 1; ext a b
      simp only [σ, ρt, binaryPureMix, mixDensity, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hdens_out]
    have hratio_eq : (2 * (umegakiRelEntropy.D (applyDensity (channelProd k N) ρt) σ_out).toReal / t ^ 2) /
        (2 * bernKl (1 / 2 + t) (1 / 2) / t ^ 2) =
        (umegakiRelEntropy.D (applyDensity (channelProd k N) ρt) (applyDensity (channelProd k N) σ)).toReal /
          (umegakiRelEntropy.D ρt σ).toReal := by
      have hden : (umegakiRelEntropy.D ρt σ).toReal = bernKl (1 / 2 + t) (1 / 2) := by
        change (umegakiD ρt σ).toReal = _; rw [hD_in, ENNReal.toReal_ofReal hbk_pos.le]
      dsimp only [σ_out]
      rw [hden]
      have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht0).ne'
      field_simp [ht_ne, hbk_pos.ne']
    rw [hratio_eq]
    exact le_csSup (etaD_bddAbove umegakiRelEntropy _)
      ⟨ρt, σ, by change 0 < umegakiD ρt σ; rw [hD_in]; exact ENNReal.ofReal_pos.mpr hbk_pos,
        by change umegakiD ρt σ < ⊤; rw [hD_in]; exact ENNReal.ofReal_lt_top, rfl⟩

/-- **Proposition 2 (Heterogeneous odds-additive lower bound for unital qubit channels):**
Let `N₁, ..., N_k` (`k ≥ 1`) be qubit channels with Bloch-axis gains `g_i ∈ [0, 1]`.
1. If `g_i = 1` for some `i`, then `η_D(⨂_i N_i) = 1`.
2. If `g_i < 1` for all `i`, then setting `S := ∑_i g_i / (1 - g_i)`,
   `η_D(⨂_i N_i) ≥ S / (1 + S)` (and equivalently `η_D / (1 - η_D) ≥ S` when `η_D < 1`). -/
theorem proposition2_hetero_odds {k : ℕ} (hk : 1 ≤ k) (N : Fin k → QuantumChannel 2 2)
    (g : Fin k → ℝ) (hgain : ∀ i, HasBlochAxisGain (N i) (g i)) :
    (∀ i, g i = 1 → etaD umegakiRelEntropy (channelProd k N) = 1) ∧
    ((∀ i, g i < 1) →
      let S := ∑ i : Fin k, g i / (1 - g i)
      S / (1 + S) ≤ etaD umegakiRelEntropy (channelProd k N)) :=
  ⟨fun i₀ hi₀ => proposition2_part1 hk N g hgain i₀ hi₀,
   fun hg1 => proposition2_part2 hk N g hgain hg1⟩

/-! ### 3. Proposition 3(2): Asymmetric Diagonal Boundary-Skew Asymptotics -/

lemma logMean_eps_asymptotic :
    Tendsto (fun ε : ℝ => logMean ε (1 - ε) * Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ => 1 - 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))))
    simpa using h
  have h2 : Tendsto (fun ε : ℝ => 1 + Real.log (1 - ε) / Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hnum : Tendsto (fun ε : ℝ => Real.log (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ => Real.log (1 - ε)) 0 :=
        (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.sub continuousAt_id)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hden : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero |>.congr (fun ε => by simp [one_div])
    have hq := hnum.div_atTop hden
    simpa using tendsto_const_nhds.add hq
  have hdiv : Tendsto (fun ε : ℝ => (1 - 2 * ε) / (1 + Real.log (1 - ε) / Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := h1.div h2 (by norm_num)
    rw [div_one] at h
    exact h
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hne : ε ≠ 1 - ε := by linarith [hε.2]
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε.1]; linarith [hε.2])
  rw [logMean_eq_div_log_div hε.1 (by linarith [hε.2]) hne]
  have hlog_eq : Real.log (ε / (1 - ε)) = -(Real.log (1 / ε) + Real.log (1 - ε)) := by
    rw [Real.log_div hε.1.ne' (by linarith [hε.2]), one_div, Real.log_inv]; ring
  rw [hlog_eq]
  have hden_ne : Real.log (1 / ε) + Real.log (1 - ε) ≠ 0 := by
    have h1m : 1 / 2 < 1 - ε := by linarith [hε.2]
    have : ε < 1 - ε := by linarith [hε.2]
    have hlt : Real.log ε < Real.log (1 - ε) := Real.log_lt_log hε.1 this
    rw [one_div, Real.log_inv]; linarith
  field_simp [hlog_pos.ne', hden_ne]; ring

lemma logMean_eps_sq_asymptotic :
    Tendsto (fun ε : ℝ => logMean (ε ^ 2) ((1 - ε) ^ 2) * (2 * Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ => 1 - 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))))
    simpa using h
  have h2 : Tendsto (fun ε : ℝ => 1 + Real.log (1 - ε) / Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hnum : Tendsto (fun ε : ℝ => Real.log (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ => Real.log (1 - ε)) 0 :=
        (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.sub continuousAt_id)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hden : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero |>.congr (fun ε => by simp [one_div])
    simpa using tendsto_const_nhds.add (hnum.div_atTop hden)
  have hdiv : Tendsto (fun ε : ℝ => (1 - 2 * ε) / (1 + Real.log (1 - ε) / Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := h1.div h2 (by norm_num)
    rw [div_one] at h
    exact h
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hne : ε ^ 2 ≠ (1 - ε) ^ 2 := by nlinarith [hε.1, hε.2]
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε.1]; linarith [hε.2])
  rw [logMean_eq_div_log_div (sq_pos_of_pos hε.1) (sq_pos_of_pos (by linarith [hε.2])) hne]
  have hlog_eq : Real.log (ε ^ 2 / (1 - ε) ^ 2) = -2 * (Real.log (1 / ε) + Real.log (1 - ε)) := by
    rw [Real.log_div (sq_pos_of_pos hε.1).ne' (sq_pos_of_pos (by linarith [hε.2])).ne',
      Real.log_pow, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  rw [hlog_eq]
  have hden_ne : Real.log (1 / ε) + Real.log (1 - ε) ≠ 0 := by
    have hlt : Real.log ε < Real.log (1 - ε) := Real.log_lt_log hε.1 (by linarith [hε.2])
    rw [one_div, Real.log_inv]; linarith
  field_simp [hlog_pos.ne', hden_ne]; ring

/-- **Proposition 3(2) (asymmetric boundary-skew asymptotic reduction):**
For asymmetric diagonal boundary-skew channels with outputs `diag(a₁', b₁')`, `diag(a₂', b₂')`
and coherence factors `c₁, c₂` obeying the CP bounds `c₁^2 ≤ b₁'`, `c₂^2 ≤ a₂'`:
as `ε → 0⁺`, the rescaled two-copy BKM coherence ratio converges to
`c₁^2 c₂^2 / (2 L(a₁' b₂', b₁' a₂'))`, each single-copy rescaled ratio converges to
`c_i^2 / L(a_i', b_i')`, and the limiting ratio obeys the protection inequality
`c₁^2 c₂^2 / (2 L(a₁' b₂', b₁' a₂')) ≤ max(c₁^2 / L(a₁', b₁'), c₂^2 / L(a₂', b₂'))`. -/
theorem proposition3_asymmetric_boundary_asymptotic
    {a₁ b₁ a₂ b₂ c₁ c₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hc₁ : c₁ ^ 2 ≤ b₁) (hc₂ : c₂ ^ 2 ≤ a₂) :
    Tendsto (fun ε : ℝ =>
        (c₁ ^ 2 * c₂ ^ 2 * logMean (ε ^ 2) ((1 - ε) ^ 2) / logMean (a₁ * b₂) (b₁ * a₂)) * Real.log (1 / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (c₁ ^ 2 * c₂ ^ 2 / (2 * logMean (a₁ * b₂) (b₁ * a₂)))) ∧
    Tendsto (fun ε : ℝ => (c₁ ^ 2 * logMean ε (1 - ε) / logMean a₁ b₁) * Real.log (1 / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (c₁ ^ 2 / logMean a₁ b₁)) ∧
    Tendsto (fun ε : ℝ => (c₂ ^ 2 * logMean ε (1 - ε) / logMean a₂ b₂) * Real.log (1 / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (c₂ ^ 2 / logMean a₂ b₂)) ∧
    c₁ ^ 2 * c₂ ^ 2 / (2 * logMean (a₁ * b₂) (b₁ * a₂)) ≤
      max (c₁ ^ 2 / logMean a₁ b₁) (c₂ ^ 2 / logMean a₂ b₂) := by
  refine ⟨?_, ?_, ?_, bkm_asymmetric_boundary_protection ha₁ hb₁ ha₂ hb₂ hc₁ hc₂⟩
  · have h := logMean_eps_sq_asymptotic.const_mul (c₁ ^ 2 * c₂ ^ 2 / (2 * logMean (a₁ * b₂) (b₁ * a₂)))
    rw [mul_one] at h
    exact h.congr fun ε => by ring
  · have h := logMean_eps_asymptotic.const_mul (c₁ ^ 2 / logMean a₁ b₁)
    rw [mul_one] at h
    exact h.congr fun ε => by ring
  · have h := logMean_eps_asymptotic.const_mul (c₂ ^ 2 / logMean a₂ b₂)
    rw [mul_one] at h
    exact h.congr fun ε => by ring

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries