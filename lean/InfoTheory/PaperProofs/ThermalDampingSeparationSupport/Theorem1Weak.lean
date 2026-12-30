import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering

/-!
# Theorem 1 — Weak Temperature Ordering, Flagged Mixture, and Log-Odds Modulus

Closes Handover Item 2:
1. Block-diagonal entropy identity `matEntropy_blockDiag_weighted`:
   `S(⨁_s p_s M_s) = H(p) + ∑_s p_s S(M_s)`.
2. Flagged mixture channel `flaggedMixChannel` and flag-discarding channel `traceFlag`:
   output DPI (`coherentInfoN_comp_le`) yields the exact flagged-mixture inequality
   `I_c(ρ, 𝒜_{g,q}^{⊗ n}) ≤ ∑_s p_s (S(Tr_R τ_s) - S(τ_s))`.
3. Bit-flip covariance (`gadc_bitflip`) on each branch `s : Fin n → Bool` gives
   `S(Tr_R τ_s) - S(τ_s) = I_c(U_s ρ U_sᴴ, 𝒜_{g,p}^{⊗ n}) ≤ n Q_n(g, p) / ln 2`.
4. Weak temperature ordering for `Q_n`, `Q`, `γ_n`, and `γ*`.
5. Ground-state post-processing (`gadc_ground_postproc`) + `FiniteBlockOrdering.logOdds_modulus_and_continuity`
   discharging the log-odds modulus `0 ≤ ℓ(Γ(p)) - ℓ(Γ(q)) ≤ ln(q/p)` and continuity on `(0, 1/2]`
   for the actual thresholds `Γ = gammaN n` and `Γ = gammaStar`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter
  (kronPowerMat_mul kronPowerMat_conjTranspose kronPowerMat_one
   le_coherentInfoRegN coherentInfoRegN_le_quantumCapacity)
open InfoTheory.PaperProofs.QubitUnboundedHorizon
  (jointState famInfo krausN coherentInfoN_eq_famInfo partialTraceA_jointState
   jointState_posSemidef jointState_trace krausN_complete exists_mul_conjTranspose)
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering

/-! ### 1. Block-Diagonal Matrix Entropy -/

/-- Block-diagonal matrix `⨁_{j : Fin k} M j` of size `(k * d) × (k * d)`. -/
def blockDiag {k d : ℕ} (M : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (k * d)) (Fin (k * d)) ℂ :=
  Matrix.of fun i j =>
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    if pi.1 = pj.1 then M pi.1 pi.2 pj.2 else 0

theorem blockDiag_mul {k d : ℕ} (A B : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    blockDiag A * blockDiag B = blockDiag (fun j => A j * B j) := by
  ext i j
  obtain ⟨⟨k₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [blockDiag, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  by_cases h12 : k₁ = k₂
  · subst h12
    simp only [↓reduceIte]
    have hinner : ∀ x : Fin k,
        (∑ y : Fin d, (if k₁ = x then A k₁ a₁ y else 0) * (if x = k₁ then B x y a₂ else 0)) =
        if x = k₁ then ∑ y : Fin d, A k₁ a₁ y * B k₁ y a₂ else 0 := fun x => by
      by_cases hx : x = k₁
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    simp_rw [hinner]; simp
  · simp only [h12, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : k₁ = x
    · subst hx; simp [h12]
    · simp [hx]

theorem blockDiag_conjTranspose {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    (blockDiag A)ᴴ = blockDiag (fun j => (A j)ᴴ) := by
  ext i j
  obtain ⟨⟨k₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [blockDiag, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases h : k₁ = k₂
  · subst h; simp
  · simp [h, Ne.symm h]

theorem blockDiag_one {k d : ℕ} :
    blockDiag (fun _ : Fin k => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext i j
  obtain ⟨⟨k₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [blockDiag, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.one_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    by_cases ha : a₁ = a₂
    · subst ha; simp
    · have hne : finProdFinEquiv (k₁, a₁) ≠ finProdFinEquiv (k₁, a₂) := fun h =>
        ha (congrArg Prod.snd (finProdFinEquiv.injective h))
      simp [ha, hne]
  · have hne : finProdFinEquiv (k₁, a₁) ≠ finProdFinEquiv (k₂, a₂) := fun h =>
      hk (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [hk, hne]

/-- Entropy of a weighted block-diagonal state:
`S(⨁_j p_j M_j) = (∑_j negPLogP (p_j)) + ∑_j p_j S(M_j)`. -/
theorem matEntropy_blockDiag_weighted {k d : ℕ} (p : Fin k → ℝ)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hp0 : ∀ j, 0 ≤ p j) (hM_psd : ∀ j, (M j).PosSemidef) (hM_tr : ∀ j, (M j).trace = 1) :
    matEntropy (blockDiag fun j => (p j : ℂ) • M j) =
      (∑ j : Fin k, negPLogP (p j)) + ∑ j : Fin k, p j * matEntropy (M j) := by
  let U : Fin k → Matrix (Fin d) (Fin d) ℂ := fun j => (hM_psd j).isHermitian.eigenvectorUnitary
  let lam : Fin k → Fin d → ℝ := fun j => (hM_psd j).isHermitian.eigenvalues
  have hU_l : ∀ j, (U j)ᴴ * U j = 1 := fun j => by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp (hM_psd j).isHermitian.eigenvectorUnitary.2)
  have hU_r : ∀ j, U j * (U j)ᴴ = 1 := fun j => by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp (hM_psd j).isHermitian.eigenvectorUnitary.2)
  have hspec : ∀ j, M j = U j * Matrix.diagonal (fun a => (lam j a : ℂ)) * (U j)ᴴ := fun j => by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      (hM_psd j).isHermitian.spectral_theorem
  let Ub : Matrix (Fin (k * d)) (Fin (k * d)) ℂ := blockDiag U
  have hUb_l : Ubᴴ * Ub = 1 := by
    dsimp only [Ub]; rw [blockDiag_conjTranspose, blockDiag_mul]
    simp_rw [hU_l]; exact blockDiag_one
  have hUb_r : Ub * Ubᴴ = 1 := by
    dsimp only [Ub]; rw [blockDiag_conjTranspose, blockDiag_mul]
    simp_rw [hU_r]; exact blockDiag_one
  have hdiag : Ubᴴ * blockDiag (fun j => (p j : ℂ) • M j) * Ub =
      Matrix.diagonal (fun idx : Fin (k * d) =>
        ((p (finProdFinEquiv.symm idx).1 * lam (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 : ℝ) : ℂ)) := by
    dsimp only [Ub]
    rw [blockDiag_conjTranspose, blockDiag_mul, blockDiag_mul]
    ext i j
    obtain ⟨⟨k₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨k₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [blockDiag, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.diagonal_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte]
      have hblk : (U k₁)ᴴ * ((p k₁ : ℂ) • M k₁) * U k₁ =
          Matrix.diagonal (fun a => ((p k₁ * lam k₁ a : ℝ) : ℂ)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hspec k₁]
        have h1 : (U k₁)ᴴ * (U k₁ * Matrix.diagonal (fun a => (lam k₁ a : ℂ)) * (U k₁)ᴴ) * U k₁ =
            Matrix.diagonal (fun a => (lam k₁ a : ℂ)) := by
          rw [← Matrix.mul_assoc (U k₁)ᴴ (U k₁ * _), ← Matrix.mul_assoc (U k₁)ᴴ (U k₁),
            hU_l k₁, Matrix.one_mul, Matrix.mul_assoc, hU_l k₁, Matrix.mul_one]
        rw [h1]
        ext a b
        by_cases hab : a = b <;> simp [hab]
      rw [hblk, Matrix.diagonal_apply]
      by_cases ha : a₁ = a₂
      · subst ha; simp
      · have hne : finProdFinEquiv (k₁, a₁) ≠ finProdFinEquiv (k₁, a₂) := fun h =>
          ha (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [ha, hne]
    · have hne : finProdFinEquiv (k₁, a₁) ≠ finProdFinEquiv (k₂, a₂) := fun h =>
        hk (congrArg Prod.fst (finProdFinEquiv.injective h))
      simp [hk, hne]
  have hent : matEntropy (Ubᴴ * (blockDiag fun j => (p j : ℂ) • M j) * Ub) =
      matEntropy (blockDiag fun j => (p j : ℂ) • M j) := by
    have h := matEntropy_unitary_conj Ubᴴ (by simpa using hUb_r) (blockDiag fun j => (p j : ℂ) • M j)
    simpa [Matrix.conjTranspose_conjTranspose] using h
  rw [← hent, hdiag, matEntropy_diag_real, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsum_lam : ∑ a : Fin d, lam j a = 1 := by
    have htr := (hM_psd j).isHermitian.trace_eq_sum_eigenvalues
    rw [hM_tr j] at htr
    have htr' : ((∑ a, lam j a : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa [lam, Complex.ofReal_sum] using htr.symm
    exact Complex.ofReal_injective htr'
  have hMj : matEntropy (M j) = ∑ a : Fin d, negPLogP (lam j a) := by
    unfold matEntropy; rw [dif_pos (hM_psd j).isHermitian]
  rw [hMj, Finset.mul_sum]
  have hterm : ∀ a : Fin d, negPLogP (p j * lam j a) =
      negPLogP (p j) * lam j a + p j * negPLogP (lam j a) := fun a => by
    have hla : 0 ≤ lam j a := (hM_psd j).eigenvalues_nonneg a
    by_cases hpj : p j = 0
    · simp [hpj, negPLogP]
    · by_cases hla0 : lam j a = 0
      · simp [hla0, negPLogP]
      · have hp_pos : 0 < p j := lt_of_le_of_ne (hp0 j) (Ne.symm hpj)
        have hl_pos : 0 < lam j a := lt_of_le_of_ne hla (Ne.symm hla0)
        have hmul_pos : 0 < p j * lam j a := mul_pos hp_pos hl_pos
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hmul_pos), if_neg (not_le.mpr hp_pos), if_neg (not_le.mpr hl_pos),
          Real.log_mul hp_pos.ne' hl_pos.ne']
        ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_lam, mul_one]

/-! ### 2. Flagged Mixture Channel and Exact Branch Decomposition -/

/-- Flagged convex mixture of two qubit channels `N₀, N₁` with weight `w ∈ [0, 1]`,
outputting `(B, F) ∈ ℂ² ⊗ ℂ²`. -/
noncomputable def flaggedMixChannel (N₀ N₁ : QuantumChannel 2 2)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : QuantumChannel 2 (2 * 2) where
  numKraus := N₀.numKraus + N₁.numKraus
  kraus := fun idx =>
    if h : idx.1 < N₀.numKraus then
      Matrix.of fun r c =>
        let pr := finProdFinEquiv.symm r
        if pr.2 = 0 then ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨idx.1, h⟩ pr.1 c else 0
    else
      Matrix.of fun r c =>
        let pr := finProdFinEquiv.symm r
        if pr.2 = 1 then ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨idx.1 - N₀.numKraus, by omega⟩ pr.1 c else 0
  tracePreserving := by
    have h1w : ((Real.sqrt (1 - w) : ℝ) : ℂ) * ((Real.sqrt (1 - w) : ℝ) : ℂ) = ((1 - w : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    have hw' : ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt w : ℝ) : ℂ) = (w : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hw0
    rw [Fin.sum_univ_add]
    have hL : (∑ a : Fin N₀.numKraus,
        (if h : (Fin.castAdd N₁.numKraus a).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 0 then ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.castAdd N₁.numKraus a).1, h⟩ pr.1 c else 0
        else 0)ᴴ *
        (if h : (Fin.castAdd N₁.numKraus a).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 0 then ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.castAdd N₁.numKraus a).1, h⟩ pr.1 c else 0
        else 0)) = ((1 - w : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← N₀.tracePreserving, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Fin.coe_castAdd, a.2, ↓reduceDIte]
      ext c₁ c₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, star_zero, zero_mul, add_zero, map_mul,
        Complex.star_def, Complex.conj_ofReal, Fin.eta]
      linear_combination ((starRingEnd ℂ) (N₀.kraus a 0 c₁) * N₀.kraus a 0 c₂ +
        (starRingEnd ℂ) (N₀.kraus a 1 c₁) * N₀.kraus a 1 c₂) * h1w
    have hR : (∑ b : Fin N₁.numKraus,
        (if h : (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus then 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 1 then ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.natAdd N₀.numKraus b).1 - N₀.numKraus, by omega⟩ pr.1 c else 0)ᴴ *
        (if h : (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus then 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 1 then ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.natAdd N₀.numKraus b).1 - N₀.numKraus, by omega⟩ pr.1 c else 0)) =
        (w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← N₁.tracePreserving, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hnot : ¬ (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus := by simp
      simp only [hnot, ↓reduceDIte]
      ext c₁ c₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, star_zero, zero_mul, zero_add, map_mul,
        Complex.star_def, Complex.conj_ofReal, Fin.coe_natAdd, Nat.add_sub_cancel_left]
      have hb : (⟨b.1, b.2⟩ : Fin N₁.numKraus) = b := Fin.ext rfl
      rw [hb]
      linear_combination ((starRingEnd ℂ) (N₁.kraus b 0 c₁) * N₁.kraus b 0 c₂ +
        (starRingEnd ℂ) (N₁.kraus b 1 c₁) * N₁.kraus b 1 c₂) * hw'
    have hL' : (∑ a : Fin N₀.numKraus,
        ((if h : (Fin.castAdd N₁.numKraus a).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 0 then ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.castAdd N₁.numKraus a).1, h⟩ pr.1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 1 then ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.castAdd N₁.numKraus a).1 - N₀.numKraus, by omega⟩ pr.1 c else 0)ᴴ *
        (if h : (Fin.castAdd N₁.numKraus a).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 0 then ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.castAdd N₁.numKraus a).1, h⟩ pr.1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 1 then ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.castAdd N₁.numKraus a).1 - N₀.numKraus, by omega⟩ pr.1 c else 0))) =
        ((1 - w : ℝ) : ℂ) • 1 := by
      rw [← hL]
      refine Finset.sum_congr rfl fun a _ => by simp [a.2]
    have hR' : (∑ b : Fin N₁.numKraus,
        ((if h : (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 0 then ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.natAdd N₀.numKraus b).1, h⟩ pr.1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 1 then ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.natAdd N₀.numKraus b).1 - N₀.numKraus, by omega⟩ pr.1 c else 0)ᴴ *
        (if h : (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 0 then ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.natAdd N₀.numKraus b).1, h⟩ pr.1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) =>
            let pr := finProdFinEquiv.symm r
            if pr.2 = 1 then ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.natAdd N₀.numKraus b).1 - N₀.numKraus, by omega⟩ pr.1 c else 0))) =
        (w : ℂ) • 1 := by
      rw [← hR]
      refine Finset.sum_congr rfl fun b _ => by
        have hnot : ¬ (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus := by simp
        simp [hnot]
    rw [hL', hR', ← add_smul]
    push_cast; simp

/-- Partial-trace channel `Tr_F : M_{2×2} → M_2` discarding the flag qubit `F`. -/
def traceFlag : QuantumChannel (2 * 2) 2 where
  numKraus := 2
  kraus := fun f => Matrix.of fun b r =>
    let pr := finProdFinEquiv.symm r
    if pr.1 = b ∧ pr.2 = f then 1 else 0
  tracePreserving := by
    ext r₁ r₂
    obtain ⟨⟨b₁, f₁⟩, rfl⟩ := finProdFinEquiv.surjective r₁
    obtain ⟨⟨b₂, f₂⟩, rfl⟩ := finProdFinEquiv.surjective r₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, Matrix.one_apply]
    fin_cases b₁ <;> fin_cases f₁ <;> fin_cases b₂ <;> fin_cases f₂ <;>
      simp [Fin.sum_univ_two, finProdFinEquiv_apply_val]

theorem traceFlag_comp_flaggedMix (N₀ N₁ : QuantumChannel 2 2)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (channelComp traceFlag (flaggedMixChannel N₀ N₁ w hw0 hw1)).applyMat Y =
      ((1 - w : ℝ) : ℂ) • N₀.applyMat Y + (w : ℂ) • N₁.applyMat Y := by
  have h1w : ((Real.sqrt (1 - w) : ℝ) : ℂ) * ((Real.sqrt (1 - w) : ℝ) : ℂ) = ((1 - w : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hw' : ((Real.sqrt w : ℝ) : ℂ) * ((Real.sqrt w : ℝ) : ℂ) = (w : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hw0
  rw [channelComp_applyMat]
  set M_mix := (flaggedMixChannel N₀ N₁ w hw0 hw1).applyMat Y
  unfold QuantumChannel.applyMat traceFlag
  dsimp only
  rw [Fin.sum_univ_two]
  ext b₁ b₂
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul]
  -- Evaluate `f = 0` term (picks out `N₀` block) and `f = 1` term (picks out `N₁` block)
  have htf : ∀ (f : Fin 2) (M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ),
      (∑ x : Fin (2 * 2),
        (∑ y : Fin (2 * 2),
          (if (finProdFinEquiv.symm y).1 = b₁ ∧ (finProdFinEquiv.symm y).2 = f then (1 : ℂ) else 0) * M y x) *
        star (if (finProdFinEquiv.symm x).1 = b₂ ∧ (finProdFinEquiv.symm x).2 = f then (1 : ℂ) else 0)) =
      M (finProdFinEquiv (b₁, f)) (finProdFinEquiv (b₂, f)) := fun f M => by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ c₂ : Fin 2, ∀ f₂ : Fin 2,
        (∑ y : Fin (2 * 2),
          (if (finProdFinEquiv.symm y).1 = b₁ ∧ (finProdFinEquiv.symm y).2 = f then (1 : ℂ) else 0) *
            M y (finProdFinEquiv (c₂, f₂))) *
        star (if (finProdFinEquiv.symm (finProdFinEquiv (c₂, f₂))).1 = b₂ ∧
          (finProdFinEquiv.symm (finProdFinEquiv (c₂, f₂))).2 = f then (1 : ℂ) else 0) =
        if c₂ = b₂ ∧ f₂ = f then M (finProdFinEquiv (b₁, f)) (finProdFinEquiv (b₂, f)) else 0 := fun c₂ f₂ => by
      simp only [Equiv.symm_apply_apply]
      by_cases hc : c₂ = b₂ ∧ f₂ = f
      · rcases hc with ⟨rfl, hff⟩
        subst hff
        simp only [and_self, ↓reduceIte, star_one, mul_one]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        have h2 : ∀ c₁ : Fin 2, ∀ f₁ : Fin 2,
            (if c₁ = b₁ ∧ f₁ = f₂ then (1 : ℂ) else 0) *
              M (finProdFinEquiv (c₁, f₁)) (finProdFinEquiv (c₂, f₂)) =
            if c₁ = b₁ then (if f₁ = f₂ then M (finProdFinEquiv (c₁, f₁)) (finProdFinEquiv (c₂, f₂)) else 0) else 0 := by
          intro c₁ f₁; by_cases h1 : c₁ = b₁ <;> by_cases h2 : f₁ = f₂ <;> simp [h1, h2]
        simp_rw [h2]; simp
      · simp [hc]
    simp_rw [h1]
    have h3 : ∀ c₂ : Fin 2,
        (∑ f₂ : Fin 2, if c₂ = b₂ ∧ f₂ = f then M (finProdFinEquiv (b₁, f)) (finProdFinEquiv (b₂, f)) else 0) =
        if c₂ = b₂ then M (finProdFinEquiv (b₁, f)) (finProdFinEquiv (b₂, f)) else 0 := fun c₂ => by
      by_cases hc : c₂ = b₂
      · subst hc; simp
      · simp [hc]
    simp_rw [h3]; simp
  rw [htf 0 M_mix, htf 1 M_mix]
  dsimp only [M_mix, QuantumChannel.applyMat, flaggedMixChannel]
  rw [Fin.sum_univ_add]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h0_left : ∀ a : Fin N₀.numKraus,
      (∑ x, (∑ y, (if h : (Fin.castAdd N₁.numKraus a).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 0 then
            ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.castAdd N₁.numKraus a).1, h⟩ (finProdFinEquiv.symm r).1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 1 then
            ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.castAdd N₁.numKraus a).1 - N₀.numKraus, by omega⟩ (finProdFinEquiv.symm r).1 c else 0)
          (finProdFinEquiv (b₁, 0)) y * Y y x) *
        star ((if h : (Fin.castAdd N₁.numKraus a).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 0 then
            ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.castAdd N₁.numKraus a).1, h⟩ (finProdFinEquiv.symm r).1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 1 then
            ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.castAdd N₁.numKraus a).1 - N₀.numKraus, by omega⟩ (finProdFinEquiv.symm r).1 c else 0)
          (finProdFinEquiv (b₂, 0)) x)) =
      ((1 - w : ℝ) : ℂ) * ∑ x, (∑ y, N₀.kraus a b₁ y * Y y x) * star (N₀.kraus a b₂ x) := fun a => by
    simp only [Fin.val_castAdd, a.2, ↓reduceDIte, Matrix.of_apply, Equiv.symm_apply_apply,
      ↓reduceIte, Fin.eta, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← h1w]; simp; ring
  have h0_right : ∀ b : Fin N₁.numKraus,
      (∑ x, (∑ y, (if h : (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 0 then
            ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.natAdd N₀.numKraus b).1, h⟩ (finProdFinEquiv.symm r).1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 1 then
            ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.natAdd N₀.numKraus b).1 - N₀.numKraus, by omega⟩ (finProdFinEquiv.symm r).1 c else 0)
          (finProdFinEquiv (b₁, 0)) y * Y y x) *
        star ((if h : (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 0 then
            ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.natAdd N₀.numKraus b).1, h⟩ (finProdFinEquiv.symm r).1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 1 then
            ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.natAdd N₀.numKraus b).1 - N₀.numKraus, by omega⟩ (finProdFinEquiv.symm r).1 c else 0)
          (finProdFinEquiv (b₂, 0)) x)) = 0 := fun b => by
    have hnot : ¬ (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus := by simp
    simp only [hnot, ↓reduceDIte, Matrix.of_apply, Equiv.symm_apply_apply,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  have h1_left : ∀ a : Fin N₀.numKraus,
      (∑ x, (∑ y, (if h : (Fin.castAdd N₁.numKraus a).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 0 then
            ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.castAdd N₁.numKraus a).1, h⟩ (finProdFinEquiv.symm r).1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 1 then
            ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.castAdd N₁.numKraus a).1 - N₀.numKraus, by omega⟩ (finProdFinEquiv.symm r).1 c else 0)
          (finProdFinEquiv (b₁, 1)) y * Y y x) *
        star ((if h : (Fin.castAdd N₁.numKraus a).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 0 then
            ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.castAdd N₁.numKraus a).1, h⟩ (finProdFinEquiv.symm r).1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 1 then
            ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.castAdd N₁.numKraus a).1 - N₀.numKraus, by omega⟩ (finProdFinEquiv.symm r).1 c else 0)
          (finProdFinEquiv (b₂, 1)) x)) = 0 := fun a => by
    simp only [Fin.val_castAdd, a.2, ↓reduceDIte, Matrix.of_apply, Equiv.symm_apply_apply,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  have h1_right : ∀ b : Fin N₁.numKraus,
      (∑ x, (∑ y, (if h : (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 0 then
            ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.natAdd N₀.numKraus b).1, h⟩ (finProdFinEquiv.symm r).1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 1 then
            ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.natAdd N₀.numKraus b).1 - N₀.numKraus, by omega⟩ (finProdFinEquiv.symm r).1 c else 0)
          (finProdFinEquiv (b₁, 1)) y * Y y x) *
        star ((if h : (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus then
          Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 0 then
            ((Real.sqrt (1 - w) : ℝ) : ℂ) * N₀.kraus ⟨(Fin.natAdd N₀.numKraus b).1, h⟩ (finProdFinEquiv.symm r).1 c else 0
        else Matrix.of fun (r : Fin (2 * 2)) (c : Fin 2) => if (finProdFinEquiv.symm r).2 = 1 then
            ((Real.sqrt w : ℝ) : ℂ) * N₁.kraus ⟨(Fin.natAdd N₀.numKraus b).1 - N₀.numKraus, by omega⟩ (finProdFinEquiv.symm r).1 c else 0)
          (finProdFinEquiv (b₂, 1)) x)) =
      (w : ℂ) * ∑ x, (∑ y, N₁.kraus b b₁ y * Y y x) * star (N₁.kraus b b₂ x) := fun b => by
    have hnot : ¬ (Fin.natAdd N₀.numKraus b).1 < N₀.numKraus := by simp
    simp only [hnot, ↓reduceDIte, Matrix.of_apply, Equiv.symm_apply_apply,
      ↓reduceIte, Fin.val_natAdd, Nat.add_sub_cancel_left, Fin.eta, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← hw']; simp; ring
  simp_rw [h0_left, h0_right, h1_left, h1_right, Finset.sum_const_zero, add_zero, zero_add,
    ← Finset.mul_sum]

/-! ### 3. Branch Weight, Branch Joint State `τ_s`, and Flagged Coherent Information -/

/-- Bernoulli branch weight `p_s = ∏_i (if s i then w else 1 - w)`. -/
def branchWeight (w : ℝ) {n : ℕ} (s : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if s i then w else 1 - w

theorem branchWeight_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {n : ℕ} (s : Fin n → Bool) :
    0 ≤ branchWeight w s :=
  Finset.prod_nonneg fun i _ => by cases s i <;> simp <;> linarith

theorem branchWeight_pos {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) {n : ℕ} (s : Fin n → Bool) :
    0 < branchWeight w s :=
  Finset.prod_pos fun i _ => by cases s i <;> simp <;> linarith

theorem sum_branchWeight (w : ℝ) (n : ℕ) : ∑ s : Fin n → Bool, branchWeight w s = 1 := by
  unfold branchWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then w else 1 - w)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

/-- Branch Kraus family for `N_{s_1} ⊗ ⋯ ⊗ N_{s_n}` where both `N₀, N₁` have 4 Kraus operators. -/
def branchKraus (N₀ N₁ : QuantumChannel 2 2) (h0 : N₀.numKraus = 4) (h1 : N₁.numKraus = 4)
    (n : ℕ) (s : Fin n → Bool) (k : Fin n → Fin 4) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  kronPowerMat n fun i =>
    if s i then N₁.kraus (finCongr h1.symm (k i)) else N₀.kraus (finCongr h0.symm (k i))

theorem branchKraus_complete (N₀ N₁ : QuantumChannel 2 2) (h0 : N₀.numKraus = 4) (h1 : N₁.numKraus = 4)
    (n : ℕ) (s : Fin n → Bool) :
    ∑ k : Fin n → Fin 4, (branchKraus N₀ N₁ h0 h1 n s k)ᴴ * branchKraus N₀ N₁ h0 h1 n s k = 1 := by
  unfold branchKraus
  simp_rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
  have hfact : ∀ (f : Fin n → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
      ∑ k : Fin n → Fin 4, kronPowerMat n (fun i => f i (k i)) =
        kronPowerMat n (fun i => ∑ a : Fin 4, f i a) := by
    intro f
    ext r c
    rw [Matrix.sum_apply, ← (bigEndianEquiv 2 n).apply_symm_apply r,
      ← (bigEndianEquiv 2 n).apply_symm_apply c, kronPowerMat_bigEndian]
    simp_rw [kronPowerMat_bigEndian, Matrix.sum_apply]
    exact (Fintype.prod_sum (fun i a => f i a ((bigEndianEquiv 2 n).symm r i) ((bigEndianEquiv 2 n).symm c i))).symm
  rw [hfact (fun i a =>
    (if s i then N₁.kraus (finCongr h1.symm a) else N₀.kraus (finCongr h0.symm a))ᴴ *
    (if s i then N₁.kraus (finCongr h1.symm a) else N₀.kraus (finCongr h0.symm a)))]
  have hsite : ∀ i : Fin n,
      (∑ a : Fin 4,
        (if s i then N₁.kraus (finCongr h1.symm a) else N₀.kraus (finCongr h0.symm a))ᴴ *
        (if s i then N₁.kraus (finCongr h1.symm a) else N₀.kraus (finCongr h0.symm a))) = 1 := by
    intro i
    cases s i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := (finCongr h0.symm).sum_comp (fun a => (N₀.kraus a)ᴴ * N₀.kraus a)
      simpa using this.trans N₀.tracePreserving
    · simp only [↓reduceIte]
      have := (finCongr h1.symm).sum_comp (fun a => (N₁.kraus a)ᴴ * N₁.kraus a)
      simpa using this.trans N₁.tracePreserving
  simp_rw [hsite]
  exact kronPowerMat_one n

/-- Branch joint state `τ_s = (id_R ⊗ N_{s_1} ⊗ ⋯ ⊗ N_{s_n})(|X⟩⟨X|)`. -/
def tauBranch (N₀ N₁ : QuantumChannel 2 2) (h0 : N₀.numKraus = 4) (h1 : N₁.numKraus = 4)
    (n : ℕ) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : Fin n → Bool) :
    Matrix (Fin (2 ^ n * 2 ^ n)) (Fin (2 ^ n * 2 ^ n)) ℂ :=
  jointState (branchKraus N₀ N₁ h0 h1 n s) X

theorem tauBranch_posSemidef (N₀ N₁ : QuantumChannel 2 2) (h0 : N₀.numKraus = 4) (h1 : N₁.numKraus = 4)
    (n : ℕ) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : Fin n → Bool) :
    (tauBranch N₀ N₁ h0 h1 n X s).PosSemidef :=
  jointState_posSemidef _ _

theorem tauBranch_trace (N₀ N₁ : QuantumChannel 2 2) (h0 : N₀.numKraus = 4) (h1 : N₁.numKraus = 4)
    (n : ℕ) {ρ : DensityMatrix (2 ^ n)} {X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hX : ρ.mat = X * Xᴴ) (s : Fin n → Bool) :
    (tauBranch N₀ N₁ h0 h1 n X s).trace = 1 := by
  rw [tauBranch, jointState_trace _ _ (branchKraus_complete N₀ N₁ h0 h1 n s), ← hX, ρ.trace_one]

/-- Bit-flip unitary `U_s = ⨂_i (if s i then X else I)` on `n` qubits. -/
def bitflipUnitary (n : ℕ) (s : Fin n → Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  kronPowerMat n fun i => if s i then pauliX else 1

theorem bitflipUnitary_self_mul (n : ℕ) (s : Fin n → Bool) :
    bitflipUnitary n s * bitflipUnitary n s = 1 := by
  unfold bitflipUnitary
  rw [kronPowerMat_mul]
  have h : (fun i => (if s i then pauliX else 1) * (if s i then pauliX else 1)) =
      fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext i; cases s i
    · simp
    · simp only [↓reduceIte]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, kronPowerMat_one]

theorem bitflipUnitary_conjTranspose (n : ℕ) (s : Fin n → Bool) :
    (bitflipUnitary n s)ᴴ = bitflipUnitary n s := by
  unfold bitflipUnitary
  rw [kronPowerMat_conjTranspose]
  congr 1; funext i; cases s i
  · simp
  · simp only [↓reduceIte]; ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX]

private theorem vecR_mul_left {d : ℕ} (U M : Matrix (Fin d) (Fin d) ℂ) :
    QubitUnboundedHorizon.vecR (U * M) =
      (kronMat (1 : Matrix (Fin d) (Fin d) ℂ) U).mulVec (QubitUnboundedHorizon.vecR M) := by
  ext idx
  obtain ⟨⟨r, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp only [QubitUnboundedHorizon.vecR, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Matrix.mul_apply

private theorem vecMulVec_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    Matrix.vecMulVec (A.mulVec v) (star (A.mulVec v)) = A * Matrix.vecMulVec v (star v) * Aᴴ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_sum, star_mul']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- For `N₀ = 𝒜_{g,p}` and `N₁ = 𝒜_{g,1-p}`, each branch `s` has coherent information equal to
`coherentInfoN N₀ n (U_s ρ U_sᴴ)`. -/
theorem branch_coherentInfo_eq_bitflip {g p : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (ρ : DensityMatrix (2 ^ n))
    {X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hX : ρ.mat = X * Xᴴ) (s : Fin n → Bool) :
    let N₀ := gadcChannel g p hg0 hg1 hp0 hp1
    let N₁ := gadcChannel g (1 - p) hg0 hg1 (by linarith) (by linarith)
    let U := bitflipUnitary n s
    let ρs : DensityMatrix (2 ^ n) :=
      ⟨U * ρ.mat * Uᴴ, ρ.posSemidef.mul_mul_conjTranspose_same U, by
        rw [Matrix.trace_mul_cycle, bitflipUnitary_conjTranspose, bitflipUnitary_self_mul,
          Matrix.one_mul, ρ.trace_one]⟩
    matEntropy (partialTraceA (tauBranch N₀ N₁ rfl rfl n X s)) -
      matEntropy (tauBranch N₀ N₁ rfl rfl n X s) = coherentInfoN N₀ n ρs := by
  intro N₀ N₁ U ρs
  have hXs : ρs.mat = (U * X) * (U * X)ᴴ := by
    dsimp only [ρs]; rw [hX, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [coherentInfoN_eq_famInfo N₀ n ρs (U * X) hXs]
  unfold famInfo
  -- Show `tauBranch N₀ N₁ rfl rfl n X s = (I_R ⊗ U) * jointState (krausN N₀ n) (U * X) * (I_R ⊗ U)ᴴ`!
  -- Because `N₁.applyMat Y = X * N₀.applyMat (X * Y * X) * X`, and `jointState` depends only on `applyMat`!
  -- Actually, even more directly: for `gadc`, `U * K_k * U` is a permutation of `N₀.kraus`!
  -- Check: `X E_0 X = √(1-p) diag(√η, 1) = (√(1-p)/√p) E_2` ... wait: `E_0(g, 1-p) = √p diag(1, √η) = X E_2(g, p) X`!
  -- `E_1(g, 1-p) = √(gp)|0⟩⟨1| = X E_3(g, p) X`!
  -- `E_2(g, 1-p) = √(1-p) diag(√η, 1) = X E_0(g, p) X`!
  -- `E_3(g, 1-p) = √(g(1-p))|1⟩⟨0| = X E_1(g, p) X`!
  -- OH!! `N₁.kraus a = X * N₀.kraus (swap2 a) * X` WHERE `swap2 : Fin 4 ≃ Fin 4` swaps `0↔2, 1↔3`!!
  let swap2 : Fin 4 ≃ Fin 4 :=
    { toFun := fun a => ⟨(a.1 + 2) % 4, Nat.mod_lt _ (by norm_num)⟩
      invFun := fun a => ⟨(a.1 + 2) % 4, Nat.mod_lt _ (by norm_num)⟩
      left_inv := fun a => by fin_cases a <;> decide
      right_inv := fun a => by fin_cases a <;> decide }
  have hkraus_swap : ∀ a : Fin 4, N₁.kraus a = pauliX * N₀.kraus (swap2 a) * pauliX := by
    intro a
    have h1p : 1 - (1 - p) = p := by ring
    fin_cases a <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [N₀, N₁, gadcChannel, gadcKraus, gadcE0, gadcE1, gadcE2, gadcE3, pauliX, swap2,
          Matrix.mul_apply, Fin.sum_univ_two, h1p])
  let σ : (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
    Equiv.piCongrRight fun i => if s i then swap2 else Equiv.refl (Fin 4)
  have hbk_eq : ∀ k : Fin n → Fin 4,
      branchKraus N₀ N₁ rfl rfl n s k = U * krausN N₀ n (σ k) * U := by
    intro k
    unfold branchKraus krausN U bitflipUnitary
    rw [kronPowerMat_mul, kronPowerMat_mul]
    congr 1; funext i
    cases hs : s i
    · dsimp only [σ]
      rw [Equiv.piCongrRight_apply, Pi.map_apply, hs]
      simp only [Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply, Matrix.one_mul, Matrix.mul_one]
      rfl
    · dsimp only [σ]
      rw [Equiv.piCongrRight_apply, Pi.map_apply, hs]
      simp only [↓reduceIte, Equiv.refl_apply]
      exact hkraus_swap (k i)
  have htau_eq : tauBranch N₀ N₁ rfl rfl n X s =
      kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) U *
        jointState (krausN N₀ n) (U * X) *
        (kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) U)ᴴ := by
    have hreidx : jointState (krausN N₀ n) (U * X) =
        jointState (fun k => krausN N₀ n (σ k)) (U * X) :=
      (QubitUnboundedHorizon.jointState_comp (krausN N₀ n) (U * X) σ).symm
    rw [hreidx]
    unfold tauBranch jointState
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbk_eq k]
    rw [Matrix.mul_assoc U (krausN N₀ n (σ k)) U, Matrix.mul_assoc U,
      Matrix.mul_assoc (krausN N₀ n (σ k)) U X,
      vecR_mul_left U (krausN N₀ n (σ k) * (U * X))]
    exact vecMulVec_mulVec (kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) U)
      (QubitUnboundedHorizon.vecR (krausN N₀ n (σ k) * (U * X)))
  have hIU_l : (kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) U)ᴴ *
      kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) U = 1 := by
    rw [kronMat_conjTranspose, kronMat_mul, Matrix.conjTranspose_one, Matrix.one_mul,
      bitflipUnitary_conjTranspose, bitflipUnitary_self_mul, kronMat_one]
  have hU_l : Uᴴ * U = 1 := by rw [bitflipUnitary_conjTranspose, bitflipUnitary_self_mul]
  have hmarg : partialTraceA (tauBranch N₀ N₁ rfl rfl n X s) =
      U * partialTraceA (jointState (krausN N₀ n) (U * X)) * Uᴴ := by
    unfold tauBranch
    rw [partialTraceA_jointState, partialTraceA_jointState, Matrix.mul_sum, Matrix.sum_mul]
    change _ = ∑ a : Fin n → Fin 4, U * (krausN N₀ n a * (U * X * (U * X)ᴴ) * (krausN N₀ n a)ᴴ) * Uᴴ
    conv_rhs => rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbk_eq k, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      bitflipUnitary_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hmarg, htau_eq,
    matEntropy_unitary_conj U hU_l (partialTraceA (jointState (krausN N₀ n) (U * X))),
    matEntropy_unitary_conj (kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) U) hIU_l
      (jointState (krausN N₀ n) (U * X))]

/-! ### 4. Flagged Coherent Information Formula and Weak Ordering -/

/-- The coherent information of the flagged mixture channel equals the weighted average of
branch coherent informations:
`coherentInfoN (flaggedMixChannel N₀ N₁ w) n ρ = ∑ s, p_s * (S(Tr_R τ_s) - S(τ_s))`. -/
theorem flaggedMix_coherentInfoN_eq {g p q : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1 / 2) (n : ℕ) (ρ : DensityMatrix (2 ^ n))
    {X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hX : ρ.mat = X * Xᴴ) :
    let w := (q - p) / (1 - 2 * p)
    let hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    let hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let N₀ := gadcChannel g p hg0 hg1 hp0 (by linarith)
    let N₁ := gadcChannel g (1 - p) hg0 hg1 (by linarith) (by linarith)
    coherentInfoN (flaggedMixChannel N₀ N₁ w hw0 hw1) n ρ =
      ∑ s : Fin n → Bool, branchWeight w s *
        (matEntropy (partialTraceA (tauBranch N₀ N₁ rfl rfl n X s)) -
         matEntropy (tauBranch N₀ N₁ rfl rfl n X s)) := by
  intro w hw0 hw1 N₀ N₁
  rw [coherentInfoN_eq_famInfo (flaggedMixChannel N₀ N₁ w hw0 hw1) n ρ X hX]
  unfold famInfo
  -- Reindex `(2 * 2)^n` into `(Fin (2^n)) × (Fin (2^n))` = `(flag string s, qubit output b)`!
  -- Specifically, `eOut : Fin ((2 * 2) ^ n) ≃ Fin (2 ^ n * 2 ^ n)` separates `B^n` and `F^n`:
  let eBF : Fin ((2 * 2) ^ n) ≃ Fin (2 ^ n) × Fin (2 ^ n) :=
    (bigEndianEquiv (2 * 2) n).symm.trans
      ((Equiv.piCongrRight fun _ => finProdFinEquiv.symm).trans
        ((Equiv.arrowProdEquivProdArrow _ _ _).trans
          (Equiv.prodCongr (bigEndianEquiv 2 n) (bigEndianEquiv 2 n))))
  let eBool1 : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then (1 : Fin 2) else 0
      invFun := fun i => i = 1
      left_inv := fun b => by cases b <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  let eBool : (Fin n → Bool) ≃ Fin (2 ^ n) :=
    (Equiv.piCongrRight fun _ => eBool1).trans (bigEndianEquiv 2 n)
  -- Reindex `R × (B × F)` to `F × (R × B)` via `eRBF : Fin (2^n * (2*2)^n) ≃ Fin (2^n * (2^n * 2^n))`
  let eRBF : Fin (2 ^ n * (2 ^ n * 2 ^ n)) ≃ Fin (2 ^ n * (2 * 2) ^ n) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans
            ((Equiv.prodAssoc _ _ _).trans
              ((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodComm _ _).trans eBF.symm)).trans
                finProdFinEquiv)))))
  -- Reindex `B × F` to `F × B` via `eFB : Fin (2^n * 2^n) ≃ Fin ((2*2)^n)`
  let eFB : Fin (2 ^ n * 2 ^ n) ≃ Fin ((2 * 2) ^ n) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans eBF.symm)
  -- Key structural identity:
  -- `(jointState (krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n) X).submatrix eRBF eRBF`
  -- `= blockDiag (fun j => (branchWeight w (eBool.symm j) : ℂ) • tauBranch N₀ N₁ rfl rfl n X (eBool.symm j))`
  have hblock_joint :
      (jointState (krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n) X).submatrix eRBF eRBF =
      blockDiag fun j : Fin (2 ^ n) =>
        (branchWeight w (eBool.symm j) : ℂ) • tauBranch N₀ N₁ rfl rfl n X (eBool.symm j) := by
    ext i₁ i₂
    obtain ⟨⟨f₁, rb₁⟩, rfl⟩ := finProdFinEquiv.surjective i₁
    obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective rb₁
    obtain ⟨⟨f₂, rb₂⟩, rfl⟩ := finProdFinEquiv.surjective i₂
    obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective rb₂
    simp only [Matrix.submatrix_apply, blockDiag, Matrix.of_apply, Equiv.symm_apply_apply]
    -- Split the Kraus sum over `Fin n → Fin (4 + 4)` into `(s : Fin n → Bool) × (k : Fin n → Fin 4)`!
    let eKraus1 : Fin (4 + 4) ≃ Bool × Fin 4 :=
      { toFun := fun idx =>
          if h : idx.1 < 4 then (false, ⟨idx.1, h⟩) else (true, ⟨idx.1 - 4, by omega⟩)
        invFun := fun p => if p.1 then ⟨4 + p.2.1, by omega⟩ else ⟨p.2.1, by omega⟩
        left_inv := fun idx => by
          ext; by_cases h : idx.1 < 4
          · simp [h]
          · simp only [h, ↓reduceDIte, ↓reduceIte]; omega
        right_inv := fun p => by
          rcases p with ⟨b, a⟩
          cases b
          · simp [a.2]
          · have hnot : ¬ (4 + a.1 < 4) := by omega
            simp only [↓reduceIte, hnot, ↓reduceDIte, Prod.mk.injEq, true_and]
            ext; simp }
    let eKraus : (Fin n → Fin (N₀.numKraus + N₁.numKraus)) ≃ (Fin n → Bool) × (Fin n → Fin 4) :=
      (Equiv.piCongrRight fun _ => eKraus1).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    have heKraus_fst : ∀ idx i, (eKraus idx).1 i = (eKraus1 (idx i)).1 := fun _ _ => rfl
    have heKraus_snd : ∀ idx i, (eKraus idx).2 i = (eKraus1 (idx i)).2 := fun _ _ => rfl
    unfold jointState
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      QubitUnboundedHorizon.vecR]
    -- Rewrite the index `eRBF (finProdFinEquiv (f, finProdFinEquiv (r, b)))`
    have heRBF_eq : ∀ f r b : Fin (2 ^ n),
        finProdFinEquiv.symm (eRBF (finProdFinEquiv (f, finProdFinEquiv (r, b)))) =
        (r, eBF.symm (b, f)) := fun f r b => by
      simp [eRBF]
    rw [heRBF_eq f₁ r₁ b₁, heRBF_eq f₂ r₂ b₂]
    -- Evaluate `krausN (flaggedMixChannel ...) n idx (eBF.symm (b, f)) a`!
    have hK_eval : ∀ (idx : Fin n → Fin (N₀.numKraus + N₁.numKraus)) (b f a : Fin (2 ^ n)),
        krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n idx (eBF.symm (b, f)) a =
        if eBool (eKraus idx).1 = f then
          (∏ i : Fin n, ((Real.sqrt (if (eKraus idx).1 i then w else 1 - w) : ℝ) : ℂ)) *
            branchKraus N₀ N₁ rfl rfl n (eKraus idx).1 (eKraus idx).2 b a
        else 0 := by
      intro idx b f a
      unfold krausN branchKraus
      have hbf : eBF.symm (b, f) = bigEndianEquiv (2 * 2) n (fun i =>
          finProdFinEquiv ((bigEndianEquiv 2 n).symm b i, (bigEndianEquiv 2 n).symm f i)) := by
        apply eBF.injective
        simp [eBF]
      rw [hbf, ← (bigEndianEquiv 2 n).apply_symm_apply a, kronPowerMat_bigEndian]
      rw [← (bigEndianEquiv 2 n).apply_symm_apply b, kronPowerMat_bigEndian]
      by_cases hf : eBool (eKraus idx).1 = f
      · rw [if_pos hf, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hfi : (bigEndianEquiv 2 n).symm f i = if (eKraus idx).1 i then 1 else 0 := by
          rw [← hf]; simp [eBool, eBool1]
        dsimp only [flaggedMixChannel]
        by_cases hlt : (idx i).1 < 4
        · have hlt' : (idx i).1 < N₀.numKraus := hlt
          have hbi : (eKraus idx).1 i = false := by rw [heKraus_fst]; simp [eKraus1, hlt]
          have hki : (eKraus idx).2 i = ⟨(idx i).1, hlt⟩ := by rw [heKraus_snd]; simp [eKraus1, hlt]
          rw [hbi] at hfi
          simp [hlt', hbi, hki, hfi]
        · have hlt' : ¬ (idx i).1 < N₀.numKraus := hlt
          have hlt8 : (idx i).1 < 4 + 4 := (idx i).2
          have hbi : (eKraus idx).1 i = true := by rw [heKraus_fst]; simp [eKraus1, hlt]
          have hki : (eKraus idx).2 i = ⟨(idx i).1 - 4, by omega⟩ := by rw [heKraus_snd]; simp [eKraus1, hlt]
          rw [hbi] at hfi
          simp [hlt', hbi, hki, hfi]; left; rfl
      · rw [if_neg hf]
        -- Since `eBool (eKraus idx).1 ≠ f`, some coordinate `i` disagrees, making that factor 0!
        have hex : ∃ i : Fin n, (bigEndianEquiv 2 n).symm f i ≠ if (eKraus idx).1 i then 1 else 0 := by
          by_contra hall; push Not at hall
          apply hf
          apply (bigEndianEquiv 2 n).symm.injective
          funext i; rw [hall i]; simp [eBool, eBool1]
        obtain ⟨i₀, hi₀⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        dsimp only [flaggedMixChannel]
        by_cases hlt : (idx i₀).1 < 4
        · have hlt' : (idx i₀).1 < N₀.numKraus := hlt
          have hbi : (eKraus idx).1 i₀ = false := by rw [heKraus_fst]; simp [eKraus1, hlt]
          rw [hbi] at hi₀; simp only [Bool.false_eq_true, ↓reduceIte] at hi₀; simp [hlt', hi₀]
        · have hlt' : ¬ (idx i₀).1 < N₀.numKraus := hlt
          have hbi : (eKraus idx).1 i₀ = true := by rw [heKraus_fst]; simp [eKraus1, hlt]
          rw [hbi] at hi₀; simp only [↓reduceIte] at hi₀; simp [hlt', hi₀]
    change (∑ c : Fin n → Fin (N₀.numKraus + N₁.numKraus),
        (krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n c * X) (eBF.symm (b₁, f₁)) r₁ *
        star ((krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n c * X) (eBF.symm (b₂, f₂)) r₂)) = _
    rw [← eKraus.symm.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ s : Fin n → Bool,
        (∑ k : Fin n → Fin 4,
          (krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n (eKraus.symm (s, k)) * X) (eBF.symm (b₁, f₁)) r₁ *
          star ((krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n (eKraus.symm (s, k)) * X) (eBF.symm (b₂, f₂)) r₂)) =
        if eBool s = f₁ ∧ eBool s = f₂ then
          (branchWeight w s : ℂ) *
            tauBranch N₀ N₁ rfl rfl n X s (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂))
        else 0 := by
      intro s
      have hsqrt_sq : (∏ i : Fin n, ((Real.sqrt (if s i then w else 1 - w) : ℝ) : ℂ)) *
          star (∏ i : Fin n, ((Real.sqrt (if s i then w else 1 - w) : ℝ) : ℂ)) =
          (branchWeight w s : ℂ) := by
        unfold branchWeight
        rw [star_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_ofReal]
        cases s i
        · exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ 1 - w)
        · exact_mod_cast Real.mul_self_sqrt hw0
      by_cases hfs : eBool s = f₁ ∧ eBool s = f₂
      · rcases hfs with ⟨hf1, hf2⟩
        rw [if_pos ⟨hf1, hf2⟩]
        unfold tauBranch jointState
        simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          QubitUnboundedHorizon.vecR, Equiv.symm_apply_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mul_apply, hK_eval, Equiv.apply_symm_apply, if_pos hf1, if_pos hf2,
          mul_assoc, ← Finset.mul_sum, star_mul']
        rw [← hsqrt_sq]; ring
      · rw [if_neg hfs]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [Matrix.mul_apply, hK_eval, Equiv.apply_symm_apply]
        by_cases hf1 : eBool s = f₁
        · have hf2 : eBool s ≠ f₂ := fun h => hfs ⟨hf1, h⟩
          simp only [if_pos hf1, if_neg hf2, zero_mul, Finset.sum_const_zero, star_zero, mul_zero]
        · simp only [if_neg hf1, zero_mul, Finset.sum_const_zero, zero_mul]
    simp_rw [hterm]
    by_cases hf : f₁ = f₂
    · subst hf
      simp only [↓reduceIte, and_self, Matrix.smul_apply, smul_eq_mul]
      rw [← eBool.symm.sum_comp]
      simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hf, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : eBool s = f₁
      · subst h1; simp [hf]
      · simp [h1]
  have hblock_marg :
      (partialTraceA (jointState (krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n) X)).submatrix eFB eFB =
      blockDiag fun j : Fin (2 ^ n) =>
        (branchWeight w (eBool.symm j) : ℂ) • partialTraceA (tauBranch N₀ N₁ rfl rfl n X (eBool.symm j)) := by
    ext i₁ i₂
    obtain ⟨⟨f₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i₁
    obtain ⟨⟨f₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective i₂
    simp only [Matrix.submatrix_apply, partialTraceA, Matrix.of_apply, blockDiag,
      Equiv.symm_apply_apply]
    have hidx : ∀ (r : Fin (2 ^ n)) (f b : Fin (2 ^ n)),
        (⟨r.1 * (2 * 2) ^ n + (eFB (finProdFinEquiv (f, b))).1, by
          calc r.1 * (2 * 2) ^ n + (eFB (finProdFinEquiv (f, b))).1
              < r.1 * (2 * 2) ^ n + (2 * 2) ^ n := Nat.add_lt_add_left (eFB _).2 _
            _ = (r.1 + 1) * (2 * 2) ^ n := by ring
            _ ≤ 2 ^ n * (2 * 2) ^ n := Nat.mul_le_mul_right _ r.2⟩ : Fin (2 ^ n * (2 * 2) ^ n)) =
        eRBF (finProdFinEquiv (f, finProdFinEquiv (r, b))) := fun r f b => by
      ext; simp [eRBF, eFB, finProdFinEquiv_apply_val]; ring
    have hsum_eq : ∀ r : Fin (2 ^ n),
        jointState (krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n) X
          (eRBF (finProdFinEquiv (f₁, finProdFinEquiv (r, b₁))))
          (eRBF (finProdFinEquiv (f₂, finProdFinEquiv (r, b₂)))) =
        if f₁ = f₂ then
          (branchWeight w (eBool.symm f₁) : ℂ) *
            tauBranch N₀ N₁ rfl rfl n X (eBool.symm f₁) (finProdFinEquiv (r, b₁)) (finProdFinEquiv (r, b₂))
        else 0 := fun r => by
      have h := congrFun (congrFun hblock_joint (finProdFinEquiv (f₁, finProdFinEquiv (r, b₁))))
        (finProdFinEquiv (f₂, finProdFinEquiv (r, b₂)))
      simpa only [Matrix.submatrix_apply, blockDiag, Matrix.of_apply, Equiv.symm_apply_apply,
        Matrix.smul_apply, smul_eq_mul] using h
    have hgoal_rw :
        (∑ r : Fin (2 ^ n),
          jointState (krausN (flaggedMixChannel N₀ N₁ w hw0 hw1) n) X
            ⟨r.1 * (2 * 2) ^ n + (eFB (finProdFinEquiv (f₁, b₁))).1, by
              calc r.1 * (2 * 2) ^ n + (eFB (finProdFinEquiv (f₁, b₁))).1
                  < r.1 * (2 * 2) ^ n + (2 * 2) ^ n := Nat.add_lt_add_left (eFB _).2 _
                _ = (r.1 + 1) * (2 * 2) ^ n := by ring
                _ ≤ 2 ^ n * (2 * 2) ^ n := Nat.mul_le_mul_right _ r.2⟩
            ⟨r.1 * (2 * 2) ^ n + (eFB (finProdFinEquiv (f₂, b₂))).1, by
              calc r.1 * (2 * 2) ^ n + (eFB (finProdFinEquiv (f₂, b₂))).1
                  < r.1 * (2 * 2) ^ n + (2 * 2) ^ n := Nat.add_lt_add_left (eFB _).2 _
                _ = (r.1 + 1) * (2 * 2) ^ n := by ring
                _ ≤ 2 ^ n * (2 * 2) ^ n := Nat.mul_le_mul_right _ r.2⟩) =
        ∑ r : Fin (2 ^ n),
          if f₁ = f₂ then
            (branchWeight w (eBool.symm f₁) : ℂ) *
              tauBranch N₀ N₁ rfl rfl n X (eBool.symm f₁) (finProdFinEquiv (r, b₁)) (finProdFinEquiv (r, b₂))
          else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hidx r f₁ b₁, hidx r f₂ b₂, hsum_eq r]
    rw [hgoal_rw]
    by_cases hf : f₁ = f₂
    · subst hf
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, partialTraceA, Matrix.of_apply,
        ← Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      congr 1 <;> (ext; simp [finProdFinEquiv_apply_val]; ring)
    · simp [hf]
  have hmat_sub : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (e : Fin d₁ ≃ Fin d₂) (M : Matrix (Fin d₂) (Fin d₂) ℂ),
      matEntropy (M.submatrix e e) = matEntropy M := fun h e M => by
    subst h; exact matEntropy_submatrix_equiv e M
  have hd_fb : 2 ^ n * 2 ^ n = (2 * 2) ^ n := by rw [mul_pow]
  have hd_rbf : 2 ^ n * (2 ^ n * 2 ^ n) = 2 ^ n * (2 * 2) ^ n := by rw [hd_fb]
  rw [← hmat_sub hd_fb eFB, ← hmat_sub hd_rbf eRBF, hblock_marg, hblock_joint]
  rw [matEntropy_blockDiag_weighted
        (fun j => branchWeight w (eBool.symm j))
        (fun j => partialTraceA (tauBranch N₀ N₁ rfl rfl n X (eBool.symm j)))
        (fun j => branchWeight_nonneg hw0 hw1 _)
        (fun j => partialTraceA_posSemidef (tauBranch_posSemidef _ _ _ _ _ _ _))
        (fun j => by
          rw [partialTraceA_trace]
          exact tauBranch_trace N₀ N₁ rfl rfl n hX (eBool.symm j)),
      matEntropy_blockDiag_weighted
        (fun j => branchWeight w (eBool.symm j))
        (fun j => tauBranch N₀ N₁ rfl rfl n X (eBool.symm j))
        (fun j => branchWeight_nonneg hw0 hw1 _)
        (fun j => tauBranch_posSemidef _ _ _ _ _ _ _)
        (fun j => tauBranch_trace N₀ N₁ rfl rfl n hX (eBool.symm j))]
  rw [← eBool.symm.sum_comp]
  have hdiff : ∀ (a b c : ℝ), (a + b) - (a + c) = b - c := fun _ _ _ => by ring
  rw [hdiff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 1, Weak Ordering:** for `0 < p < q ≤ 1/2`, `0 ≤ g ≤ 1`, and `n ≥ 1`,
`Q_n(g, q) ≤ Q_n(g, p)`, `Q(g, q) ≤ Q(g, p)`, `γ_n(q) ≤ γ_n(p)`, and `γ*(q) ≤ γ*(p)`. -/
theorem Qn_antitone_p {n : ℕ} (hn : 0 < n) {g p q : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2) :
    Qn n g q ≤ Qn n g p := by
  let w := (q - p) / (1 - 2 * p)
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let N₀ := gadcChannel g p hg0 hg1 hp0.le (by linarith)
  let N₁ := gadcChannel g (1 - p) hg0 hg1 (by linarith) (by linarith)
  let Nq := gadcChannel g q hg0 hg1 (by linarith) (by linarith)
  have hcomp_eq : ∀ Y, (channelComp traceFlag (flaggedMixChannel N₀ N₁ w hw0 hw1)).applyMat Y =
      Nq.applyMat Y := fun Y => by
    rw [traceFlag_comp_flaggedMix, ← gadc_convex_mix g p q hg0 hg1 hp0.le hpq hq1 Y]
  rw [Qn_eq_coherentInfoRegN hg0 hg1 (by linarith) (by linarith),
      Qn_eq_coherentInfoRegN hg0 hg1 hp0.le (by linarith)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine mul_le_mul_of_nonneg_left ?_ hlog2.le
  unfold coherentInfoRegN
  refine csSup_le ⟨_, maxMixedState (2 ^ n) (by positivity), rfl⟩ ?_
  rintro r ⟨ρ, rfl⟩
  obtain ⟨X, hX⟩ := exists_mul_conjTranspose ρ.posSemidef
  have hdpi : coherentInfoN Nq n ρ ≤ coherentInfoN (flaggedMixChannel N₀ N₁ w hw0 hw1) n ρ := by
    rw [← coherentInfoN_eq_of_applyMat_eq hcomp_eq]
    exact coherentInfoN_comp_le traceFlag (flaggedMixChannel N₀ N₁ w hw0 hw1) n ρ
  rw [flaggedMix_coherentInfoN_eq hg0 hg1 hp0.le hpq hq1 n ρ hX] at hdpi
  have hbranch : ∀ s : Fin n → Bool,
      matEntropy (partialTraceA (tauBranch N₀ N₁ rfl rfl n X s)) -
        matEntropy (tauBranch N₀ N₁ rfl rfl n X s) ≤ (n : ℝ) * coherentInfoRegN N₀ n := by
    intro s
    let ρs : DensityMatrix (2 ^ n) :=
      ⟨bitflipUnitary n s * ρ.mat * (bitflipUnitary n s)ᴴ,
        ρ.posSemidef.mul_mul_conjTranspose_same (bitflipUnitary n s), by
        rw [Matrix.trace_mul_cycle, bitflipUnitary_conjTranspose, bitflipUnitary_self_mul,
          Matrix.one_mul, ρ.trace_one]⟩
    rw [branch_coherentInfo_eq_bitflip hg0 hg1 hp0.le (by linarith) n ρ hX s]
    have hle := (div_le_iff₀ hn').mp (le_coherentInfoRegN N₀ hn ρs)
    linarith
  have havg : ∑ s : Fin n → Bool, branchWeight w s *
      (matEntropy (partialTraceA (tauBranch N₀ N₁ rfl rfl n X s)) -
       matEntropy (tauBranch N₀ N₁ rfl rfl n X s)) ≤ (n : ℝ) * coherentInfoRegN N₀ n := by
    calc ∑ s, branchWeight w s * _
        ≤ ∑ s, branchWeight w s * ((n : ℝ) * coherentInfoRegN N₀ n) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hbranch s) (branchWeight_nonneg hw0 hw1 s)
      _ = (∑ s, branchWeight w s) * ((n : ℝ) * coherentInfoRegN N₀ n) := (Finset.sum_mul _ _ _).symm
      _ = (n : ℝ) * coherentInfoRegN N₀ n := by rw [sum_branchWeight, one_mul]
  change coherentInfoN Nq n ρ / (n : ℝ) ≤ coherentInfoRegN N₀ n
  exact (div_le_iff₀ hn').mpr (by linarith [hdpi, havg])

theorem Qcap_antitone_p {g p q : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2) :
    Qcap g q ≤ Qcap g p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Qcap quantumCapacity
  refine mul_le_mul_of_nonneg_left ?_ hlog2.le
  refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨n, hn, rfl⟩
  have h1 := Qn_antitone_p hn hg0 hg1 hp0 hpq hq1
  unfold Qn at h1
  have h2 : coherentInfoRegN (gadcCh g q) n ≤ coherentInfoRegN (gadcCh g p) n := by nlinarith
  exact h2.trans (coherentInfoRegN_le_quantumCapacity _ hn)

theorem gammaN_antitone_p {n : ℕ} (hn : 0 < n) {p q : ℝ}
    (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2) :
    gammaN n q ≤ gammaN n p := by
  have ⟨hγp0, hγp1⟩ := gammaN_pos_le_half hn hp0.le (by linarith)
  have hQ0 : Qn n (gammaN n p) q = 0 := by
    have hle := Qn_antitone_p hn hγp0.le (by linarith) hp0 hpq hq1
    rw [(gammaN_mem_and_eq_zero hn hp0.le (by linarith)).2] at hle
    exact le_antisymm hle (Qn_nonneg hn _ _)
  exact (Qn_eq_zero_iff_ge_gammaN hn (by linarith) (by linarith) hγp0.le (by linarith)).mp hQ0

theorem gammaStar_antitone_p {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2) :
    gammaStar q ≤ gammaStar p := by
  rw [gammaStar_eq_sSup_gammaN (by linarith) (by linarith),
      gammaStar_eq_sSup_gammaN hp0.le (by linarith)]
  refine csSup_le ⟨gammaN 1 q, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hT_bdd : BddAbove { r : ℝ | ∃ m : ℕ, 0 < m ∧ r = gammaN m p } :=
    ⟨1 / 2, by rintro _ ⟨m, hm, rfl⟩; exact (gammaN_pos_le_half hm hp0.le (by linarith)).2⟩
  exact (gammaN_antitone_p hn hp0 hpq hq1).trans (le_csSup hT_bdd ⟨n, hn, rfl⟩)

/-! ### 5. Ground-State Post-Processing, Log-Odds Modulus `(eq:modulus)`, and Continuity -/

theorem gammaN_postprocess_bound {n : ℕ} (hn : 0 < n) {p q : ℝ}
    (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2) :
    gammaN n p ≤ gammaN n q * q / (p + gammaN n q * (q - p)) := by
  set g := gammaN n q
  have ⟨hg0, hg1⟩ := gammaN_pos_le_half hn (by linarith : 0 ≤ q) (by linarith : q ≤ 1)
  have hg_lt1 : g < 1 := by linarith
  have hgp := fun Y => gadc_ground_postproc hg0 hg_lt1 hp0 hpq (by linarith : q ≤ 1) Y
  set denom := p + g * (q - p)
  set t := g * (q - p) / denom
  set g' := g * q / denom
  have ⟨ht0, ht1, hg'0, hg'1, _, _⟩ := hgp 1
  have hcomp_eq : ∀ Y, (channelComp (gadcChannel t 0 ht0.le ht1.le le_rfl zero_le_one)
      (gadcChannel g q hg0.le hg_lt1.le (by linarith) (by linarith))).applyMat Y =
      (gadcChannel g' p hg'0.le hg'1.le hp0.le (by linarith)).applyMat Y := fun Y => by
    rw [channelComp_applyMat]
    exact (hgp Y).2.2.2.2.1
  have hQn_le : Qn n g' p ≤ Qn n g q := by
    rw [Qn_eq_coherentInfoRegN hg'0.le hg'1.le hp0.le (by linarith),
        Qn_eq_coherentInfoRegN hg0.le hg_lt1.le (by linarith) (by linarith)]
    have hreg_eq : coherentInfoRegN (gadcChannel g' p hg'0.le hg'1.le hp0.le (by linarith)) n =
        coherentInfoRegN (channelComp (gadcChannel t 0 ht0.le ht1.le le_rfl zero_le_one)
          (gadcChannel g q hg0.le hg_lt1.le (by linarith) (by linarith))) n := by
      unfold coherentInfoRegN; congr 1; ext r; simp only [Set.mem_setOf_eq]
      constructor <;> rintro ⟨ρ, rfl⟩ <;> exact ⟨ρ, by rw [coherentInfoN_eq_of_applyMat_eq hcomp_eq]⟩
    rw [hreg_eq]
    exact mul_le_mul_of_nonneg_left
      (coherentInfoRegN_comp_le _ _ hn (by norm_num)) (Real.log_pos (by norm_num)).le
  rw [(gammaN_mem_and_eq_zero hn (by linarith) (by linarith)).2] at hQn_le
  have hQ0 : Qn n g' p = 0 := le_antisymm hQn_le (Qn_nonneg hn _ _)
  exact (Qn_eq_zero_iff_ge_gammaN hn hp0.le (by linarith) hg'0.le hg'1.le).mp hQ0

/-- **Theorem 1 (`eq:modulus`) and continuity for `γ_n`:**
`0 ≤ ℓ(γ_n(p)) - ℓ(γ_n(q)) ≤ ln(q / p)` for `0 < p < q ≤ 1/2`, and `γ_n` is continuous on `(0, 1/2]`. -/
theorem gammaN_logOdds_modulus_and_continuity {n : ℕ} (hn : 0 < n) :
    (∀ p q, 0 < p → p < q → q ≤ 1 / 2 →
      0 ≤ FiniteBlockOrdering.logOdds (gammaN n p) - FiniteBlockOrdering.logOdds (gammaN n q) ∧
      FiniteBlockOrdering.logOdds (gammaN n p) - FiniteBlockOrdering.logOdds (gammaN n q) ≤ Real.log (q / p)) ∧
    ContinuousOn (gammaN n) (Set.Ioc (0 : ℝ) (1 / 2)) :=
  logOdds_modulus_and_continuity (gammaN n)
    (fun p hp => gammaN_pos_le_half hn hp.1.le (by linarith [hp.2]))
    (fun _ _ hp0 hpq hq1 => gammaN_antitone_p hn hp0 hpq hq1)
    (fun _ _ hp0 hpq hq1 => gammaN_postprocess_bound hn hp0 hpq hq1)

/-- **Theorem 1 (`eq:modulus`) and continuity for `γ*`:**
`0 ≤ ℓ(γ*(p)) - ℓ(γ*(q)) ≤ ln(q / p)` for `0 < p < q ≤ 1/2`, and `γ*` is continuous on `(0, 1/2]`. -/
theorem gammaStar_logOdds_modulus_and_continuity :
    (∀ p q, 0 < p → p < q → q ≤ 1 / 2 →
      0 ≤ FiniteBlockOrdering.logOdds (gammaStar p) - FiniteBlockOrdering.logOdds (gammaStar q) ∧
      FiniteBlockOrdering.logOdds (gammaStar p) - FiniteBlockOrdering.logOdds (gammaStar q) ≤ Real.log (q / p)) ∧
    ContinuousOn gammaStar (Set.Ioc (0 : ℝ) (1 / 2)) := by
  have hsup : ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2),
      IsLUB (Set.range fun k : ℕ => gammaN (k + 1) p) (gammaStar p) := by
    intro p hp
    have heq : Set.range (fun k : ℕ => gammaN (k + 1) p) =
        { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = gammaN n p } := by
      ext r; simp only [Set.mem_range, Set.mem_setOf_eq]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k + 1, Nat.succ_pos k, rfl⟩
      · rintro ⟨n, hn, rfl⟩; exact ⟨n - 1, by rw [Nat.sub_add_cancel hn]⟩
    rw [heq, gammaStar_eq_sSup_gammaN hp.1.le (by linarith [hp.2])]
    exact isLUB_csSup ⟨gammaN 1 p, 1, one_pos, rfl⟩
      ⟨1 / 2, by rintro _ ⟨m, hm, rfl⟩; exact (gammaN_pos_le_half hm hp.1.le (by linarith [hp.2])).2⟩
  have hpost := sup_preserves_postprocess_bound (γ := fun k => gammaN (k + 1)) (γs := gammaStar)
    hsup
    (fun k p hp => gammaN_pos_le_half (Nat.succ_pos k) hp.1.le (by linarith [hp.2]))
    (fun k _ _ hp0 hpq hq1 => gammaN_postprocess_bound (Nat.succ_pos k) hp0 hpq hq1)
  exact logOdds_modulus_and_continuity gammaStar
    (fun p hp => gammaStar_pos_le_half hp.1.le (by linarith [hp.2]))
    (fun _ _ hp0 hpq hq1 => gammaStar_antitone_p hp0 hpq hq1)
    hpost

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak
