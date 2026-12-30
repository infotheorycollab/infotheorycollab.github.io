import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.CitedInputs

/-!
# Theorem 1 (`thm:finite`): Strict Ordering via Lemma 1 and HJPW Equality Theorem

Completes Theorem 1 of the paper on the actual `Thresholds.Qn`, `Thresholds.Qcap`,
`Thresholds.gammaN`, and `Thresholds.gammaStar`, assuming `CitedInputs.HjpwSsaEquality`
(Hayden–Jozsa–Petz–Winter Theorem 6, 2004):
1. Alternating-sum tensor identity `∑_s (-1)^{|s|} τ_s = [g(1 - 2p)]^n (ρ_R ⊗ Z^{⊗ n})`.
2. Strict data-processing loss `I(R : F | B) > 0` for every mixed input.
3. Strict ordering `Q_n(g, q) < Q_n(g, p)` whenever `Q_n(g, q) > 0`.
4. Strict threshold ordering `0 < γ_n(q) < γ_n(p) < 1/2` for all `0 < p < q ≤ 1/2` and `n ≥ 1`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Strict

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter
open InfoTheory.PaperProofs.QubitUnboundedHorizon
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.CitedInputs
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Weak
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed

/-! ### 1. Alternating Sum Tensor Identity `(eq:alternating)` -/

/-- Single-site Choi entry of `N_0` vs `N_1`:
`∑ k, N_b.kraus k b₁ a₁ * star (N_b.kraus k b₂ a₂) = (N_b.applyMat E_{a₁,a₂}) b₁ b₂`. -/
private theorem single_site_kraus_sum_eq_applyMat (N : QuantumChannel 2 2)
    (a₁ a₂ b₁ b₂ : Fin 2) :
    (∑ k : Fin N.numKraus, N.kraus k b₁ a₁ * star (N.kraus k b₂ a₂)) =
      N.applyMat (Matrix.of fun i j => if i = a₁ ∧ j = a₂ then (1 : ℂ) else 0) b₁ b₂ := by
  unfold QuantumChannel.applyMat
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single a₁]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    refine mul_eq_zero_of_left ?_ _
    refine Finset.sum_eq_zero fun x _ => by simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Alternating-sum identity `(eq:alternating)`:**
`∑_s (-1)^{|s|} τ_s = [g(1 - 2p)]^n (Xᵀ (Xᵀ)ᴴ ⊗ Z^{⊗ n})`. -/
theorem alternating_sum_tauBranch {g p : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    let N₀ := gadcChannel g p hg0 hg1 hp0 hp1
    let N₁ := gadcChannel g (1 - p) hg0 hg1 (by linarith) (by linarith)
    (∑ s : Fin n → Bool,
      ((-1 : ℂ) ^ (Finset.univ.filter (fun i => s i = true)).card) •
        tauBranch N₀ N₁ rfl rfl n X s) =
    (((g * (1 - 2 * p)) ^ n : ℝ) : ℂ) •
      kronMat (Xᵀ * (Xᵀ)ᴴ) (kronPowerMat n fun _ => FiniteBlockOrdering.pauliZ) := by
  intro N₀ N₁
  ext i j
  obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronMat_eq_reindex,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  -- Expand each `tauBranch` entry as `∑ a₁ a₂, X a₁ r₁ * star (X a₂ r₂) * ∏ i, f_i(s i)`
  have htau_entry : ∀ s : Fin n → Bool,
      tauBranch N₀ N₁ rfl rfl n X s (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) =
      ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n),
        X a₁ r₁ * star (X a₂ r₂) *
          ∏ idx : Fin n,
            (if s idx then N₁ else N₀).applyMat
              (Matrix.of fun u v =>
                if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                then (1 : ℂ) else 0)
              ((bigEndianEquiv 2 n).symm b₁ idx)
              ((bigEndianEquiv 2 n).symm b₂ idx) := by
    intro s
    unfold tauBranch jointState
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecR,
      Equiv.symm_apply_apply, Matrix.mul_apply, star_sum, star_mul']
    -- Swap sums so `k` is innermost
    have hswap : (∑ k : Fin n → Fin 4,
        (∑ a₁ : Fin (2 ^ n), branchKraus N₀ N₁ rfl rfl n s k b₁ a₁ * X a₁ r₁) *
        (∑ a₂ : Fin (2 ^ n), star (branchKraus N₀ N₁ rfl rfl n s k b₂ a₂) * star (X a₂ r₂))) =
        ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
          (∑ k : Fin n → Fin 4,
            branchKraus N₀ N₁ rfl rfl n s k b₁ a₁ * star (branchKraus N₀ N₁ rfl rfl n s k b₂ a₂)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    calc _ = ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
            (∑ k : Fin n → Fin 4,
              branchKraus N₀ N₁ rfl rfl n s k b₁ a₁ * star (branchKraus N₀ N₁ rfl rfl n s k b₂ a₂)) := hswap
      _ = _ := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
          congr 1
          have hprod_k : ∀ k : Fin n → Fin 4,
              branchKraus N₀ N₁ rfl rfl n s k b₁ a₁ * star (branchKraus N₀ N₁ rfl rfl n s k b₂ a₂) =
              ∏ idx : Fin n,
                (if s idx then N₁.kraus (k idx) else N₀.kraus (k idx))
                  ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm a₁ idx) *
                star ((if s idx then N₁.kraus (k idx) else N₀.kraus (k idx))
                  ((bigEndianEquiv 2 n).symm b₂ idx) ((bigEndianEquiv 2 n).symm a₂ idx)) := by
            intro k
            unfold branchKraus
            rw [← (bigEndianEquiv 2 n).apply_symm_apply b₁, ← (bigEndianEquiv 2 n).apply_symm_apply a₁,
                ← (bigEndianEquiv 2 n).apply_symm_apply b₂, ← (bigEndianEquiv 2 n).apply_symm_apply a₂,
                kronPowerMat_bigEndian, kronPowerMat_bigEndian, star_prod, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun idx _ => ?_
            cases s idx <;> simp <;> rfl
          simp_rw [hprod_k]
          rw [← Fintype.prod_sum (fun idx (j : Fin 4) =>
            (if s idx then N₁.kraus j else N₀.kraus j)
              ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm a₁ idx) *
            star ((if s idx then N₁.kraus j else N₀.kraus j)
              ((bigEndianEquiv 2 n).symm b₂ idx) ((bigEndianEquiv 2 n).symm a₂ idx)))]
          refine Finset.prod_congr rfl fun idx _ => ?_
          cases s idx
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact single_site_kraus_sum_eq_applyMat N₀ _ _ _ _
          · simp only [↓reduceIte]
            exact single_site_kraus_sum_eq_applyMat N₁ _ _ _ _
  simp_rw [htau_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner_swap : ∀ a₁ : Fin (2 ^ n),
      (∑ s : Fin n → Bool, ∑ a₂ : Fin (2 ^ n),
        (-1 : ℂ) ^ (Finset.univ.filter fun i => s i = true).card *
          (X a₁ r₁ * star (X a₂ r₂) *
            ∏ idx : Fin n,
              (if s idx then N₁ else N₀).applyMat
                (Matrix.of fun u v =>
                  if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                  then (1 : ℂ) else 0)
                ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx))) =
      ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
        ∏ idx : Fin n,
          ((N₀.applyMat
              (Matrix.of fun u v =>
                if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                then (1 : ℂ) else 0) -
            N₁.applyMat
              (Matrix.of fun u v =>
                if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                then (1 : ℂ) else 0))
            ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx)) := by
    intro a₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    have hfact : (∑ s : Fin n → Bool,
        (-1 : ℂ) ^ (Finset.univ.filter fun i => s i = true).card *
          (X a₁ r₁ * star (X a₂ r₂) *
            ∏ idx : Fin n,
              (if s idx then N₁ else N₀).applyMat
                (Matrix.of fun u v =>
                  if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                  then (1 : ℂ) else 0)
                ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx))) =
        X a₁ r₁ * star (X a₂ r₂) *
          ∑ s : Fin n → Bool,
            (-1 : ℂ) ^ (Finset.univ.filter fun i => s i = true).card *
              ∏ idx : Fin n,
                (if s idx then N₁ else N₀).applyMat
                  (Matrix.of fun u v =>
                    if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                    then (1 : ℂ) else 0)
                  ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hfact]
    congr 1
    exact alternating_sum_prod n (fun idx b =>
      (if b then N₁ else N₀).applyMat
        (Matrix.of fun u v =>
          if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
          then (1 : ℂ) else 0)
        ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx))
  simp_rw [hinner_swap]
  -- Apply `gadc_single_site_difference` to each factor!
  have hdiff_factor : ∀ (a₁ a₂ : Fin (2 ^ n)),
      (∏ idx : Fin n,
        ((N₀.applyMat
            (Matrix.of fun u v =>
              if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
              then (1 : ℂ) else 0) -
          N₁.applyMat
            (Matrix.of fun u v =>
              if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
              then (1 : ℂ) else 0))
          ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx))) =
      if a₁ = a₂ then
        (((g * (1 - 2 * p)) ^ n : ℝ) : ℂ) *
          kronPowerMat n (fun _ => FiniteBlockOrdering.pauliZ) b₁ b₂
      else 0 := by
    intro a₁ a₂
    have htr_E : ∀ u v : Fin 2,
        (Matrix.of fun i j : Fin 2 => if i = u ∧ j = v then (1 : ℂ) else 0).trace =
        if u = v then 1 else 0 := fun u v => by
      fin_cases u <;> fin_cases v <;> simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hsite : ∀ idx : Fin n,
        ((N₀.applyMat
            (Matrix.of fun u v =>
              if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
              then (1 : ℂ) else 0) -
          N₁.applyMat
            (Matrix.of fun u v =>
              if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
              then (1 : ℂ) else 0))
          ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx)) =
        ((g * (1 - 2 * p) : ℝ) : ℂ) *
          (if (bigEndianEquiv 2 n).symm a₁ idx = (bigEndianEquiv 2 n).symm a₂ idx then 1 else 0) *
          FiniteBlockOrdering.pauliZ ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx) := by
      intro idx
      rw [gadc_single_site_difference g p hg0 hg1 hp0 hp1, htr_E]
      simp [Matrix.smul_apply, smul_eq_mul]
    simp_rw [hsite]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte, mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      · push_cast; rfl
      · rw [← (bigEndianEquiv 2 n).apply_symm_apply b₁, ← (bigEndianEquiv 2 n).apply_symm_apply b₂,
          kronPowerMat_bigEndian]
        simp only [Equiv.symm_apply_apply]
    · rw [if_neg ha]
      have hex : ∃ idx : Fin n, (bigEndianEquiv 2 n).symm a₁ idx ≠ (bigEndianEquiv 2 n).symm a₂ idx := by
        by_contra hall; push Not at hall
        exact ha ((bigEndianEquiv 2 n).symm.injective (funext hall))
      obtain ⟨idx₀, hidx₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ idx₀) (by simp [hidx₀])
  simp_rw [hdiff_factor]
  have hcollapse : (∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n),
      X a₁ r₁ * star (X a₂ r₂) *
        if a₁ = a₂ then (((g * (1 - 2 * p)) ^ n : ℝ) : ℂ) *
          kronPowerMat n (fun _ => FiniteBlockOrdering.pauliZ) b₁ b₂ else 0) =
      (((g * (1 - 2 * p)) ^ n : ℝ) : ℂ) *
        ((Xᵀ * (Xᵀ)ᴴ) r₁ r₂ * kronPowerMat n (fun _ => FiniteBlockOrdering.pauliZ) b₁ b₂) := by
    have hinner : ∀ a₁ : Fin (2 ^ n),
        (∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
          if a₁ = a₂ then (((g * (1 - 2 * p)) ^ n : ℝ) : ℂ) *
            kronPowerMat n (fun _ => FiniteBlockOrdering.pauliZ) b₁ b₂ else 0) =
        X a₁ r₁ * star (X a₁ r₂) *
          ((((g * (1 - 2 * p)) ^ n : ℝ) : ℂ) *
            kronPowerMat n (fun _ => FiniteBlockOrdering.pauliZ) b₁ b₂) := fun a₁ => by
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro a₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.sum_mul]
    have htr_X : (Xᵀ * (Xᵀ)ᴴ) r₁ r₂ = ∑ a₁ : Fin (2 ^ n), X a₁ r₁ * star (X a₁ r₂) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    rw [htr_X]; ring
  exact hcollapse

/-! ### 2. Explicit Inverse of `𝒜_{g,p}` and `n`-Fold Linear Injectivity -/

/-- Explicit linear inverse of `𝒜_{g,p}` on `2 × 2` matrices for `0 ≤ g < 1`. -/
noncomputable def gadcInv (g p : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let η := 1 - g
  let s := Real.sqrt η
  !![(((1 - g * (1 - p)) / η : ℝ) : ℂ) * Z 0 0 - ((g * (1 - p) / η : ℝ) : ℂ) * Z 1 1,
     ((s⁻¹ : ℝ) : ℂ) * Z 0 1;
     ((s⁻¹ : ℝ) : ℂ) * Z 1 0,
     -((g * p / η : ℝ) : ℂ) * Z 0 0 + (((1 - g * p) / η : ℝ) : ℂ) * Z 1 1]

theorem gadcInv_applyMat_left {g p : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    gadcInv g p ((gadcChannel g p hg0 hg1.le hp0 hp1).applyMat Y) = Y := by
  rw [gadc_applyMat]
  have hη : (1 - g : ℝ) ≠ 0 := by linarith
  have hs : Real.sqrt (1 - g) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hηc : (1 - (g : ℂ)) ≠ 0 := by exact_mod_cast hη
  have hsc : ((Real.sqrt (1 - g) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gadcInv] <;> push_cast <;> field_simp [hηc, hsc] <;> ring

/-- If `(id_R ⊗ 𝒜_{g,p}^{⊗ n})(|vecR X⟩⟨vecR X|) = ρ_R ⊗ σ_B`, then `|vecR X⟩⟨vecR X| = ρ_R ⊗ ρ`
for `ρ = X * Xᴴ`. -/
theorem product_output_implies_product_purification {g p : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {ρ : DensityMatrix (2 ^ n)}
    {X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hX : ρ.mat = X * Xᴴ)
    {σB : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hprod : jointState (krausN (gadcChannel g p hg0 hg1.le hp0 hp1) n) X =
      kronMat (Xᵀ * (Xᵀ)ᴴ) σB) :
    Matrix.vecMulVec (vecR X) (star (vecR X)) = kronMat (Xᵀ * (Xᵀ)ᴴ) ρ.mat := by
  let N₀ := gadcChannel g p hg0 hg1.le hp0 hp1
  -- Show `(id_R ⊗ N₀^{⊗ n})(|vecR X⟩⟨vecR X|) = jointState (krausN N₀ n) X`
  -- Wait: for any `M : Matrix (Fin (2^n * 2^n)) (Fin (2^n * 2^n)) ℂ`, let `M_{r₁,r₂}` be its
  -- `(r₁, r₂)` block of size `2^n × 2^n`. Then `(jointState (krausN N₀ n) X)_{r₁,r₂} = (channelPower N₀ n).applyMat (|vecR X⟩⟨vecR X|_{r₁,r₂})`!
  -- And `hprod` says `(channelPower N₀ n).applyMat (|vecR X⟩⟨vecR X|_{r₁,r₂}) = (Xᵀ (Xᵀ)ᴴ)_{r₁,r₂} • σB`.
  -- Wait: since `channelPower N₀ n` is linear and `Tr_R (|vecR X⟩⟨vecR X|) = ρ.mat`,
  -- first take `Tr_R` of `hprod`: `(channelPower N₀ n).applyMat ρ.mat = Tr(Xᵀ (Xᵀ)ᴴ) • σB = σB`!
  -- Therefore `(channelPower N₀ n).applyMat (|vecR X⟩⟨vecR X|_{r₁,r₂}) = (channelPower N₀ n).applyMat ((Xᵀ (Xᵀ)ᴴ)_{r₁,r₂} • ρ.mat)`!
  -- By injectivity of `(channelPower N₀ n).applyMat` (from `gadc_applyMat_injective`!),
  -- `|vecR X⟩⟨vecR X|_{r₁,r₂} = (Xᵀ (Xᵀ)ᴴ)_{r₁,r₂} • ρ.mat`!
  -- OH!! We don't even need `gadcInv` — just injectivity of `(channelPower N₀ n).applyMat`!
  have htr_Xt : (Xᵀ * (Xᵀ)ᴴ).trace = 1 := by
    have h1 : (Xᵀ * (Xᵀ)ᴴ).trace = (X * Xᴴ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
    rw [h1, ← hX, ρ.trace_one]
  -- Helper: injectivity of `(channelPower N₀ n).applyMat`
  have hinj_pow : ∀ m : ℕ, Function.Injective (channelPower N₀ m).applyMat := by
    intro m
    induction m with
    | zero =>
      intro A B h
      have h1 : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, (channelPower N₀ 0).applyMat M = M := fun M => by
        rw [channelPower_applyMat, channelPowerApply]
        have hcard : (Finset.univ : Finset (Fin 0 → Fin N₀.numKraus)) = {fun i => Fin.elim0 i} := by
          ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact funext fun i => Fin.elim0 i
        rw [hcard, Finset.sum_singleton]
        have hk1 : kronPowerMat 0 (fun i : Fin 0 => N₀.kraus (Fin.elim0 i)) = 1 := by
          ext i j; fin_cases i; fin_cases j; simp [kronPowerMat]
        dsimp only
        rw [hk1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rwa [h1, h1] at h
    | succ k ih =>
      -- `(channelPower N₀ (k + 1)).applyMat M = (id ⊗ N₀) ∘ (N₀^{⊗ k} ⊗ id) M`!
      -- Even simpler: prove injectivity of `M ↦ ∑ a, (A_a ⊗ B_b) M (A_a ⊗ B_b)ᴴ` when `Φ_A, Φ_B` are injective!
      -- Specifically, for any `A, B` with `(channelPower N₀ (k+1)).applyMat A = (channelPower N₀ (k+1)).applyMat B`,
      -- consider the `2 × 2` blocks in the last coordinate!
      intro A B hAB
      -- For fixed `i₁, i₂ : Fin (2^k)`, the `2 × 2` matrix `M_{i₁,i₂}(u, v) = M (finProdFinEquiv (i₁, u)) (finProdFinEquiv (i₂, v))`
      -- satisfies `(channelPower N₀ (k+1)).applyMat M` at `(j₁, u), (j₂, v)` =
      -- `N₀.applyMat (fun c₁ c₂ => (channelPower N₀ k).applyMat (fun a₁ a₂ => M (a₁, c₁) (a₂, c₂)) j₁ j₂) u v`!
      have hfact : ∀ (M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ)
          (j₁ j₂ : Fin (2 ^ k)) (u v : Fin 2),
          (channelPower N₀ (k + 1)).applyMat M (finProdFinEquiv (j₁, u)) (finProdFinEquiv (j₂, v)) =
          N₀.applyMat (Matrix.of fun c₁ c₂ : Fin 2 =>
            (channelPower N₀ k).applyMat
              (Matrix.of fun a₁ a₂ : Fin (2 ^ k) =>
                M (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂))) j₁ j₂) u v := by
        intro M j₁ j₂ u v
        let i₁ : Fin (2 ^ (k + 1)) := finProdFinEquiv (j₁, u)
        let i₂ : Fin (2 ^ (k + 1)) := finProdFinEquiv (j₂, v)
        change (channelPower N₀ (k + 1)).applyMat M i₁ i₂ = _
        rw [channelPower_applyMat, channelPowerApply, QuantumChannel.applyMat]
        rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin N₀.numKraus)).sum_comp, Fintype.sum_prod_type]
        simp only [Fin.snocEquiv_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        -- Expand `channelPower_applyMat` on RHS and match!
        simp_rw [channelPower_applyMat, channelPowerApply, Matrix.sum_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply]
        -- On LHS, `kronPowerMat (k + 1) (fun i => N₀.kraus (Fin.snoc f a i)) = kronMat (krausN N₀ k f) (N₀.kraus a)`!
        have hks : ∀ f : Fin k → Fin N₀.numKraus,
            kronPowerMat (k + 1) (fun i => N₀.kraus (Fin.snoc (α := fun _ => Fin N₀.numKraus) f a i)) =
              kronMat (krausN N₀ k f) (N₀.kraus a) := fun f => by
          change kronMat (kronPowerMat k fun i => N₀.kraus (Fin.snoc (α := fun _ => Fin N₀.numKraus) f a i.castSucc))
              (N₀.kraus (Fin.snoc (α := fun _ => Fin N₀.numKraus) f a (Fin.last k))) =
            kronMat (kronPowerMat k fun i => N₀.kraus (f i)) (N₀.kraus a)
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
        simp_rw [hks]
        -- Rewrite LHS `Fin (2 ^ k * 2)` sums as `Fin (2 ^ k) × Fin 2` sums
        let M' : Matrix (Fin (2 ^ k * 2)) (Fin (2 ^ k * 2)) ℂ := M
        have hstep : ∀ f : Fin k → Fin N₀.numKraus,
            (∑ x : Fin (2 ^ k * 2),
              (∑ y : Fin (2 ^ k * 2),
                kronMat (krausN N₀ k f) (N₀.kraus a) (finProdFinEquiv (j₁, u)) y * M' y x) *
              star (kronMat (krausN N₀ k f) (N₀.kraus a) (finProdFinEquiv (j₂, v)) x)) =
            ∑ c₂ : Fin 2, (∑ c₁ : Fin 2, N₀.kraus a u c₁ *
              (∑ a₂ : Fin (2 ^ k), (∑ a₁ : Fin (2 ^ k),
                krausN N₀ k f j₁ a₁ * M' (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂))) *
                star (krausN N₀ k f j₂ a₂))) * star (N₀.kraus a v c₂) := fun f => by
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, kronMat_eq_reindex,
            Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, star_mul']
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          conv_lhs => arg 2; ext a₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          refine Finset.sum_congr rfl fun a₁ _ => by ring
        have hsum_step : (∑ f : Fin k → Fin N₀.numKraus,
            (∑ x : Fin (2 ^ (k + 1)),
              (∑ y : Fin (2 ^ (k + 1)),
                kronMat (krausN N₀ k f) (N₀.kraus a) i₁ y * M y x) *
              star (kronMat (krausN N₀ k f) (N₀.kraus a) i₂ x))) =
            ∑ f : Fin k → Fin N₀.numKraus,
              ∑ c₂ : Fin 2, (∑ c₁ : Fin 2, N₀.kraus a u c₁ *
                (∑ a₂ : Fin (2 ^ k), (∑ a₁ : Fin (2 ^ k),
                  krausN N₀ k f j₁ a₁ * M (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂))) *
                  star (krausN N₀ k f j₂ a₂))) * star (N₀.kraus a v c₂) :=
          Finset.sum_congr rfl fun f _ => hstep f
        rw [hsum_step]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        refine Finset.sum_congr rfl fun a₁ _ => by dsimp only [krausN]
      -- Now use injectivity of `N₀.applyMat` and `ih`!
      have hinner_eq : ∀ (j₁ j₂ : Fin (2 ^ k)) (c₁ c₂ : Fin 2),
          (channelPower N₀ k).applyMat
            (Matrix.of fun a₁ a₂ => A (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂))) j₁ j₂ =
          (channelPower N₀ k).applyMat
            (Matrix.of fun a₁ a₂ => B (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂))) j₁ j₂ := by
        intro j₁ j₂
        have hmat : N₀.applyMat (Matrix.of fun c₁ c₂ : Fin 2 =>
              (channelPower N₀ k).applyMat
                (Matrix.of fun a₁ a₂ => A (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂))) j₁ j₂) =
            N₀.applyMat (Matrix.of fun c₁ c₂ : Fin 2 =>
              (channelPower N₀ k).applyMat
                (Matrix.of fun a₁ a₂ => B (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂))) j₁ j₂) := by
          ext u v
          rw [← hfact A j₁ j₂ u v, ← hfact B j₁ j₂ u v, hAB]
        have hinj0 := gadc_applyMat_injective hg0 hg1 hp0 hp1 hmat
        intro c₁ c₂
        simpa using congrFun (congrFun hinj0 c₁) c₂
      ext x y
      obtain ⟨⟨a₁, c₁⟩, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨⟨a₂, c₂⟩, rfl⟩ := finProdFinEquiv.surjective y
      have hblk : (channelPower N₀ k).applyMat
            (Matrix.of fun a₁ a₂ => A (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂))) =
          (channelPower N₀ k).applyMat
            (Matrix.of fun a₁ a₂ => B (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂))) := by
        ext j₁ j₂; exact hinner_eq j₁ j₂ c₁ c₂
      simpa using congrFun (congrFun (ih hblk) a₁) a₂
  -- Now relate each `(r₁, r₂)` block of `jointState` to `(channelPower N₀ n).applyMat`!
  have hblk_joint : ∀ (r₁ r₂ : Fin (2 ^ n)),
      (Matrix.of fun b₁ b₂ =>
        jointState (krausN N₀ n) X (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂))) =
      (channelPower N₀ n).applyMat
        (Matrix.of fun a₁ a₂ =>
          Matrix.vecMulVec (vecR X) (star (vecR X)) (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂))) := by
    intro r₁ r₂
    ext b₁ b₂
    rw [channelPower_applyMat, channelPowerApply]
    unfold jointState
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecR,
      Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by
      dsimp only [krausN]; ring
  -- Take `Tr_R` of `hprod` to identify `σB = (channelPower N₀ n).applyMat ρ.mat`
  have hσB_eq : σB = (channelPower N₀ n).applyMat ρ.mat := by
    have hpt := congrArg partialTraceA hprod
    have hL : partialTraceA (jointState (krausN N₀ n) X) = (channelPower N₀ n).applyMat ρ.mat := by
      rw [partialTraceA_jointState, ← hX, channelPower_applyMat, channelPowerApply]
      rfl
    have hR : partialTraceA (kronMat (Xᵀ * (Xᵀ)ᴴ) σB) = σB := by
      ext b₁ b₂
      simp only [partialTraceA, Matrix.of_apply]
      have hterm : ∀ r : Fin (2 ^ n),
          kronMat (Xᵀ * (Xᵀ)ᴴ) σB
            ⟨r.1 * 2 ^ n + b₁.1, by
              calc r.1 * 2 ^ n + b₁.1 < r.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left b₁.2 _
                _ = (r.1 + 1) * 2 ^ n := by ring
                _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ r.2⟩
            ⟨r.1 * 2 ^ n + b₂.1, by
              calc r.1 * 2 ^ n + b₂.1 < r.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left b₂.2 _
                _ = (r.1 + 1) * 2 ^ n := by ring
                _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ r.2⟩ =
          (Xᵀ * (Xᵀ)ᴴ) r r * σB b₁ b₂ := fun r => by
        have h1 : (⟨r.1 * 2 ^ n + b₁.1, by
            calc r.1 * 2 ^ n + b₁.1 < r.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left b₁.2 _
              _ = (r.1 + 1) * 2 ^ n := by ring
              _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ r.2⟩ : Fin (2 ^ n * 2 ^ n)) = finProdFinEquiv (r, b₁) :=
          Fin.ext (by change r.1 * 2 ^ n + b₁.1 = b₁.1 + 2 ^ n * r.1; ring)
        have h2 : (⟨r.1 * 2 ^ n + b₂.1, by
            calc r.1 * 2 ^ n + b₂.1 < r.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left b₂.2 _
              _ = (r.1 + 1) * 2 ^ n := by ring
              _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ r.2⟩ : Fin (2 ^ n * 2 ^ n)) = finProdFinEquiv (r, b₂) :=
          Fin.ext (by change r.1 * 2 ^ n + b₂.1 = b₂.1 + 2 ^ n * r.1; ring)
        rw [h1, h2]
        simp [kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      have hsum_term : ∑ r : Fin (2 ^ n), kronMat (Xᵀ * (Xᵀ)ᴴ) σB
          ⟨r.1 * 2 ^ n + b₁.1, by
            calc r.1 * 2 ^ n + b₁.1 < r.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left b₁.2 _
              _ = (r.1 + 1) * 2 ^ n := by ring
              _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ r.2⟩
          ⟨r.1 * 2 ^ n + b₂.1, by
            calc r.1 * 2 ^ n + b₂.1 < r.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left b₂.2 _
              _ = (r.1 + 1) * 2 ^ n := by ring
              _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ r.2⟩ =
          ∑ r : Fin (2 ^ n), (Xᵀ * (Xᵀ)ᴴ) r r * σB b₁ b₂ :=
        Finset.sum_congr rfl fun r _ => hterm r
      rw [hsum_term, ← Finset.sum_mul]
      change (Xᵀ * (Xᵀ)ᴴ).trace * σB b₁ b₂ = σB b₁ b₂
      rw [htr_Xt, one_mul]
    rw [hL, hR] at hpt
    exact hpt.symm
  -- Apply `hinj_pow n` on every `(r₁, r₂)` block!
  ext i j
  obtain ⟨⟨r₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨r₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hblk_eq : (channelPower N₀ n).applyMat
        (Matrix.of fun x y =>
          Matrix.vecMulVec (vecR X) (star (vecR X)) (finProdFinEquiv (r₁, x)) (finProdFinEquiv (r₂, y))) =
      (channelPower N₀ n).applyMat (((Xᵀ * (Xᵀ)ᴴ) r₁ r₂) • ρ.mat) := by
    have hsmul : (channelPower N₀ n).applyMat (((Xᵀ * (Xᵀ)ᴴ) r₁ r₂) • ρ.mat) =
        ((Xᵀ * (Xᵀ)ᴴ) r₁ r₂) • (channelPower N₀ n).applyMat ρ.mat := by
      ext x y
      simp only [QuantumChannel.applyMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]
    rw [← hblk_joint r₁ r₂, hsmul, ← hσB_eq]
    ext b₁ b₂
    have h := congrFun (congrFun hprod (finProdFinEquiv (r₁, b₁))) (finProdFinEquiv (r₂, b₂))
    simpa [kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply] using h
  have hres := congrFun (congrFun (hinj_pow n hblk_eq) a₁) a₂
  simpa [kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply] using hres

/-! ### 3. Strict Data-Processing Loss and Strict Ordering -/

/-- For a mixed density matrix `ρ`, `Tr(ρ^2) < 1`. -/
theorem trace_sq_lt_one_of_mixed {d : ℕ} (hd : 0 < d) (ρ : DensityMatrix d)
    (hmix : sortedEigvals ρ.posSemidef.isHermitian ⟨0, hd⟩ < 1) :
    ((ρ.mat * ρ.mat).trace).re < 1 := by
  let hH := ρ.posSemidef.isHermitian
  let lam := sortedEigvals hH
  have hnn : ∀ k : Fin d, 0 ≤ lam k := fun k => ρ.posSemidef.eigenvalues_nonneg _
  have hsum : ∑ k : Fin d, lam k = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [ρ.trace_one] at h
    have h1 : ∑ j, hH.eigenvalues j = 1 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
    simpa [lam, sortedEigvals] using (Equiv.sum_comp (sortPerm hH) hH.eigenvalues).trans h1
  -- `Tr(ρ^2) = ∑ lam_k^2 ≤ lam_0 * ∑ lam_k = lam_0 < 1`!
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  have hU_l : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hspec : ρ.mat = U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have htr2 : ((ρ.mat * ρ.mat).trace).re = ∑ k : Fin d, (lam k) ^ 2 := by
    have hM2 : (ρ.mat * ρ.mat).trace = ∑ k : Fin d, ((hH.eigenvalues k : ℝ) : ℂ) ^ 2 := by
      conv_lhs => rw [hspec]
      have hcyc : (U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * Uᴴ)).trace =
          (Uᴴ * (U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ))))).trace := by
        rw [← Matrix.mul_assoc (U * Matrix.diagonal _ * Uᴴ) (U * Matrix.diagonal _) Uᴴ,
          Matrix.trace_mul_comm]
      rw [hcyc]
      have hsimp : Uᴴ * (U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)))) =
          Matrix.diagonal (fun a => ((hH.eigenvalues a : ℝ) : ℂ) ^ 2) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext a; ring
      rw [hsimp, Matrix.trace_diagonal]
    rw [hM2]
    have hre : (∑ k : Fin d, ((hH.eigenvalues k : ℝ) : ℂ) ^ 2).re =
        ∑ k : Fin d, (hH.eigenvalues k) ^ 2 := by simp [sq]
    rw [hre]
    simpa [lam, sortedEigvals] using
      (Equiv.sum_comp (sortPerm hH) (fun a => (hH.eigenvalues a) ^ 2)).symm
  rw [htr2]
  calc ∑ k : Fin d, (lam k) ^ 2
      ≤ ∑ k : Fin d, lam ⟨0, hd⟩ * lam k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (sortedEigvals_antitone hH (Nat.zero_le k.1)) (hnn k)
    _ = lam ⟨0, hd⟩ * ∑ k : Fin d, lam k := (Finset.mul_sum _ _ _).symm
    _ = lam ⟨0, hd⟩ := by rw [hsum, mul_one]
    _ < 1 := hmix

set_option maxHeartbeats 400000 in
/-- **Strict data-processing loss for mixed inputs:** assuming `HjpwSsaEquality`,
for `0 < g < 1`, `0 < p < q ≤ 1/2`, `n ≥ 1`, and any strictly mixed `ρ : DensityMatrix (2 ^ n)`,
`coherentInfoN (gadcChannel g q) n ρ < coherentInfoN (flaggedMixChannel ...) n ρ`. -/
theorem flagged_loss_pos_of_mixed (hHjpw : HjpwSsaEquality)
    {g p q : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2)
    {n : ℕ} (hn : 0 < n) (ρ : DensityMatrix (2 ^ n))
    (hmix : sortedEigvals ρ.posSemidef.isHermitian ⟨0, by positivity⟩ < 1) :
    let w := (q - p) / (1 - 2 * p)
    let hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    let hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let N₀ := gadcChannel g p hg0.le hg1.le hp0.le (by linarith)
    let N₁ := gadcChannel g (1 - p) hg0.le hg1.le (by linarith) (by linarith)
    let Nq := gadcChannel g q hg0.le hg1.le (by linarith) (by linarith)
    coherentInfoN Nq n ρ < coherentInfoN (flaggedMixChannel N₀ N₁ w hw0 hw1) n ρ := by
  intro w hw0 hw1 N₀ N₁ Nq
  have hw_pos : 0 < w := div_pos (by linarith) (by linarith)
  have hw_lt1 : w < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hcomp_eq : ∀ Y, (channelComp traceFlag (flaggedMixChannel N₀ N₁ w hw0 hw1)).applyMat Y =
      Nq.applyMat Y := fun Y => by
    rw [traceFlag_comp_flaggedMix, ← gadc_convex_mix g p q hg0.le hg1.le hp0.le hpq hq1 Y]
  have hle : coherentInfoN Nq n ρ ≤ coherentInfoN (flaggedMixChannel N₀ N₁ w hw0 hw1) n ρ := by
    rw [← coherentInfoN_eq_of_applyMat_eq hcomp_eq]
    exact coherentInfoN_comp_le traceFlag (flaggedMixChannel N₀ N₁ w hw0 hw1) n ρ
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨X, hX⟩ := exists_mul_conjTranspose ρ.posSemidef
  -- Show `jointState (krausN Nq n) X = ∑ s, (branchWeight w s : ℂ) • tauBranch N₀ N₁ rfl rfl n X s`
  let τ : (Fin n → Bool) → Matrix (Fin (2 ^ n * 2 ^ n)) (Fin (2 ^ n * 2 ^ n)) ℂ :=
    tauBranch N₀ N₁ rfl rfl n X
  have havg_state : jointState (krausN Nq n) X = ∑ s : Fin n → Bool, (branchWeight w s : ℂ) • τ s := by
    ext i j
    obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    -- Both sides equal `(id_R ⊗ Nq^{⊗ n})(|vecR X⟩⟨vecR X|)`!
    -- Prove by expanding `∑ s, p_s • τ_s` via `Fintype.prod_sum` and `gadc_convex_mix`!
    have hL : jointState (krausN Nq n) X (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) =
        ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
          ∏ idx : Fin n, Nq.applyMat
            (Matrix.of fun u v =>
              if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
              then (1 : ℂ) else 0)
            ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx) := by
      unfold jointState
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecR,
        Equiv.symm_apply_apply, Matrix.mul_apply, star_sum, star_mul']
      have hswap : (∑ k : Fin n → Fin 4,
          (∑ a₁ : Fin (2 ^ n), krausN Nq n k b₁ a₁ * X a₁ r₁) *
          (∑ a₂ : Fin (2 ^ n), star (krausN Nq n k b₂ a₂) * star (X a₂ r₂))) =
          ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
            (∑ k : Fin n → Fin 4, krausN Nq n k b₁ a₁ * star (krausN Nq n k b₂ a₂)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
      calc _ = ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
              (∑ k : Fin n → Fin 4, krausN Nq n k b₁ a₁ * star (krausN Nq n k b₂ a₂)) := hswap
        _ = _ := by
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
            congr 1
            have hprod_k : ∀ k : Fin n → Fin 4,
                krausN Nq n k b₁ a₁ * star (krausN Nq n k b₂ a₂) =
                ∏ idx : Fin n,
                  Nq.kraus (k idx) ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm a₁ idx) *
                  star (Nq.kraus (k idx) ((bigEndianEquiv 2 n).symm b₂ idx) ((bigEndianEquiv 2 n).symm a₂ idx)) := by
              intro k
              unfold krausN
              rw [← (bigEndianEquiv 2 n).apply_symm_apply b₁, ← (bigEndianEquiv 2 n).apply_symm_apply a₁,
                  ← (bigEndianEquiv 2 n).apply_symm_apply b₂, ← (bigEndianEquiv 2 n).apply_symm_apply a₂,
                  kronPowerMat_bigEndian, kronPowerMat_bigEndian, star_prod, ← Finset.prod_mul_distrib]
              simp only [Equiv.symm_apply_apply]
            simp_rw [hprod_k]
            rw [← Fintype.prod_sum (fun idx (j : Fin 4) =>
              Nq.kraus j ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm a₁ idx) *
              star (Nq.kraus j ((bigEndianEquiv 2 n).symm b₂ idx) ((bigEndianEquiv 2 n).symm a₂ idx)))]
            refine Finset.prod_congr rfl fun idx _ => single_site_kraus_sum_eq_applyMat Nq _ _ _ _
    have hR : (∑ s : Fin n → Bool, (branchWeight w s : ℂ) • τ s)
          (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) =
        ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
          ∏ idx : Fin n,
            (((1 - w : ℝ) : ℂ) * N₀.applyMat
              (Matrix.of fun u v =>
                if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                then (1 : ℂ) else 0)
              ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx) +
             (w : ℂ) * N₁.applyMat
              (Matrix.of fun u v =>
                if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                then (1 : ℂ) else 0)
              ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx)) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have htau_entry : ∀ s : Fin n → Bool,
          τ s (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) =
          ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
            ∏ idx : Fin n,
              (if s idx then N₁ else N₀).applyMat
                (Matrix.of fun u v =>
                  if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                  then (1 : ℂ) else 0)
                ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx) := by
        intro s
        dsimp only [τ]
        unfold tauBranch jointState
        simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecR,
          Equiv.symm_apply_apply, Matrix.mul_apply, star_sum, star_mul']
        have hswap : (∑ k : Fin n → Fin 4,
            (∑ a₁ : Fin (2 ^ n), branchKraus N₀ N₁ rfl rfl n s k b₁ a₁ * X a₁ r₁) *
            (∑ a₂ : Fin (2 ^ n), star (branchKraus N₀ N₁ rfl rfl n s k b₂ a₂) * star (X a₂ r₂))) =
            ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
              (∑ k : Fin n → Fin 4,
                branchKraus N₀ N₁ rfl rfl n s k b₁ a₁ * star (branchKraus N₀ N₁ rfl rfl n s k b₂ a₂)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          refine Finset.sum_congr rfl fun k _ => by ring
        calc _ = ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n), X a₁ r₁ * star (X a₂ r₂) *
                (∑ k : Fin n → Fin 4,
                  branchKraus N₀ N₁ rfl rfl n s k b₁ a₁ * star (branchKraus N₀ N₁ rfl rfl n s k b₂ a₂)) := hswap
          _ = _ := by
              refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
              congr 1
              have hprod_k : ∀ k : Fin n → Fin 4,
                  branchKraus N₀ N₁ rfl rfl n s k b₁ a₁ * star (branchKraus N₀ N₁ rfl rfl n s k b₂ a₂) =
                  ∏ idx : Fin n,
                    (if s idx then N₁.kraus (k idx) else N₀.kraus (k idx))
                      ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm a₁ idx) *
                    star ((if s idx then N₁.kraus (k idx) else N₀.kraus (k idx))
                      ((bigEndianEquiv 2 n).symm b₂ idx) ((bigEndianEquiv 2 n).symm a₂ idx)) := by
                intro k
                unfold branchKraus
                rw [← (bigEndianEquiv 2 n).apply_symm_apply b₁, ← (bigEndianEquiv 2 n).apply_symm_apply a₁,
                    ← (bigEndianEquiv 2 n).apply_symm_apply b₂, ← (bigEndianEquiv 2 n).apply_symm_apply a₂,
                    kronPowerMat_bigEndian, kronPowerMat_bigEndian, star_prod, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun idx _ => by cases s idx <;> simp <;> rfl
              simp_rw [hprod_k]
              rw [← Fintype.prod_sum (fun idx (j : Fin 4) =>
                (if s idx then N₁.kraus j else N₀.kraus j)
                  ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm a₁ idx) *
                star ((if s idx then N₁.kraus j else N₀.kraus j)
                  ((bigEndianEquiv 2 n).symm b₂ idx) ((bigEndianEquiv 2 n).symm a₂ idx)))]
              refine Finset.prod_congr rfl fun idx _ => ?_
              cases s idx
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact single_site_kraus_sum_eq_applyMat N₀ _ _ _ _
              · simp only [↓reduceIte]
                exact single_site_kraus_sum_eq_applyMat N₁ _ _ _ _
      simp_rw [htau_entry, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      have hpull : (∑ s : Fin n → Bool, (branchWeight w s : ℂ) * (X a₁ r₁ * star (X a₂ r₂) *
          ∏ idx : Fin n, (if s idx then N₁ else N₀).applyMat
            (Matrix.of fun u v =>
              if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
              then (1 : ℂ) else 0)
            ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx))) =
          X a₁ r₁ * star (X a₂ r₂) *
            ∑ s : Fin n → Bool, ∏ idx : Fin n,
              ((if s idx then w else 1 - w : ℝ) : ℂ) *
                (if s idx then N₁ else N₀).applyMat
                  (Matrix.of fun u v =>
                    if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
                    then (1 : ℂ) else 0)
                  ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold branchWeight
        rw [Complex.ofReal_prod, mul_left_comm, ← Finset.prod_mul_distrib]
      rw [hpull]
      congr 1
      rw [← Fintype.prod_sum (fun idx (b : Bool) =>
        ((if b then w else 1 - w : ℝ) : ℂ) *
          (if b then N₁ else N₀).applyMat
            (Matrix.of fun u v =>
              if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
              then (1 : ℂ) else 0)
            ((bigEndianEquiv 2 n).symm b₁ idx) ((bigEndianEquiv 2 n).symm b₂ idx))]
      refine Finset.prod_congr rfl fun idx _ => by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun idx _ => ?_
    have hmix := gadc_convex_mix g p q hg0.le hg1.le hp0.le hpq hq1
      (Matrix.of fun u v =>
        if u = (bigEndianEquiv 2 n).symm a₁ idx ∧ v = (bigEndianEquiv 2 n).symm a₂ idx
        then (1 : ℂ) else 0)
    simpa [Nq, N₀, N₁, w] using
      congrFun (congrFun hmix ((bigEndianEquiv 2 n).symm b₁ idx)) ((bigEndianEquiv 2 n).symm b₂ idx)
  -- Apply `hHjpw`!
  have hssa_eq : matEntropy (∑ s : Fin n → Bool, (branchWeight w s : ℂ) • τ s) -
      matEntropy (partialTraceA (∑ s : Fin n → Bool, (branchWeight w s : ℂ) • τ s)) =
      ∑ s : Fin n → Bool, branchWeight w s * (matEntropy (τ s) - matEntropy (partialTraceA (τ s))) := by
    rw [coherentInfoN_eq_famInfo Nq n ρ X hX, flaggedMix_coherentInfoN_eq hg0.le hg1.le hp0.le hpq hq1 n ρ hX] at heq
    unfold famInfo at heq
    rw [havg_state] at heq
    have hneg : ∑ s : Fin n → Bool, branchWeight w s * (matEntropy (τ s) - matEntropy (partialTraceA (τ s))) =
        -(∑ s : Fin n → Bool, branchWeight w s * (matEntropy (partialTraceA (τ s)) - matEntropy (τ s))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hneg]
    linarith
  obtain ⟨m, dL, dM, eB, U, A, B, hU_l, hU_r, hdecomp⟩ :=
    hHjpw (Fin n → Bool) (2 ^ n) (2 ^ n) (branchWeight w) τ
      (fun s => branchWeight_pos hw_pos hw_lt1 s)
      (sum_branchWeight w n)
      (fun s => tauBranch_posSemidef N₀ N₁ rfl rfl n X s)
      (fun s => tauBranch_trace N₀ N₁ rfl rfl n hX s)
      hssa_eq
  -- Compute alternating sum `T` conjugated by `IU = I_R ⊗ U`
  let IU : Matrix (Fin (2 ^ n * 2 ^ n)) (Fin (2 ^ n * 2 ^ n)) ℂ :=
    kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) U
  let T : Matrix (Fin (2 ^ n * 2 ^ n)) (Fin (2 ^ n * 2 ^ n)) ℂ :=
    ∑ s : Fin n → Bool, ((-1 : ℂ) ^ (Finset.univ.filter (fun i => s i = true)).card) • τ s
  let ρR : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := Xᵀ * (Xᵀ)ᴴ
  let Zpow : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := kronPowerMat n fun _ => FiniteBlockOrdering.pauliZ
  let α : ℂ := (((g * (1 - 2 * p)) ^ n : ℝ) : ℂ)
  have hα_ne : α ≠ 0 := by
    have h1 : 0 < (g * (1 - 2 * p)) ^ n := pow_pos (mul_pos hg0 (by linarith)) n
    change (((g * (1 - 2 * p)) ^ n : ℝ) : ℂ) ≠ 0
    exact_mod_cast h1.ne'
  have hT_eq : T = α • kronMat ρR Zpow := alternating_sum_tauBranch hg0.le hg1.le hp0.le (by linarith) n X
  have hIUT_eq : IU * T * IUᴴ = α • kronMat ρR (U * Zpow * Uᴴ) := by
    rw [hT_eq, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    dsimp only [IU]
    rw [Bridge.kronMat_conjTranspose, Bridge.kronMat_mul, Bridge.kronMat_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  -- Define `C j = ∑ s, (-1)^|s| • B j s`
  let C : (j : Fin m) → Matrix (Fin (dM j)) (Fin (dM j)) ℂ := fun j =>
    ∑ s : Fin n → Bool, ((-1 : ℂ) ^ (Finset.univ.filter (fun i => s i = true)).card) • B j s
  have hIUT_block : ∀ (r₁ r₂ : Fin (2 ^ n)) (j₁ j₂ : Fin m)
      (l₁ : Fin (dL j₁)) (m₁ : Fin (dM j₁)) (l₂ : Fin (dL j₂)) (m₂ : Fin (dM j₂)),
      (IU * T * IUᴴ) (finProdFinEquiv (r₁, eB ⟨j₁, (l₁, m₁)⟩)) (finProdFinEquiv (r₂, eB ⟨j₂, (l₂, m₂)⟩)) =
      if h : j₁ = j₂ then
        A j₁ (finProdFinEquiv (r₁, l₁)) (finProdFinEquiv (r₂, h ▸ l₂)) * C j₁ m₁ (h ▸ m₂)
      else 0 := by
    intro r₁ r₂ j₁ j₂ l₁ m₁ l₂ m₂
    have hlin : IU * T * IUᴴ = ∑ s : Fin n → Bool,
        ((-1 : ℂ) ^ (Finset.univ.filter (fun i => s i = true)).card) • (IU * τ s * IUᴴ) := by
      dsimp only [T]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hlin]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hstep_dec : ∀ s : Fin n → Bool,
        (IU * τ s * IUᴴ) (finProdFinEquiv (r₁, eB ⟨j₁, (l₁, m₁)⟩)) (finProdFinEquiv (r₂, eB ⟨j₂, (l₂, m₂)⟩)) =
        if h : j₁ = j₂ then
          A j₁ (finProdFinEquiv (r₁, l₁)) (finProdFinEquiv (r₂, h ▸ l₂)) * B j₁ s m₁ (h ▸ m₂)
        else 0 := fun s => hdecomp s r₁ r₂ j₁ j₂ l₁ m₁ l₂ m₂
    simp_rw [hstep_dec]
    by_cases h : j₁ = j₂
    · subst h
      simp only [↓reduceDIte, C, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    · simp [h]
  -- Show `C j ≠ 0` for every `j` with `Nonempty (Fin (dL j))` and `Nonempty (Fin (dM j))`
  have hZpow_sq : Zpow * Zpow = 1 := by
    dsimp only [Zpow]
    rw [kronPowerMat_mul]
    have hZ2 : (fun _ : Fin n => FiniteBlockOrdering.pauliZ * FiniteBlockOrdering.pauliZ) =
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      funext _; ext a b; fin_cases a <;> fin_cases b <;>
        simp [FiniteBlockOrdering.pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hZ2, kronPowerMat_one]
  have hUZU_sq : (U * Zpow * Uᴴ) * (U * Zpow * Uᴴ) = 1 := by
    calc (U * Zpow * Uᴴ) * (U * Zpow * Uᴴ)
        = U * Zpow * (Uᴴ * U) * Zpow * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Zpow * Zpow) * Uᴴ := by rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hZpow_sq, Matrix.mul_one, hU_r]
  have htr_ρR : ρR.trace = 1 := by
    have h1 : ρR.trace = (X * Xᴴ).trace := by
      dsimp only [ρR]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
    rw [h1, ← hX, ρ.trace_one]
  have hC_ne_zero : ∀ (j : Fin m), Nonempty (Fin (dL j)) → Nonempty (Fin (dM j)) → C j ≠ 0 := by
    intro j ⟨l₀⟩ ⟨m₀⟩ hCj0
    -- Row `b₀ = eB ⟨j, (l₀, m₀)⟩` of `U * Zpow * Uᴴ` is identically `0`!
    let b₀ := eB ⟨j, (l₀, m₀)⟩
    have hrow0 : ∀ b : Fin (2 ^ n), (U * Zpow * Uᴴ) b₀ b = 0 := by
      intro b
      obtain ⟨⟨j₂, l₂, m₂⟩, hb⟩ := eB.surjective b
      rw [← hb]
      -- Take `Tr_R` of `IU * T * IUᴴ` at `(b₀, eB ⟨j₂, (l₂, m₂)⟩)`
      have htr_eq : ∑ r : Fin (2 ^ n),
          (IU * T * IUᴴ) (finProdFinEquiv (r, b₀)) (finProdFinEquiv (r, eB ⟨j₂, (l₂, m₂)⟩)) =
          α * (U * Zpow * Uᴴ) b₀ (eB ⟨j₂, (l₂, m₂)⟩) := by
        rw [hIUT_eq]
        simp only [Matrix.smul_apply, smul_eq_mul, kronMat_eq_reindex, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
        have h1 : (∑ r : Fin (2 ^ n), α * (ρR r r * (U * Zpow * Uᴴ) b₀ (eB ⟨j₂, (l₂, m₂)⟩))) =
            α * (∑ r : Fin (2 ^ n), ρR r r) * (U * Zpow * Uᴴ) b₀ (eB ⟨j₂, (l₂, m₂)⟩) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [h1]
        change α * ρR.trace * _ = _
        rw [htr_ρR, mul_one]
      have htr_zero : ∑ r : Fin (2 ^ n),
          (IU * T * IUᴴ) (finProdFinEquiv (r, b₀)) (finProdFinEquiv (r, eB ⟨j₂, (l₂, m₂)⟩)) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        dsimp only [b₀]
        rw [hIUT_block r r j j₂ l₀ m₀ l₂ m₂]
        by_cases h : j = j₂
        · subst h; simp [hCj0]
        · simp [h]
      rw [htr_zero] at htr_eq
      exact (mul_eq_zero.mp htr_eq.symm).resolve_left hα_ne
    -- Contradicts `(U * Zpow * Uᴴ) * (U * Zpow * Uᴴ) = 1` at `(b₀, b₀)`!
    have hdiag1 := congrFun (congrFun hUZU_sq b₀) b₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag1
    have hdiag0 : (∑ b : Fin (2 ^ n), (U * Zpow * Uᴴ) b₀ b * (U * Zpow * Uᴴ) b b₀) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [hrow0 b, zero_mul]
    rw [hdiag0] at hdiag1
    exact zero_ne_one hdiag1
  -- Cancel `C j` on every non-empty block using `kronecker_cancel_right`!
  have hA_prod : ∀ (j : Fin m), Nonempty (Fin (dL j)) → Nonempty (Fin (dM j)) →
      ∃ σj : Matrix (Fin (dL j)) (Fin (dL j)) ℂ,
        ∀ (r₁ r₂ : Fin (2 ^ n)) (l₁ l₂ : Fin (dL j)),
          A j (finProdFinEquiv (r₁, l₁)) (finProdFinEquiv (r₂, l₂)) = ρR r₁ r₂ * σj l₁ l₂ := by
    intro j hL hM
    let A' : Matrix (Fin (2 ^ n) × Fin (dL j)) (Fin (2 ^ n) × Fin (dL j)) ℂ :=
      fun p₁ p₂ => A j (finProdFinEquiv p₁) (finProdFinEquiv p₂)
    let U' : Matrix (Fin (dL j) × Fin (dM j)) (Fin (dL j) × Fin (dM j)) ℂ :=
      fun p₁ p₂ => α * (U * Zpow * Uᴴ) (eB ⟨j, p₁⟩) (eB ⟨j, p₂⟩)
    have heq : ∀ (r₁ r₂ : Fin (2 ^ n)) (l₁ l₂ : Fin (dL j)) (m₁ m₂ : Fin (dM j)),
        A' (r₁, l₁) (r₂, l₂) * C j m₁ m₂ = ρR r₁ r₂ * U' (l₁, m₁) (l₂, m₂) := by
      intro r₁ r₂ l₁ l₂ m₁ m₂
      have h1 := hIUT_block r₁ r₂ j j l₁ m₁ l₂ m₂
      simp only [↓reduceDIte] at h1
      have h2 := congrFun (congrFun hIUT_eq (finProdFinEquiv (r₁, eB ⟨j, (l₁, m₁)⟩)))
        (finProdFinEquiv (r₂, eB ⟨j, (l₂, m₂)⟩))
      rw [h1] at h2
      simp only [Matrix.smul_apply, smul_eq_mul, kronMat_eq_reindex, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply] at h2
      dsimp only [A', U']
      rw [h2]; ring
    exact kronecker_cancel_right A' (C j) ρR U' (hC_ne_zero j hL hM) heq
  -- Hence `IU * τ_{s₀} * IUᴴ = ρR ⊗ M_B` for `s₀ = fun _ => false`!
  let s₀ : Fin n → Bool := fun _ => false
  -- Construct `M_B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ` directly by `Tr_R (IU * τ s₀ * IUᴴ)`!
  -- Actually `M_B = partialTraceA (IU * τ s₀ * IUᴴ)` works cleanly because `Tr(ρR) = 1`!
  let MB : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := partialTraceA (IU * τ s₀ * IUᴴ)
  have hIU_prod : IU * τ s₀ * IUᴴ = kronMat ρR MB := by
    ext i₁ i₂
    obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i₁
    obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective i₂
    obtain ⟨⟨j₁, l₁, m₁⟩, rfl⟩ := eB.surjective b₁
    obtain ⟨⟨j₂, l₂, m₂⟩, rfl⟩ := eB.surjective b₂
    simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply]
    rw [hdecomp s₀ r₁ r₂ j₁ j₂ l₁ m₁ l₂ m₂]
    -- Evaluate `MB (eB ⟨j₁, (l₁, m₁)⟩) (eB ⟨j₂, (l₂, m₂)⟩)`
    have hMB_val : MB (eB ⟨j₁, (l₁, m₁)⟩) (eB ⟨j₂, (l₂, m₂)⟩) =
        ∑ r : Fin (2 ^ n), (IU * τ s₀ * IUᴴ)
          (finProdFinEquiv (r, eB ⟨j₁, (l₁, m₁)⟩)) (finProdFinEquiv (r, eB ⟨j₂, (l₂, m₂)⟩)) := by
      dsimp only [MB, partialTraceA]
      rw [Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : (⟨r.1 * 2 ^ n + (eB ⟨j₁, (l₁, m₁)⟩).1, by
          calc r.1 * 2 ^ n + (eB ⟨j₁, (l₁, m₁)⟩).1 < r.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left (eB ⟨j₁, (l₁, m₁)⟩).2 _
            _ = (r.1 + 1) * 2 ^ n := by ring
            _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ r.2⟩ : Fin (2 ^ n * 2 ^ n)) =
          finProdFinEquiv (r, eB ⟨j₁, (l₁, m₁)⟩) :=
        Fin.ext (by change r.1 * 2 ^ n + (eB ⟨j₁, (l₁, m₁)⟩).1 = (eB ⟨j₁, (l₁, m₁)⟩).1 + 2 ^ n * r.1; ring)
      have h2 : (⟨r.1 * 2 ^ n + (eB ⟨j₂, (l₂, m₂)⟩).1, by
          calc r.1 * 2 ^ n + (eB ⟨j₂, (l₂, m₂)⟩).1 < r.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left (eB ⟨j₂, (l₂, m₂)⟩).2 _
            _ = (r.1 + 1) * 2 ^ n := by ring
            _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ r.2⟩ : Fin (2 ^ n * 2 ^ n)) =
          finProdFinEquiv (r, eB ⟨j₂, (l₂, m₂)⟩) :=
        Fin.ext (by change r.1 * 2 ^ n + (eB ⟨j₂, (l₂, m₂)⟩).1 = (eB ⟨j₂, (l₂, m₂)⟩).1 + 2 ^ n * r.1; ring)
      rw [h1, h2]
    rw [hMB_val]
    have hdec_s0 : ∀ r : Fin (2 ^ n), (IU * τ s₀ * IUᴴ)
        (finProdFinEquiv (r, eB ⟨j₁, (l₁, m₁)⟩)) (finProdFinEquiv (r, eB ⟨j₂, (l₂, m₂)⟩)) =
        if h : j₁ = j₂ then
          A j₁ (finProdFinEquiv (r, l₁)) (finProdFinEquiv (r, h ▸ l₂)) * B j₁ s₀ m₁ (h ▸ m₂)
        else 0 := fun r => hdecomp s₀ r r j₁ j₂ l₁ m₁ l₂ m₂
    simp_rw [hdec_s0]
    by_cases h : j₁ = j₂
    · subst h
      simp only [↓reduceDIte]
      obtain ⟨σj, hσj⟩ := hA_prod j₁ ⟨l₁⟩ ⟨m₁⟩
      simp_rw [hσj]
      have hsum : (∑ r : Fin (2 ^ n), ρR r r * σj l₁ l₂ * B j₁ s₀ m₁ m₂) =
          ρR.trace * (σj l₁ l₂ * B j₁ s₀ m₁ m₂) := by
        simp only [Matrix.trace, Matrix.diag, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsum, htr_ρR, one_mul]; ring
    · simp [h]
  -- Unconjugate by `IU` to get `τ s₀ = kronMat ρR (Uᴴ * MB * U)`!
  have hτ0_prod : τ s₀ = kronMat ρR (Uᴴ * MB * U) := by
    have hIU_l : IUᴴ * IU = 1 := by
      dsimp only [IU]; rw [Bridge.kronMat_conjTranspose, Bridge.kronMat_mul, Matrix.conjTranspose_one,
        Matrix.one_mul, hU_l, Bridge.kronMat_one]
    calc τ s₀ = (IUᴴ * IU) * τ s₀ * (IUᴴ * IU) := by rw [hIU_l, Matrix.one_mul, Matrix.mul_one]
      _ = IUᴴ * (IU * τ s₀ * IUᴴ) * IU := by simp only [Matrix.mul_assoc]
      _ = IUᴴ * kronMat ρR MB * IU := by rw [hIU_prod]
      _ = kronMat ρR (Uᴴ * MB * U) := by
          dsimp only [IU]; rw [Bridge.kronMat_conjTranspose, Bridge.kronMat_mul, Bridge.kronMat_mul,
            Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  -- Note `τ s₀ = jointState (krausN N₀ n) X`!
  have hτ0_eq : τ s₀ = jointState (krausN N₀ n) X := rfl
  rw [hτ0_eq] at hτ0_prod
  -- By `product_output_implies_product_purification`, `|vecR X⟩⟨vecR X| = ρR ⊗ ρ.mat`!
  have hpur_prod := product_output_implies_product_purification hg0.le hg1 hp0.le (by linarith) n hX hτ0_prod
  -- Compare `Tr(ψ^2) = 1` with `Tr((ρR ⊗ ρ)^2) = (Tr(ρ^2))^2 < 1`!
  have hψ_tr2 : ((Matrix.vecMulVec (vecR X) (star (vecR X)) *
      Matrix.vecMulVec (vecR X) (star (vecR X))).trace).re = 1 := by
    have hnorm : ∑ i : Fin (2 ^ n * 2 ^ n), star (vecR X i) * vecR X i = 1 := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      have h1 : (∑ r : Fin (2 ^ n), ∑ b : Fin (2 ^ n),
          star (vecR X (finProdFinEquiv (r, b))) * vecR X (finProdFinEquiv (r, b))) = (X * Xᴴ).trace := by
        simp only [vecR, Equiv.symm_apply_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [h1, ← hX, ρ.trace_one]
    have hsq : Matrix.vecMulVec (vecR X) (star (vecR X)) * Matrix.vecMulVec (vecR X) (star (vecR X)) =
        Matrix.vecMulVec (vecR X) (star (vecR X)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      have h2 : (∑ k : Fin (2 ^ n * 2 ^ n), vecR X i * star (vecR X k) * (vecR X k * star (vecR X j))) =
          (vecR X i * star (vecR X j)) * ∑ k, star (vecR X k) * vecR X k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h2, hnorm, mul_one]
    rw [hsq]
    have htr1 : (Matrix.vecMulVec (vecR X) (star (vecR X))).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      have hcomm : (∑ i, vecR X i * star (vecR X i)) = ∑ i, star (vecR X i) * vecR X i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm, hnorm]
    rw [htr1]; simp
  have hprod_tr2 : ((kronMat ρR ρ.mat * kronMat ρR ρ.mat).trace).re =
      ((ρ.mat * ρ.mat).trace).re * ((ρ.mat * ρ.mat).trace).re := by
    rw [Bridge.kronMat_mul, kronMat_trace]
    have hρR2 : (ρR * ρR).trace = (ρ.mat * ρ.mat).trace := by
      dsimp only [ρR]
      rw [hX]
      have h1 : (Xᵀ * (Xᵀ)ᴴ) = (Xᴴ * X)ᵀ := by
        ext a b; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, mul_comm]
      rw [h1, ← Matrix.transpose_mul, Matrix.trace_transpose]
      calc (Xᴴ * X * (Xᴴ * X)).trace
          = (Xᴴ * (X * Xᴴ * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * Xᴴ * X * Xᴴ).trace := by rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
        _ = (X * Xᴴ * (X * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
    rw [hρR2]
    have him : ((ρ.mat * ρ.mat).trace).im = 0 := by
      have htr_re : (ρ.mat * ρ.mat).trace = star (ρ.mat * ρ.mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ρ.posSemidef.isHermitian.eq]
      have h := congrArg Complex.im htr_re
      simp at h; linarith
    rw [Complex.mul_re, him]; ring
  rw [hpur_prod, hprod_tr2] at hψ_tr2
  have htr_lt := trace_sq_lt_one_of_mixed (by positivity) ρ hmix
  have htr_nn : 0 ≤ ((ρ.mat * ρ.mat).trace).re := by
    have hpsd2 : (ρ.mat * ρ.mat).PosSemidef := by
      have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same ρ.mat
      rwa [Matrix.mul_one, ρ.posSemidef.isHermitian.eq] at h
    exact (Complex.le_def.mp hpsd2.trace_nonneg).1
  exact product_state_not_pure_of_mixed htr_nn htr_lt htr_nn htr_lt.le hψ_tr2

/-- **Theorem 1, Strict Value Ordering:** assuming `HjpwSsaEquality`,
if `0 < p < q ≤ 1/2`, `0 < g < 1`, `n ≥ 1`, and `Q_n(g, q) > 0`, then `Q_n(g, q) < Q_n(g, p)`. -/
theorem Qn_strict_antitone_p (hHjpw : HjpwSsaEquality) {n : ℕ} (hn : 0 < n) {g p q : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2)
    (hpos : 0 < Qn n g q) :
    Qn n g q < Qn n g p := by
  obtain ⟨ρ, hρ_opt⟩ := exists_maximizer_Qn hn (p := q) hg0.le hg1.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD_pos : 0 < 2 ^ n := by positivity
  have hIc_eq : Real.log 2 * coherentInfoN (gadcCh g q) n ρ / (n : ℝ) = Qn n g q := by
    linarith [mul_div_assoc (Real.log 2) (coherentInfoN (gadcCh g q) n ρ) (n : ℝ)]
  have hIc_pos : 0 < coherentInfoN (gadcCh g q) n ρ := by
    have : 0 < coherentInfoN (gadcCh g q) n ρ / (n : ℝ) := by nlinarith
    exact (div_pos_iff_of_pos_right hn').mp this
  -- `ρ` must be strictly mixed since pure states have `coherentInfoN = 0`!
  have hmix : sortedEigvals ρ.posSemidef.isHermitian ⟨0, hD_pos⟩ < 1 := by
    have hle1 : sortedEigvals ρ.posSemidef.isHermitian ⟨0, hD_pos⟩ ≤ 1 := by
      have h := ρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [ρ.trace_one] at h
      have h1 : ∑ j, ρ.posSemidef.isHermitian.eigenvalues j = 1 :=
        Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
      have hsum : ∑ j, sortedEigvals ρ.posSemidef.isHermitian j = 1 := by
        simpa [sortedEigvals] using
          (Equiv.sum_comp (sortPerm ρ.posSemidef.isHermitian) ρ.posSemidef.isHermitian.eigenvalues).trans h1
      exact hsum ▸ Finset.single_le_sum (fun j _ => ρ.posSemidef.eigenvalues_nonneg _) (Finset.mem_univ _)
    rcases eq_or_lt_of_le hle1 with hpure | hlt
    · exfalso; linarith [coherentInfoN_pure_eq_zero (gadcCh g q) n ρ hD_pos hpure]
    · exact hlt
  -- Apply `flagged_loss_pos_of_mixed`!
  let w := (q - p) / (1 - 2 * p)
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let N₀ := gadcChannel g p hg0.le hg1.le hp0.le (by linarith)
  let N₁ := gadcChannel g (1 - p) hg0.le hg1.le (by linarith) (by linarith)
  let Nq := gadcChannel g q hg0.le hg1.le (by linarith) (by linarith)
  have hstrict := flagged_loss_pos_of_mixed hHjpw hg0 hg1 hp0 hpq hq1 hn ρ hmix
  dsimp only at hstrict
  obtain ⟨X, hX⟩ := exists_mul_conjTranspose ρ.posSemidef
  rw [flaggedMix_coherentInfoN_eq hg0.le hg1.le hp0.le hpq hq1 n ρ hX] at hstrict
  have hbranch : ∀ s : Fin n → Bool,
      matEntropy (partialTraceA (tauBranch N₀ N₁ rfl rfl n X s)) -
        matEntropy (tauBranch N₀ N₁ rfl rfl n X s) ≤ (n : ℝ) * coherentInfoRegN N₀ n := by
    intro s
    let ρs : DensityMatrix (2 ^ n) :=
      ⟨bitflipUnitary n s * ρ.mat * (bitflipUnitary n s)ᴴ,
        ρ.posSemidef.mul_mul_conjTranspose_same (bitflipUnitary n s), by
        rw [Matrix.trace_mul_cycle, bitflipUnitary_conjTranspose, bitflipUnitary_self_mul,
          Matrix.one_mul, ρ.trace_one]⟩
    rw [branch_coherentInfo_eq_bitflip hg0.le hg1.le hp0.le (by linarith) n ρ hX s]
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
  have hlt_bits : coherentInfoN Nq n ρ < (n : ℝ) * coherentInfoRegN N₀ n := lt_of_lt_of_le hstrict havg
  rw [gadcCh_eq hg0.le hg1.le (by linarith) (by linarith)] at hIc_eq
  rw [Qn_eq_coherentInfoRegN hg0.le hg1.le hp0.le (by linarith), ← hIc_eq]
  rw [div_lt_iff₀ hn']
  nlinarith

/-- **Theorem 1, Strict Threshold Ordering:** assuming `HjpwSsaEquality`,
for `0 < p < q ≤ 1/2` and `n ≥ 1`, `0 < γ_n(q) < γ_n(p) < 1/2`. -/
theorem gammaN_strict_antitone_p (hHjpw : HjpwSsaEquality) {n : ℕ} (hn : 0 < n) {p q : ℝ}
    (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1 / 2) :
    0 < gammaN n q ∧ gammaN n q < gammaN n p ∧ gammaN n p < 1 / 2 := by
  have ⟨hγq0, hγq1⟩ := gammaN_pos_le_half hn (p := q) (by linarith) (by linarith)
  have ⟨hγp0, hγp1⟩ := gammaN_pos_le_half hn (p := p) hp0.le (by linarith)
  -- Helper: `gammaN n q' < gammaN n p'` for any `0 < p' < q' ≤ 1/2`
  have hstrict_pair : ∀ {p' q' : ℝ}, 0 < p' → p' < q' → q' ≤ 1 / 2 → gammaN n q' < gammaN n p' := by
    intro p' q' hp'0 hp'q' hq'1
    have ⟨hγ0, hγ1⟩ := gammaN_pos_le_half hn (by linarith : 0 ≤ q') (by linarith)
    obtain ⟨ρ, hmix, hzero⟩ := lemma1_mixed_at_threshold hn (by linarith : 0 < q') hq'1
    let g := gammaN n q'
    have hg1 : g < 1 := by linarith
    let w := (q' - p') / (1 - 2 * p')
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let N₀ := gadcChannel g p' hγ0.le hg1.le hp'0.le (by linarith)
    let N₁ := gadcChannel g (1 - p') hγ0.le hg1.le (by linarith) (by linarith)
    let Nq' := gadcChannel g q' hγ0.le hg1.le (by linarith) (by linarith)
    have hstrict := flagged_loss_pos_of_mixed hHjpw hγ0 hg1 hp'0 hp'q' hq'1 hn ρ hmix
    dsimp only at hstrict
    rw [gadcCh_eq hγ0.le hg1.le (by linarith) (by linarith)] at hzero
    rw [hzero] at hstrict
    obtain ⟨X, hX⟩ := exists_mul_conjTranspose ρ.posSemidef
    rw [flaggedMix_coherentInfoN_eq hγ0.le hg1.le hp'0.le hp'q' hq'1 n ρ hX] at hstrict
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hbranch : ∀ s : Fin n → Bool,
        matEntropy (partialTraceA (tauBranch N₀ N₁ rfl rfl n X s)) -
          matEntropy (tauBranch N₀ N₁ rfl rfl n X s) ≤ (n : ℝ) * coherentInfoRegN N₀ n := by
      intro s
      let ρs : DensityMatrix (2 ^ n) :=
        ⟨bitflipUnitary n s * ρ.mat * (bitflipUnitary n s)ᴴ,
          ρ.posSemidef.mul_mul_conjTranspose_same (bitflipUnitary n s), by
          rw [Matrix.trace_mul_cycle, bitflipUnitary_conjTranspose, bitflipUnitary_self_mul,
            Matrix.one_mul, ρ.trace_one]⟩
      rw [branch_coherentInfo_eq_bitflip hγ0.le hg1.le hp'0.le (by linarith) n ρ hX s]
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
    have hreg_pos : 0 < coherentInfoRegN N₀ n := by nlinarith
    have hQn_pos : 0 < Qn n g p' := by
      rw [Qn_eq_coherentInfoRegN hγ0.le hg1.le hp'0.le (by linarith)]
      exact mul_pos (Real.log_pos (by norm_num)) hreg_pos
    exact (Qn_pos_iff_lt_gammaN hn hp'0.le (by linarith) hγ0.le hg1.le).mp hQn_pos
  refine ⟨hγq0, hstrict_pair hp0 hpq hq1, ?_⟩
  have hlt := hstrict_pair (half_pos hp0) (half_lt_self hp0) (by linarith)
  have ⟨_, hle_half⟩ := gammaN_pos_le_half hn (half_pos hp0).le (by linarith)
  exact lt_of_lt_of_le hlt hle_half

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem1Strict
