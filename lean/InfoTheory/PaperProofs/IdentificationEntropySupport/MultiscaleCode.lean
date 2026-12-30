import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.PaperProofs.IdentificationEntropySupport.MetricPartition
import InfoTheory.PaperProofs.IdentificationEntropySupport.TreeExtraction
import InfoTheory.PaperProofs.IdentificationEntropySupport.Regularization
import InfoTheory.PaperProofs.IdentificationEntropySupport.Tests

/-!
# Multiscale Tree Codes for Classical and Quantum Identification

This module assembles the multiscale CKR partition (`MetricPartition.lean`), the inductive
tree extraction (`TreeExtraction.lean`), regularization (`Regularization.lean`), and the
Bernstein + quantum spectral cutoff tests (`Tests.lean`) into:
- `multiscale_tree_from_regularized`: abstract tree extraction with leaf uniqueness,
  level separation, and `O(n log L)` word-count retention.
- `classical_multiscale_code`: constructs a `ClassicalSetIdCode` (using ordinary measurable
  sets!) on any product of `t`-separated coordinate alphabets `S i` with `|S i| ≤ m^B'`.
- `quantum_multiscale_code`: constructs a `QuantumIdCode` on any product of `t`-separated
  coordinate alphabets `S i` with `|S i| ≤ m^B'`.
-/

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory

namespace InfoTheory.PaperProofs.IdentificationEntropy

section ElementaryBounds

lemma classicalHellinger_sq_eq {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    classicalHellinger μ ν ^ 2 = classicalHellingerSq μ ν :=
  Real.sq_sqrt (classicalHellingerSq_nonneg μ ν)

lemma classicalHellinger_sq {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    classicalHellinger μ ν ^ 2 = 2 - 2 * classicalAffinity μ ν :=
  classicalHellinger_sq_eq μ ν

lemma quantumHellinger_sq_eq {d : ℕ} (ρ σ : InfoTheory.DensityMatrix d) :
    quantumHellinger ρ σ ^ 2 = quantumHellingerSq ρ σ :=
  Real.sq_sqrt (by rw [quantumHellingerSq_eq_hsNorm_sq]; exact sq_nonneg _)

lemma quantumHellinger_sq {d : ℕ} (ρ σ : InfoTheory.DensityMatrix d) :
    quantumHellinger ρ σ ^ 2 = 2 - 2 * quantumAffinity ρ σ :=
  quantumHellinger_sq_eq ρ σ

/-- For any `k ≥ 1` and `L ≥ 0`, `(L / k)^k ≤ exp L`. -/
lemma div_pow_le_exp {L : ℝ} (hL : 0 ≤ L) (k : ℕ) (hk : 0 < k) :
    (L / (k : ℝ)) ^ k ≤ Real.exp L := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : L / (k : ℝ) ≤ Real.exp (L / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (L / (k : ℝ))]
  calc
    (L / (k : ℝ)) ^ k ≤ (Real.exp (L / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (div_nonneg hL hk_pos.le) h1 k
    _ = Real.exp ((k : ℝ) * (L / (k : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp L := by congr 1; field_simp [hk_pos.ne']

/-- For `L ≥ 1`, `log L ≤ 2 * √L`. -/
lemma log_le_two_sqrt {L : ℝ} (hL : 1 ≤ L) : Real.log L ≤ 2 * Real.sqrt L := by
  have hsq_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 := Real.log_le_sub_one_of_pos hsq_pos
  have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
    rw [Real.log_sqrt (by linarith : 0 ≤ L)]; ring
  linarith

/-- For `m ≥ exp L` with `L ≥ 100`, `(1 - m⁻⁴)⁻ⁿ ≤ exp (2 s / m³)` (eq. (5) in `main.tex`). -/
lemma transfer_factor_le_exp {n : ℕ} {s : ℝ} (hs : 0 < s)
    (hm : Real.exp 10 ≤ (n : ℝ) / s) :
    ((1 - ((n : ℝ) / s) ^ (-4 : ℤ)) ^ n)⁻¹ ≤ Real.exp (2 * s / ((n : ℝ) / s) ^ 3) := by
  set m : ℝ := (n : ℝ) / s
  have hm_ge : Real.exp 10 ≤ m := hm
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos 10) hm_ge
  have hm_ge2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    exact le_trans h1 hm_ge
  have hu0 : 0 ≤ m ^ (-4 : ℤ) := by positivity
  have hu1 : m ^ (-4 : ℤ) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_ofNat]
    have h1 : (2 : ℝ) ≤ m ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hm_ge2 4
      linarith
    rw [inv_le_comm₀ (pow_pos hm_pos 4) (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num; exact h1
  -- `1 - u ≥ exp (-2 u)` for `0 ≤ u ≤ 1/2`.
  have h1u : Real.exp (-2 * m ^ (-4 : ℤ)) ≤ 1 - m ^ (-4 : ℤ) := by
    have h := Real.add_one_le_exp (2 * m ^ (-4 : ℤ))
    have hmul : (1 - m ^ (-4 : ℤ)) * Real.exp (2 * m ^ (-4 : ℤ)) ≥ 1 := by
      have h1 : (1 - m ^ (-4 : ℤ)) * (1 + 2 * m ^ (-4 : ℤ)) =
          1 + m ^ (-4 : ℤ) * (1 - 2 * m ^ (-4 : ℤ)) := by ring
      have h2 : 1 ≤ (1 - m ^ (-4 : ℤ)) * (1 + 2 * m ^ (-4 : ℤ)) := by nlinarith
      exact le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hexp_pos : 0 < Real.exp (2 * m ^ (-4 : ℤ)) := Real.exp_pos _
    have hdiv := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-2 * m ^ (-4 : ℤ))).le
    rw [mul_assoc, ← Real.exp_add, show 2 * m ^ (-4 : ℤ) + -2 * m ^ (-4 : ℤ) = 0 by ring,
      Real.exp_zero, mul_one, one_mul] at hdiv
    exact hdiv
  have hpow : Real.exp (-2 * (n : ℝ) * m ^ (-4 : ℤ)) ≤ (1 - m ^ (-4 : ℤ)) ^ n := by
    calc
      Real.exp (-2 * (n : ℝ) * m ^ (-4 : ℤ))
        = Real.exp ((n : ℝ) * (-2 * m ^ (-4 : ℤ))) := by congr 1; ring
      _ = (Real.exp (-2 * m ^ (-4 : ℤ))) ^ n := Real.exp_nat_mul _ n
      _ ≤ (1 - m ^ (-4 : ℤ)) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1u n
  have hinv := inv_anti₀ (Real.exp_pos _) hpow
  rw [← Real.exp_neg] at hinv
  refine le_trans hinv (Real.exp_le_exp.mpr ?_)
  have hn_eq : (n : ℝ) = m * s := by simp only [m]; field_simp [hs.ne']
  rw [zpow_neg, zpow_ofNat, hn_eq]
  have : -(-2 * (m * s) * (m ^ 4)⁻¹) = 2 * s / m ^ 3 := by field_simp [hm_pos.ne']
  linarith

end ElementaryBounds

section MultiscaleTreeAssembly

variable {X : Type*}

/-- Explicit threshold `L₀` for `L = log m` so that all multiscale tree inequalities hold. -/
noncomputable def treeLogThreshold (B' C₁ : ℝ) : ℝ :=
  max (max (17 ^ 17 : ℝ) ((150 * B') ^ 2)) (max (100 * C₁) 100)

set_option maxHeartbeats 800000 in
/-- Abstract multiscale tree extraction on regularized coordinate sets `S i` (Section IV-C):
given `n, s` (`1 ≤ s`), `m = n / s` with `L = log m ≥ treeLogThreshold B' C₁`, `t = L^10 / √m`,
nonempty coordinate sets `S i` with `|S i| ≤ m^B'`, regularized metrics `h_reg i` (with
`h_reg i x y ≤ √2` and `(t/2)`-separation on `S i`), and coordinate divergences `D_reg i`
satisfying `h_reg i x y ^ 2 ≤ D_reg i x y ≤ 2 * C₁ * L`:
returns `J ≥ 1`, `codeWords ⊆ ∏_i S i`, ancestor centers `center`, and cluster IDs `clusterId`
with all properties needed for classical and quantum multiscale testing. -/
theorem multiscale_tree_from_regularized
    {n : ℕ} {s B' C₁ : ℝ} (hs : 1 ≤ s) (hB' : 1 ≤ B') (hC₁ : 1 ≤ C₁)
    (hm_large : Real.exp (treeLogThreshold B' C₁) ≤ (n : ℝ) / s)
    (S : Fin n → Finset X) (hS_ne : ∀ i, (S i).Nonempty)
    (hS_card : ∀ i, ((S i).card : ℝ) ≤ ((n : ℝ) / s) ^ B')
    (h_reg : Fin n → X → X → ℝ)
    (h_nn : ∀ i x y, 0 ≤ h_reg i x y)
    (h_self : ∀ i x, h_reg i x x = 0)
    (h_symm : ∀ i x y, h_reg i x y = h_reg i y x)
    (h_tri : ∀ i x y z, h_reg i x z ≤ h_reg i x y + h_reg i y z)
    (h_le_sqrt2 : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, h_reg i x y ≤ Real.sqrt 2)
    (h_sep : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y →
      ((Real.log ((n : ℝ) / s)) ^ 10 / Real.sqrt ((n : ℝ) / s)) / 2 ≤ h_reg i x y)
    (D_reg : Fin n → X → X → ℝ)
    (hD_ge : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, h_reg i x y ^ 2 ≤ D_reg i x y)
    (hD_le : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, D_reg i x y ≤ 2 * C₁ * Real.log ((n : ℝ) / s)) :
    let m := (n : ℝ) / s
    let L := Real.log m
    ∃ (J : ℕ) (codeWords : Finset (Fin n → X))
      (center : (Fin n → X) → Fin J → (Fin n → X)),
      1 ≤ J ∧
      (J : ℝ) ≤ Real.log L / Real.log 2 + 2 ∧
      (∀ j : Fin J, 2 * L ^ 8 * Real.sqrt s < treeRadius n s L j.1) ∧
      codeWords.Nonempty ∧
      (∀ x ∈ codeWords, ∀ i, x i ∈ S i) ∧
      (∀ x ∈ codeWords, ∀ j : Fin J, ∀ i, center x j i ∈ S i) ∧
      (∀ x ∈ codeWords, ∀ j : Fin J,
        wordDistSq h_reg x (center x j) ≤ treeRadius n s L j.1 ^ 2) ∧
      (∀ x ∈ codeWords, ∀ y ∈ codeWords, x ≠ y →
        ∃ j : Fin J,
          center x j = center y j ∧
          |wordDiv D_reg (center x j) x - wordDiv D_reg (center x j) y| ≤ 1 ∧
          wordDistSq h_reg y x ≤ treeRadius n s L j.1 ^ 2 ∧
          wordDistSq h_reg y (center x j) ≤ treeRadius n s L j.1 ^ 2 ∧
          L ^ 3 * Real.sqrt s * treeRadius n s L j.1 ≤ wordDistSq h_reg y x) ∧
      (1 / (n : ℝ)) * (∑ i : Fin n, Real.log ((S i).card : ℝ)) -
          (4 * (B' + 6)) * Real.log L ≤
        (1 / (n : ℝ)) * Real.log (codeWords.card : ℝ) := by
  classical
  set m : ℝ := (n : ℝ) / s
  set L : ℝ := Real.log m
  set t : ℝ := L ^ 10 / Real.sqrt m
  have hs_pos : 0 < s := by linarith
  have hL_ge_thresh : treeLogThreshold B' C₁ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hm_large
    rwa [Real.log_exp] at this
  have hL_ge100 : 100 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge_thresh
  have hL_ge_17 : (17 ^ 17 : ℝ) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge_thresh
  have hL_ge_B' : (150 * B') ^ 2 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge_thresh
  have hL_ge_C1 : 100 * C₁ ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge_thresh
  have hL_pos : 0 < L := by linarith
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos _) hm_large
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    have : m * s = (n : ℝ) := by simp only [m]; field_simp [hs_pos.ne']
    nlinarith
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_real
  have hm_le_n : m ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) hs
  have hL_le_m : L ≤ m := by linarith [Real.add_one_le_exp L, Real.exp_log hm_pos]
  have hL_le_n : L ≤ (n : ℝ) := le_trans hL_le_m hm_le_n
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hL_ge100)
    rwa [Real.log_exp] at this
  -- `L^16 < m` via `(L / 17)^17 < exp L = m`.
  have hL16_lt_m : L ^ 16 < m := by
    have hstrict : (L / 17) ^ 17 < m := by
      have hlt1 : L / 17 < Real.exp (L / 17) := by linarith [Real.add_one_le_exp (L / 17)]
      have hpow_lt : (L / 17) ^ 17 < (Real.exp (L / 17)) ^ 17 :=
        pow_lt_pow_left₀ hlt1 (by positivity) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow_lt
      have heq : ((17 : ℕ) : ℝ) * (L / 17) = L := by push_cast; ring
      rw [heq, Real.exp_log hm_pos] at hpow_lt
      exact hpow_lt
    have hle16 : L ^ 16 ≤ (L / 17) ^ 17 := by
      rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 17 ^ 17)]
      have hpow : L ^ 17 = L ^ 16 * L := by ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hL_ge_17 (pow_nonneg hL_pos.le 16)
    exact lt_of_le_of_lt hle16 hstrict
  -- Step 1: Tree depth `J` from `exists_tree_depth`.
  have hm_ge_e2 : Real.exp 2 ≤ (n : ℝ) / s :=
    le_trans (Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ L)) (by rw [Real.exp_log hm_pos])
  obtain ⟨J, hJ_le_log, hJ_stop, hJ_gt⟩ := exists_tree_depth hn_pos hs_pos hm_ge_e2
  have hJ_pos : 1 ≤ J := by
    by_contra hJ0
    have hJeq : J = 0 := by omega
    subst hJeq
    simp only [treeRadius] at hJ_stop
    -- `2 * √n ≤ 2 * L^8 * √s` contradicts `L^16 < m = n / s`!
    have hsq : Real.sqrt (n : ℝ) ≤ L ^ 8 * Real.sqrt s := by linarith
    have hsq2 : (n : ℝ) ≤ L ^ 16 * s := by
      have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq
      rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at h1
      have h2 : (L ^ 8 * Real.sqrt s) * (L ^ 8 * Real.sqrt s) = L ^ 16 * s := by
        calc
          (L ^ 8 * Real.sqrt s) * (L ^ 8 * Real.sqrt s)
            = (L ^ 8) ^ 2 * (Real.sqrt s * Real.sqrt s) := by ring
          _ = L ^ 16 * s := by rw [Real.mul_self_sqrt hs_pos.le]; ring
      linarith
    have hm_le : m ≤ L ^ 16 := by
      simp only [m]; exact (div_le_iff₀ hs_pos).mpr hsq2
    linarith
  -- Step 2: CKR multiscale padded partitions at each coordinate `i : Fin n`.
  let a : Fin J → ℝ := fun j => treeRadius n s L (j.1 + 1) / Real.sqrt (n : ℝ)
  let b : Fin J → ℝ := fun j => a j / L ^ 2
  have ha_pos : ∀ j : Fin J, 0 < a j := fun j =>
    div_pos (treeRadius_pos hn_pos hs_pos hL_pos (j.1 + 1)) (Real.sqrt_pos.mpr hn_pos_real)
  have hb_pos : ∀ j : Fin J, 0 < b j := fun j => div_pos (ha_pos j) (pow_pos hL_pos 2)
  have hba : ∀ j : Fin J, b j < a j / 4 := fun j => by
    simp only [b]
    exact div_lt_div_of_pos_left (ha_pos j) (by norm_num) (by nlinarith)
  -- Expected failure fraction bound `∑_j 8 * (b j / a j) * log |S i| ≤ 1/2`.
  have hJ_le_4logL : (J : ℝ) ≤ 4 * Real.log L := by
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : Real.log L / Real.log 2 ≤ 2 * Real.log L := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      nlinarith
    linarith
  have hsum_fail : ∀ i : Fin n,
      ∑ j : Fin J, 8 * (b j / a j) * Real.log ((S i).card : ℝ) ≤ 1 / 2 := by
    intro i
    have hcard_pos : (0 : ℝ) < ((S i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hS_ne i))
    have hlog_le : Real.log ((S i).card : ℝ) ≤ B' * L := by
      calc
        Real.log ((S i).card : ℝ) ≤ Real.log (m ^ B') := Real.log_le_log hcard_pos (hS_card i)
        _ = B' * L := Real.log_rpow hm_pos B'
    have hratio : ∀ j : Fin J, b j / a j = 1 / L ^ 2 := fun j => by
      simp only [b]; field_simp [(ha_pos j).ne', hL_pos.ne']
    have hlogL_sqrt : Real.log L ≤ 2 * Real.sqrt L := log_le_two_sqrt (by linarith)
    have hsqrtL_ge : 150 * B' ≤ Real.sqrt L := by
      have h1 := Real.sqrt_le_sqrt hL_ge_B'
      rwa [Real.sqrt_sq (by positivity)] at h1
    calc
      ∑ j : Fin J, 8 * (b j / a j) * Real.log ((S i).card : ℝ)
        = (J : ℝ) * (8 * (1 / L ^ 2) * Real.log ((S i).card : ℝ)) := by
            simp_rw [hratio]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (4 * Real.log L) * (8 * (1 / L ^ 2) * (B' * L)) := by
            refine mul_le_mul hJ_le_4logL ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 32 * B' * Real.log L / L := by field_simp [hL_pos.ne']; ring
      _ ≤ 32 * B' * (2 * Real.sqrt L) / L := by
            refine div_le_div_of_nonneg_right ?_ hL_pos.le
            exact mul_le_mul_of_nonneg_left hlogL_sqrt (by positivity)
      _ = 64 * B' / Real.sqrt L := by
            have hsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
            conv_lhs => arg 2; rw [hsq]
            field_simp [(Real.sqrt_pos.mpr hL_pos).ne']; ring
      _ ≤ 1 / 2 := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr hL_pos)]
            linarith
  -- Construct `S' i ⊆ S i` and `part i j : X → X` mapping `S' i → S' i` at each coordinate `i`.
  have hcoord_part : ∀ i : Fin n,
      ∃ (S'i : Finset X) (parti : Fin J → X → X),
        S'i ⊆ S i ∧
        ((S i).card : ℝ) / 2 ≤ (S'i.card : ℝ) ∧
        (∀ j, ∀ x ∈ S'i, parti j x ∈ S'i) ∧
        (∀ j, ∀ x ∈ S'i, ∀ y ∈ S'i, parti j x = parti j y → h_reg i x y ≤ a j) ∧
        (∀ j, ∀ x ∈ S'i, ∀ y ∈ S'i, parti j x ≠ parti j y → b j < h_reg i x y) := by
    intro i
    -- Equip `Subtype (· ∈ S i)` with the `MetricSpace` induced by `h_reg i`.
    letI : MetricSpace {x : X // x ∈ S i} :=
      { dist := fun u v => h_reg i u.1 v.1
        dist_self := fun u => h_self i u.1
        dist_comm := fun u v => h_symm i u.1 v.1
        dist_triangle := fun u v w => h_tri i u.1 v.1 w.1
        eq_of_dist_eq_zero := fun {u v} h0 => by
          by_contra hne
          have hne_val : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
          have hsep := h_sep i u.1 u.2 v.1 v.2 hne_val
          have ht_pos : 0 < t / 2 := by positivity
          linarith }
    haveI : Nonempty {x : X // x ∈ S i} := ⟨⟨(hS_ne i).choose, (hS_ne i).choose_spec⟩⟩
    have hcard_eq : Fintype.card {x : X // x ∈ S i} = (S i).card := Fintype.card_coe (S i)
    have hsum_i : ∑ j : Fin J, 8 * (b j / a j) * Real.log (Fintype.card {x : X // x ∈ S i} : ℝ) ≤ 1 / 2 := by
      rw [hcard_eq]; exact hsum_fail i
    obtain ⟨part_sub, S'_sub, hcard_sub, hdiam_sub, hpad_sub⟩ :=
      exists_multiscale_padded_partitions a b ha_pos hb_pos hba hsum_i
    let S'i : Finset X := S'_sub.image Subtype.val
    have hS'i_sub : S'i ⊆ S i := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact u.2
    have hS'i_card : S'i.card = S'_sub.card :=
      Finset.card_image_of_injective S'_sub Subtype.val_injective
    -- Map each `x ∈ S'i` to a canonical representative in `S'i` with the same `part_sub j` value.
    let fiber (j : Fin J) (x : X) : Set X :=
      {z | z ∈ S'i ∧ ∃ (hz : z ∈ S i) (hx' : x ∈ S i), part_sub j ⟨z, hz⟩ = part_sub j ⟨x, hx'⟩}
    have hfiber_ne : ∀ j, ∀ x ∈ S'i, (fiber j x).Nonempty := fun j x hx =>
      ⟨x, hx, hS'i_sub hx, hS'i_sub hx, rfl⟩
    let parti' : Fin J → X → X := fun j x =>
      if hx : x ∈ S'i then (hfiber_ne j x hx).choose else x
    have hparti'_iff : ∀ j, ∀ x (hx : x ∈ S'i), ∀ y (hy : y ∈ S'i),
        (parti' j x = parti' j y ↔ part_sub j ⟨x, hS'i_sub hx⟩ = part_sub j ⟨y, hS'i_sub hy⟩) := by
      intro j x hx y hy
      constructor
      · intro heq
        have hx_spec := (hfiber_ne j x hx).choose_spec
        have hy_spec := (hfiber_ne j y hy).choose_spec
        simp only [parti', hx, hy, ↓reduceDIte] at heq
        rcases hx_spec with ⟨_, hzx, _, hpx⟩
        rcases hy_spec with ⟨_, hzy, _, hpy⟩
        rw [← hpx, ← hpy]
        congr 1; exact Subtype.ext heq
      · intro hp_eq
        have hfib_eq : fiber j x = fiber j y := by
          ext z
          simp only [fiber, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hz, hzS, _, hp⟩; exact ⟨hz, hzS, hS'i_sub hy, hp.trans hp_eq⟩
          · rintro ⟨hz, hzS, _, hp⟩; exact ⟨hz, hzS, hS'i_sub hx, hp.trans hp_eq.symm⟩
        simp only [parti', hx, hy, ↓reduceDIte]
        congr 1; exact congrArg Membership.mem hfib_eq
    refine ⟨S'i, parti', hS'i_sub, ?_, ?_, ?_, ?_⟩
    · rw [hS'i_card, ← hcard_eq]; exact hcard_sub
    · intro j x hx
      simp only [parti', hx, ↓reduceDIte]
      exact (hfiber_ne j x hx).choose_spec.1
    · intro j x hx y hy heq
      have hp := (hparti'_iff j x hx y hy).mp heq
      exact hdiam_sub j ⟨x, hS'i_sub hx⟩ ⟨y, hS'i_sub hy⟩ hp
    · intro j x hx y hy hne
      have hp : part_sub j ⟨x, hS'i_sub hx⟩ ≠ part_sub j ⟨y, hS'i_sub hy⟩ :=
        fun h => hne ((hparti'_iff j x hx y hy).mpr h)
      have hx_sub : (⟨x, hS'i_sub hx⟩ : {u : X // u ∈ S i}) ∈ S'_sub := by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact hu
      have hy_sub : (⟨y, hS'i_sub hy⟩ : {u : X // u ∈ S i}) ∈ S'_sub := by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        exact hu
      exact hpad_sub j ⟨x, hS'i_sub hx⟩ hx_sub ⟨y, hS'i_sub hy⟩ hy_sub hp
  choose S' part hS'_sub hS'_half hpart_mem hpart_diam hpart_sep using hcoord_part
  have hS'_ne : ∀ i, (S' i).Nonempty := fun i => by
    rw [← Finset.card_pos]
    have h1 : (0 : ℝ) < ((S i).card : ℝ) / 2 := by
      have : (0 : ℝ) < ((S i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hS_ne i))
      linarith
    exact Nat.cast_pos.mp (lt_of_lt_of_le h1 (hS'_half i))
  -- Step 3: Inductive multiscale tree extraction (`exists_multiscale_tree`).
  set K_max : ℕ := max 1 (Nat.floor (m ^ B'))
  set dH : ℕ := Nat.ceil ((n : ℝ) / L)
  have hK1 : 1 ≤ K_max := le_max_left _ _
  have hS'_card : ∀ i, (S' i).card ≤ K_max := fun i => by
    have h1 : (S' i).card ≤ (S i).card := Finset.card_le_card (hS'_sub i)
    have h2 : (S i).card ≤ Nat.floor (m ^ B') := Nat.le_floor (hS_card i)
    exact le_trans (le_trans h1 h2) (le_max_right _ _)
  have hD_bounds : ∀ i, ∀ x ∈ S' i, ∀ y ∈ S' i, 0 ≤ D_reg i x y ∧ D_reg i x y ≤ 2 * C₁ * L :=
    fun i x hx y hy =>
      ⟨le_trans (sq_nonneg _) (hD_ge i x (hS'_sub i hx) y (hS'_sub i hy)),
       hD_le i x (hS'_sub i hx) y (hS'_sub i hy)⟩
  obtain ⟨codeWords, center, clusterId, hcw_sub, hcen_sub, hbin, hroot, hagree, hcagree, hsep_ham, hcard_ret⟩ :=
    exists_multiscale_tree (dH := dH) (by positivity : 0 ≤ 2 * C₁ * L) hK1 S' hS'_ne hS'_card part hpart_mem D_reg hD_bounds
  -- Helper: within level `j` cluster, `wordDistSq h_reg u v ≤ treeRadius n s L j ^ 2`.
  have hdiam_level : ∀ (u v : Fin n → X) (hu : ∀ i, u i ∈ S' i) (hv : ∀ i, v i ∈ S' i) (j : Fin J),
      (∀ (j' : ℕ) (hj' : j' + 1 = j.1), ∀ i, part i ⟨j', by omega⟩ (u i) = part i ⟨j', by omega⟩ (v i)) →
      wordDistSq h_reg u v ≤ treeRadius n s L j.1 ^ 2 := by
    intro u v hu hv j hprev
    cases hj : j.1 with
    | zero =>
      simp only [treeRadius, wordDistSq]
      calc
        ∑ i : Fin n, h_reg i (u i) (v i) ^ 2
          ≤ ∑ _i : Fin n, (Real.sqrt 2) ^ 2 :=
              Finset.sum_le_sum fun i _ =>
                pow_le_pow_left₀ (h_nn i _ _) (h_le_sqrt2 i _ (hS'_sub i (hu i)) _ (hS'_sub i (hv i))) 2
        _ = (n : ℝ) * 2 := by
              rw [Real.sq_sqrt (by norm_num), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
    | succ j' =>
      have hag := hprev j' hj.symm
      simp only [wordDistSq]
      calc
        ∑ i : Fin n, h_reg i (u i) (v i) ^ 2
          ≤ ∑ _i : Fin n, (a ⟨j', by omega⟩) ^ 2 :=
              Finset.sum_le_sum fun i _ =>
                pow_le_pow_left₀ (h_nn i _ _) (hpart_diam i ⟨j', by omega⟩ (u i) (hu i) (v i) (hv i) (hag i)) 2
        _ = (n : ℝ) * (treeRadius n s L (j' + 1) / Real.sqrt (n : ℝ)) ^ 2 := by
              simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = treeRadius n s L (j' + 1) ^ 2 := by
              rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
              field_simp [hn_pos_real.ne']
  -- Leaf uniqueness: distinct words in `codeWords` cannot share `clusterId · (Fin.last J)`.
  have hleaf_inj : ∀ x ∈ codeWords, ∀ y ∈ codeWords,
      clusterId x (Fin.last J) = clusterId y (Fin.last J) → x = y := by
    intro x hx y hy heq
    let jlast : Fin J := ⟨J - 1, by omega⟩
    have hsucc_eq : jlast.succ = Fin.last J := Fin.ext (by simp [jlast]; omega)
    rw [← hsucc_eq] at heq
    have hag := hagree x hx y hy jlast heq
    funext i
    by_contra hne
    have hdist_le : h_reg i (x i) (y i) ≤ a jlast :=
      hpart_diam i jlast (x i) (hcw_sub x hx i) (y i) (hcw_sub y hy i) (hag i)
    have ha_last : a jlast ≤ 2 * L ^ 8 / Real.sqrt m := by
      have hj1 : jlast.1 + 1 = J := by simp [jlast]; omega
      simp only [a, hj1]
      calc
        treeRadius n s L J / Real.sqrt (n : ℝ)
          ≤ (2 * L ^ 8 * Real.sqrt s) / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_right hJ_stop (Real.sqrt_nonneg _)
        _ = 2 * L ^ 8 / Real.sqrt m := by
              have hsq : Real.sqrt m = Real.sqrt (n : ℝ) / Real.sqrt s := Real.sqrt_div (Nat.cast_nonneg n) s
              rw [hsq]; field_simp [(Real.sqrt_pos.mpr hn_pos_real).ne', (Real.sqrt_pos.mpr hs_pos).ne']
    have hsep_xy := h_sep i (x i) (hS'_sub i (hcw_sub x hx i)) (y i) (hS'_sub i (hcw_sub y hy i)) hne
    have hlt : 2 * L ^ 8 / Real.sqrt m < (L ^ 10 / Real.sqrt m) / 2 := by
      have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
      rw [div_div, div_lt_div_iff₀ hsq_pos (by positivity)]
      have hL8_pos : 0 < L ^ 8 := pow_pos hL_pos 8
      have hL2 : 4 < L ^ 2 := by nlinarith
      have h1 : 4 * L ^ 8 < L ^ 10 := by
        calc 4 * L ^ 8 < L ^ 2 * L ^ 8 := by nlinarith
        _ = L ^ 10 := by ring
      nlinarith
    linarith
  -- Word count retention: prove `codeWords.Nonempty` and the `log` lower bound.
  have hprod_S'_pos : 0 < ∏ i : Fin n, (S' i).card :=
    Finset.prod_pos fun i _ => Finset.card_pos.mpr (hS'_ne i)
  have hcw_pos : 0 < codeWords.card := by
    by_contra h0
    have hcard0 : codeWords.card = 0 := by omega
    rw [hcard0, mul_zero] at hcard_ret
    omega
  have hcw_ne : codeWords.Nonempty := Finset.card_pos.mp hcw_pos
  have hlog_ret :
      (1 / (n : ℝ)) * (∑ i : Fin n, Real.log ((S i).card : ℝ)) -
          (4 * (B' + 6)) * Real.log L ≤
        (1 / (n : ℝ)) * Real.log (codeWords.card : ℝ) := by
    -- `∏ |S i| ≤ 2^n * ∏ |S' i| ≤ 2^n * ((⌊n M_D⌋ + 1) * (2^n * K_max^dH + 1))^J * |codeWords|`.
    have hprod_S_le : (∏ i : Fin n, ((S i).card : ℝ)) ≤
        (2 : ℝ) ^ n * (∏ i : Fin n, ((S' i).card : ℝ)) := by
      have hprod_ind : ∀ s : Finset (Fin n),
          ∏ i ∈ s, ((S i).card : ℝ) ≤ ∏ i ∈ s, (2 * ((S' i).card : ℝ)) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (by linarith [hS'_half a]) ih (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            (by positivity)
      calc
        ∏ i : Fin n, ((S i).card : ℝ)
          ≤ ∏ i : Fin n, (2 * ((S' i).card : ℝ)) := hprod_ind Finset.univ
        _ = (2 : ℝ) ^ n * ∏ i : Fin n, ((S' i).card : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    set B_bins : ℕ := Nat.floor ((n : ℝ) * (2 * C₁ * L)) + 1
    set C_col : ℕ := 2 ^ n * K_max ^ dH + 1
    have hret_real : (∏ i : Fin n, ((S' i).card : ℝ)) ≤
        ((B_bins : ℝ) * (C_col : ℝ)) ^ J * (codeWords.card : ℝ) := by
      exact_mod_cast hcard_ret
    have hprod_le : (∏ i : Fin n, ((S i).card : ℝ)) ≤
        (2 : ℝ) ^ n * ((B_bins : ℝ) * (C_col : ℝ)) ^ J * (codeWords.card : ℝ) := by
      calc
        ∏ i : Fin n, ((S i).card : ℝ)
          ≤ (2 : ℝ) ^ n * ∏ i : Fin n, ((S' i).card : ℝ) := hprod_S_le
        _ ≤ (2 : ℝ) ^ n * (((B_bins : ℝ) * (C_col : ℝ)) ^ J * (codeWords.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hret_real (by positivity)
        _ = (2 : ℝ) ^ n * ((B_bins : ℝ) * (C_col : ℝ)) ^ J * (codeWords.card : ℝ) := by ring
    have hprod_S_pos : 0 < ∏ i : Fin n, ((S i).card : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hS_ne i))
    have hlog_ineq : ∑ i : Fin n, Real.log ((S i).card : ℝ) ≤
        (n : ℝ) * Real.log 2 + (J : ℝ) * (Real.log (B_bins : ℝ) + Real.log (C_col : ℝ)) +
        Real.log (codeWords.card : ℝ) := by
      have hB_pos : (0 : ℝ) < (B_bins : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hC_pos : (0 : ℝ) < (C_col : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hcw_pos_r : (0 : ℝ) < (codeWords.card : ℝ) := Nat.cast_pos.mpr hcw_pos
      have h1 := Real.log_le_log hprod_S_pos hprod_le
      rw [Real.log_prod (fun i _ => (Nat.cast_pos.mpr (Finset.card_pos.mpr (hS_ne i))).ne'),
        Real.log_mul (by positivity) hcw_pos_r.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_mul hB_pos.ne' hC_pos.ne'] at h1
      linarith
    -- Bound `log B_bins ≤ 2 * n` and `log C_col ≤ (B' + 3) * n`.
    have hlogB_le : Real.log (B_bins : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (B_bins : ℝ) ≤ (n : ℝ) * (2 * C₁ * L) + 1 := by
        simp only [B_bins]; push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * (2 * C₁ * L))]
      have h2 : (n : ℝ) * (2 * C₁ * L) + 1 ≤ Real.exp (2 * (n : ℝ)) := by
        have hC1_le : 2 * C₁ * L ≤ L ^ 2 := by nlinarith only [hL_ge_C1, hL_pos]
        have h3 : (n : ℝ) * (2 * C₁ * L) + 1 ≤ (n : ℝ) ^ 3 + 1 := by
          have hmul : (n : ℝ) * (2 * C₁ * L) ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (le_trans hC1_le (pow_le_pow_left₀ hL_pos.le hL_le_n 2)) hn_pos_real.le
          have hpow : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by ring
          linarith only [hmul, hpow]
        have h4 : ((2 * (n : ℝ)) / 4) ^ 4 ≤ Real.exp (2 * (n : ℝ)) :=
          div_pow_le_exp (by positivity) 4 (by norm_num)
        -- `(n / 2)^4 = n^4 / 16 ≥ n^3 + 1` since `n ≥ m ≥ exp 100 ≥ 100`.
        have hn_ge100 : (100 : ℝ) ≤ (n : ℝ) := le_trans hL_ge100 hL_le_n
        have h5 : (n : ℝ) ^ 3 + 1 ≤ ((2 * (n : ℝ)) / 4) ^ 4 := by
          have heq : ((2 * (n : ℝ)) / 4) ^ 4 = (n : ℝ) ^ 3 * ((n : ℝ) / 16) := by ring
          rw [heq]
          have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hn_ge100])
          have hdiv_ge2 : (2 : ℝ) ≤ (n : ℝ) / 16 := by linarith only [hn_ge100]
          have hmul : (n : ℝ) ^ 3 * 2 ≤ (n : ℝ) ^ 3 * ((n : ℝ) / 16) :=
            mul_le_mul_of_nonneg_left hdiv_ge2 (by linarith only [hn3_ge1])
          linarith only [hn3_ge1, hmul]
        linarith only [h3, h4, h5]
      calc
        Real.log (B_bins : ℝ) ≤ Real.log (Real.exp (2 * (n : ℝ))) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) (le_trans h1 h2)
        _ = 2 * (n : ℝ) := Real.log_exp _
    have hlogC_le : Real.log (C_col : ℝ) ≤ (B' + 3) * (n : ℝ) := by
      have hK_le : (K_max : ℝ) ≤ m ^ B' := by
        have hmB_ge1 : 1 ≤ m ^ B' := Real.one_le_rpow (by linarith) (by linarith)
        simp only [K_max]; push_cast
        exact max_le hmB_ge1 (Nat.floor_le (by positivity))
      have hdH_le : (dH : ℝ) ≤ (n : ℝ) / L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h1 : (C_col : ℝ) ≤ 2 * ((2 : ℝ) ^ n * (K_max : ℝ) ^ dH) := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (K_max : ℝ) ^ dH := by
          have hK_ge1 : (1 : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast hK1
          have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          have : (1 : ℝ) ≤ (K_max : ℝ) ^ dH := one_le_pow₀ hK_ge1
          nlinarith
        simp only [C_col]; push_cast; linarith
      have hlogK : Real.log (K_max : ℝ) ≤ B' * L := by
        calc
          Real.log (K_max : ℝ) ≤ Real.log (m ^ B') :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < K_max)) hK_le
          _ = B' * L := Real.log_rpow hm_pos B'
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have := Real.log_le_log (by norm_num) h2e
        rwa [Real.log_exp] at this
      have hC_pos : (0 : ℝ) < (C_col : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hlog1 := Real.log_le_log hC_pos h1
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at hlog1
      have hdK : (dH : ℝ) * Real.log (K_max : ℝ) ≤ (B' + 1) * (n : ℝ) := by
        have h1' : (dH : ℝ) * Real.log (K_max : ℝ) ≤ ((n : ℝ) / L + 1) * (B' * L) :=
          mul_le_mul hdH_le hlogK (Real.log_nonneg (by exact_mod_cast hK1)) (by positivity)
        have h2' : ((n : ℝ) / L + 1) * (B' * L) = B' * (n : ℝ) + B' * L := by
          field_simp [hL_pos.ne']
        have hBL : B' * L ≤ (n : ℝ) := by
          have hB'_le_L : B' ≤ L := by nlinarith only [hB', hL_ge_B']
          have hL2_le_L16 : L ^ 2 ≤ L ^ 16 := pow_le_pow_right₀ (by linarith only [hL_ge100]) (by norm_num)
          have h1'' : B' * L ≤ L * L := mul_le_mul_of_nonneg_right hB'_le_L hL_pos.le
          have h2'' : L * L = L ^ 2 := by ring
          linarith only [h1'', h2'', hL2_le_L16, hL16_lt_m, hm_le_n]
        linarith only [h1', h2', hBL]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hnlog2 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog2_le1 hn_pos_real.le
        linarith only [this]
      linarith only [hlog1, hlog2_le1, hnlog2, hdK, hn_ge1]
    have hrem_le :
        (n : ℝ) * Real.log 2 + (J : ℝ) * (Real.log (B_bins : ℝ) + Real.log (C_col : ℝ)) ≤
        (n : ℝ) * ((4 * (B' + 6)) * Real.log L) := by
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have := Real.log_le_log (by norm_num) h2e
        rwa [Real.log_exp] at this
      have hsum_bc : Real.log (B_bins : ℝ) + Real.log (C_col : ℝ) ≤ (B' + 5) * (n : ℝ) := by
        linarith only [hlogB_le, hlogC_le]
      have hJ_mul : (J : ℝ) * (Real.log (B_bins : ℝ) + Real.log (C_col : ℝ)) ≤
          (4 * Real.log L) * ((B' + 5) * (n : ℝ)) :=
        mul_le_mul hJ_le_4logL hsum_bc
          (add_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.succ_pos _)))
            (Real.log_nonneg (by exact_mod_cast (Nat.succ_pos _))))
          (by positivity)
      have hnlog2 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * (4 * Real.log L) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog2_le1, hlogL_ge1]) hn_pos_real.le
      have heq : (n : ℝ) * (4 * Real.log L) + (4 * Real.log L) * ((B' + 5) * (n : ℝ)) =
          (n : ℝ) * ((4 * (B' + 6)) * Real.log L) := by ring
      linarith only [hnlog2, hJ_mul, heq]
    have hdiv := div_le_div_of_nonneg_right (show ∑ i : Fin n, Real.log ((S i).card : ℝ) -
        (n : ℝ) * ((4 * (B' + 6)) * Real.log L) ≤ Real.log (codeWords.card : ℝ) by
        linarith only [hlog_ineq, hrem_le]) hn_pos_real.le
    have h1 : (∑ i : Fin n, Real.log ((S i).card : ℝ) - (n : ℝ) * ((4 * (B' + 6)) * Real.log L)) / (n : ℝ) =
        (1 / (n : ℝ)) * (∑ i : Fin n, Real.log ((S i).card : ℝ)) - (4 * (B' + 6)) * Real.log L := by
      rw [sub_div, mul_div_cancel_left₀ _ hn_pos_real.ne', one_div, div_eq_inv_mul]
    have h2 : Real.log (codeWords.card : ℝ) / (n : ℝ) = (1 / (n : ℝ)) * Real.log (codeWords.card : ℝ) := by
      ring
    linarith only [hdiv, h1, h2]
  -- Assemble all conclusions!
  refine ⟨J, codeWords, center, hJ_pos, hJ_le_log, fun j => hJ_gt j.1 j.2, hcw_ne,
    fun x hx i => hS'_sub i (hcw_sub x hx i),
    fun x hx j i => hS'_sub i (hcen_sub x hx j i),
    ?_, ?_, hlog_ret⟩
  · -- `wordDistSq h_reg x (center x j) ≤ treeRadius n s L j ^ 2`.
    intro x hx j
    exact hdiam_level x (center x j) (hcw_sub x hx) (hcen_sub x hx j) j (hcagree x hx j)
  · -- For distinct `x ≠ y ∈ codeWords`, find the first divergent level `j : Fin J`.
    intro x hx y hy hne
    have hdiff_last : clusterId x (Fin.last J) ≠ clusterId y (Fin.last J) :=
      fun heq => hne (hleaf_inj x hx y hy heq)
    -- Find the smallest `k ≤ J` with `clusterId x ⟨k, _⟩ ≠ clusterId y ⟨k, _⟩`.
    let P (k : ℕ) : Prop := ∃ hk : k ≤ J, clusterId x ⟨k, Nat.lt_succ_of_le hk⟩ ≠ clusterId y ⟨k, Nat.lt_succ_of_le hk⟩
    have hP_ex : ∃ k, P k := ⟨J, le_rfl, hdiff_last⟩
    let k0 : ℕ := Nat.find hP_ex
    have hk0_spec : P k0 := Nat.find_spec hP_ex
    rcases hk0_spec with ⟨hk0_le, hk0_neq⟩
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hk0_eq : k0 = 0 := by omega
      have hroot_eq : clusterId x 0 = clusterId y 0 := hroot x hx y hy
      have hfin0 : (⟨k0, Nat.lt_succ_of_le hk0_le⟩ : Fin (J + 1)) = 0 := Fin.ext hk0_eq
      rw [hfin0] at hk0_neq
      exact hk0_neq hroot_eq
    let j : Fin J := ⟨k0 - 1, by omega⟩
    have hj_succ : j.succ = ⟨k0, Nat.lt_succ_of_le hk0_le⟩ := Fin.ext (show (k0 - 1) + 1 = k0 by omega)
    have hj_cast_eq : clusterId x j.castSucc = clusterId y j.castSucc := by
      have hmin := Nat.find_min hP_ex (show k0 - 1 < k0 by omega)
      by_contra hneq
      exact hmin ⟨by omega, hneq⟩
    have hj_succ_neq : clusterId x j.succ ≠ clusterId y j.succ := by rwa [hj_succ]
    obtain ⟨hcen_eq, hbin_le⟩ := hbin x hx y hy j hj_cast_eq
    have hham := hsep_ham x hx y hy j hj_cast_eq hj_succ_neq
    -- `wordDistSq h_reg y x ≥ dH * (b j)^2 ≥ L^3 * √s * R_j`.
    have hsep_W : L ^ 3 * Real.sqrt s * treeRadius n s L j.1 ≤ wordDistSq h_reg y x := by
      have hham_sum : (dH : ℝ) * (b j) ^ 2 ≤ wordDistSq h_reg y x := by
        set diffIdx := Finset.univ.filter fun i : Fin n => part i j (x i) ≠ part i j (y i)
        have hcard_ge : (dH : ℝ) ≤ (diffIdx.card : ℝ) := by exact_mod_cast hham
        calc
          (dH : ℝ) * (b j) ^ 2 ≤ (diffIdx.card : ℝ) * (b j) ^ 2 :=
              mul_le_mul_of_nonneg_right hcard_ge (sq_nonneg _)
          _ = ∑ _i ∈ diffIdx, (b j) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ diffIdx, h_reg i (y i) (x i) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hne_p : part i j (y i) ≠ part i j (x i) := (Finset.mem_filter.mp hi).2.symm
              have hlt := hpart_sep i j (y i) (hcw_sub y hy i) (x i) (hcw_sub x hx i) hne_p
              exact pow_le_pow_left₀ (hb_pos j).le hlt.le 2
          _ ≤ ∑ i : Fin n, h_reg i (y i) (x i) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      have hdH_ge : (n : ℝ) / L ≤ (dH : ℝ) := Nat.le_ceil _
      have hcalc : ((n : ℝ) / L) * (b j) ^ 2 = L ^ 3 * Real.sqrt s * treeRadius n s L j.1 := by
        have hRstep : treeRadius n s L (j.1 + 1) ^ 2 =
            L ^ 8 * Real.sqrt s * treeRadius n s L j.1 := by
          simp only [treeRadius]
          have h1 : (L ^ 4 * s ^ ((1 : ℝ) / 4) * Real.sqrt (treeRadius n s L j.1)) ^ 2 =
              L ^ 8 * (s ^ ((1 : ℝ) / 4)) ^ 2 * (Real.sqrt (treeRadius n s L j.1)) ^ 2 := by ring
          rw [h1, Real.sq_sqrt (treeRadius_pos hn_pos hs_pos hL_pos j.1).le]
          have hs14 : (s ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt s := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hs_pos.le]
            norm_num
          rw [hs14]
        simp only [b, a]
        rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), hRstep]
        field_simp [hn_pos_real.ne', hL_pos.ne']
      calc
        L ^ 3 * Real.sqrt s * treeRadius n s L j.1 = ((n : ℝ) / L) * (b j) ^ 2 := hcalc.symm
        _ ≤ (dH : ℝ) * (b j) ^ 2 := mul_le_mul_of_nonneg_right hdH_ge (sq_nonneg _)
        _ ≤ wordDistSq h_reg y x := hham_sum
    -- Diameter bounds at level `j` for `(y, x)` and `(y, center x j)`.
    have hyx_prev : ∀ (j' : ℕ) (hj' : j' + 1 = j.1),
        ∀ i, part i ⟨j', by omega⟩ (y i) = part i ⟨j', by omega⟩ (x i) := by
      intro j' hj' i
      -- `y` and `x` share `clusterId` at `j.castSucc = ⟨j' + 1, _⟩ = (⟨j', _⟩ : Fin J).succ`.
      have hsucc' : (⟨j', by omega⟩ : Fin J).succ = j.castSucc := Fin.ext (by simp [hj'])
      rw [← hsucc'] at hj_cast_eq
      exact (hagree x hx y hy ⟨j', by omega⟩ hj_cast_eq i).symm
    have hyc_prev : ∀ (j' : ℕ) (hj' : j' + 1 = j.1),
        ∀ i, part i ⟨j', by omega⟩ (y i) = part i ⟨j', by omega⟩ (center x j i) := by
      intro j' hj' i
      rw [hcen_eq]
      exact hcagree y hy j j' hj' i
    refine ⟨j, hcen_eq, hbin_le,
      hdiam_level y x (hcw_sub y hy) (hcw_sub x hx) j hyx_prev,
      hdiam_level y (center x j) (hcw_sub y hy) (hcen_sub x hx j) j hyc_prev,
      hsep_W⟩

end MultiscaleTreeAssembly

end InfoTheory.PaperProofs.IdentificationEntropy
