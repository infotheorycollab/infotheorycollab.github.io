import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.HighRatePhase
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianPowerLipschitz
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianFinitePowerTransfer
import Mathlib.Analysis.Convex.Jensen

/-!
# Lemma 3 and Theorem 3: Pairwise-Distance Dominance, Global Power Monotonicity, and Tightness Propagation

Proves:
- **Lemma 3 algebra** (`smoothMax_drift_diffusion_eq`):
  Exact smooth-max `f_β` Hessian identity `∑_j ∂_{ij} f_β = ∂_i f_β` and exact drift-diffusion
  identity `∑_i (-½ Σ'_{ii}) ∂_i f_β + ½ ∑_{i,j} Σ'_{ij} ∂_{ij} f_β = ((β-1)/4) ∑_{i≠j} D'_{ij} f_β b_i b_j ≥ 0`,
  used in the covariance-interpolation argument. The final distance comparison
  is proved in `GaussianDistanceDominance.lean`.
- **Theorem 3(1)** (`theorem3_power_monotonicity`):
  For fixed `R > 0` and `0 < P₁ ≤ P₂`,
  `F±(R, P₁) / P₁ ≤ F±(R, P₂) / P₂` and
  `0 ≤ √(F±(R, P₂)) - √(F±(R, P₁)) ≤ (√P₂ - √P₁) / √2`.
- **Theorem 3(2)** (`theorem3_downward_propagation`):
  `R_x(P_min(R)) = R` and `R ≤ R_x(P) ↔ P_min(R) ≤ P`; the equality locus
  `{ P ≥ P_min(R) | F±(R, P) = E_ex(R, P) }` is closed and downward-closed in `[P_min(R), ∞)`,
  and any strict improvement `E_ex(R, P₁) < F±(R, P₁)` propagates to all `P₂ ≥ P₁`.
- **Theorem 3(3)** (`theorem3_power_sandwich`):
  Whenever `0 < P₁ ≤ P₂` and `ψ_{P₁}(F±(R, P₁), R) ≥ R`, the condition `ψ_{P₂}(F±(R, P₂), R) ≥ R`
  persists at `P₂` and `0 ≤ F±(R, P₂)/P₂ - F±(R, P₁)/P₁ ≤ R (P₁⁻¹ - P₂⁻¹)` via `L^P`-norm
  monotonicity of spherical pair energy `S(C)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology InfoTheory InfoTheory.Problems.AwgnReliabilityLowRate
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-! ### Lemma 3: Pairwise-Distance Dominance via Covariance Interpolation -/

/-- Exact drift-diffusion identity for the smooth-max `f_β(w) = (∑_ℓ e^{β w_ℓ})^{1/β}`:
    with `b_i = e^{β w_i} / ∑_ℓ e^{β w_ℓ}`, `∂_i f_β = f_β b_i`,
    `∂_{ij} f_β = if i = j then f_β (β b_i + (1 - β) b_i²) else (1 - β) f_β b_i b_j`,
    we have:
    1. `∑_j ∂_{ij} f_β = ∂_i f_β` for every `i`, and
    2. For any symmetric matrix `ΔΣ` (`ΔΣ i j = ΔΣ j i`) with `D'_{ij} = ΔΣ_{ii} + ΔΣ_{jj} - 2 ΔΣ_{ij}`,
       `∑_i (-½ ΔΣ_{ii}) ∂_i f_β + ½ ∑_{i,j} ΔΣ_{ij} ∂_{ij} f_β = ((β - 1)/4) ∑_{i≠j} D'_{ij} f_β b_i b_j`. -/
lemma smoothMax_drift_diffusion_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ} (w : Fin L → ℝ)
    (dSigma : Fin L → Fin L → ℝ) (hsym : ∀ i j, dSigma i j = dSigma j i) :
    let Z := ∑ ℓ : Fin L, Real.exp (β * w ℓ)
    let f := Z ^ (1 / β)
    let b : Fin L → ℝ := fun i => Real.exp (β * w i) / Z
    let df : Fin L → ℝ := fun i => f * b i
    let d2f : Fin L → Fin L → ℝ := fun i j =>
      if i = j then f * (β * b i + (1 - β) * (b i) ^ 2) else (1 - β) * f * b i * b j
    (∀ i : Fin L, ∑ j : Fin L, d2f i j = df i) ∧
    (∑ i : Fin L, (-(1 / 2 : ℝ) * dSigma i i) * df i +
      (1 / 2 : ℝ) * ∑ i : Fin L, ∑ j : Fin L, dSigma i j * d2f i j =
      ((β - 1) / 4) * ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
        (dSigma i i + dSigma j j - 2 * dSigma i j) * f * b i * b j) := by
  intro Z f b df d2f
  have hZpos : 0 < Z := by
    have : (Finset.univ : Finset (Fin L)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) this
  have hsum_b : ∑ j : Fin L, b j = 1 := by
    simp only [b, ← Finset.sum_div]
    exact div_self hZpos.ne'
  have hrow : ∀ i : Fin L, ∑ j : Fin L, d2f i j = df i := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [d2f, ite_true]
    have hoff : ∑ j ∈ Finset.univ.erase i,
        (if i = j then f * (β * b i + (1 - β) * b i ^ 2) else (1 - β) * f * b i * b j) =
        (1 - β) * f * b i * (1 - b i) := by
      have h1 : ∀ j ∈ Finset.univ.erase i,
          (if i = j then f * (β * b i + (1 - β) * b i ^ 2) else (1 - β) * f * b i * b j) =
          ((1 - β) * f * b i) * b j := by
        intro j hj
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hij]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have hrem : ∑ j ∈ Finset.univ.erase i, b j = 1 - b i := by
        have := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
        linarith [hsum_b]
      rw [hrem]
    rw [hoff]
    simp only [df]; ring
  refine ⟨hrow, ?_⟩
  -- Substitute df i = ∑_j d2f i j:
  -- LHS = ½ ∑_{i,j} (dSigma i j - dSigma i i) d2f i j
  --     = ½ ∑_{i≠j} (dSigma i j - dSigma i i) (1 - β) f b_i b_j
  -- Symmetrizing in (i, j) gives ¼ ∑_{i≠j} (2 dSigma i j - dSigma i i - dSigma j j) (1 - β) f b_i b_j
  --     = ((β - 1)/4) ∑_{i≠j} (dSigma i i + dSigma j j - 2 dSigma i j) f b_i b_j!
  have hstep1 : ∑ i : Fin L, (-(1 / 2 : ℝ) * dSigma i i) * df i +
      (1 / 2 : ℝ) * ∑ i : Fin L, ∑ j : Fin L, dSigma i j * d2f i j =
      (1 / 2 : ℝ) * ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
        (dSigma i j - dSigma i i) * ((1 - β) * f * b i * b j) := by
    have h1 : ∑ i : Fin L, (-(1 / 2 : ℝ) * dSigma i i) * df i =
        (1 / 2 : ℝ) * ∑ i : Fin L, ∑ j : Fin L, (-dSigma i i) * d2f i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hrow i, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : (-dSigma i i) * d2f i i + dSigma i i * d2f i i = 0 := by ring
    rw [hdiag, zero_add]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [d2f, hij, ite_false]; ring
  rw [hstep1]
  -- Symmetrize ∑_i ∑_{j ≠ i} A(i, j) = ½ ∑_i ∑_{j ≠ i} (A(i, j) + A(j, i))
  have hsym_sum : ∀ A : Fin L → Fin L → ℝ,
      ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, A i j =
      ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, A j i := by
    intro A
    have hrew : ∀ B : Fin L → Fin L → ℝ,
        ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, B i j =
        ∑ i : Fin L, ∑ j : Fin L, if i = j then 0 else B i j := by
      intro B
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true, zero_add]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp [(Finset.ne_of_mem_erase hj).symm]
    rw [hrew A, hrew (fun i j => A j i), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  let A : Fin L → Fin L → ℝ := fun i j => (dSigma i j - dSigma i i) * ((1 - β) * f * b i * b j)
  have hdouble : 2 * ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, A i j =
      ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, (A i j + A j i) := by
    rw [two_mul]
    conv_lhs => rhs; rw [hsym_sum A]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Finset.sum_add_distrib).symm)
  have hpair : ∀ i j : Fin L, A i j + A j i =
      (β - 1) * ((dSigma i i + dSigma j j - 2 * dSigma i j) * f * b i * b j) := by
    intro i j
    simp only [A, hsym j i]; ring
  have hsum_eq : ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, A i j =
      ((β - 1) / 2) * ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
        (dSigma i i + dSigma j j - 2 * dSigma i j) * f * b i * b j := by
    have h1 := hdouble
    simp_rw [hpair, ← Finset.mul_sum] at h1
    linarith
  have hA_eq : ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
      (dSigma i j - dSigma i i) * ((1 - β) * f * b i * b j) =
      ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, A i j := rfl
  rw [hA_eq, hsum_eq]; ring

/-! ### Theorem 3(1): Global Power Monotonicity and Square-Root Lipschitz Continuity -/

/-- The two operational reliability limits inherit the finite-block square-root
Lipschitz estimate in the square root of power. -/
theorem reliability_sqrt_power_comparison {R P₁ P₂ : ℝ}
    (hR : 0 < R) (hP₁ : 0 < P₁) (hP : P₁ ≤ P₂) :
    (0 ≤ Real.sqrt (Fminus R P₂) - Real.sqrt (Fminus R P₁) ∧
      Real.sqrt (Fminus R P₂) - Real.sqrt (Fminus R P₁) ≤
        (Real.sqrt P₂ - Real.sqrt P₁) / Real.sqrt 2) ∧
    (0 ≤ Real.sqrt (Fplus R P₂) - Real.sqrt (Fplus R P₁) ∧
      Real.sqrt (Fplus R P₂) - Real.sqrt (Fplus R P₁) ≤
        (Real.sqrt P₂ - Real.sqrt P₁) / Real.sqrt 2) := by
  have hP₂ : 0 < P₂ := hP₁.trans_le hP
  have hNP (n : ℕ) (hn : 1 ≤ n) := Fn_sqrt_power_comparison hn hR hP₁ hP
  set L := (Real.sqrt P₂ - Real.sqrt P₁) / Real.sqrt 2 with hL
  have hL_nn : 0 ≤ L := div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hP)) (Real.sqrt_nonneg 2)
  -- First: Fn n R P₁ ≤ Fn n R P₂ eventually gives Fminus R P₁ ≤ Fminus R P₂ and Fplus R P₁ ≤ Fplus R P₂
  have hFm_le : Fminus R P₁ ≤ Fminus R P₂ :=
    liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, fun n hn => (hNP n hn).2.1⟩)
      (isBoundedUnder_Fn hR hP₁).2 (isBoundedUnder_Fn hR hP₂).1.isCoboundedUnder_ge
  have hFp_le : Fplus R P₁ ≤ Fplus R P₂ :=
    limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, fun n hn => (hNP n hn).2.1⟩)
      (isBoundedUnder_Fn hR hP₁).2.isCoboundedUnder_le (isBoundedUnder_Fn hR hP₂).1
  -- Second: √(Fminus R P₂) ≤ √(Fminus R P₁) + L
  have hsqrt_Fm : Real.sqrt (Fminus R P₂) - Real.sqrt (Fminus R P₁) ≤ L := by
    by_contra hgt; push Not at hgt
    set ε := (Real.sqrt (Fminus R P₂) - Real.sqrt (Fminus R P₁) - L) / 3 with hε_def
    have hε : 0 < ε := by linarith
    have hFm2_pos : 0 < Real.sqrt (Fminus R P₂) := by
      have : 0 ≤ Real.sqrt (Fminus R P₁) := Real.sqrt_nonneg _
      linarith
    have htarget : (Real.sqrt (Fminus R P₂) - ε) ^ 2 < Fminus R P₂ := by
      have h1 : Real.sqrt (Fminus R P₂) - ε < Real.sqrt (Fminus R P₂) := by linarith
      have h2 : 0 ≤ Real.sqrt (Fminus R P₂) - ε := by
        have : 0 ≤ Real.sqrt (Fminus R P₁) := Real.sqrt_nonneg _
        linarith
      calc (Real.sqrt (Fminus R P₂) - ε) ^ 2 < (Real.sqrt (Fminus R P₂)) ^ 2 := by nlinarith
        _ = Fminus R P₂ := Real.sq_sqrt (Fminus_nonneg hR hP₂)
    have hev2 : ∀ᶠ n : ℕ in atTop, (Real.sqrt (Fminus R P₂) - ε) ^ 2 < Fn n R P₂ :=
      Filter.eventually_lt_of_lt_liminf htarget (isBoundedUnder_Fn hR hP₂).2
    have hfreq1 : ∃ᶠ n : ℕ in atTop, Fn n R P₁ < (Real.sqrt (Fminus R P₁) + ε) ^ 2 := by
      refine Filter.frequently_lt_of_liminf_lt (isBoundedUnder_Fn hR hP₁).1.isCoboundedUnder_ge ?_
      change Fminus R P₁ < (Real.sqrt (Fminus R P₁) + ε) ^ 2
      nlinarith [Real.sq_sqrt (Fminus_nonneg hR hP₁), Real.sqrt_nonneg (Fminus R P₁)]
    obtain ⟨n, hn1, hn, hn2⟩ :=
      (hfreq1.and_eventually ((Filter.eventually_ge_atTop 1).and hev2)).exists
    have hsq1 : Real.sqrt (Fn n R P₁) < Real.sqrt (Fminus R P₁) + ε := by
      rw [Real.sqrt_lt' (by linarith [Real.sqrt_nonneg (Fminus R P₁)])]; exact hn1
    have hsq2 : Real.sqrt (Fminus R P₂) - ε < Real.sqrt (Fn n R P₂) := by
      rw [Real.lt_sqrt (by linarith [Real.sqrt_nonneg (Fminus R P₁)])]; exact hn2
    have hlip := (hNP n hn).2.2
    linarith
  -- Third: √(Fplus R P₂) ≤ √(Fplus R P₁) + L
  have hsqrt_Fp : Real.sqrt (Fplus R P₂) - Real.sqrt (Fplus R P₁) ≤ L := by
    by_contra hgt; push Not at hgt
    set ε := (Real.sqrt (Fplus R P₂) - Real.sqrt (Fplus R P₁) - L) / 3 with hε_def
    have hε : 0 < ε := by linarith
    have hFp1_nn : 0 ≤ Fplus R P₁ := (Fminus_nonneg hR hP₁).trans (Fminus_le_Fplus hR hP₁)
    have hFp2_nn : 0 ≤ Fplus R P₂ := (Fminus_nonneg hR hP₂).trans (Fminus_le_Fplus hR hP₂)
    have htarget : (Real.sqrt (Fplus R P₂) - ε) ^ 2 < Fplus R P₂ := by
      have h2 : 0 ≤ Real.sqrt (Fplus R P₂) - ε := by linarith [Real.sqrt_nonneg (Fplus R P₁)]
      calc (Real.sqrt (Fplus R P₂) - ε) ^ 2 < (Real.sqrt (Fplus R P₂)) ^ 2 := by nlinarith
        _ = Fplus R P₂ := Real.sq_sqrt hFp2_nn
    have hfreq2 : ∃ᶠ n : ℕ in atTop, (Real.sqrt (Fplus R P₂) - ε) ^ 2 < Fn n R P₂ :=
      Filter.frequently_lt_of_lt_limsup (isBoundedUnder_Fn hR hP₂).2.isCoboundedUnder_le htarget
    have hev1 : ∀ᶠ n : ℕ in atTop, Fn n R P₁ < (Real.sqrt (Fplus R P₁) + ε) ^ 2 := by
      refine Filter.eventually_lt_of_limsup_lt ?_ (isBoundedUnder_Fn hR hP₁).1
      change Fplus R P₁ < (Real.sqrt (Fplus R P₁) + ε) ^ 2
      nlinarith [Real.sq_sqrt hFp1_nn, Real.sqrt_nonneg (Fplus R P₁)]
    obtain ⟨n, hn2, hn, hn1⟩ :=
      (hfreq2.and_eventually ((Filter.eventually_ge_atTop 1).and hev1)).exists
    have hsq1 : Real.sqrt (Fn n R P₁) < Real.sqrt (Fplus R P₁) + ε := by
      rw [Real.sqrt_lt' (by linarith [Real.sqrt_nonneg (Fplus R P₁)])]; exact hn1
    have hsq2 : Real.sqrt (Fplus R P₂) - ε < Real.sqrt (Fn n R P₂) := by
      rw [Real.lt_sqrt (by linarith [Real.sqrt_nonneg (Fplus R P₁)])]; exact hn2
    have hlip := (hNP n hn).2.2
    linarith
  exact ⟨
    ⟨sub_nonneg.mpr (Real.sqrt_le_sqrt hFm_le), hsqrt_Fm⟩,
    ⟨sub_nonneg.mpr (Real.sqrt_le_sqrt hFp_le), hsqrt_Fp⟩⟩

/-- **Theorem 3(1) (Normalized power monotonicity and `√P`-Lipschitz continuity):**
    For every `R > 0` and `0 < P₁ ≤ P₂`:
    - `F⁻(R, P₁) / P₁ ≤ F⁻(R, P₂) / P₂` and `F⁺(R, P₁) / P₁ ≤ F⁺(R, P₂) / P₂`,
    - `0 ≤ √(F⁻(R, P₂)) - √(F⁻(R, P₁)) ≤ (√P₂ - √P₁) / √2`,
    - `0 ≤ √(F⁺(R, P₂)) - √(F⁺(R, P₁)) ≤ (√P₂ - √P₁) / √2`. -/
theorem theorem3_power_monotonicity (hIso : GaussianIsoperimetricEnlargement)
    {R P₁ P₂ : ℝ} (hR : 0 < R) (hP₁ : 0 < P₁) (hP₁₂ : P₁ ≤ P₂) :
    (Fminus R P₁ / P₁ ≤ Fminus R P₂ / P₂ ∧ Fplus R P₁ / P₁ ≤ Fplus R P₂ / P₂) ∧
    (0 ≤ Real.sqrt (Fminus R P₂) - Real.sqrt (Fminus R P₁) ∧
      Real.sqrt (Fminus R P₂) - Real.sqrt (Fminus R P₁) ≤
        (Real.sqrt P₂ - Real.sqrt P₁) / Real.sqrt 2) ∧
    (0 ≤ Real.sqrt (Fplus R P₂) - Real.sqrt (Fplus R P₁) ∧
      Real.sqrt (Fplus R P₂) - Real.sqrt (Fplus R P₁) ≤
        (Real.sqrt P₂ - Real.sqrt P₁) / Real.sqrt 2) := by
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hP₁ hP₁₂
  -- Part A: Normalized monotonicity F±(R, P₁)/P₁ ≤ F±(R, P₂)/P₂
  have hmono : Fminus R P₁ / P₁ ≤ Fminus R P₂ / P₂ ∧ Fplus R P₁ / P₁ ≤ Fplus R P₂ / P₂ := by
    rcases hP₁₂.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · constructor
      · rcases (Fminus_nonneg hR hP₁).eq_or_lt with h0 | hpos
        · rw [← h0, zero_div]
          exact div_nonneg (Fminus_nonneg hR hP₂) hP₂.le
        · set Fm := Fminus R P₁
          -- For every ε ∈ (0, Fm/2), apply isoperimetric_power_transfer with η₀ = Fm - ε
          have hstep : ∀ ε : ℝ, 0 < ε → ε < Fm / 2 →
              (Fm - ε) / P₁ - ε ≤ Fminus R P₂ / P₂ := by
            intro ε hε hε2
            obtain ⟨C, N₀, hCpos, htrans⟩ := awgn_isoperimetric_power_transfer hIso hR hP₁ hlt (by linarith : 0 < Fm - ε)
            set k := Nat.ceil (Real.log 16 / R)
            have hev_Fn : ∀ᶠ n : ℕ in atTop, Fm - ε ≤ Fn n R P₁ :=
              (Filter.eventually_lt_of_lt_liminf (by linarith : Fm - ε < Fm) (isBoundedUnder_Fn hR hP₁).2).mono
                (fun _ h => h.le)
            have hev_err : ∀ᶠ n : ℕ in atTop, C * Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ ε := by
              have ht : Tendsto (fun n : ℕ => C * Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
                have := tendsto_log_add_one_div_nat.const_mul C
                simpa [mul_div_assoc] using this
              exact (ht.eventually (gt_mem_nhds hε)).mono (fun _ h => h.le)
            have hev_lb : ∀ᶠ n : ℕ in atTop, ((Fm - ε) / P₁ - ε) * P₂ ≤ Fn (n - k) R P₂ := by
              filter_upwards [Filter.eventually_ge_atTop N₀, hev_Fn, hev_err] with n hnN hFn hErr
              have ht := htrans n hnN hFn
              have h1 : (Fm - ε) / P₁ ≤ Fn n R P₁ / P₁ := div_le_div_of_nonneg_right hFn hP₁.le
              have h2 : (Fm - ε) / P₁ - ε ≤ Fn (n - k) R P₂ / P₂ := by linarith
              exact (le_div_iff₀ hP₂).mp h2
            have hbdd2 : IsBoundedUnder (· ≤ ·) atTop (fun n => Fn (n - k) R P₂) := by
              obtain ⟨B, hB⟩ := (isBoundedUnder_Fn hR hP₂).1
              rw [Filter.eventually_map, Filter.eventually_atTop] at hB; obtain ⟨N, hN⟩ := hB
              exact ⟨B, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨N + k, fun n hn => hN (n - k) (by omega)⟩)⟩
            have hlim := le_liminf_of_le hbdd2.isCoboundedUnder_ge hev_lb
            rw [liminf_sub_const (fun n => Fn n R P₂) k] at hlim
            exact (le_div_iff₀ hP₂).mpr hlim
          by_contra hgt; push Not at hgt
          set δ := min (Fm / 4) ((Fm / P₁ - Fminus R P₂ / P₂) / (2 * (1 / P₁ + 1)))
          have hδ : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
          have h1 := hstep δ hδ (lt_of_le_of_lt (min_le_left _ _) (by linarith))
          have h2 : δ * (1 / P₁ + 1) ≤ (Fm / P₁ - Fminus R P₂ / P₂) / 2 := by
            have := min_le_right (Fm / 4) ((Fm / P₁ - Fminus R P₂ / P₂) / (2 * (1 / P₁ + 1)))
            have hpos' : 0 < 1 / P₁ + 1 := by positivity
            have := (le_div_iff₀ (by positivity : 0 < 2 * (1 / P₁ + 1))).mp this
            linarith
          have hrew : (Fm - δ) / P₁ - δ = Fm / P₁ - δ * (1 / P₁ + 1) := by ring
          linarith
      · have hFp0 : 0 ≤ Fplus R P₁ := (Fminus_nonneg hR hP₁).trans (Fminus_le_Fplus hR hP₁)
        rcases hFp0.eq_or_lt with h0 | hpos
        · rw [← h0, zero_div]
          exact div_nonneg ((Fminus_nonneg hR hP₂).trans (Fminus_le_Fplus hR hP₂)) hP₂.le
        · set Fp := Fplus R P₁
          have hstep : ∀ ε : ℝ, 0 < ε → ε < Fp / 2 →
              (Fp - ε) / P₁ - ε ≤ Fplus R P₂ / P₂ := by
            intro ε hε hε2
            obtain ⟨C, N₀, hCpos, htrans⟩ := awgn_isoperimetric_power_transfer hIso hR hP₁ hlt (by linarith : 0 < Fp - ε)
            set k := Nat.ceil (Real.log 16 / R)
            have hfreq_Fn : ∃ᶠ n : ℕ in atTop, Fp - ε < Fn n R P₁ :=
              Filter.frequently_lt_of_lt_limsup (isBoundedUnder_Fn hR hP₁).2.isCoboundedUnder_le (by linarith : Fp - ε < Fp)
            have hev_err : ∀ᶠ n : ℕ in atTop, C * Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ ε := by
              have ht : Tendsto (fun n : ℕ => C * Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
                have := tendsto_log_add_one_div_nat.const_mul C
                simpa [mul_div_assoc] using this
              exact (ht.eventually (gt_mem_nhds hε)).mono (fun _ h => h.le)
            have hfreq_lb : ∃ᶠ n : ℕ in atTop, ((Fp - ε) / P₁ - ε) * P₂ ≤ Fn (n - k) R P₂ := by
              refine (hfreq_Fn.and_eventually ((Filter.eventually_ge_atTop N₀).and hev_err)).mono ?_
              rintro n ⟨hFn, hnN, hErr⟩
              have ht := htrans n hnN hFn.le
              have h1 : (Fp - ε) / P₁ ≤ Fn n R P₁ / P₁ := div_le_div_of_nonneg_right hFn.le hP₁.le
              exact (le_div_iff₀ hP₂).mp (by linarith)
            have hbdd2 : IsBoundedUnder (· ≤ ·) atTop (fun n => Fn (n - k) R P₂) := by
              obtain ⟨B, hB⟩ := (isBoundedUnder_Fn hR hP₂).1
              rw [Filter.eventually_map, Filter.eventually_atTop] at hB; obtain ⟨N, hN⟩ := hB
              exact ⟨B, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨N + k, fun n hn => hN (n - k) (by omega)⟩)⟩
            have hlim := Filter.le_limsup_of_frequently_le hfreq_lb hbdd2
            rw [limsup_sub_const (fun n => Fn n R P₂) k] at hlim
            exact (le_div_iff₀ hP₂).mpr hlim
          by_contra hgt; push Not at hgt
          set δ := min (Fp / 4) ((Fp / P₁ - Fplus R P₂ / P₂) / (2 * (1 / P₁ + 1)))
          have hδ : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
          have h1 := hstep δ hδ (lt_of_le_of_lt (min_le_left _ _) (by linarith))
          have h2 : δ * (1 / P₁ + 1) ≤ (Fp / P₁ - Fplus R P₂ / P₂) / 2 := by
            have := min_le_right (Fp / 4) ((Fp / P₁ - Fplus R P₂ / P₂) / (2 * (1 / P₁ + 1)))
            have := (le_div_iff₀ (by positivity : 0 < 2 * (1 / P₁ + 1))).mp this
            linarith
          have hrew : (Fp - δ) / P₁ - δ = Fp / P₁ - δ * (1 / P₁ + 1) := by ring
          linarith
  exact ⟨hmono, reliability_sqrt_power_comparison hR hP₁ hP₁₂⟩

/-! ### Theorem 3(2): Downward Propagation of Expurgated Tightness -/

lemma Pmin_pos {R : ℝ} (hR : 0 < R) : 0 < Pmin R := by
  unfold Pmin
  have h1 : Real.exp (2 * R) < Real.exp (4 * R) := Real.exp_lt_exp.mpr (by linarith)
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))

lemma Rx_ge_iff_Pmin_le {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    R ≤ Rx P ↔ Pmin R ≤ P := by
  unfold Rx awgnExpurgatedRateLimit Pmin
  have hS : 0 < 1 / 2 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4) := by positivity
  have h1 : R ≤ (1 / 2 : ℝ) * Real.log (1 / 2 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4)) ↔
      Real.exp (2 * R) ≤ 1 / 2 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4) := by
    constructor
    · intro h
      have h2 : 2 * R ≤ Real.log (1 / 2 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4)) := by linarith
      calc Real.exp (2 * R) ≤ Real.exp (Real.log (1 / 2 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4))) :=
            Real.exp_le_exp.mpr h2
        _ = 1 / 2 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4) := Real.exp_log hS
    · intro h
      have h2 := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp] at h2; linarith
  rw [h1]
  have he2_gt1 : 1 < Real.exp (2 * R) := Real.one_lt_exp_iff.mpr (by linarith)
  have h2 : Real.exp (2 * R) ≤ 1 / 2 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4) ↔
      2 * Real.exp (2 * R) - 1 ≤ Real.sqrt (1 + P ^ 2 / 4) := by
    constructor <;> intro h <;> linarith
  rw [h2, Real.le_sqrt (by linarith) (by positivity)]
  have hsq : (2 * Real.exp (2 * R) - 1) ^ 2 = 4 * (Real.exp (4 * R) - Real.exp (2 * R)) + 1 := by
    have : Real.exp (4 * R) = (Real.exp (2 * R)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [this]; ring
  rw [hsq]
  have h3 : 4 * (Real.exp (4 * R) - Real.exp (2 * R)) + 1 ≤ 1 + P ^ 2 / 4 ↔
      16 * (Real.exp (4 * R) - Real.exp (2 * R)) ≤ P ^ 2 := by
    constructor <;> intro h <;> linarith
  rw [h3]
  have h4 : 4 * Real.sqrt (Real.exp (4 * R) - Real.exp (2 * R)) ≤ P ↔
      (4 * Real.sqrt (Real.exp (4 * R) - Real.exp (2 * R))) ^ 2 ≤ P ^ 2 := by
    constructor
    · intro h; nlinarith [Real.sqrt_nonneg (Real.exp (4 * R) - Real.exp (2 * R))]
    · intro h; nlinarith [Real.sqrt_nonneg (Real.exp (4 * R) - Real.exp (2 * R))]
  rw [h4, mul_pow, Real.sq_sqrt (by linarith [Real.exp_lt_exp.mpr (show 2 * R < 4 * R by linarith)])]
  norm_num

/-- **Theorem 3(2) (Downward propagation of expurgated tightness):**
    For fixed `R > 0`:
    1. `R ≤ R_x(P) ↔ P_min(R) ≤ P` (for `P > 0`),
    2. Downward propagation: if `P_min(R) ≤ P₁ ≤ P₂` and `F⁻(R, P₂) = E_ex(R, P₂)`, then
       `F⁻(R, P₁) = E_ex(R, P₁)` (and likewise for `F⁺`),
    3. Upward propagation of strict improvement: if `P_min(R) ≤ P₁ ≤ P₂` and
       `E_ex(R, P₁) < F⁻(R, P₁)`, then `E_ex(R, P₂) < F⁻(R, P₂)` (and likewise for `F⁺`),
    4. Closedness: `P ↦ F⁻(R, P) / P` and `P ↦ F⁺(R, P) / P` are continuous on `(0, ∞)`,
       so `{ P ≥ P_min(R) | F±(R, P) = E_ex(R, P) }` is closed in `[P_min(R), ∞)`. -/
theorem theorem3_downward_propagation (hIso : GaussianIsoperimetricEnlargement) (hSG : ShannonGallagerInput)
    {R : ℝ} (hR : 0 < R) :
    (∀ P : ℝ, 0 < P → (R ≤ Rx P ↔ Pmin R ≤ P)) ∧
    (∀ P₁ P₂ : ℝ, Pmin R ≤ P₁ → P₁ ≤ P₂ →
      (Fminus R P₂ = Eex R P₂ → Fminus R P₁ = Eex R P₁) ∧
      (Fplus R P₂ = Eex R P₂ → Fplus R P₁ = Eex R P₁) ∧
      (Eex R P₁ < Fminus R P₁ → Eex R P₂ < Fminus R P₂) ∧
      (Eex R P₁ < Fplus R P₁ → Eex R P₂ < Fplus R P₂)) ∧
    (ContinuousOn (fun P => Fminus R P) (Set.Ioi 0) ∧
      ContinuousOn (fun P => Fplus R P) (Set.Ioi 0)) := by
  have hEex_div : ∀ P : ℝ, 0 < P → Eex R P / P = (1 - Real.sqrt (1 - Real.exp (-2 * R))) / 4 := by
    intro P hP; unfold Eex awgnExpurgatedExponent; field_simp [hP.ne']
  refine ⟨fun P hP => Rx_ge_iff_Pmin_le hR hP, ?_, ?_⟩
  · intro P₁ P₂ hP₁_min hP₁₂
    have hP₁ : 0 < P₁ := lt_of_lt_of_le (Pmin_pos hR) hP₁_min
    have hP₂ : 0 < P₂ := lt_of_lt_of_le hP₁ hP₁₂
    have hRx₁ : R ≤ Rx P₁ := (Rx_ge_iff_Pmin_le hR hP₁).mpr hP₁_min
    have hE1_le_Fm1 : Eex R P₁ ≤ Fminus R P₁ := hSG.gallager_expurgated hP₁ hR hRx₁
    have hE1_le_Fp1 : Eex R P₁ ≤ Fplus R P₁ := hE1_le_Fm1.trans (Fminus_le_Fplus hR hP₁)
    have hmono := (theorem3_power_monotonicity hIso hR hP₁ hP₁₂).1
    have hratio1 := hEex_div P₁ hP₁
    have hratio2 := hEex_div P₂ hP₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hEq
      have hle : Fminus R P₁ / P₁ ≤ Eex R P₁ / P₁ := by rw [hratio1, ← hratio2, ← hEq]; exact hmono.1
      have hge : Eex R P₁ / P₁ ≤ Fminus R P₁ / P₁ := div_le_div_of_nonneg_right hE1_le_Fm1 hP₁.le
      have heq' : Fminus R P₁ / P₁ = Eex R P₁ / P₁ := le_antisymm hle hge
      exact (div_left_inj' hP₁.ne').mp heq'
    · intro hEq
      have hle : Fplus R P₁ / P₁ ≤ Eex R P₁ / P₁ := by rw [hratio1, ← hratio2, ← hEq]; exact hmono.2
      have hge : Eex R P₁ / P₁ ≤ Fplus R P₁ / P₁ := div_le_div_of_nonneg_right hE1_le_Fp1 hP₁.le
      have heq' : Fplus R P₁ / P₁ = Eex R P₁ / P₁ := le_antisymm hle hge
      exact (div_left_inj' hP₁.ne').mp heq'
    · intro hlt
      have h1 : Eex R P₂ / P₂ < Fminus R P₂ / P₂ := by
        rw [hratio2, ← hratio1]
        exact lt_of_lt_of_le (div_lt_div_of_pos_right hlt hP₁) hmono.1
      exact (div_lt_div_iff_of_pos_right hP₂).mp h1
    · intro hlt
      have h1 : Eex R P₂ / P₂ < Fplus R P₂ / P₂ := by
        rw [hratio2, ← hratio1]
        exact lt_of_lt_of_le (div_lt_div_of_pos_right hlt hP₁) hmono.2
      exact (div_lt_div_iff_of_pos_right hP₂).mp h1
  · -- Continuity of Fminus R · and Fplus R · on (0, ∞) from √P-Lipschitz continuity of √(F±)
    have hcont_sqrt : ∀ f : ℝ → ℝ, (∀ P, 0 < P → 0 ≤ f P) →
        (∀ P₁ P₂, 0 < P₁ → P₁ ≤ P₂ →
          0 ≤ Real.sqrt (f P₂) - Real.sqrt (f P₁) ∧
          Real.sqrt (f P₂) - Real.sqrt (f P₁) ≤ (Real.sqrt P₂ - Real.sqrt P₁) / Real.sqrt 2) →
        ContinuousOn f (Set.Ioi 0) := by
      intro f hf_nn hlip
      have hcs : ContinuousOn (fun P => Real.sqrt (f P)) (Set.Ioi 0) := by
        rw [Metric.continuousOn_iff]
        intro P₀ hP₀ ε hε
        have hcont_r : ContinuousAt Real.sqrt P₀ := Real.continuous_sqrt.continuousAt
        obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp hcont_r (ε * Real.sqrt 2) (by positivity)
        refine ⟨δ, hδpos, fun P hP hdist => ?_⟩
        have hr := hball hdist
        rw [Real.dist_eq] at hr ⊢
        rcases le_total P₀ P with hle | hle
        · have h := hlip P₀ P hP₀ hle
          rw [abs_of_nonneg (by linarith [h.1])]
          have h1 : Real.sqrt P - Real.sqrt P₀ ≤ |Real.sqrt P - Real.sqrt P₀| := le_abs_self _
          have h2 : (Real.sqrt P - Real.sqrt P₀) / Real.sqrt 2 < ε := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
          linarith [h.2]
        · have h := hlip P P₀ hP hle
          rw [abs_sub_comm, abs_of_nonneg (by linarith [h.1])]
          have h1 : Real.sqrt P₀ - Real.sqrt P ≤ |Real.sqrt P - Real.sqrt P₀| := by
            rw [abs_sub_comm]; exact le_abs_self _
          have h2 : (Real.sqrt P₀ - Real.sqrt P) / Real.sqrt 2 < ε := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
          linarith [h.2]
      have hsq : ContinuousOn (fun P => (Real.sqrt (f P)) ^ 2) (Set.Ioi 0) := hcs.pow 2
      exact hsq.congr (fun P hP => (Real.sq_sqrt (hf_nn P hP)).symm)
    exact ⟨hcont_sqrt (fun P => Fminus R P) (fun P hP => Fminus_nonneg hR hP)
        (fun P₁ P₂ h1 h12 => (theorem3_power_monotonicity hIso hR h1 h12).2.1),
      hcont_sqrt (fun P => Fplus R P) (fun P hP => (Fminus_nonneg hR hP).trans (Fminus_le_Fplus hR hP))
        (fun P₁ P₂ h1 h12 => (theorem3_power_monotonicity hIso hR h1 h12).2.2)⟩

/-- The threshold power is the unique positive solution of the expurgated
branch equation at a fixed positive rate. -/
theorem theorem3_unique_Pmin {R : ℝ} (hR : 0 < R) :
    0 < Pmin R ∧ Rx (Pmin R) = R ∧
      ∀ P : ℝ, 0 < P → Rx P = R → P = Pmin R := by
  have he : 1 < Real.exp (2 * R) := Real.one_lt_exp_iff.mpr (by linarith)
  have hE : Real.exp (4 * R) = Real.exp (2 * R) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hPower : Pmin R ^ 2 = 16 * (Real.exp (4 * R) - Real.exp (2 * R)) := by
    unfold Pmin
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    norm_num
  have hRad : 1 + Pmin R ^ 2 / 4 = (2 * Real.exp (2 * R) - 1) ^ 2 := by
    rw [hPower, hE]
    ring
  have hEq : Rx (Pmin R) = R := by
    unfold Rx awgnExpurgatedRateLimit
    rw [hRad, Real.sqrt_sq (by linarith : 0 ≤ 2 * Real.exp (2 * R) - 1)]
    rw [show 1 / 2 + 1 / 2 * (2 * Real.exp (2 * R) - 1) = Real.exp (2 * R) by ring,
      Real.log_exp]
    ring
  have hMono : StrictMonoOn Rx (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    have hsq : a ^ 2 < b ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hab) (add_pos hb' ha')]
    unfold Rx awgnExpurgatedRateLimit
    apply mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) (by norm_num)
    have hSqrt := Real.sqrt_lt_sqrt (by positivity : 0 ≤ 1 + a ^ 2 / 4)
      (by linarith only [hsq] : 1 + a ^ 2 / 4 < 1 + b ^ 2 / 4)
    linarith only [hSqrt]
  exact ⟨Pmin_pos hR, hEq, fun P hP hRx =>
    hMono.injOn hP (Pmin_pos hR) (hRx.trans hEq.symm)⟩

private theorem closed_downward_subset_of_ray {a : ℝ} {S : Set ℝ}
    (hSub : S ⊆ Set.Ici a) (hClosed : IsClosed S)
    (hDown : ∀ {x y}, a ≤ x → x ≤ y → y ∈ S → x ∈ S) :
    S = ∅ ∨ (∃ b, a ≤ b ∧ S = Set.Icc a b) ∨ S = Set.Ici a := by
  rcases S.eq_empty_or_nonempty with hEmpty | hNonempty
  · exact Or.inl hEmpty
  by_cases hBdd : BddAbove S
  · have hSup := (isLUB_csSup hNonempty hBdd).mem_of_isClosed hNonempty hClosed
    refine Or.inr (Or.inl ⟨sSup S, hSub hSup, ?_⟩)
    exact Set.Subset.antisymm (fun x hx => ⟨hSub hx, le_csSup hBdd hx⟩)
      (fun _ hx => hDown hx.1 hx.2 hSup)
  · refine Or.inr (Or.inr (Set.Subset.antisymm hSub ?_))
    intro x hx
    by_contra hx'
    exact hBdd ⟨x, fun y hy => le_of_not_gt fun hxy => hx' (hDown hx hxy.le hy)⟩

/-- For either reliability convention the expurgated equality locus is empty,
a closed initial interval, or the whole expurgated power ray. -/
theorem theorem3_expurgated_equality_intervals (hIso : GaussianIsoperimetricEnlargement)
    (hSG : ShannonGallagerInput) {R : ℝ} (hR : 0 < R) :
    (let S := {P : ℝ | Pmin R ≤ P ∧ Fminus R P = Eex R P}
     S = ∅ ∨ (∃ b, Pmin R ≤ b ∧ S = Set.Icc (Pmin R) b) ∨ S = Set.Ici (Pmin R)) ∧
    (let S := {P : ℝ | Pmin R ≤ P ∧ Fplus R P = Eex R P}
     S = ∅ ∨ (∃ b, Pmin R ≤ b ∧ S = Set.Icc (Pmin R) b) ∨ S = Set.Ici (Pmin R)) := by
  have hPropagation := theorem3_downward_propagation hIso hSG hR
  have hE : Continuous (fun P : ℝ => Eex R P) := by
    unfold Eex awgnExpurgatedExponent
    fun_prop
  have hSub : Set.Ici (Pmin R) ⊆ Set.Ioi (0 : ℝ) :=
    fun _ h => (Pmin_pos hR).trans_le h
  constructor
  · exact closed_downward_subset_of_ray (fun _ h => h.1)
      (isClosed_Ici.isClosed_eq (hPropagation.2.2.1.mono hSub) hE.continuousOn)
      (fun hx hxy hy => ⟨hx, (hPropagation.2.1 _ _ hx hxy).1 hy.2⟩)
  · exact closed_downward_subset_of_ray (fun _ h => h.1)
      (isClosed_Ici.isClosed_eq (hPropagation.2.2.2.mono hSub) hE.continuousOn)
      (fun hx hxy hy => ⟨hx, (hPropagation.2.1 _ _ hx hxy).2.1 hy.2⟩)

/-- A strict improvement over the expurgated line propagates to larger power
for either operational limit convention. -/
theorem theorem3_strict_improvement_propagates (hIso : GaussianIsoperimetricEnlargement)
    {R P₁ P₂ : ℝ} (hR : 0 < R) (hP₁ : 0 < P₁) (hP₁₂ : P₁ ≤ P₂) :
    (Eex R P₁ < Fminus R P₁ → Eex R P₂ < Fminus R P₂) ∧
    (Eex R P₁ < Fplus R P₁ → Eex R P₂ < Fplus R P₂) := by
  have hP₂ := hP₁.trans_le hP₁₂
  have hLine (P : ℝ) (hP : 0 < P) :
      Eex R P / P = (1 - Real.sqrt (1 - Real.exp (-2 * R))) / 4 := by
    unfold Eex awgnExpurgatedExponent
    field_simp [hP.ne']
  have hMono := (theorem3_power_monotonicity hIso hR hP₁ hP₁₂).1
  have hTransfer {x y : ℝ} (hxy : x / P₁ ≤ y / P₂) (h : Eex R P₁ < x) : Eex R P₂ < y := by
    apply (div_lt_div_iff_of_pos_right hP₂).mp
    rw [hLine P₂ hP₂, ← hLine P₁ hP₁]
    exact (div_lt_div_of_pos_right h hP₁).trans_le hxy
  exact ⟨hTransfer hMono.1, hTransfer hMono.2⟩

/-! ### Theorem 3(3): Persistence of Cone Certification and Two-Sided Power Sandwich -/

/-- Probability-space `L^P`-norm monotonicity for spherical pair energy:
    for `0 < P₁ ≤ P₂`, `(S_min(n, M, P₁) / (M - 1))^(1/P₁) ≤ (S_min(n, M, P₂) / (M - 1))^(1/P₂)`. -/
lemma Smin_Lp_mono {n M : ℕ} {P₁ P₂ : ℝ} (hn : 1 ≤ n) (hM : 2 ≤ M)
    (hP₁ : 0 < P₁) (hP₁₂ : P₁ ≤ P₂) :
    (Smin n M P₁ / ((M : ℝ) - 1)) ^ (1 / P₁) ≤ (Smin n M P₂ / ((M : ℝ) - 1)) ^ (1 / P₂) := by
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hP₁ hP₁₂
  have hM_sub : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_ne : M ≠ 0 := by omega
  set q := P₂ / P₁ with hq
  have hq1 : 1 ≤ q := (one_le_div hP₁).mpr hP₁₂
  have hne2 : { s : ℝ | ∃ x : Fin M → Fin n → ℝ, IsSphericalCode n M P₂ x ∧ s = pairEnergy x }.Nonempty := by
    refine ⟨_, fun _ i => if i.1 = 0 then Real.sqrt ((n : ℝ) * P₂) else 0, ?_, rfl⟩
    intro m; unfold sqNorm
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * P₂)]
    · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbdd1 : BddBelow { s : ℝ | ∃ x : Fin M → Fin n → ℝ, IsSphericalCode n M P₁ x ∧ s = pairEnergy x } :=
    ⟨0, by rintro s ⟨y, _, rfl⟩; unfold pairEnergy
           exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
             Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)))⟩
  have hSmin1_nn : 0 ≤ Smin n M P₁ := le_csInf
    (by
      refine ⟨_, fun _ i => if i.1 = 0 then Real.sqrt ((n : ℝ) * P₁) else 0, ?_, rfl⟩
      intro m; unfold sqNorm
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp only [↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * P₁)]
      · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (by rintro s ⟨y, _, rfl⟩; unfold pairEnergy
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))))
  have hstep : ∀ y : Fin M → Fin n → ℝ, IsSphericalCode n M P₂ y →
      (Smin n M P₁ / ((M : ℝ) - 1)) ^ q ≤ pairEnergy y / ((M : ℝ) - 1) := by
    intro y hy
    set α := Real.sqrt (P₁ / P₂) with hα
    let x : Fin M → Fin n → ℝ := fun m r => α * y m r
    have hx : IsSphericalCode n M P₁ x := by
      intro m; unfold sqNorm x
      simp_rw [mul_pow, ← Finset.mul_sum]
      rw [show ∑ r : Fin n, y m r ^ 2 = (n : ℝ) * P₂ from hy m, hα, Real.sq_sqrt (by positivity)]
      field_simp [hP₂.ne']
    have hS1_le : Smin n M P₁ ≤ pairEnergy x := csInf_le hbdd1 ⟨x, hx, rfl⟩
    have hpow_le : (Smin n M P₁ / ((M : ℝ) - 1)) ^ q ≤ (pairEnergy x / ((M : ℝ) - 1)) ^ q :=
      Real.rpow_le_rpow (div_nonneg hSmin1_nn hM_sub.le) (div_le_div_of_nonneg_right hS1_le hM_sub.le) (by linarith)
    refine hpow_le.trans ?_
    let pairs : Finset (Fin M × Fin M) := Finset.univ.offDiag
    have hpairs_card : (pairs.card : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have h1 : M ≤ M * M := Nat.le_mul_self M
      rw [Nat.cast_sub h1, Nat.cast_mul]; ring
    have hpairs_pos : (0 : ℝ) < pairs.card := by rw [hpairs_card]; positivity
    let w : Fin M × Fin M → ℝ := fun _ => 1 / (pairs.card : ℝ)
    let g : Fin M × Fin M → ℝ := fun p => Real.exp (-sqDist (x p.1) (x p.2) / 8)
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ q) := convexOn_rpow hq1
    have hjensen := hconv.map_sum_le (t := pairs) (w := w) (p := g)
      (fun _ _ => by simp only [w]; positivity)
      (by simp only [w, Finset.sum_const, nsmul_eq_mul]; field_simp [hpairs_pos.ne'])
      (fun p _ => by simp only [g]; exact (Real.exp_pos _).le)
    have hsum_off : ∀ f : Fin M → Fin M → ℝ,
        ∑ p ∈ pairs, f p.1 p.2 = ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, f i j := by
      intro f
      calc ∑ p ∈ pairs, f p.1 p.2
          = ∑ p : Fin M × Fin M, if p.1 ≠ p.2 then f p.1 p.2 else 0 := by
            rw [← Finset.sum_filter]
            congr 1; ext ⟨i, j⟩; simp [pairs, Finset.mem_offDiag]
        _ = ∑ i : Fin M, ∑ j : Fin M, if i ≠ j then f i j else 0 := Fintype.sum_prod_type _
        _ = ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, f i j := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.sum_filter]
            congr 1; ext j; simp [Finset.mem_erase, ne_comm]
    have hlhs : ∑ p ∈ pairs, w p • g p = pairEnergy x / ((M : ℝ) - 1) := by
      have h1 : ∑ p ∈ pairs, w p • g p =
          (1 / (pairs.card : ℝ)) * ∑ p ∈ pairs, Real.exp (-sqDist (x p.1) (x p.2) / 8) := by
        simp only [w, g, smul_eq_mul, ← Finset.mul_sum]
      rw [h1, hsum_off (fun i j => Real.exp (-sqDist (x i) (x j) / 8)), hpairs_card]
      unfold pairEnergy
      set S_x := ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8)
      field_simp [hM_pos.ne', hM_sub.ne']
    have hrhs : ∑ p ∈ pairs, w p • (g p ^ q) = pairEnergy y / ((M : ℝ) - 1) := by
      have hgq : ∀ p : Fin M × Fin M, g p ^ q = Real.exp (-sqDist (y p.1) (y p.2) / 8) := by
        intro p
        simp only [g, ← Real.exp_mul]
        congr 1
        have hd : sqDist (x p.1) (x p.2) = (P₁ / P₂) * sqDist (y p.1) (y p.2) := by
          unfold sqDist x
          have h1 : ∀ r : Fin n, (α * y p.1 r - α * y p.2 r) ^ 2 = α ^ 2 * (y p.1 r - y p.2 r) ^ 2 :=
            fun r => by ring
          simp_rw [h1]
          rw [← Finset.mul_sum, hα, Real.sq_sqrt (by positivity)]
        rw [hd, hq]; field_simp [hP₁.ne', hP₂.ne']
      have h1 : ∑ p ∈ pairs, w p • (g p ^ q) =
          (1 / (pairs.card : ℝ)) * ∑ p ∈ pairs, Real.exp (-sqDist (y p.1) (y p.2) / 8) := by
        simp_rw [hgq]; simp only [w, smul_eq_mul, ← Finset.mul_sum]
      rw [h1, hsum_off (fun i j => Real.exp (-sqDist (y i) (y j) / 8)), hpairs_card]
      unfold pairEnergy
      set S_y := ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (y i) (y j) / 8)
      field_simp [hM_pos.ne', hM_sub.ne']
    rw [hlhs, hrhs] at hjensen
    exact hjensen
  have hle_sInf : (Smin n M P₁ / ((M : ℝ) - 1)) ^ q * ((M : ℝ) - 1) ≤ Smin n M P₂ := by
    refine le_csInf hne2 ?_
    rintro s ⟨y, hy, rfl⟩
    exact (le_div_iff₀ hM_sub).mp (hstep y hy)
  have hbase : (Smin n M P₁ / ((M : ℝ) - 1)) ^ q ≤ Smin n M P₂ / ((M : ℝ) - 1) :=
    (le_div_iff₀ hM_sub).mpr hle_sInf
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hSmin1_nn hM_sub.le) _) hbase (by positivity : 0 ≤ 1 / P₂)
  rw [← Real.rpow_mul (div_nonneg hSmin1_nn hM_sub.le), hq] at hrpow
  have hexp : P₂ / P₁ * (1 / P₂) = 1 / P₁ := by field_simp [hP₁.ne', hP₂.ne']
  rw [hexp] at hrpow
  exact hrpow

/-- **Theorem 3(3) (Persistence of cone certification and two-sided power sandwich):**
    Whenever `0 < P₁ ≤ P₂` and `ψ_{P₁}(F⁻(R, P₁), R) ≥ R`, then `ψ_{P₂}(F⁻(R, P₂), R) ≥ R`
    persists and `0 ≤ F⁻(R, P₂)/P₂ - F⁻(R, P₁)/P₁ ≤ R (P₁⁻¹ - P₂⁻¹)` (and likewise for `F⁺`). -/
theorem theorem3_power_sandwich (hS : SphericalDisintegrationInput) (hIso : GaussianIsoperimetricEnlargement)
    {R P₁ P₂ : ℝ} (hR : 0 < R) (hP₁ : 0 < P₁) (hP₁₂ : P₁ ≤ P₂) :
    ((R : EReal) ≤ psiP (Fminus R P₁) R P₁ →
      (R : EReal) ≤ psiP (Fminus R P₂) R P₂ ∧
      0 ≤ Fminus R P₂ / P₂ - Fminus R P₁ / P₁ ∧
      Fminus R P₂ / P₂ - Fminus R P₁ / P₁ ≤ R * (1 / P₁ - 1 / P₂)) ∧
    ((R : EReal) ≤ psiP (Fplus R P₁) R P₁ →
      (R : EReal) ≤ psiP (Fplus R P₂) R P₂ ∧
      0 ≤ Fplus R P₂ / P₂ - Fplus R P₁ / P₁ ∧
      Fplus R P₂ / P₂ - Fplus R P₁ / P₁ ≤ R * (1 / P₁ - 1 / P₂)) := by
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hP₁ hP₁₂
  -- Helper: persistence of ψ_{P₁}(F₁, R) ≥ R ⇒ ψ_{P₂}(F₂, R) ≥ R whenever F₁/P₁ ≤ F₂/P₂
  have hpersist : ∀ {F₁ F₂ : ℝ}, 0 ≤ F₁ → F₁ ≤ P₁ / 4 → F₂ ≤ P₂ / 4 →
      F₁ / P₁ ≤ F₂ / P₂ → (R : EReal) ≤ psiP F₁ R P₁ → (R : EReal) ≤ psiP F₂ R P₂ := by
    intro F₁ F₂ hF₁0 hF₁P hF₂P hratio hpsi1
    set Fhat := (P₂ / P₁) * F₁ with hFhat
    have hFhat_le_F2 : Fhat ≤ F₂ := by
      have := (div_le_div_iff₀ hP₁ hP₂).mp hratio
      rw [hFhat, div_mul_eq_mul_div, div_le_iff₀ hP₁]; linarith
    have hFhat_nn : 0 ≤ Fhat := by positivity
    have hFhat_le_P2 : Fhat ≤ P₂ / 4 := hFhat_le_F2.trans hF₂P
    -- Show muP F₁ R P₁ ≤ muP Fhat R P₂ ≤ muP F₂ R P₂
    have hmu1 : muP F₁ R P₁ ≤ muP Fhat R P₂ := by
      have h4F : 4 * Fhat / P₂ = 4 * F₁ / P₁ := by
        rw [hFhat]; field_simp [hP₁.ne', hP₂.ne']
      have hs_le : sMax Fhat R P₂ ≤ sMax F₁ R P₁ := by
        have hx_le : 4 * (Fhat + R) / P₂ ≤ 4 * (F₁ + R) / P₁ := by
          have h1 : 4 * (Fhat + R) / P₂ = 4 * F₁ / P₁ + 4 * R / P₂ := by
            rw [hFhat]; field_simp [hP₁.ne', hP₂.ne']
          have h2 : 4 * (F₁ + R) / P₁ = 4 * F₁ / P₁ + 4 * R / P₁ := by ring
          have h3 : 4 * R / P₂ ≤ 4 * R / P₁ := div_le_div_of_nonneg_left (by positivity) hP₁ hP₁₂
          linarith
        unfold sMax
        by_cases h1 : 4 * (Fhat + R) ≤ P₂ <;> by_cases h2 : 4 * (F₁ + R) ≤ P₁ <;>
          simp only [h1, h2, ↓reduceIte]
        · set x2 := 4 * (Fhat + R) / P₂
          set x1 := 4 * (F₁ + R) / P₁
          have hx1_le1 : x1 ≤ 1 := (div_le_one hP₁).mpr h2
          nlinarith
        · set x2 := 4 * (Fhat + R) / P₂
          nlinarith [sq_nonneg (x2 - 1)]
        · exfalso; push Not at h1
          have : 1 < 4 * (Fhat + R) / P₂ := (one_lt_div hP₂).mpr h1
          have : 4 * (F₁ + R) / P₁ ≤ 1 := (div_le_one hP₁).mpr h2
          linarith
        · exact le_rfl
      have hs1 := sMax_pos hP₁ hR hF₁0
      have hs2 := sMax_pos hP₂ hR hFhat_nn
      have hd1 := cone_denom_pos hP₁ hR hF₁0 hF₁P
      have hd2 := cone_denom_pos hP₂ hR hFhat_nn hFhat_le_P2
      unfold muP
      have hrew1 : F₁ * sMax F₁ R P₁ / (2 * sMax F₁ R P₁ - 4 * F₁ / P₁) =
          F₁ / (2 - (4 * F₁ / P₁) / sMax F₁ R P₁) := by field_simp [hs1.ne', hd1.ne']
      have hrew2 : Fhat * sMax Fhat R P₂ / (2 * sMax Fhat R P₂ - 4 * Fhat / P₂) =
          Fhat / (2 - (4 * F₁ / P₁) / sMax Fhat R P₂) := by
        rw [h4F]; field_simp [hs2.ne', hd2.ne']
      rw [hrew1, hrew2]
      have hden1 : 0 < 2 - (4 * F₁ / P₁) / sMax F₁ R P₁ := by
        have : 2 - (4 * F₁ / P₁) / sMax F₁ R P₁ = (2 * sMax F₁ R P₁ - 4 * F₁ / P₁) / sMax F₁ R P₁ := by
          field_simp [hs1.ne']
        rw [this]; exact div_pos hd1 hs1
      have hden2 : 0 < 2 - (4 * F₁ / P₁) / sMax Fhat R P₂ := by
        have : 2 - (4 * F₁ / P₁) / sMax Fhat R P₂ = (2 * sMax Fhat R P₂ - 4 * Fhat / P₂) / sMax Fhat R P₂ := by
          rw [h4F]; field_simp [hs2.ne']
        rw [this]; exact div_pos hd2 hs2
      have hden_le : 2 - (4 * F₁ / P₁) / sMax Fhat R P₂ ≤ 2 - (4 * F₁ / P₁) / sMax F₁ R P₁ := by
        have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * F₁ / P₁) hs2 hs_le
        linarith
      have hF1_le_Fhat : F₁ ≤ Fhat := by
        rw [hFhat, div_mul_eq_mul_div, le_div_iff₀ hP₁]; nlinarith
      rw [div_le_div_iff₀ hden1 hden2]; nlinarith
    have hmu2 : muP Fhat R P₂ ≤ muP F₂ R P₂ := muP_mono_F_le hP₂ hR hFhat_nn hFhat_le_F2 hF₂P
    have hmu := hmu1.trans hmu2
    have hpsi_le : psiP F₁ R P₁ ≤ psiP F₂ R P₂ := by
      unfold psiP
      split_ifs with ha hb
      · exact EReal.coe_le_coe_iff.mpr (by
          have := Real.log_le_log (by linarith) (by linarith : 1 - muP F₂ R P₂ ≤ 1 - muP F₁ R P₁)
          linarith)
      · exact le_top
      · exfalso; linarith
      · exact le_rfl
    exact hpsi1.trans hpsi_le
  -- Asymptotic L^P monotonicity of G±: (G±(R, P₂) + R) / P₂ ≤ (G±(R, P₁) + R) / P₁
  have hG_Lp : (Gminus R P₂ + R) / P₂ ≤ (Gminus R P₁ + R) / P₁ ∧
      (Gplus R P₂ + R) / P₂ ≤ (Gplus R P₁ + R) / P₁ := by
    -- From Smin_Lp_mono: for n ≥ 1, (Gn n R P₂ + (1/n) log(Mn - 1)) / P₂ ≤ (Gn n R P₁ + (1/n) log(Mn - 1)) / P₁
    have hfin : ∀ n : ℕ, 1 ≤ n →
        (Gn n R P₂ + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) / P₂ ≤
        (Gn n R P₁ + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) / P₁ := by
      intro n hn
      have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
      have hM_sub : (0 : ℝ) < (Mn n R : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
        linarith
      have hS_pos : ∀ P : ℝ, 0 < P → 0 < Smin n (Mn n R) P := by
        intro P hP
        have hlb : Real.exp (-(n : ℝ) * P / 2) ≤ Smin n (Mn n R) P := by
          refine le_csInf ?_ ?_
          · refine ⟨_, fun _ i => if i.1 = 0 then Real.sqrt ((n : ℝ) * P) else 0, ?_, rfl⟩
            intro m; unfold sqNorm
            rw [Finset.sum_eq_single ⟨0, hn⟩]
            · simp only [↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * P)]
            · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rintro s ⟨x, hx, rfl⟩
            unfold pairEnergy
            have hMpos : (0 : ℝ) < Mn n R := by exact_mod_cast (by omega : 0 < Mn n R)
            have hsum1 : ∀ i : Fin (Mn n R),
                Real.exp (-(n : ℝ) * P / 2) ≤
                ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by
              intro i
              have hcard : 1 ≤ (Finset.univ.erase i).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
                omega
              calc Real.exp (-(n : ℝ) * P / 2)
                  ≤ ((Finset.univ.erase i).card : ℝ) * Real.exp (-(n : ℝ) * P / 2) := by
                    have : (1 : ℝ) ≤ (Finset.univ.erase i).card := by exact_mod_cast hcard
                    nlinarith [Real.exp_pos (-(n : ℝ) * P / 2)]
                _ = ∑ _j ∈ Finset.univ.erase i, Real.exp (-(n : ℝ) * P / 2) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ _ := Finset.sum_le_sum (fun j _ => Real.exp_le_exp.mpr (by
                    have h4 := InfoTheory.PaperProofs.AwgnReliabilityFinite.sqDist_le (x i) (x j)
                      (hx i).le (hx j).le
                    unfold sqDist; linarith))
            have hsum2 : (Mn n R : ℝ) * Real.exp (-(n : ℝ) * P / 2) ≤
                ∑ i : Fin (Mn n R), ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by
              calc (Mn n R : ℝ) * Real.exp (-(n : ℝ) * P / 2)
                  = ∑ _i : Fin (Mn n R), Real.exp (-(n : ℝ) * P / 2) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ ≤ _ := Finset.sum_le_sum (fun i _ => hsum1 i)
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hMpos]; linarith
        exact lt_of_lt_of_le (Real.exp_pos _) hlb
      have hlp := Smin_Lp_mono hn hM2 hP₁ hP₁₂
      have hpos1 : 0 < Smin n (Mn n R) P₁ / ((Mn n R : ℝ) - 1) := div_pos (hS_pos P₁ hP₁) hM_sub
      have hpos2 : 0 < Smin n (Mn n R) P₂ / ((Mn n R : ℝ) - 1) := div_pos (hS_pos P₂ hP₂) hM_sub
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos1 _) hlp
      rw [Real.log_rpow hpos1, Real.log_rpow hpos2,
        Real.log_div (hS_pos P₁ hP₁).ne' hM_sub.ne', Real.log_div (hS_pos P₂ hP₂).ne' hM_sub.ne'] at hlog
      unfold Gn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hmul : -(1 / (n : ℝ)) * (1 / P₂ * (Real.log (Smin n (Mn n R) P₂) - Real.log ((Mn n R : ℝ) - 1))) ≤
          -(1 / (n : ℝ)) * (1 / P₁ * (Real.log (Smin n (Mn n R) P₁) - Real.log ((Mn n R : ℝ) - 1))) :=
        mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
      have h1 : -(1 / (n : ℝ)) * (1 / P₁ * (Real.log (Smin n (Mn n R) P₁) - Real.log ((Mn n R : ℝ) - 1))) =
          (-(1 / (n : ℝ)) * Real.log (Smin n (Mn n R) P₁) + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) / P₁ := by
        ring
      have h2 : -(1 / (n : ℝ)) * (1 / P₂ * (Real.log (Smin n (Mn n R) P₂) - Real.log ((Mn n R : ℝ) - 1))) =
          (-(1 / (n : ℝ)) * Real.log (Smin n (Mn n R) P₂) + (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) / P₂ := by
        ring
      linarith
    -- Pass to liminf/limsup using (1/n) log (Mn - 1) → R
    have hlogM : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1)) atTop (𝓝 R) := by
      have h_ub : ∀ᶠ n : ℕ in atTop, (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1) ≤ R := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
        have hpos : (0 : ℝ) < (Mn n R : ℝ) - 1 := by
          have : (2 : ℝ) ≤ Mn n R := by exact_mod_cast hM2
          linarith
        have hlt : (Mn n R : ℝ) - 1 < Real.exp ((n : ℝ) * R) := by
          have := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le; unfold Mn; linarith
        have hlog : Real.log ((Mn n R : ℝ) - 1) ≤ (n : ℝ) * R :=
          (Real.log_le_log hpos hlt.le).trans (by rw [Real.log_exp])
        have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
        have h2 : (1 / (n : ℝ)) * ((n : ℝ) * R) = R := by field_simp
        linarith
      have h_lb : ∀ᶠ n : ℕ in atTop, R - Real.log 2 / (n : ℝ) ≤
          (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / R)
        filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        have hnN : N ≤ n := le_trans (le_max_left _ _) hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hexp2 : 2 ≤ Real.exp ((n : ℝ) * R) := by
          have h1 : Real.log 2 < (n : ℝ) * R := by
            have hN' : (N : ℝ) ≤ n := by exact_mod_cast hnN
            have := (div_lt_iff₀ hR).mp (lt_of_lt_of_le hN hN'); linarith
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp ((n : ℝ) * R) := Real.exp_le_exp.mpr h1.le
        have hM_ge : Real.exp ((n : ℝ) * R) / 2 ≤ (Mn n R : ℝ) - 1 := by
          have := Nat.le_ceil (Real.exp ((n : ℝ) * R)); unfold Mn; linarith
        have hlog := Real.log_le_log (by positivity) hM_ge
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
        have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
        have h2 : (1 / (n : ℝ)) * ((n : ℝ) * R - Real.log 2) = R - Real.log 2 / (n : ℝ) := by field_simp
        linarith
      have hlow_t : Tendsto (fun n : ℕ => R - Real.log 2 / (n : ℝ)) atTop (𝓝 R) := by
        have h0 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log 2)
        simpa using tendsto_const_nhds.sub h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds h_lb h_ub
    -- For every δ > 0, eventually Gn n R P₂ / P₂ + R / P₂ - δ ≤ Gn n R P₁ / P₁ + R / P₁ + δ
    have hlim_eps : ∀ δ : ℝ, 0 < δ →
        (Gminus R P₂ + R) / P₂ - δ ≤ (Gminus R P₁ + R) / P₁ + δ ∧
        (Gplus R P₂ + R) / P₂ - δ ≤ (Gplus R P₁ + R) / P₁ + δ := by
      intro δ hδ
      have hev1 : ∀ᶠ n : ℕ in atTop,
          |(1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1) - R| < δ * P₁ :=
        Metric.tendsto_atTop.mp hlogM (δ * P₁) (by positivity) |> fun ⟨N, hN⟩ =>
          Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
      have hev2 : ∀ᶠ n : ℕ in atTop,
          |(1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1) - R| < δ * P₂ :=
        Metric.tendsto_atTop.mp hlogM (δ * P₂) (by positivity) |> fun ⟨N, hN⟩ =>
          Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
      have hev_ineq : ∀ᶠ n : ℕ in atTop,
          Gn n R P₂ / P₂ + R / P₂ - δ ≤ Gn n R P₁ / P₁ + R / P₁ + δ := by
        filter_upwards [Filter.eventually_ge_atTop 1, hev1, hev2] with n hn h1 h2
        have hf := hfin n hn
        have hb1 : (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1) / P₁ ≤ R / P₁ + δ := by
          have hlt := (abs_lt.mp h1).2
          rw [div_le_iff₀ hP₁]
          have hrew : (R / P₁ + δ) * P₁ = R + δ * P₁ := by field_simp [hP₁.ne']
          linarith
        have hb2 : R / P₂ - δ ≤ (1 / (n : ℝ)) * Real.log ((Mn n R : ℝ) - 1) / P₂ := by
          have hlt := (abs_lt.mp h2).1
          rw [le_div_iff₀ hP₂]
          have hrew : (R / P₂ - δ) * P₂ = R - δ * P₂ := by field_simp [hP₂.ne']
          linarith
        rw [add_div, add_div] at hf
        linarith
      -- Direct affine liminf/limsup transformation: f ↦ f / P + c
      have haff : ∀ (P c : ℝ), 0 < P →
          liminf (fun n => Gn n R P / P + c) atTop = Gminus R P / P + c ∧
          limsup (fun n => Gn n R P / P + c) atTop = Gplus R P / P + c := by
        intro P c hP
        have hbdd := isBoundedUnder_Gn hR hP
        have h_ub : IsBoundedUnder (· ≤ ·) atTop (fun n => Gn n R P / P + c) := by
          obtain ⟨B, hB⟩ := hbdd.1; rw [Filter.eventually_map] at hB
          exact ⟨B / P + c, Filter.eventually_map.mpr (hB.mono fun _ h => by
            have := div_le_div_of_nonneg_right h hP.le; linarith)⟩
        have h_lb : IsBoundedUnder (· ≥ ·) atTop (fun n => Gn n R P / P + c) := by
          obtain ⟨B, hB⟩ := hbdd.2; rw [Filter.eventually_map] at hB
          exact ⟨B / P + c, Filter.eventually_map.mpr (hB.mono fun _ h => by
            have := div_le_div_of_nonneg_right h hP.le; linarith)⟩
        constructor
        · apply le_antisymm
          · by_contra hgt; push Not at hgt
            set ε := (liminf (fun n => Gn n R P / P + c) atTop - (Gminus R P / P + c)) / 2 with hε_def
            have hε : 0 < ε := by linarith
            have hev := Filter.eventually_lt_of_lt_liminf
              (by linarith : Gminus R P / P + c + ε < liminf (fun n => Gn n R P / P + c) atTop) h_lb
            have hle : Gminus R P + ε * P ≤ Gminus R P := by
              refine le_liminf_of_le hbdd.1.isCoboundedUnder_ge (hev.mono fun n hn => ?_)
              have h1 : Gminus R P / P + ε < Gn n R P / P := by linarith
              have h2 := (div_lt_div_iff_of_pos_right hP).mp (by
                have : Gminus R P / P + ε = (Gminus R P + ε * P) / P := by field_simp [hP.ne']
                linarith : (Gminus R P + ε * P) / P < Gn n R P / P)
              exact h2.le
            nlinarith
          · by_contra hgt; push Not at hgt
            set ε := (Gminus R P / P + c - liminf (fun n => Gn n R P / P + c) atTop) / 2 with hε_def
            have hε : 0 < ε := by linarith
            have hev := Filter.eventually_lt_of_lt_liminf
              (by nlinarith : Gminus R P - ε * P < Gminus R P) hbdd.2
            have hle : Gminus R P / P + c - ε ≤ liminf (fun n => Gn n R P / P + c) atTop := by
              refine le_liminf_of_le h_ub.isCoboundedUnder_ge (hev.mono fun n hn => ?_)
              have h1 : (Gminus R P - ε * P) / P < Gn n R P / P := div_lt_div_of_pos_right hn hP
              have h2 : (Gminus R P - ε * P) / P = Gminus R P / P - ε := by field_simp [hP.ne']
              linarith
            linarith
        · apply le_antisymm
          · by_contra hgt; push Not at hgt
            set ε := (limsup (fun n => Gn n R P / P + c) atTop - (Gplus R P / P + c)) / 2 with hε_def
            have hε : 0 < ε := by linarith
            have hfreq := Filter.frequently_lt_of_lt_limsup h_lb.isCoboundedUnder_le
              (by linarith : Gplus R P / P + c + ε < limsup (fun n => Gn n R P / P + c) atTop)
            have hle : Gplus R P + ε * P ≤ Gplus R P := by
              refine Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn => ?_) hbdd.1
              have h1 : Gplus R P / P + ε < Gn n R P / P := by linarith
              have h2 := (div_lt_div_iff_of_pos_right hP).mp (by
                have : Gplus R P / P + ε = (Gplus R P + ε * P) / P := by field_simp [hP.ne']
                linarith : (Gplus R P + ε * P) / P < Gn n R P / P)
              exact h2.le
            nlinarith
          · by_contra hgt; push Not at hgt
            set ε := (Gplus R P / P + c - limsup (fun n => Gn n R P / P + c) atTop) / 2 with hε_def
            have hε : 0 < ε := by linarith
            have hfreq := Filter.frequently_lt_of_lt_limsup hbdd.2.isCoboundedUnder_le
              (by nlinarith : Gplus R P - ε * P < Gplus R P)
            have hle : Gplus R P / P + c - ε ≤ limsup (fun n => Gn n R P / P + c) atTop := by
              refine Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn => ?_) h_ub
              have h1 : (Gplus R P - ε * P) / P < Gn n R P / P := div_lt_div_of_pos_right hn hP
              have h2 : (Gplus R P - ε * P) / P = Gplus R P / P - ε := by field_simp [hP.ne']
              linarith
            linarith
      have hbdd1 := isBoundedUnder_Gn hR hP₁
      have hbdd2 := isBoundedUnder_Gn hR hP₂
      have hbdd1_up : IsBoundedUnder (· ≤ ·) atTop (fun n => Gn n R P₁ / P₁ + (R / P₁ + δ)) := by
        obtain ⟨B, hB⟩ := hbdd1.1; rw [Filter.eventually_map] at hB
        exact ⟨B / P₁ + (R / P₁ + δ), Filter.eventually_map.mpr (hB.mono fun _ hn => by
          have := div_le_div_of_nonneg_right hn hP₁.le; linarith)⟩
      have hbdd2_lo : IsBoundedUnder (· ≥ ·) atTop (fun n => Gn n R P₂ / P₂ + (R / P₂ - δ)) := by
        obtain ⟨B, hB⟩ := hbdd2.2; rw [Filter.eventually_map] at hB
        exact ⟨B / P₂ + (R / P₂ - δ), Filter.eventually_map.mpr (hB.mono fun _ hn => by
          have := div_le_div_of_nonneg_right hn hP₂.le; linarith)⟩
      have hev_ineq' : ∀ᶠ n : ℕ in atTop,
          Gn n R P₂ / P₂ + (R / P₂ - δ) ≤ Gn n R P₁ / P₁ + (R / P₁ + δ) :=
        hev_ineq.mono fun _ h => by linarith
      have hli := liminf_le_liminf hev_ineq' hbdd2_lo hbdd1_up.isCoboundedUnder_ge
      have hls := limsup_le_limsup hev_ineq' hbdd2_lo.isCoboundedUnder_le hbdd1_up
      rw [(haff P₁ (R / P₁ + δ) hP₁).1, (haff P₂ (R / P₂ - δ) hP₂).1] at hli
      rw [(haff P₁ (R / P₁ + δ) hP₁).2, (haff P₂ (R / P₂ - δ) hP₂).2] at hls
      exact ⟨by rw [add_div, add_div]; linarith, by rw [add_div, add_div]; linarith⟩
    constructor
    · by_contra hgt; push Not at hgt
      have := (hlim_eps (((Gminus R P₂ + R) / P₂ - (Gminus R P₁ + R) / P₁) / 4) (by linarith)).1
      linarith
    · by_contra hgt; push Not at hgt
      have := (hlim_eps (((Gplus R P₂ + R) / P₂ - (Gplus R P₁ + R) / P₁) / 4) (by linarith)).2
      linarith
  have hmono := (theorem3_power_monotonicity hIso hR hP₁ hP₁₂).1
  have hThm1_1 := theorem1_cone_pair_energy hS hP₁ hR
  have hThm1_2 := theorem1_cone_pair_energy hS hP₂ hR
  constructor
  · intro hpsi1
    have hpsi2 := hpersist hThm1_1.1.1 (hThm1_1.1.2.1.trans hThm1_1.1.2.2)
      (hThm1_2.1.2.1.trans hThm1_2.1.2.2) hmono.1 hpsi1
    have heq1 : Gminus R P₁ = Fminus R P₁ := hThm1_1.2.2.2.1 hpsi1
    have heq2 : Gminus R P₂ = Fminus R P₂ := hThm1_2.2.2.2.1 hpsi2
    have hG := hG_Lp.1
    rw [heq1, heq2, add_div, add_div] at hG
    refine ⟨hpsi2, by linarith [hmono.1], ?_⟩
    have : R * (1 / P₁ - 1 / P₂) = R / P₁ - R / P₂ := by ring
    linarith
  · intro hpsi1
    have hpsi2 := hpersist (hThm1_1.1.1.trans hThm1_1.1.2.1) hThm1_1.1.2.2
      hThm1_2.1.2.2 hmono.2 hpsi1
    have heq1 : Gplus R P₁ = Fplus R P₁ := hThm1_1.2.2.2.2.1 hpsi1
    have heq2 : Gplus R P₂ = Fplus R P₂ := hThm1_2.2.2.2.2.1 hpsi2
    have hG := hG_Lp.2
    rw [heq1, heq2, add_div, add_div] at hG
    refine ⟨hpsi2, by linarith [hmono.2], ?_⟩
    have : R * (1 / P₁ - 1 / P₂) = R / P₁ - R / P₂ := by ring
    linarith

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
