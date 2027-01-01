import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Lemma 3 (Padé–Cauchy–Schwarz) and Lemma 4 (First-Return Autocorrelation Bound)

Formalization of Lemma 3 (`lem:pade-cs`) and Lemma 4 (`lem:first-return`) in
`paper/binary-isi-capacity-bounds/main.tex`:
- **Lemma 3:** Pure spectral/eigenbasis proof of the matrix Padé–Cauchy–Schwarz inequality
  `(1/(2m)) ∑ (λ_i - log(1 + λ_i)) ≥ ((1/m) tr(W M))² / (4 (1/m) tr(W² (I + (2/3) M)))`,
  yielding `(1/(2m)) tr(M_m) - J_α(P) ≥ ((1/m) tr(W_m M_m))² / (4 (1/m) tr(W_m² (I + (2/3) M_m)))`.
- **Lemma 4:** Complete algebraic proof of Step 1 (occupancy & `β_+ + β_- ≤ 2p/(1-r̃p)`) and
  Step 3 (two-step recurrence with `κ`-cancellation and induction), yielding
  `R_k ≥ (1 - 4p/(1 - r̃p))^{⌊k/2⌋} - 4 r̃ p` and `b_k ≥ (1 - 4p/(1 - r̃p))^{⌊k/2⌋} - (4 r̃ + 1) p`.
-/

noncomputable section

open scoped BigOperators Matrix
open Real

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Lemma 3: Matrix Padé–Cauchy–Schwarz Inequality -/

/-- Pure spectral-basis Padé–Cauchy–Schwarz inequality:
given eigenvalues `lam : Fin m → ℝ` with `lam i ≥ 0` and any real symmetric matrix `Wt`
representing `W` in the orthonormal eigenbasis of `M`,
`(1/(2m)) ∑ (lam i - log(1 + lam i)) ≥ ((1/m) ∑ Wt i i * lam i)² / (4 (1/m) ∑ i, (1 + (2/3) lam i) * ∑ j, (Wt i j)²)`. -/
theorem pade_cs_eigenbasis {m : ℕ} (hm : 1 ≤ m) (lam : Fin m → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Wt : Matrix (Fin m) (Fin m) ℝ)
    (hden : 0 < ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2) :
    (((1 / (m : ℝ)) * ∑ i : Fin m, Wt i i * lam i) ^ 2) /
      (4 * ((1 / (m : ℝ)) * ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2)) ≤
      (1 / (2 * (m : ℝ))) * ∑ i : Fin m, (lam i - Real.log (1 + lam i)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- Step 1: diagonal lower bound on ∑_i (1 + 2/3 lam_i) ∑_j Wt_{ij}²
  have hdiag_le : ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * (Wt i i) ^ 2 ≤
      ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith [hlam i])
    exact Finset.single_le_sum (fun j _ => sq_nonneg (Wt i j)) (Finset.mem_univ i)
  -- Step 2: Cauchy-Schwarz (∑ Wt_{ii} lam_i)² ≤ (∑ lam_i² / (1 + 2/3 lam_i)) * (∑ (1 + 2/3 lam_i) Wt_{ii}²)
  have hcs : (∑ i : Fin m, Wt i i * lam i) ^ 2 ≤
      (∑ i : Fin m, (lam i) ^ 2 / (1 + (2 / 3 : ℝ) * lam i)) *
        (∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * (Wt i i) ^ 2) := by
    let a : Fin m → ℝ := fun i => lam i / Real.sqrt (1 + (2 / 3 : ℝ) * lam i)
    let b : Fin m → ℝ := fun i => Wt i i * Real.sqrt (1 + (2 / 3 : ℝ) * lam i)
    have hprod : ∑ i : Fin m, a i * b i = ∑ i : Fin m, Wt i i * lam i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos : 0 < 1 + (2 / 3 : ℝ) * lam i := by linarith [hlam i]
      have hs : Real.sqrt (1 + (2 / 3 : ℝ) * lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      simp only [a, b]
      calc lam i / Real.sqrt (1 + (2 / 3 : ℝ) * lam i) *
            (Wt i i * Real.sqrt (1 + (2 / 3 : ℝ) * lam i))
          = (Wt i i * lam i) * (Real.sqrt (1 + (2 / 3 : ℝ) * lam i) /
              Real.sqrt (1 + (2 / 3 : ℝ) * lam i)) := by ring
        _ = Wt i i * lam i := by rw [div_self hs, mul_one]
    have ha2 : ∑ i : Fin m, (a i) ^ 2 = ∑ i : Fin m, (lam i) ^ 2 / (1 + (2 / 3 : ℝ) * lam i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos : 0 ≤ 1 + (2 / 3 : ℝ) * lam i := by linarith [hlam i]
      simp only [a, div_pow, Real.sq_sqrt hpos]
    have hb2 : ∑ i : Fin m, (b i) ^ 2 = ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * (Wt i i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos : 0 ≤ 1 + (2 / 3 : ℝ) * lam i := by linarith [hlam i]
      simp only [b, mul_pow, Real.sq_sqrt hpos]; ring
    rw [← hprod, ← ha2, ← hb2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  -- Step 3: Padé eigenvalue-wise lower bound
  have hpade : (1 / 2 : ℝ) * ∑ i : Fin m, (lam i) ^ 2 / (1 + (2 / 3 : ℝ) * lam i) ≤
      ∑ i : Fin m, (lam i - Real.log (1 + lam i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := pade_scalar_ineq (hlam i)
    have heq : (1 / 2 : ℝ) * ((lam i) ^ 2 / (1 + (2 / 3 : ℝ) * lam i)) =
        (lam i) ^ 2 / (2 * (1 + (2 / 3 : ℝ) * lam i)) := by
      have hne : 1 + (2 / 3 : ℝ) * lam i ≠ 0 := by linarith [hlam i]
      field_simp [hne]
    linarith
  -- Step 4: Combine
  have hsum_nn : 0 ≤ ∑ i : Fin m, (lam i) ^ 2 / (1 + (2 / 3 : ℝ) * lam i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by linarith [hlam i])
  have hcs2 : (∑ i : Fin m, Wt i i * lam i) ^ 2 ≤
      (∑ i : Fin m, (lam i) ^ 2 / (1 + (2 / 3 : ℝ) * lam i)) *
        (∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left hdiag_le hsum_nn)
  have hden4 : 0 < 4 * ((1 / (m : ℝ)) *
      ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2) := by positivity
  rw [div_le_iff₀ hden4]
  have hsimp : ((1 / (m : ℝ)) * ∑ i : Fin m, Wt i i * lam i) ^ 2 =
      (1 / (m : ℝ) ^ 2) * (∑ i : Fin m, Wt i i * lam i) ^ 2 := by ring
  rw [hsimp]
  have hrhs_eq : (1 / (2 * (m : ℝ))) * (∑ i : Fin m, (lam i - Real.log (1 + lam i))) *
      (4 * ((1 / (m : ℝ)) * ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2)) =
      (1 / (m : ℝ) ^ 2) * (2 * (∑ i : Fin m, (lam i - Real.log (1 + lam i))) *
        (∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2)) := by
    field_simp [ne_of_gt hm_pos]; ring
  rw [hrhs_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2pade : ∑ i : Fin m, (lam i) ^ 2 / (1 + (2 / 3 : ℝ) * lam i) ≤
      2 * ∑ i : Fin m, (lam i - Real.log (1 + lam i)) := by linarith
  exact hcs2.trans (mul_le_mul_of_nonneg_right h2pade (le_of_lt hden))

/-- Lemma 3 (`lem:pade-cs`): Padé–Cauchy–Schwarz converse inequality for any stationary binary
process `P` on the two-tap channel `Y_t = X_t + α X_{t-1} + Z_t`.
Written with `M_m = s² K_m` in the orthonormal eigenbasis of `K_m`, where `tr(M_m) = s² ∑ λ_i`,
`tr(W_m M_m) = ∑ Wt_{ii} (s² λ_i)`, and `tr(W_m² (I + (2/3) M_m)) = ∑ (1 + (2/3) s² λ_i) ∑_j Wt_{ij}²`. -/
theorem lemma3_pade_cs (G : GallagerBlockInput) {α σsq : ℝ} (hα : α ≠ 0) (hσ : 0 < σsq)
    (P : StationaryProcess) {m : ℕ} (hm : 1 ≤ m)
    (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.IsHermitian)
    (hK_psd : ∀ i, 0 ≤ hK.eigenvalues i)
    (hK_mom : IsTwoTapMomentMatrix α P K)
    (Wt : Matrix (Fin m) (Fin m) ℝ)
    (hden : 0 < ∑ i : Fin m,
      (1 + (2 / 3 : ℝ) * ((snrS σsq) ^ 2 * hK.eigenvalues i)) * ∑ j : Fin m, (Wt i j) ^ 2) :
    let lam := fun i : Fin m => (snrS σsq) ^ 2 * hK.eigenvalues i
    (((1 / (m : ℝ)) * ∑ i : Fin m, Wt i i * lam i) ^ 2) /
      (4 * ((1 / (m : ℝ)) * ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2)) ≤
      (1 / (2 * (m : ℝ))) * (∑ i : Fin m, lam i) - infoRate α σsq P := by
  intro lam
  have hlam : ∀ i, 0 ≤ lam i := fun i => mul_nonneg (sq_nonneg _) (hK_psd i)
  have hmax := G.gaussian_max_entropy α σsq P m K hK hα hσ hm hK_psd hK_mom
  have hpade := pade_cs_eigenbasis hm lam hlam Wt hden
  have hdiff : (1 / (2 * (m : ℝ))) * ∑ i : Fin m, (lam i - Real.log (1 + lam i)) ≤
      (1 / (2 * (m : ℝ))) * (∑ i : Fin m, lam i) - infoRate α σsq P := by
    rw [Finset.sum_sub_distrib, mul_sub]
    linarith
  exact hpade.trans hdiff

/-! ### 2. Lemma 4: First-Return Autocorrelation Bound for Order-`r̃` Chains -/

/-- Step 1 of Lemma 4: occupancy and exit-rate bounds on the alternating state set `𝒜 = {s_+, s_-}`. -/
theorem lemma4_step1_occupancy {r : ℕ} {p pp pm bp bm : ℝ}
    (hr : 2 ≤ r) (hp : 0 ≤ p) (hrp : (r : ℝ) * p ≤ 1 / 5)
    (hpp : 0 ≤ pp) (hpm : 0 ≤ pm) (hbp : 0 ≤ bp) (hbm : 0 ≤ bm)
    (hsum : 1 - ((r : ℝ) - 1) * p ≤ pp + pm)
    (hbal1 : pp - pm ≤ pp * bp) (hbal2 : pm - pp ≤ pm * bm)
    (hexit : pp * bp + pm * bm ≤ p) :
    (1 - (r : ℝ) * p) / 2 ≤ min pp pm ∧
    bp + bm ≤ 2 * p / (1 - (r : ℝ) * p) := by
  have h1rp : 0 < 1 - (r : ℝ) * p := by linarith
  have habs : |pp - pm| ≤ p := by
    rw [abs_le]
    have h1 : 0 ≤ pm * bm := mul_nonneg hpm hbm
    have h2 : 0 ≤ pp * bp := mul_nonneg hpp hbp
    constructor <;> linarith
  have hmin : (1 - (r : ℝ) * p) / 2 ≤ min pp pm := by
    have hmin_eq : min pp pm = ((pp + pm) - |pp - pm|) / 2 := by
      rcases le_total pp pm with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [hmin_eq]
    linarith
  refine ⟨hmin, ?_⟩
  rw [le_div_iff₀ h1rp]
  have hpp_ge : (1 - (r : ℝ) * p) / 2 ≤ pp := hmin.trans (min_le_left _ _)
  have hpm_ge : (1 - (r : ℝ) * p) / 2 ≤ pm := hmin.trans (min_le_right _ _)
  have h1 : ((1 - (r : ℝ) * p) / 2) * bp ≤ pp * bp := mul_le_mul_of_nonneg_right hpp_ge hbp
  have h2 : ((1 - (r : ℝ) * p) / 2) * bm ≤ pm * bm := mul_le_mul_of_nonneg_right hpm_ge hbm
  linarith

/-- Step 3 of Lemma 4: two-step recurrence with `κ`-cancellation and induction,
yielding eq. (7) for `R_k` and `b_k`. -/
theorem lemma4_first_return {r : ℕ} {p bp bm gp gm : ℝ}
    (hr : 2 ≤ r) (hp : 0 ≤ p) (hrp : (r : ℝ) * p ≤ 1 / 5)
    (hgp0 : 0 ≤ gp) (hgm0 : 0 ≤ gm) (hgp : gp ≤ bp) (hgm : gm ≤ bm)
    (hb_sum : bp + bm ≤ 2 * p / (1 - (r : ℝ) * p))
    (R Rhat Rp Rm b : ℕ → ℝ)
    (hRhat_diff : ∀ k, |R k - Rhat k| ≤ 2 * ((r : ℝ) - 1) * p)
    (hRhat0 : 1 - 2 * ((r : ℝ) - 1) * p ≤ Rhat 0)
    (hstep : ∀ k, Rhat (k + 1) - Rhat k = -2 * gp * Rp k - 2 * gm * Rm k)
    (hswap1 : ∀ k, |Rp (k + 1) - Rm k| ≤ 2 * p)
    (hswap2 : ∀ k, |Rm (k + 1) - Rp k| ≤ 2 * p)
    (hsum_close : ∀ k, |Rhat k - (Rp k + Rm k)| ≤ ((r : ℝ) - 1) * p)
    (hR_lip : ∀ k, |R (k + 1) - R k| ≤ 2 * p)
    (hb_close : ∀ k, |b k - R k| ≤ p) :
    ∀ k : ℕ,
      (1 - 4 * p / (1 - (r : ℝ) * p)) ^ (k / 2) - 4 * (r : ℝ) * p ≤ R k ∧
      (1 - 4 * p / (1 - (r : ℝ) * p)) ^ (k / 2) - (4 * (r : ℝ) + 1) * p ≤ b k := by
  have h1rp : 0 < 1 - (r : ℝ) * p := by linarith
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set κ := 2 * (gp + gm)
  set κ_max := 4 * p / (1 - (r : ℝ) * p)
  have hκ0 : 0 ≤ κ := by positivity
  have hκ_le : κ ≤ κ_max := by
    simp only [κ, κ_max]
    have h1 : gp + gm ≤ 2 * p / (1 - (r : ℝ) * p) := by linarith
    have h2 : 2 * (2 * p / (1 - (r : ℝ) * p)) = 4 * p / (1 - (r : ℝ) * p) := by ring
    linarith
  have hκ_half : κ_max ≤ 1 / 2 := by
    simp only [κ_max]
    rw [div_le_iff₀ h1rp]
    nlinarith
  have h1κ_nn : 0 ≤ 1 - κ := by linarith
  have h1κm_nn : 0 ≤ 1 - κ_max := by linarith
  -- Two-step inequality: Rhat_{k+2} - Rhat_k ≥ -κ Rhat_k - κ (r + 1) p
  have htwo : ∀ k, -κ * Rhat k - κ * ((r : ℝ) + 1) * p ≤ Rhat (k + 2) - Rhat k := by
    intro k
    have hs1 := hstep k
    have hs2 := hstep (k + 1)
    have hdiff : Rhat (k + 2) - Rhat k = -2 * gp * (Rp k + Rp (k + 1)) - 2 * gm * (Rm k + Rm (k + 1)) := by
      linarith
    have hRp_ub : Rp k + Rp (k + 1) ≤ Rhat k + ((r : ℝ) + 1) * p := by
      have h1 := (abs_le.mp (hswap1 k)).2
      have h2 := (abs_le.mp (hsum_close k)).1
      linarith
    have hRm_ub : Rm k + Rm (k + 1) ≤ Rhat k + ((r : ℝ) + 1) * p := by
      have h1 := (abs_le.mp (hswap2 k)).2
      have h2 := (abs_le.mp (hsum_close k)).1
      linarith
    rw [hdiff]
    have hgp_mul := mul_le_mul_of_nonneg_left hRp_ub (show 0 ≤ 2 * gp by positivity)
    have hgm_mul := mul_le_mul_of_nonneg_left hRm_ub (show 0 ≤ 2 * gm by positivity)
    simp only [κ]
    linarith
  -- Shifted sequence v_j = Rhat_{2j} + (r + 1) p satisfies v_{j+1} ≥ (1 - κ) v_j
  have hind : ∀ j : ℕ, (1 - κ) ^ j * (Rhat 0 + ((r : ℝ) + 1) * p) ≤ Rhat (2 * j) + ((r : ℝ) + 1) * p := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := htwo (2 * j)
      have h2j : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [h2j, pow_succ]
      have hstep_v : (1 - κ) * (Rhat (2 * j) + ((r : ℝ) + 1) * p) ≤
          Rhat (2 * j + 2) + ((r : ℝ) + 1) * p := by
        nlinarith
      calc (1 - κ) ^ j * (1 - κ) * (Rhat 0 + ((r : ℝ) + 1) * p)
          = (1 - κ) * ((1 - κ) ^ j * (Rhat 0 + ((r : ℝ) + 1) * p)) := by ring
        _ ≤ (1 - κ) * (Rhat (2 * j) + ((r : ℝ) + 1) * p) := mul_le_mul_of_nonneg_left ih h1κ_nn
        _ ≤ Rhat (2 * j + 2) + ((r : ℝ) + 1) * p := hstep_v
  -- Bound Rhat_{2j} ≥ (1 - κ_max)^j - 2 r p
  have hRhat_even : ∀ j : ℕ, (1 - κ_max) ^ j - 2 * (r : ℝ) * p ≤ Rhat (2 * j) := by
    intro j
    have hv0 : 1 - ((r : ℝ) - 3) * p ≤ Rhat 0 + ((r : ℝ) + 1) * p := by linarith
    have hpow_le : (1 - κ) ^ j ≤ 1 := pow_le_one₀ h1κ_nn (by linarith)
    have hpow_mono : (1 - κ_max) ^ j ≤ (1 - κ) ^ j := pow_le_pow_left₀ h1κm_nn (by linarith) j
    have hj := hind j
    have hv0_nn : 0 ≤ 1 - ((r : ℝ) - 3) * p := by linarith
    have h1 : (1 - κ) ^ j * (1 - ((r : ℝ) - 3) * p) ≤ Rhat (2 * j) + ((r : ℝ) + 1) * p :=
      (mul_le_mul_of_nonneg_left hv0 (pow_nonneg h1κ_nn j)).trans hj
    by_cases hr3 : (3 : ℝ) ≤ (r : ℝ)
    · have h2 : (1 - κ) ^ j - ((r : ℝ) - 3) * p ≤ (1 - κ) ^ j * (1 - ((r : ℝ) - 3) * p) := by
        nlinarith [mul_le_mul_of_nonneg_right hpow_le (show 0 ≤ ((r : ℝ) - 3) * p by nlinarith)]
      linarith
    · have h2 : (1 - κ) ^ j ≤ (1 - κ) ^ j * (1 - ((r : ℝ) - 3) * p) := by
        have : 1 ≤ 1 - ((r : ℝ) - 3) * p := by nlinarith
        nlinarith [pow_nonneg h1κ_nn j]
      have h3 : ((r : ℝ) + 1) * p ≤ 2 * (r : ℝ) * p := by nlinarith
      linarith
  -- Combine for arbitrary k (even or odd) and b_k
  intro k
  have hRk : (1 - κ_max) ^ (k / 2) - 4 * (r : ℝ) * p ≤ R k := by
    set j := k / 2
    have hR2j : (1 - κ_max) ^ j - (4 * (r : ℝ) - 2) * p ≤ R (2 * j) := by
      have h1 := hRhat_even j
      have h2 := (abs_le.mp (hRhat_diff (2 * j))).1
      linarith
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : 2 * m / 2 = m := by omega
      simp only [j, hm] at hR2j ⊢
      linarith
    · have hm : (2 * m + 1) / 2 = m := by omega
      simp only [j, hm] at hR2j ⊢
      have hlip := (abs_le.mp (hR_lip (2 * m))).1
      linarith
  refine ⟨hRk, ?_⟩
  have hb := (abs_le.mp (hb_close k)).1
  linarith

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
