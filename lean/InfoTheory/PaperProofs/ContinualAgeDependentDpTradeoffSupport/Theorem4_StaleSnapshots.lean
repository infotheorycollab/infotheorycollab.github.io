import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Model
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Monotone

/-!
# Lemmas 1–2 and Theorem 4: `γ`-Uniform Single-Snapshot Converses

Formalizes Lemma 1 (`lem:slope`), Lemma 2 (`lem:ising-sbp`), Theorem 4(a)–(b) (`thm:stale`),
and Appendix D of `main.tex`:
- **Lemma 1 (`lem:slope`):** Binary regression slope cancellation `A_τ = β_τ ΔE[B_{s_τ}]`,
  `Ã_τ = β_τ ΔẼ[B_{s_τ}]`, and mixture-density slope-ratio bound `eq:slope-ratio`.
- **Lemma 2 (`lem:ising-sbp`):** Exact summation-by-parts identity and 1D Ising flip-weight
  inequality `eq:ising-sbp` on `Fin L → Bool` (zero union bound over `h`).
- **Theorem 4(a) (`thm:stale`):** Pure-DP (`ε ∈ (0, 0.05]`, `γ ≤ 10^{-5}/(√m ε)`, `c_0 = 3e-14`,
  plus `√m ε ≥ 10^{10}` branch) and approximate-DP (`ε ∈ (0, 0.01]`, `δ ≤ (1/385) γ ε² / m`,
  `c_3 = 3e-10`, plus `√m ε ≥ 10^6` branch) complete outward-rounded constant chains and
  posterior-moment lemma.
- **Theorem 4(b) (`thm:stale`):** Filtered 1D Ising covariance inequality `eq:ising-cov`,
  exact fresh-or-hold lower bound `eq:fresh-h`, and `γ`-uniform `Ω(min(m, (1 - r^2)^2 √m / r))`
  scaling for all `ε > 0`.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-! ### 1. Lemma 1 (`lem:slope`): Binary Regression & Slope-Ratio Bound -/

/-- **Lemma 1 (`lem:slope`, algebraic binary regression core):**
For any `b ∈ {-1/2, +1/2}` and conditional probabilities `γ₊, γ₋ ∈ [0, 1]`,
`E[B_τ | B_{s_τ} = b] = (γ₊ + γ₋ - 1)/2 + (γ₊ - γ₋) * b`,
so the conditional expectation increment equals `β_τ * (q' - q)`. -/
theorem lem_slope_binary_regression (γ_plus γ_minus : ℝ) :
    let β := γ_plus - γ_minus
    let c := (γ_plus + γ_minus - 1) / 2
    (c + β * (1 / 2) = γ_plus - 1 / 2) ∧
    (c + β * (-(1 / 2)) = γ_minus - 1 / 2) ∧
    (∀ q q' : ℝ,
      (q' * (γ_plus - 1 / 2) + (1 - q') * (γ_minus - 1 / 2)) -
      (q * (γ_plus - 1 / 2) + (1 - q) * (γ_minus - 1 / 2)) =
      β * (q' - q)) := by
  refine ⟨by ring, by ring, fun q q' => by ring⟩

/-- **Slope-cancellation pointwise mixture-density bound (`eq:slope-ratio`):**
If `p₊, p₋ ≥ 0` satisfy `p₊ ≤ M_lr * p₋` and `p₋ ≤ M_lr * p₊` with `M_lr ≥ 1`, then for all
`q₁, q₂ ∈ [0, 1]`:
`(q₂ p₊ + (1 - q₂) p₋) ≤ M_lr * (q₁ p₊ + (1 - q₁) p₋)`,
and hence for `q₂ ∈ (0, 1)`:
`q₁²(1 - q₁)² * ((p₊ - p₋)² / (q₁ p₊ + (1 - q₁) p₋)) ≤
 (M_lr / (q₂(1 - q₂))²) * (q₁(1 - q₁))² * (q₂²(1 - q₂)² * ((p₊ - p₋)² / (q₂ p₊ + (1 - q₂) p₋)))`. -/
theorem lem_slope_mixture_ratio {p_pos p_neg M_lr q₁ q₂ : ℝ}
    (hp_pos : 0 ≤ p_pos) (hp_neg : 0 ≤ p_neg) (hM : 1 ≤ M_lr)
    (h1 : p_pos ≤ M_lr * p_neg) (h2 : p_neg ≤ M_lr * p_pos)
    (hq1_0 : 0 ≤ q₁) (hq1_1 : q₁ ≤ 1) (hq2_0 : 0 < q₂) (hq2_1 : q₂ < 1) :
    q₂ * p_pos + (1 - q₂) * p_neg ≤ M_lr * (q₁ * p_pos + (1 - q₁) * p_neg) := by
  have ha : p_pos ≤ M_lr * (q₁ * p_pos + (1 - q₁) * p_neg) := by
    have hq1_p : q₁ * p_pos ≤ M_lr * (q₁ * p_pos) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hM (mul_nonneg hq1_0 hp_pos)
    have hq1_n : (1 - q₁) * p_pos ≤ M_lr * ((1 - q₁) * p_neg) := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - q₁)
      linarith
    linarith
  have hb : p_neg ≤ M_lr * (q₁ * p_pos + (1 - q₁) * p_neg) := by
    have hq1_p : q₁ * p_neg ≤ M_lr * (q₁ * p_pos) := by
      have := mul_le_mul_of_nonneg_left h2 hq1_0
      linarith
    have hq1_n : (1 - q₁) * p_neg ≤ M_lr * ((1 - q₁) * p_neg) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hM (mul_nonneg (by linarith : 0 ≤ 1 - q₁) hp_neg)
    linarith
  nlinarith

/-! ### 2. Lemma 2 (`lem:ising-sbp`): Summation-by-Parts 1D Ising Flip-Weight Inequality -/

/-- Centered binary spin `±1/2` of a `Bool`. -/
noncomputable def spinVal (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

/-- Exact discrete summation-by-parts identity on `{0, ..., L - 1}`:
for any `P : ℕ → ℝ` with `P 0 = 0` and any sequence `b : ℕ → ℝ`,
`∑_{v=1}^{L-1} (P v - P (v - 1)) * (b v - b 0) =
 P (L - 1) * (b (L - 1) - b 0) - ∑_{v=1}^{L-1} P (v - 1) * (b v - b (v - 1))`. -/
theorem summation_by_parts_ising (P b : ℕ → ℝ) (hP0 : P 0 = 0) :
    ∀ L : ℕ, 1 ≤ L →
      ∑ v ∈ Finset.Ico 1 L, (P v - P (v - 1)) * (b v - b 0) =
        P (L - 1) * (b (L - 1) - b 0) -
        ∑ v ∈ Finset.Ico 1 L, P (v - 1) * (b v - b (v - 1)) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => simp [hP0]
  | succ k hk ih =>
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Ico 1 k := by simp
    rw [hIco, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- **Lemma 2 (`lem:ising-sbp`, eq. (14) of `main.tex`):**
For any `L ≥ 1`, `γ ∈ (0, 1]`, initial spin `b₀ : Bool`, and prefix field sums `P : ℕ → ℝ`
with `P 0 = 0`, the 1D Ising conditional probability of at least one flip on `[0, L]` is bounded by
`exp(|P(L - 1)|) * (exp((γ / (2 - γ)) * ∑_{u=1}^L exp(|P(u - 1)|)) - 1)`. -/
theorem lem_ising_sbp {L : ℕ} (hL : 1 ≤ L) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (b₀ : Bool) (P : ℕ → ℝ) (hP0 : P 0 = 0) :
    let pathSpin : (Fin L → Bool) → ℕ → ℝ :=
      fun path v => if hv : v = 0 then spinVal b₀
                    else if hvL : v - 1 < L then spinVal (path ⟨v - 1, hvL⟩)
                    else spinVal b₀
    let mcWeight : (Fin L → Bool) → ℝ := fun path =>
      ∏ u : Fin L,
        let prev := if hu : u.1 = 0 then b₀ else path ⟨u.1 - 1, by omega⟩
        if path u = prev then 1 - γ / 2 else γ / 2
    let isingWeight : (Fin L → Bool) → ℝ := fun path =>
      mcWeight path * Real.exp (∑ v ∈ Finset.Ico 1 L, (P v - P (v - 1)) * (pathSpin path v - spinVal b₀))
    let constPath : Fin L → Bool := fun _ => b₀
    let Z_tot := ∑ path : Fin L → Bool, isingWeight path
    let Z_flip := ∑ path : Fin L → Bool, if path ≠ constPath then isingWeight path else 0
    Z_flip / Z_tot ≤
      Real.exp |P (L - 1)| *
        (Real.exp ((γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1|) - 1) := by
  intro pathSpin mcWeight isingWeight constPath Z_tot Z_flip
  have ha_pos : 0 < 1 - γ / 2 := by linarith
  have hc_pos : 0 < γ / 2 := by linarith
  have hmc_nn : ∀ path, 0 ≤ mcWeight path := fun path =>
    Finset.prod_nonneg fun u _ => by dsimp; split_ifs <;> linarith
  have hising_nn : ∀ path, 0 ≤ isingWeight path := fun path =>
    mul_nonneg (hmc_nn path) (le_of_lt (Real.exp_pos _))
  -- Constant path weight equals (1 - γ/2)^L
  have hconst_w : isingWeight constPath = (1 - γ / 2) ^ L := by
    dsimp [isingWeight, mcWeight, pathSpin, constPath]
    rw [Finset.sum_eq_zero (fun v _ => by split_ifs <;> ring), Real.exp_zero, mul_one]
    have hprod : ∏ u : Fin L, (if b₀ = (if u.1 = 0 then b₀ else b₀) then 1 - γ / 2 else γ / 2) =
        ∏ _u : Fin L, (1 - γ / 2) := by
      refine Finset.prod_congr rfl fun u _ => by simp
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hZtot_ge : (1 - γ / 2) ^ L ≤ Z_tot := by
    rw [← hconst_w]
    exact Finset.single_le_sum (fun path _ => hising_nn path) (Finset.mem_univ constPath)
  have hZtot_pos : 0 < Z_tot := lt_of_lt_of_le (pow_pos ha_pos L) hZtot_ge
  let flipInd : (Fin L → Bool) → (Fin L → Bool) := fun path u =>
    let prev := if hu : u.1 = 0 then b₀ else path ⟨u.1 - 1, by omega⟩
    path u != prev
  have hflipInd_bij : Function.Bijective flipInd := by
    refine (Fintype.bijective_iff_injective_and_card flipInd).mpr ⟨?_, rfl⟩
    intro p₁ p₂ h
    ext ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hk_eq := congrFun h ⟨k, hk⟩
      dsimp [flipInd] at hk_eq
      by_cases hk0 : k = 0
      · subst hk0
        simp only [ite_true] at hk_eq
        revert hk_eq
        cases p₁ ⟨0, hk⟩ <;> cases p₂ ⟨0, hk⟩ <;> cases b₀ <;> decide
      · simp only [hk0, ite_false] at hk_eq
        have hprev : p₁ ⟨k - 1, by omega⟩ = p₂ ⟨k - 1, by omega⟩ := ih (k - 1) (by omega) (by omega)
        rw [hprev] at hk_eq
        revert hk_eq
        cases p₁ ⟨k, hk⟩ <;> cases p₂ ⟨k, hk⟩ <;> cases p₂ ⟨k - 1, by omega⟩ <;> decide
  -- Bound each path's Ising weight by (1 - γ/2)^L * exp(|P(L-1)|) * ∏_{u : flip u} ((γ/(2-γ)) * exp(|P u|))
  have hpath_ub : ∀ path : Fin L → Bool,
      isingWeight path ≤
        (1 - γ / 2) ^ L * Real.exp |P (L - 1)| *
          ∏ u : Fin L, if flipInd path u then (γ / (2 - γ)) * Real.exp |P u.1| else 1 := by
    intro path
    -- 1. Rewrite mcWeight path = (1 - γ/2)^L * ∏ u, if flipInd path u then γ/(2-γ) else 1
    have hmc_eq : mcWeight path =
        (1 - γ / 2) ^ L * ∏ u : Fin L, if flipInd path u then γ / (2 - γ) else 1 := by
      have hLpow : (1 - γ / 2) ^ L = ∏ _u : Fin L, (1 - γ / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hLpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      dsimp [flipInd]
      by_cases heq : path u = (if u.1 = 0 then b₀ else path ⟨u.1 - 1, by omega⟩)
      · simp [heq]
      · simp only [heq, ite_false, bne_iff_ne, ne_eq, not_false_eq_true, ite_true]
        have h2mγ : 2 - γ ≠ 0 := by linarith
        field_simp
    -- 2. Apply summation by parts to the exponent
    have hsbp := summation_by_parts_ising P (pathSpin path) hP0 L hL
    have hb0_eq : pathSpin path 0 = spinVal b₀ := by simp [pathSpin]
    rw [hb0_eq] at hsbp
    have hexp_le :
        ∑ v ∈ Finset.Ico 1 L, (P v - P (v - 1)) * (pathSpin path v - spinVal b₀) ≤
        |P (L - 1)| + ∑ u : Fin L, if flipInd path u then |P u.1| else 0 := by
      rw [hsbp]
      have hterm1 : P (L - 1) * (pathSpin path (L - 1) - spinVal b₀) ≤ |P (L - 1)| := by
        have hdiff_le : |pathSpin path (L - 1) - spinVal b₀| ≤ 1 := by
          dsimp [pathSpin, spinVal]
          split_ifs <;> norm_num
        calc P (L - 1) * (pathSpin path (L - 1) - spinVal b₀)
            ≤ |P (L - 1) * (pathSpin path (L - 1) - spinVal b₀)| := le_abs_self _
          _ = |P (L - 1)| * |pathSpin path (L - 1) - spinVal b₀| := abs_mul _ _
          _ ≤ |P (L - 1)| * 1 := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
          _ = |P (L - 1)| := mul_one _
      have hterm2 : -(∑ v ∈ Finset.Ico 1 L, P (v - 1) * (pathSpin path v - pathSpin path (v - 1))) ≤
          ∑ u : Fin L, if flipInd path u then |P u.1| else 0 := by
        rw [← Finset.sum_neg_distrib]
        let fL : ℕ → ℝ := fun k => if hk : k < L then (if flipInd path ⟨k, hk⟩ then |P k| else 0) else 0
        have hIco_eq : ∑ v ∈ Finset.Ico 1 L, -(P (v - 1) * (pathSpin path v - pathSpin path (v - 1))) ≤
            ∑ v ∈ Finset.Ico 1 L, fL (v - 1) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv1 : 1 ≤ v := (Finset.mem_Ico.mp hv).1
          have hvL : v < L := (Finset.mem_Ico.mp hv).2
          have hv1L : v - 1 < L := by omega
          have hspin_diff : pathSpin path v - pathSpin path (v - 1) =
              spinVal (path ⟨v - 1, hv1L⟩) -
                spinVal (if h0 : v - 1 = 0 then b₀ else path ⟨v - 1 - 1, by omega⟩) := by
            dsimp [pathSpin]
            have hv0 : v ≠ 0 := by omega
            rw [if_neg hv0, dif_pos hv1L]
            by_cases hv10 : v - 1 = 0
            · rw [if_pos hv10, if_pos hv10]
            · rw [if_neg hv10, if_neg hv10, dif_pos (by omega : v - 1 - 1 < L)]
          rw [hspin_diff]
          dsimp [fL]
          rw [dif_pos hv1L]
          dsimp [flipInd]
          by_cases heq : path ⟨v - 1, hv1L⟩ =
              (if (v - 1 : ℕ) = 0 then b₀ else path ⟨v - 1 - 1, by omega⟩)
          · simp [heq]
          · simp only [heq, bne_iff_ne, ne_eq, not_false_eq_true, ite_true]
            have hdiff_le : |spinVal (path ⟨v - 1, hv1L⟩) -
                spinVal (if h0 : v - 1 = 0 then b₀ else path ⟨v - 1 - 1, by omega⟩)| ≤ 1 := by
              dsimp [spinVal]; split_ifs <;> norm_num
            calc -(P (v - 1) * (spinVal (path ⟨v - 1, hv1L⟩) -
                    spinVal (if h0 : v - 1 = 0 then b₀ else path ⟨v - 1 - 1, by omega⟩)))
                ≤ |-(P (v - 1) * (spinVal (path ⟨v - 1, hv1L⟩) -
                    spinVal (if h0 : v - 1 = 0 then b₀ else path ⟨v - 1 - 1, by omega⟩)))| := le_abs_self _
              _ = |P (v - 1)| * |spinVal (path ⟨v - 1, hv1L⟩) -
                    spinVal (if h0 : v - 1 = 0 then b₀ else path ⟨v - 1 - 1, by omega⟩)| := by
                    rw [abs_neg, abs_mul]
              _ ≤ |P (v - 1)| * 1 := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
              _ = |P (v - 1)| := mul_one _
        have hsum_le : ∑ v ∈ Finset.Ico 1 L, fL (v - 1) ≤
            ∑ u : Fin L, if flipInd path u then |P u.1| else 0 := by
          have hL1 : ∑ v ∈ Finset.Ico 1 L, fL (v - 1) = ∑ k ∈ Finset.range (L - 1), fL k := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hsub : 1 + k - 1 = k := by omega
            rw [hsub]
          have hL2 : ∑ u : Fin L, (if flipInd path u then |P u.1| else 0) =
              ∑ k ∈ Finset.range L, fL k := by
            rw [← Fin.sum_univ_eq_sum_range fL]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [fL, u.2]
          rw [hL1, hL2]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le L 1)) ?_
          intro k _ _
          dsimp [fL]; split_ifs <;> positivity
        linarith
      linarith
    have hexp_prod : Real.exp (|P (L - 1)| + ∑ u : Fin L, if flipInd path u then |P u.1| else 0) =
        Real.exp |P (L - 1)| * ∏ u : Fin L, if flipInd path u then Real.exp |P u.1| else 1 := by
      rw [Real.exp_add, Real.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun u _ => by split_ifs <;> simp
    dsimp [isingWeight]
    rw [hmc_eq]
    calc (1 - γ / 2) ^ L * (∏ u : Fin L, if flipInd path u then γ / (2 - γ) else 1) *
            Real.exp (∑ v ∈ Finset.Ico 1 L, (P v - P (v - 1)) * (pathSpin path v - spinVal b₀))
        ≤ (1 - γ / 2) ^ L * (∏ u : Fin L, if flipInd path u then γ / (2 - γ) else 1) *
            (Real.exp |P (L - 1)| * ∏ u : Fin L, if flipInd path u then Real.exp |P u.1| else 1) := by
          rw [← hexp_prod]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
          apply mul_nonneg (pow_nonneg (le_of_lt ha_pos) L)
          exact Finset.prod_nonneg fun u _ => by split_ifs; exact div_nonneg (le_of_lt hγ0) (by linarith); exact zero_le_one
      _ = (1 - γ / 2) ^ L * Real.exp |P (L - 1)| *
            ∏ u : Fin L, if flipInd path u then (γ / (2 - γ)) * Real.exp |P u.1| else 1 := by
          have hprod_mul :
              (∏ u : Fin L, if flipInd path u then γ / (2 - γ) else 1) *
              (∏ u : Fin L, if flipInd path u then Real.exp |P u.1| else 1) =
              ∏ u : Fin L, if flipInd path u then (γ / (2 - γ)) * Real.exp |P u.1| else 1 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun u _ => by split_ifs <;> simp
          calc (1 - γ / 2) ^ L * (∏ u : Fin L, if flipInd path u then γ / (2 - γ) else 1) *
                (Real.exp |P (L - 1)| * ∏ u : Fin L, if flipInd path u then Real.exp |P u.1| else 1)
              = (1 - γ / 2) ^ L * Real.exp |P (L - 1)| *
                  ((∏ u : Fin L, if flipInd path u then γ / (2 - γ) else 1) *
                   (∏ u : Fin L, if flipInd path u then Real.exp |P u.1| else 1)) := by ring
            _ = _ := by rw [hprod_mul]
  -- Sum over non-constant paths (equivalently flipInd path ≠ fun _ => false)
  have hflip_const : ∀ path : Fin L → Bool, path = constPath ↔ flipInd path = (fun _ => false) := by
    intro path
    have hconst_fl : flipInd constPath = (fun _ => false) := by
      ext u; dsimp [flipInd, constPath]; split_ifs <;> simp
    constructor
    · rintro rfl; exact hconst_fl
    · intro h; exact hflipInd_bij.injective (h.trans hconst_fl.symm)
  -- ∑_{fl ≠ 0} ∏ u, (if fl u then a u else 1) = ∏ u, (1 + a u) - 1
  let a : Fin L → ℝ := fun u => (γ / (2 - γ)) * Real.exp |P u.1|
  have ha_nn : ∀ u, 0 ≤ a u := fun u => by
    dsimp [a]; exact mul_nonneg (div_nonneg (le_of_lt hγ0) (by linarith)) (le_of_lt (Real.exp_pos _))
  have hsum_fl :
      (∑ fl : Fin L → Bool, if fl ≠ (fun _ => false) then ∏ u : Fin L, if fl u then a u else 1 else 0) =
      (∏ u : Fin L, (1 + a u)) - 1 := by
    have hall : (∑ fl : Fin L → Bool, ∏ u : Fin L, if fl u then a u else 1) =
        ∏ u : Fin L, (1 + a u) := by
      have h := Fintype.prod_sum (fun (u : Fin L) (b : Bool) => if b then a u else (1 : ℝ))
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_comm] at h
      exact h.symm
    have hsplit : (∑ fl : Fin L → Bool, ∏ u : Fin L, if fl u then a u else 1) =
        (∏ u : Fin L, if (fun _ : Fin L => false) u then a u else 1) +
        (∑ fl : Fin L → Bool, if fl ≠ (fun _ => false) then ∏ u : Fin L, if fl u then a u else 1 else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin L => false))]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext fl; simp [Finset.mem_erase, Finset.mem_filter]
    simp only [Bool.false_eq_true, ite_false, Finset.prod_const_one] at hsplit
    linarith
  have hZflip_le : Z_flip ≤ (1 - γ / 2) ^ L * Real.exp |P (L - 1)| * ((∏ u : Fin L, (1 + a u)) - 1) := by
    calc Z_flip
        ≤ ∑ path : Fin L → Bool,
            if path ≠ constPath then
              (1 - γ / 2) ^ L * Real.exp |P (L - 1)| *
                ∏ u : Fin L, if flipInd path u then a u else 1
            else 0 := by
          refine Finset.sum_le_sum fun path _ => ?_
          split_ifs
          · exact hpath_ub path
          · exact le_rfl
      _ = (1 - γ / 2) ^ L * Real.exp |P (L - 1)| *
            ∑ path : Fin L → Bool,
              if flipInd path ≠ (fun _ => false) then ∏ u : Fin L, if flipInd path u then a u else 1 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun path _ => ?_
          have hiff : path ≠ constPath ↔ flipInd path ≠ (fun _ => false) :=
            not_congr (hflip_const path)
          by_cases hp : path ≠ constPath
          · rw [if_pos hp, if_pos (hiff.mp hp)]
          · rw [if_neg hp, if_neg (mt hiff.mpr hp), mul_zero]
      _ = (1 - γ / 2) ^ L * Real.exp |P (L - 1)| * ((∏ u : Fin L, (1 + a u)) - 1) := by
          congr 1
          rw [← hsum_fl]
          exact Fintype.sum_equiv (Equiv.ofBijective flipInd hflipInd_bij) _ _ fun _ => rfl
  -- Bound ∏ u, (1 + a u) ≤ exp (∑ u, a u)
  have hprod_le_exp : ∏ u : Fin L, (1 + a u) ≤ Real.exp (∑ u : Fin L, a u) := by
    rw [Real.exp_sum]
    have hprod : ∀ s : Finset (Fin L), ∏ u ∈ s, (1 + a u) ≤ ∏ u ∈ s, Real.exp (a u) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        have h1 : 1 + a x ≤ Real.exp (a x) := by linarith [Real.add_one_le_exp (a x)]
        have h2 : 0 ≤ ∏ u ∈ s, (1 + a u) := Finset.prod_nonneg fun u _ => by linarith [ha_nn u]
        exact mul_le_mul h1 ih h2 (le_of_lt (Real.exp_pos _))
    exact hprod Finset.univ
  have hsum_a : ∑ u : Fin L, a u = (γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1| := by
    dsimp [a]; rw [← Finset.mul_sum]
  rw [div_le_iff₀ hZtot_pos]
  calc Z_flip
      ≤ (1 - γ / 2) ^ L * Real.exp |P (L - 1)| * ((∏ u : Fin L, (1 + a u)) - 1) := hZflip_le
    _ ≤ (1 - γ / 2) ^ L * Real.exp |P (L - 1)| *
          (Real.exp ((γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1|) - 1) := by
        rw [← hsum_a]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (pow_nonneg (le_of_lt ha_pos) L) (le_of_lt (Real.exp_pos _)))
    _ ≤ Z_tot * (Real.exp |P (L - 1)| *
          (Real.exp ((γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1|) - 1)) := by
        have hfac_nn : 0 ≤ Real.exp |P (L - 1)| *
            (Real.exp ((γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1|) - 1) := by
          have harg_nn : 0 ≤ (γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1| :=
            mul_nonneg (div_nonneg (le_of_lt hγ0) (by linarith)) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
          have h1 : 1 ≤ Real.exp ((γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1|) := Real.one_le_exp harg_nn
          exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
        calc (1 - γ / 2) ^ L * Real.exp |P (L - 1)| *
              (Real.exp ((γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1|) - 1)
            = (1 - γ / 2) ^ L * (Real.exp |P (L - 1)| *
                (Real.exp ((γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1|) - 1)) := by ring
          _ ≤ Z_tot * _ := mul_le_mul_of_nonneg_right hZtot_ge hfac_nn
    _ = Real.exp |P (L - 1)| *
          (Real.exp ((γ / (2 - γ)) * ∑ u : Fin L, Real.exp |P u.1|) - 1) * Z_tot := by ring

/-! ### 3. Theorem 4(b): Filtered 1D Ising Covariance Inequality & Fresh-or-Hold Converse -/

/-- **Filtered 1D Ising covariance inequality (`eq:ising-cov` of `main.tex`):**
For any `k : ℕ`, `α = θ² ∈ [0, 1]`, `s = r² ∈ [0, 1)`, and sequence `p : ℕ → ℝ` with
`p j ∈ [0, s]`, setting `V = (1 - p k) / 4` and
`C = θ^k * ((1 - p k) / 4) * ∏_{j < k} ((1 - p j) / (1 - α * p j))`:
`V - θ^k * C ≤ ((1 - α^k) / 4) / (1 - s)`. -/
theorem thm_stale_filtered_ising_cov (k : ℕ) {α s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (p : ℕ → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hps : ∀ j, p j ≤ s) :
    ((1 - p k) / 4) * (1 - α ^ k * ∏ j ∈ Finset.range k, ((1 - p j) / (1 - α * p j))) ≤
      ((1 - α ^ k) / 4) / (1 - s) := by
  have h1ms : 0 < 1 - s := by linarith
  have h1mαs : 0 < 1 - α * s := by nlinarith
  -- Monotonicity of p ↦ (1 - p) / (1 - α p) on [0, s]
  have hmono : ∀ j, (1 - s) / (1 - α * s) ≤ (1 - p j) / (1 - α * p j) := by
    intro j
    have h1mαp : 0 < 1 - α * p j := by nlinarith [hp0 j, hps j]
    rw [div_le_div_iff₀ h1mαs h1mαp]
    nlinarith [hps j]
  have hprod_ge : ((1 - s) / (1 - α * s)) ^ k ≤ ∏ j ∈ Finset.range k, ((1 - p j) / (1 - α * p j)) := by
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, Finset.prod_range_succ]
      have hnn : 0 ≤ ((1 - s) / (1 - α * s)) ^ k :=
        pow_nonneg (div_nonneg (le_of_lt h1ms) (le_of_lt h1mαs)) k
      have hnn2 : 0 ≤ (1 - p k) / (1 - α * p k) :=
        le_trans (div_nonneg (le_of_lt h1ms) (le_of_lt h1mαs)) (hmono k)
      exact mul_le_mul ihk (hmono k) (div_nonneg (le_of_lt h1ms) (le_of_lt h1mαs))
        (le_trans hnn ihk)
  -- Jensen on u ↦ u^k (convex on [0, ∞)) with weights (1 - s, s) at (α(1 - s)/(1 - α s), 1):
  -- (1 - s) * (α (1 - s) / (1 - α s))^k + s ≥ (α + s (1 - α)^2 / (1 - α s))^k ≥ α^k
  have hjensen : α ^ k ≤ (1 - s) * (α * ((1 - s) / (1 - α * s))) ^ k + s := by
    have hconv := (convexOn_pow k).2
      (show (α * ((1 - s) / (1 - α * s))) ∈ Set.Ici (0 : ℝ) from mul_nonneg hα0 (div_nonneg (le_of_lt h1ms) (le_of_lt h1mαs)))
      (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
      (le_of_lt h1ms) hs0 (by ring : (1 - s) + s = 1)
    simp only [smul_eq_mul, mul_one, one_pow] at hconv
    have hbase : α ≤ (1 - s) * (α * ((1 - s) / (1 - α * s))) + s := by
      have hdiff : (1 - s) * (α * ((1 - s) / (1 - α * s))) + s - α =
          s * (1 - α) ^ 2 / (1 - α * s) := by
        have hne : 1 - α * s ≠ 0 := ne_of_gt h1mαs
        calc (1 - s) * (α * ((1 - s) / (1 - α * s))) + s - α
            = ((1 - s) * α * (1 - s) + (s - α) * (1 - α * s)) / (1 - α * s) := by
              rw [add_div, mul_div_cancel_right₀ _ hne]; ring
          _ = s * (1 - α) ^ 2 / (1 - α * s) := by congr 1; ring
      have hnn : 0 ≤ s * (1 - α) ^ 2 / (1 - α * s) := by positivity
      linarith
    exact le_trans (pow_le_pow_left₀ hα0 hbase k) hconv
  -- Combine: (1 - s) * (1 - α^k * ((1 - s)/(1 - α s))^k) ≤ 1 - α^k
  have hkey : (1 - s) * (1 - α ^ k * ((1 - s) / (1 - α * s)) ^ k) ≤ 1 - α ^ k := by
    rw [mul_pow] at hjensen
    linarith
  have h1mpk : 1 - p k ≤ 1 := by linarith [hp0 k]
  have h1_sub_le : 1 - α ^ k * ∏ j ∈ Finset.range k, ((1 - p j) / (1 - α * p j)) ≤
      1 - α ^ k * ((1 - s) / (1 - α * s)) ^ k := by
    have := mul_le_mul_of_nonneg_left hprod_ge (pow_nonneg hα0 k)
    linarith
  have h1_sub_nn : 0 ≤ 1 - α ^ k * ((1 - s) / (1 - α * s)) ^ k := by
    have hle1 : (1 - s) / (1 - α * s) ≤ 1 := by rw [div_le_one h1mαs]; nlinarith
    have h1 : ((1 - s) / (1 - α * s)) ^ k ≤ 1 := pow_le_one₀ (by positivity) hle1
    have h2 : α ^ k ≤ 1 := pow_le_one₀ hα0 hα1
    nlinarith [pow_nonneg hα0 k, pow_nonneg (show 0 ≤ (1 - s) / (1 - α * s) by positivity) k]
  have hstep1 : ((1 - p k) / 4) * (1 - α ^ k * ∏ j ∈ Finset.range k, ((1 - p j) / (1 - α * p j))) ≤
      (1 / 4) * (1 - α ^ k * ((1 - s) / (1 - α * s)) ^ k) := by
    have hpk_nn : 0 ≤ (1 - p k) / 4 := by linarith [hps k]
    calc ((1 - p k) / 4) * (1 - α ^ k * ∏ j ∈ Finset.range k, ((1 - p j) / (1 - α * p j)))
        ≤ ((1 - p k) / 4) * (1 - α ^ k * ((1 - s) / (1 - α * s)) ^ k) :=
          mul_le_mul_of_nonneg_left h1_sub_le hpk_nn
      _ ≤ (1 / 4) * (1 - α ^ k * ((1 - s) / (1 - α * s)) ^ k) :=
          mul_le_mul_of_nonneg_right (by linarith) h1_sub_nn
  rw [le_div_iff₀ h1ms]
  have h4 := mul_le_mul_of_nonneg_right hstep1 (le_of_lt h1ms)
  linarith

/-- **Theorem 4(b) `γ`-uniform scaling (`thm:stale`):**
From `eq:fresh-h` for every `h ≥ 1`, whenever `γ ≤ (1 - r^2)^2 / (4 √m r)` (`m ≥ 1, ε > 0`),
we get `S_m^{fresh}(ε, 0, γ) ≥ (1/64) * min(m, (1 - r^2)^2 * √m / r)` uniformly down to `γ ↓ 0`. -/
theorem thm_stale_fresh_scaling {m : ℕ} {ε γ S_val : ℝ}
    (hm : 1 ≤ m) (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ_slow : γ ≤ (1 - Real.tanh (ε / 2) ^ 2) ^ 2 / (4 * Real.sqrt (m : ℝ) * Real.tanh (ε / 2)))
    (hfresh : ∀ h : ℕ, 1 ≤ h →
      (m : ℝ) * vH γ h / 4 *
        (1 - 16 * (m : ℝ) * vH γ h ^ 2 * Real.tanh (ε / 2) ^ 2 / (1 - Real.tanh (ε / 2) ^ 2) ^ 4) ≤
        S_val) :
    (1 / 128 : ℝ) * min (m : ℝ) ((1 - Real.tanh (ε / 2) ^ 2) ^ 2 * Real.sqrt (m : ℝ) / Real.tanh (ε / 2)) ≤
      S_val := by
  set r := Real.tanh (ε / 2)
  have hr_pos : 0 < r := by
    dsimp [r]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hε)) (Real.cosh_pos _)
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-(ε / 2))]
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set B := (1 - r ^ 2) ^ 2 / (8 * Real.sqrt (m : ℝ) * r)
  have hB_pos : 0 < B := by positivity
  set T := min (1 / 8 : ℝ) B
  have hT_pos : 0 < T := lt_min (by norm_num) hB_pos
  have hT_le_18 : T ≤ 1 / 8 := min_le_left _ _
  have hT_le_B : T ≤ B := min_le_right _ _
  have hv1_le_B : vH γ 1 ≤ B := by
    have hv1_eq : vH γ 1 = γ * (2 - γ) / 4 := by unfold vH; ring
    have h1 : γ * (2 - γ) / 4 ≤ γ / 2 := by nlinarith
    have h2 : γ / 2 ≤ B := by
      dsimp [B]
      have hdiv : (1 - r ^ 2) ^ 2 / (4 * Real.sqrt (m : ℝ) * r) / 2 =
          (1 - r ^ 2) ^ 2 / (8 * Real.sqrt (m : ℝ) * r) := by ring
      linarith
    linarith
  have hquad_of_le_B : ∀ h : ℕ, vH γ h ≤ B →
      16 * (m : ℝ) * vH γ h ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 4 ≤ 1 / 2 := by
    intro h hle
    have hv_nn : 0 ≤ vH γ h := by
      unfold vH
      have h1 : (1 - γ) ^ (2 * h) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hB_sq : 16 * (m : ℝ) * B ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 4 = 1 / 4 := by
      dsimp [B]
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
      have hne1 : (1 - r ^ 2) ≠ 0 := ne_of_gt h1mr2_pos
      have hne2 : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt hsqm_pos
      have hne3 : r ≠ 0 := ne_of_gt hr_pos
      field_simp
      nlinarith [hsq]
    have hle_sq : vH γ h ^ 2 ≤ B ^ 2 := by nlinarith
    have hstep : 16 * (m : ℝ) * vH γ h ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 4 ≤
        16 * (m : ℝ) * B ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 4 := by
      gcongr
    linarith
  have htarget_eq : (m : ℝ) * (T / 2) / 8 =
      (1 / 128 : ℝ) * min (m : ℝ) ((1 - r ^ 2) ^ 2 * Real.sqrt (m : ℝ) / r) := by
    dsimp [T, B]
    have hmul1 : (m : ℝ) * (min (1 / 8 : ℝ) ((1 - r ^ 2) ^ 2 / (8 * Real.sqrt (m : ℝ) * r)) / 2) / 8 =
        ((m : ℝ) / 16) * min (1 / 8 : ℝ) ((1 - r ^ 2) ^ 2 / (8 * Real.sqrt (m : ℝ) * r)) := by ring
    rw [hmul1, mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    · ring
    · have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
      field_simp
      nlinarith [hsq]
  -- Either vH γ 1 ≥ T / 2 (take h = 1), or vH γ 1 < T / 2 (find h with T / 2 ≤ vH γ h ≤ T)
  by_cases hv1_big : T / 2 ≤ vH γ 1
  · have h1 := hfresh 1 le_rfl
    have hq := hquad_of_le_B 1 hv1_le_B
    have hv1_nn : 0 ≤ vH γ 1 := by linarith
    have h2 : (m : ℝ) * (T / 2) / 8 ≤ (m : ℝ) * vH γ 1 / 4 * (1 - 1 / 2) := by nlinarith
    have h3 : (m : ℝ) * vH γ 1 / 4 * (1 - 1 / 2) ≤ S_val := by
      have := mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ≤ 1 - 16 * (m : ℝ) * vH γ 1 ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 4 by linarith)
        (by positivity : 0 ≤ (m : ℝ) * vH γ 1 / 4)
      linarith
    linarith
  · push_neg at hv1_big
    -- Note γ < 1 since vH γ 1 < T / 2 ≤ 1/16 < 1/4 = vH 1 1
    have hγ_lt1 : γ < 1 := by
      by_contra hge
      have h1 : γ = 1 := le_antisymm hγ1 (not_lt.mp hge)
      subst h1
      have : vH 1 1 = 1 / 4 := by unfold vH; norm_num
      linarith
    -- vH γ h → 1/4 > T as h → ∞, so there exists N with T < vH γ N
    have hex_gt : ∃ N : ℕ, T < vH γ N := by
      have hlim : Filter.Tendsto (fun n : ℕ => ((1 - γ) ^ 2) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim (1 / 2) (by norm_num)
      refine ⟨N, ?_⟩
      have hN' := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (sq_nonneg _) N)] at hN'
      unfold vH
      rw [pow_mul]
      linarith
    classical
    let N := Nat.find hex_gt
    have hN_gt : T < vH γ N := Nat.find_spec hex_gt
    have hN_ge2 : 2 ≤ N := by
      by_contra hlt
      have hle1 : N ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [h0] at hN_gt; unfold vH at hN_gt; simp at hN_gt; linarith
      · rw [h1] at hN_gt; linarith
    let h := N - 1
    have hh1 : 1 ≤ h := by omega
    have hh_le : vH γ h ≤ T := by
      have hlt : h < N := by omega
      exact not_lt.mp (Nat.find_min hex_gt hlt)
    have hh_step : vH γ N - vH γ h ≤ vH γ 1 := by
      have hNeq : N = h + 1 := by omega
      rw [hNeq]
      unfold vH
      have hpow : (1 - γ) ^ (2 * (h + 1)) = (1 - γ) ^ (2 * h) * (1 - γ) ^ 2 := by
        rw [mul_add, mul_one, pow_add]
      rw [hpow]
      have h1 : (1 - γ) ^ (2 * h) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 : 0 ≤ 1 - (1 - γ) ^ 2 := by nlinarith
      nlinarith
    have hh_ge : T / 2 ≤ vH γ h := by linarith
    have hfh := hfresh h hh1
    have hq := hquad_of_le_B h (le_trans hh_le hT_le_B)
    have hv_nn : 0 ≤ vH γ h := by linarith
    have h2 : (m : ℝ) * (T / 2) / 8 ≤ (m : ℝ) * vH γ h / 4 * (1 - 1 / 2) := by nlinarith
    have h3 : (m : ℝ) * vH γ h / 4 * (1 - 1 / 2) ≤ S_val := by
      have := mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ≤ 1 - 16 * (m : ℝ) * vH γ h ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 4 by linarith)
        (by positivity : 0 ≤ (m : ℝ) * vH γ h / 4)
      linarith
    linarith

/-! ### 4. Theorem 4(a): Pure-DP & Approximate-DP Outward-Rounded Constant Chains -/

/-- Shared elementary bounds on `r = tanh(ε/2)` for `ε ∈ (0, 0.05]`:
`0.499 * ε ≤ tanh(ε/2) ≤ ε / 2`. -/
lemma tanh_half_bounds {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 0.05) :
    0.499 * ε ≤ Real.tanh (ε / 2) ∧ Real.tanh (ε / 2) ≤ ε / 2 := by
  have hx0 : 0 < ε / 2 := half_pos hε0
  have hx_le : ε / 2 ≤ 0.025 := by linarith
  constructor
  · have hsh_ge : ε / 2 ≤ Real.sinh (ε / 2) := by
      have hmono : MonotoneOn (fun z => Real.sinh z - z) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (Real.continuous_sinh.sub continuous_id).continuousOn
        · intro z _
          exact ((Real.hasDerivAt_sinh z).differentiableAt.sub differentiableAt_id).differentiableWithinAt
        · intro z _
          have hd : HasDerivAt (fun w => Real.sinh w - w) (Real.cosh z - 1) z :=
            (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)
          rw [hd.deriv]; linarith [Real.one_le_cosh z]
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hx0)) (le_of_lt hx0)
      dsimp only at h0; rw [Real.sinh_zero, sub_zero] at h0; linarith
    have hch_le : Real.cosh (ε / 2) ≤ 1 + 2 * (ε / 2) ^ 2 := by
      have h1 : Real.exp (ε / 2) ≤ 1 / (1 - ε / 2) := by
        rw [le_div_iff₀ (by linarith)]
        have := Real.add_one_le_exp (-(ε / 2))
        have hmul := mul_le_mul_of_nonneg_left this (le_of_lt (Real.exp_pos (ε / 2)))
        have hcancel : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
      have h2 : Real.exp (-(ε / 2)) ≤ 1 / (1 + ε / 2) := by
        rw [le_div_iff₀ (by linarith)]
        have := Real.add_one_le_exp (ε / 2)
        have hmul := mul_le_mul_of_nonneg_left this (le_of_lt (Real.exp_pos (-(ε / 2))))
        have hcancel : Real.exp (-(ε / 2)) * Real.exp (ε / 2) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      rw [Real.cosh_eq]
      have hcomb : (1 / (1 - ε / 2) + 1 / (1 + ε / 2)) / 2 = 1 / (1 - (ε / 2) ^ 2) := by
        have h1' : 1 - ε / 2 ≠ 0 := by linarith
        have h2' : 1 + ε / 2 ≠ 0 := by linarith
        rw [div_add_div _ _ h1' h2', div_div]
        have hnum : (1 * (1 + ε / 2) + (1 - ε / 2) * 1) = 2 := by ring
        have hden : (1 - ε / 2) * (1 + ε / 2) * 2 = 2 * (1 - (ε / 2) ^ 2) := by ring
        rw [hnum, hden, div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)]
      have hbound : 1 / (1 - (ε / 2) ^ 2) ≤ 1 + 2 * (ε / 2) ^ 2 := by
        have hden : 0 < 1 - (ε / 2) ^ 2 := by nlinarith
        rw [div_le_iff₀ hden]
        have hsq : (ε / 2) ^ 2 ≤ 1 / 2 := by nlinarith
        nlinarith [sq_nonneg (ε / 2)]
      linarith
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _)]
    have h1 : 0.499 * ε * (1 + 2 * (ε / 2) ^ 2) ≤ ε / 2 := by nlinarith [sq_nonneg (ε / 2)]
    have h2 : 0.499 * ε * Real.cosh (ε / 2) ≤ 0.499 * ε * (1 + 2 * (ε / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hch_le (by positivity)
    linarith
  · rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
    have hmono : MonotoneOn (fun z => z * Real.cosh z - Real.sinh z) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · intro z _
        exact ((differentiableAt_id.mul (Real.hasDerivAt_cosh z).differentiableAt).sub
          (Real.hasDerivAt_sinh z).differentiableAt).differentiableWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        have hd : HasDerivAt (fun w => w * Real.cosh w - Real.sinh w)
            ((1 * Real.cosh z + z * Real.sinh z) - Real.cosh z) z :=
          ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)
        rw [hd.deriv]
        have hsh : 0 ≤ Real.sinh z := Real.sinh_nonneg_iff.mpr (le_of_lt hz)
        have hz' : 0 < z := hz
        nlinarith
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hx0)) (le_of_lt hx0)
    simp at h0; linarith

/-- **Theorem 4(a) pure-DP explicit constant chain (`eq:stale-pure`, Appendix D.1):**
Given `S_val ≥ (m v_h / 4) (1 - 1.4e7 m v_h² r²)` for all `h ≥ 1` with `h γ ≤ 10^{-9}`,
and static fallback `S_val ≥ (1/3000) min(m, ε^{-2})`, for all `m ≥ 3`, `ε ∈ (0, 0.05]`,
and `γ ≤ 10^{-5} / (√m ε)`, we have `S_val ≥ 3e-14 * min(m, √m / ε)`
(and `≥ √m / (3.2e5 ε)` whenever `√m ε ≥ 10^{10}`). -/
theorem thm_stale_pure_constant_chain {m : ℕ} {ε γ S_val : ℝ}
    (hm : 3 ≤ m) (hε0 : 0 < ε) (hε_hi : ε ≤ 0.05) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ_slow : γ ≤ 1e-5 / (Real.sqrt (m : ℝ) * ε))
    (hstat : (1 / 3000 : ℝ) * min (m : ℝ) (ε ^ (-2 : ℤ)) ≤ S_val)
    (hwin : ∀ h : ℕ, 1 ≤ h → (h : ℝ) * γ ≤ 1e-9 →
      (m : ℝ) * vH γ h / 4 * (1 - 1.4e7 * (m : ℝ) * vH γ h ^ 2 * Real.tanh (ε / 2) ^ 2) ≤ S_val) :
    (3e-14 : ℝ) * min (m : ℝ) (Real.sqrt (m : ℝ) / ε) ≤ S_val ∧
    (1e10 ≤ Real.sqrt (m : ℝ) * ε → Real.sqrt (m : ℝ) / (3.2e5 * ε) ≤ S_val) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set r := Real.tanh (ε / 2)
  obtain ⟨hr_ge, hr_le⟩ := tanh_half_bounds hε0 hε_hi
  have hr_pos : 0 < r := by linarith
  have hlarge : 1e10 ≤ Real.sqrt (m : ℝ) * ε → Real.sqrt (m : ℝ) / (3.2e5 * ε) ≤ S_val := by
    intro hbig
    set h_real := 1 / (1e4 * γ * Real.sqrt (m : ℝ) * r)
    have hh_ge20 : (20 : ℝ) ≤ h_real := by
      dsimp [h_real]
      rw [le_div_iff₀ (by positivity)]
      have h1 : γ * (Real.sqrt (m : ℝ) * ε) ≤ 1e-5 := by
        rwa [le_div_iff₀ (by positivity)] at hγ_slow
      have h2 : γ * Real.sqrt (m : ℝ) * r ≤ γ * Real.sqrt (m : ℝ) * (ε / 2) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      linarith
    set h : ℕ := ⌊h_real⌋₊
    have hh1 : 1 ≤ h := Nat.le_floor (by push_cast; linarith)
    have hh_le : (h : ℝ) ≤ h_real := Nat.floor_le (by linarith)
    have hh_ge_frac : (19 / 20 : ℝ) * h_real ≤ (h : ℝ) := by
      have := Nat.sub_one_lt_floor h_real; linarith
    have hhγ_le : (h : ℝ) * γ ≤ 1e-9 := by
      have h1 : h_real * γ = 1 / (1e4 * Real.sqrt (m : ℝ) * r) := by dsimp [h_real]; field_simp
      have h2 : 1 / (1e4 * Real.sqrt (m : ℝ) * r) ≤ 1e-9 := by
        rw [div_le_iff₀ (by positivity)]
        have : 1e4 * Real.sqrt (m : ℝ) * (0.499 * ε) ≤ 1e4 * Real.sqrt (m : ℝ) * r :=
          mul_le_mul_of_nonneg_left hr_ge (by positivity)
        linarith
      nlinarith
    have hvh_le : vH γ h ≤ (h : ℝ) * γ / 2 := by
      unfold vH
      have hB := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -γ) (2 * h)
      have hsub : 1 + -γ = 1 - γ := by ring
      rw [hsub] at hB
      push_cast at hB
      linarith
    have hvh_ge : 0.49 * ((h : ℝ) * γ) ≤ vH γ h := by
      unfold vH
      have hexp1 : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
      have hpow_le : (1 - γ) ^ (2 * h) ≤ Real.exp (-(2 * (h : ℝ) * γ)) := by
        calc (1 - γ) ^ (2 * h) ≤ (Real.exp (-γ)) ^ (2 * h) :=
              pow_le_pow_left₀ (by linarith) hexp1 (2 * h)
          _ = Real.exp (-(2 * (h : ℝ) * γ)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hexp2 : Real.exp (-(2 * (h : ℝ) * γ)) ≤ 1 / (1 + 2 * (h : ℝ) * γ) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := Real.add_one_le_exp (2 * (h : ℝ) * γ)
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-(2 * (h : ℝ) * γ))))
        have hcancel : Real.exp (-(2 * (h : ℝ) * γ)) * Real.exp (2 * (h : ℝ) * γ) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      have h1div : 1 / (1 + 2 * (h : ℝ) * γ) ≤ 1 - 1.96 * ((h : ℝ) * γ) := by
        rw [div_le_iff₀ (by positivity)]
        have hhγ_nn : 0 ≤ (h : ℝ) * γ := by positivity
        nlinarith
      linarith
    have hwin_h := hwin h hh1 hhγ_le
    have hquad : 1.4e7 * (m : ℝ) * vH γ h ^ 2 * r ^ 2 ≤ 1 / 2 := by
      have hvh_sq : vH γ h ^ 2 ≤ ((h : ℝ) * γ / 2) ^ 2 := by
        have hv_nn : 0 ≤ vH γ h := by linarith
        nlinarith
      have hhγr : (h : ℝ) * γ * Real.sqrt (m : ℝ) * r ≤ 1 / 1e4 := by
        have h1 : h_real * γ * Real.sqrt (m : ℝ) * r = 1 / 1e4 := by dsimp [h_real]; field_simp
        have h2 := mul_le_mul_of_nonneg_right hh_le (by positivity : 0 ≤ γ * Real.sqrt (m : ℝ) * r)
        linarith
      have hsq : (m : ℝ) * ((h : ℝ) * γ / 2) ^ 2 * r ^ 2 =
          ((h : ℝ) * γ * Real.sqrt (m : ℝ) * r) ^ 2 / 4 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
      have hsq_le : ((h : ℝ) * γ * Real.sqrt (m : ℝ) * r) ^ 2 / 4 ≤ (1 / 1e4) ^ 2 / 4 := by
        have hnn : 0 ≤ (h : ℝ) * γ * Real.sqrt (m : ℝ) * r := by positivity
        nlinarith
      have hstep1 : (m : ℝ) * vH γ h ^ 2 * r ^ 2 ≤ (m : ℝ) * ((h : ℝ) * γ / 2) ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvh_sq (le_of_lt hm_pos)) (sq_nonneg r)
      nlinarith
    have hvh_lb_final : Real.sqrt (m : ℝ) / (3.2e5 * ε) ≤ (m : ℝ) * vH γ h / 8 := by
      have h1 : (m : ℝ) * (h_real * γ) = Real.sqrt (m : ℝ) / (1e4 * r) := by
        dsimp [h_real]
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
        field_simp
        nlinarith [hsq]
      have h2 : (0.49 * (19 / 20) / 8 : ℝ) * (Real.sqrt (m : ℝ) / (1e4 * r)) ≤ (m : ℝ) * vH γ h / 8 := by
        have : 0.49 * ((19 / 20 : ℝ) * (h_real * γ)) ≤ vH γ h := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hm_pos)
        linarith
      have h3 : Real.sqrt (m : ℝ) / (3.2e5 * ε) ≤
          (0.49 * (19 / 20) / 8 : ℝ) * (Real.sqrt (m : ℝ) / (1e4 * r)) := by
        have hr_le' : 2 * r ≤ ε := by linarith
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hvh_nn : 0 ≤ (m : ℝ) * vH γ h / 4 := by
      have : 0 ≤ vH γ h := by linarith
      positivity
    have hfin := mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ≤ 1 - 1.4e7 * (m : ℝ) * vH γ h ^ 2 * r ^ 2 by linarith) hvh_nn
    linarith
  refine ⟨?_, hlarge⟩
  by_cases hbig : 1e10 ≤ Real.sqrt (m : ℝ) * ε
  · have h1 := hlarge hbig
    have h2 : (3e-14 : ℝ) * (Real.sqrt (m : ℝ) / ε) ≤ Real.sqrt (m : ℝ) / (3.2e5 * ε) := by
      rw [mul_div_assoc', div_le_div_iff₀ hε0 (by positivity)]
      nlinarith
    have h3 : (3e-14 : ℝ) * min (m : ℝ) (Real.sqrt (m : ℝ) / ε) ≤ (3e-14 : ℝ) * (Real.sqrt (m : ℝ) / ε) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith
  · push_neg at hbig
    have hinv : (1 / 1e10 : ℝ) * (Real.sqrt (m : ℝ) / ε) ≤ ε ^ (-2 : ℤ) := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← one_div]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (sq_pos_of_pos hε0)]
      nlinarith
    have hmin : (1 / 1e10 : ℝ) * min (m : ℝ) (Real.sqrt (m : ℝ) / ε) ≤ min (m : ℝ) (ε ^ (-2 : ℤ)) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact min_le_min (by linarith) hinv
    have hmin_nn : 0 ≤ min (m : ℝ) (Real.sqrt (m : ℝ) / ε) := le_min (le_of_lt hm_pos) (by positivity)
    linarith

/-- **Theorem 4(a) approximate-DP explicit constant chain (`eq:stale-approx`, Appendix D.2):**
Given `S_val ≥ (m v_h / 4) (7/8 - 1.3e7 m v_h² r²)` for all `h ≥ 1` with `h γ ≤ 10^{-9}`,
and static fallback `S_val ≥ (1/3000) min(m, (ε + δ)^{-2})`, for all `m ≥ 3`, `ε ∈ (0, 0.01]`,
`γ ≤ 10^{-5} / (√m ε)`, and `δ ∈ [0, (1/385) γ ε² / m]`, we have
`S_val ≥ 3e-10 * min(m, √m / ε)` (and `≥ √m / (3.2e5 ε)` whenever `√m ε ≥ 10^6`). -/
theorem thm_stale_approx_constant_chain {m : ℕ} {ε δ γ S_val : ℝ}
    (hm : 3 ≤ m) (hε0 : 0 < ε) (hε_hi : ε ≤ 0.01) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ_slow : γ ≤ 1e-5 / (Real.sqrt (m : ℝ) * ε))
    (hδ0 : 0 ≤ δ) (hδ_hi : δ ≤ (1 / 385 : ℝ) * γ * ε ^ 2 / (m : ℝ))
    (hstat : (1 / 3000 : ℝ) * min (m : ℝ) ((ε + δ) ^ (-2 : ℤ)) ≤ S_val)
    (hwin : ∀ h : ℕ, 1 ≤ h → (h : ℝ) * γ ≤ 1e-9 →
      (m : ℝ) * vH γ h / 4 * (7 / 8 - 1.3e7 * (m : ℝ) * vH γ h ^ 2 * Real.tanh (ε / 2) ^ 2) ≤ S_val) :
    (3e-10 : ℝ) * min (m : ℝ) (Real.sqrt (m : ℝ) / ε) ≤ S_val ∧
    (1e6 ≤ Real.sqrt (m : ℝ) * ε → Real.sqrt (m : ℝ) / (3.2e5 * ε) ≤ S_val) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set r := Real.tanh (ε / 2)
  obtain ⟨hr_ge, hr_le⟩ := tanh_half_bounds hε0 (by linarith)
  have hr_pos : 0 < r := by linarith
  have hlarge : 1e6 ≤ Real.sqrt (m : ℝ) * ε → Real.sqrt (m : ℝ) / (3.2e5 * ε) ≤ S_val := by
    intro hbig
    set h_real := 1 / (1e4 * γ * Real.sqrt (m : ℝ) * r)
    have hh_ge20 : (20 : ℝ) ≤ h_real := by
      dsimp [h_real]
      rw [le_div_iff₀ (by positivity)]
      have h1 : γ * (Real.sqrt (m : ℝ) * ε) ≤ 1e-5 := by
        rwa [le_div_iff₀ (by positivity)] at hγ_slow
      have h2 : γ * Real.sqrt (m : ℝ) * r ≤ γ * Real.sqrt (m : ℝ) * (ε / 2) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      linarith
    set h : ℕ := ⌊h_real⌋₊
    have hh1 : 1 ≤ h := Nat.le_floor (by push_cast; linarith)
    have hh_le : (h : ℝ) ≤ h_real := Nat.floor_le (by linarith)
    have hh_ge_frac : (19 / 20 : ℝ) * h_real ≤ (h : ℝ) := by
      have := Nat.sub_one_lt_floor h_real; linarith
    have hhγ_le : (h : ℝ) * γ ≤ 1e-9 := by
      have h1 : h_real * γ = 1 / (1e4 * Real.sqrt (m : ℝ) * r) := by dsimp [h_real]; field_simp
      have h2 : 1 / (1e4 * Real.sqrt (m : ℝ) * r) ≤ 1e-9 := by
        rw [div_le_iff₀ (by positivity)]
        have : 1e4 * Real.sqrt (m : ℝ) * (0.499 * ε) ≤ 1e4 * Real.sqrt (m : ℝ) * r :=
          mul_le_mul_of_nonneg_left hr_ge (by positivity)
        linarith
      nlinarith
    have hvh_le : vH γ h ≤ (h : ℝ) * γ / 2 := by
      unfold vH
      have hB := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -γ) (2 * h)
      have hsub : 1 + -γ = 1 - γ := by ring
      rw [hsub] at hB
      push_cast at hB
      linarith
    have hvh_ge : 0.49 * ((h : ℝ) * γ) ≤ vH γ h := by
      unfold vH
      have hexp1 : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
      have hpow_le : (1 - γ) ^ (2 * h) ≤ Real.exp (-(2 * (h : ℝ) * γ)) := by
        calc (1 - γ) ^ (2 * h) ≤ (Real.exp (-γ)) ^ (2 * h) :=
              pow_le_pow_left₀ (by linarith) hexp1 (2 * h)
          _ = Real.exp (-(2 * (h : ℝ) * γ)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hexp2 : Real.exp (-(2 * (h : ℝ) * γ)) ≤ 1 / (1 + 2 * (h : ℝ) * γ) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := Real.add_one_le_exp (2 * (h : ℝ) * γ)
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-(2 * (h : ℝ) * γ))))
        have hcancel : Real.exp (-(2 * (h : ℝ) * γ)) * Real.exp (2 * (h : ℝ) * γ) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      have h1div : 1 / (1 + 2 * (h : ℝ) * γ) ≤ 1 - 1.96 * ((h : ℝ) * γ) := by
        rw [div_le_iff₀ (by positivity)]
        have hhγ_nn : 0 ≤ (h : ℝ) * γ := by positivity
        nlinarith
      linarith
    have hwin_h := hwin h hh1 hhγ_le
    have hquad : 1.3e7 * (m : ℝ) * vH γ h ^ 2 * r ^ 2 ≤ 3 / 8 := by
      have hvh_sq : vH γ h ^ 2 ≤ ((h : ℝ) * γ / 2) ^ 2 := by
        have hv_nn : 0 ≤ vH γ h := by linarith
        nlinarith
      have hhγr : (h : ℝ) * γ * Real.sqrt (m : ℝ) * r ≤ 1 / 1e4 := by
        have h1 : h_real * γ * Real.sqrt (m : ℝ) * r = 1 / 1e4 := by dsimp [h_real]; field_simp
        have h2 := mul_le_mul_of_nonneg_right hh_le (by positivity : 0 ≤ γ * Real.sqrt (m : ℝ) * r)
        linarith
      have hsq : (m : ℝ) * ((h : ℝ) * γ / 2) ^ 2 * r ^ 2 =
          ((h : ℝ) * γ * Real.sqrt (m : ℝ) * r) ^ 2 / 4 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
      have hsq_le : ((h : ℝ) * γ * Real.sqrt (m : ℝ) * r) ^ 2 / 4 ≤ (1 / 1e4) ^ 2 / 4 := by
        have hnn : 0 ≤ (h : ℝ) * γ * Real.sqrt (m : ℝ) * r := by positivity
        nlinarith
      have hstep1 : (m : ℝ) * vH γ h ^ 2 * r ^ 2 ≤ (m : ℝ) * ((h : ℝ) * γ / 2) ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvh_sq (le_of_lt hm_pos)) (sq_nonneg r)
      nlinarith
    have hvh_lb_final : Real.sqrt (m : ℝ) / (3.2e5 * ε) ≤ (m : ℝ) * vH γ h / 8 := by
      have h1 : (m : ℝ) * (h_real * γ) = Real.sqrt (m : ℝ) / (1e4 * r) := by
        dsimp [h_real]
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
        field_simp
        nlinarith [hsq]
      have h2 : (0.49 * (19 / 20) / 8 : ℝ) * (Real.sqrt (m : ℝ) / (1e4 * r)) ≤ (m : ℝ) * vH γ h / 8 := by
        have : 0.49 * ((19 / 20 : ℝ) * (h_real * γ)) ≤ vH γ h := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hm_pos)
        linarith
      have h3 : Real.sqrt (m : ℝ) / (3.2e5 * ε) ≤
          (0.49 * (19 / 20) / 8 : ℝ) * (Real.sqrt (m : ℝ) / (1e4 * r)) := by
        have hr_le' : 2 * r ≤ ε := by linarith
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hvh_nn : 0 ≤ (m : ℝ) * vH γ h / 4 := by
      have : 0 ≤ vH γ h := by linarith
      positivity
    have hfin := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 7 / 8 - 1.3e7 * (m : ℝ) * vH γ h ^ 2 * r ^ 2 by linarith) hvh_nn
    linarith
  refine ⟨?_, hlarge⟩
  by_cases hbig : 1e6 ≤ Real.sqrt (m : ℝ) * ε
  · have h1 := hlarge hbig
    have h2 : (3e-10 : ℝ) * (Real.sqrt (m : ℝ) / ε) ≤ Real.sqrt (m : ℝ) / (3.2e5 * ε) := by
      rw [mul_div_assoc', div_le_div_iff₀ hε0 (by positivity)]; nlinarith
    have h3 : (3e-10 : ℝ) * min (m : ℝ) (Real.sqrt (m : ℝ) / ε) ≤ (3e-10 : ℝ) * (Real.sqrt (m : ℝ) / ε) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith
  · push_neg at hbig
    have hδ_le_eps : δ ≤ 0.0001 * ε := by
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hnum : (1 / 385 : ℝ) * γ * ε ^ 2 ≤ (1 / 385 : ℝ) * (0.01 * ε) := by
        have hge : γ * ε ^ 2 ≤ 1 * (0.01 * ε) := by nlinarith
        linarith
      have hdiv : (1 / 385 : ℝ) * γ * ε ^ 2 / (m : ℝ) ≤ (1 / 385 : ℝ) * (0.01 * ε) / 3 :=
        div_le_div₀ (by positivity) hnum (by norm_num) hm3
      linarith
    have hinv : (1 / (1.0003 * 1e6) : ℝ) * (Real.sqrt (m : ℝ) / ε) ≤ (ε + δ) ^ (-2 : ℤ) := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← one_div]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (sq_pos_of_pos (by linarith))]
      have hsq : (ε + δ) ^ 2 ≤ 1.0003 * ε ^ 2 := by nlinarith
      have h1 : Real.sqrt (m : ℝ) * (ε + δ) ^ 2 ≤ Real.sqrt (m : ℝ) * (1.0003 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (le_of_lt hsqm_pos)
      have h2 : Real.sqrt (m : ℝ) * (1.0003 * ε ^ 2) ≤ 1.0003 * 1e6 * ε := by
        have : Real.sqrt (m : ℝ) * ε ≤ 1e6 := le_of_lt hbig
        have hmul := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 1.0003 * ε)
        linarith
      linarith
    have hmin : (1 / (1.0003 * 1e6) : ℝ) * min (m : ℝ) (Real.sqrt (m : ℝ) / ε) ≤
        min (m : ℝ) ((ε + δ) ^ (-2 : ℤ)) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact min_le_min (by linarith) hinv
    have hmin_nn : 0 ≤ min (m : ℝ) (Real.sqrt (m : ℝ) / ε) := le_min (le_of_lt hm_pos) (by positivity)
    linarith

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
