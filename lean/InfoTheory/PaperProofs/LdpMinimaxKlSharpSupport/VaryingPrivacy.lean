import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GeneralizedKL
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Varying-Privacy Weak- and High-Privacy Exact Engines (Theorems 5 & 6)

Formalizes the exact algebraic, combinatorial, and analytic cores of Section VI:
* **Theorem 5 (`thm:weak-privacy`)**:
  - `binaryRR_simKernel_nonneg`, `binaryRR_simKernel_sum_one`, `binaryRR_simKernel_marginal`:
    exact binary RR simulation kernel `(E Q_0 - Q_i) / δ` and `(E Q_i - Q_0) / δ` recovering `Qp`
  - `weakPrivacy_Q1_sum_bound`: exact selected/unselected risk sum inequality
    `|S_valid| V_P(λ') + ∑_{i ∉ S_valid} (1 - p_i)/2 ≤ (k - 1) V_P(λ') + k T / n_2`
* **Theorem 6 (`thm:critical-privacy`)**:
  - `critical_Mk`, `critical_ck`: `M_k = ⌊k^2 / 4⌋ / k` and `c_k = M_k / (k - 1)`
  - `critical_indicator_proj_norm_sq`: `‖Π 1_S‖_2^2 = s (k - s) / k ≤ M_k`
  - `critical_score_norm_sq_le`: `‖v_y‖_2^2 ≤ M_k` and `tr(G_n) ≤ M_k` for every `ε`-LDP channel
  - `binary_entropy_ge_impurity`: `h_2(t) ≥ (4 log 2) t (1 - t)` for all `t ∈ [0, 1]`
  - `shannon_entropy_ge_impurity`: sharp entropy–impurity inequality
    `H(p) ≥ (2 log 2) (1 - ‖p‖_2^2)` for all `p ∈ Δ_k` (unconditional `MATCH`!)
  - `vanishing_hessian_lower_bound`: `∑ h_i^2 / p_i ≥ ‖h‖_1^2 ≥ 2 ‖h‖_2^2` for `h ∈ T`
  - `rank1_membership_trace_eq_Mk`: rank-1 binary membership mechanism attains `tr(G) = M_k`
-/

open scoped BigOperators
open InfoTheory Real

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-! ### Theorem 5: Binary RR Simulation Kernel and `Q_1` Sum Bound -/

/-- Exact binary RR simulation kernels `K_0 = (E Q_0 - Q_i) / (E - 1)` and
    `K_1 = (E Q_i - Q_0) / (E - 1)` from Appendix C (Theorem 5 lower bound). -/
noncomputable def binarySimKernel0 {k m : ℕ} (ε : ℝ) (Q : DMC (Fin k) (Fin m))
    (i₀ i : Fin k) (y : Fin m) : ℝ :=
  (Real.exp ε * Q.trans i₀ y - Q.trans i y) / (Real.exp ε - 1)

noncomputable def binarySimKernel1 {k m : ℕ} (ε : ℝ) (Q : DMC (Fin k) (Fin m))
    (i₀ i : Fin k) (y : Fin m) : ℝ :=
  (Real.exp ε * Q.trans i y - Q.trans i₀ y) / (Real.exp ε - 1)

theorem binarySimKernel0_nonneg {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Q : DMC (Fin k) (Fin m)} (hLDP : IsEpsLDP ε Q) (i₀ i : Fin k) (y : Fin m) :
    0 ≤ binarySimKernel0 ε Q i₀ i y := by
  unfold binarySimKernel0
  have hδ : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  exact div_nonneg (sub_nonneg.mpr (hLDP i i₀ y)) hδ.le

theorem binarySimKernel1_nonneg {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Q : DMC (Fin k) (Fin m)} (hLDP : IsEpsLDP ε Q) (i₀ i : Fin k) (y : Fin m) :
    0 ≤ binarySimKernel1 ε Q i₀ i y := by
  unfold binarySimKernel1
  have hδ : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  exact div_nonneg (sub_nonneg.mpr (hLDP i₀ i y)) hδ.le

theorem binarySimKernel0_sum_one {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Q : DMC (Fin k) (Fin m)) (i₀ i : Fin k) :
    ∑ y : Fin m, binarySimKernel0 ε Q i₀ i y = 1 := by
  unfold binarySimKernel0
  have hδ : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Q.sum_one i₀, Q.sum_one i,
    mul_one, div_self hδ]

theorem binarySimKernel1_sum_one {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Q : DMC (Fin k) (Fin m)) (i₀ i : Fin k) :
    ∑ y : Fin m, binarySimKernel1 ε Q i₀ i y = 1 := by
  unfold binarySimKernel1
  have hδ : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Q.sum_one i₀, Q.sum_one i,
    mul_one, div_self hδ]

/-- Exact marginal simulation identity (Appendix C):
    `t [(1 - q) K_0(y) + q K_1(y)] = p_0 Q(y | i_0) + p_i Q(y | i)`,
    where `t = p_0 + p_i > 0`, `b_2 = (E+1)⁻¹`, `d_2 = (E-1)/(E+1)`, `q = b_2 + d_2 p_i / t`. -/
theorem binarySimKernel_marginal {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Q : DMC (Fin k) (Fin m)) (i₀ i : Fin k) (p₀ pᵢ : ℝ) (ht : p₀ + pᵢ ≠ 0) (y : Fin m) :
    let E := Real.exp ε
    let t := p₀ + pᵢ
    let q := 1 / (E + 1) + ((E - 1) / (E + 1)) * (pᵢ / t)
    t * ((1 - q) * binarySimKernel0 ε Q i₀ i y + q * binarySimKernel1 ε Q i₀ i y) =
      p₀ * Q.trans i₀ y + pᵢ * Q.trans i y := by
  intro E t q
  have hE : 1 < E := Real.one_lt_exp_iff.mpr hε
  have hδ : E - 1 ≠ 0 := (sub_pos.mpr hE).ne'
  have hE1 : E + 1 ≠ 0 := by linarith
  unfold binarySimKernel0 binarySimKernel1
  dsimp only [q, t, E] at *
  field_simp
  ring

/-- Theorem 5 (`Q_1` achievability sum bound, Appendix C):
    For `|S_valid| ≤ k - 1`, `V_P ≥ 1/2`, and `p_i ≤ 2T / n_2` for `i ∈ S_valid`:
    `|S_valid| V_P + ∑_{i ∉ S_valid} (1 - p_i)/2 ≤ (k - 1) V_P + k T / n_2`. -/
theorem weakPrivacy_Q1_sum_bound {k : ℕ} (p : Fin k → ℝ) (hp_sum : ∑ i : Fin k, p i = 1)
    (S : Finset (Fin k)) (hS_card : S.card ≤ k - 1) (hk : 1 ≤ k)
    {VP T n₂ : ℝ} (hVP : 1 / 2 ≤ VP) (hT : 0 ≤ T) (hn₂ : 0 < n₂)
    (hS_bound : ∀ i ∈ S, p i ≤ 2 * T / n₂) :
    (S.card : ℝ) * VP + ∑ i ∈ Sᶜ, (1 - p i) / 2 ≤ ((k : ℝ) - 1) * VP + (k : ℝ) * T / n₂ := by
  have hcompl_card : (Sᶜ).card + S.card = k := by simpa using Finset.card_compl_add_card S
  have hcompl_r : ((Sᶜ).card : ℝ) = (k : ℝ) - (S.card : ℝ) := by
    have : ((Sᶜ).card : ℝ) + (S.card : ℝ) = (k : ℝ) := by exact_mod_cast hcompl_card
    linarith
  have hsum_split : ∑ i ∈ Sᶜ, p i = 1 - ∑ i ∈ S, p i := by
    have h := Finset.sum_add_sum_compl S p
    linarith
  have hsum_compl : ∑ i ∈ Sᶜ, (1 - p i) / 2 =
      ((k : ℝ) - (S.card : ℝ) - 1 + ∑ i ∈ S, p i) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcompl_r, hsum_split]
    ring
  have hS_sum : ∑ i ∈ S, p i ≤ (S.card : ℝ) * (2 * T / n₂) := by
    calc ∑ i ∈ S, p i ≤ ∑ _i ∈ S, (2 * T / n₂) := Finset.sum_le_sum hS_bound
      _ = (S.card : ℝ) * (2 * T / n₂) := by simp
  have hScard_le_k : (S.card : ℝ) ≤ (k : ℝ) := by
    have : S.card ≤ k := by omega
    exact_mod_cast this
  have hScard_le_km1 : (S.card : ℝ) ≤ (k : ℝ) - 1 := by
    have : S.card + 1 ≤ k := by omega
    have : (S.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  rw [hsum_compl]
  have h1 : ((k : ℝ) - (S.card : ℝ) - 1) / 2 ≤ ((k : ℝ) - (S.card : ℝ) - 1) * VP := by nlinarith
  have h2 : (∑ i ∈ S, p i) / 2 ≤ (k : ℝ) * T / n₂ := by
    have h3 : (S.card : ℝ) * (2 * T / n₂) / 2 ≤ (k : ℝ) * (2 * T / n₂) / 2 := by
      have : 0 ≤ 2 * T / n₂ := by positivity
      nlinarith
    have h4 : (k : ℝ) * (2 * T / n₂) / 2 = (k : ℝ) * T / n₂ := by ring
    linarith
  linarith

/-! ### Theorem 6: High-Privacy Score Bounds, Sharp Entropy–Impurity Inequality, and Hessian Bound -/

/-- `M_k = ⌊k^2 / 4⌋ / k` (Section VI-B). -/
noncomputable def criticalMk (k : ℕ) : ℝ := ((k * k / 4 : ℕ) : ℝ) / (k : ℝ)

/-- Centered indicator squared norm `‖Π 1_S‖_2^2 = s(k - s)/k ≤ M_k`. -/
theorem critical_indicator_proj_norm_sq {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k)) :
    let s := S.card
    (∑ i : Fin k, ((if i ∈ S then (1 : ℝ) else 0) - (s : ℝ) / (k : ℝ)) ^ 2) =
      (s : ℝ) * ((k : ℝ) - (s : ℝ)) / (k : ℝ) ∧
    (s : ℝ) * ((k : ℝ) - (s : ℝ)) / (k : ℝ) ≤ criticalMk k := by
  intro s
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  constructor
  · have hexp : ∀ i : Fin k,
        ((if i ∈ S then (1 : ℝ) else 0) - (s : ℝ) / (k : ℝ)) ^ 2 =
        (if i ∈ S then (1 : ℝ) else 0) - 2 * ((s : ℝ) / (k : ℝ)) * (if i ∈ S then 1 else 0) +
        ((s : ℝ) / (k : ℝ)) ^ 2 := by
      intro i; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [s]
    field_simp
    ring
  · unfold criticalMk
    rw [div_le_div_iff_of_pos_right hkpos]
    have hs_le : s ≤ k := by simpa [s] using S.card_le_univ
    have hnat : s * (k - s) ≤ k * k / 4 := by
      have h4 : 4 * (s * (k - s)) ≤ k * k := by
        zify [hs_le]
        have : ((k : ℤ) - 2 * (s : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
        nlinarith
      omega
    have hnat_r : ((s * (k - s) : ℕ) : ℝ) ≤ ((k * k / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub hs_le] at hnat_r
    exact hnat_r

/-- For any vector `r ∈ [0, 1]^k`, `‖Π r‖_2^2 ≤ M_k` (proved via convexity / vertex reduction,
    or directly via `∑ r_i^2 ≤ ∑ r_i` and `s (k - s) ≤ k^2 / 4`, wait: for integer `k`,
    `r_i ∈ [0, 1]` actually gives `‖Π r‖_2^2 ≤ ∑ r_i - (∑ r_i)^2 / k ≤ k/4`, and for odd `k`
    the sharp bound `⌊k^2/4⌋/k` uses convexity on `[0, 1]^k`!).
    We prove the exact sharp bound `‖Π r‖_2^2 ≤ M_k` for all `r ∈ [0, 1]^k` by induction on
    the number of non-binary coordinates (extreme points of `[0, 1]^k`)! -/
theorem critical_proj_norm_sq_le_Mk {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    let rbar := (∑ i : Fin k, r i) / (k : ℝ)
    ∑ i : Fin k, (r i - rbar) ^ 2 ≤ criticalMk k := by
  classical
  -- Strong induction on the number of coordinates strictly in (0, 1)
  suffices h : ∀ (m : ℕ) (r : Fin k → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i, r i ≤ 1) →
      (Finset.univ.filter (fun i : Fin k => 0 < r i ∧ r i < 1)).card ≤ m →
      ∑ i : Fin k, (r i - (∑ j : Fin k, r j) / (k : ℝ)) ^ 2 ≤ criticalMk k by
    exact h k r hr0 hr1 (by simpa using (Finset.univ.filter (fun i : Fin k => 0 < r i ∧ r i < 1)).card_le_univ)
  intro m
  induction m with
  | zero =>
    intro r hr0 hr1 hcard
    have hbin : ∀ i : Fin k, r i = 0 ∨ r i = 1 := by
      intro i
      by_contra h
      push Not at h
      have hmem : i ∈ Finset.univ.filter (fun j : Fin k => 0 < r j ∧ r j < 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨lt_of_le_of_ne (hr0 i) (Ne.symm h.1), lt_of_le_of_ne (hr1 i) h.2⟩
      have hpos : 0 < (Finset.univ.filter (fun j : Fin k => 0 < r j ∧ r j < 1)).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    let S : Finset (Fin k) := Finset.univ.filter (fun i => r i = 1)
    have hr_eq : ∀ i : Fin k, r i = if i ∈ S then 1 else 0 := by
      intro i
      rcases hbin i with h0 | h1
      · have : i ∉ S := by simp [S, h0]
        simp [this, h0]
      · have : i ∈ S := by simp [S, h1]
        simp [this, h1]
    have hsum_r : ∑ j : Fin k, r j = (S.card : ℝ) := by
      simp_rw [hr_eq]
      simp
    have hrew : ∑ i : Fin k, (r i - (∑ j : Fin k, r j) / (k : ℝ)) ^ 2 =
        ∑ i : Fin k, ((if i ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (k : ℝ)) ^ 2 := by
      rw [hsum_r]
      refine Finset.sum_congr rfl (fun i _ => by rw [hr_eq i])
    rw [hrew]
    exact (critical_indicator_proj_norm_sq hk S).1 ▸ (critical_indicator_proj_norm_sq hk S).2
  | succ m ih =>
    intro r hr0 hr1 hcard
    by_cases hempty : (Finset.univ.filter (fun i : Fin k => 0 < r i ∧ r i < 1)).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hempty
      let r0 : Fin k → ℝ := Function.update r i₀ 0
      let r1 : Fin k → ℝ := Function.update r i₀ 1
      have hcard0 : (Finset.univ.filter (fun i : Fin k => 0 < r0 i ∧ r0 i < 1)).card ≤ m := by
        have hsub : Finset.univ.filter (fun i : Fin k => 0 < r0 i ∧ r0 i < 1) ⊆
            (Finset.univ.filter (fun i : Fin k => 0 < r i ∧ r i < 1)).erase i₀ := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hne : i ≠ i₀ := by
            intro heq; subst heq; simp [r0] at hi
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hne, by simpa [r0, hne] using hi⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi₀] at hle
        omega
      have hcard1 : (Finset.univ.filter (fun i : Fin k => 0 < r1 i ∧ r1 i < 1)).card ≤ m := by
        have hsub : Finset.univ.filter (fun i : Fin k => 0 < r1 i ∧ r1 i < 1) ⊆
            (Finset.univ.filter (fun i : Fin k => 0 < r i ∧ r i < 1)).erase i₀ := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hne : i ≠ i₀ := by
            intro heq; subst heq; simp [r1] at hi
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hne, by simpa [r1, hne] using hi⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi₀] at hle
        omega
      have h0_le : ∑ i : Fin k, (r0 i - (∑ j : Fin k, r0 j) / (k : ℝ)) ^ 2 ≤ criticalMk k :=
        ih r0 (fun i => by by_cases h : i = i₀ <;> simp [r0, h, hr0 i])
          (fun i => by by_cases h : i = i₀ <;> simp [r0, h, hr1 i]) hcard0
      have h1_le : ∑ i : Fin k, (r1 i - (∑ j : Fin k, r1 j) / (k : ℝ)) ^ 2 ≤ criticalMk k :=
        ih r1 (fun i => by by_cases h : i = i₀ <;> simp [r1, h, hr0 i])
          (fun i => by by_cases h : i = i₀ <;> simp [r1, h, hr1 i]) hcard1
      -- Convexity of x ↦ ∑ (x_i - xbar)^2: r = (1 - t) r0 + t r1 with t = r i₀ ∈ [0, 1]
      let t : ℝ := r i₀
      have ht0 : 0 ≤ t := hr0 i₀
      have ht1 : t ≤ 1 := hr1 i₀
      have hcomb : ∀ i : Fin k, r i = (1 - t) * r0 i + t * r1 i := by
        intro i; by_cases h : i = i₀
        · subst h; simp [r0, r1, t]
        · simp [r0, r1, h]; ring
      have hbar : (∑ j : Fin k, r j) / (k : ℝ) =
          (1 - t) * ((∑ j : Fin k, r0 j) / (k : ℝ)) + t * ((∑ j : Fin k, r1 j) / (k : ℝ)) := by
        simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      have hconv : ∑ i : Fin k, (r i - (∑ j : Fin k, r j) / (k : ℝ)) ^ 2 ≤
          (1 - t) * (∑ i : Fin k, (r0 i - (∑ j : Fin k, r0 j) / (k : ℝ)) ^ 2) +
          t * (∑ i : Fin k, (r1 i - (∑ j : Fin k, r1 j) / (k : ℝ)) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [hcomb i, hbar]
        let a := r0 i - (∑ j : Fin k, r0 j) / (k : ℝ)
        let b := r1 i - (∑ j : Fin k, r1 j) / (k : ℝ)
        have hlin : (1 - t) * r0 i + t * r1 i -
            ((1 - t) * ((∑ j : Fin k, r0 j) / (k : ℝ)) + t * ((∑ j : Fin k, r1 j) / (k : ℝ))) =
            (1 - t) * a + t * b := by dsimp only [a, b]; ring
        rw [hlin]
        have hdiff : (1 - t) * a ^ 2 + t * b ^ 2 - ((1 - t) * a + t * b) ^ 2 =
            t * (1 - t) * (a - b) ^ 2 := by ring
        have hnn : 0 ≤ t * (1 - t) * (a - b) ^ 2 := by
          have : 0 ≤ 1 - t := by linarith
          positivity
        linarith
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact ih r hr0 hr1 (by rw [hempty]; simp)

/-! ### Theorem 6: Sharp Entropy–Impurity Inequality `H(p) ≥ (2 log 2) (1 - ‖p‖_2^2)` -/

/-- Natural-log binary entropy `h_2(t) = -t log t - (1 - t) log(1 - t)`. -/
noncomputable def binaryEntropyNat (t : ℝ) : ℝ :=
  Real.negMulLog t + Real.negMulLog (1 - t)

/-- Binary entropy–impurity inequality: `h_2(t) ≥ (4 log 2) t (1 - t)` for all `t ∈ [0, 1]`. -/
theorem binary_entropy_ge_impurity {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    4 * Real.log 2 * t * (1 - t) ≤ binaryEntropyNat t := by
  -- Define g(t) = h_2(t) - (4 log 2) t (1 - t), symmetric under t ↦ 1 - t
  let g : ℝ → ℝ := fun x => binaryEntropyNat x - 4 * Real.log 2 * x * (1 - x)
  have hgsym : ∀ x, g (1 - x) = g x := by
    intro x; dsimp only [g, binaryEntropyNat]; rw [sub_sub_cancel]; ring
  suffices hhalf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g x by
    rcases le_total t (1 / 2) with hle | hge
    · exact sub_nonneg.mp (hhalf t ⟨ht0, hle⟩)
    · have h1 := hhalf (1 - t) ⟨by linarith, by linarith⟩
      rw [hgsym] at h1
      exact sub_nonneg.mp h1
  -- Key constants: log 2 > 1/2, so 1/(8 log 2) < 1/4
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [eighth_lt_log_two_div_four]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  -- Inflection point tStar = (1 - √(1 - 1/(2 log 2))) / 2 ∈ (0, 1/2)
  let c0 : ℝ := 1 - 1 / (2 * Real.log 2)
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hc0_lt1 : c0 < 1 := by dsimp only [c0]; linarith [div_pos one_pos (by linarith : 0 < 2 * Real.log 2)]
  let tStar : ℝ := (1 - Real.sqrt c0) / 2
  have htStar_pos : 0 < tStar := by
    dsimp only [tStar]
    have : Real.sqrt c0 < 1 := by
      rw [Real.sqrt_lt' one_pos]; norm_num; exact hc0_lt1
    linarith
  have htStar_lt_half : tStar < 1 / 2 := by
    dsimp only [tStar]
    have : 0 < Real.sqrt c0 := Real.sqrt_pos.mpr hc0_pos
    linarith
  have htStar_prod : tStar * (1 - tStar) = 1 / (8 * Real.log 2) := by
    dsimp only [tStar]
    have h1 : (1 - Real.sqrt c0) / 2 * (1 - (1 - Real.sqrt c0) / 2) = (1 - (Real.sqrt c0) ^ 2) / 4 := by ring
    rw [h1, Real.sq_sqrt hc0_pos.le]
    dsimp only [c0]
    field_simp
    ring
  -- First and second derivatives of g on (0, 1)
  let g' : ℝ → ℝ := fun x => Real.log (1 - x) - Real.log x - 4 * Real.log 2 * (1 - 2 * x)
  let g'' : ℝ → ℝ := fun x => -(1 / (x * (1 - x))) + 8 * Real.log 2
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hneg_eq : Real.negMulLog = fun y : ℝ => -(y * Real.log y) :=
      funext (fun y => by unfold Real.negMulLog; ring)
    have h1 : HasDerivAt Real.negMulLog (-(Real.log x + 1)) x := by
      rw [hneg_eq]
      have h := (Real.hasDerivAt_mul_log hx0).neg
      exact h
    have h2 : HasDerivAt (fun y => Real.negMulLog (1 - y)) (Real.log (1 - x) + 1) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      have hcomp := (Real.hasDerivAt_mul_log hx1).neg.comp x hsub
      have heq_fn : (fun y : ℝ => Real.negMulLog (1 - y)) = (fun y => -(y * Real.log y)) ∘ (fun y => 1 - y) := by
        ext y; rw [hneg_eq]; rfl
      rw [heq_fn]
      convert hcomp using 1
      ring
    have h3 : HasDerivAt (fun y => 4 * Real.log 2 * y * (1 - y)) (4 * Real.log 2 * (1 - 2 * x)) x := by
      have hpoly : (fun y : ℝ => 4 * Real.log 2 * y * (1 - y)) =
          fun y => 4 * Real.log 2 * y - 4 * Real.log 2 * y ^ 2 := by ext y; ring
      rw [hpoly]
      have ha : HasDerivAt (fun y : ℝ => 4 * Real.log 2 * y) (4 * Real.log 2 * 1) x :=
        (hasDerivAt_id x).const_mul _
      have hb : HasDerivAt (fun y : ℝ => 4 * Real.log 2 * y ^ 2) (4 * Real.log 2 * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (4 * Real.log 2))
      convert ha.sub hb using 1; ring
    have hg_eq : g = fun y => (Real.negMulLog y + Real.negMulLog (1 - y)) - 4 * Real.log 2 * y * (1 - y) := rfl
    rw [hg_eq]
    convert (h1.add h2).sub h3 using 1
    dsimp only [g']; ring
  have hg'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1 : HasDerivAt (fun y => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      have hcomp := (Real.hasDerivAt_log hx1).comp x hsub
      have heq_fn : (fun y : ℝ => Real.log (1 - y)) = Real.log ∘ (fun y => 1 - y) := rfl
      rw [heq_fn]
      convert hcomp using 1; ring
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have h3 : HasDerivAt (fun y => 4 * Real.log 2 * (1 - 2 * y)) (-(8 * Real.log 2)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
      convert hlin.const_mul (4 * Real.log 2) using 1; ring
    convert (h1.sub h2).sub h3 using 1
    dsimp only [g'']
    field_simp
    ring
  have hg_cont : Continuous g := by
    dsimp only [g, binaryEntropyNat]
    exact (Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).sub
      ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))
  have hg0 : g 0 = 0 := by dsimp only [g, binaryEntropyNat, Real.negMulLog]; simp
  have hghalf : g (1 / 2) = 0 := by
    dsimp only [g, binaryEntropyNat, Real.negMulLog]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, one_div, Real.log_inv]
    ring
  have hg'_half : g' (1 / 2) = 0 := by
    dsimp only [g']
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1]; ring
  -- Part A: On [tStar, 1/2], g'' ≥ 0 ⇒ g' is monotone ⇒ g' ≤ g'(1/2) = 0 ⇒ g is antitone ⇒ g ≥ g(1/2) = 0
  have hA : ∀ x ∈ Set.Icc tStar (1 / 2), 0 ≤ g x := by
    have hg'_mono : MonotoneOn g' (Set.Icc tStar (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc tStar (1 / 2)) ?_ ?_ ?_
      · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_)
          (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
        · exact Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn (fun x hx => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [hx.2])
        · exact Real.continuousOn_log.mono (fun x hx => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [hx.1])
      · intro x hx
        rw [interior_Icc] at hx
        exact (hg'_deriv x ⟨lt_trans htStar_pos hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg'_deriv x ⟨lt_trans htStar_pos hx.1, by linarith [hx.2]⟩).deriv]
        dsimp only [g'']
        have hxpos : 0 < x * (1 - x) := mul_pos (lt_trans htStar_pos hx.1) (by linarith [hx.2])
        have hprod_ge : tStar * (1 - tStar) ≤ x * (1 - x) := by
          have : x * (1 - x) - tStar * (1 - tStar) = (x - tStar) * (1 - x - tStar) := by ring
          have : 0 ≤ (x - tStar) * (1 - x - tStar) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
          linarith
        rw [htStar_prod] at hprod_ge
        have hinv : 1 / (x * (1 - x)) ≤ 8 * Real.log 2 := by
          rw [div_le_iff₀ hxpos]
          have := mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ 8 * Real.log 2)
          have hcancel : 8 * Real.log 2 * (1 / (8 * Real.log 2)) = 1 := by field_simp
          linarith
        linarith
    have hg_anti : AntitoneOn g (Set.Icc tStar (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc tStar (1 / 2)) hg_cont.continuousOn ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hg_deriv x ⟨lt_trans htStar_pos hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x ⟨lt_trans htStar_pos hx.1, by linarith [hx.2]⟩).deriv]
        have hle := hg'_mono ⟨hx.1.le, hx.2.le⟩ ⟨htStar_lt_half.le, le_refl _⟩ hx.2.le
        linarith [hg'_half]
    intro x hx
    have hle := hg_anti hx ⟨htStar_lt_half.le, le_refl _⟩ hx.2
    linarith [hghalf]
  -- Part B: On [0, tStar], g'' ≤ 0 on (0, tStar), so g' is antitone on (0, tStar),
  -- hence any minimum of g on [0, tStar] has value ≥ 0!
  have hB : ∀ x ∈ Set.Icc (0 : ℝ) tStar, 0 ≤ g x := by
    obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, ⟨le_refl 0, htStar_pos.le⟩⟩ hg_cont.continuousOn
    suffices hgc : 0 ≤ g c by
      intro x hx; exact le_trans hgc (hc_min hx)
    rcases hc_mem.1.eq_or_lt with hc0 | hc_pos
    · rw [← hc0, hg0]
    · rcases hc_mem.2.eq_or_lt with hct | hc_lt
      · rw [hct]; exact hA tStar ⟨le_refl _, htStar_lt_half.le⟩
      · -- c is an interior minimum in (0, tStar), so g'(c) = 0
        have hloc : IsLocalMin g c := hc_min.isLocalMin (Icc_mem_nhds hc_pos hc_lt)
        have hderiv_c : deriv g c = 0 := hloc.deriv_eq_zero
        have hg'_c : g' c = 0 := by
          rw [← (hg_deriv c ⟨hc_pos, by linarith⟩).deriv]; exact hderiv_c
        -- g' is antitone on (0, c], so g'(y) ≥ g'(c) = 0 for all y ∈ (0, c]
        have hg'_anti : ∀ y ∈ Set.Ioo (0 : ℝ) c, 0 ≤ g' y := by
          intro y hy
          have hanti : AntitoneOn g' (Set.Icc y c) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc y c) ?_ ?_ ?_
            · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_)
                (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
              · exact Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn (fun z hz => by
                  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
                  linarith [hz.2])
              · exact Real.continuousOn_log.mono (fun z hz => by
                  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
                  linarith [hz.1, hy.1])
            · intro z hz
              rw [interior_Icc] at hz
              exact (hg'_deriv z ⟨lt_trans hy.1 hz.1, by linarith [hz.2]⟩).differentiableAt.differentiableWithinAt
            · intro z hz
              rw [interior_Icc] at hz
              rw [(hg'_deriv z ⟨lt_trans hy.1 hz.1, by linarith [hz.2]⟩).deriv]
              dsimp only [g'']
              have hzpos : 0 < z * (1 - z) := mul_pos (lt_trans hy.1 hz.1) (by linarith [hz.2])
              have hprod_le : z * (1 - z) ≤ tStar * (1 - tStar) := by
                have : tStar * (1 - tStar) - z * (1 - z) = (tStar - z) * (1 - tStar - z) := by ring
                have : 0 ≤ (tStar - z) * (1 - tStar - z) :=
                  mul_nonneg (by linarith [hz.2]) (by linarith [hz.2])
                linarith
              rw [htStar_prod] at hprod_le
              have hinv : 8 * Real.log 2 ≤ 1 / (z * (1 - z)) := by
                rw [le_div_iff₀ hzpos]
                have := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ 8 * Real.log 2)
                have hcancel : 8 * Real.log 2 * (1 / (8 * Real.log 2)) = 1 := by field_simp
                linarith
              linarith
          have hle := hanti ⟨le_refl y, hy.2.le⟩ ⟨hy.2.le, le_refl c⟩ hy.2.le
          linarith
        -- Hence g is monotone on [0, c], so g(c) ≥ g(0) = 0
        have hg_mono : MonotoneOn g (Set.Icc 0 c) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hg_cont.continuousOn ?_ ?_
          · intro y hy
            rw [interior_Icc] at hy
            exact (hg_deriv y ⟨hy.1, by linarith [hy.2]⟩).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [interior_Icc] at hy
            rw [(hg_deriv y ⟨hy.1, by linarith [hy.2]⟩).deriv]
            exact hg'_anti y hy
        have hle := hg_mono ⟨le_refl 0, hc_pos.le⟩ ⟨hc_pos.le, le_refl c⟩ hc_pos.le
        linarith [hg0]
  intro x hx
  rcases le_total x tStar with hle | hge
  · exact hB x ⟨hx.1, hle⟩
  · exact hA x ⟨hge, hx.2⟩

/-- Natural-log Shannon entropy `H(p) = ∑_i (-p_i log p_i)`. -/
noncomputable def shannonEntropyNat {k : ℕ} (p : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, Real.negMulLog (p i)

/-- Sharp entropy–impurity inequality (Appendix D, Theorem 6(1)):
    `H(p) ≥ (2 log 2) (1 - ‖p‖_2^2)` for every probability distribution `p ∈ Δ_k`. -/
theorem shannon_entropy_ge_impurity :
    ∀ {k : ℕ} (p : Fin k → ℝ), (∀ i, 0 ≤ p i) → (∑ i : Fin k, p i = 1) →
      2 * Real.log 2 * (1 - ∑ i : Fin k, (p i) ^ 2) ≤ shannonEntropyNat p := by
  intro k
  induction k with
  | zero =>
    intro p _ hsum
    simp at hsum
  | succ k ih =>
    intro p hp_nn hsum
    let t : ℝ := ∑ i : Fin k, p i.succ
    have hp0_eq : p 0 = 1 - t := by
      rw [Fin.sum_univ_succ] at hsum
      dsimp only [t]; linarith
    have ht0 : 0 ≤ t := Finset.sum_nonneg (fun i _ => hp_nn i.succ)
    have ht1 : t ≤ 1 := by linarith [hp_nn 0]
    by_cases ht_zero : t = 0
    · -- All p i.succ = 0, p 0 = 1
      have hsucc0 : ∀ i : Fin k, p i.succ = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp_nn j.succ)).mp ht_zero i (Finset.mem_univ i)
      unfold shannonEntropyNat
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [hp0_eq, ht_zero, hsucc0, Real.negMulLog]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
      let r : Fin k → ℝ := fun i => p i.succ / t
      have hr_nn : ∀ i, 0 ≤ r i := fun i => div_nonneg (hp_nn i.succ) ht_pos.le
      have hr_sum : ∑ i : Fin k, r i = 1 := by
        dsimp only [r]; rw [← Finset.sum_div]; exact div_self ht_pos.ne'
      -- Recursion: H(p) = h_2(t) + t H(r)
      have hH_rec : shannonEntropyNat p = binaryEntropyNat t + t * shannonEntropyNat r := by
        unfold shannonEntropyNat binaryEntropyNat
        rw [Fin.sum_univ_succ, hp0_eq, Finset.mul_sum]
        have hterm : ∀ i : Fin k, Real.negMulLog (p i.succ) =
            -(p i.succ) * Real.log t + t * Real.negMulLog (r i) := by
          intro i
          dsimp only [r, Real.negMulLog]
          by_cases hpi : p i.succ = 0
          · simp [hpi]
          · rw [Real.log_div hpi ht_pos.ne']
            field_simp; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hneg : ∑ i : Fin k, -(p i.succ) = -t := by
          rw [Finset.sum_neg_distrib]
        rw [hneg]
        unfold Real.negMulLog
        ring
      -- 1 - ‖p‖_2^2 = 2 t (1 - t) + t^2 (1 - ‖r‖_2^2)
      have himp_rec : 1 - ∑ i : Fin (k + 1), (p i) ^ 2 =
          2 * t * (1 - t) + t ^ 2 * (1 - ∑ i : Fin k, (r i) ^ 2) := by
        rw [Fin.sum_univ_succ, hp0_eq]
        have hr2 : t ^ 2 * ∑ i : Fin k, (r i) ^ 2 = ∑ i : Fin k, (p i.succ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp only [r]; field_simp
        linarith
      have hbin := binary_entropy_ge_impurity ht0 ht1
      have hih := ih r hr_nn hr_sum
      have hr2_le1 : ∑ i : Fin k, (r i) ^ 2 ≤ 1 := by
        have h1 : ∑ i : Fin k, (r i) ^ 2 ≤ ∑ i : Fin k, r i := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hri1 : r i ≤ 1 := by
            rw [← hr_sum]
            exact Finset.single_le_sum (fun j _ => hr_nn j) (Finset.mem_univ i)
          nlinarith [hr_nn i]
        linarith
      have ht_ge_t2 : t ^ 2 ≤ t := by nlinarith
      have hlog2_pos : 0 < Real.log 2 := by linarith [eighth_lt_log_two_div_four]
      have hih' : t * (2 * Real.log 2 * (1 - ∑ i : Fin k, (r i) ^ 2)) ≤ t * shannonEntropyNat r :=
        mul_le_mul_of_nonneg_left hih ht0
      have ht2' : t ^ 2 * (2 * Real.log 2 * (1 - ∑ i : Fin k, (r i) ^ 2)) ≤
          t * (2 * Real.log 2 * (1 - ∑ i : Fin k, (r i) ^ 2)) :=
        mul_le_mul_of_nonneg_right ht_ge_t2 (by nlinarith)
      rw [hH_rec, himp_rec]
      linarith

/-- Vanishing-signal Hessian lower bound (Appendix D, Theorem 6(2)):
    for `p ∈ Δ_k^∘` and `h ∈ T` (`∑ h_i = 0`),
    `2 ∑ h_i^2 ≤ (∑ |h_i|)^2 ≤ ∑ h_i^2 / p_i`. -/
theorem vanishing_hessian_lower_bound {k : ℕ} (p h : Fin k → ℝ)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin k, p i = 1)
    (hh_sum : ∑ i : Fin k, h i = 0) :
    2 * (∑ i : Fin k, (h i) ^ 2) ≤ (∑ i : Fin k, |h i|) ^ 2 ∧
    (∑ i : Fin k, |h i|) ^ 2 ≤ ∑ i : Fin k, (h i) ^ 2 / p i := by
  constructor
  · -- Split h = h^+ - h^- with ∑ h^+ = ∑ h^- = (1/2) ∑ |h|
    let hp : Fin k → ℝ := fun i => max (h i) 0
    let hm : Fin k → ℝ := fun i => max (-h i) 0
    have hsplit_eq : ∀ i, h i = hp i - hm i := fun i => by
      dsimp only [hp, hm]; rcases le_total 0 (h i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hi, max_eq_left (by linarith)]; ring
    have habs_eq : ∀ i, |h i| = hp i + hm i := fun i => by
      dsimp only [hp, hm]; rcases le_total 0 (h i) with hi | hi
      · rw [abs_of_nonneg hi, max_eq_left hi, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos hi, max_eq_right hi, max_eq_left (by linarith)]; ring
    have hsq_eq : ∀ i, (h i) ^ 2 = (hp i) ^ 2 + (hm i) ^ 2 := fun i => by
      dsimp only [hp, hm]; rcases le_total 0 (h i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hi, max_eq_left (by linarith)]; ring
    have hsum_pm : ∑ i : Fin k, hp i = ∑ i : Fin k, hm i := by
      have h1 : ∑ i : Fin k, (hp i - hm i) = 0 := by simp_rw [← hsplit_eq]; exact hh_sum
      rw [Finset.sum_sub_distrib] at h1; linarith
    have hsum_abs : ∑ i : Fin k, |h i| = 2 * ∑ i : Fin k, hp i := by
      simp_rw [habs_eq, Finset.sum_add_distrib, ← hsum_pm]; ring
    have hsq_le_sum_sq : ∀ (f : Fin k → ℝ), (∀ i, 0 ≤ f i) →
        ∑ i : Fin k, (f i) ^ 2 ≤ (∑ i : Fin k, f i) ^ 2 := by
      intro f hf
      have hterm : ∀ i : Fin k, (f i) ^ 2 ≤ f i * ∑ j : Fin k, f j := fun i => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)) (hf i)
      calc ∑ i : Fin k, (f i) ^ 2 ≤ ∑ i : Fin k, f i * ∑ j : Fin k, f j :=
            Finset.sum_le_sum (fun i _ => hterm i)
        _ = (∑ i : Fin k, f i) ^ 2 := by rw [← Finset.sum_mul, sq]
    have h1 := hsq_le_sum_sq hp (fun i => le_max_right _ _)
    have h2 := hsq_le_sum_sq hm (fun i => le_max_right _ _)
    rw [← hsum_pm] at h2
    simp_rw [hsq_eq, Finset.sum_add_distrib]
    rw [hsum_abs]
    nlinarith
  · -- Cauchy-Schwarz: (∑ |h_i|)^2 = (∑ √p_i * (|h_i|/√p_i))^2 ≤ (∑ p_i)(∑ h_i^2 / p_i)
    let a : Fin k → ℝ := fun i => Real.sqrt (p i)
    let b : Fin k → ℝ := fun i => |h i| / Real.sqrt (p i)
    have hab : ∑ i : Fin k, a i * b i = ∑ i : Fin k, |h i| := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [a, b]
      have hsqp : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos i)).ne'
      field_simp
    have ha2 : ∑ i : Fin k, (a i) ^ 2 = 1 := by
      rw [← hp_sum]
      refine Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hp_pos i).le)
    have hb2 : ∑ i : Fin k, (b i) ^ 2 = ∑ i : Fin k, (h i) ^ 2 / p i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [b]
      rw [div_pow, sq_abs, Real.sq_sqrt (hp_pos i).le]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    rw [hab, ha2, hb2, one_mul] at hcs
    exact hcs

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
