import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.EntropyBounds

/-!
# Paired Fano Inequalities and Near-Equality Squeezing (Lemma 2, `lem:squeeze`)

Proves:
- Symmetric Wyner coupling `wynerJoint r` and its `k`-fold product `wynerPow k r`.
- Taylor lower bounds on `H(r)`, `K(r)`, and `(1 - w) H(r) + w K(r)` on `(0, 1/4]`.
- Purely algebraic squeezing lemma `algebraic_squeeze_of_paired_bounds` (reused in Theorem 3(1)).
- Exact KL identity `D₂(P_{Y^n} ‖ ν^n) / n = 3/2 + s̄/2 - H(Y^n)/n`.
- **Lemma 2 (`lem:squeeze`)**: `paired_fano_squeeze`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverMac

namespace InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac

/-! ### 0. Shared `ProbDist` Marginal Helpers -/

lemma probDist_map_fst {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.map Prod.fst = P.fst := by
  classical
  unfold ProbDist.map ProbDist.fst
  congr; funext a
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne; refine Finset.sum_eq_zero fun b _ => by simp [hne]
  · intro hc; exact absurd (Finset.mem_univ _) hc

lemma probDist_map_snd {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.map Prod.snd = P.snd := by
  classical
  unfold ProbDist.map ProbDist.snd
  congr; funext b
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hne; refine Finset.sum_eq_zero fun a _ => by simp [hne]
  · intro hc; exact absurd (Finset.mem_univ _) hc

lemma sum_equiv_symm {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) :
    ∑ a : α, f a = ∑ b : β, f (e.symm b) :=
  Fintype.sum_equiv e f (fun b => f (e.symm b)) (fun a => by simp)

lemma probDist_prod_map_prod {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist α) (Q : ProbDist β) (f : α → γ) (g : β → δ) :
    (P.prod Q).map (Prod.map f g) = (P.map f).prod (Q.map g) := by
  classical
  unfold ProbDist.map ProbDist.prod
  congr; funext ⟨c, d⟩; dsimp only [Prod.map]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : f a = c <;> by_cases h2 : g b = d <;> simp [h1, h2]

/-! ### 1. Taylor Lower Bounds on `H(r)`, `K(r)`, and the Convex Combination -/

lemma H_dsbs_lower {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    2 - (L_const / 2) * r ^ 2 - (L_const / 9) * r ^ 4 ≤ H_dsbs r := by
  unfold H_dsbs
  have hb := bEnt_ge_quartic_tail (le_of_lt hr0) (by linarith)
  have hden : (3 / 4 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
  have hdiv : L_const / (12 * (1 - r ^ 2)) ≤ L_const / 9 := by
    have h1 : 9 ≤ 12 * (1 - r ^ 2) := by linarith
    exact div_le_div_of_nonneg_left (le_of_lt L_const_pos) (by norm_num) h1
  have hr4 : 0 ≤ r ^ 4 := by positivity
  nlinarith

lemma K_dsbs_lower {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    2 - L_const * r - (L_const / 6) * r ^ 2 - (2 * L_const / 15) * r ^ 3 ≤ K_dsbs r := by
  unfold K_dsbs
  have hsq0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hsq1 : Real.sqrt r < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hb := bEnt_ge_sextic_tail hsq0 hsq1
  have hsq2 : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt (le_of_lt hr0)
  have hsq4 : (Real.sqrt r) ^ 4 = r ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsq6 : (Real.sqrt r) ^ 6 = r ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hsq2]
  rw [hsq2, hsq4, hsq6] at hb
  have h1r : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  have hdiv : L_const / (30 * (1 - r)) ≤ L_const / 15 := by
    have h1 : 15 ≤ 30 * (1 - r) := by linarith
    exact div_le_div_of_nonneg_left (le_of_lt L_const_pos) (by norm_num) h1
  have hr3 : 0 ≤ r ^ 3 := by positivity
  nlinarith

lemma mixed_HK_lower {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    2 - r / 2 - A_mix * r ^ 2 - (1 / 10) * r ^ 3 ≤ (1 - w_mix) * H_dsbs r + w_mix * K_dsbs r := by
  have hH := H_dsbs_lower hr0 hr1
  have hK := K_dsbs_lower hr0 hr1
  have hw0 : 0 ≤ w_mix := by linarith [w_mix_bounds.1]
  have hw1 : 0 ≤ 1 - w_mix := by linarith [w_mix_bounds.2]
  have hcomb : (1 - w_mix) * (2 - (L_const / 2) * r ^ 2 - (L_const / 9) * r ^ 4) +
      w_mix * (2 - L_const * r - (L_const / 6) * r ^ 2 - (2 * L_const / 15) * r ^ 3) =
      2 - (w_mix * L_const) * r - ((1 - w_mix) * (L_const / 2) + w_mix * (L_const / 6)) * r ^ 2 -
      ((1 - w_mix) * (L_const / 9) * r + w_mix * (2 * L_const / 15)) * r ^ 3 := by ring
  have hwL : w_mix * L_const = 1 / 2 := by
    unfold w_mix L_const
    have h : Real.log 2 ≠ 0 := ne_of_gt log2_pos
    field_simp [h]
  rw [hwL, ← A_mix_eq_combo] at hcomb
  have hrem : (1 - w_mix) * (L_const / 9) * r + w_mix * (2 * L_const / 15) ≤ 1 / 10 := by
    have h1 : (1 - w_mix) * (L_const / 9) * r ≤ (1 - 0.346573) * (1.442696 / 9) * (1 / 4) := by
      have h1a : 1 - w_mix ≤ 1 - 0.346573 := by linarith [w_mix_bounds.1]
      have h1b : L_const / 9 ≤ 1.442696 / 9 := by linarith [L_const_bounds.2]
      have h1c : (1 - w_mix) * (L_const / 9) ≤ (1 - 0.346573) * (1.442696 / 9) :=
        mul_le_mul h1a h1b (by linarith [L_const_pos]) (by norm_num)
      exact mul_le_mul h1c hr1 (le_of_lt hr0) (by norm_num)
    have h2 : w_mix * (2 * L_const / 15) = 1 / 15 := by
      have : w_mix * (2 * L_const / 15) = (w_mix * L_const) * (2 / 15) := by ring
      rw [this, hwL]; norm_num
    linarith
  have hr3 : 0 ≤ r ^ 3 := by positivity
  nlinarith

/-! ### 2. Purely Algebraic Squeezing Lemma (Reused in Lemma 2 and Theorem 3(1)) -/

set_option maxHeartbeats 800000 in
theorem algebraic_squeeze_of_paired_bounds {r x sbar s2bar eps : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 20)
    (hx_lo : x0 r - r ^ 3 ≤ x) (heps0 : 0 ≤ eps) (heps : eps ≤ r ^ 3)
    (hs2_nn : 0 ≤ s2bar)
    (h1 : x * H_dsbs r ≤ 3 / 2 + sbar / 2 - (L_const / 2) * s2bar + eps)
    (h2 : x * K_dsbs r ≤ 3 / 2 + (1 / 2 - L_const) * sbar - (L_const / 6) * s2bar + eps) :
    x ≤ xCap_const ∧
    (x - x0 r) * (2 - r / 2) + A_mix * s2bar ≤ A_mix * x * r ^ 2 + (1 + x / 10) * r ^ 3 ∧
    |x - x0 r| ≤ K_x_const * r ^ 2 ∧
    s2bar ≤ K_s2_0_const * r ^ 2 ∧
    |sbar - x * r| ≤ K_s_const * r ^ 2 ∧
    sbar - x * r ≤ K_s_hi_const * r ^ 2 := by
  have hr4 : r ≤ 1 / 4 := by linarith
  have hw0 : 0 ≤ w_mix := by linarith [w_mix_bounds.1]
  have hw1 : 0 ≤ 1 - w_mix := by linarith [w_mix_bounds.2]
  have hwL : w_mix * L_const = 1 / 2 := by
    unfold w_mix L_const
    have h : Real.log 2 ≠ 0 := ne_of_gt log2_pos
    field_simp [h]
  -- Mixed inequality (21):
  have hmix : x * ((1 - w_mix) * H_dsbs r + w_mix * K_dsbs r) ≤ 3 / 2 - A_mix * s2bar + eps := by
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 hw1) (mul_le_mul_of_nonneg_left h2 hw0)
    have hlhs : (1 - w_mix) * (x * H_dsbs r) + w_mix * (x * K_dsbs r) =
        x * ((1 - w_mix) * H_dsbs r + w_mix * K_dsbs r) := by ring
    have hrhs : (1 - w_mix) * (3 / 2 + sbar / 2 - (L_const / 2) * s2bar + eps) +
        w_mix * (3 / 2 + (1 / 2 - L_const) * sbar - (L_const / 6) * s2bar + eps) =
        3 / 2 + (1 / 2 - w_mix * L_const) * sbar -
        ((1 - w_mix) * (L_const / 2) + w_mix * (L_const / 6)) * s2bar + eps := by ring
    rw [hlhs, hrhs, hwL, ← A_mix_eq_combo] at hcomb
    linarith
  have hx_pos : 0 < x := by
    have hx0_ge : 3 / 4 ≤ x0 r := (x0_bounds_small (le_of_lt hr0) (by linarith)).1
    have hr3_le : r ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hr0) hr1 3
    linarith
  have hmix_lo := mixed_HK_lower hr0 hr4
  -- Uniform bound `x ≤ 4/5`:
  have hden_lo : (1.9736 : ℝ) ≤ 2 - r / 2 - A_mix * r ^ 2 - (1 / 10) * r ^ 3 := by
    have hr2 : r ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith
    have hr3 : r ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hr0) hr1 3
    nlinarith [A_mix_bounds.2, A_mix_pos]
  have hx_cap : x ≤ xCap_const := by
    unfold xCap_const
    have h1' : x * (2 - r / 2 - A_mix * r ^ 2 - (1 / 10) * r ^ 3) ≤ 3 / 2 + eps := by
      have hA : 0 ≤ A_mix * s2bar := mul_nonneg (le_of_lt A_mix_pos) hs2_nn
      nlinarith
    have hr3 : r ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hr0) hr1 3
    nlinarith
  -- Excess inequality (26):
  have hexcess : (x - x0 r) * (2 - r / 2) + A_mix * s2bar ≤
      A_mix * x * r ^ 2 + (1 + x / 10) * r ^ 3 := by
    have hx0id : x0 r * (2 - r / 2) = 3 / 2 := x0_identity r (by linarith)
    nlinarith
  -- Bound on `|x - x0 r|` and `s2bar`:
  have hr0_eq : r0_const = 1 / 20 := rfl
  have hmix_rhs : A_mix * x * r ^ 2 + (1 + x / 10) * r ^ 3 ≤ K_mix_const * r ^ 2 := by
    unfold K_mix_const
    have h1a : A_mix * x ≤ A_mix * xCap_const := mul_le_mul_of_nonneg_left hx_cap (le_of_lt A_mix_pos)
    have h1b : (1 + x / 10) * r ≤ (1 + xCap_const / 10) * r0_const := by
      have : 1 + x / 10 ≤ 1 + xCap_const / 10 := by linarith
      exact mul_le_mul this hr1 (le_of_lt hr0) (by unfold xCap_const; norm_num)
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    nlinarith
  have h2mr : 2 - r0_const / 2 ≤ 2 - r / 2 := by rw [hr0_eq]; linarith
  have h2mr_pos : 0 < 2 - r0_const / 2 := by rw [hr0_eq]; norm_num
  have hx_diff_hi : x - x0 r ≤ K_x_const * r ^ 2 := by
    unfold K_x_const
    have hA : 0 ≤ A_mix * s2bar := mul_nonneg (le_of_lt A_mix_pos) hs2_nn
    have hle : (x - x0 r) * (2 - r / 2) ≤ K_mix_const * r ^ 2 := by linarith
    by_cases hsign : 0 ≤ x - x0 r
    · have hle2 : (x - x0 r) * (2 - r0_const / 2) ≤ K_mix_const * r ^ 2 := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h2mr_pos]; linarith
    · have hKmix_nn : 0 ≤ K_mix_const := by
        unfold K_mix_const xCap_const r0_const; nlinarith [A_mix_pos]
      have : 0 ≤ K_mix_const / (2 - r0_const / 2) * r ^ 2 := by positivity
      linarith
  have hx_diff_lo : -(K_x_const * r ^ 2) ≤ x - x0 r := by
    have hr3_le : r ^ 3 ≤ r0_const * r ^ 2 := by rw [hr0_eq]; nlinarith [sq_nonneg r]
    have hKx_ge : r0_const ≤ K_x_const := by
      unfold K_x_const K_mix_const xCap_const r0_const
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 - 1 / 20 / 2)]
      linarith [A_mix_bounds.1]
    nlinarith [sq_nonneg r]
  have hx_abs : |x - x0 r| ≤ K_x_const * r ^ 2 := abs_le.mpr ⟨hx_diff_lo, hx_diff_hi⟩
  have hs2_hi : s2bar ≤ K_s2_0_const * r ^ 2 := by
    unfold K_s2_0_const
    have hterm : -((x - x0 r) * (2 - r / 2)) ≤ 2 * r0_const * r ^ 2 := by
      have h1' : -(x - x0 r) ≤ r ^ 3 := by linarith only [hx_lo]
      have h2' : 0 ≤ 2 - r / 2 := by linarith only [hr1]
      have h3' : 2 - r / 2 ≤ 2 := by linarith only [hr0]
      have h4' : r ^ 3 ≤ r0_const * r ^ 2 := by
        rw [hr0_eq]
        have hpow : r ^ 3 = r * r ^ 2 := by ring
        rw [hpow]
        exact mul_le_mul_of_nonneg_right hr1 (sq_nonneg r)
      have h5' : -(x - x0 r) * (2 - r / 2) ≤ r ^ 3 * 2 := by
        nlinarith only [h1', h2', h3', hr0, pow_nonneg (le_of_lt hr0) 3]
      linarith only [h4', h5']
    have hAs2 : A_mix * s2bar ≤ (K_mix_const + 2 * r0_const) * r ^ 2 := by
      linarith only [hexcess, hmix_rhs, hterm]
    rw [div_mul_eq_mul_div, le_div_iff₀ A_mix_pos]
    linarith only [hAs2]
  -- Bounds on `sbar - x * r`:
  have hid : 2 * x - 3 / 2 - x * r / 2 = (x - x0 r) * (2 - r / 2) := by
    have := x0_identity r (by linarith); linarith
  have hx_shift : -2 * r ^ 3 ≤ (x - x0 r) * (2 - r / 2) := by nlinarith
  have hHlo := H_dsbs_lower hr0 hr4
  have hKlo := K_dsbs_lower hr0 hr4
  have hsbar_lo : -(K_s_lo_const * r ^ 2) ≤ sbar - x * r := by
    have hLs2 : 0 ≤ (L_const / 2) * s2bar := mul_nonneg (by linarith [L_const_pos]) hs2_nn
    have h1' : x * (2 - (L_const / 2) * r ^ 2 - (L_const / 9) * r ^ 4) ≤ 3 / 2 + sbar / 2 + eps := by
      nlinarith
    have h2' : (sbar - x * r) / 2 ≥ (x - x0 r) * (2 - r / 2) -
        x * (L_const / 2 + L_const / 9 * r ^ 2) * r ^ 2 - eps := by linarith
    have h3' : x * (L_const / 2 + L_const / 9 * r ^ 2) ≤
        xCap_const * (L_const / 2 + L_const / 9 * r0_const ^ 2) := by
      have hr2 : r ^ 2 ≤ r0_const ^ 2 := by rw [hr0_eq]; nlinarith
      have hinner : L_const / 2 + L_const / 9 * r ^ 2 ≤ L_const / 2 + L_const / 9 * r0_const ^ 2 := by
        nlinarith [L_const_pos]
      have hnn_in : 0 ≤ L_const / 2 + L_const / 9 * r ^ 2 := by nlinarith [L_const_pos, sq_nonneg r]
      exact mul_le_mul hx_cap hinner hnn_in (by unfold xCap_const; norm_num)
    have hr3_le : r ^ 3 ≤ r0_const * r ^ 2 := by rw [hr0_eq]; nlinarith [sq_nonneg r]
    unfold K_s_lo_const
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    have h4' : x * (L_const / 2 + L_const / 9 * r ^ 2) * r ^ 2 ≤
        xCap_const * (L_const / 2 + L_const / 9 * r0_const ^ 2) * r ^ 2 :=
      mul_le_mul_of_nonneg_right h3' hr2_nn
    linarith only [h2', hx_shift, heps, hr3_le, h4']
  have hsbar_hi : sbar - x * r ≤ K_s_hi_const * r ^ 2 := by
    have hLs2 : 0 ≤ (L_const / 6) * s2bar := mul_nonneg (by linarith only [L_const_pos]) hs2_nn
    have h2' : x * (2 - L_const * r - (L_const / 6) * r ^ 2 - (2 * L_const / 15) * r ^ 3) ≤
        3 / 2 + (1 / 2 - L_const) * sbar + eps := by
      have hKmul := mul_le_mul_of_nonneg_left hKlo (le_of_lt hx_pos)
      linarith only [h2, hKmul, hLs2]
    have h3' : (L_const - 1 / 2) * (sbar - x * r) ≤ -(x - x0 r) * (2 - r / 2) +
        x * (L_const / 6 + 2 * L_const / 15 * r) * r ^ 2 + eps := by
      have htmp : x * (2 - L_const * r - (L_const / 6) * r ^ 2 - (2 * L_const / 15) * r ^ 3) =
          2 * x - L_const * x * r - x * (L_const / 6 + 2 * L_const / 15 * r) * r ^ 2 := by ring
      linarith only [h2', htmp, hid]
    have h4' : x * (L_const / 6 + 2 * L_const / 15 * r) ≤
        xCap_const * (L_const / 6 + 2 * L_const / 15 * r0_const) := by
      have hinner : L_const / 6 + 2 * L_const / 15 * r ≤ L_const / 6 + 2 * L_const / 15 * r0_const := by
        rw [hr0_eq]; nlinarith only [L_const_pos, hr1]
      have hnn_in : 0 ≤ L_const / 6 + 2 * L_const / 15 * r := by nlinarith only [L_const_pos, hr0]
      exact mul_le_mul hx_cap hinner hnn_in (by unfold xCap_const; norm_num)
    have hr3_le : r ^ 3 ≤ r0_const * r ^ 2 := by rw [hr0_eq]; nlinarith only [hr0, hr1, sq_nonneg r]
    have hden : 0 < L_const - 1 / 2 := by linarith only [L_const_bounds.1]
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    have h5' : x * (L_const / 6 + 2 * L_const / 15 * r) * r ^ 2 ≤
        xCap_const * (L_const / 6 + 2 * L_const / 15 * r0_const) * r ^ 2 :=
      mul_le_mul_of_nonneg_right h4' hr2_nn
    unfold K_s_hi_const
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith only [h3', hx_shift, heps, hr3_le, h5']
  have hsbar_abs : |sbar - x * r| ≤ K_s_const * r ^ 2 := by
    rw [abs_le]
    unfold K_s_const
    constructor
    · have : K_s_lo_const ≤ max K_s_lo_const K_s_hi_const := le_max_left _ _
      nlinarith [sq_nonneg r]
    · have : K_s_hi_const ≤ max K_s_lo_const K_s_hi_const := le_max_right _ _
      nlinarith [sq_nonneg r]
  exact ⟨hx_cap, hexcess, hx_abs, hs2_hi, hsbar_abs, hsbar_hi⟩

/-! ### 3. Symmetric Wyner Coupling and `k`-Fold Product -/

/-- Symmetric Wyner coupling `((U, V), T)` for `DSBS((1-r)/2)` (`r ∈ [0, 1]`). -/
noncomputable def wynerJoint (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ProbDist ((Bool × Bool) × Bool) where
  pmf := fun z =>
    (1 / 2) * ((1 + Real.sqrt r * sign z.2 * sign z.1.1) / 2) *
      ((1 + Real.sqrt r * sign z.2 * sign z.1.2) / 2)
  nonneg := fun z => by
    have hsq0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hsq1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr1
    have h1 : 0 ≤ (1 + Real.sqrt r * sign z.2 * sign z.1.1) / 2 := by
      cases z.2 <;> cases z.1.1 <;> simp [sign] <;> linarith
    have h2 : 0 ≤ (1 + Real.sqrt r * sign z.2 * sign z.1.2) / 2 := by
      cases z.2 <;> cases z.1.2 <;> simp [sign] <;> linarith
    positivity
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, sign_true, sign_false]
    ring

lemma wynerJoint_fst {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (wynerJoint r hr0 hr1).fst = dsbs r (by linarith) hr1 := by
  unfold ProbDist.fst wynerJoint dsbs
  congr; funext ⟨u, v⟩; dsimp only
  rw [Fintype.sum_bool]
  simp only [sign_true, sign_false]
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
  have hcalc :
      1 / 2 * ((1 + Real.sqrt r * 1 * sign u) / 2) * ((1 + Real.sqrt r * 1 * sign v) / 2) +
      1 / 2 * ((1 + Real.sqrt r * -1 * sign u) / 2) * ((1 + Real.sqrt r * -1 * sign v) / 2) =
      (1 + Real.sqrt r ^ 2 * sign u * sign v) / 4 := by ring
  rw [hcalc, hsq]

lemma wynerJoint_snd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (wynerJoint r hr0 hr1).snd = ProbDist.uniform := by
  unfold ProbDist.snd wynerJoint ProbDist.uniform
  congr; funext t; dsimp only
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sign_true, sign_false, Fintype.card_bool, Nat.cast_ofNat]
  cases t <;> simp [sign] <;> ring

lemma condEntropy_wynerJoint {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    condEntropy (wynerJoint r hr0 hr1) = K_dsbs r := by
  rw [condEntropy_eq_sum_cond]
  have hsnd := wynerJoint_snd (r := r) hr0 hr1
  have hpmf_t : ∀ t : Bool, (wynerJoint r hr0 hr1).snd.pmf t = 1 / 2 := fun t => by
    have := congr_fun (congr_arg ProbDist.pmf hsnd) t
    simpa [ProbDist.uniform] using this
  have hpos : ∀ t : Bool, 0 < (wynerJoint r hr0 hr1).snd.pmf t := fun t => by
    rw [hpmf_t t]; norm_num
  have hcond_eq : ∀ t : Bool,
      shannonEntropy
        ⟨fun a => (wynerJoint r hr0 hr1).pmf (a, t) / (wynerJoint r hr0 hr1).snd.pmf t,
         fun a => div_nonneg ((wynerJoint r hr0 hr1).nonneg (a, t)) (le_of_lt (hpos t)),
         by rw [← Finset.sum_div]; exact div_self (ne_of_gt (hpos t))⟩ = K_dsbs r := by
    intro t
    have hsq0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hsq1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr1
    let Q : ProbDist Bool := ProbDist.bernoulli ((1 + Real.sqrt r * sign t) / 2)
      (by cases t <;> simp [sign] <;> linarith) (by cases t <;> simp [sign] <;> linarith)
    have heq : (⟨fun a => (wynerJoint r hr0 hr1).pmf (a, t) / (wynerJoint r hr0 hr1).snd.pmf t,
        fun a => div_nonneg ((wynerJoint r hr0 hr1).nonneg (a, t)) (le_of_lt (hpos t)),
        by rw [← Finset.sum_div]; exact div_self (ne_of_gt (hpos t))⟩ : ProbDist (Bool × Bool)) =
        Q.prod Q := by
      congr; funext ⟨u, v⟩; rw [hpmf_t t]
      dsimp only [wynerJoint, ProbDist.prod, Q, ProbDist.bernoulli]
      cases u <;> cases v <;> simp [sign] <;> ring
    rw [heq, shannonEntropy_prod]
    have hQ : shannonEntropy Q = bEnt (Real.sqrt r) := by
      have hsym : ∀ p : ℝ, binaryEntropy (1 - p) = binaryEntropy p := fun p => by
        unfold binaryEntropy; rw [sub_sub_cancel, add_comm]
      have hQ_be : shannonEntropy Q = binaryEntropy ((1 + Real.sqrt r * sign t) / 2) := by
        unfold shannonEntropy Q ProbDist.bernoulli binaryEntropy
        rw [Fintype.sum_bool]
        simp
      rw [hQ_be]; unfold bEnt
      cases t
      · simp [sign]; rfl
      · simp [sign]; rw [← hsym]; congr 1; ring
    rw [hQ]; unfold K_dsbs; ring
  rw [Fintype.sum_bool]
  simp only [hpos, ↓reduceDIte, hcond_eq]
  rw [hpmf_t true, hpmf_t false]
  ring

/-! ### 4. Product Distribution Entropy & KL Divergence Identities -/

/-- `H(iidDist P n) = n * H(P)`. -/
lemma shannonEntropy_iidDist {α : Type*} [Fintype α] (P : ProbDist α) :
    ∀ n : ℕ, shannonEntropy (iidDist P n) = (n : ℝ) * shannonEntropy P
  | 0 => by
    unfold shannonEntropy iidDist negPLogP log2
    have huniq : ∀ x : Fin 0 → α, x = Fin.elim0 := fun x => funext fun i => i.elim0
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro x _ hx; exact absurd (huniq x) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1 => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, y⟩ => by ext <;> simp }
    have hmap : (iidDist P (n + 1)).map e = P.prod (iidDist P n) := by
      classical
      unfold ProbDist.map ProbDist.prod iidDist
      congr; funext ⟨a, y⟩; dsimp only
      rw [Finset.sum_eq_single (e.symm (a, y))]
      · simp [e, Fin.prod_univ_succ]
      · intro x _ hne
        have : e x ≠ (a, y) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← shannonEntropy_map_equiv e (iidDist P (n + 1)), hmap, shannonEntropy_prod,
      shannonEntropy_iidDist P n, Nat.cast_add, Nat.cast_one]
    ring

/-- Subadditivity of Shannon entropy for tuples: `H(X^n) ≤ ∑ i, H(X_i)`. -/
lemma shannonEntropy_tuple_le_sum {α : Type*} [Fintype α] :
    ∀ (n : ℕ) (P : ProbDist (Fin n → α)),
      shannonEntropy P ≤ ∑ i : Fin n, shannonEntropy (P.map (fun x => x i))
  | 0, P => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have huniq : ∀ x : Fin 0 → α, x = Fin.elim0 := fun x => funext fun i => i.elim0
    have h1 : P.pmf Fin.elim0 = 1 := by
      have hsum := P.sum_one
      rw [Finset.sum_eq_single Fin.elim0] at hsum
      · exact hsum
      · intro x _ hx; exact absurd (huniq x) hx
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold shannonEntropy negPLogP log2
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [h1]
    · intro x _ hx; exact absurd (huniq x) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1, P => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, y⟩ => by ext <;> simp }
    have h1 : shannonEntropy P = shannonEntropy (P.map e) := (shannonEntropy_map_equiv e P).symm
    have h2 : shannonEntropy (P.map e) ≤
        shannonEntropy (P.map e).fst + shannonEntropy (P.map e).snd :=
      shannonEntropy_subadd (P.map e)
    have hfst : (P.map e).fst = P.map (fun x => x 0) := by
      rw [← probDist_map_fst, map_comp_eq]; rfl
    have hsnd : (P.map e).snd = P.map (fun x (i : Fin n) => x i.succ) := by
      rw [← probDist_map_snd, map_comp_eq]; rfl
    have hih := shannonEntropy_tuple_le_sum n (P.map (fun x (i : Fin n) => x i.succ))
    have hcomp : ∀ i : Fin n,
        ((P.map (fun x (j : Fin n) => x j.succ)).map (fun y => y i)) = P.map (fun x => x i.succ) := by
      intro i; rw [map_comp_eq]; rfl
    simp_rw [hcomp] at hih
    rw [Fin.sum_univ_succ]
    rw [hfst, hsnd] at h2
    linarith

/-- Exact KL divergence identity against `ν^n`:
    `D₂(P_{Y^n} ‖ ν^n) = (3/2) n + (1/2) ∑_i s_i - H(Y^n)`. -/
lemma klDivergence_nuPow_eq {n : ℕ} (P_Yn : ProbDist (Fin n → Fin 3)) :
    klDivergence P_Yn (iidDist nu n) =
      (3 / 2 : ℝ) * n +
      (1 / 2 : ℝ) * ∑ i : Fin n, expect (P_Yn.map (fun y => y i)) (fun y => (yVal y) ^ 2 - 1) -
      shannonEntropy P_Yn := by
  have hnu_pos : ∀ y : Fin n → Fin 3, 0 < (iidDist nu n).pmf y := fun y => by
    unfold iidDist; dsimp only; exact Finset.prod_pos fun i _ => nu_pos (y i)
  have hlog_nu : ∀ y : Fin 3, -log2 (nu.pmf y) = 3 / 2 + ((yVal y) ^ 2 - 1) / 2 := by
    intro y
    have hlog2_2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases y <;> simp only [nu, yVal, log2]
    · rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, neg_sq, hsq2]
      field_simp [hlog2_2]; ring
    · rw [one_div, Real.log_inv]
      field_simp [hlog2_2]; ring
    · rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, hsq2]
      field_simp [hlog2_2]; ring
  have hkl : klDivergence P_Yn (iidDist nu n) =
      (∑ y : Fin n → Fin 3, P_Yn.pmf y * (-log2 ((iidDist nu n).pmf y))) - shannonEntropy P_Yn := by
    unfold klDivergence shannonEntropy negPLogP
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hp : P_Yn.pmf y ≤ 0
    · have hp0 : P_Yn.pmf y = 0 := le_antisymm hp (P_Yn.nonneg y)
      simp [hp, hp0]
    · have hpos : 0 < P_Yn.pmf y := lt_of_not_ge hp
      simp only [hp, ↓reduceIte]
      rw [log2_div_pos hpos (hnu_pos y)]
      ring
  rw [hkl]
  congr 1
  have hlog_prod : ∀ y : Fin n → Fin 3,
      -log2 ((iidDist nu n).pmf y) = ∑ i : Fin n, (3 / 2 + ((yVal (y i)) ^ 2 - 1) / 2) := by
    intro y
    unfold iidDist log2
    dsimp only
    rw [Real.log_prod (fun i _ => ne_of_gt (nu_pos (y i))), Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [log2] using hlog_nu (y i)
  simp_rw [hlog_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsplit : ∀ i : Fin n,
      ∑ y : Fin n → Fin 3, P_Yn.pmf y * (3 / 2 + ((yVal (y i)) ^ 2 - 1) / 2) =
      3 / 2 + (1 / 2) * expect (P_Yn.map (fun y => y i)) (fun y => (yVal y) ^ 2 - 1) := by
    intro i
    rw [expect_map]
    unfold expect
    have h1 : ∀ y : Fin n → Fin 3,
        P_Yn.pmf y * (3 / 2 + ((yVal (y i)) ^ 2 - 1) / 2) =
        P_Yn.pmf y * (3 / 2) + (1 / 2) * (P_Yn.pmf y * ((yVal (y i)) ^ 2 - 1)) := fun y => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, P_Yn.sum_one, one_mul]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-! ### 5. Lemma 2 (`lem:squeeze`): Paired Fano Inequalities and Near-Equality Squeezing -/

/-- For a `(k, n)` code `(f, g, ψ)` on `DSBS((1-r)/2)` over `W_BAC`, define the induced
    output block distribution `Y^n`, slot correlations `s_i`, averages `s̄`, `s²̄`, and Fano slack `ε`. -/
noncomputable def codeOutputMap {k n : ℕ}
    (enc₁ : (Fin k → Bool) → Fin n → Bool) (enc₂ : (Fin k → Bool) → Fin n → Bool)
    (uv : Fin k → Bool × Bool) : Fin n → Fin 3 :=
  fun i => addFin3 (enc₁ (fun j => (uv j).1) i) (enc₂ (fun j => (uv j).2) i)

lemma jsccError_bac_eq {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ : (Fin k → Bool) → Fin n → Bool) (enc₂ : (Fin k → Bool) → Fin n → Bool)
    (dec : (Fin n → Fin 3) → (Fin k → Bool) × (Fin k → Bool)) :
    jsccError (dsbs r hr0 hr1) bac k n enc₁ enc₂ dec =
      expect (iidDist (dsbs r hr0 hr1) k)
        (fun s => if dec (codeOutputMap enc₁ enc₂ s) ≠ (fun i => (s i).1, fun i => (s i).2)
          then 1 else 0) := by
  unfold jsccError expect iidDist
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have htrans : ∀ y : Fin n → Fin 3,
      (bac.power n).trans (fun i => (enc₁ (fun j => (s j).1) i, enc₂ (fun j => (s j).2) i)) y =
        if y = codeOutputMap enc₁ enc₂ s then 1 else 0 := by
    intro y
    unfold DMC.power bac codeOutputMap
    dsimp only
    by_cases hy : y = fun i => addFin3 (enc₁ (fun j => (s j).1) i) (enc₂ (fun j => (s j).2) i)
    · subst hy; simp
    · rw [if_neg hy]
      have hex : ∃ i, y i ≠ addFin3 (enc₁ (fun j => (s j).1) i) (enc₂ (fun j => (s j).2) i) := by
        by_contra hall; push_neg at hall; exact hy (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [htrans]
  rw [Finset.sum_eq_single (codeOutputMap enc₁ enc₂ s)]
  · simp
  · intro y _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 2 (`lem:squeeze`)**: Paired Fano inequalities, convex-combination squeezing,
    and KL divergence bound for any `(k, n)` deterministic code on `DSBS((1-r)/2)` over `W_BAC`. -/
theorem paired_fano_squeeze {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {k n : ℕ} (hn : 0 < n)
    (enc₁ : (Fin k → Bool) → Fin n → Bool) (enc₂ : (Fin k → Bool) → Fin n → Bool)
    (dec : (Fin n → Fin 3) → (Fin k → Bool) × (Fin k → Bool)) :
    let P_src := iidDist (dsbs r (by linarith) (le_of_lt hr1)) k
    let P_Yn := P_src.map (codeOutputMap enc₁ enc₂)
    let P_W := iidDist (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)) k
    let P_YnTk := P_W.map (fun z => (codeOutputMap enc₁ enc₂ (fun j => (z j).1), fun j => (z j).2))
    let x : ℝ := (k : ℝ) / (n : ℝ)
    let Pe : ℝ := jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec
    let eps : ℝ := 1 / (n : ℝ) + 2 * x * Pe
    let s : Fin n → ℝ := fun i =>
      expect P_src (fun uv => sign (enc₁ (fun j => (uv j).1) i) * sign (enc₂ (fun j => (uv j).2) i))
    let sbar : ℝ := (∑ i : Fin n, s i) / (n : ℝ)
    let s2bar : ℝ := (∑ i : Fin n, (s i) ^ 2) / (n : ℝ)
    (x * H_dsbs r ≤ shannonEntropy P_Yn / n + eps ∧
     shannonEntropy P_Yn / n + eps ≤ 3 / 2 + sbar / 2 - (L_const / 2) * s2bar + eps) ∧
    (x * K_dsbs r ≤ condEntropy P_YnTk / n + eps ∧
     condEntropy P_YnTk / n + eps ≤ 3 / 2 + (1 / 2 - L_const) * sbar - (L_const / 6) * s2bar + eps) ∧
    x * ((1 - w_mix) * H_dsbs r + w_mix * K_dsbs r) ≤ 3 / 2 - A_mix * s2bar + eps ∧
    klDivergence P_Yn (iidDist nu n) / n = 3 / 2 + sbar / 2 - shannonEntropy P_Yn / n ∧
    (r ≤ 1 / 20 → x0 r - r ^ 3 ≤ x → eps ≤ r ^ 3 →
      x ≤ xCap_const ∧
      (x - x0 r) * (2 - r / 2) + A_mix * s2bar ≤ A_mix * x * r ^ 2 + (1 + x / 10) * r ^ 3 ∧
      |x - x0 r| ≤ K_x_const * r ^ 2 ∧
      s2bar ≤ K_s2_0_const * r ^ 2 ∧
      |sbar - x * r| ≤ K_s_const * r ^ 2 ∧
      klDivergence P_Yn (iidDist nu n) / n ≤ K_KL_const * r ^ 2) := by
  classical
  dsimp only
  set P_src := iidDist (dsbs r (by linarith) (le_of_lt hr1)) k
  set P_Yn := P_src.map (codeOutputMap enc₁ enc₂)
  set P_W := iidDist (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)) k
  set P_YnTk := P_W.map (fun z => (codeOutputMap enc₁ enc₂ (fun j => (z j).1), fun j => (z j).2))
  set x : ℝ := (k : ℝ) / (n : ℝ)
  set Pe : ℝ := jsccError (dsbs r (by linarith) (le_of_lt hr1)) bac k n enc₁ enc₂ dec
  set eps : ℝ := 1 / (n : ℝ) + 2 * x * Pe
  set s : Fin n → ℝ := fun i =>
    expect P_src (fun uv => sign (enc₁ (fun j => (uv j).1) i) * sign (enc₂ (fun j => (uv j).2) i))
  set sbar : ℝ := (∑ i : Fin n, s i) / (n : ℝ)
  set s2bar : ℝ := (∑ i : Fin n, (s i) ^ 2) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- 1. Unconditional Fano bound: `k * H(r) ≤ H(Y^n) + n * eps`
  have hFano_uncond : (k : ℝ) * H_dsbs r ≤ shannonEntropy P_Yn + (n : ℝ) * eps := by
    let P_SY : ProbDist ((Fin k → Bool × Bool) × (Fin n → Fin 3)) :=
      P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv))
    let dec' : (Fin n → Fin 3) → (Fin k → Bool × Bool) :=
      fun y j => ((dec y).1 j, (dec y).2 j)
    have hfano := fano_inequality_card P_SY dec'
    have hPe_eq : estErrorProb P_SY dec' = Pe := by
      unfold estErrorProb
      trans (expect P_SY (fun p => if dec' p.2 ≠ p.1 then 1 else 0))
      · unfold expect
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : dec' p.2 ≠ p.1 <;> simp [h]
      · rw [expect_map]
        unfold Pe; rw [jsccError_bac_eq]
        unfold expect
        refine Finset.sum_congr rfl fun uv _ => ?_
        have hiff : dec' (codeOutputMap enc₁ enc₂ uv) ≠ uv ↔
            dec (codeOutputMap enc₁ enc₂ uv) ≠ (fun j => (uv j).1, fun j => (uv j).2) := by
          constructor <;> intro h heq <;> apply h
          · ext j <;> [exact congr_fun (congr_arg Prod.fst heq) j;
                       exact congr_fun (congr_arg Prod.snd heq) j]
          · ext j <;> [exact congr_arg Prod.fst (congr_fun heq j);
                       exact congr_arg Prod.snd (congr_fun heq j)]
        by_cases h : dec' (codeOutputMap enc₁ enc₂ uv) ≠ uv
        · simp [h, hiff.mp h, P_src]
        · simp [h, mt hiff.mpr h]
    rw [hPe_eq] at hfano
    have hPe0 : 0 ≤ Pe := by
      unfold Pe; rw [jsccError_bac_eq]; exact expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
    have hPe1 : Pe ≤ 1 := by
      unfold Pe; rw [jsccError_bac_eq]
      calc expect P_src _ ≤ expect P_src (fun _ => 1) :=
            expect_mono _ (fun _ => by split_ifs <;> norm_num)
        _ = 1 := expect_const _ 1
    have hbPe : binaryEntropy Pe ≤ 1 := by
      have : binaryEntropy Pe = bEnt (1 - 2 * Pe) := by unfold bEnt; congr 1; ring
      rw [this]; exact bEnt_le_one (by linarith) (by linarith)
    have hcard : log2 (Fintype.card (Fin k → Bool × Bool) : ℝ) = 2 * (k : ℝ) := by
      have hc : (Fintype.card (Fin k → Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 * k) := by
        simp [Fintype.card_prod, Fintype.card_bool, pow_mul]
        norm_num
      rw [hc]
      unfold log2
      rw [Real.log_pow]
      have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
      field_simp [hlog]; push_cast; ring
    rw [hcard] at hfano
    have hcond_le : condEntropy P_SY ≤ (n : ℝ) * eps := by
      have hneps : (n : ℝ) * eps = 1 + 2 * (k : ℝ) * Pe := by
        unfold eps x; field_simp [ne_of_gt hn_pos]
      linarith
    have hSY_eq : shannonEntropy P_SY = (k : ℝ) * H_dsbs r := by
      have h1 : shannonEntropy P_SY = shannonEntropy P_src := by
        have hinj : Function.Injective (fun uv : Fin k → Bool × Bool => (uv, codeOutputMap enc₁ enc₂ uv)) :=
          fun a b h => (Prod.mk.inj h).1
        have hle1 : shannonEntropy P_SY ≤ shannonEntropy P_src := shannonEntropy_map_le _ _
        have hle2 : shannonEntropy P_src ≤ shannonEntropy P_SY := by
          have hfst : P_SY.map Prod.fst = P_src := by
            rw [map_comp_eq]; unfold ProbDist.map; congr; funext uv
            rw [Finset.sum_eq_single uv]
            · simp [P_src, iidDist]
            · intro b _ hne; simp [hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          calc shannonEntropy P_src = shannonEntropy (P_SY.map Prod.fst) := by rw [hfst]
            _ ≤ shannonEntropy P_SY := shannonEntropy_map_le _ _
        exact le_antisymm hle1 hle2
      rw [h1, shannonEntropy_iidDist, shannonEntropy_dsbs]
    have hSY_snd : P_SY.snd = P_Yn := by
      rw [← probDist_map_snd, map_comp_eq]; rfl
    unfold condEntropy at hcond_le
    rw [hSY_eq, hSY_snd] at hcond_le
    linarith
  have h1_lo : x * H_dsbs r ≤ shannonEntropy P_Yn / n + eps := by
    have hdiv := div_le_div_of_nonneg_right hFano_uncond (le_of_lt hn_pos)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
    unfold x; rwa [div_mul_eq_mul_div]
  -- 2. Unconditional subadditivity + Lemma 1(1):
  have h1_hi : shannonEntropy P_Yn / n + eps ≤ 3 / 2 + sbar / 2 - (L_const / 2) * s2bar + eps := by
    have hsub := shannonEntropy_tuple_le_sum n P_Yn
    have hslot : ∀ i : Fin n,
        shannonEntropy (P_Yn.map (fun y => y i)) ≤ 3 / 2 + s i / 2 - (L_const / 2) * (s i) ^ 2 := by
      intro i
      let P_i : ProbDist (Bool × Bool) :=
        P_src.map (fun uv => (enc₁ (fun j => (uv j).1) i, enc₂ (fun j => (uv j).2) i))
      have hmap : P_Yn.map (fun y => y i) = P_i.map (fun ab => addFin3 ab.1 ab.2) := by
        rw [map_comp_eq, map_comp_eq]; rfl
      have hsi : expect P_i (fun ab => sign ab.1 * sign ab.2) = s i :=
        expect_map _ _ _
      rw [hmap]
      have hq := quad_entropy_uncond P_i
      rw [hsi] at hq
      exact le_trans hq.1 hq.2
    have hsum : shannonEntropy P_Yn ≤
        ∑ i : Fin n, (3 / 2 + s i / 2 - (L_const / 2) * (s i) ^ 2) :=
      le_trans hsub (Finset.sum_le_sum fun i _ => hslot i)
    have hsum_eq : ∑ i : Fin n, (3 / 2 + s i / 2 - (L_const / 2) * (s i) ^ 2) =
        (n : ℝ) * (3 / 2 + sbar / 2 - (L_const / 2) * s2bar) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
      unfold sbar s2bar
      field_simp [ne_of_gt hn_pos]
    rw [hsum_eq] at hsum
    have hdiv : shannonEntropy P_Yn / n ≤ 3 / 2 + sbar / 2 - (L_const / 2) * s2bar := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  -- 3. Conditional Fano bound: `k * K(r) ≤ H(Y^n | T^k) + n * eps`
  --    Note: `H(U^k, V^k | T^k) = k * K(r)` and `H(U^k, V^k | Y^n, T^k) ≤ H(U^k, V^k | Y^n) ≤ n * eps`.
  have h2_lo : x * K_dsbs r ≤ condEntropy P_YnTk / n + eps := by
    -- Let `P_UV_T = P_W.map (fun z => (fun j => (z j).1, fun j => (z j).2))`.
    -- `H(U^k, V^k | T^k) = H(U^k, V^k, T^k) - H(T^k) = k * H(wynerJoint) - k * H(T) = k * K(r)`.
    let P_UV_T : ProbDist ((Fin k → Bool × Bool) × (Fin k → Bool)) :=
      P_W.map (fun z => (fun j => (z j).1, fun j => (z j).2))
    have hH_UV_T : condEntropy P_UV_T = (k : ℝ) * K_dsbs r := by
      let eW : (Fin k → (Bool × Bool) × Bool) ≃ (Fin k → Bool × Bool) × (Fin k → Bool) :=
        { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
          invFun := fun p j => (p.1 j, p.2 j)
          left_inv := fun z => by ext j <;> rfl
          right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
      have h1 : shannonEntropy P_UV_T = (k : ℝ) * shannonEntropy (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)) := by
        rw [show P_UV_T = P_W.map eW from rfl, shannonEntropy_map_equiv eW P_W, shannonEntropy_iidDist]
      have h2 : P_UV_T.snd = iidDist (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)).snd k := by
        rw [← probDist_map_snd, map_comp_eq]
        unfold ProbDist.map P_W iidDist ProbDist.snd
        congr; funext τ; dsimp only
        rw [sum_equiv_symm eW, Fintype.sum_prod_type]
        simp only [eW, Equiv.coe_fn_symm_mk, Function.comp_apply]
        have hinner : ∀ uv : Fin k → Bool × Bool,
            (∑ τ' : Fin k → Bool,
              if (fun j => τ' j) = τ then ∏ j, (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)).pmf (uv j, τ' j) else 0) =
            ∏ j, (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)).pmf (uv j, τ j) := fun uv => by
          rw [Finset.sum_eq_single τ]
          · simp
          · intro τ' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
        exact (Fintype.prod_sum (fun j uv => (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)).pmf (uv, τ j))).symm
      unfold condEntropy
      rw [h1, h2, shannonEntropy_iidDist, ← mul_sub]
      congr 1
      exact condEntropy_wynerJoint (le_of_lt hr0) (le_of_lt hr1)
    -- Now `H(U^k, V^k, Y^n, T^k) = H(U^k, V^k, T^k)` since `Y^n` is deterministic from `(U^k, V^k)`,
    -- so `H(U^k, V^k | T^k) - H(Y^n | T^k) = H(U^k, V^k | Y^n, T^k) ≤ H(U^k, V^k | Y^n) ≤ n * eps`!
    -- Wait: `H(U^k, V^k | Y^n, T^k) ≤ H(U^k, V^k | Y^n)` is literally `condMutualInfo_nonneg` for
    -- `(U^k, V^k; T^k | Y^n)`!
    let P_3 : ProbDist ((Fin k → Bool × Bool) × (Fin k → Bool) × (Fin n → Fin 3)) :=
      P_W.map (fun z => (fun j => (z j).1, fun j => (z j).2, codeOutputMap enc₁ enc₂ (fun j => (z j).1)))
    have hcmi_nn : 0 ≤ condMutualInfo P_3 := condMutualInfo_nonneg P_3
    -- Unfold `condMutualInfo P_3 = H(UV, Y) + H(T, Y) - H(UV, T, Y) - H(Y)`:
    -- Notice `H(UV, T, Y) = H(UV, T)` (deterministic map `Y` of `UV`),
    -- `H(T, Y) = H(Y, T) = shannonEntropy P_YnTk`,
    -- `H(UV, Y) - H(Y) = condEntropy P_SY ≤ n * eps`!
    have hP3_eq : shannonEntropy P_3 = shannonEntropy P_UV_T := by
      let f1 : (Fin k → Bool × Bool) × (Fin k → Bool) →
          (Fin k → Bool × Bool) × (Fin k → Bool) × (Fin n → Fin 3) :=
        fun p => (p.1, p.2, codeOutputMap enc₁ enc₂ p.1)
      have h1 : P_3 = P_UV_T.map f1 := by rw [map_comp_eq]; rfl
      have h2 : P_3.map (fun t => (t.1, t.2.1)) = P_UV_T := by rw [map_comp_eq]; rfl
      exact le_antisymm (h1 ▸ shannonEntropy_map_le _ _) (h2 ▸ shannonEntropy_map_le _ _)
    have hP3_Ty : shannonEntropy (P_3.map (fun t => (t.2.1, t.2.2))) = shannonEntropy P_YnTk := by
      have h1 : P_3.map (fun t => (t.2.1, t.2.2)) = P_YnTk.map Prod.swap := by
        rw [map_comp_eq, map_comp_eq]; rfl
      rw [h1, shannonEntropy_swap]
    have hP3_UVy : P_3.map (fun t => (t.1, t.2.2)) = P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv)) := by
      have hPW_fst : P_W.map (fun z j => (z j).1) = P_src := by
        unfold ProbDist.map P_W P_src iidDist
        congr; funext uv; dsimp only
        let eW : (Fin k → (Bool × Bool) × Bool) ≃ (Fin k → Bool × Bool) × (Fin k → Bool) :=
          { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
            invFun := fun p j => (p.1 j, p.2 j)
            left_inv := fun z => by ext j <;> rfl
            right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
        rw [sum_equiv_symm eW, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single uv]
        · simp only [eW, Equiv.coe_fn_symm_mk, Function.comp_apply, ↓reduceIte]
          rw [← Fintype.prod_sum (fun j t => (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)).pmf (uv j, t))]
          refine Finset.prod_congr rfl fun j _ => ?_
          exact congr_fun (congr_arg ProbDist.pmf (wynerJoint_fst (le_of_lt hr0) (le_of_lt hr1))) (uv j)
        · intro uv' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [eW, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc P_3.map (fun t => (t.1, t.2.2))
          = (P_W.map (fun z j => (z j).1)).map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv)) := by
              rw [map_comp_eq, map_comp_eq]; rfl
        _ = P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv)) := by rw [hPW_fst]
    have hP3_y : P_3.map (fun t => t.2.2) = P_Yn := by
      have h1 : (P_3.map (fun t => (t.1, t.2.2))).map Prod.snd = P_3.map (fun t => t.2.2) := by
        rw [map_comp_eq]; rfl
      rw [← h1, hP3_UVy, map_comp_eq]; rfl
    have hYnTk_snd : P_YnTk.snd = P_UV_T.snd := by
      rw [← probDist_map_snd, ← probDist_map_snd, map_comp_eq, map_comp_eq]; rfl
    have hUVy_sub : shannonEntropy (P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv))) -
        shannonEntropy P_Yn ≤ (n : ℝ) * eps := by
      have h1 : shannonEntropy (P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv))) =
          (k : ℝ) * H_dsbs r := by
        have hle1 := shannonEntropy_map_le (fun uv => (uv, codeOutputMap enc₁ enc₂ uv)) P_src
        have hle2 : shannonEntropy P_src ≤ shannonEntropy (P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv))) := by
          have hfst : (P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv))).map Prod.fst = P_src := by
            rw [map_comp_eq]; unfold ProbDist.map; congr; funext uv
            rw [Finset.sum_eq_single uv]
            · simp [P_src, iidDist]
            · intro b _ hne; simp [hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          calc shannonEntropy P_src = shannonEntropy ((P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv))).map Prod.fst) := by rw [hfst]
            _ ≤ _ := shannonEntropy_map_le _ _
        rw [le_antisymm hle1 hle2, shannonEntropy_iidDist, shannonEntropy_dsbs]
      linarith
    unfold condMutualInfo at hcmi_nn
    dsimp only at hcmi_nn
    rw [hP3_UVy, hP3_Ty, hP3_eq, hP3_y] at hcmi_nn
    unfold condEntropy at hH_UV_T ⊢
    rw [hYnTk_snd]
    have hle_n : (k : ℝ) * K_dsbs r ≤ (shannonEntropy P_YnTk - shannonEntropy P_UV_T.snd) + (n : ℝ) * eps := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hle_n (le_of_lt hn_pos)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
    unfold x; rwa [div_mul_eq_mul_div]
  -- 4. Conditional subadditivity + Lemma 1(2) + Jensen:
  have h2_hi : condEntropy P_YnTk / n + eps ≤
      3 / 2 + (1 / 2 - L_const) * sbar - (L_const / 6) * s2bar + eps := by
    rw [condEntropy_eq_sum_cond]
    have hPT_eq : P_YnTk.snd = iidDist (ProbDist.uniform : ProbDist Bool) k := by
      rw [← probDist_map_snd, map_comp_eq]
      unfold ProbDist.map P_W iidDist
      congr; funext τ; dsimp only
      let eW : (Fin k → (Bool × Bool) × Bool) ≃ (Fin k → Bool × Bool) × (Fin k → Bool) :=
        { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
          invFun := fun p j => (p.1 j, p.2 j)
          left_inv := fun z => by ext j <;> rfl
          right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
      rw [sum_equiv_symm eW, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single τ]
      · simp only [eW, Equiv.coe_fn_symm_mk, Function.comp_apply, ↓reduceIte]
        rw [← Fintype.prod_sum (fun j uv => (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)).pmf (uv, τ j))]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact congr_fun (congr_arg ProbDist.pmf (wynerJoint_snd (r := r) (le_of_lt hr0) (le_of_lt hr1))) (τ j)
      · intro τ' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [eW, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPT_pos : ∀ τ : Fin k → Bool, 0 < P_YnTk.snd.pmf τ := fun τ => by
      rw [hPT_eq]; unfold iidDist ProbDist.uniform; dsimp only; exact Finset.prod_pos fun j _ => by norm_num
    -- For each `τ : Fin k → Bool`, conditioned on `T^k = τ`, `U^k` and `V^k` are independent!
    let P_U_given : (Fin k → Bool) → ProbDist (Fin k → Bool) := fun τ =>
      { pmf := fun u => ∏ j : Fin k, (1 + Real.sqrt r * sign (τ j) * sign (u j)) / 2
        nonneg := fun u => Finset.prod_nonneg fun j _ => by
          have hsq0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
          have hsq1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr (le_of_lt hr1)
          cases τ j <;> cases u j <;> simp [sign] <;> linarith
        sum_one := by
          rw [← Fintype.prod_sum (fun j b => (1 + Real.sqrt r * sign (τ j) * sign b) / 2)]
          refine Finset.prod_eq_one fun j _ => ?_
          rw [Fintype.sum_bool]; simp [sign]; ring }
    -- The conditional law of `Y^n` given `T^k = τ` is the pushforward of `(P_U_given τ).prod (P_U_given τ)`:
    have hcond_law : ∀ τ : Fin k → Bool,
        (⟨fun y => P_YnTk.pmf (y, τ) / P_YnTk.snd.pmf τ,
          fun y => div_nonneg (P_YnTk.nonneg (y, τ)) (le_of_lt (hPT_pos τ)),
          by rw [← Finset.sum_div]; exact div_self (ne_of_gt (hPT_pos τ))⟩ : ProbDist (Fin n → Fin 3)) =
        ((P_U_given τ).prod (P_U_given τ)).map (fun uv i => addFin3 (enc₁ uv.1 i) (enc₂ uv.2 i)) := by
      intro τ
      congr; funext y; dsimp only
      have hPT_val : P_YnTk.snd.pmf τ = (1 / 2 : ℝ) ^ k := by
        rw [hPT_eq]; unfold iidDist ProbDist.uniform; simp
      rw [hPT_val]
      unfold P_YnTk ProbDist.map ProbDist.prod P_W iidDist wynerJoint P_U_given
      dsimp only
      let eW : (Fin k → (Bool × Bool) × Bool) ≃ ((Fin k → Bool) × (Fin k → Bool)) × (Fin k → Bool) :=
        { toFun := fun z => ((fun j => (z j).1.1, fun j => (z j).1.2), fun j => (z j).2)
          invFun := fun p j => ((p.1.1 j, p.1.2 j), p.2 j)
          left_inv := fun z => by ext j <;> rfl
          right_inv := fun ⟨⟨u, v⟩, t⟩ => by ext j <;> rfl }
      rw [sum_equiv_symm eW, Fintype.sum_prod_type_right, Finset.sum_eq_single τ]
      · simp only [eW, Equiv.coe_fn_symm_mk, Prod.mk.injEq, and_true]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun uv _ => ?_
        have hcode : codeOutputMap enc₁ enc₂ (fun j => (uv.1 j, uv.2 j)) =
            fun i => addFin3 (enc₁ uv.1 i) (enc₂ uv.2 i) := rfl
        rw [hcode]
        split_ifs
        · have hprod : (∏ j : Fin k, (1 / 2 : ℝ) *
              ((1 + Real.sqrt r * sign (τ j) * sign (uv.1 j)) / 2) *
              ((1 + Real.sqrt r * sign (τ j) * sign (uv.2 j)) / 2)) =
              (1 / 2 : ℝ) ^ k *
              (∏ j : Fin k, (1 + Real.sqrt r * sign (τ j) * sign (uv.1 j)) / 2) *
              (∏ j : Fin k, (1 + Real.sqrt r * sign (τ j) * sign (uv.2 j)) / 2) := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hprod]
          have hne : ((1 / 2 : ℝ) ^ k) ≠ 0 := by positivity
          field_simp [hne]
        · simp
      · intro τ' _ hne
        refine Finset.sum_eq_zero fun uv _ => ?_
        simp [eW, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Define `t_i(τ) = E[f_i | T^k = τ] * E[g_i | T^k = τ]`:
    let ti : Fin n → (Fin k → Bool) → ℝ := fun i τ =>
      expect ((P_U_given τ).map (fun u => enc₁ u i)) sign *
      expect ((P_U_given τ).map (fun v => enc₂ v i)) sign
    -- For each `τ`, subadditivity + Lemma 1(2) bounds conditional entropy:
    have htau_bound : ∀ τ : Fin k → Bool,
        shannonEntropy
          (((P_U_given τ).prod (P_U_given τ)).map (fun uv i => addFin3 (enc₁ uv.1 i) (enc₂ uv.2 i))) ≤
        ∑ i : Fin n, (3 / 2 + (1 / 2 - L_const) * ti i τ - (L_const / 6) * (ti i τ) ^ 2) := by
      intro τ
      refine le_trans (shannonEntropy_tuple_le_sum n _) (Finset.sum_le_sum fun i _ => ?_)
      have hmap : (((P_U_given τ).prod (P_U_given τ)).map (fun uv j => addFin3 (enc₁ uv.1 j) (enc₂ uv.2 j))).map
          (fun y => y i) =
          (((P_U_given τ).map (fun u => enc₁ u i)).prod ((P_U_given τ).map (fun v => enc₂ v i))).map
            (fun ab => addFin3 ab.1 ab.2) := by
        rw [map_comp_eq, ← probDist_prod_map_prod, map_comp_eq]; rfl
      rw [hmap]
      exact (quad_entropy_indep ((P_U_given τ).map (fun u => enc₁ u i))
        ((P_U_given τ).map (fun v => enc₂ v i))).1
    -- Average of `ti i τ` over `τ` equals `s i`:
    have hti_avg : ∀ i : Fin n, expect P_YnTk.snd (ti i) = s i := by
      intro i
      unfold expect ti
      simp_rw [expect_map]
      have hPT_val : ∀ τ, P_YnTk.snd.pmf τ = (1 / 2 : ℝ) ^ k := fun τ => by
        rw [hPT_eq]; unfold iidDist ProbDist.uniform; simp
      simp_rw [hPT_val]
      -- Expand `s i = E_{P_W}[sign(f_i(U^k)) * sign(g_i(V^k))]`:
      have hs_W : s i = expect P_W (fun z => sign (enc₁ (fun j => (z j).1.1) i) *
          sign (enc₂ (fun j => (z j).1.2) i)) := by
        have hPW_fst : P_W.map (fun z j => (z j).1) = P_src := by
          unfold ProbDist.map P_W P_src iidDist
          congr; funext uv; dsimp only
          let eW : (Fin k → (Bool × Bool) × Bool) ≃ (Fin k → Bool × Bool) × (Fin k → Bool) :=
            { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
              invFun := fun p j => (p.1 j, p.2 j)
              left_inv := fun z => by ext j <;> rfl
              right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
          rw [sum_equiv_symm eW, Fintype.sum_prod_type, Finset.sum_eq_single uv]
          · simp only [eW, Equiv.coe_fn_symm_mk, Function.comp_apply, ↓reduceIte]
            rw [← Fintype.prod_sum (fun j t => (wynerJoint r (le_of_lt hr0) (le_of_lt hr1)).pmf (uv j, t))]
            exact Finset.prod_congr rfl fun j _ =>
              congr_fun (congr_arg ProbDist.pmf (wynerJoint_fst (le_of_lt hr0) (le_of_lt hr1))) (uv j)
          · intro uv' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [eW, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [show s i = expect P_src (fun uv => sign (enc₁ (fun j => (uv j).1) i) *
            sign (enc₂ (fun j => (uv j).2) i)) from rfl, ← hPW_fst, expect_map]
      rw [hs_W]
      unfold expect P_W iidDist wynerJoint P_U_given
      let eW : (Fin k → (Bool × Bool) × Bool) ≃ ((Fin k → Bool) × (Fin k → Bool)) × (Fin k → Bool) :=
        { toFun := fun z => ((fun j => (z j).1.1, fun j => (z j).1.2), fun j => (z j).2)
          invFun := fun p j => ((p.1.1 j, p.1.2 j), p.2 j)
          left_inv := fun z => by ext j <;> rfl
          right_inv := fun ⟨⟨u, v⟩, t⟩ => by ext j <;> rfl }
      rw [sum_equiv_symm eW, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [eW, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      ring
    -- Sum over `τ` and apply Jensen `E[ti^2] ≥ (E[ti])^2 = (s i)^2`:
    have hsum_le : (∑ τ : Fin k → Bool,
        if h : 0 < P_YnTk.snd.pmf τ then
          P_YnTk.snd.pmf τ * shannonEntropy
            ⟨fun a => P_YnTk.pmf (a, τ) / P_YnTk.snd.pmf τ,
              fun a => div_nonneg (P_YnTk.nonneg (a, τ)) (le_of_lt h),
              by rw [← Finset.sum_div]; exact div_self (ne_of_gt h)⟩
        else 0) ≤ (n : ℝ) * (3 / 2 + (1 / 2 - L_const) * sbar - (L_const / 6) * s2bar) := by
      have hstep1 : (∑ τ : Fin k → Bool,
          if h : 0 < P_YnTk.snd.pmf τ then
            P_YnTk.snd.pmf τ * shannonEntropy
              ⟨fun a => P_YnTk.pmf (a, τ) / P_YnTk.snd.pmf τ,
                fun a => div_nonneg (P_YnTk.nonneg (a, τ)) (le_of_lt h),
                by rw [← Finset.sum_div]; exact div_self (ne_of_gt h)⟩
          else 0) ≤
          ∑ τ : Fin k → Bool, P_YnTk.snd.pmf τ *
            ∑ i : Fin n, (3 / 2 + (1 / 2 - L_const) * ti i τ - (L_const / 6) * (ti i τ) ^ 2) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        simp only [hPT_pos τ, ↓reduceDIte]
        rw [hcond_law τ]
        exact mul_le_mul_of_nonneg_left (htau_bound τ) (P_YnTk.snd.nonneg τ)
      refine le_trans hstep1 ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hslot_avg : ∀ i : Fin n,
          (∑ τ : Fin k → Bool, P_YnTk.snd.pmf τ *
            (3 / 2 + (1 / 2 - L_const) * ti i τ - (L_const / 6) * (ti i τ) ^ 2)) ≤
          3 / 2 + (1 / 2 - L_const) * s i - (L_const / 6) * (s i) ^ 2 := by
        intro i
        have hexp : (∑ τ : Fin k → Bool, P_YnTk.snd.pmf τ *
            (3 / 2 + (1 / 2 - L_const) * ti i τ - (L_const / 6) * (ti i τ) ^ 2)) =
            3 / 2 + (1 / 2 - L_const) * expect P_YnTk.snd (ti i) -
            (L_const / 6) * expect P_YnTk.snd (fun τ => (ti i τ) ^ 2) := by
          unfold expect
          have h1 : ∀ τ, P_YnTk.snd.pmf τ *
              (3 / 2 + (1 / 2 - L_const) * ti i τ - (L_const / 6) * (ti i τ) ^ 2) =
              P_YnTk.snd.pmf τ * (3 / 2) + (1 / 2 - L_const) * (P_YnTk.snd.pmf τ * ti i τ) -
              (L_const / 6) * (P_YnTk.snd.pmf τ * (ti i τ) ^ 2) := fun τ => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, P_YnTk.snd.sum_one, one_mul]
        rw [hexp, hti_avg i]
        have hjens := expect_sq_ge_sq_expect P_YnTk.snd (ti i)
        rw [hti_avg i] at hjens
        nlinarith [L_const_pos]
      refine le_trans (Finset.sum_le_sum fun i _ => hslot_avg i) ?_
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      unfold sbar s2bar
      field_simp [ne_of_gt hn_pos]
      exact le_of_eq (by ring)
    have hdiv : (∑ τ : Fin k → Bool,
        if h : 0 < P_YnTk.snd.pmf τ then
          P_YnTk.snd.pmf τ * shannonEntropy
            ⟨fun a => P_YnTk.pmf (a, τ) / P_YnTk.snd.pmf τ,
              fun a => div_nonneg (P_YnTk.nonneg (a, τ)) (le_of_lt h),
              by rw [← Finset.sum_div]; exact div_self (ne_of_gt h)⟩
        else 0) / n ≤ 3 / 2 + (1 / 2 - L_const) * sbar - (L_const / 6) * s2bar := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  -- 5. Mixed inequality (21):
  have hmix : x * ((1 - w_mix) * H_dsbs r + w_mix * K_dsbs r) ≤ 3 / 2 - A_mix * s2bar + eps := by
    have hw0 : 0 ≤ w_mix := by linarith [w_mix_bounds.1]
    have hw1 : 0 ≤ 1 - w_mix := by linarith [w_mix_bounds.2]
    have hwL : w_mix * L_const = 1 / 2 := by
      unfold w_mix L_const
      have h : Real.log 2 ≠ 0 := ne_of_gt log2_pos
      field_simp [h]
    have h1 := le_trans h1_lo h1_hi
    have h2 := le_trans h2_lo h2_hi
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 hw1) (mul_le_mul_of_nonneg_left h2 hw0)
    have hlhs : (1 - w_mix) * (x * H_dsbs r) + w_mix * (x * K_dsbs r) =
        x * ((1 - w_mix) * H_dsbs r + w_mix * K_dsbs r) := by ring
    have hrhs : (1 - w_mix) * (3 / 2 + sbar / 2 - (L_const / 2) * s2bar + eps) +
        w_mix * (3 / 2 + (1 / 2 - L_const) * sbar - (L_const / 6) * s2bar + eps) =
        3 / 2 + (1 / 2 - w_mix * L_const) * sbar -
        ((1 - w_mix) * (L_const / 2) + w_mix * (L_const / 6)) * s2bar + eps := by ring
    rw [hlhs, hrhs, hwL, ← A_mix_eq_combo] at hcomb
    linarith
  -- 6. Exact KL divergence identity:
  have hKL_eq : klDivergence P_Yn (iidDist nu n) / n =
      3 / 2 + sbar / 2 - shannonEntropy P_Yn / n := by
    rw [klDivergence_nuPow_eq P_Yn]
    have hslot : ∀ i : Fin n,
        expect (P_Yn.map (fun y => y i)) (fun y => (yVal y) ^ 2 - 1) = s i := by
      intro i
      rw [expect_map, expect_map]
      unfold s codeOutputMap expect
      refine Finset.sum_congr rfl fun uv _ => ?_
      dsimp only
      rw [yVal_sq_addFin3]
      ring
    simp_rw [hslot]
    unfold sbar
    field_simp [ne_of_gt hn_pos]
  -- 7. Near-equality squeezing on `(0, 1/20]`:
  refine ⟨⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩, hmix, hKL_eq, ?_⟩
  intro hr20 hx_lo heps_hi
  have heps0 : 0 ≤ eps := by
    unfold eps x
    have hPe0 : 0 ≤ Pe := by
      unfold Pe; rw [jsccError_bac_eq]; exact expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
    positivity
  have hs2_nn : 0 ≤ s2bar := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hn_pos)
  obtain ⟨hx_cap, hexcess, hx_abs, hs2_hi, hsbar_abs, hsbar_hi⟩ :=
    algebraic_squeeze_of_paired_bounds hr0 hr20 hx_lo heps0 heps_hi hs2_nn
      (le_trans h1_lo h1_hi) (le_trans h2_lo h2_hi)
  refine ⟨hx_cap, hexcess, hx_abs, hs2_hi, hsbar_abs, ?_⟩
  -- KL upper bound: `3/2 + sbar/2 - H(Y^n)/n ≤ 3/2 + sbar/2 - x H(r) + eps ≤ K_KL * r^2`:
  rw [hKL_eq]
  have hHlo := H_dsbs_lower hr0 (by linarith)
  have hid : 2 * x - 3 / 2 - x * r / 2 = (x - x0 r) * (2 - r / 2) := by
    have := x0_identity r (by linarith); linarith
  have hx_shift : -2 * r ^ 3 ≤ (x - x0 r) * (2 - r / 2) := by nlinarith
  have hr3_le : r ^ 3 ≤ r0_const * r ^ 2 := by unfold r0_const; nlinarith [sq_nonneg r]
  have hx_pos : 0 ≤ x := by positivity
  have hterm : x * (L_const / 2 + L_const / 9 * r ^ 2) ≤
      xCap_const * (L_const / 2 + L_const / 9 * r0_const ^ 2) := by
    have hr2 : r ^ 2 ≤ r0_const ^ 2 := by
      have hr0_eq : r0_const = 1 / 20 := rfl
      rw [hr0_eq]; nlinarith only [hr0, hr20]
    have hinner : L_const / 2 + L_const / 9 * r ^ 2 ≤ L_const / 2 + L_const / 9 * r0_const ^ 2 := by
      nlinarith only [L_const_pos, hr2]
    have hnn_in : 0 ≤ L_const / 2 + L_const / 9 * r ^ 2 := by
      nlinarith only [L_const_pos, sq_nonneg r]
    exact mul_le_mul hx_cap hinner hnn_in (by unfold xCap_const; norm_num)
  have hterm_r2 : x * (L_const / 2 + L_const / 9 * r ^ 2) * r ^ 2 ≤
      xCap_const * (L_const / 2 + L_const / 9 * r0_const ^ 2) * r ^ 2 :=
    mul_le_mul_of_nonneg_right hterm (sq_nonneg r)
  have hxH_lo : x * (2 - (L_const / 2) * r ^ 2 - (L_const / 9) * r ^ 4) ≤ x * H_dsbs r :=
    mul_le_mul_of_nonneg_left hHlo hx_pos
  have hxH_eq : x * (2 - (L_const / 2) * r ^ 2 - (L_const / 9) * r ^ 4) =
      2 * x - x * (L_const / 2 + L_const / 9 * r ^ 2) * r ^ 2 := by ring
  unfold K_KL_const
  linarith only [h1_lo, hsbar_hi, hid, hx_shift, hr3_le, hterm_r2, hxH_lo, hxH_eq, heps_hi]

end InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac
