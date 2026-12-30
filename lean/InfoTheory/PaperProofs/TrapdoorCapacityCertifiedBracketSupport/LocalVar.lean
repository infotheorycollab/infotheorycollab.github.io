import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.LocalVarStep
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.WitnessAndComparison

/-!
# Local Zero-Background Variational Conditions (Lemma 7, `lem:localvar`)

This module takes the limits `L' → ∞` and then `ε ↓ 0` in the finite-`L'` forward and reverse
variational inequalities (`localvar_forward_finite_ineq` and `localvar_reverse_finite_ineq` from
`LocalVarStep.lean`) to prove **Lemma 7 (`lem:localvar`)** for all three pattern weights `s = 1, 2, 3`:
1. `lemma_localvar_singleton`: `a1 κ = 1 / 4`.
2. `lemma_localvar_pair`: `w d := 16 * aPair κ d` satisfies `IsPairKKTSolution w` (so `w = w_pair`
   by Proposition 1, `prop_isolated_pair`).
3. `lemma_localvar_triple`: for `5 ≤ r`, `W i j := 64 * aTriple κ i j` satisfies
   `IsTripleKKTSolution r W`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Elementary Analytic & Asymptotic Helpers -/

/-- `|log2 x - log2 y| ≤ |x - y| / (c * Real.log 2)` for `0 < c ≤ x, y`. -/
private lemma abs_log2_sub_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |log2 x - log2 y| ≤ |x - y| / (c * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have haux : ∀ a b : ℝ, c ≤ a → a ≤ b → Real.log b - Real.log a ≤ (b - a) / c := by
    intro a b ha hab
    have ha0 : 0 < a := lt_of_lt_of_le hc ha
    have h1 : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div (by linarith) (ne_of_gt ha0)).symm
    have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) ha0)
    have h3 : b / a - 1 = (b - a) / a := by field_simp [ne_of_gt ha0]
    have h4 : (b - a) / a ≤ (b - a) / c := div_le_div_of_nonneg_left (by linarith) hc ha
    linarith
  unfold log2
  rw [← sub_div, abs_div, abs_of_pos hlog2, div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (lt_of_lt_of_le hc hx) hxy)),
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
    exact haux x y hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc hy) hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact haux y x hy hyx

/-- For any `k : ℕ`, `(n : ℝ) ^ k * (1 / 2 : ℝ) ^ n → 0` as `n → ∞`. -/
private lemma tendsto_nat_pow_mul_half_pow (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  refine h.congr fun n => ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- `(6 * n + 1 : ℝ) ^ k * (1 / 2 : ℝ) ^ n → 0` as `n → ∞`. -/
private lemma tendsto_lin_pow_mul_half_pow (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => (6 * (n : ℝ) + 1) ^ k * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ => (7 : ℝ) ^ k * ((n : ℝ) ^ k * (1 / 2 : ℝ) ^ n)) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (6 * (n : ℝ) + 1) ^ k ≤ (7 * (n : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith) k
    rw [mul_pow] at h1
    calc (6 * (n : ℝ) + 1) ^ k * (1 / 2 : ℝ) ^ n
        ≤ (7 : ℝ) ^ k * (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (7 : ℝ) ^ k * ((n : ℝ) ^ k * (1 / 2 : ℝ) ^ n) := by ring
  · simpa using (tendsto_nat_pow_mul_half_pow k).const_mul ((7 : ℝ) ^ k)

/-- Asymptotic decay of the `err_bad` term in `localvar_forward_finite_ineq` and
`localvar_reverse_finite_ineq` when `p_bad(L') = C * (1 / 2) ^ L'` with `C > 0`. -/
private lemma tendsto_err_bad {c p₀ C : ℝ} (hc : 0 < c) (hp0 : 0 < p₀) (hp0_le : p₀ ≤ 1) (hC : 0 < C) :
    Filter.Tendsto (fun L' : ℕ =>
      (6 * (L' : ℝ) + 4) * (C * (1 / 2 : ℝ) ^ L' *
        (log2 (1 / (c * p₀ ^ (6 * L') * (C * (1 / 2 : ℝ) ^ L'))) + 2)))
      Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := |log2 (1 / (c * C))| + 2
  let B : ℝ := 6 * (-log2 p₀) + 1
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by
    have h1 : Real.log p₀ ≤ 0 := Real.log_nonpos (le_of_lt hp0) hp0_le
    have h2 : log2 p₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 (le_of_lt hlog2)
    dsimp only [B]; linarith
  have hlog_eq : ∀ L' : ℕ,
      log2 (1 / (c * p₀ ^ (6 * L') * (C * (1 / 2 : ℝ) ^ L'))) =
        log2 (1 / (c * C)) + (6 * (-log2 p₀) + 1) * (L' : ℝ) := by
    intro L'
    have h1 : 1 / (c * p₀ ^ (6 * L') * (C * (1 / 2 : ℝ) ^ L')) =
        (1 / (c * C)) * ((p₀ ^ (6 * L'))⁻¹ * (2 : ℝ) ^ L') := by
      have h2 : ((1 / 2 : ℝ) ^ L')⁻¹ = (2 : ℝ) ^ L' := by rw [one_div, inv_pow, inv_inv]
      rw [← h2]; field_simp [ne_of_gt hc, ne_of_gt hC, ne_of_gt (pow_pos hp0 (6 * L'))]
    rw [h1]
    unfold log2
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_inv, Real.log_pow, Real.log_pow]
    push_cast
    field_simp [ne_of_gt hlog2]
  have hdom : Filter.Tendsto (fun L' : ℕ =>
      (10 * C * (A + B)) * ((L' : ℝ) ^ 2 * (1 / 2 : ℝ) ^ L')) Filter.atTop (nhds 0) := by
    simpa using (tendsto_nat_pow_mul_half_pow 2).const_mul (10 * C * (A + B))
  refine squeeze_zero_norm' (a := fun L' : ℕ => (10 * C * (A + B)) * ((L' : ℝ) ^ 2 * (1 / 2 : ℝ) ^ L')) ?_ hdom
  refine Filter.eventually_atTop.mpr ⟨1, fun L' hL' => ?_⟩
  have hL1 : (1 : ℝ) ≤ L' := by exact_mod_cast hL'
  rw [Real.norm_eq_abs, hlog_eq]
  have habs1 : |log2 (1 / (c * C)) + (6 * (-log2 p₀) + 1) * (L' : ℝ) + 2| ≤ (A + B) * (L' : ℝ) := by
    have h1 : |log2 (1 / (c * C)) + (6 * (-log2 p₀) + 1) * (L' : ℝ) + 2| ≤
        |log2 (1 / (c * C))| + 2 + B * (L' : ℝ) := by
      have := abs_add_le (log2 (1 / (c * C)) + 2) (B * (L' : ℝ))
      have h2 := abs_add_le (log2 (1 / (c * C))) 2
      rw [abs_of_nonneg (mul_nonneg hB0 (by positivity))] at this
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
      rw [add_right_comm]; dsimp only [B] at this ⊢; linarith
    calc |log2 (1 / (c * C)) + (6 * (-log2 p₀) + 1) * (L' : ℝ) + 2|
        ≤ A + B * (L' : ℝ) := h1
      _ ≤ A * (L' : ℝ) + B * (L' : ℝ) := by nlinarith
      _ = (A + B) * (L' : ℝ) := by ring
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * L' + 4),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ C * (1 / 2 : ℝ) ^ L')]
  calc (6 * (L' : ℝ) + 4) * (C * (1 / 2 : ℝ) ^ L' * |log2 (1 / (c * C)) + (6 * (-log2 p₀) + 1) * (L' : ℝ) + 2|)
      ≤ (10 * (L' : ℝ)) * (C * (1 / 2 : ℝ) ^ L' * ((A + B) * (L' : ℝ))) := by
        refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left habs1 (by positivity)) (by positivity) (by positivity)
    _ = (10 * C * (A + B)) * ((L' : ℝ) ^ 2 * (1 / 2 : ℝ) ^ L') := by ring

/-- `K2` is non-expansive in `ℓ^∞`: if `|f k - g k| ≤ δ` for all `k ≥ 1`, then `|K2 f d - K2 g d| ≤ δ`. -/
private lemma abs_K2_sub_le {f g : ℕ → ℝ} (hf : ∃ B, ∀ n, |f n| ≤ B) (hg : ∃ B, ∀ n, |g n| ≤ B)
    {δ : ℝ} (hδ : ∀ k, 1 ≤ k → |f k - g k| ≤ δ) {d : ℕ} (hd : 1 ≤ d) :
    |K2 f d - K2 g d| ≤ δ := by
  have hA : ∀ i, 1 ≤ i → |A2 f i - A2 g i| ≤ δ := by
    intro i hi
    have hsub : A2 f i - A2 g i = ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * (f (i + j) - g (i + j)) := by
      unfold A2; rw [if_neg (by omega), if_neg (by omega),
        ← (summable_geom_half_mul_bounded hf i).tsum_sub (summable_geom_half_mul_bounded hg i)]
      congr 1; funext j; ring
    rw [hsub]
    have hbd : ∃ B, ∀ n, |f n - g n| ≤ B := by
      obtain ⟨B1, hB1⟩ := hf; obtain ⟨B2, hB2⟩ := hg
      exact ⟨B1 + B2, fun n => le_trans (abs_sub _ _) (add_le_add (hB1 n) (hB2 n))⟩
    have hnorm : Summable (fun j : ℕ => ‖(1 / 2 : ℝ) ^ (j + 1) * (f (i + j) - g (i + j))‖) :=
      (summable_geom_half_mul_bounded hbd i).norm.congr fun j => by
        simp [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _)]
    have h1 : |∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * (f (i + j) - g (i + j))| ≤
        ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |f (i + j) - g (i + j)| := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _)] using
        norm_tsum_le_tsum_norm hnorm
    have hsum_δ : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * δ) :=
      summable_geom_half_mul_bounded ⟨|δ|, fun _ => le_rfl⟩ i
    have hsum_abs : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * |f (i + j) - g (i + j)|) :=
      hnorm.congr fun j => by simp [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _)]
    have h2 : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |f (i + j) - g (i + j)|) ≤
        ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * δ :=
      hsum_abs.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (hδ (i + j) (by omega)) (by positivity)) hsum_δ
    have h3 : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * δ) = δ := by
      have := A2_const δ hi; unfold A2 at this; rwa [if_neg (by omega)] at this
    linarith
  induction d with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact hA 1 le_rfl
    | succ k =>
      change |(K2 f (k + 1) + A2 f (k + 2)) / 2 - (K2 g (k + 1) + A2 g (k + 2)) / 2| ≤ δ
      have hrew : (K2 f (k + 1) + A2 f (k + 2)) / 2 - (K2 g (k + 1) + A2 g (k + 2)) / 2 =
          (K2 f (k + 1) - K2 g (k + 1)) / 2 + (A2 f (k + 2) - A2 g (k + 2)) / 2 := by ring
      rw [hrew]
      have h1 := ih (by omega); have h2 := hA (k + 2) (by omega)
      have := abs_add_le ((K2 f (k + 1) - K2 g (k + 1)) / 2) ((A2 f (k + 2) - A2 g (k + 2)) / 2)
      rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith

/-- `KTriple` is non-expansive in `ℓ^∞`: if `|f a b - g a b| ≤ δ` for all `a, b ≥ 1`,
then `|KTriple f i j - KTriple g i j| ≤ δ`. -/
private lemma abs_KTriple_sub_le {f g : ℕ → ℕ → ℝ} (hf : TableBounded f) (hg : TableBounded g)
    {δ : ℝ} (hδ : ∀ a b, 1 ≤ a → 1 ≤ b → |f a b - g a b| ≤ δ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    |KTriple f i j - KTriple g i j| ≤ δ := by
  have h1 : ∀ a b, 1 ≤ a → 1 ≤ b → f a b ≤ g a b + δ := fun a b ha hb => by
    have := (abs_le.mp (hδ a b ha hb)).2; linarith
  have h2 : ∀ a b, 1 ≤ a → 1 ≤ b → g a b ≤ f a b + δ := fun a b ha hb => by
    have := (abs_le.mp (hδ a b ha hb)).1; linarith
  have hbd_c : TableBounded (fun _ _ => δ) := ⟨|δ|, fun _ _ _ _ => le_rfl⟩
  have hbd_gδ : TableBounded (fun a b => g a b + δ) := by
    obtain ⟨B, hB⟩ := hg; exact ⟨B + |δ|, fun a b ha hb => le_trans (abs_add_le _ _) (add_le_add (hB a b ha hb) le_rfl)⟩
  have hbd_fδ : TableBounded (fun a b => f a b + δ) := by
    obtain ⟨B, hB⟩ := hf; exact ⟨B + |δ|, fun a b ha hb => le_trans (abs_add_le _ _) (add_le_add (hB a b ha hb) le_rfl)⟩
  have hu1 := KTriple_mono hf hbd_gδ h1 hi hj
  have hu2 := KTriple_mono hg hbd_fδ h2 hi hj
  rw [KTriple_add hg hbd_c, KTriple_const δ hi hj] at hu1
  rw [KTriple_add hf hbd_c, KTriple_const δ hi hj] at hu2
  rw [abs_le]; constructor <;> linarith

/-- Uniform positive lower bound on `K2 w d` when `w ≥ 0` and `w d = 1` for `d > r`. -/
private lemma K2_unif_lower {r : ℕ} {w : ℕ → ℝ} (hnn : ∀ d, 1 ≤ d → 0 ≤ w d)
    (h1 : ∀ d, r < d → w d = 1) (hbdd : ∃ B, ∀ n, |w n| ≤ B) :
    ∀ d, 1 ≤ d → (1 / 2 : ℝ) ^ (r + 2) ≤ K2 w d := by
  have hA2 : ∀ i, 1 ≤ i → (1 / 2 : ℝ) ^ (r + 2) ≤ A2 w i := by
    intro i hi
    unfold A2; rw [if_neg (by omega)]
    have hsum := summable_geom_half_mul_bounded hbdd i
    have hterm : (1 / 2 : ℝ) ^ (r + 1 + 1) * w (i + (r + 1)) ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * w (i + j) :=
      hsum.le_tsum (r + 1) fun j _ => mul_nonneg (by positivity) (hnn (i + j) (by omega))
    rw [h1 (i + (r + 1)) (by omega), mul_one] at hterm
    exact hterm
  intro d hd
  induction d with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact hA2 1 le_rfl
    | succ k =>
      change (K2 w (k + 1) + A2 w (k + 2)) / 2 ≥ (1 / 2 : ℝ) ^ (r + 2)
      linarith [ih (by omega), hA2 (k + 2) (by omega)]

/-- Uniform positive lower bound on `KTripleT W a b` when `W ≥ 0`, `W i j = w_pair j` for `i > r`,
and `W` is bounded. -/
private lemma KTripleT_unif_lower {r : ℕ} {W : ℕ → ℕ → ℝ}
    (hnn : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ W i j)
    (hsep_i : ∀ i j, r < i → 1 ≤ j → W i j = w_pair j)
    (hbdd : TableBounded W) :
    ∀ a b, 1 ≤ a → 1 ≤ b → (1 / 2 : ℝ) ^ (r + 10) ≤ KTripleT W a b := by
  let f := tableRev W
  have hf_bdd : TableBounded f := by
    obtain ⟨B, hB⟩ := hbdd; exact ⟨B, fun i j hi hj => hB j i hj hi⟩
  have hf_nn : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ f i j := fun i j hi hj => hnn j i hj hi
  have hg_nn : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ gTriple f i j := fun i j hi hj => by
    have := gTriple_mono ⟨0, fun _ _ _ _ => by simp⟩ hf_bdd hf_nn hi hj
    simpa [gTriple_const 0 hi hj] using this
  have hu_nn : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ uTriple f i j := fun i j hi hj => by
    have := uTriple_mono ⟨0, fun _ _ _ _ => by simp⟩ hf_bdd hf_nn hi hj
    simpa [uTriple_const 0 hi hj] using this
  have hK_nn : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ KTriple f i j := fun i j hi hj => by
    have := KTriple_mono ⟨0, fun _ _ _ _ => by simp⟩ hf_bdd hf_nn hi hj
    simpa [KTriple_const 0 hi hj] using this
  have ⟨hw1, _, _, _, _, _, hw6⟩ := w_pair_values
  have hg_lb : ∀ i j, (i = 1 ∨ 6 ≤ i) → 1 ≤ j → (1 / 2 : ℝ) ^ (r + 2) ≤ gTriple f i j := by
    intro i j hi hj
    have hi1 : 1 ≤ i := by rcases hi with rfl | h <;> omega
    unfold gTriple; rw [if_neg (by omega)]
    have hsum := summable_gTriple hf_bdd hi1 hj
    have hterm : (1 / 2 : ℝ) ^ (r + 1 + 1) * f i (j + (r + 1)) ≤
        ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * f i (j + d) :=
      hsum.le_tsum (r + 1) fun d _ => mul_nonneg (by positivity) (hf_nn i (j + d) hi1 (by omega))
    have hf_ge1 : 1 ≤ f i (j + (r + 1)) := by
      dsimp only [f, tableRev]; rw [hsep_i (j + (r + 1)) i (by omega) hi1]
      rcases hi with rfl | h6
      · linarith
      · rw [hw6 i h6]
    calc (1 / 2 : ℝ) ^ (r + 2) = (1 / 2 : ℝ) ^ (r + 1 + 1) * 1 := by ring
      _ ≤ (1 / 2 : ℝ) ^ (r + 1 + 1) * f i (j + (r + 1)) := mul_le_mul_of_nonneg_left hf_ge1 (by positivity)
      _ ≤ _ := hterm
  have hu_lb : ∀ i j, (i = 1 ∨ 6 ≤ i) → 1 ≤ j → (1 / 2 : ℝ) ^ (r + 3) ≤ uTriple f i j := by
    intro i j hi hj
    have hi1 : 1 ≤ i := by rcases hi with rfl | h <;> omega
    cases j with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        change (1 / 2 : ℝ) ^ (r + 3) ≤ (gTriple f i 1 + gTriple f (i + 1) 1) / 2
        have h1 := hg_lb i 1 hi le_rfl
        have h2 := hg_nn (i + 1) 1 (by omega) le_rfl
        rw [pow_succ]; linarith
      | succ k =>
        change (1 / 2 : ℝ) ^ (r + 3) ≤ (gTriple f i (k + 2) + uTriple f (i + 1) (k + 1)) / 2
        have h1 := hg_lb i (k + 2) hi (by omega)
        have h2 := hu_nn (i + 1) (k + 1) (by omega) (by omega)
        rw [pow_succ]; linarith
  have hK1_lb : ∀ j, 1 ≤ j → (1 / 2 : ℝ) ^ (r + 4) ≤ KTriple f 1 j := by
    intro j hj
    cases j with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        change (1 / 2 : ℝ) ^ (r + 4) ≤ (uTriple f 1 1 + gTriple f 1 1) / 2
        have h1 := hu_lb 1 1 (Or.inl rfl) le_rfl
        have h2 := hg_nn 1 1 le_rfl le_rfl
        rw [pow_succ]; linarith
      | succ k =>
        change (1 / 2 : ℝ) ^ (r + 4) ≤ (uTriple f 1 (k + 2) + uTriple f 1 (k + 1)) / 2
        have h1 := hu_lb 1 (k + 2) (Or.inl rfl) (by omega)
        have h2 := hu_nn 1 (k + 1) le_rfl (by omega)
        rw [pow_succ]; linarith
  have hK_step : ∀ i j, 1 ≤ i → 1 ≤ j → (1 / 2 : ℝ) * KTriple f i j ≤ KTriple f (i + 1) j := by
    intro i j hi hj
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    change (1 / 2 : ℝ) * KTriple f (m + 1) j ≤ (KTriple f (m + 1) j + uTriple f (m + 2) j) / 2
    linarith [hu_nn (m + 2) j (by omega) hj]
  intro a b ha hb
  change (1 / 2 : ℝ) ^ (r + 10) ≤ KTriple f b a
  by_cases hb6 : 6 ≤ b
  · obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
    change (1 / 2 : ℝ) ^ (r + 10) ≤ (KTriple f (m + 1) a + uTriple f (m + 2) a) / 2
    have h1 := hu_lb (m + 2) a (Or.inr hb6) ha
    have h2 := hK_nn (m + 1) a (by omega) ha
    have hpow : (1 / 2 : ℝ) ^ (r + 10) ≤ (1 / 2 : ℝ) ^ (r + 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 : (1 / 2 : ℝ) ^ (r + 4) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (r + 3) := by
      rw [show r + 4 = (r + 3) + 1 by omega, pow_succ']
    linarith
  · have hstep_n : ∀ k, 1 ≤ k → k ≤ 5 → (1 / 2 : ℝ) ^ (r + 4 + (k - 1)) ≤ KTriple f k a := by
      intro k hk1 hk5
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hK1_lb a ha
        | succ n =>
          have h1 := ih (by omega) (by omega)
          have h2 := hK_step (n + 1) a (by omega) ha
          have hrew : (1 / 2 : ℝ) ^ (r + 4 + (n + 1 + 1 - 1)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (r + 4 + (n + 1 - 1)) := by
            rw [show r + 4 + (n + 1 + 1 - 1) = (r + 4 + (n + 1 - 1)) + 1 by omega, pow_succ']
          linarith
    have hpow : (1 / 2 : ℝ) ^ (r + 10) ≤ (1 / 2 : ℝ) ^ (r + 4 + (b - 1)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact le_trans hpow (hstep_n b hb (by omega))

/-- Non-constancy of `patCell L' u` whenever `u 0 = true` and `τ < L'`. -/
private lemma patCell_ne_false {L' τ : ℕ} (hτ : 1 ≤ τ) (hL : τ < L')
    (u : Fin τ → Bool) (hu0 : u ⟨0, hτ⟩ = true) :
    (fun _ : Fin (6 * L') => false) ≠ patCell L' u := by
  intro heq
  have h := congrFun heq ⟨3 * L', by omega⟩
  dsimp only [patCell] at h
  rw [dif_pos ⟨le_rfl, by omega⟩] at h
  have h0 : (⟨3 * L' - 3 * L', by omega⟩ : Fin τ) = ⟨0, hτ⟩ := Fin.ext (by simp)
  rw [h0, hu0] at h
  exact Bool.noConfusion h

/-- `innerPat L' singletonWord = oneVec ⟨L', _⟩`. -/
private lemma innerPat_singleton {L' : ℕ} (hL : 1 < L') :
    innerPat L' singletonWord = oneVec ⟨L', by omega⟩ := by
  funext i; unfold innerPat oneVec singletonWord
  by_cases h : L' ≤ i.1 ∧ i.1 < L' + 1
  · rw [dif_pos h]; symm; simp only [decide_eq_true_eq]; exact Fin.ext (by dsimp only; omega)
  · rw [dif_neg h]; symm; simp only [decide_eq_false_iff_not]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega

/-- `innerPat L' (pairWord d) = pairVec ⟨L', _⟩ ⟨L' + d, _⟩`. -/
private lemma innerPat_pair {L' d : ℕ} (hd : 1 ≤ d) (hL : d + 1 < L') :
    innerPat L' (pairWord d) = pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩ := by
  funext i; unfold innerPat pairVec pairWord
  by_cases h : L' ≤ i.1 ∧ i.1 < L' + (d + 1)
  · rw [dif_pos h]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · rintro (h0 | hd'); · left; exact Fin.ext (by dsimp only; omega)
      · right; exact Fin.ext (by dsimp only; omega)
    · rintro (h0 | hd')
      · left; have := congrArg Fin.val h0; dsimp only at this; omega
      · right; have := congrArg Fin.val hd'; dsimp only at this; omega
  · rw [dif_neg h]; symm; simp only [decide_eq_false_iff_not, not_or]
    constructor <;> (intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)

/-- `innerPat L' (tripleWord i j) = tripleVec ⟨L', _⟩ ⟨L' + i, _⟩ ⟨L' + i + j, _⟩`. -/
private lemma innerPat_triple {L' i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hL : i + j + 1 < L') :
    innerPat L' (tripleWord i j) = tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩ := by
  funext t; unfold innerPat tripleVec tripleWord
  by_cases h : L' ≤ t.1 ∧ t.1 < L' + (i + j + 1)
  · rw [dif_pos h]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · rintro (h0 | hi' | hij')
      · left; exact Fin.ext (by dsimp only; omega)
      · right; left; exact Fin.ext (by dsimp only; omega)
      · right; right; exact Fin.ext (by dsimp only; omega)
    · rintro (h0 | hi' | hij')
      · left; have := congrArg Fin.val h0; dsimp only at this; omega
      · right; left; have := congrArg Fin.val hi'; dsimp only at this; omega
      · right; right; have := congrArg Fin.val hij'; dsimp only at this; omega
  · rw [dif_neg h]; symm; simp only [decide_eq_false_iff_not, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> (intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)

/-! ### 2. Bijections for `GoodInt L' s` (`s = 1, 2, 3`) and Zero-Padding -/

/-- Zero-padding both input and output from `Fin (2 * L')` to `Fin (3 * L')` preserves
`trapdoorTransProb false · · false`. -/
private lemma trapdoorTransProb_zero_pad' {L' : ℕ} (x y : Fin (2 * L') → Bool) :
    trapdoorTransProb false x y false =
    trapdoorTransProb false
      (fun i : Fin (3 * L') => if h : i.1 < 2 * L' then x ⟨i.1, h⟩ else false)
      (fun i : Fin (3 * L') => if h : i.1 < 2 * L' then y ⟨i.1, h⟩ else false) false := by
  have hstep : ∀ (T : ℕ) (x y : Fin T → Bool),
      trapdoorTransProb false x y false =
      trapdoorTransProb false
        (fun i : Fin (T + 1) => if h : i.1 < T then x ⟨i.1, h⟩ else false)
        (fun i : Fin (T + 1) => if h : i.1 < T then y ⟨i.1, h⟩ else false) false := by
    intro T x y
    rw [trapdoorTransProb_rev, trapdoorTransProb_rev (T := T + 1), trapdoorTransProb_succ, Fintype.sum_bool]
    have htab := stepTransProb_table
    have hx0 : vecRev (fun i : Fin (T + 1) => if h : i.1 < T then x ⟨i.1, h⟩ else false) 0 = false := by
      unfold vecRev; dsimp only; rw [dif_neg]; simp [Fin.rev]
    have hy0 : vecRev (fun i : Fin (T + 1) => if h : i.1 < T then y ⟨i.1, h⟩ else false) 0 = false := by
      unfold vecRev; dsimp only; rw [dif_neg]; simp [Fin.rev]
    have htx : Fin.tail (vecRev (fun i : Fin (T + 1) => if h : i.1 < T then x ⟨i.1, h⟩ else false)) = vecRev x := by
      funext i; unfold Fin.tail vecRev; dsimp only
      have hi := i.2
      rw [dif_pos (by simp [Fin.val_rev]; omega)]
      congr 1; exact Fin.ext (by simp [Fin.val_rev])
    have hty : Fin.tail (vecRev (fun i : Fin (T + 1) => if h : i.1 < T then y ⟨i.1, h⟩ else false)) = vecRev y := by
      funext i; unfold Fin.tail vecRev; dsimp only
      have hi := i.2
      rw [dif_pos (by simp [Fin.val_rev]; omega)]
      congr 1; exact Fin.ext (by simp [Fin.val_rev])
    rw [hx0, hy0, htx, hty, htab.2.1, htab.1]; ring
  have hiter : ∀ k : ℕ, ∀ (x y : Fin (2 * L') → Bool),
      trapdoorTransProb false x y false =
      trapdoorTransProb false
        (fun i : Fin (2 * L' + k) => if h : i.1 < 2 * L' then x ⟨i.1, h⟩ else false)
        (fun i : Fin (2 * L' + k) => if h : i.1 < 2 * L' then y ⟨i.1, h⟩ else false) false := by
    intro k; induction k with
    | zero => intro x y; congr 1 <;> (funext i; simp [i.2])
    | succ k ihk =>
      intro x y
      rw [ihk x y, hstep (2 * L' + k)]
      congr 1 <;> (funext i; dsimp only; by_cases h1 : i.1 < 2 * L' + k <;> by_cases h2 : i.1 < 2 * L' <;> simp [h1, h2]; omega)
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u v : Fin n₁ → Bool),
      trapdoorTransProb false u v false =
      trapdoorTransProb false (fun i : Fin n₂ => u ⟨i.1, by omega⟩) (fun i : Fin n₂ => v ⟨i.1, by omega⟩) false := by
    rintro n₁ _ rfl u v; rfl
  rw [hiter L' x y, hcast (show 2 * L' + L' = 3 * L' by omega)]

/-- `countOnes y = (Finset.univ.filter (fun t => y t = true)).card`. -/
private lemma countOnes_eq_card_filter {T : ℕ} (y : Fin T → Bool) :
    countOnes y = (Finset.univ.filter (fun t : Fin T => y t = true)).card := by
  unfold countOnes
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => by cases y t <;> simp [boolNat]

/-- For `s = 1`, summing over `GoodInt L' 1` equals summing over `q ∈ [L', 2L')` with `oneVec q`. -/
private lemma sum_goodInt_singleton {L' : ℕ} (f : (Fin (3 * L') → Bool) → ℝ) :
    (∑ yInt : GoodInt L' 1, f yInt.1) =
      ∑ q : Fin (3 * L'), if L' ≤ q.1 ∧ q.1 < 2 * L' then f (oneVec q) else 0 := by
  symm; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun q hq =>
      ⟨oneVec q,
        by
          rw [countOnes_eq_card_filter]
          have : Finset.univ.filter (fun t : Fin (3 * L') => oneVec q t = true) = {q} := by
            ext t; simp [oneVec]
          rw [this, Finset.card_singleton],
        fun t ht => by
          have hq' := (Finset.mem_filter.mp hq).2
          unfold oneVec; simp only [decide_eq_false_iff_not]
          intro h; have := congrArg Fin.val h; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun q₁ _ q₂ _ h => by
      have h1 := congrFun (congrArg Subtype.val h) q₁
      simp [oneVec] at h1; exact h1)
    (fun yInt _ => by
      have hcard : (Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true)).card = 1 := by
        rw [← countOnes_eq_card_filter]; exact yInt.2.1
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
      have hqt : yInt.1 q = true := by
        have : q ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) := by rw [hq]; simp
        exact (Finset.mem_filter.mp this).2
      have hq_range : L' ≤ q.1 ∧ q.1 < 2 * L' := by
        by_contra hnot
        have h0 := yInt.2.2 q (by omega)
        rw [h0] at hqt; exact Bool.noConfusion hqt
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_range⟩, Subtype.ext ?_⟩
      funext t; unfold oneVec
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      have hmem : t ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) ↔ t = q := by
        rw [hq, Finset.mem_singleton]
      simpa using hmem.symm)
    (fun _ _ => rfl)

/-- For `s = 2`, summing over `GoodInt L' 2` equals summing over `L' ≤ q₁ < q₂ < 2L'` with `pairVec q₁ q₂`. -/
private lemma sum_goodInt_pair {L' : ℕ} (f : (Fin (3 * L') → Bool) → ℝ) :
    (∑ yInt : GoodInt L' 2, f yInt.1) =
      ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then f (pairVec q₁ q₂) else 0 := by
  symm; rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_bij (fun pq hpq =>
      ⟨pairVec pq.1 pq.2,
        by
          have h := (Finset.mem_filter.mp hpq).2
          rw [countOnes_eq_card_filter]
          have : Finset.univ.filter (fun t : Fin (3 * L') => pairVec pq.1 pq.2 t = true) = {pq.1, pq.2} := by
            ext t; simp [pairVec]
          rw [this, Finset.card_pair (fun heq => by have := congrArg Fin.val heq; omega)],
        fun t ht => by
          have h := (Finset.mem_filter.mp hpq).2
          unfold pairVec; simp only [decide_eq_false_iff_not, not_or]
          constructor <;> (intro heq; have := congrArg Fin.val heq; omega)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun pq₁ h1 pq₂ h2 heq => by
      have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp h2).2
      have hv := congrArg Subtype.val heq
      have h1a := congrFun hv pq₁.1; have h1b := congrFun hv pq₁.2
      have h2a := congrFun hv pq₂.1; have h2b := congrFun hv pq₂.2
      simp [pairVec] at h1a h1b h2a h2b
      have h1a' : pq₁.1 = pq₂.1 ∨ pq₁.1 = pq₂.2 := by tauto
      have h1b' : pq₁.2 = pq₂.1 ∨ pq₁.2 = pq₂.2 := by tauto
      have hlt1 := ha.2.1; have hlt2 := hb.2.1
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
        (rcases h1a' with h | h <;> rcases h1b' with h' | h' <;>
          (have hv1 := congrArg Fin.val h; have hv2 := congrArg Fin.val h'; omega)))
    (fun yInt _ => by
      have hcard : (Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true)).card = 2 := by
        rw [← countOnes_eq_card_filter]; exact yInt.2.1
      obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
      have hmem_t : ∀ t, yInt.1 t = true ↔ t = a ∨ t = b := fun t => by
        have : t ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) ↔ t = a ∨ t = b := by
          rw [hset]; simp
        simpa using this
      have hrange : ∀ t, yInt.1 t = true → L' ≤ t.1 ∧ t.1 < 2 * L' := fun t ht => by
        by_contra hnot; have h0 := yInt.2.2 t (by omega); rw [h0] at ht; exact Bool.noConfusion ht
      have ha_r := hrange a ((hmem_t a).mpr (Or.inl rfl))
      have hb_r := hrange b ((hmem_t b).mpr (Or.inr rfl))
      have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_r.1, hlt, hb_r.2⟩, Subtype.ext ?_⟩
        funext t; unfold pairVec; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact (hmem_t t).symm
      · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_r.1, hgt, ha_r.2⟩, Subtype.ext ?_⟩
        funext t; unfold pairVec; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        rw [hmem_t t]; exact or_comm)
    (fun _ _ => rfl)

/-- For `s = 3`, summing over `GoodInt L' 3` equals summing over `L' ≤ q₁ < q₂ < q₃ < 2L'`
with `tripleVec q₁ q₂ q₃`. -/
private lemma sum_goodInt_triple {L' : ℕ} (f : (Fin (3 * L') → Bool) → ℝ) :
    (∑ yInt : GoodInt L' 3, f yInt.1) =
      ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then f (tripleVec q₁ q₂ q₃) else 0 := by
  symm
  have hprod : (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then f (tripleVec q₁ q₂ q₃) else 0) =
      ∑ p : Fin (3 * L') × Fin (3 * L') × Fin (3 * L'),
        if L' ≤ p.1.1 ∧ p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 ∧ p.2.2.1 < 2 * L'
        then f (tripleVec p.1 p.2.1 p.2.2) else 0 := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun q₁ _ => by rw [Fintype.sum_prod_type]
  rw [hprod, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p hp =>
      ⟨tripleVec p.1 p.2.1 p.2.2,
        by
          have h := (Finset.mem_filter.mp hp).2
          rw [countOnes_eq_card_filter]
          have : Finset.univ.filter (fun t : Fin (3 * L') => tripleVec p.1 p.2.1 p.2.2 t = true) =
              {p.1, p.2.1, p.2.2} := by ext t; simp [tripleVec, or_assoc]
          rw [this, Finset.card_insert_of_notMem, Finset.card_pair]
          · intro heq; have := congrArg Fin.val heq; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor <;> (intro heq; have := congrArg Fin.val heq; omega),
        fun t ht => by
          have h := (Finset.mem_filter.mp hp).2
          unfold tripleVec; simp only [decide_eq_false_iff_not, not_or]
          refine ⟨?_, ?_, ?_⟩ <;> (intro heq; have := congrArg Fin.val heq; omega)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun p₁ h1 p₂ h2 heq => by
      have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp h2).2
      have hv := congrArg Subtype.val heq
      have hm1 := congrFun hv p₁.1; have hm2 := congrFun hv p₁.2.1; have hm3 := congrFun hv p₁.2.2
      simp [tripleVec] at hm1 hm2 hm3
      have ha1 := ha.2.1; have ha2 := ha.2.2.1; have hb1 := hb.2.1; have hb2 := hb.2.2.1
      have hval : p₁.1.1 = p₂.1.1 ∧ p₁.2.1.1 = p₂.2.1.1 ∧ p₁.2.2.1 = p₂.2.2.1 := by
        rcases hm1 with h1' | h1' | h1' <;> rcases hm2 with h2' | h2' | h2' <;>
          rcases hm3 with h3' | h3' | h3' <;>
          (have hv1 := congrArg Fin.val h1'; have hv2 := congrArg Fin.val h2'; have hv3 := congrArg Fin.val h3'; omega)
      exact Prod.ext (Fin.ext hval.1) (Prod.ext (Fin.ext hval.2.1) (Fin.ext hval.2.2)))
    (fun yInt _ => by
      have hcard : (Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true)).card = 3 := by
        rw [← countOnes_eq_card_filter]; exact yInt.2.1
      obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard
      have hmem_t : ∀ t, yInt.1 t = true ↔ t = a ∨ t = b ∨ t = c := fun t => by
        have : t ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) ↔ t = a ∨ t = b ∨ t = c := by
          rw [hset]; simp [or_assoc]
        simpa using this
      have hrange : ∀ t, yInt.1 t = true → L' ≤ t.1 ∧ t.1 < 2 * L' := fun t ht => by
        by_contra hnot; have h0 := yInt.2.2 t (by omega); rw [h0] at ht; exact Bool.noConfusion ht
      have ha_r := hrange a ((hmem_t a).mpr (Or.inl rfl))
      have hb_r := hrange b ((hmem_t b).mpr (Or.inr (Or.inl rfl)))
      have hc_r := hrange c ((hmem_t c).mpr (Or.inr (Or.inr rfl)))
      have h_sort : ∃ x y z : Fin (3 * L'),
          L' ≤ x.1 ∧ x.1 < y.1 ∧ y.1 < z.1 ∧ z.1 < 2 * L' ∧
          ∀ t, (t = x ∨ t = y ∨ t = z) ↔ t = a ∨ t = b ∨ t = c := by
        have h1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        have h2 : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
        have h3 : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
        rcases lt_or_gt_of_ne h1 with hab' | hba' <;>
          rcases lt_or_gt_of_ne h2 with hac' | hca' <;>
          rcases lt_or_gt_of_ne h3 with hbc' | hcb'
        · exact ⟨a, b, c, ha_r.1, hab', hbc', hc_r.2, fun t => by tauto⟩
        · exact ⟨a, c, b, ha_r.1, hac', hcb', hb_r.2, fun t => by tauto⟩
        · omega
        · exact ⟨c, a, b, hc_r.1, hca', hab', hb_r.2, fun t => by tauto⟩
        · exact ⟨b, a, c, hb_r.1, hba', hac', hc_r.2, fun t => by tauto⟩
        · omega
        · exact ⟨b, c, a, hb_r.1, hbc', hca', ha_r.2, fun t => by tauto⟩
        · exact ⟨c, b, a, hc_r.1, hcb', hba', ha_r.2, fun t => by tauto⟩
      obtain ⟨x, y, z, hx, hxy, hyz, hz, heqv⟩ := h_sort
      refine ⟨(x, y, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxy, hyz, hz⟩, Subtype.ext ?_⟩
      funext t; unfold tripleVec; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      rw [hmem_t t]; exact heqv t)
    (fun _ _ => rfl)

/-- Summing a nonnegative function over `GoodInt L' s` is at most summing over all `Fin (3 * L') → Bool`. -/
private lemma sum_goodInt_le_univ {L' s : ℕ} (f : (Fin (3 * L') → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ yInt : GoodInt L' s, f yInt.1) ≤ ∑ y : Fin (3 * L') → Bool, f y := by
  have h1 : (∑ yInt : GoodInt L' s, f yInt.1) = ∑ y ∈ Finset.univ.filter (IsGoodInt L' s), f y :=
    (Finset.sum_subtype (Finset.univ.filter (IsGoodInt L' s)) (fun _ => by simp) f).symm
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- Pair expectation over `L' ≤ q₁ < q₂ < 2L'` inside `Fin (3 * L')` approximates `K2 f d`
to within `2 * M * (1 / 2)^(L' - d)`. -/
private lemma pair_goodInt_expect_approx {L' d : ℕ} (hd1 : 1 ≤ d) (hdL : d < L')
    (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ k, |f k| ≤ M) :
    |(∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
          trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * f (q₂.1 - q₁.1)
        else 0) - K2 f d| ≤ 2 * M * (1 / 2 : ℝ) ^ (L' - d) := by
  have h2L := trapdoorTransProb_pair_expect_approx (T := 2 * L') ⟨L', by omega⟩ ⟨L' + d, by omega⟩
    (by dsimp only; omega) f M hM hf
  have hsub : 2 * L' - (L' + d) = L' - d := by omega
  have hsub2 : L' + d - L' = d := by omega
  rw [hsub, hsub2] at h2L
  have hq1_ge : ∀ (q₁ q₂ : Fin (2 * L')), q₁.1 < L' →
      trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false = 0 := by
    intro q₁ q₂ hlt; unfold trapdoorTransProb; refine Finset.sum_eq_zero fun c _ => if_neg ?_
    rintro ⟨hout, _⟩
    have hst0 : ∀ (k : ℕ) (hk : k ≤ q₁.1),
        stateAt false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) c ⟨k, by omega⟩ = false := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have h1 : (⟨k + 1, by omega⟩ : Fin (2 * L' + 1)) = (⟨k, by omega⟩ : Fin (2 * L')).succ := rfl
        rw [h1, stateAt_succ, show (⟨k, by omega⟩ : Fin (2 * L')).castSucc = ⟨k, by omega⟩ from rfl, ihk (by omega)]
        have hx0 : pairVec (⟨L', by omega⟩ : Fin (2 * L')) ⟨L' + d, by omega⟩ ⟨k, by omega⟩ = false := by
          unfold pairVec; simp only [decide_eq_false_iff_not, not_or]
          constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        rw [hx0]; cases c _ <;> rfl
    have hout_f : trapdoorOut false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) c q₁ = false := by
      unfold trapdoorOut; rw [show q₁.castSucc = ⟨q₁.1, by omega⟩ from rfl, hst0 q₁.1 le_rfl]
      have hx0 : pairVec (⟨L', by omega⟩ : Fin (2 * L')) ⟨L' + d, by omega⟩ q₁ = false := by
        unfold pairVec; simp only [decide_eq_false_iff_not, not_or]
        constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      rw [hx0]; cases c q₁ <;> rfl
    have hout_t : trapdoorOut false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) c q₁ = true := by
      rw [hout]; simp [pairVec]
    rw [hout_f] at hout_t; exact Bool.noConfusion hout_t
  have hpad : ∀ (q₁ q₂ : Fin (2 * L')),
      trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false =
      trapdoorTransProb false (pairVec (⟨L', by omega⟩ : Fin (3 * L')) ⟨L' + d, by omega⟩)
        (pairVec ⟨q₁.1, by omega⟩ ⟨q₂.1, by omega⟩) false := by
    intro q₁ q₂; rw [trapdoorTransProb_zero_pad']
    congr 1
    · funext i; unfold pairVec; split_ifs with hi
      · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor <;> (rintro (h | h) <;> [left; right] <;> exact Fin.ext (by have := congrArg Fin.val h; omega))
      · symm; simp only [decide_eq_false_iff_not, not_or]
        constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · funext i; unfold pairVec; split_ifs with hi
      · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor <;> (rintro (h | h) <;> [left; right] <;> exact Fin.ext (by have := congrArg Fin.val h; omega))
      · symm; simp only [decide_eq_false_iff_not, not_or]
        constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hsum_eq : (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
          trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * f (q₂.1 - q₁.1)
        else 0) =
      ∑ q₁ : Fin (2 * L'), ∑ q₂ : Fin (2 * L'),
        if q₁.1 < q₂.1 then
          trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * f (q₂.1 - q₁.1)
        else 0 := by
    trans (∑ q₁ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
        ∑ q₂ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
          if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 then
            trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * f (q₂.1 - q₁.1)
          else 0)
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_filter]
      by_cases h1 : q₁.1 < 2 * L'
      · rw [if_pos h1]; refine Finset.sum_congr rfl fun q₂ _ => by by_cases h2 : q₂.1 < 2 * L' <;> simp [h2]
      · rw [if_neg h1]; exact Finset.sum_eq_zero fun q₂ _ => if_neg (by omega)
    · refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₁ hq1 => ?_
      refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₂ hq2 => ?_
      rw [hpad]
      have h1_eq : (⟨(⟨q₁.1, (Finset.mem_filter.mp hq1).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₁ := Fin.ext rfl
      have h2_eq : (⟨(⟨q₂.1, (Finset.mem_filter.mp hq2).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₂ := Fin.ext rfl
      rw [h1_eq, h2_eq]
      by_cases hlt : q₁.1 < q₂.1
      · by_cases hL1 : L' ≤ q₁.1
        · rw [if_pos ⟨hL1, hlt⟩, if_pos hlt]
        · rw [if_neg (fun h => hL1 h.1), if_pos hlt]
          have h0 := hq1_ge ⟨q₁.1, (Finset.mem_filter.mp hq1).2⟩ ⟨q₂.1, (Finset.mem_filter.mp hq2).2⟩ (by dsimp only; omega)
          rw [hpad, h1_eq, h2_eq] at h0; rw [h0, zero_mul]
      · rw [if_neg (fun h => hlt h.2), if_neg hlt]
  rw [hsum_eq]; exact h2L

/-- Triple expectation over `L' ≤ q₁ < q₂ < q₃ < 2L'` inside `Fin (3 * L')` approximates
`KTriple f i j` to within `4 * M * (1 / 2)^(L' - i - j)`. -/
private lemma triple_goodInt_expect_approx {L' i j : ℕ} (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hijL : i + j < L')
    (f : ℕ → ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ a b, |f a b| ≤ M) :
    |(∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
          trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
            (tripleVec q₁ q₂ q₃) false * f (q₂.1 - q₁.1) (q₃.1 - q₂.1)
        else 0) - KTriple f i j| ≤ 4 * M * (1 / 2 : ℝ) ^ (L' - i - j) := by
  have h2L := trapdoorTransProb_triple_expect_approx (T := 2 * L')
    ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩
    (by dsimp only; omega) (by dsimp only; omega) f M hM hf
  have hsub : 2 * L' - (L' + i + j) = L' - i - j := by omega
  have hsub1 : L' + i - L' = i := by omega
  have hsub2 : L' + i + j - (L' + i) = j := by omega
  rw [hsub, hsub1, hsub2] at h2L
  have hq1_ge : ∀ (q₁ q₂ q₃ : Fin (2 * L')), q₁.1 < L' →
      trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
        (tripleVec q₁ q₂ q₃) false = 0 := by
    intro q₁ q₂ q₃ hlt; unfold trapdoorTransProb; refine Finset.sum_eq_zero fun c _ => if_neg ?_
    rintro ⟨hout, _⟩
    have hst0 : ∀ (k : ℕ) (hk : k ≤ q₁.1),
        stateAt false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) c ⟨k, by omega⟩ = false := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have h1 : (⟨k + 1, by omega⟩ : Fin (2 * L' + 1)) = (⟨k, by omega⟩ : Fin (2 * L')).succ := rfl
        rw [h1, stateAt_succ, show (⟨k, by omega⟩ : Fin (2 * L')).castSucc = ⟨k, by omega⟩ from rfl, ihk (by omega)]
        have hx0 : tripleVec (⟨L', by omega⟩ : Fin (2 * L')) ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩ ⟨k, by omega⟩ = false := by
          unfold tripleVec; simp only [decide_eq_false_iff_not, not_or]
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        rw [hx0]; cases c _ <;> rfl
    have hout_f : trapdoorOut false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) c q₁ = false := by
      unfold trapdoorOut; rw [show q₁.castSucc = ⟨q₁.1, by omega⟩ from rfl, hst0 q₁.1 le_rfl]
      have hx0 : tripleVec (⟨L', by omega⟩ : Fin (2 * L')) ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩ q₁ = false := by
        unfold tripleVec; simp only [decide_eq_false_iff_not, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      rw [hx0]; cases c q₁ <;> rfl
    have hout_t : trapdoorOut false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) c q₁ = true := by
      rw [hout]; simp [tripleVec]
    rw [hout_f] at hout_t; exact Bool.noConfusion hout_t
  have hpad : ∀ (q₁ q₂ q₃ : Fin (2 * L')),
      trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
        (tripleVec q₁ q₂ q₃) false =
      trapdoorTransProb false (tripleVec (⟨L', by omega⟩ : Fin (3 * L')) ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
        (tripleVec ⟨q₁.1, by omega⟩ ⟨q₂.1, by omega⟩ ⟨q₃.1, by omega⟩) false := by
    intro q₁ q₂ q₃; rw [trapdoorTransProb_zero_pad']
    congr 1
    · funext t; unfold tripleVec; split_ifs with hi
      · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor
        · rintro (h | h | h)
          · left; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · right; left; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · right; right; exact Fin.ext (by have := congrArg Fin.val h; omega)
        · rintro (h | h | h)
          · left; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · right; left; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · right; right; exact Fin.ext (by have := congrArg Fin.val h; omega)
      · symm; simp only [decide_eq_false_iff_not, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · funext t; unfold tripleVec; split_ifs with hi
      · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor
        · rintro (h | h | h)
          · left; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · right; left; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · right; right; exact Fin.ext (by have := congrArg Fin.val h; omega)
        · rintro (h | h | h)
          · left; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · right; left; exact Fin.ext (by have := congrArg Fin.val h; omega)
          · right; right; exact Fin.ext (by have := congrArg Fin.val h; omega)
      · symm; simp only [decide_eq_false_iff_not, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hsum_eq : (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
        if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
          trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
            (tripleVec q₁ q₂ q₃) false * f (q₂.1 - q₁.1) (q₃.1 - q₂.1)
        else 0) =
      ∑ q₁ : Fin (2 * L'), ∑ q₂ : Fin (2 * L'), ∑ q₃ : Fin (2 * L'),
        if q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 then
          trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
            (tripleVec q₁ q₂ q₃) false * f (q₂.1 - q₁.1) (q₃.1 - q₂.1)
        else 0 := by
    trans (∑ q₁ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
        ∑ q₂ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
          ∑ q₃ ∈ Finset.univ.filter (fun q : Fin (3 * L') => q.1 < 2 * L'),
            if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 then
              trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                (tripleVec q₁ q₂ q₃) false * f (q₂.1 - q₁.1) (q₃.1 - q₂.1)
            else 0)
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_filter]
      by_cases h1 : q₁.1 < 2 * L'
      · rw [if_pos h1]; refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_filter]
        by_cases h2 : q₂.1 < 2 * L'
        · rw [if_pos h2]; refine Finset.sum_congr rfl fun q₃ _ => by by_cases h3 : q₃.1 < 2 * L' <;> simp [h3]
        · rw [if_neg h2]; exact Finset.sum_eq_zero fun q₃ _ => if_neg (by omega)
      · rw [if_neg h1]; exact Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun q₃ _ => if_neg (by omega)
    · refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₁ hq1 => ?_
      refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₂ hq2 => ?_
      refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin (2 * L')))
        (fun _ _ => Finset.mem_univ _) (fun q1 _ q2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩)
        fun q₃ hq3 => ?_
      rw [hpad]
      have h1_eq : (⟨(⟨q₁.1, (Finset.mem_filter.mp hq1).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₁ := Fin.ext rfl
      have h2_eq : (⟨(⟨q₂.1, (Finset.mem_filter.mp hq2).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₂ := Fin.ext rfl
      have h3_eq : (⟨(⟨q₃.1, (Finset.mem_filter.mp hq3).2⟩ : Fin (2 * L')).1, by omega⟩ : Fin (3 * L')) = q₃ := Fin.ext rfl
      rw [h1_eq, h2_eq, h3_eq]
      by_cases hlt : q₁.1 < q₂.1 ∧ q₂.1 < q₃.1
      · by_cases hL1 : L' ≤ q₁.1
        · rw [if_pos ⟨hL1, hlt⟩, if_pos hlt]
        · rw [if_neg (fun h => hL1 h.1), if_pos hlt]
          have h0 := hq1_ge ⟨q₁.1, (Finset.mem_filter.mp hq1).2⟩ ⟨q₂.1, (Finset.mem_filter.mp hq2).2⟩
            ⟨q₃.1, (Finset.mem_filter.mp hq3).2⟩ (by dsimp only; omega)
          rw [hpad, h1_eq, h2_eq, h3_eq] at h0; rw [h0, zero_mul]
      · rw [if_neg (fun h => hlt h.2), if_neg hlt]
  rw [hsum_eq]; exact h2L

/-! ### 3. Lemma 7 (Part 1): Singleton Optimality `a1 κ = 1 / 4` -/

set_option maxHeartbeats 800000 in
/-- **Lemma 7 (`lem:localvar`), weight `s = 1`**:
In any optimal stationary order-`r` Markov chain `(κ, π)` with `0 < π_ctx(0^r)` and `0 < p₀`,
the singleton zero-background relative probability satisfies `a1 κ = 1 / 4`. -/
theorem lemma_localvar_singleton {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π)
    (hopt : (markovStationaryProcess κ π hπ).statRate = C_TD)
    (hπ0 : 0 < (ctxMarginal π).pmf (zeroCtx r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) :
    a1 κ = 1 / 4 := by
  let p₀ := κ.stepProb (zeroCtx r) false
  let π₀ := (ctxMarginal π).pmf (zeroCtx r)
  have hp0_le : p₀ ≤ 1 := by dsimp only [p₀, MarkovKernel.stepProb]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [κ.nonneg (zeroCtx r)]
  have ha1_nn : 0 ≤ a1 κ := zeroBgRelProb_nonneg κ singletonWord
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_ext : (fun k : ℕ => if h : k < 1 then singletonWord ⟨k, h⟩ else false) = (fun t : ℕ => t == 0) := by
    funext k; by_cases hk : k = 0 <;> simp [hk, singletonWord]
  -- Step 1: Forward inequality for every `ε ∈ (0, 1/2)` gives `-log2 ((a1 κ + ε) / (1 - ε)) - 2 ≤ 0`.
  have hfwd_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 → -log2 ((a1 κ + ε) / (1 - ε)) - 2 ≤ 0 := by
    intro ε hε0 hε1
    -- For large `L'`, apply `localvar_forward_finite_ineq` with `p_bad = 2 * (1/2)^L'`!
    have hlim_mis : Filter.Tendsto (fun L' : ℕ =>
        |(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < 1 then singletonWord ⟨k, h⟩ else false) -
          beliefSeq (fun k => if h : k < 1 then singletonWord ⟨k, h⟩ else false) k|) - 2| +
          6 * (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) := by
      simp_rw [show ∀ k, (if h : k < 1 then singletonWord ⟨k, h⟩ else false) = (k == 0) from fun k => congrFun hu_ext k]
      have h1 : Filter.Tendsto (fun L' : ℕ =>
          (∑ k ∈ Finset.range (2 * L'), |boolToReal (k == 0) - beliefSeq (fun t => t == 0) k|) - 2)
          Filter.atTop (nhds 0) := by
        simpa using (excess_mismatch_singleton.comp (Filter.tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2 * n) (fun n => by dsimp only [id]; omega) Filter.tendsto_id)).sub_const 2
      have h2 : Filter.Tendsto (fun L' : ℕ => 6 * (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (6 : ℝ)
      simpa using h1.abs.add h2
    have hlim_pin : Filter.Tendsto (fun L' : ℕ =>
        (1 / (ε * Real.log 2)) *
          (2 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_lin_pow_mul_half_pow (1 + 2)).const_mul
        ((1 / (ε * Real.log 2)) * (2 * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀))
      rw [mul_zero] at h; exact h.congr fun L' => by ring
    have hlim_bad := tendsto_err_bad (c := ε * π₀) (p₀ := p₀) (C := 2)
      (mul_pos hε0 hπ0) hp0 hp0_le (by norm_num)
    have hlim_half : Filter.Tendsto (fun L' : ℕ => (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim_log : Filter.Tendsto (fun L' : ℕ =>
        (1 - (1 / 2 : ℝ) ^ L') * (-log2 ((a1 κ * (1 + (1 / 2 : ℝ) ^ L') + ε) / (1 - ε))))
        Filter.atTop (nhds (-log2 ((a1 κ + ε) / (1 - ε)))) := by
      have harg : Filter.Tendsto (fun L' : ℕ => (a1 κ * (1 + (1 / 2 : ℝ) ^ L') + ε) / (1 - ε))
          Filter.atTop (nhds ((a1 κ + ε) / (1 - ε))) := by
        have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hlim_half).const_mul (a1 κ)).add (tendsto_const_nhds (x := ε))
        rw [add_zero, mul_one] at h1
        exact h1.div_const (1 - ε)
      have hlog : Filter.Tendsto (fun L' : ℕ => -log2 ((a1 κ * (1 + (1 / 2 : ℝ) ^ L') + ε) / (1 - ε)))
          Filter.atTop (nhds (-log2 ((a1 κ + ε) / (1 - ε)))) := by
        unfold log2
        have hpos : (a1 κ + ε) / (1 - ε) ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
        exact (((Real.continuousAt_log hpos).tendsto.comp harg).div_const (Real.log 2)).neg
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_half |>.mul hlog
      rwa [sub_zero, one_mul] at h2
    -- Show `LHS(L') ≤ 0` for all sufficiently large `L'`, where `LHS(L') → -log2 ((a1 κ + ε) / (1 - ε)) - 2`!
    let M_E : ℝ := |log2 (ε / (1 - ε))| + |log2 ((2 * a1 κ + 1) / (1 - ε))|
    have hM_E : 0 ≤ M_E := by dsimp only [M_E]; positivity
    have hlim_tot : Filter.Tendsto (fun L' : ℕ =>
        (1 - (1 / 2 : ℝ) ^ L') * (-log2 ((a1 κ * (1 + (1 / 2 : ℝ) ^ L') + ε) / (1 - ε))) -
        (1 / 2 : ℝ) ^ L' * M_E - 2 -
        (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < 1 then singletonWord ⟨k, h⟩ else false) -
          beliefSeq (fun k => if h : k < 1 then singletonWord ⟨k, h⟩ else false) k|) - 2| + 6 * (1 / 2 : ℝ) ^ L') -
        ((1 / (ε * Real.log 2)) *
          (2 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')) -
        ((6 * (L' : ℝ) + 4) * (2 * (1 / 2 : ℝ) ^ L' *
          (log2 (1 / (ε * (π₀ * p₀ ^ (6 * L')) * (2 * (1 / 2 : ℝ) ^ L'))) + 2))))
        Filter.atTop (nhds (-log2 ((a1 κ + ε) / (1 - ε)) - 2)) := by
      have hlim_bad' : Filter.Tendsto (fun L' : ℕ =>
          (6 * (L' : ℝ) + 4) * (2 * (1 / 2 : ℝ) ^ L' *
            (log2 (1 / (ε * (π₀ * p₀ ^ (6 * L')) * (2 * (1 / 2 : ℝ) ^ L'))) + 2)))
          Filter.atTop (nhds 0) := hlim_bad.congr fun L' => by simp only [mul_assoc]
      have h1 := ((((hlim_log.sub (hlim_half.mul_const M_E)).sub (tendsto_const_nhds (x := (2 : ℝ)))).sub hlim_mis).sub hlim_pin).sub hlim_bad'
      have h0 : -log2 ((a1 κ + ε) / (1 - ε)) - 0 * M_E - 2 - 0 - 0 - 0 = -log2 ((a1 κ + ε) / (1 - ε)) - 2 := by ring
      rwa [h0] at h1
    refine le_of_tendsto hlim_tot ?_
    refine Filter.eventually_atTop.mpr ⟨r + 2, fun L' hL' => ?_⟩
    have hL1 : 1 ≤ L' := by omega
    have hL2 : r + 1 < L' := by omega
    have hq_sum : (∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false) =
        1 - (1 / 2 : ℝ) ^ L' := by
      rw [innerPat_singleton (by omega), sum_goodInt_singleton (f := fun y => trapdoorTransProb false (oneVec ⟨L', by omega⟩) y false)]
      exact good_exit_prob_singleton hL1
    have hineq := localvar_forward_finite_ineq (s := 1) κ π hπ hopt hπ0 hp0 le_rfl (by omega)
      singletonWord (patCell_ne_false le_rfl (by omega) singletonWord rfl) 2 hε0 hε1
      (2 * (1 / 2 : ℝ) ^ L') (by positivity)
      (by rw [hq_sum]; ring_nf; exact le_rfl)
      (by
        have h1 : (1 / 2 : ℝ) ^ L' ≤ 1 / 2 := by
          calc (1 / 2 : ℝ) ^ L' ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hL1
            _ = 1 / 2 := pow_one _
        nlinarith)
    dsimp only at hineq
    -- Compare `E_fwd` with `(1 - (1/2)^L') * (-log2 ((a1 κ * (1 + (1/2)^L') + ε) / (1 - ε)))` and bound `|E_fwd| ≤ M_E`!
    have hR_ub : ∀ yInt : GoodInt L' 1, R_L κ L' yInt.1 ≤ a1 κ * (1 + (1 / 2 : ℝ) ^ L') := by
      intro yInt
      have hcard : (Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true)).card = 1 := by
        rw [← countOnes_eq_card_filter]; exact yInt.2.1
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
      have hqt : yInt.1 q = true := by
        have : q ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) := by rw [hq]; simp
        exact (Finset.mem_filter.mp this).2
      have hq_r : L' ≤ q.1 ∧ q.1 < 2 * L' := by
        by_contra hnot; have h0 := yInt.2.2 q (by omega); rw [h0] at hqt; exact Bool.noConfusion hqt
      have hy_eq : yInt.1 = oneVec q := by
        funext t; unfold oneVec; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        have : t ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) ↔ t = q := by rw [hq, Finset.mem_singleton]
        simpa using this
      rw [hy_eq]
      have hap := (abs_le.mp (R_L_singleton_approx κ hp0 (by omega) q hq_r.1 hq_r.2)).2
      linarith
    have hE_ge : (1 - (1 / 2 : ℝ) ^ L') * (-log2 ((a1 κ * (1 + (1 / 2 : ℝ) ^ L') + ε) / (1 - ε))) ≤
        ∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false *
          (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε))) := by
      nth_rw 1 [← hq_sum]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun yInt _ => mul_le_mul_of_nonneg_left ?_ (trapdoorTransProb_nonneg _ _ _ _)
      have h1 : (R_L κ L' yInt.1 + ε) / (1 - ε) ≤ (a1 κ * (1 + (1 / 2 : ℝ) ^ L') + ε) / (1 - ε) :=
        div_le_div_of_nonneg_right (by linarith [hR_ub yInt]) (by linarith)
      have h2 : log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)) ≤ log2 ((a1 κ * (1 + (1 / 2 : ℝ) ^ L') + ε) / (1 - ε)) := by
        unfold log2; exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (by linarith [R_L_nonneg κ L' yInt.1]) (by linarith)) h1) (le_of_lt hlog2)
      linarith
    have hE_abs : |∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false *
          (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))| ≤ M_E := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle_sum : (∑ yInt : GoodInt L' 1, |trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false *
            (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))|) ≤
          ∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false * M_E := by
        refine Finset.sum_le_sum fun yInt _ => ?_
        rw [abs_mul, abs_of_nonneg (trapdoorTransProb_nonneg _ _ _ _), abs_neg]
        refine mul_le_mul_of_nonneg_left ?_ (trapdoorTransProb_nonneg _ _ _ _)
        have hlo : ε / (1 - ε) ≤ (R_L κ L' yInt.1 + ε) / (1 - ε) :=
          div_le_div_of_nonneg_right (by linarith [R_L_nonneg κ L' yInt.1]) (by linarith)
        have hhi : (R_L κ L' yInt.1 + ε) / (1 - ε) ≤ (2 * a1 κ + 1) / (1 - ε) := by
          have hp : (1 / 2 : ℝ) ^ L' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          exact div_le_div_of_nonneg_right (by nlinarith [hR_ub yInt]) (by linarith)
        have hl1 : log2 (ε / (1 - ε)) ≤ log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)) := by
          unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hε0 (by linarith)) hlo) (le_of_lt hlog2)
        have hl2 : log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)) ≤ log2 ((2 * a1 κ + 1) / (1 - ε)) := by
          unfold log2; exact div_le_div_of_nonneg_right
            (Real.log_le_log (div_pos (by linarith [R_L_nonneg κ L' yInt.1]) (by linarith)) hhi) (le_of_lt hlog2)
        rw [abs_le]; constructor <;> linarith [neg_abs_le (log2 (ε / (1 - ε))), le_abs_self (log2 ((2 * a1 κ + 1) / (1 - ε))), abs_nonneg (log2 (ε / (1 - ε))), abs_nonneg (log2 ((2 * a1 κ + 1) / (1 - ε)))]
      rw [← Finset.sum_mul, hq_sum] at hle_sum
      have h1 : (1 - (1 / 2 : ℝ) ^ L') * M_E ≤ M_E := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L']
      exact le_trans hle_sum h1
    have hmul_abs : (1 / 2 : ℝ) ^ L' * |∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false *
          (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))| ≤ (1 / 2 : ℝ) ^ L' * M_E :=
      mul_le_mul_of_nonneg_left hE_abs (by positivity)
    linarith
  -- From `hfwd_eps`, deduce `1 / 4 ≤ a1 κ`!
  have ha1_ge : 1 / 4 ≤ a1 κ := by
    have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → (1 / 4 : ℝ) * (1 - ε) ≤ a1 κ + ε := by
      intro ε hε0 hε1
      have h1 := hfwd_eps hε0 hε1
      have h2 : log2 (1 / 4) ≤ log2 ((a1 κ + ε) / (1 - ε)) := by
        have hlog14 : log2 (1 / 4) = -2 := by
          unfold log2; rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; push_cast
          field_simp [ne_of_gt hlog2]
        linarith
      have h3 : Real.log (1 / 4) ≤ Real.log ((a1 κ + ε) / (1 - ε)) := by
        unfold log2 at h2; exact (div_le_div_iff_of_pos_right hlog2).mp h2
      have h4 : (1 / 4 : ℝ) ≤ (a1 κ + ε) / (1 - ε) :=
        (Real.log_le_log_iff (by norm_num) (div_pos (by linarith) (by linarith))).mp h3
      exact (le_div_iff₀ (by linarith)).mp h4
    by_contra hlt; push Not at hlt
    let ε := min ((1 / 4 - a1 κ) / 2) (1 / 4)
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hε2 : ε ≤ (1 / 4 - a1 κ) / 2 := min_le_left _ _
    have hb := hbound ε hε0 hε1
    linarith
  have ha1_pos : 0 < a1 κ := by linarith
  -- Step 2: Reverse inequality for every `ε ∈ (0, 1/2)` gives `log2 ((1 - ε) * a1 κ) - log2 (1 + ε * a1 κ) + 2 ≤ 0`.
  have hrev_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 → log2 ((1 - ε) * a1 κ) - log2 (1 + ε * a1 κ) + 2 ≤ 0 := by
    intro ε hε0 hε1
    have hlim_mis : Filter.Tendsto (fun L' : ℕ =>
        |(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < 1 then singletonWord ⟨k, h⟩ else false) -
          beliefSeq (fun k => if h : k < 1 then singletonWord ⟨k, h⟩ else false) k|) - 2| +
          6 * (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) := by
      simp_rw [show ∀ k, (if h : k < 1 then singletonWord ⟨k, h⟩ else false) = (k == 0) from fun k => congrFun hu_ext k]
      have h1 : Filter.Tendsto (fun L' : ℕ =>
          (∑ k ∈ Finset.range (2 * L'), |boolToReal (k == 0) - beliefSeq (fun t => t == 0) k|) - 2)
          Filter.atTop (nhds 0) := by
        simpa using (excess_mismatch_singleton.comp (Filter.tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2 * n) (fun n => by dsimp only [id]; omega) Filter.tendsto_id)).sub_const 2
      have h2 : Filter.Tendsto (fun L' : ℕ => 6 * (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (6 : ℝ)
      simpa using h1.abs.add h2
    have hlim_B0 : Filter.Tendsto (fun L' : ℕ =>
        4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')
        Filter.atTop (nhds 0) := by
      have h := (tendsto_lin_pow_mul_half_pow (1 + 2)).const_mul (4 * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀)
      rw [mul_zero] at h; exact h.congr fun L' => by ring
    have hlim_bad := tendsto_err_bad (c := ε * (a1 κ * π₀)) (p₀ := p₀) (C := 2)
      (mul_pos hε0 (mul_pos ha1_pos hπ0)) hp0 hp0_le (by norm_num)
    have hlim_half : Filter.Tendsto (fun L' : ℕ => (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim_E : Filter.Tendsto (fun L' : ℕ =>
        (1 - (1 / 2 : ℝ) ^ L') * log2 ((1 - ε) * (a1 κ * (1 - (1 / 2 : ℝ) ^ L'))) -
        (1 - (1 / 2 : ℝ) ^ L') * log2 (1 + ε * a1 κ +
          4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'))
        Filter.atTop (nhds (log2 ((1 - ε) * a1 κ) - log2 (1 + ε * a1 κ))) := by
      have h1 : Filter.Tendsto (fun L' : ℕ => log2 ((1 - ε) * (a1 κ * (1 - (1 / 2 : ℝ) ^ L'))))
          Filter.atTop (nhds (log2 ((1 - ε) * a1 κ))) := by
        unfold log2
        have harg : Filter.Tendsto (fun L' : ℕ => (1 - ε) * (a1 κ * (1 - (1 / 2 : ℝ) ^ L')))
            Filter.atTop (nhds ((1 - ε) * a1 κ)) := by
          have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_half).const_mul (a1 κ)).const_mul (1 - ε)
          rwa [sub_zero, mul_one] at h
        exact ((Real.continuousAt_log (ne_of_gt (mul_pos (by linarith) ha1_pos))).tendsto.comp harg).div_const (Real.log 2)
      have h2 : Filter.Tendsto (fun L' : ℕ => log2 (1 + ε * a1 κ +
          4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'))
          Filter.atTop (nhds (log2 (1 + ε * a1 κ))) := by
        unfold log2
        have harg : Filter.Tendsto (fun L' : ℕ => 1 + ε * a1 κ +
            4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')
            Filter.atTop (nhds (1 + ε * a1 κ)) := by have h := (tendsto_const_nhds (x := 1 + ε * a1 κ)).add hlim_B0; rwa [add_zero] at h
        exact ((Real.continuousAt_log (ne_of_gt (by nlinarith))).tendsto.comp harg).div_const (Real.log 2)
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_half).mul h1).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_half).mul h2)
      rwa [sub_zero, one_mul, one_mul] at h
    -- Bound `|E_rev(L')|` eventually by a constant `M_E`!
    obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hlim_B0) 1 one_pos
    let M_E : ℝ := |log2 ((1 - ε) * (a1 κ / 2))| + |log2 ((1 - ε) * (2 * a1 κ))| + |log2 (1 + ε * a1 κ + 1)|
    have hM_E : 0 ≤ M_E := by dsimp only [M_E]; positivity
    have hlim_tot : Filter.Tendsto (fun L' : ℕ =>
        ((1 - (1 / 2 : ℝ) ^ L') * log2 ((1 - ε) * (a1 κ * (1 - (1 / 2 : ℝ) ^ L'))) -
          (1 - (1 / 2 : ℝ) ^ L') * log2 (1 + ε * a1 κ +
            4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')) -
        (1 / 2 : ℝ) ^ L' * M_E + 2 -
        (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < 1 then singletonWord ⟨k, h⟩ else false) -
          beliefSeq (fun k => if h : k < 1 then singletonWord ⟨k, h⟩ else false) k|) - 2| + 6 * (1 / 2 : ℝ) ^ L') -
        ((6 * (L' : ℝ) + 4) * (2 * (1 / 2 : ℝ) ^ L' *
          (log2 (1 / (ε * (a1 κ * π₀ * p₀ ^ (6 * L')) * (2 * (1 / 2 : ℝ) ^ L'))) + 2))))
        Filter.atTop (nhds (log2 ((1 - ε) * a1 κ) - log2 (1 + ε * a1 κ) + 2)) := by
      have hlim_bad' : Filter.Tendsto (fun L' : ℕ =>
          (6 * (L' : ℝ) + 4) * (2 * (1 / 2 : ℝ) ^ L' *
            (log2 (1 / (ε * (a1 κ * π₀ * p₀ ^ (6 * L')) * (2 * (1 / 2 : ℝ) ^ L'))) + 2)))
          Filter.atTop (nhds 0) := hlim_bad.congr fun L' => by simp only [mul_assoc]
      have h1 := (((hlim_E.sub (hlim_half.mul_const M_E)).add (tendsto_const_nhds (x := (2 : ℝ)))).sub hlim_mis).sub hlim_bad'
      have h0 : log2 ((1 - ε) * a1 κ) - log2 (1 + ε * a1 κ) - 0 * M_E + 2 - 0 - 0 =
          log2 ((1 - ε) * a1 κ) - log2 (1 + ε * a1 κ) + 2 := by ring
      rwa [h0] at h1
    refine le_of_tendsto hlim_tot ?_
    refine Filter.eventually_atTop.mpr ⟨max (r + 2) L₀, fun L' hL' => ?_⟩
    have hL1 : 1 ≤ L' := by omega
    have hL2 : r + 1 < L' := by omega
    have hL_half : (1 / 2 : ℝ) ^ L' ≤ 1 / 2 :=
      le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hL1) (by norm_num)
    have hq_sum : (∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false) =
        1 - (1 / 2 : ℝ) ^ L' := by
      rw [innerPat_singleton (by omega), sum_goodInt_singleton (f := fun y => trapdoorTransProb false (oneVec ⟨L', by omega⟩) y false)]; exact good_exit_prob_singleton hL1
    have hR_bounds : ∀ yInt : GoodInt L' 1,
        a1 κ * (1 - (1 / 2 : ℝ) ^ L') ≤ R_L κ L' yInt.1 ∧ R_L κ L' yInt.1 ≤ a1 κ * (1 + (1 / 2 : ℝ) ^ L') := by
      intro yInt
      have hcard : (Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true)).card = 1 := by
        rw [← countOnes_eq_card_filter]; exact yInt.2.1
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
      have hqt : yInt.1 q = true := by
        have : q ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) := by rw [hq]; simp
        exact (Finset.mem_filter.mp this).2
      have hq_r : L' ≤ q.1 ∧ q.1 < 2 * L' := by
        by_contra hnot; have h0 := yInt.2.2 q (by omega); rw [h0] at hqt; exact Bool.noConfusion hqt
      have hy_eq : yInt.1 = oneVec q := by
        funext t; unfold oneVec; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        have : t ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) ↔ t = q := by rw [hq, Finset.mem_singleton]
        simpa using this
      rw [hy_eq]
      have hap := abs_le.mp (R_L_singleton_approx κ hp0 (by omega) q hq_r.1 hq_r.2)
      constructor <;> linarith
    have hR_pos : ∀ yInt : GoodInt L' 1, 0 < R_L κ L' yInt.1 := fun yInt => by
      have := (hR_bounds yInt).1; nlinarith
    have hineq := localvar_reverse_finite_ineq (s := 1) κ π hπ hopt hπ0 hp0 le_rfl (by omega)
      singletonWord (Ne.symm (patCell_ne_false le_rfl (by omega) singletonWord rfl)) ha1_pos hR_pos 2 hε0 hε1
      (2 * (1 / 2 : ℝ) ^ L') (by positivity)
      (by rw [hq_sum]; ring_nf; exact le_rfl)
      (by nlinarith) hL_half
    dsimp only at hineq
    have hE_ge : (1 - (1 / 2 : ℝ) ^ L') * log2 ((1 - ε) * (a1 κ * (1 - (1 / 2 : ℝ) ^ L'))) ≤
        ∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false *
          log2 ((1 - ε) * R_L κ L' yInt.1) := by
      nth_rw 1 [← hq_sum]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun yInt _ => mul_le_mul_of_nonneg_left ?_ (trapdoorTransProb_nonneg _ _ _ _)
      unfold log2
      refine div_le_div_of_nonneg_right (Real.log_le_log
        (mul_pos (by linarith) (mul_pos ha1_pos (by linarith)))
        (mul_le_mul_of_nonneg_left (a := 1 - ε) (hR_bounds yInt).1 (by linarith))) (le_of_lt hlog2)
    have hB0_le1 : 4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L' ≤ 1 := by
      have hd := hL₀ L' (le_trans (le_max_right _ _) hL')
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd; exact le_of_lt hd
    have hE_abs : |(∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false *
            log2 ((1 - ε) * R_L κ L' yInt.1)) -
          (∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false) *
            log2 (1 + ε * a1 κ + 4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')| ≤ M_E := by
      have h1 : |∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false *
            log2 ((1 - ε) * R_L κ L' yInt.1)| ≤
          |log2 ((1 - ε) * (a1 κ / 2))| + |log2 ((1 - ε) * (2 * a1 κ))| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hle_sum : (∑ yInt : GoodInt L' 1, |trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false *
              log2 ((1 - ε) * R_L κ L' yInt.1)|) ≤
            ∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false *
              (|log2 ((1 - ε) * (a1 κ / 2))| + |log2 ((1 - ε) * (2 * a1 κ))|) := by
          refine Finset.sum_le_sum fun yInt _ => ?_
          rw [abs_mul, abs_of_nonneg (trapdoorTransProb_nonneg _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (trapdoorTransProb_nonneg _ _ _ _)
          have hl1 : log2 ((1 - ε) * (a1 κ / 2)) ≤ log2 ((1 - ε) * R_L κ L' yInt.1) := by
            unfold log2; exact div_le_div_of_nonneg_right
              (Real.log_le_log (mul_pos (by linarith) (by linarith))
                (mul_le_mul_of_nonneg_left (by nlinarith [(hR_bounds yInt).1]) (by linarith))) (le_of_lt hlog2)
          have hl2 : log2 ((1 - ε) * R_L κ L' yInt.1) ≤ log2 ((1 - ε) * (2 * a1 κ)) := by
            unfold log2; exact div_le_div_of_nonneg_right
              (Real.log_le_log (mul_pos (by linarith) (hR_pos yInt))
                (mul_le_mul_of_nonneg_left (by nlinarith [(hR_bounds yInt).2]) (by linarith))) (le_of_lt hlog2)
          rw [abs_le]; constructor <;>
            linarith [neg_abs_le (log2 ((1 - ε) * (a1 κ / 2))), le_abs_self (log2 ((1 - ε) * (2 * a1 κ))), abs_nonneg (log2 ((1 - ε) * (a1 κ / 2))), abs_nonneg (log2 ((1 - ε) * (2 * a1 κ)))]
        rw [← Finset.sum_mul, hq_sum] at hle_sum
        have : (1 - (1 / 2 : ℝ) ^ L') * (|log2 ((1 - ε) * (a1 κ / 2))| + |log2 ((1 - ε) * (2 * a1 κ))|) ≤
            |log2 ((1 - ε) * (a1 κ / 2))| + |log2 ((1 - ε) * (2 * a1 κ))| :=
          mul_le_of_le_one_left (by positivity) (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L'])
        exact le_trans hle_sum this
      have h2 : |(∑ yInt : GoodInt L' 1, trapdoorTransProb false (innerPat L' singletonWord) yInt.1 false) *
            log2 (1 + ε * a1 κ + 4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')| ≤
          |log2 (1 + ε * a1 κ + 1)| := by
        rw [hq_sum, abs_mul, abs_of_nonneg (by linarith)]
        have hlog_nn : 0 ≤ log2 (1 + ε * a1 κ + 4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') := by
          unfold log2; exact div_nonneg (Real.log_nonneg (by
            have : 0 ≤ 4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L' := by positivity
            nlinarith)) (le_of_lt hlog2)
        have hlog_ub : log2 (1 + ε * a1 κ + 4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') ≤
            log2 (1 + ε * a1 κ + 1) := by
          unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log (by
            have : 0 ≤ 4 * ((6 * (L' : ℝ) + 1) ^ (1 + 2)) * p₀⁻¹ ^ ((1 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L' := by positivity
            nlinarith) (by linarith)) (le_of_lt hlog2)
        rw [abs_of_nonneg hlog_nn]
        calc (1 - (1 / 2 : ℝ) ^ L') * _ ≤ 1 * log2 (1 + ε * a1 κ + 1) :=
              mul_le_mul (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L']) hlog_ub hlog_nn (by norm_num)
          _ = log2 (1 + ε * a1 κ + 1) := one_mul _
          _ ≤ |log2 (1 + ε * a1 κ + 1)| := le_abs_self _
      exact le_trans (abs_sub _ _) (by dsimp only [M_E]; linarith)
    have hmul_abs := mul_le_mul_of_nonneg_left hE_abs (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L')
    rw [hq_sum] at hineq hmul_abs
    dsimp only [a1] at hE_ge hmul_abs ⊢
    linarith only [hE_ge, hmul_abs, hineq]
  -- From `hrev_eps`, deduce `a1 κ ≤ 1 / 4`!
  have ha1_le : a1 κ ≤ 1 / 4 := by
    have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → (1 - ε) * a1 κ ≤ (1 / 4 : ℝ) * (1 + ε * a1 κ) := by
      intro ε hε0 hε1
      have h1 := hrev_eps hε0 hε1
      have hlog4 : log2 4 = 2 := by
        unfold log2; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast
        field_simp [ne_of_gt hlog2]
      have h2 : log2 (4 * ((1 - ε) * a1 κ)) ≤ log2 (1 + ε * a1 κ) := by
        have hmul : log2 (4 * ((1 - ε) * a1 κ)) = log2 4 + log2 ((1 - ε) * a1 κ) := by
          unfold log2; rw [Real.log_mul (by norm_num) (ne_of_gt (mul_pos (by linarith) ha1_pos)), add_div]
        linarith
      have h3 : Real.log (4 * ((1 - ε) * a1 κ)) ≤ Real.log (1 + ε * a1 κ) := by
        unfold log2 at h2; exact (div_le_div_iff_of_pos_right hlog2).mp h2
      have h4 : 4 * ((1 - ε) * a1 κ) ≤ 1 + ε * a1 κ :=
        (Real.log_le_log_iff (by nlinarith) (by nlinarith)).mp h3
      linarith
    by_contra hgt; push Not at hgt
    let ε := min ((a1 κ - 1 / 4) / (2 * (a1 κ + 1))) (1 / 4)
    have hε0 : 0 < ε := lt_min (div_pos (by linarith) (by linarith)) (by norm_num)
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hε2 : ε * (a1 κ + 1) ≤ (a1 κ - 1 / 4) / 2 := by
      have := min_le_left ((a1 κ - 1 / 4) / (2 * (a1 κ + 1))) (1 / 4)
      have hle := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ a1 κ + 1)
      have hrew : (a1 κ - 1 / 4) / (2 * (a1 κ + 1)) * (a1 κ + 1) = (a1 κ - 1 / 4) / 2 := by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < a1 κ + 1)]
      linarith
    have hb := hbound ε hε0 hε1
    nlinarith
  linarith

/-! ### 4. Lemma 7 (Part 2): Pair KKT System `IsPairKKTSolution (16 * aPair κ)` -/

set_option maxHeartbeats 800000 in
/-- **Lemma 7 (`lem:localvar`), weight `s = 2`**:
For any optimal stationary order-`r` Markov chain `(κ, π)` with `0 < π_ctx(0^r)` and `0 < p₀`,
the rescaled pair relative probabilities `w d := 16 * aPair κ d` solve the isolated-pair KKT
system (`IsPairKKTSolution w`), and hence `16 * aPair κ d = w_pair d` for all `d ≥ 1`. -/
theorem lemma_localvar_pair {r : ℕ} (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π)
    (hopt : (markovStationaryProcess κ π hπ).statRate = C_TD)
    (hπ0 : 0 < (ctxMarginal π).pmf (zeroCtx r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) :
    IsPairKKTSolution (fun d => 16 * aPair κ d) := by
  let p₀ := κ.stepProb (zeroCtx r) false
  let π₀ := (ctxMarginal π).pmf (zeroCtx r)
  have hp0_le : p₀ ≤ 1 := by dsimp only [p₀, MarkovKernel.stepProb]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [κ.nonneg (zeroCtx r)]
  have ha1 : a1 κ = 1 / 4 := lemma_localvar_singleton κ π hπ hopt hπ0 hp0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let w : ℕ → ℝ := fun d => 16 * aPair κ d
  have hw_nn : ∀ d, 1 ≤ d → 0 ≤ w d := fun d _ => mul_nonneg (by norm_num) (zeroBgRelProb_nonneg κ (pairWord d))
  have hw_ev1 : ∀ d, r < d → w d = 1 := fun d hd => by
    dsimp only [w]; rw [aPair_eq_a1_sq κ hp0 (by omega), ha1]; norm_num
  let M_p : ℝ := p₀⁻¹ ^ (2 * (r + 1))
  have hM_p_pos : 0 < M_p := by dsimp only [M_p]; positivity
  have haP_bdd : ∀ d, |aPair κ d| ≤ M_p := fun d => aPair_abs_le κ hp0 d
  have hw_bdd : ∃ B, ∀ n, |w n| ≤ B := ⟨16 * M_p, fun n => by
    dsimp only [w]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    exact mul_le_mul_of_nonneg_left (haP_bdd n) (by norm_num)⟩
  have hK2_scale : ∀ k, K2 (aPair κ) k = (1 / 16 : ℝ) * K2 w k := fun k => by
    have : aPair κ = fun d => (1 / 16 : ℝ) * w d := by funext d; dsimp only [w]; ring
    rw [this, K2_smul]
  have hK2w_lb : ∀ k, 1 ≤ k → (1 / 2 : ℝ) ^ (r + 2) ≤ K2 w k := K2_unif_lower hw_nn hw_ev1 hw_bdd
  let c₀ : ℝ := (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (r + 2)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hK2a_lb : ∀ k, 1 ≤ k → c₀ ≤ K2 (aPair κ) k := fun k hk => by
    rw [hK2_scale]; exact mul_le_mul_of_nonneg_left (hK2w_lb k hk) (by norm_num)
  have hK2a_ub : ∀ k, 1 ≤ k → K2 (aPair κ) k ≤ M_p := fun k hk => by
    have := abs_K2_sub_le (g := fun _ => (0 : ℝ)) ⟨M_p, haP_bdd⟩ ⟨0, fun _ => by simp⟩ (δ := M_p)
      (fun j _ => by simpa using haP_bdd j) hk
    rw [K2_const 0 hk, sub_zero] at this; exact (abs_le.mp this).2
  -- Helper: `log2 (K2 (aPair κ) k)` is bounded on `k ≥ 1`!
  let M_log : ℝ := |log2 c₀| + |log2 M_p|
  have hlogK_bdd : ∀ k, 1 ≤ k → |log2 (K2 (aPair κ) k)| ≤ M_log := fun k hk => by
    have hl1 : log2 c₀ ≤ log2 (K2 (aPair κ) k) := by
      unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log hc₀_pos (hK2a_lb k hk)) (le_of_lt hlog2)
    have hl2 : log2 (K2 (aPair κ) k) ≤ log2 M_p := by
      unfold log2; exact div_le_div_of_nonneg_right
        (Real.log_le_log (lt_of_lt_of_le hc₀_pos (hK2a_lb k hk)) (hK2a_ub k hk)) (le_of_lt hlog2)
    dsimp only [M_log]; rw [abs_le]; constructor <;> linarith [neg_abs_le (log2 c₀), le_abs_self (log2 M_p), abs_nonneg (log2 c₀), abs_nonneg (log2 M_p)]
  have hlogw_bdd : ∃ B, ∀ k, |log2 (K2 w k)| ≤ B := by
    refine ⟨M_log + 4 + |log2 (K2 w 0)|, fun k => ?_⟩
    by_cases hk : 1 ≤ k
    · have hrel : log2 (K2 (aPair κ) k) = -4 + log2 (K2 w k) := by
        rw [hK2_scale]; unfold log2
        rw [Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le (by positivity) (hK2w_lb k hk))), add_div]
        have h16 : Real.log (1 / 16) / Real.log 2 = -4 := by
          rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) by norm_num, Real.log_zpow]; push_cast
          field_simp [ne_of_gt hlog2]
        rw [h16]
      have := hlogK_bdd k hk
      rw [hrel] at this
      have := abs_le.mp this
      rw [abs_le]; constructor <;> linarith [abs_nonneg (log2 (K2 w 0))]
    · have hk0 : k = 0 := by omega
      subst hk0; have : 0 ≤ M_log := by dsimp only [M_log]; positivity
      linarith [le_abs_self (log2 (K2 w 0))]
  -- Step 1: Forward variational inequality ⇒ `0 ≤ pairMult (K2 w) d` for all `d ≥ 1`!
  have hmult_nn : ∀ d, 1 ≤ d → 0 ≤ pairMult (K2 w) d := by
    intro d hd
    have hu_ext : (fun k : ℕ => if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) =
        (fun t : ℕ => (t == 0) || (t == d)) := by
      funext k; by_cases hk : k < d + 1
      · rw [dif_pos hk]; unfold pairWord; by_cases h0 : k = 0 <;> by_cases hd' : k = d <;> simp [h0, hd']
      · rw [dif_neg hk]; simp [show k ≠ 0 by omega, show k ≠ d by omega]
    have hfwd_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        K2 (fun k => -log2 ((K2 (aPair κ) k + ε) / (1 - ε))) d - (4 - 2 * (1 / 2 : ℝ) ^ d) ≤ 0 := by
      intro ε hε0 hε1
      let g : ℕ → ℝ := fun k => -log2 ((K2 (aPair κ) k + ε) / (1 - ε))
      let M_g : ℝ := |log2 (ε / (1 - ε))| + |log2 ((M_p + 1) / (1 - ε))| + |g 0|
      have hM_g : 0 ≤ M_g := by dsimp only [M_g]; positivity
      have hg_bdd : ∀ k, |g k| ≤ M_g := fun k => by
        by_cases hk : 1 ≤ k
        · dsimp only [g]; rw [abs_neg]
          have hl1 : log2 (ε / (1 - ε)) ≤ log2 ((K2 (aPair κ) k + ε) / (1 - ε)) := by
            unfold log2; exact div_le_div_of_nonneg_right
              (Real.log_le_log (div_pos hε0 (by linarith)) (div_le_div_of_nonneg_right (by linarith [hK2a_lb k hk]) (by linarith)))
              (le_of_lt hlog2)
          have hl2 : log2 ((K2 (aPair κ) k + ε) / (1 - ε)) ≤ log2 ((M_p + 1) / (1 - ε)) := by
            unfold log2; exact div_le_div_of_nonneg_right
              (Real.log_le_log (div_pos (by linarith [hK2a_lb k hk]) (by linarith))
                (div_le_div_of_nonneg_right (by linarith [hK2a_ub k hk]) (by linarith)))
              (le_of_lt hlog2)
          dsimp only [M_g]; rw [abs_le]; constructor <;>
            linarith [neg_abs_le (log2 (ε / (1 - ε))), le_abs_self (log2 ((M_p + 1) / (1 - ε))), abs_nonneg (log2 (ε / (1 - ε))), abs_nonneg (log2 ((M_p + 1) / (1 - ε))), abs_nonneg (g 0)]
        · have hk0 : k = 0 := by omega
          subst hk0; dsimp only [M_g]; linarith [abs_nonneg (log2 (ε / (1 - ε))), abs_nonneg (log2 ((M_p + 1) / (1 - ε)))]
      let C_bad : ℝ := 1 + 2 * (2 : ℝ) ^ d
      have hC_bad : 0 < C_bad := by dsimp only [C_bad]; positivity
      let C_diff : ℝ := 4 * M_p / (ε * Real.log 2) + 2 * M_g * (2 : ℝ) ^ d
      have hC_diff : 0 ≤ C_diff := by dsimp only [C_diff]; positivity
      have hlim_half : Filter.Tendsto (fun L' : ℕ => (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlim_mis : Filter.Tendsto (fun L' : ℕ =>
          |(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) -
            beliefSeq (fun k => if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) k|) -
            (4 - 2 * (1 / 2 : ℝ) ^ d)| + 6 * (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) := by
        simp_rw [show ∀ k, (if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) = ((k == 0) || (k == d)) from fun k => congrFun hu_ext k]
        have h1 : Filter.Tendsto (fun L' : ℕ =>
            (∑ k ∈ Finset.range (2 * L'), |boolToReal ((k == 0) || (k == d)) -
              beliefSeq (fun t => (t == 0) || (t == d)) k|) - (4 - 2 * (1 / 2 : ℝ) ^ d))
            Filter.atTop (nhds 0) := by
          simpa using ((excess_mismatch_pair d hd).comp
            (Filter.tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2 * n) (fun n => by dsimp only [id]; omega) Filter.tendsto_id)).sub_const (4 - 2 * (1 / 2 : ℝ) ^ d)
        simpa using h1.abs.add (hlim_half.const_mul (6 : ℝ))
      have hlim_pin : Filter.Tendsto (fun L' : ℕ =>
          (1 / (ε * Real.log 2)) *
            (2 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'))
          Filter.atTop (nhds 0) := by
        have h := (tendsto_lin_pow_mul_half_pow (2 + 2)).const_mul
          ((1 / (ε * Real.log 2)) * (2 * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀))
        rw [mul_zero] at h; exact h.congr fun L' => by ring
      have hlim_bad := tendsto_err_bad (c := ε * π₀) (p₀ := p₀) (C := C_bad)
        (mul_pos hε0 hπ0) hp0 hp0_le hC_bad
      let M_E : ℝ := |K2 g d| + C_diff
      have hlim_tot : Filter.Tendsto (fun L' : ℕ =>
          (K2 g d - C_diff * (1 / 2 : ℝ) ^ L') - (1 / 2 : ℝ) ^ L' * M_E - (4 - 2 * (1 / 2 : ℝ) ^ d) -
          (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) -
            beliefSeq (fun k => if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) k|) -
            (4 - 2 * (1 / 2 : ℝ) ^ d)| + 6 * (1 / 2 : ℝ) ^ L') -
          ((1 / (ε * Real.log 2)) *
            (2 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')) -
          ((6 * (L' : ℝ) + 4) * (C_bad * (1 / 2 : ℝ) ^ L' *
            (log2 (1 / (ε * (π₀ * p₀ ^ (6 * L')) * (C_bad * (1 / 2 : ℝ) ^ L'))) + 2))))
          Filter.atTop (nhds (K2 g d - (4 - 2 * (1 / 2 : ℝ) ^ d))) := by
        have hlim_bad' : Filter.Tendsto (fun L' : ℕ =>
            (6 * (L' : ℝ) + 4) * (C_bad * (1 / 2 : ℝ) ^ L' *
              (log2 (1 / (ε * (π₀ * p₀ ^ (6 * L')) * (C_bad * (1 / 2 : ℝ) ^ L'))) + 2)))
            Filter.atTop (nhds 0) := hlim_bad.congr fun L' => by simp only [mul_assoc]
        have h1 := ((((((tendsto_const_nhds (x := K2 g d)).sub (hlim_half.const_mul C_diff)).sub (hlim_half.mul_const M_E)).sub
          (tendsto_const_nhds (x := 4 - 2 * (1 / 2 : ℝ) ^ d))).sub hlim_mis).sub hlim_pin).sub hlim_bad'
        have h0 : K2 g d - C_diff * 0 - 0 * M_E - (4 - 2 * (1 / 2 : ℝ) ^ d) - 0 - 0 - 0 =
            K2 g d - (4 - 2 * (1 / 2 : ℝ) ^ d) := by ring
        rwa [h0] at h1
      refine le_of_tendsto hlim_tot ?_
      obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp (hlim_half.const_mul C_bad)) 1 one_pos
      refine Filter.eventually_atTop.mpr ⟨max (r + d + 2) L₀, fun L' hL' => ?_⟩
      have hL_ge : r + d + 2 ≤ L' := le_trans (le_max_left _ _) hL'
      have hpow_d : (1 / 2 : ℝ) ^ (L' - d) = (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ L' := by
        have h1 : (1 / 2 : ℝ) ^ L' = (1 / 2 : ℝ) ^ (L' - d) * (1 / 2 : ℝ) ^ d := by
          rw [← pow_add, show L' - d + d = L' by omega]
        rw [h1]; field_simp; rw [← mul_pow]; norm_num
      have hq_ge : 1 - 2 * (1 / 2 : ℝ) ^ (L' - d) ≤
          ∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false := by
        rw [innerPat_pair hd (by omega), sum_goodInt_pair (f := fun y => trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) y false)]
        exact good_exit_prob_pair hd (by omega)
      have hp_bad_ge : (1 / 2 : ℝ) ^ L' +
          (1 - ∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false) ≤
          C_bad * (1 / 2 : ℝ) ^ L' := by
        dsimp only [C_bad]; rw [hpow_d] at hq_ge; linarith
      have hη_le : ε * (C_bad * (1 / 2 : ℝ) ^ L') ≤ 1 / 2 := by
        have hd0 := hL₀ L' (le_trans (le_max_right _ _) hL')
        rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hd0
        nlinarith
      have hineq := localvar_forward_finite_ineq (s := 2) κ π hπ hopt hπ0 hp0 (by omega) (by omega)
        (pairWord d) (patCell_ne_false (by omega) (by omega) (pairWord d) (by simp [pairWord]))
        (4 - 2 * (1 / 2 : ℝ) ^ d) hε0 hε1 (C_bad * (1 / 2 : ℝ) ^ L') (by positivity) hp_bad_ge hη_le
      dsimp only at hineq
      -- Bound `|E_fwd - K2 g d| ≤ C_diff * (1/2)^L'`!
      have hE_diff : |(∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false *
            (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))) - K2 g d| ≤ C_diff * (1 / 2 : ℝ) ^ L' := by
        rw [innerPat_pair hd (by omega), sum_goodInt_pair (f := fun y => trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) y false * (-log2 ((R_L κ L' y + ε) / (1 - ε))))]
        let S_g := ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
          if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
            trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * g (q₂.1 - q₁.1)
          else 0
        have hstep1 : |(∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
              if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                  (-log2 ((R_L κ L' (pairVec q₁ q₂) + ε) / (1 - ε)))
              else 0) - S_g| ≤ (4 * M_p / (ε * Real.log 2)) * (1 / 2 : ℝ) ^ L' := by
          dsimp only [S_g]; rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          have hq_le1 : (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
                if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                  trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false
                else 0) ≤ 1 := by
            rw [← sum_goodInt_pair (f := fun y => trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) y false)]
            have h1 := trapdoorTransProb_sum_all false (pairVec (⟨L', by omega⟩ : Fin (3 * L')) ⟨L' + d, by omega⟩)
            calc (∑ yInt : GoodInt L' 2, trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) yInt.1 false)
                ≤ ∑ y : Fin (3 * L') → Bool, trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) y false :=
                  sum_goodInt_le_univ (fun y => trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) y false)
                    fun y => trapdoorTransProb_nonneg _ _ _ _
              _ ≤ ∑ y : Fin (3 * L') → Bool, ∑ sT : Bool,
                    trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) y sT := by
                  refine Finset.sum_le_sum fun y _ => by rw [Fintype.sum_bool]; linarith [trapdoorTransProb_nonneg false (pairVec (⟨L', by omega⟩ : Fin (3 * L')) ⟨L' + d, by omega⟩) y true]
              _ = 1 := h1
          have hterm : ∀ q₁ : Fin (3 * L'), |∑ q₂ : Fin (3 * L'),
                ((if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                    trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                      (-log2 ((R_L κ L' (pairVec q₁ q₂) + ε) / (1 - ε)))
                  else 0) -
                 (if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                    trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * g (q₂.1 - q₁.1)
                  else 0))| ≤
              ∑ q₂ : Fin (3 * L'),
                (if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                  trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false
                else 0) * ((4 * M_p / (ε * Real.log 2)) * (1 / 2 : ℝ) ^ L') := by
            intro q₁
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q₂ _ => ?_)
            by_cases hq : L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L'
            · rw [if_pos hq, if_pos hq, if_pos hq, ← mul_sub, abs_mul, abs_of_nonneg (trapdoorTransProb_nonneg _ _ _ _)]
              refine mul_le_mul_of_nonneg_left ?_ (trapdoorTransProb_nonneg _ _ _ _)
              dsimp only [g]; rw [neg_sub_neg, abs_sub_comm]
              have hlog_d := abs_log2_sub_le (c := ε) hε0
                (by have : ε ≤ ε / (1 - ε) := le_div_self (le_of_lt hε0) (by linarith) (by linarith)
                    have : ε / (1 - ε) ≤ (R_L κ L' (pairVec q₁ q₂) + ε) / (1 - ε) :=
                      div_le_div_of_nonneg_right (by linarith [R_L_nonneg κ L' (pairVec q₁ q₂)]) (by linarith)
                    linarith)
                (by have : ε ≤ ε / (1 - ε) := le_div_self (le_of_lt hε0) (by linarith) (by linarith)
                    have : ε / (1 - ε) ≤ (K2 (aPair κ) (q₂.1 - q₁.1) + ε) / (1 - ε) :=
                      div_le_div_of_nonneg_right (by linarith [hK2a_lb (q₂.1 - q₁.1) (by omega)]) (by linarith)
                    linarith)
              have harg_d : |(R_L κ L' (pairVec q₁ q₂) + ε) / (1 - ε) - (K2 (aPair κ) (q₂.1 - q₁.1) + ε) / (1 - ε)| ≤
                  4 * M_p * (1 / 2 : ℝ) ^ L' := by
                rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos (by linarith : 0 < 1 - ε)]
                have hap := R_L_pair_approx κ hp0 (by omega) q₁ q₂ hq.1 hq.2.1 hq.2.2
                have hle : |R_L κ L' (pairVec q₁ q₂) - K2 (aPair κ) (q₂.1 - q₁.1)| / (1 - ε) ≤
                    (2 * M_p * (1 / 2 : ℝ) ^ L') / (1 / 2) :=
                  div_le_div₀ (by positivity) hap (by norm_num) (by linarith)
                linarith
              calc |log2 ((R_L κ L' (pairVec q₁ q₂) + ε) / (1 - ε)) - log2 ((K2 (aPair κ) (q₂.1 - q₁.1) + ε) / (1 - ε))|
                  ≤ (4 * M_p * (1 / 2 : ℝ) ^ L') / (ε * Real.log 2) :=
                    le_trans hlog_d (div_le_div_of_nonneg_right harg_d (by positivity))
                _ = (4 * M_p / (ε * Real.log 2)) * (1 / 2 : ℝ) ^ L' := by ring
            · rw [if_neg hq, if_neg hq, if_neg hq, sub_self, abs_zero, zero_mul]
          have hsum_le : (∑ q₁ : Fin (3 * L'), |∑ q₂ : Fin (3 * L'),
                ((if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                    trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                      (-log2 ((R_L κ L' (pairVec q₁ q₂) + ε) / (1 - ε)))
                  else 0) -
                 (if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                    trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * g (q₂.1 - q₁.1)
                  else 0))|) ≤
              (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
                if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                  trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false
                else 0) * ((4 * M_p / (ε * Real.log 2)) * (1 / 2 : ℝ) ^ L') := by
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q₁ _ => by rw [Finset.sum_mul]; exact hterm q₁
          have hrew_sub : ∀ q₁ : Fin (3 * L'),
              (∑ q₂ : Fin (3 * L'), if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                  (-log2 ((R_L κ L' (pairVec q₁ q₂) + ε) / (1 - ε))) else 0) -
              (∑ q₂ : Fin (3 * L'), if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * g (q₂.1 - q₁.1) else 0) =
              ∑ q₂ : Fin (3 * L'),
                ((if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                    trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                      (-log2 ((R_L κ L' (pairVec q₁ q₂) + ε) / (1 - ε)))
                  else 0) -
                 (if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                    trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * g (q₂.1 - q₁.1)
                  else 0)) := fun q₁ => (Finset.sum_sub_distrib _ _).symm
          simp_rw [hrew_sub]
          exact le_trans hsum_le (by nlinarith [show (0 : ℝ) ≤ (4 * M_p / (ε * Real.log 2)) * (1 / 2 : ℝ) ^ L' by positivity])
        have hstep2 : |S_g - K2 g d| ≤ 2 * M_g * (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ L' := by
          have := pair_goodInt_expect_approx hd (by omega : d < L') g M_g hM_g hg_bdd
          rw [hpow_d] at this; linarith
        have htri := abs_sub_le (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
            if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
              trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                (-log2 ((R_L κ L' (pairVec q₁ q₂) + ε) / (1 - ε))) else 0) S_g (K2 g d)
        dsimp only [C_diff]; linarith
      have hE_abs : |∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false *
            (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))| ≤ M_E := by
        have h1 : (1 / 2 : ℝ) ^ L' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 := abs_sub_abs_le_abs_sub
          (∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false *
            (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))) (K2 g d)
        dsimp only [M_E]; nlinarith
      have hmul_abs := mul_le_mul_of_nonneg_left hE_abs (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L')
      linarith [(abs_le.mp hE_diff).1]
    -- Now let `ε ↓ 0` in `hfwd_eps`!
    have hlim_zero : K2 (fun k => -log2 (K2 (aPair κ) k)) d - (4 - 2 * (1 / 2 : ℝ) ^ d) ≤ 0 := by
      by_contra hgt; push Not at hgt
      set δ := K2 (fun k => -log2 (K2 (aPair κ) k)) d - (4 - 2 * (1 / 2 : ℝ) ^ d)
      let C_ε : ℝ := 2 * (1 + M_p) / (c₀ * Real.log 2)
      have hC_ε : 0 < C_ε := by dsimp only [C_ε]; positivity
      let ε := min (δ / (2 * C_ε)) (1 / 4)
      have hε0 : 0 < ε := lt_min (div_pos hgt (by linarith)) (by norm_num)
      have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hε_le : C_ε * ε ≤ δ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (min_le_left (δ / (2 * C_ε)) (1 / 4)) (le_of_lt hC_ε)
        have h2 : C_ε * (δ / (2 * C_ε)) = δ / 2 := by field_simp [ne_of_gt hC_ε]
        linarith
      have hdiff : |K2 (fun k => -log2 ((K2 (aPair κ) k + ε) / (1 - ε))) d -
          K2 (fun k => -log2 (K2 (aPair κ) k)) d| ≤ C_ε * ε := by
        refine abs_K2_sub_le
          ⟨|log2 (ε / (1 - ε))| + |log2 ((M_p + 1) / (1 - ε))| + |log2 ((K2 (aPair κ) 0 + ε) / (1 - ε))|, fun k => by
            by_cases hk : 1 ≤ k
            · rw [abs_neg]
              have hl1 : log2 (ε / (1 - ε)) ≤ log2 ((K2 (aPair κ) k + ε) / (1 - ε)) := by
                unfold log2; exact div_le_div_of_nonneg_right
                  (Real.log_le_log (div_pos hε0 (by linarith)) (div_le_div_of_nonneg_right (by linarith [hK2a_lb k hk]) (by linarith)))
                  (le_of_lt hlog2)
              have hl2 : log2 ((K2 (aPair κ) k + ε) / (1 - ε)) ≤ log2 ((M_p + 1) / (1 - ε)) := by
                unfold log2; exact div_le_div_of_nonneg_right
                  (Real.log_le_log (div_pos (by linarith [hK2a_lb k hk]) (by linarith))
                    (div_le_div_of_nonneg_right (by linarith [hK2a_ub k hk]) (by linarith)))
                  (le_of_lt hlog2)
              rw [abs_le]; constructor <;>
                linarith [neg_abs_le (log2 (ε / (1 - ε))), le_abs_self (log2 ((M_p + 1) / (1 - ε))), abs_nonneg (log2 (ε / (1 - ε))), abs_nonneg (log2 ((M_p + 1) / (1 - ε))), abs_nonneg (log2 ((K2 (aPair κ) 0 + ε) / (1 - ε)))]
            · have hk0 : k = 0 := by omega
              subst hk0; rw [abs_neg]; linarith [abs_nonneg (log2 (ε / (1 - ε))), abs_nonneg (log2 ((M_p + 1) / (1 - ε)))]⟩
          ⟨M_log + |log2 (K2 (aPair κ) 0)|, fun k => by
            by_cases hk : 1 ≤ k
            · rw [abs_neg]; linarith [hlogK_bdd k hk, abs_nonneg (log2 (K2 (aPair κ) 0))]
            · have hk0 : k = 0 := by omega
              subst hk0; rw [abs_neg]; have hM0 : 0 ≤ M_log := (by dsimp only [M_log]; positivity); linarith⟩
          (fun k hk => by
            rw [neg_sub_neg, abs_sub_comm]
            have h1 := abs_log2_sub_le hc₀_pos
              (by have : K2 (aPair κ) k ≤ (K2 (aPair κ) k + ε) / (1 - ε) := by
                    rw [le_div_iff₀ (by linarith)]; nlinarith [hK2a_lb k hk]
                  linarith [hK2a_lb k hk])
              (hK2a_lb k hk)
            have h2 : |(K2 (aPair κ) k + ε) / (1 - ε) - K2 (aPair κ) k| ≤ 2 * (1 + M_p) * ε := by
              have hrew : (K2 (aPair κ) k + ε) / (1 - ε) - K2 (aPair κ) k = ε * (1 + K2 (aPair κ) k) / (1 - ε) := by
                field_simp [ne_of_gt (by linarith : 0 < 1 - ε)]; ring
              rw [hrew, abs_of_nonneg (div_nonneg (mul_nonneg (le_of_lt hε0) (by linarith [hK2a_lb k hk])) (by linarith))]
              have hle : ε * (1 + K2 (aPair κ) k) / (1 - ε) ≤ (ε * (1 + M_p)) / (1 / 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left (by linarith [hK2a_ub k hk]) (le_of_lt hε0)) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
              linarith
            calc _ ≤ (2 * (1 + M_p) * ε) / (c₀ * Real.log 2) := le_trans h1 (div_le_div_of_nonneg_right h2 (by positivity))
              _ = C_ε * ε := by dsimp only [C_ε]; ring)
          hd
      have h1 := hfwd_eps hε0 hε1
      linarith [(abs_le.mp hdiff).1]
    -- Convert `K2 (fun k => -log2 (K2 (aPair κ) k)) d = 4 - K2 (fun k => log2 (K2 w k)) d`!
    have hK2_eq : K2 (fun k => -log2 (K2 (aPair κ) k)) d = 4 - K2 (fun k => log2 (K2 w k)) d := by
      have hpt : ∀ k, 1 ≤ k → -log2 (K2 (aPair κ) k) = 4 + (-1 : ℝ) * log2 (K2 w k) := fun k hk => by
        rw [hK2_scale]; unfold log2
        rw [Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le (by positivity) (hK2w_lb k hk))), add_div]
        have h16 : Real.log (1 / 16) / Real.log 2 = -4 := by
          rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) by norm_num, Real.log_zpow]; push_cast
          field_simp [ne_of_gt hlog2]
        rw [h16]; ring
      have hdiff0 := abs_K2_sub_le (f := fun k => -log2 (K2 (aPair κ) k)) (g := fun k => 4 + (-1 : ℝ) * log2 (K2 w k))
        ⟨M_log + |log2 (K2 (aPair κ) 0)|, fun k => by
          by_cases hk : 1 ≤ k
          · rw [abs_neg]; linarith [hlogK_bdd k hk, abs_nonneg (log2 (K2 (aPair κ) 0))]
          · have hk0 : k = 0 := by omega
            subst hk0; rw [abs_neg]; have hM0 : 0 ≤ M_log := (by dsimp only [M_log]; positivity); linarith⟩
        (by obtain ⟨B, hB⟩ := hlogw_bdd; exact ⟨4 + B, fun k => by
              have := abs_add_le (4 : ℝ) ((-1 : ℝ) * log2 (K2 w k))
              rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_mul, abs_neg, abs_one, one_mul] at this
              linarith [hB k]⟩)
        (δ := 0) (fun k hk => by rw [hpt k hk, sub_self, abs_zero]) hd
      have heq1 : K2 (fun k => -log2 (K2 (aPair κ) k)) d = K2 (fun k => 4 + (-1 : ℝ) * log2 (K2 w k)) d :=
        sub_eq_zero.mp (abs_nonpos_iff.mp hdiff0)
      rw [heq1, K2_add (f := fun _ => (4 : ℝ)) ⟨4, fun _ => by norm_num⟩ (by obtain ⟨B, hB⟩ := hlogw_bdd; exact ⟨B, fun k => by simpa using hB k⟩),
        K2_const 4 hd, K2_smul (-1)]
      ring
    have hpow_d : 2 * (1 / 2 : ℝ) ^ d = (1 / 2 : ℝ) ^ (d - 1) := by
      nth_rw 1 [show d = (d - 1) + 1 by omega]; rw [pow_succ']; ring
    unfold pairMult; linarith
  -- Step 2: Reverse variational inequality ⇒ `w d * pairMult (K2 w) d = 0` for all `d ≥ 1`!
  have hcomp : ∀ d, 1 ≤ d → w d * pairMult (K2 w) d = 0 := by
    intro d hd
    by_cases hw0 : w d = 0
    · rw [hw0, zero_mul]
    · have haP_pos : 0 < aPair κ d := by
        have hnn := zeroBgRelProb_nonneg κ (pairWord d)
        rcases eq_or_lt_of_le hnn with h | h
        · exfalso; apply hw0; change 16 * zeroBgRelProb κ (pairWord d) = 0; rw [← h, mul_zero]
        · exact h
      have hu_ext : (fun k : ℕ => if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) =
          (fun t : ℕ => (t == 0) || (t == d)) := by
        funext k; by_cases hk : k < d + 1
        · rw [dif_pos hk]; unfold pairWord; by_cases h0 : k = 0 <;> by_cases hd' : k = d <;> simp [h0, hd']
        · rw [dif_neg hk]; simp [show k ≠ 0 by omega, show k ≠ d by omega]
      have hrev_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
          K2 (fun k => log2 ((1 - ε) * K2 (aPair κ) k)) d - log2 (1 + ε * aPair κ d) + (4 - 2 * (1 / 2 : ℝ) ^ d) ≤ 0 := by
        intro ε hε0 hε1
        let g : ℕ → ℝ := fun k => log2 ((1 - ε) * K2 (aPair κ) k)
        let M_g : ℝ := |log2 ((1 - ε) * c₀)| + |log2 ((1 - ε) * M_p)| + |g 0|
        have hM_g : 0 ≤ M_g := by dsimp only [M_g]; positivity
        have hg_bdd : ∀ k, |g k| ≤ M_g := fun k => by
          by_cases hk : 1 ≤ k
          · dsimp only [g]
            have hl1 : log2 ((1 - ε) * c₀) ≤ log2 ((1 - ε) * K2 (aPair κ) k) := by
              unfold log2; exact div_le_div_of_nonneg_right
                (Real.log_le_log (by nlinarith) (by nlinarith [hK2a_lb k hk])) (le_of_lt hlog2)
            have hl2 : log2 ((1 - ε) * K2 (aPair κ) k) ≤ log2 ((1 - ε) * M_p) := by
              unfold log2; exact div_le_div_of_nonneg_right
                (Real.log_le_log (by nlinarith [hK2a_lb k hk]) (by nlinarith [hK2a_ub k hk])) (le_of_lt hlog2)
            dsimp only [M_g]; rw [abs_le]; constructor <;>
              linarith [neg_abs_le (log2 ((1 - ε) * c₀)), le_abs_self (log2 ((1 - ε) * M_p)), abs_nonneg (log2 ((1 - ε) * c₀)), abs_nonneg (log2 ((1 - ε) * M_p)), abs_nonneg (g 0)]
          · have hk0 : k = 0 := by omega
            subst hk0; dsimp only [M_g]; linarith [abs_nonneg (log2 ((1 - ε) * c₀)), abs_nonneg (log2 ((1 - ε) * M_p))]
        let C_bad : ℝ := 1 + 2 * (2 : ℝ) ^ d
        have hC_bad : 0 < C_bad := by dsimp only [C_bad]; positivity
        let C_diff : ℝ := 4 * M_p / (c₀ * Real.log 2) + 2 * M_g * (2 : ℝ) ^ d
        have hC_diff : 0 ≤ C_diff := by dsimp only [C_diff]; positivity
        have hlim_half : Filter.Tendsto (fun L' : ℕ => (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have hlim_mis : Filter.Tendsto (fun L' : ℕ =>
            |(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) -
              beliefSeq (fun k => if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) k|) -
              (4 - 2 * (1 / 2 : ℝ) ^ d)| + 6 * (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) := by
          simp_rw [show ∀ k, (if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) = ((k == 0) || (k == d)) from fun k => congrFun hu_ext k]
          have h1 : Filter.Tendsto (fun L' : ℕ =>
              (∑ k ∈ Finset.range (2 * L'), |boolToReal ((k == 0) || (k == d)) -
                beliefSeq (fun t => (t == 0) || (t == d)) k|) - (4 - 2 * (1 / 2 : ℝ) ^ d))
              Filter.atTop (nhds 0) := by
            simpa using ((excess_mismatch_pair d hd).comp
              (Filter.tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2 * n) (fun n => by dsimp only [id]; omega) Filter.tendsto_id)).sub_const (4 - 2 * (1 / 2 : ℝ) ^ d)
          simpa using h1.abs.add (hlim_half.const_mul (6 : ℝ))
        have hlim_B0 : Filter.Tendsto (fun L' : ℕ =>
            4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')
            Filter.atTop (nhds 0) := by
          have h := (tendsto_lin_pow_mul_half_pow (2 + 2)).const_mul (4 * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀)
          rw [mul_zero] at h; exact h.congr fun L' => by ring
        have hlim_bad := tendsto_err_bad (c := ε * (aPair κ d * π₀)) (p₀ := p₀) (C := C_bad)
          (mul_pos hε0 (mul_pos haP_pos hπ0)) hp0 hp0_le hC_bad
        have hlim_logB0 : Filter.Tendsto (fun L' : ℕ =>
            log2 (1 + ε * aPair κ d +
              4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'))
            Filter.atTop (nhds (log2 (1 + ε * aPair κ d))) := by
          unfold log2
          have harg : Filter.Tendsto (fun L' : ℕ => 1 + ε * aPair κ d +
              4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')
              Filter.atTop (nhds (1 + ε * aPair κ d)) := by simpa using tendsto_const_nhds.add hlim_B0
          exact ((Real.continuousAt_log (ne_of_gt (by nlinarith))).tendsto.comp harg).div_const (Real.log 2)
        obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp hlim_B0) 1 one_pos
        obtain ⟨L₂, hL₂⟩ := (Metric.tendsto_atTop.mp (hlim_half.const_mul C_bad)) 1 one_pos
        obtain ⟨L₃, hL₃⟩ := (Metric.tendsto_atTop.mp (hlim_half.const_mul (2 * M_p))) (c₀ / 2) (by linarith)
        let M_E : ℝ := |K2 g d| + C_diff + |log2 (1 + ε * aPair κ d + 1)|
        have hlim_tot : Filter.Tendsto (fun L' : ℕ =>
            ((K2 g d - C_diff * (1 / 2 : ℝ) ^ L') -
              log2 (1 + ε * aPair κ d +
                4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')) -
            (1 / 2 : ℝ) ^ L' * M_E + (4 - 2 * (1 / 2 : ℝ) ^ d) -
            (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) -
              beliefSeq (fun k => if h : k < d + 1 then pairWord d ⟨k, h⟩ else false) k|) -
              (4 - 2 * (1 / 2 : ℝ) ^ d)| + 6 * (1 / 2 : ℝ) ^ L') -
            ((6 * (L' : ℝ) + 4) * (C_bad * (1 / 2 : ℝ) ^ L' *
              (log2 (1 / (ε * (aPair κ d * π₀ * p₀ ^ (6 * L')) * (C_bad * (1 / 2 : ℝ) ^ L'))) + 2))))
            Filter.atTop (nhds (K2 g d - log2 (1 + ε * aPair κ d) + (4 - 2 * (1 / 2 : ℝ) ^ d))) := by
          have hlim_bad' : Filter.Tendsto (fun L' : ℕ =>
              (6 * (L' : ℝ) + 4) * (C_bad * (1 / 2 : ℝ) ^ L' *
                (log2 (1 / (ε * (aPair κ d * π₀ * p₀ ^ (6 * L')) * (C_bad * (1 / 2 : ℝ) ^ L'))) + 2)))
              Filter.atTop (nhds 0) := hlim_bad.congr fun L' => by simp only [mul_assoc]
          have h1 := ((((((tendsto_const_nhds (x := K2 g d)).sub (hlim_half.const_mul C_diff)).sub hlim_logB0).sub
            (hlim_half.mul_const M_E)).add (tendsto_const_nhds (x := 4 - 2 * (1 / 2 : ℝ) ^ d))).sub hlim_mis).sub hlim_bad'
          have h0 : K2 g d - C_diff * 0 - log2 (1 + ε * aPair κ d) - 0 * M_E + (4 - 2 * (1 / 2 : ℝ) ^ d) - 0 - 0 =
              K2 g d - log2 (1 + ε * aPair κ d) + (4 - 2 * (1 / 2 : ℝ) ^ d) := by ring
          rwa [h0] at h1
        refine le_of_tendsto hlim_tot ?_
        refine Filter.eventually_atTop.mpr ⟨max (max (r + d + 2) L₁) (max L₂ L₃), fun L' hL' => ?_⟩
        have hL_ge : r + d + 2 ≤ L' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL'
        have hpow_d : (1 / 2 : ℝ) ^ (L' - d) = (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ L' := by
          have h1 : (1 / 2 : ℝ) ^ L' = (1 / 2 : ℝ) ^ (L' - d) * (1 / 2 : ℝ) ^ d := by
            rw [← pow_add, show L' - d + d = L' by omega]
          rw [h1]; field_simp; rw [← mul_pow]; norm_num
        have hq_ge : 1 - 2 * (1 / 2 : ℝ) ^ (L' - d) ≤
            ∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false := by
          rw [innerPat_pair hd (by omega), sum_goodInt_pair (f := fun y => trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) y false)]; exact good_exit_prob_pair hd (by omega)
        have hq_le1 : (∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false) ≤ 1 := by
          have h1 := trapdoorTransProb_sum_all false (innerPat L' (pairWord d))
          calc (∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false)
              ≤ ∑ y : Fin (3 * L') → Bool, trapdoorTransProb false (innerPat L' (pairWord d)) y false :=
                sum_goodInt_le_univ (fun y => trapdoorTransProb false (innerPat L' (pairWord d)) y false)
                  fun y => trapdoorTransProb_nonneg _ _ _ _
            _ ≤ ∑ y : Fin (3 * L') → Bool, ∑ sT : Bool, trapdoorTransProb false (innerPat L' (pairWord d)) y sT := by
                refine Finset.sum_le_sum fun y _ => by rw [Fintype.sum_bool]; linarith [trapdoorTransProb_nonneg false (innerPat L' (pairWord d)) y true]
            _ = 1 := h1
        have hp_bad_ge : (1 / 2 : ℝ) ^ L' +
            (1 - ∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false) ≤
            C_bad * (1 / 2 : ℝ) ^ L' := by
          dsimp only [C_bad]; rw [hpow_d] at hq_ge; linarith
        have hη_le : ε * (C_bad * (1 / 2 : ℝ) ^ L') ≤ 1 / 2 := by
          have hd0 := hL₂ L' (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL')
          rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hd0; nlinarith
        have h2Mp_lt : 2 * M_p * (1 / 2 : ℝ) ^ L' < c₀ / 2 := by
          have hd0 := hL₃ L' (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL')
          rwa [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hd0
        have hR_lb : ∀ (q₁ q₂ : Fin (3 * L')), L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' →
            c₀ / 2 ≤ R_L κ L' (pairVec q₁ q₂) := fun q₁ q₂ hq => by
          have hap := (abs_le.mp (R_L_pair_approx κ hp0 (by omega) q₁ q₂ hq.1 hq.2.1 hq.2.2)).1
          linarith [hK2a_lb (q₂.1 - q₁.1) (by omega)]
        have hR_pos : ∀ yInt : GoodInt L' 2, 0 < R_L κ L' yInt.1 := fun yInt => by
          have hcard : (Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true)).card = 2 := by
            rw [← countOnes_eq_card_filter]; exact yInt.2.1
          obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
          have hmem : ∀ t, yInt.1 t = true ↔ t = a ∨ t = b := fun t => by
            have : t ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) ↔ t = a ∨ t = b := by rw [hset]; simp
            simpa using this
          have hrange : ∀ t, yInt.1 t = true → L' ≤ t.1 ∧ t.1 < 2 * L' := fun t ht => by
            by_contra hnot; have h0 := yInt.2.2 t (by omega); rw [h0] at ht; exact Bool.noConfusion ht
          have ha_r := hrange a ((hmem a).mpr (Or.inl rfl))
          have hb_r := hrange b ((hmem b).mpr (Or.inr rfl))
          rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
          · have hy : yInt.1 = pairVec a b := by
              funext t; unfold pairVec; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact hmem t
            rw [hy]; linarith [hR_lb a b ⟨ha_r.1, hlt, hb_r.2⟩]
          · have hy : yInt.1 = pairVec b a := by
              funext t; unfold pairVec; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rw [hmem t]; exact or_comm
            rw [hy]; linarith [hR_lb b a ⟨hb_r.1, hgt, ha_r.2⟩]
        have hL_half : (1 / 2 : ℝ) ^ L' ≤ 1 / 2 :=
          le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ L')) (by norm_num)
        have hineq := localvar_reverse_finite_ineq (s := 2) κ π hπ hopt hπ0 hp0 (by omega) (by omega)
          (pairWord d) (Ne.symm (patCell_ne_false (by omega) (by omega) (pairWord d) (by simp [pairWord])))
          haP_pos hR_pos (4 - 2 * (1 / 2 : ℝ) ^ d) hε0 hε1 (C_bad * (1 / 2 : ℝ) ^ L') (by positivity)
          hp_bad_ge hη_le hL_half
        dsimp only at hineq
        -- Bound `|∑ q * log2 ((1 - ε) * R_L) - K2 g d| ≤ C_diff * (1/2)^L'`!
        have hE_diff : |(∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false *
              log2 ((1 - ε) * R_L κ L' yInt.1)) - K2 g d| ≤ C_diff * (1 / 2 : ℝ) ^ L' := by
          rw [innerPat_pair hd (by omega), sum_goodInt_pair (f := fun y => trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) y false * log2 ((1 - ε) * R_L κ L' y))]
          let S_g := ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
            if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
              trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * g (q₂.1 - q₁.1)
            else 0
          have hstep1 : |(∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
                if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                  trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                    log2 ((1 - ε) * R_L κ L' (pairVec q₁ q₂))
                else 0) - S_g| ≤ (4 * M_p / (c₀ * Real.log 2)) * (1 / 2 : ℝ) ^ L' := by
            dsimp only [S_g]; rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            have hrew_sub : ∀ q₁ : Fin (3 * L'),
                (∑ q₂ : Fin (3 * L'), if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                  trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                    log2 ((1 - ε) * R_L κ L' (pairVec q₁ q₂)) else 0) -
                (∑ q₂ : Fin (3 * L'), if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                  trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * g (q₂.1 - q₁.1) else 0) =
                ∑ q₂ : Fin (3 * L'),
                  ((if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                      trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                        log2 ((1 - ε) * R_L κ L' (pairVec q₁ q₂))
                    else 0) -
                   (if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                      trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * g (q₂.1 - q₁.1)
                    else 0)) := fun q₁ => (Finset.sum_sub_distrib _ _).symm
            simp_rw [hrew_sub]
            have hsum_le : (∑ q₁ : Fin (3 * L'), |∑ q₂ : Fin (3 * L'),
                  ((if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                      trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                        log2 ((1 - ε) * R_L κ L' (pairVec q₁ q₂))
                    else 0) -
                   (if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                      trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false * g (q₂.1 - q₁.1)
                    else 0))|) ≤
                (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
                  if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                    trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false
                  else 0) * ((4 * M_p / (c₀ * Real.log 2)) * (1 / 2 : ℝ) ^ L') := by
              rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q₁ _ => ?_
              rw [Finset.sum_mul]; refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q₂ _ => ?_)
              by_cases hq : L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L'
              · rw [if_pos hq, if_pos hq, if_pos hq, ← mul_sub, abs_mul, abs_of_nonneg (trapdoorTransProb_nonneg _ _ _ _)]
                refine mul_le_mul_of_nonneg_left ?_ (trapdoorTransProb_nonneg _ _ _ _)
                dsimp only [g]
                have hlog_d := abs_log2_sub_le (c := (1 - ε) * (c₀ / 2)) (mul_pos (by linarith) (by linarith))
                  (mul_le_mul_of_nonneg_left (hR_lb q₁ q₂ hq) (by linarith)) (mul_le_mul_of_nonneg_left (show c₀ / 2 ≤ K2 (aPair κ) (q₂.1 - q₁.1) by linarith [hc₀_pos, hK2a_lb (q₂.1 - q₁.1) (by omega)]) (by linarith))
                have harg_d : |(1 - ε) * R_L κ L' (pairVec q₁ q₂) - (1 - ε) * K2 (aPair κ) (q₂.1 - q₁.1)| ≤
                    (1 - ε) * (2 * M_p * (1 / 2 : ℝ) ^ L') := by
                  rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]
                  exact mul_le_mul_of_nonneg_left (R_L_pair_approx κ hp0 (by omega) q₁ q₂ hq.1 hq.2.1 hq.2.2) (by linarith)
                calc _ ≤ ((1 - ε) * (2 * M_p * (1 / 2 : ℝ) ^ L')) / ((1 - ε) * (c₀ / 2) * Real.log 2) :=
                      le_trans hlog_d (div_le_div_of_nonneg_right harg_d
                        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hlog2)))
                  _ = (4 * M_p / (c₀ * Real.log 2)) * (1 / 2 : ℝ) ^ L' := by
                      field_simp [ne_of_gt (by linarith : 0 < 1 - ε), ne_of_gt hc₀_pos, ne_of_gt hlog2]; ring
              · rw [if_neg hq, if_neg hq, if_neg hq, sub_self, abs_zero, zero_mul]
            have hq_sum_eq : (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
                  if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                    trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false else 0) =
                ∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false := by
              rw [innerPat_pair hd (by omega), sum_goodInt_pair (f := fun y => trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) y false)]
            rw [hq_sum_eq] at hsum_le
            exact le_trans hsum_le (by nlinarith [show (0 : ℝ) ≤ (4 * M_p / (c₀ * Real.log 2)) * (1 / 2 : ℝ) ^ L' by positivity])
          have hstep2 : |S_g - K2 g d| ≤ 2 * M_g * (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ L' := by
            have := pair_goodInt_expect_approx hd (by omega : d < L') g M_g hM_g hg_bdd
            rw [hpow_d] at this; linarith
          have htri := abs_sub_le (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'),
              if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < 2 * L' then
                trapdoorTransProb false (pairVec ⟨L', by omega⟩ ⟨L' + d, by omega⟩) (pairVec q₁ q₂) false *
                  log2 ((1 - ε) * R_L κ L' (pairVec q₁ q₂)) else 0) S_g (K2 g d)
          dsimp only [C_diff]; linarith
        have hB0_le1 : 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L' ≤ 1 := by
          have hd0 := hL₁ L' (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL')
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd0; exact le_of_lt hd0
        have hlogB0_nn : 0 ≤ log2 (1 + ε * aPair κ d + 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') := by
          unfold log2; exact div_nonneg (Real.log_nonneg (by
            have : 0 ≤ 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L' := by positivity
            nlinarith)) (le_of_lt hlog2)
        have hlogB0_ub : log2 (1 + ε * aPair κ d + 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') ≤
            log2 (1 + ε * aPair κ d + 1) := by
          unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log (by
            have : 0 ≤ 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L' := by positivity
            nlinarith) (by linarith)) (le_of_lt hlog2)
        have hE_abs : |(∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false *
              log2 ((1 - ε) * R_L κ L' yInt.1)) -
            (∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false) *
              log2 (1 + ε * aPair κ d + 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')| ≤ M_E := by
          have h1 : (1 / 2 : ℝ) ^ L' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h2 := abs_sub_abs_le_abs_sub
            (∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false *
              log2 ((1 - ε) * R_L κ L' yInt.1)) (K2 g d)
          have hZ_nn : 0 ≤ ∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false :=
            Finset.sum_nonneg fun yInt _ => trapdoorTransProb_nonneg _ _ _ _
          have h3 : |(∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false) *
              log2 (1 + ε * aPair κ d + 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')| ≤
              |log2 (1 + ε * aPair κ d + 1)| := by
            rw [abs_mul, abs_of_nonneg hZ_nn, abs_of_nonneg hlogB0_nn]
            exact le_trans (le_trans (mul_le_of_le_one_left hlogB0_nn hq_le1) hlogB0_ub) (le_abs_self _)
          have hC1 : C_diff * (1 / 2 : ℝ) ^ L' ≤ C_diff := mul_le_of_le_one_right hC_diff h1
          have htri := abs_sub
            (∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false *
              log2 ((1 - ε) * R_L κ L' yInt.1))
            ((∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false) *
              log2 (1 + ε * aPair κ d + 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'))
          dsimp only [M_E]; linarith only [htri, h2, hE_diff, hC1, h3]
        have hZ_log : (∑ yInt : GoodInt L' 2, trapdoorTransProb false (innerPat L' (pairWord d)) yInt.1 false) *
            log2 (1 + ε * aPair κ d + 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') ≤
            log2 (1 + ε * aPair κ d + 4 * ((6 * (L' : ℝ) + 1) ^ (2 + 2)) * p₀⁻¹ ^ ((2 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') :=
          mul_le_of_le_one_left hlogB0_nn hq_le1
        have hmul_abs := mul_le_mul_of_nonneg_left hE_abs (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L')
        change _ ≤ 0 at hineq
        dsimp only [aPair, aTriple] at hE_diff hE_abs hZ_log hmul_abs ⊢
        linarith only [(abs_le.mp hE_diff).1, hZ_log, hmul_abs, hineq]
      -- Let `ε ↓ 0` in `hrev_eps`!
      have hrev_zero : K2 (fun k => log2 (K2 (aPair κ) k)) d + (4 - 2 * (1 / 2 : ℝ) ^ d) ≤ 0 := by
        have hpt : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
            K2 (fun k => log2 ((1 - ε) * K2 (aPair κ) k)) d =
              log2 (1 - ε) + K2 (fun k => log2 (K2 (aPair κ) k)) d := by
          intro ε hε0 hε1
          have hdiff0 := abs_K2_sub_le (f := fun k => log2 ((1 - ε) * K2 (aPair κ) k)) (g := fun k => log2 (1 - ε) + log2 (K2 (aPair κ) k))
            ⟨|log2 ((1 - ε) * c₀)| + |log2 ((1 - ε) * M_p)| + |log2 ((1 - ε) * K2 (aPair κ) 0)|, fun k => by
              by_cases hk : 1 ≤ k
              · have hl1 : log2 ((1 - ε) * c₀) ≤ log2 ((1 - ε) * K2 (aPair κ) k) := by
                  unfold log2; exact div_le_div_of_nonneg_right
                    (Real.log_le_log (by nlinarith) (by nlinarith [hK2a_lb k hk])) (le_of_lt hlog2)
                have hl2 : log2 ((1 - ε) * K2 (aPair κ) k) ≤ log2 ((1 - ε) * M_p) := by
                  unfold log2; exact div_le_div_of_nonneg_right
                    (Real.log_le_log (by nlinarith [hK2a_lb k hk]) (by nlinarith [hK2a_ub k hk])) (le_of_lt hlog2)
                rw [abs_le]; constructor <;>
                  linarith [neg_abs_le (log2 ((1 - ε) * c₀)), le_abs_self (log2 ((1 - ε) * M_p)), abs_nonneg (log2 ((1 - ε) * c₀)), abs_nonneg (log2 ((1 - ε) * M_p)), abs_nonneg (log2 ((1 - ε) * K2 (aPair κ) 0))]
              · have hk0 : k = 0 := by omega
                subst hk0; linarith [abs_nonneg (log2 ((1 - ε) * c₀)), abs_nonneg (log2 ((1 - ε) * M_p))]⟩
            ⟨|log2 (1 - ε)| + M_log + |log2 (K2 (aPair κ) 0)|, fun k => by
              by_cases hk : 1 ≤ k
              · exact le_trans (abs_add_le _ _) (by linarith [hlogK_bdd k hk, abs_nonneg (log2 (K2 (aPair κ) 0))])
              · have hk0 : k = 0 := by omega
                subst hk0; have : 0 ≤ M_log := by dsimp only [M_log]; positivity
                exact le_trans (abs_add_le _ _) (by linarith)⟩
            (δ := 0) (fun k hk => by
              have h1 : log2 ((1 - ε) * K2 (aPair κ) k) = log2 (1 - ε) + log2 (K2 (aPair κ) k) := by
                unfold log2; rw [Real.log_mul (by linarith) (ne_of_gt (lt_of_lt_of_le hc₀_pos (hK2a_lb k hk))), add_div]
              rw [h1, sub_self, abs_zero]) hd
          have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hdiff0)
          rw [heq, K2_add ⟨|log2 (1 - ε)|, fun _ => le_rfl⟩
            ⟨M_log + |log2 (K2 (aPair κ) 0)|, fun k => by
              by_cases hk : 1 ≤ k
              · linarith [hlogK_bdd k hk, abs_nonneg (log2 (K2 (aPair κ) 0))]
              · have hk0 : k = 0 := by omega
                subst hk0; have hM0 : 0 ≤ M_log := (by dsimp only [M_log]; positivity); linarith⟩,
            K2_const (log2 (1 - ε)) hd]
        have hlim_eps : Filter.Tendsto (fun n : ℕ =>
            log2 (1 - (1 / ((n : ℝ) + 3))) + K2 (fun k => log2 (K2 (aPair κ) k)) d -
            log2 (1 + (1 / ((n : ℝ) + 3)) * aPair κ d) + (4 - 2 * (1 / 2 : ℝ) ^ d))
            Filter.atTop (nhds (K2 (fun k => log2 (K2 (aPair κ) k)) d + (4 - 2 * (1 / 2 : ℝ) ^ d))) := by
          have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2) |>.congr fun n => by dsimp only [Function.comp_apply]; push_cast; ring_nf
          have h1 : Filter.Tendsto (fun n : ℕ => log2 (1 - (1 / ((n : ℝ) + 3)))) Filter.atTop (nhds 0) := by
            unfold log2
            have ha := (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using tendsto_const_nhds.sub h0)
            simpa [Real.log_one] using ha.div_const (Real.log 2)
          have h2 : Filter.Tendsto (fun n : ℕ => log2 (1 + (1 / ((n : ℝ) + 3)) * aPair κ d)) Filter.atTop (nhds 0) := by
            unfold log2
            have ha := (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using tendsto_const_nhds.add (h0.mul_const (aPair κ d)))
            simpa [Real.log_one] using ha.div_const (Real.log 2)
          simpa using ((h1.add tendsto_const_nhds).sub h2).add tendsto_const_nhds
        refine le_of_tendsto hlim_eps (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
        have hε0 : 0 < (1 : ℝ) / ((n : ℝ) + 3) := by positivity
        have hε1 : (1 : ℝ) / ((n : ℝ) + 3) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hr := hrev_eps hε0 hε1
        rwa [hpt hε0 hε1] at hr
      -- Convert `K2 (fun k => log2 (K2 (aPair κ) k)) d = -4 + K2 (fun k => log2 (K2 w k)) d`!
      have hK2_eq : K2 (fun k => log2 (K2 (aPair κ) k)) d = -4 + K2 (fun k => log2 (K2 w k)) d := by
        have hpt : ∀ k, 1 ≤ k → log2 (K2 (aPair κ) k) = (-4 : ℝ) + log2 (K2 w k) := fun k hk => by
          rw [hK2_scale]; unfold log2
          rw [Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le (by positivity) (hK2w_lb k hk))), add_div]
          have h16 : Real.log (1 / 16) / Real.log 2 = -4 := by
            rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) by norm_num, Real.log_zpow]; push_cast
            field_simp [ne_of_gt hlog2]
          rw [h16]
        have hdiff0 := abs_K2_sub_le (f := fun k => log2 (K2 (aPair κ) k)) (g := fun k => (-4 : ℝ) + log2 (K2 w k))
          ⟨M_log + |log2 (K2 (aPair κ) 0)|, fun k => by
            by_cases hk : 1 ≤ k
            · linarith [hlogK_bdd k hk, abs_nonneg (log2 (K2 (aPair κ) 0))]
            · have hk0 : k = 0 := by omega
              subst hk0; have hM0 : 0 ≤ M_log := (by dsimp only [M_log]; positivity); linarith⟩
          (by obtain ⟨B, hB⟩ := hlogw_bdd; exact ⟨4 + B, fun k => by
                have := abs_add_le (-4 : ℝ) (log2 (K2 w k))
                rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at this; linarith [hB k]⟩)
          (δ := 0) (fun k hk => by rw [hpt k hk, sub_self, abs_zero]) hd
        have heq1 := sub_eq_zero.mp (abs_nonpos_iff.mp hdiff0)
        rw [heq1, K2_add (f := fun _ => (-4 : ℝ)) ⟨4, fun _ => by norm_num⟩ hlogw_bdd, K2_const (-4) hd]
      have hpow_d : 2 * (1 / 2 : ℝ) ^ d = (1 / 2 : ℝ) ^ (d - 1) := by
        nth_rw 1 [show d = (d - 1) + 1 by omega]; rw [pow_succ']; ring
      have hle0 : pairMult (K2 w) d ≤ 0 := by unfold pairMult; linarith
      have hge0 := hmult_nn d hd
      rw [show pairMult (K2 w) d = 0 by linarith, mul_zero]
  exact ⟨hw_nn, ⟨r, hw_ev1⟩, fun d hd => lt_of_lt_of_le (by positivity) (hK2w_lb d hd), hmult_nn, hcomp⟩

/-! ### 5. Lemma 7 (Part 3): Triple KKT System `IsTripleKKTSolution r (64 * aTriple κ)` -/

set_option maxHeartbeats 1200000 in
/-- **Lemma 7 (`lem:localvar`), weight `s = 3`**:
For any optimal stationary order-`r` Markov chain `(κ, π)` with `5 ≤ r`, `0 < π_ctx(0^r)`, and
`0 < p₀`, the rescaled triple relative probabilities `W i j := 64 * aTriple κ i j` solve the
order-`r` triple KKT system (`IsTripleKKTSolution r W`). -/
theorem lemma_localvar_triple {r : ℕ} (hr : 5 ≤ r) (κ : MarkovKernel r) (π : ProbDist (JointState r))
    (hπ : IsJointStationary κ π)
    (hopt : (markovStationaryProcess κ π hπ).statRate = C_TD)
    (hπ0 : 0 < (ctxMarginal π).pmf (zeroCtx r))
    (hp0 : 0 < κ.stepProb (zeroCtx r) false) :
    IsTripleKKTSolution r (fun i j => 64 * aTriple κ i j) := by
  let p₀ := κ.stepProb (zeroCtx r) false
  let π₀ := (ctxMarginal π).pmf (zeroCtx r)
  have hp0_le : p₀ ≤ 1 := by dsimp only [p₀, MarkovKernel.stepProb]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [κ.nonneg (zeroCtx r)]
  have ha1 : a1 κ = 1 / 4 := lemma_localvar_singleton κ π hπ hopt hπ0 hp0
  have hpair_kkt : IsPairKKTSolution (fun d => 16 * aPair κ d) :=
    lemma_localvar_pair κ π hπ hopt hπ0 hp0
  have hpair_eq : ∀ d, 1 ≤ d → 16 * aPair κ d = w_pair d :=
    prop_isolated_pair.2.2.2.2.2.2.2 (fun d => 16 * aPair κ d) hpair_kkt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let W : ℕ → ℕ → ℝ := fun i j => 64 * aTriple κ i j
  have hW_nn : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ W i j := fun i j _ _ =>
    mul_nonneg (by norm_num) (zeroBgRelProb_nonneg κ (tripleWord i j))
  have hW_sep_i : ∀ i j, r < i → 1 ≤ j → W i j = w_pair j := fun i j hi hj => by
    dsimp only [W]
    rw [aTriple_eq_a1_mul_aPair κ hp0 (by omega) hj, ha1]
    have := hpair_eq j hj; linarith
  have hW_sep_j : ∀ i j, 1 ≤ i → r < j → W i j = w_pair i := fun i j hi hj => by
    dsimp only [W]
    rw [aTriple_eq_aPair_mul_a1 κ hp0 hi (by omega), ha1]
    have := hpair_eq i hi; linarith
  let M_t : ℝ := p₀⁻¹ ^ (3 * (r + 1))
  have hM_t_pos : 0 < M_t := by dsimp only [M_t]; positivity
  have haT_bdd : ∀ a b, |aTriple κ a b| ≤ M_t := fun a b => aTriple_abs_le κ hp0 a b
  have hW_bdd : TableBounded W := ⟨64 * M_t, fun a b _ _ => by
    dsimp only [W]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
    exact mul_le_mul_of_nonneg_left (haT_bdd a b) (by norm_num)⟩
  have hKT_scale : ∀ a b, KTripleT (aTriple κ) a b = (1 / 64 : ℝ) * KTripleT W a b := fun a b => by
    unfold KTripleT
    have : tableRev (aTriple κ) = fun x y => (1 / 64 : ℝ) * tableRev W x y := by
      funext x y; dsimp only [tableRev, W]; ring
    rw [this, KTriple_smul]
  have hKTw_lb : ∀ a b, 1 ≤ a → 1 ≤ b → (1 / 2 : ℝ) ^ (r + 10) ≤ KTripleT W a b :=
    KTripleT_unif_lower hW_nn hW_sep_i hW_bdd
  let c₀ : ℝ := (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (r + 10)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hKTa_lb : ∀ a b, 1 ≤ a → 1 ≤ b → c₀ ≤ KTripleT (aTriple κ) a b := fun a b ha hb => by
    rw [hKT_scale]; exact mul_le_mul_of_nonneg_left (hKTw_lb a b ha hb) (by norm_num)
  have hKTa_ub : ∀ a b, 1 ≤ a → 1 ≤ b → KTripleT (aTriple κ) a b ≤ M_t := fun a b ha hb => by
    unfold KTripleT
    have := abs_KTriple_sub_le (g := fun _ _ => (0 : ℝ)) ⟨M_t, fun x y _ _ => haT_bdd y x⟩ ⟨0, fun _ _ _ _ => by simp⟩
      (δ := M_t) (fun x y _ _ => by simpa [tableRev] using haT_bdd y x) hb ha
    rw [KTriple_const 0 hb ha, sub_zero] at this; exact (abs_le.mp this).2
  let M_log : ℝ := |log2 c₀| + |log2 M_t|
  have hlogK_bdd : ∀ a b, 1 ≤ a → 1 ≤ b → |log2 (KTripleT (aTriple κ) a b)| ≤ M_log := fun a b ha hb => by
    have hl1 : log2 c₀ ≤ log2 (KTripleT (aTriple κ) a b) := by
      unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log hc₀_pos (hKTa_lb a b ha hb)) (le_of_lt hlog2)
    have hl2 : log2 (KTripleT (aTriple κ) a b) ≤ log2 M_t := by
      unfold log2; exact div_le_div_of_nonneg_right
        (Real.log_le_log (lt_of_lt_of_le hc₀_pos (hKTa_lb a b ha hb)) (hKTa_ub a b ha hb)) (le_of_lt hlog2)
    dsimp only [M_log]; rw [abs_le]; constructor <;> linarith [neg_abs_le (log2 c₀), le_abs_self (log2 M_t), abs_nonneg (log2 c₀), abs_nonneg (log2 M_t)]
  have hlogW_bdd : TableBounded (fun a b => log2 (KTripleT W a b)) := ⟨M_log + 6, fun a b ha hb => by
    have hrel : log2 (KTripleT (aTriple κ) a b) = -6 + log2 (KTripleT W a b) := by
      rw [hKT_scale]; unfold log2
      rw [Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le (by positivity) (hKTw_lb a b ha hb))), add_div]
      have h64 : Real.log (1 / 64) / Real.log 2 = -6 := by
        rw [show (1 / 64 : ℝ) = (2 : ℝ) ^ (-6 : ℤ) by norm_num, Real.log_zpow]; push_cast
        field_simp [ne_of_gt hlog2]
      rw [h64]
    have := abs_le.mp (hlogK_bdd a b ha hb)
    rw [hrel] at this; rw [abs_le]; constructor <;> linarith⟩
  -- Step 1: Forward variational inequality ⇒ `0 ≤ tripleLambda (KTripleT W) i j` for all `i, j ≥ 1`!
  have hL_nn : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ tripleLambda (KTripleT W) i j := by
    intro i j hi hj
    have hu_ext : (fun k : ℕ => if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) =
        (fun t : ℕ => (t == 0) || (t == i) || (t == i + j)) := by
      funext k; by_cases hk : k < i + j + 1
      · rw [dif_pos hk]; unfold tripleWord
        by_cases h0 : k = 0 <;> by_cases hi' : k = i <;> by_cases hij' : k = i + j <;> simp [h0, hi', hij']
      · rw [dif_neg hk]; simp [show k ≠ 0 by omega, show k ≠ i by omega, show k ≠ i + j by omega]
    have hfwd_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        KTriple (fun a b => -log2 ((KTripleT (aTriple κ) a b + ε) / (1 - ε))) i j - (6 - tripleCost i j) ≤ 0 := by
      intro ε hε0 hε1
      let g : ℕ → ℕ → ℝ := fun a b => if 1 ≤ a ∧ 1 ≤ b then -log2 ((KTripleT (aTriple κ) a b + ε) / (1 - ε)) else 0
      let M_g : ℝ := |log2 (ε / (1 - ε))| + |log2 ((M_t + 1) / (1 - ε))|
      have hM_g : 0 ≤ M_g := by dsimp only [M_g]; positivity
      have hg_bdd : ∀ a b, |g a b| ≤ M_g := fun a b => by
        dsimp only [g]; split_ifs with hab
        · rw [abs_neg]
          have hl1 : log2 (ε / (1 - ε)) ≤ log2 ((KTripleT (aTriple κ) a b + ε) / (1 - ε)) := by
            unfold log2; exact div_le_div_of_nonneg_right
              (Real.log_le_log (div_pos hε0 (by linarith))
                (div_le_div_of_nonneg_right (by linarith [hKTa_lb a b hab.1 hab.2]) (by linarith)))
              (le_of_lt hlog2)
          have hl2 : log2 ((KTripleT (aTriple κ) a b + ε) / (1 - ε)) ≤ log2 ((M_t + 1) / (1 - ε)) := by
            unfold log2; exact div_le_div_of_nonneg_right
              (Real.log_le_log (div_pos (by linarith [hKTa_lb a b hab.1 hab.2]) (by linarith))
                (div_le_div_of_nonneg_right (by linarith [hKTa_ub a b hab.1 hab.2]) (by linarith)))
              (le_of_lt hlog2)
          dsimp only [M_g]; rw [abs_le]; constructor <;>
            linarith [neg_abs_le (log2 (ε / (1 - ε))), le_abs_self (log2 ((M_t + 1) / (1 - ε))), abs_nonneg (log2 (ε / (1 - ε))), abs_nonneg (log2 ((M_t + 1) / (1 - ε)))]
        · simpa using hM_g
      have hKg_eq : KTriple g i j = KTriple (fun a b => -log2 ((KTripleT (aTriple κ) a b + ε) / (1 - ε))) i j := by
        have hdiff0 := abs_KTriple_sub_le (f := g) (g := fun a b => -log2 ((KTripleT (aTriple κ) a b + ε) / (1 - ε)))
          ⟨M_g, fun a b _ _ => hg_bdd a b⟩
          ⟨M_g, fun a b ha hb => by simpa [g, ha, hb] using hg_bdd a b⟩ (δ := 0)
          (fun a b ha hb => by simp [g, ha, hb]) hi hj
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff0)
      rw [← hKg_eq]
      let C_bad : ℝ := 1 + 4 * (2 : ℝ) ^ (i + j)
      have hC_bad : 0 < C_bad := by dsimp only [C_bad]; positivity
      let C_diff : ℝ := 8 * M_t / (ε * Real.log 2) + 4 * M_g * (2 : ℝ) ^ (i + j)
      have hC_diff : 0 ≤ C_diff := by dsimp only [C_diff]; positivity
      have hlim_half : Filter.Tendsto (fun L' : ℕ => (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlim_mis : Filter.Tendsto (fun L' : ℕ =>
          |(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) -
            beliefSeq (fun k => if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) k|) -
            (6 - tripleCost i j)| + 6 * (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) := by
        simp_rw [show ∀ k, (if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) = ((k == 0) || (k == i) || (k == i + j)) from fun k => congrFun hu_ext k]
        have h1 : Filter.Tendsto (fun L' : ℕ =>
            (∑ k ∈ Finset.range (2 * L'), |boolToReal ((k == 0) || (k == i) || (k == i + j)) -
              beliefSeq (fun t => (t == 0) || (t == i) || (t == i + j)) k|) - (6 - tripleCost i j))
            Filter.atTop (nhds 0) := by
          simpa using ((excess_mismatch_triple i j hi hj).comp
            (Filter.tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2 * n) (fun n => by dsimp only [id]; omega) Filter.tendsto_id)).sub_const (6 - tripleCost i j)
        simpa using h1.abs.add (hlim_half.const_mul (6 : ℝ))
      have hlim_pin : Filter.Tendsto (fun L' : ℕ =>
          (1 / (ε * Real.log 2)) *
            (2 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'))
          Filter.atTop (nhds 0) := by
        have h := (tendsto_lin_pow_mul_half_pow (3 + 2)).const_mul
          ((1 / (ε * Real.log 2)) * (2 * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀))
        rw [mul_zero] at h; exact h.congr fun L' => by ring
      have hlim_bad := tendsto_err_bad (c := ε * π₀) (p₀ := p₀) (C := C_bad)
        (mul_pos hε0 hπ0) hp0 hp0_le hC_bad
      let M_E : ℝ := |KTriple g i j| + C_diff
      have hlim_tot : Filter.Tendsto (fun L' : ℕ =>
          (KTriple g i j - C_diff * (1 / 2 : ℝ) ^ L') - (1 / 2 : ℝ) ^ L' * M_E - (6 - tripleCost i j) -
          (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) -
            beliefSeq (fun k => if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) k|) -
            (6 - tripleCost i j)| + 6 * (1 / 2 : ℝ) ^ L') -
          ((1 / (ε * Real.log 2)) *
            (2 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')) -
          ((6 * (L' : ℝ) + 4) * (C_bad * (1 / 2 : ℝ) ^ L' *
            (log2 (1 / (ε * (π₀ * p₀ ^ (6 * L')) * (C_bad * (1 / 2 : ℝ) ^ L'))) + 2))))
          Filter.atTop (nhds (KTriple g i j - (6 - tripleCost i j))) := by
        have hlim_bad' : Filter.Tendsto (fun L' : ℕ =>
            (6 * (L' : ℝ) + 4) * (C_bad * (1 / 2 : ℝ) ^ L' *
              (log2 (1 / (ε * (π₀ * p₀ ^ (6 * L')) * (C_bad * (1 / 2 : ℝ) ^ L'))) + 2)))
            Filter.atTop (nhds 0) := hlim_bad.congr fun L' => by simp only [mul_assoc]
        have h1 := ((((((tendsto_const_nhds (x := KTriple g i j)).sub (hlim_half.const_mul C_diff)).sub (hlim_half.mul_const M_E)).sub
          (tendsto_const_nhds (x := 6 - tripleCost i j))).sub hlim_mis).sub hlim_pin).sub hlim_bad'
        have h0 : KTriple g i j - C_diff * 0 - 0 * M_E - (6 - tripleCost i j) - 0 - 0 - 0 =
            KTriple g i j - (6 - tripleCost i j) := by ring
        rwa [h0] at h1
      refine le_of_tendsto hlim_tot ?_
      obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp (hlim_half.const_mul C_bad)) 1 one_pos
      refine Filter.eventually_atTop.mpr ⟨max (r + i + j + 2) L₀, fun L' hL' => ?_⟩
      have hL_ge : r + i + j + 2 ≤ L' := le_trans (le_max_left _ _) hL'
      have hpow_ij : (1 / 2 : ℝ) ^ (L' - i - j) = (2 : ℝ) ^ (i + j) * (1 / 2 : ℝ) ^ L' := by
        have h1 : (1 / 2 : ℝ) ^ L' = (1 / 2 : ℝ) ^ (L' - i - j) * (1 / 2 : ℝ) ^ (i + j) := by
          rw [← pow_add, show L' - i - j + (i + j) = L' by omega]
        rw [h1]; field_simp; rw [← mul_pow]; norm_num
      have hq_ge : 1 - 4 * (1 / 2 : ℝ) ^ (L' - i - j) ≤
          ∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false := by
        rw [innerPat_triple hi hj (by omega), sum_goodInt_triple (f := fun y => trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y false)]
        exact good_exit_prob_triple hi hj (by omega)
      have hp_bad_ge : (1 / 2 : ℝ) ^ L' +
          (1 - ∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false) ≤
          C_bad * (1 / 2 : ℝ) ^ L' := by
        dsimp only [C_bad]; rw [hpow_ij] at hq_ge; linarith
      have hη_le : ε * (C_bad * (1 / 2 : ℝ) ^ L') ≤ 1 / 2 := by
        have hd0 := hL₀ L' (le_trans (le_max_right _ _) hL')
        rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hd0; nlinarith
      have hineq := localvar_forward_finite_ineq (s := 3) κ π hπ hopt hπ0 hp0 (by omega) (by omega)
        (tripleWord i j) (patCell_ne_false (by omega) (by omega) (tripleWord i j) (by simp [tripleWord]))
        (6 - tripleCost i j) hε0 hε1 (C_bad * (1 / 2 : ℝ) ^ L') (by positivity) hp_bad_ge hη_le
      dsimp only at hineq
      -- Bound `|E_fwd - KTriple g i j| ≤ C_diff * (1/2)^L'`!
      have hE_diff : |(∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false *
            (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))) - KTriple g i j| ≤ C_diff * (1 / 2 : ℝ) ^ L' := by
        rw [innerPat_triple hi hj (by omega), sum_goodInt_triple (f := fun y => trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y false * (-log2 ((R_L κ L' y + ε) / (1 - ε))))]
        let S_g := ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
          if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
            trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
              (tripleVec q₁ q₂ q₃) false * g (q₂.1 - q₁.1) (q₃.1 - q₂.1)
          else 0
        have hstep1 : |(∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
              if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                  (tripleVec q₁ q₂ q₃) false * (-log2 ((R_L κ L' (tripleVec q₁ q₂ q₃) + ε) / (1 - ε)))
              else 0) - S_g| ≤ (8 * M_t / (ε * Real.log 2)) * (1 / 2 : ℝ) ^ L' := by
          dsimp only [S_g]; rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          have hq_le1 : (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
                if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                  trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                    (tripleVec q₁ q₂ q₃) false else 0) ≤ 1 := by
            rw [← sum_goodInt_triple (f := fun y =>
              trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y false)]
            have h1 := trapdoorTransProb_sum_all false
              (tripleVec (⟨L', by omega⟩ : Fin (3 * L')) ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
            calc _ ≤ ∑ y : Fin (3 * L') → Bool,
                  trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y false :=
                    sum_goodInt_le_univ (fun y => trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y false)
                      fun y => trapdoorTransProb_nonneg _ _ _ _
              _ ≤ ∑ y : Fin (3 * L') → Bool, ∑ sT : Bool,
                  trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y sT := by
                    refine Finset.sum_le_sum fun y _ => by rw [Fintype.sum_bool]; linarith [trapdoorTransProb_nonneg false (tripleVec (⟨L', by omega⟩ : Fin (3 * L')) ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y true]
              _ = 1 := h1
          have hsum_le : (∑ q₁ : Fin (3 * L'), |(∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
                if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                  trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                    (tripleVec q₁ q₂ q₃) false * (-log2 ((R_L κ L' (tripleVec q₁ q₂ q₃) + ε) / (1 - ε))) else 0) -
               (∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
                if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                  trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                    (tripleVec q₁ q₂ q₃) false * g (q₂.1 - q₁.1) (q₃.1 - q₂.1) else 0)|) ≤
              (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
                if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                  trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                    (tripleVec q₁ q₂ q₃) false else 0) * ((8 * M_t / (ε * Real.log 2)) * (1 / 2 : ℝ) ^ L') := by
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q₁ _ => ?_
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q₂ _ => ?_)
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q₃ _ => ?_)
            by_cases hq : L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L'
            · rw [if_pos hq, if_pos hq, if_pos hq, ← mul_sub, abs_mul, abs_of_nonneg (trapdoorTransProb_nonneg _ _ _ _)]
              refine mul_le_mul_of_nonneg_left ?_ (trapdoorTransProb_nonneg _ _ _ _)
              dsimp only [g]; rw [if_pos ⟨by omega, by omega⟩, neg_sub_neg, abs_sub_comm]
              have hlog_d := abs_log2_sub_le (c := ε) hε0
                (by have : ε ≤ ε / (1 - ε) := le_div_self (le_of_lt hε0) (by linarith) (by linarith)
                    have : ε / (1 - ε) ≤ (R_L κ L' (tripleVec q₁ q₂ q₃) + ε) / (1 - ε) :=
                      div_le_div_of_nonneg_right (by linarith [R_L_nonneg κ L' (tripleVec q₁ q₂ q₃)]) (by linarith)
                    linarith)
                (by have : ε ≤ ε / (1 - ε) := le_div_self (le_of_lt hε0) (by linarith) (by linarith)
                    have : ε / (1 - ε) ≤ (KTripleT (aTriple κ) (q₂.1 - q₁.1) (q₃.1 - q₂.1) + ε) / (1 - ε) :=
                      div_le_div_of_nonneg_right (by linarith [hKTa_lb (q₂.1 - q₁.1) (q₃.1 - q₂.1) (by omega) (by omega)]) (by linarith)
                    linarith)
              have harg_d : |(R_L κ L' (tripleVec q₁ q₂ q₃) + ε) / (1 - ε) -
                    (KTripleT (aTriple κ) (q₂.1 - q₁.1) (q₃.1 - q₂.1) + ε) / (1 - ε)| ≤
                  8 * M_t * (1 / 2 : ℝ) ^ L' := by
                rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos (by linarith : 0 < 1 - ε)]
                have hap := R_L_triple_approx κ hp0 (by omega) q₁ q₂ q₃ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
                have hle : |R_L κ L' (tripleVec q₁ q₂ q₃) - KTripleT (aTriple κ) (q₂.1 - q₁.1) (q₃.1 - q₂.1)| / (1 - ε) ≤
                    (4 * M_t * (1 / 2 : ℝ) ^ L') / (1 / 2) :=
                  div_le_div₀ (by positivity) hap (by norm_num) (by linarith)
                linarith
              calc _ ≤ (8 * M_t * (1 / 2 : ℝ) ^ L') / (ε * Real.log 2) :=
                    le_trans hlog_d (div_le_div_of_nonneg_right harg_d (by positivity))
                _ = (8 * M_t / (ε * Real.log 2)) * (1 / 2 : ℝ) ^ L' := by ring
            · rw [if_neg hq, if_neg hq, if_neg hq, sub_self, abs_zero, zero_mul]
          exact le_trans hsum_le (by nlinarith [show (0 : ℝ) ≤ (8 * M_t / (ε * Real.log 2)) * (1 / 2 : ℝ) ^ L' by positivity])
        have hstep2 : |S_g - KTriple g i j| ≤ 4 * M_g * (2 : ℝ) ^ (i + j) * (1 / 2 : ℝ) ^ L' := by
          have := triple_goodInt_expect_approx hi hj (by omega : i + j < L') g M_g hM_g hg_bdd
          rw [hpow_ij] at this; linarith
        have htri := abs_sub_le (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
            if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
              trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                (tripleVec q₁ q₂ q₃) false * (-log2 ((R_L κ L' (tripleVec q₁ q₂ q₃) + ε) / (1 - ε))) else 0)
            S_g (KTriple g i j)
        dsimp only [C_diff]; linarith
      have hE_abs : |∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false *
            (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))| ≤ M_E := by
        have h1 : (1 / 2 : ℝ) ^ L' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 := abs_sub_abs_le_abs_sub
          (∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false *
            (-log2 ((R_L κ L' yInt.1 + ε) / (1 - ε)))) (KTriple g i j)
        dsimp only [M_E]; nlinarith
      have hmul_abs := mul_le_mul_of_nonneg_left hE_abs (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L')
      linarith [(abs_le.mp hE_diff).1]
    -- Let `ε ↓ 0` in `hfwd_eps`!
    have hlim_zero : KTriple (fun a b => -log2 (KTripleT (aTriple κ) a b)) i j - (6 - tripleCost i j) ≤ 0 := by
      by_contra hgt; push Not at hgt
      set δ := KTriple (fun a b => -log2 (KTripleT (aTriple κ) a b)) i j - (6 - tripleCost i j)
      let C_ε : ℝ := 2 * (1 + M_t) / (c₀ * Real.log 2)
      have hC_ε : 0 < C_ε := by dsimp only [C_ε]; positivity
      let ε := min (δ / (2 * C_ε)) (1 / 4)
      have hε0 : 0 < ε := lt_min (div_pos hgt (by linarith)) (by norm_num)
      have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hε_le : C_ε * ε ≤ δ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (min_le_left (δ / (2 * C_ε)) (1 / 4)) (le_of_lt hC_ε)
        have h2 : C_ε * (δ / (2 * C_ε)) = δ / 2 := by field_simp [ne_of_gt hC_ε]
        linarith
      have hdiff : |KTriple (fun a b => -log2 ((KTripleT (aTriple κ) a b + ε) / (1 - ε))) i j -
          KTriple (fun a b => -log2 (KTripleT (aTriple κ) a b)) i j| ≤ C_ε * ε := by
        refine abs_KTriple_sub_le
          ⟨|log2 (ε / (1 - ε))| + |log2 ((M_t + 1) / (1 - ε))|, fun a b ha hb => by
            rw [abs_neg]
            have hl1 : log2 (ε / (1 - ε)) ≤ log2 ((KTripleT (aTriple κ) a b + ε) / (1 - ε)) := by
              unfold log2; exact div_le_div_of_nonneg_right
                (Real.log_le_log (div_pos hε0 (by linarith))
                  (div_le_div_of_nonneg_right (by linarith [hKTa_lb a b ha hb]) (by linarith)))
                (le_of_lt hlog2)
            have hl2 : log2 ((KTripleT (aTriple κ) a b + ε) / (1 - ε)) ≤ log2 ((M_t + 1) / (1 - ε)) := by
              unfold log2; exact div_le_div_of_nonneg_right
                (Real.log_le_log (div_pos (by linarith [hKTa_lb a b ha hb]) (by linarith))
                  (div_le_div_of_nonneg_right (by linarith [hKTa_ub a b ha hb]) (by linarith)))
                (le_of_lt hlog2)
            rw [abs_le]; constructor <;>
              linarith [neg_abs_le (log2 (ε / (1 - ε))), le_abs_self (log2 ((M_t + 1) / (1 - ε))), abs_nonneg (log2 (ε / (1 - ε))), abs_nonneg (log2 ((M_t + 1) / (1 - ε)))]⟩
          ⟨M_log, fun a b ha hb => by rw [abs_neg]; exact hlogK_bdd a b ha hb⟩
          (fun a b ha hb => by
            rw [neg_sub_neg, abs_sub_comm]
            have h1 := abs_log2_sub_le hc₀_pos
              (by have : KTripleT (aTriple κ) a b ≤ (KTripleT (aTriple κ) a b + ε) / (1 - ε) := by
                    rw [le_div_iff₀ (by linarith)]; nlinarith [hKTa_lb a b ha hb]
                  linarith [hKTa_lb a b ha hb])
              (hKTa_lb a b ha hb)
            have h2 : |(KTripleT (aTriple κ) a b + ε) / (1 - ε) - KTripleT (aTriple κ) a b| ≤ 2 * (1 + M_t) * ε := by
              have hrew : (KTripleT (aTriple κ) a b + ε) / (1 - ε) - KTripleT (aTriple κ) a b =
                  ε * (1 + KTripleT (aTriple κ) a b) / (1 - ε) := by
                field_simp [ne_of_gt (by linarith : 0 < 1 - ε)]; ring
              rw [hrew, abs_of_nonneg (div_nonneg (mul_nonneg (le_of_lt hε0) (by linarith [hKTa_lb a b ha hb])) (by linarith))]
              have hle : ε * (1 + KTripleT (aTriple κ) a b) / (1 - ε) ≤ (ε * (1 + M_t)) / (1 / 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left (by linarith [hKTa_ub a b ha hb]) (le_of_lt hε0)) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
              linarith
            calc _ ≤ (2 * (1 + M_t) * ε) / (c₀ * Real.log 2) := le_trans h1 (div_le_div_of_nonneg_right h2 (by positivity))
              _ = C_ε * ε := by dsimp only [C_ε]; ring)
          hi hj
      have h1 := hfwd_eps hε0 hε1
      linarith [(abs_le.mp hdiff).1]
    have hKT_eq : KTriple (fun a b => -log2 (KTripleT (aTriple κ) a b)) i j =
        6 - KTriple (fun a b => log2 (KTripleT W a b)) i j := by
      have hpt : ∀ a b, 1 ≤ a → 1 ≤ b → -log2 (KTripleT (aTriple κ) a b) = 6 + (-1 : ℝ) * log2 (KTripleT W a b) := by
        intro a b ha hb
        rw [hKT_scale]; unfold log2
        rw [Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le (by positivity) (hKTw_lb a b ha hb))), add_div]
        have h64 : Real.log (1 / 64) / Real.log 2 = -6 := by
          rw [show (1 / 64 : ℝ) = (2 : ℝ) ^ (-6 : ℤ) by norm_num, Real.log_zpow]; push_cast
          field_simp [ne_of_gt hlog2]
        rw [h64]; ring
      have hdiff0 := abs_KTriple_sub_le (f := fun a b => -log2 (KTripleT (aTriple κ) a b)) (g := fun a b => 6 + (-1 : ℝ) * log2 (KTripleT W a b)) ⟨M_log, fun a b ha hb => by rw [abs_neg]; exact hlogK_bdd a b ha hb⟩
        (by obtain ⟨B, hB⟩ := hlogW_bdd; exact ⟨6 + B, fun a b ha hb => by
              have := abs_add_le (6 : ℝ) ((-1 : ℝ) * log2 (KTripleT W a b))
              rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_mul, abs_neg, abs_one, one_mul] at this
              linarith [hB a b ha hb]⟩)
        (δ := 0) (fun a b ha hb => by rw [hpt a b ha hb, sub_self, abs_zero]) hi hj
      have heq1 := sub_eq_zero.mp (abs_nonpos_iff.mp hdiff0)
      rw [heq1, KTriple_add ⟨6, fun _ _ _ _ => by norm_num⟩
        (by obtain ⟨B, hB⟩ := hlogW_bdd; exact ⟨B, fun a b ha hb => by simpa using hB a b ha hb⟩),
        KTriple_const 6 hi hj, KTriple_smul (-1)]
      ring
    unfold tripleLambda; linarith
  -- Step 2: Reverse variational inequality ⇒ `W i j * tripleLambda (KTripleT W) i j = 0` for all `i, j ≥ 1`!
  have hcomp : ∀ i j, 1 ≤ i → 1 ≤ j → W i j * tripleLambda (KTripleT W) i j = 0 := by
    intro i j hi hj
    by_cases hW0 : W i j = 0
    · rw [hW0, zero_mul]
    · have haT_pos : 0 < aTriple κ i j := by
        have hnn := zeroBgRelProb_nonneg κ (tripleWord i j)
        rcases eq_or_lt_of_le hnn with h | h
        · exfalso; apply hW0; change 64 * zeroBgRelProb κ (tripleWord i j) = 0; rw [← h, mul_zero]
        · exact h
      have hu_ext : (fun k : ℕ => if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) =
          (fun t : ℕ => (t == 0) || (t == i) || (t == i + j)) := by
        funext k; by_cases hk : k < i + j + 1
        · rw [dif_pos hk]; unfold tripleWord
          by_cases h0 : k = 0 <;> by_cases hi' : k = i <;> by_cases hij' : k = i + j <;> simp [h0, hi', hij']
        · rw [dif_neg hk]; simp [show k ≠ 0 by omega, show k ≠ i by omega, show k ≠ i + j by omega]
      have hrev_eps : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
          KTriple (fun a b => log2 ((1 - ε) * KTripleT (aTriple κ) a b)) i j -
            log2 (1 + ε * aTriple κ i j) + (6 - tripleCost i j) ≤ 0 := by
        intro ε hε0 hε1
        let g : ℕ → ℕ → ℝ := fun a b => if 1 ≤ a ∧ 1 ≤ b then log2 ((1 - ε) * KTripleT (aTriple κ) a b) else 0
        let M_g : ℝ := |log2 ((1 - ε) * c₀)| + |log2 ((1 - ε) * M_t)|
        have hM_g : 0 ≤ M_g := by dsimp only [M_g]; positivity
        have hg_bdd : ∀ a b, |g a b| ≤ M_g := fun a b => by
          dsimp only [g]; split_ifs with hab
          · have hl1 : log2 ((1 - ε) * c₀) ≤ log2 ((1 - ε) * KTripleT (aTriple κ) a b) := by
              unfold log2; exact div_le_div_of_nonneg_right
                (Real.log_le_log (by nlinarith) (by nlinarith [hKTa_lb a b hab.1 hab.2])) (le_of_lt hlog2)
            have hl2 : log2 ((1 - ε) * KTripleT (aTriple κ) a b) ≤ log2 ((1 - ε) * M_t) := by
              unfold log2; exact div_le_div_of_nonneg_right
                (Real.log_le_log (by nlinarith [hKTa_lb a b hab.1 hab.2]) (by nlinarith [hKTa_ub a b hab.1 hab.2])) (le_of_lt hlog2)
            dsimp only [M_g]; rw [abs_le]; constructor <;>
              linarith [neg_abs_le (log2 ((1 - ε) * c₀)), le_abs_self (log2 ((1 - ε) * M_t)), abs_nonneg (log2 ((1 - ε) * c₀)), abs_nonneg (log2 ((1 - ε) * M_t))]
          · simpa using hM_g
        have hKg_eq : KTriple g i j = KTriple (fun a b => log2 ((1 - ε) * KTripleT (aTriple κ) a b)) i j := by
          have hdiff0 := abs_KTriple_sub_le (f := g) (g := fun a b => log2 ((1 - ε) * KTripleT (aTriple κ) a b))
            ⟨M_g, fun a b _ _ => hg_bdd a b⟩
            ⟨M_g, fun a b ha hb => by simpa [g, ha, hb] using hg_bdd a b⟩ (δ := 0)
            (fun a b ha hb => by simp [g, ha, hb]) hi hj
          exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff0)
        rw [← hKg_eq]
        let C_bad : ℝ := 1 + 4 * (2 : ℝ) ^ (i + j)
        have hC_bad : 0 < C_bad := by dsimp only [C_bad]; positivity
        let C_diff : ℝ := 8 * M_t / (c₀ * Real.log 2) + 4 * M_g * (2 : ℝ) ^ (i + j)
        have hC_diff : 0 ≤ C_diff := by dsimp only [C_diff]; positivity
        have hlim_half : Filter.Tendsto (fun L' : ℕ => (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have hlim_mis : Filter.Tendsto (fun L' : ℕ =>
            |(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) -
              beliefSeq (fun k => if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) k|) -
              (6 - tripleCost i j)| + 6 * (1 / 2 : ℝ) ^ L') Filter.atTop (nhds 0) := by
          simp_rw [show ∀ k, (if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) = ((k == 0) || (k == i) || (k == i + j)) from fun k => congrFun hu_ext k]
          have h1 : Filter.Tendsto (fun L' : ℕ =>
              (∑ k ∈ Finset.range (2 * L'), |boolToReal ((k == 0) || (k == i) || (k == i + j)) -
                beliefSeq (fun t => (t == 0) || (t == i) || (t == i + j)) k|) - (6 - tripleCost i j))
              Filter.atTop (nhds 0) := by
            simpa using ((excess_mismatch_triple i j hi hj).comp
              (Filter.tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2 * n) (fun n => by dsimp only [id]; omega) Filter.tendsto_id)).sub_const (6 - tripleCost i j)
          simpa using h1.abs.add (hlim_half.const_mul (6 : ℝ))
        have hlim_B0 : Filter.Tendsto (fun L' : ℕ =>
            4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')
            Filter.atTop (nhds 0) := by
          have h := (tendsto_lin_pow_mul_half_pow (3 + 2)).const_mul (4 * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀)
          rw [mul_zero] at h; exact h.congr fun L' => by ring
        have hlim_bad := tendsto_err_bad (c := ε * (aTriple κ i j * π₀)) (p₀ := p₀) (C := C_bad)
          (mul_pos hε0 (mul_pos haT_pos hπ0)) hp0 hp0_le hC_bad
        have hlim_logB0 : Filter.Tendsto (fun L' : ℕ =>
            log2 (1 + ε * aTriple κ i j +
              4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'))
            Filter.atTop (nhds (log2 (1 + ε * aTriple κ i j))) := by
          unfold log2
          have harg : Filter.Tendsto (fun L' : ℕ => 1 + ε * aTriple κ i j +
              4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')
              Filter.atTop (nhds (1 + ε * aTriple κ i j)) := by simpa using tendsto_const_nhds.add hlim_B0
          exact ((Real.continuousAt_log (ne_of_gt (by nlinarith))).tendsto.comp harg).div_const (Real.log 2)
        obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp hlim_B0) 1 one_pos
        obtain ⟨L₂, hL₂⟩ := (Metric.tendsto_atTop.mp (hlim_half.const_mul C_bad)) 1 one_pos
        obtain ⟨L₃, hL₃⟩ := (Metric.tendsto_atTop.mp (hlim_half.const_mul (4 * M_t))) (c₀ / 2) (by linarith)
        let M_E : ℝ := |KTriple g i j| + C_diff + |log2 (1 + ε * aTriple κ i j + 1)|
        have hlim_tot : Filter.Tendsto (fun L' : ℕ =>
            ((KTriple g i j - C_diff * (1 / 2 : ℝ) ^ L') -
              log2 (1 + ε * aTriple κ i j +
                4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')) -
            (1 / 2 : ℝ) ^ L' * M_E + (6 - tripleCost i j) -
            (|(∑ k ∈ Finset.range (2 * L'), |boolToReal (if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) -
              beliefSeq (fun k => if h : k < i + j + 1 then tripleWord i j ⟨k, h⟩ else false) k|) -
              (6 - tripleCost i j)| + 6 * (1 / 2 : ℝ) ^ L') -
            ((6 * (L' : ℝ) + 4) * (C_bad * (1 / 2 : ℝ) ^ L' *
              (log2 (1 / (ε * (aTriple κ i j * π₀ * p₀ ^ (6 * L')) * (C_bad * (1 / 2 : ℝ) ^ L'))) + 2))))
            Filter.atTop (nhds (KTriple g i j - log2 (1 + ε * aTriple κ i j) + (6 - tripleCost i j))) := by
          have hlim_bad' : Filter.Tendsto (fun L' : ℕ =>
              (6 * (L' : ℝ) + 4) * (C_bad * (1 / 2 : ℝ) ^ L' *
                (log2 (1 / (ε * (aTriple κ i j * π₀ * p₀ ^ (6 * L')) * (C_bad * (1 / 2 : ℝ) ^ L'))) + 2)))
              Filter.atTop (nhds 0) := hlim_bad.congr fun L' => by simp only [mul_assoc]
          have h1 := ((((((tendsto_const_nhds (x := KTriple g i j)).sub (hlim_half.const_mul C_diff)).sub hlim_logB0).sub
            (hlim_half.mul_const M_E)).add (tendsto_const_nhds (x := 6 - tripleCost i j))).sub hlim_mis).sub hlim_bad'
          have h0 : KTriple g i j - C_diff * 0 - log2 (1 + ε * aTriple κ i j) - 0 * M_E + (6 - tripleCost i j) - 0 - 0 =
              KTriple g i j - log2 (1 + ε * aTriple κ i j) + (6 - tripleCost i j) := by ring
          rwa [h0] at h1
        refine le_of_tendsto hlim_tot ?_
        refine Filter.eventually_atTop.mpr ⟨max (max (r + i + j + 2) L₁) (max L₂ L₃), fun L' hL' => ?_⟩
        have hL_ge : r + i + j + 2 ≤ L' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL'
        have hpow_ij : (1 / 2 : ℝ) ^ (L' - i - j) = (2 : ℝ) ^ (i + j) * (1 / 2 : ℝ) ^ L' := by
          have h1 : (1 / 2 : ℝ) ^ L' = (1 / 2 : ℝ) ^ (L' - i - j) * (1 / 2 : ℝ) ^ (i + j) := by
            rw [← pow_add, show L' - i - j + (i + j) = L' by omega]
          rw [h1]; field_simp; rw [← mul_pow]; norm_num
        have hq_ge : 1 - 4 * (1 / 2 : ℝ) ^ (L' - i - j) ≤
            ∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false := by
          rw [innerPat_triple hi hj (by omega), sum_goodInt_triple (f := fun y => trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y false)]; exact good_exit_prob_triple hi hj (by omega)
        have hq_le1 : (∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false) ≤ 1 := by
          have h1 := trapdoorTransProb_sum_all false (innerPat L' (tripleWord i j))
          calc _ ≤ ∑ y : Fin (3 * L') → Bool, trapdoorTransProb false (innerPat L' (tripleWord i j)) y false :=
                sum_goodInt_le_univ (fun y => trapdoorTransProb false (innerPat L' (tripleWord i j)) y false)
                  fun y => trapdoorTransProb_nonneg _ _ _ _
            _ ≤ ∑ y : Fin (3 * L') → Bool, ∑ sT : Bool, trapdoorTransProb false (innerPat L' (tripleWord i j)) y sT := by
                refine Finset.sum_le_sum fun y _ => by rw [Fintype.sum_bool]; linarith [trapdoorTransProb_nonneg false (innerPat L' (tripleWord i j)) y true]
            _ = 1 := h1
        have hp_bad_ge : (1 / 2 : ℝ) ^ L' +
            (1 - ∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false) ≤
            C_bad * (1 / 2 : ℝ) ^ L' := by
          dsimp only [C_bad]; rw [hpow_ij] at hq_ge; linarith
        have hη_le : ε * (C_bad * (1 / 2 : ℝ) ^ L') ≤ 1 / 2 := by
          have hd0 := hL₂ L' (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL')
          rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hd0; nlinarith
        have h4Mt_lt : 4 * M_t * (1 / 2 : ℝ) ^ L' < c₀ / 2 := by
          have hd0 := hL₃ L' (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL')
          rwa [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hd0
        have hR_lb : ∀ (q₁ q₂ q₃ : Fin (3 * L')), L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' →
            c₀ / 2 ≤ R_L κ L' (tripleVec q₁ q₂ q₃) := fun q₁ q₂ q₃ hq => by
          have hap := (abs_le.mp (R_L_triple_approx κ hp0 (by omega) q₁ q₂ q₃ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)).1
          linarith [hKTa_lb (q₂.1 - q₁.1) (q₃.1 - q₂.1) (by omega) (by omega)]
        have hR_pos : ∀ yInt : GoodInt L' 3, 0 < R_L κ L' yInt.1 := fun yInt => by
          have hcard : (Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true)).card = 3 := by
            rw [← countOnes_eq_card_filter]; exact yInt.2.1
          obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard
          have hmem : ∀ t, yInt.1 t = true ↔ t = a ∨ t = b ∨ t = c := fun t => by
            have : t ∈ Finset.univ.filter (fun t : Fin (3 * L') => yInt.1 t = true) ↔ t = a ∨ t = b ∨ t = c := by
              rw [hset]; simp [or_assoc]
            simpa using this
          have hrange : ∀ t, yInt.1 t = true → L' ≤ t.1 ∧ t.1 < 2 * L' := fun t ht => by
            by_contra hnot; have h0 := yInt.2.2 t (by omega); rw [h0] at ht; exact Bool.noConfusion ht
          have ha_r := hrange a ((hmem a).mpr (Or.inl rfl))
          have hb_r := hrange b ((hmem b).mpr (Or.inr (Or.inl rfl)))
          have hc_r := hrange c ((hmem c).mpr (Or.inr (Or.inr rfl)))
          have h_sort : ∃ x y z : Fin (3 * L'),
              L' ≤ x.1 ∧ x.1 < y.1 ∧ y.1 < z.1 ∧ z.1 < 2 * L' ∧
              ∀ t, (t = x ∨ t = y ∨ t = z) ↔ t = a ∨ t = b ∨ t = c := by
            have h1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
            have h2 : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
            have h3 : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
            rcases lt_or_gt_of_ne h1 with hab' | hba' <;>
              rcases lt_or_gt_of_ne h2 with hac' | hca' <;>
              rcases lt_or_gt_of_ne h3 with hbc' | hcb'
            · exact ⟨a, b, c, ha_r.1, hab', hbc', hc_r.2, fun t => by tauto⟩
            · exact ⟨a, c, b, ha_r.1, hac', hcb', hb_r.2, fun t => by tauto⟩
            · omega
            · exact ⟨c, a, b, hc_r.1, hca', hab', hb_r.2, fun t => by tauto⟩
            · exact ⟨b, a, c, hb_r.1, hba', hac', hc_r.2, fun t => by tauto⟩
            · omega
            · exact ⟨b, c, a, hb_r.1, hbc', hca', ha_r.2, fun t => by tauto⟩
            · exact ⟨c, b, a, hc_r.1, hcb', hba', ha_r.2, fun t => by tauto⟩
          obtain ⟨x, y, z, hx, hxy, hyz, hz, heqv⟩ := h_sort
          have hy : yInt.1 = tripleVec x y z := by
            funext t; unfold tripleVec; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            rw [hmem t]; exact (heqv t).symm
          rw [hy]; linarith [hR_lb x y z ⟨hx, hxy, hyz, hz⟩]
        have hL_half : (1 / 2 : ℝ) ^ L' ≤ 1 / 2 :=
          le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ L')) (by norm_num)
        have hineq := localvar_reverse_finite_ineq (s := 3) κ π hπ hopt hπ0 hp0 (by omega) (by omega)
          (tripleWord i j) (Ne.symm (patCell_ne_false (by omega) (by omega) (tripleWord i j) (by simp [tripleWord])))
          haT_pos hR_pos (6 - tripleCost i j) hε0 hε1 (C_bad * (1 / 2 : ℝ) ^ L') (by positivity)
          hp_bad_ge hη_le hL_half
        dsimp only at hineq
        have hE_diff : |(∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false *
              log2 ((1 - ε) * R_L κ L' yInt.1)) - KTriple g i j| ≤ C_diff * (1 / 2 : ℝ) ^ L' := by
          rw [innerPat_triple hi hj (by omega), sum_goodInt_triple (f := fun y => trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y false * log2 ((1 - ε) * R_L κ L' y))]
          let S_g := ∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
            if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
              trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                (tripleVec q₁ q₂ q₃) false * g (q₂.1 - q₁.1) (q₃.1 - q₂.1)
            else 0
          have hstep1 : |(∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
                if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                  trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                    (tripleVec q₁ q₂ q₃) false * log2 ((1 - ε) * R_L κ L' (tripleVec q₁ q₂ q₃))
                else 0) - S_g| ≤ (8 * M_t / (c₀ * Real.log 2)) * (1 / 2 : ℝ) ^ L' := by
            dsimp only [S_g]; rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            have hsum_le : (∑ q₁ : Fin (3 * L'), |(∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
                  if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                    trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                      (tripleVec q₁ q₂ q₃) false * log2 ((1 - ε) * R_L κ L' (tripleVec q₁ q₂ q₃)) else 0) -
                 (∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
                  if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                    trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                      (tripleVec q₁ q₂ q₃) false * g (q₂.1 - q₁.1) (q₃.1 - q₂.1) else 0)|) ≤
                (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
                  if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                    trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                      (tripleVec q₁ q₂ q₃) false else 0) * ((8 * M_t / (c₀ * Real.log 2)) * (1 / 2 : ℝ) ^ L') := by
              rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q₁ _ => ?_
              rw [← Finset.sum_sub_distrib, Finset.sum_mul]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q₂ _ => ?_)
              rw [← Finset.sum_sub_distrib, Finset.sum_mul]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q₃ _ => ?_)
              by_cases hq : L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L'
              · rw [if_pos hq, if_pos hq, if_pos hq, ← mul_sub, abs_mul, abs_of_nonneg (trapdoorTransProb_nonneg _ _ _ _)]
                refine mul_le_mul_of_nonneg_left ?_ (trapdoorTransProb_nonneg _ _ _ _)
                dsimp only [g]; rw [if_pos ⟨by omega, by omega⟩]
                have hlog_d := abs_log2_sub_le (c := (1 - ε) * (c₀ / 2)) (mul_pos (by linarith) (by linarith))
                  (mul_le_mul_of_nonneg_left (hR_lb q₁ q₂ q₃ hq) (by linarith)) (mul_le_mul_of_nonneg_left (show c₀ / 2 ≤ KTripleT (aTriple κ) (q₂.1 - q₁.1) (q₃.1 - q₂.1) by linarith [hc₀_pos, hKTa_lb (q₂.1 - q₁.1) (q₃.1 - q₂.1) (by omega) (by omega)]) (by linarith))
                have harg_d : |(1 - ε) * R_L κ L' (tripleVec q₁ q₂ q₃) -
                      (1 - ε) * KTripleT (aTriple κ) (q₂.1 - q₁.1) (q₃.1 - q₂.1)| ≤
                    (1 - ε) * (4 * M_t * (1 / 2 : ℝ) ^ L') := by
                  rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]
                  exact mul_le_mul_of_nonneg_left (R_L_triple_approx κ hp0 (by omega) q₁ q₂ q₃ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2) (by linarith)
                calc _ ≤ ((1 - ε) * (4 * M_t * (1 / 2 : ℝ) ^ L')) / ((1 - ε) * (c₀ / 2) * Real.log 2) :=
                      le_trans hlog_d (div_le_div_of_nonneg_right harg_d
                        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hlog2)))
                  _ = (8 * M_t / (c₀ * Real.log 2)) * (1 / 2 : ℝ) ^ L' := by
                      field_simp [ne_of_gt (by linarith : 0 < 1 - ε), ne_of_gt hc₀_pos, ne_of_gt hlog2]; ring
              · rw [if_neg hq, if_neg hq, if_neg hq, sub_self, abs_zero, zero_mul]
            have hq_sum_eq : (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
                  if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                    trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                      (tripleVec q₁ q₂ q₃) false else 0) =
                ∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false := by
              rw [innerPat_triple hi hj (by omega), sum_goodInt_triple (f := fun y =>
                trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩) y false)]
            rw [hq_sum_eq] at hsum_le
            exact le_trans hsum_le (by nlinarith [show (0 : ℝ) ≤ (8 * M_t / (c₀ * Real.log 2)) * (1 / 2 : ℝ) ^ L' by positivity])
          have hstep2 : |S_g - KTriple g i j| ≤ 4 * M_g * (2 : ℝ) ^ (i + j) * (1 / 2 : ℝ) ^ L' := by
            have := triple_goodInt_expect_approx hi hj (by omega : i + j < L') g M_g hM_g hg_bdd
            rw [hpow_ij] at this; linarith
          have htri := abs_sub_le (∑ q₁ : Fin (3 * L'), ∑ q₂ : Fin (3 * L'), ∑ q₃ : Fin (3 * L'),
              if L' ≤ q₁.1 ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧ q₃.1 < 2 * L' then
                trapdoorTransProb false (tripleVec ⟨L', by omega⟩ ⟨L' + i, by omega⟩ ⟨L' + i + j, by omega⟩)
                  (tripleVec q₁ q₂ q₃) false * log2 ((1 - ε) * R_L κ L' (tripleVec q₁ q₂ q₃)) else 0)
              S_g (KTriple g i j)
          dsimp only [C_diff]; linarith
        have hB0_le1 : 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L' ≤ 1 := by
          have hd0 := hL₁ L' (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL')
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd0; exact le_of_lt hd0
        have hlogB0_nn : 0 ≤ log2 (1 + ε * aTriple κ i j + 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') := by
          unfold log2; exact div_nonneg (Real.log_nonneg (by
            have : 0 ≤ 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L' := by positivity
            nlinarith)) (le_of_lt hlog2)
        have hlogB0_ub : log2 (1 + ε * aTriple κ i j + 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') ≤
            log2 (1 + ε * aTriple κ i j + 1) := by
          unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log (by
            have : 0 ≤ 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L' := by positivity
            nlinarith) (by linarith)) (le_of_lt hlog2)
        have hE_abs : |(∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false *
              log2 ((1 - ε) * R_L κ L' yInt.1)) -
            (∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false) *
              log2 (1 + ε * aTriple κ i j + 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')| ≤ M_E := by
          have h1 : (1 / 2 : ℝ) ^ L' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h2 := abs_sub_abs_le_abs_sub
            (∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false *
              log2 ((1 - ε) * R_L κ L' yInt.1)) (KTriple g i j)
          have hZ_nn : 0 ≤ ∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false :=
            Finset.sum_nonneg fun yInt _ => trapdoorTransProb_nonneg _ _ _ _
          have h3 : |(∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false) *
              log2 (1 + ε * aTriple κ i j + 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L')| ≤
              |log2 (1 + ε * aTriple κ i j + 1)| := by
            rw [abs_mul, abs_of_nonneg hZ_nn, abs_of_nonneg hlogB0_nn]
            exact le_trans (le_trans (mul_le_of_le_one_left hlogB0_nn hq_le1) hlogB0_ub) (le_abs_self _)
          have hC1 : C_diff * (1 / 2 : ℝ) ^ L' ≤ C_diff := mul_le_of_le_one_right hC_diff h1
          have htri := abs_sub
            (∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false *
              log2 ((1 - ε) * R_L κ L' yInt.1))
            ((∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false) *
              log2 (1 + ε * aTriple κ i j + 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L'))
          dsimp only [M_E]; linarith only [htri, h2, hE_diff, hC1, h3]
        have hZ_log : (∑ yInt : GoodInt L' 3, trapdoorTransProb false (innerPat L' (tripleWord i j)) yInt.1 false) *
            log2 (1 + ε * aTriple κ i j + 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') ≤
            log2 (1 + ε * aTriple κ i j + 4 * ((6 * (L' : ℝ) + 1) ^ (3 + 2)) * p₀⁻¹ ^ ((3 + 2) * (r + 1) + r) / π₀ * (1 / 2 : ℝ) ^ L') :=
          mul_le_of_le_one_left hlogB0_nn hq_le1
        have hmul_abs := mul_le_mul_of_nonneg_left hE_abs (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L')
        change _ ≤ 0 at hineq
        dsimp only [aPair, aTriple] at hE_diff hE_abs hZ_log hmul_abs ⊢
        linarith only [(abs_le.mp hE_diff).1, hZ_log, hmul_abs, hineq]
      -- Let `ε ↓ 0` in `hrev_eps`!
      have hrev_zero : KTriple (fun a b => log2 (KTripleT (aTriple κ) a b)) i j + (6 - tripleCost i j) ≤ 0 := by
        have hpt : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
            KTriple (fun a b => log2 ((1 - ε) * KTripleT (aTriple κ) a b)) i j =
              log2 (1 - ε) + KTriple (fun a b => log2 (KTripleT (aTriple κ) a b)) i j := by
          intro ε hε0 hε1
          have hdiff0 := abs_KTriple_sub_le (f := fun a b => log2 ((1 - ε) * KTripleT (aTriple κ) a b)) (g := fun a b => log2 (1 - ε) + log2 (KTripleT (aTriple κ) a b))
            ⟨|log2 ((1 - ε) * c₀)| + |log2 ((1 - ε) * M_t)|, fun a b ha hb => by
              have hl1 : log2 ((1 - ε) * c₀) ≤ log2 ((1 - ε) * KTripleT (aTriple κ) a b) := by
                unfold log2; exact div_le_div_of_nonneg_right
                  (Real.log_le_log (by nlinarith) (by nlinarith [hKTa_lb a b ha hb])) (le_of_lt hlog2)
              have hl2 : log2 ((1 - ε) * KTripleT (aTriple κ) a b) ≤ log2 ((1 - ε) * M_t) := by
                unfold log2; exact div_le_div_of_nonneg_right
                  (Real.log_le_log (by nlinarith [hKTa_lb a b ha hb]) (by nlinarith [hKTa_ub a b ha hb])) (le_of_lt hlog2)
              rw [abs_le]; constructor <;>
                linarith [neg_abs_le (log2 ((1 - ε) * c₀)), le_abs_self (log2 ((1 - ε) * M_t)), abs_nonneg (log2 ((1 - ε) * c₀)), abs_nonneg (log2 ((1 - ε) * M_t))]⟩
            ⟨|log2 (1 - ε)| + M_log, fun a b ha hb =>
              le_trans (abs_add_le _ _) (add_le_add le_rfl (hlogK_bdd a b ha hb))⟩
            (δ := 0) (fun a b ha hb => by
              have h1 : log2 ((1 - ε) * KTripleT (aTriple κ) a b) = log2 (1 - ε) + log2 (KTripleT (aTriple κ) a b) := by
                unfold log2; rw [Real.log_mul (by linarith) (ne_of_gt (lt_of_lt_of_le hc₀_pos (hKTa_lb a b ha hb))), add_div]
              rw [h1, sub_self, abs_zero]) hi hj
          have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hdiff0)
          rw [heq, KTriple_add ⟨|log2 (1 - ε)|, fun _ _ _ _ => le_rfl⟩ ⟨M_log, hlogK_bdd⟩,
            KTriple_const (log2 (1 - ε)) hi hj]
        have hlim_eps : Filter.Tendsto (fun n : ℕ =>
            log2 (1 - (1 / ((n : ℝ) + 3))) + KTriple (fun a b => log2 (KTripleT (aTriple κ) a b)) i j -
            log2 (1 + (1 / ((n : ℝ) + 3)) * aTriple κ i j) + (6 - tripleCost i j))
            Filter.atTop (nhds (KTriple (fun a b => log2 (KTripleT (aTriple κ) a b)) i j + (6 - tripleCost i j))) := by
          have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2) |>.congr fun n => by dsimp only [Function.comp_apply]; push_cast; ring_nf
          have h1 : Filter.Tendsto (fun n : ℕ => log2 (1 - (1 / ((n : ℝ) + 3)))) Filter.atTop (nhds 0) := by
            unfold log2
            have ha := (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using tendsto_const_nhds.sub h0)
            simpa [Real.log_one] using ha.div_const (Real.log 2)
          have h2 : Filter.Tendsto (fun n : ℕ => log2 (1 + (1 / ((n : ℝ) + 3)) * aTriple κ i j)) Filter.atTop (nhds 0) := by
            unfold log2
            have ha := (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using tendsto_const_nhds.add (h0.mul_const (aTriple κ i j)))
            simpa [Real.log_one] using ha.div_const (Real.log 2)
          simpa using ((h1.add tendsto_const_nhds).sub h2).add tendsto_const_nhds
        refine le_of_tendsto hlim_eps (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
        have hε0 : 0 < (1 : ℝ) / ((n : ℝ) + 3) := by positivity
        have hε1 : (1 : ℝ) / ((n : ℝ) + 3) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hr := hrev_eps hε0 hε1
        rwa [hpt hε0 hε1] at hr
      have hKT_eq : KTriple (fun a b => log2 (KTripleT (aTriple κ) a b)) i j =
          -6 + KTriple (fun a b => log2 (KTripleT W a b)) i j := by
        have hpt : ∀ a b, 1 ≤ a → 1 ≤ b → log2 (KTripleT (aTriple κ) a b) = (-6 : ℝ) + log2 (KTripleT W a b) := by
          intro a b ha hb
          rw [hKT_scale]; unfold log2
          rw [Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le (by positivity) (hKTw_lb a b ha hb))), add_div]
          have h64 : Real.log (1 / 64) / Real.log 2 = -6 := by
            rw [show (1 / 64 : ℝ) = (2 : ℝ) ^ (-6 : ℤ) by norm_num, Real.log_zpow]; push_cast
            field_simp [ne_of_gt hlog2]
          rw [h64]
        have hdiff0 := abs_KTriple_sub_le (f := fun a b => log2 (KTripleT (aTriple κ) a b)) (g := fun a b => (-6 : ℝ) + log2 (KTripleT W a b)) ⟨M_log, hlogK_bdd⟩
          (by obtain ⟨B, hB⟩ := hlogW_bdd; exact ⟨6 + B, fun a b ha hb => by
                have := abs_add_le (-6 : ℝ) (log2 (KTripleT W a b))
                rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at this; linarith [hB a b ha hb]⟩)
          (δ := 0) (fun a b ha hb => by rw [hpt a b ha hb, sub_self, abs_zero]) hi hj
        have heq1 := sub_eq_zero.mp (abs_nonpos_iff.mp hdiff0)
        rw [heq1, KTriple_add ⟨6, fun _ _ _ _ => by norm_num⟩ hlogW_bdd, KTriple_const (-6) hi hj]
      have hle0 : tripleLambda (KTripleT W) i j ≤ 0 := by unfold tripleLambda; linarith
      have hge0 := hL_nn i j hi hj
      rw [show tripleLambda (KTripleT W) i j = 0 by linarith, mul_zero]
  exact ⟨hr, hW_nn, hW_sep_i, hW_sep_j, fun a b ha hb => lt_of_lt_of_le (by positivity) (hKTw_lb a b ha hb), hL_nn, hcomp⟩

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
