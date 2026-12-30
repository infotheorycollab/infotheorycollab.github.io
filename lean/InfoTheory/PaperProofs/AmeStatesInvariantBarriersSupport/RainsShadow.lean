import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.ShorLaflamme

/-!
# Theorem 2 & Corollary 1: Sharp Collapse of Rains Two-Copy Shadows and the `d ≥ 6` Barrier

Formalizes Theorem 2 (`thm:shadow-collapse`) and Corollary 1 (`cor:2copy-barrier`) of
`paper/ame-states-invariant-barriers/main.tex`:
- For every `n, d ≥ 2` and `T ⊆ [n]`, `S_T(n, d) = 0` when `|T|` is odd, and when `|T|` is even
  `S_T(n, d) = 2 (1 - 1/d)^|T| (1 + 1/d)^{n - |T|} - ∑_S (-1)^{|S ∩ T|} d^{-max(|S|, n-|S|)}`.
- For `d ≥ 6`, `n ≥ 2`, and even `|T|`, `S_T(n, d) ≥ 2 (1 - 1/d)^n - (2 / √d)^n > 0`.
- The threshold `d_* = 3 + 2√2 ∈ (5.8284, 5.8285)` is sharp for integers, with four explicit
  negative witnesses below Scott's bound at `d ∈ {2, 3, 4, 5}`.
- Consequently, for all `d ≥ 6` and `n ≥ 2`, the entire single-state two-copy LU-invariant
  positivity system on `ρ ⊗ ρ` and `ρ ⊗ ρ^*` collapses identically to Scott's bound.
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

open scoped BigOperators

/-- Eq. (5) substituted with Eq. (1): `AME(n, d)` Rains two-copy shadow invariant `S_T(n, d)`. -/
noncomputable def rainsShadow (n d : ℕ) (T : Finset (Fin n)) : ℝ :=
  ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ min S.card (n - S.card))⁻¹

/-- Binomial form of `S_{[n]}(n, d)` over `ℚ` for exact witness evaluation. -/
def rainsShadowFullQ (n d : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((d : ℚ) ^ min j (n - j))⁻¹

/-- Complement parity identity: `|(Sᶜ ∩ T)| + |(S ∩ T)| = |T|`. -/
lemma card_compl_inter_add (n : ℕ) (S T : Finset (Fin n)) :
    (Sᶜ ∩ T).card + (S ∩ T).card = T.card := by
  have hdisj : Disjoint (Sᶜ ∩ T) (S ∩ T) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_inter, Finset.mem_compl] at hx1
    rw [Finset.mem_inter] at hx2
    exact hx1.1 hx2.1
  have hunion : (Sᶜ ∩ T) ∪ (S ∩ T) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Sign change under `S ↦ Sᶜ`: `(-1)^(|Sᶜ ∩ T|) = (-1)^|T| * (-1)^(|S ∩ T|)`. -/
lemma neg_one_pow_compl_inter (n : ℕ) (S T : Finset (Fin n)) :
    (-1 : ℝ) ^ (Sᶜ ∩ T).card = (-1 : ℝ) ^ T.card * (-1 : ℝ) ^ (S ∩ T).card := by
  have h := card_compl_inter_add n S T
  have hpow : (-1 : ℝ) ^ (Sᶜ ∩ T).card * (-1 : ℝ) ^ (S ∩ T).card = (-1 : ℝ) ^ T.card := by
    rw [← pow_add, h]
  have hsq : (-1 : ℝ) ^ (S ∩ T).card * (-1 : ℝ) ^ (S ∩ T).card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ (Sᶜ ∩ T).card
      = (-1 : ℝ) ^ (Sᶜ ∩ T).card * ((-1 : ℝ) ^ (S ∩ T).card * (-1 : ℝ) ^ (S ∩ T).card) := by
        rw [hsq, mul_one]
    _ = ((-1 : ℝ) ^ (Sᶜ ∩ T).card * (-1 : ℝ) ^ (S ∩ T).card) * (-1 : ℝ) ^ (S ∩ T).card := by ring
    _ = (-1 : ℝ) ^ T.card * (-1 : ℝ) ^ (S ∩ T).card := by rw [hpow]

/-- Complement cardinality: `Sᶜ.card = n - S.card`. -/
lemma card_compl_fin (n : ℕ) (S : Finset (Fin n)) : Sᶜ.card = n - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

/-- Complement involution as an `Equiv` on `Finset (Fin n)`. -/
def finsetComplEquiv (n : ℕ) : Finset (Fin n) ≃ Finset (Fin n) where
  toFun := compl
  invFun := compl
  left_inv := compl_compl
  right_inv := compl_compl

/-- Odd-`t` vanishing in Theorem 2: `S_T(n, d) = 0` whenever `|T|` is odd. -/
theorem rainsShadow_odd_eq_zero (n d : ℕ) (T : Finset (Fin n)) (hodd : Odd T.card) :
    rainsShadow n d T = 0 := by
  unfold rainsShadow
  have hinv : ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ min S.card (n - S.card))⁻¹ =
      - ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ min S.card (n - S.card))⁻¹ := by
    conv_lhs =>
      rw [← Equiv.sum_comp (finsetComplEquiv n)]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro S _
    simp only [finsetComplEquiv, Equiv.coe_fn_mk]
    rw [neg_one_pow_compl_inter, hodd.neg_one_pow, card_compl_fin]
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hsub : n - (n - S.card) = S.card := Nat.sub_sub_self hle
    rw [hsub, min_comm]
    ring
  linarith

/-- Party-by-party factorization:
`∑ S : Finset (Fin n), (-1)^{|S ∩ T|} d^{-|S|} = (1 - d^{-1})^|T| (1 + d^{-1})^{n - |T|}`. -/
lemma sum_subset_factor (n : ℕ) (x : ℝ) (T : Finset (Fin n)) :
    ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * x ^ S.card =
      (1 - x) ^ T.card * (1 + x) ^ (n - T.card) := by
  have hprod : ∏ i : Fin n, (1 + (if i ∈ T then -x else x)) =
      ∑ S : Finset (Fin n), ∏ i ∈ S, (if i ∈ T then -x else x) := by
    simpa [add_comm] using (Fintype.prod_add (fun i : Fin n => if i ∈ T then -x else x) (fun _ => (1 : ℝ)))
  have hlhs : ∏ i : Fin n, (1 + (if i ∈ T then -x else x)) =
      (1 - x) ^ T.card * (1 + x) ^ (n - T.card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ T)]
    have hf1 : Finset.univ.filter (fun i : Fin n => i ∈ T) = T := by ext i; simp
    have hf2 : Finset.univ.filter (fun i : Fin n => i ∉ T) = Tᶜ := by ext i; simp
    rw [hf1, hf2]
    have hp1 : ∏ i ∈ T, (1 + (if i ∈ T then -x else x)) = (1 - x) ^ T.card := by
      calc ∏ i ∈ T, (1 + (if i ∈ T then -x else x))
          = ∏ _i ∈ T, (1 - x) := by
            apply Finset.prod_congr rfl; intro i hi; simp [hi, sub_eq_add_neg]
        _ = (1 - x) ^ T.card := Finset.prod_const _
    have hp2 : ∏ i ∈ Tᶜ, (1 + (if i ∈ T then -x else x)) = (1 + x) ^ (n - T.card) := by
      calc ∏ i ∈ Tᶜ, (1 + (if i ∈ T then -x else x))
          = ∏ _i ∈ Tᶜ, (1 + x) := by
            apply Finset.prod_congr rfl; intro i hi; rw [Finset.mem_compl] at hi; simp [hi]
        _ = (1 + x) ^ Tᶜ.card := Finset.prod_const _
        _ = (1 + x) ^ (n - T.card) := by rw [card_compl_fin]
    rw [hp1, hp2]
  rw [← hlhs, hprod]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => i ∈ T)]
  have h1 : S.filter (fun i => i ∈ T) = S ∩ T := by ext i; simp
  have h2 : S.filter (fun i => i ∉ T) = S \ T := by ext i; simp
  rw [h1, h2]
  have hp1 : ∏ i ∈ S ∩ T, (if i ∈ T then -x else x) = (-1 : ℝ) ^ (S ∩ T).card * x ^ (S ∩ T).card := by
    calc ∏ i ∈ S ∩ T, (if i ∈ T then -x else x)
        = ∏ _i ∈ S ∩ T, (-x) := by
          apply Finset.prod_congr rfl; intro i hi; rw [Finset.mem_inter] at hi; simp [hi.2]
      _ = (-x) ^ (S ∩ T).card := Finset.prod_const _
      _ = (-1 : ℝ) ^ (S ∩ T).card * x ^ (S ∩ T).card := by rw [neg_eq_neg_one_mul, mul_pow]
  have hp2 : ∏ i ∈ S \ T, (if i ∈ T then -x else x) = x ^ (S \ T).card := by
    calc ∏ i ∈ S \ T, (if i ∈ T then -x else x)
        = ∏ _i ∈ S \ T, x := by
          apply Finset.prod_congr rfl; intro i hi; rw [Finset.mem_sdiff] at hi; simp [hi.2]
      _ = x ^ (S \ T).card := Finset.prod_const _
  rw [hp1, hp2, mul_assoc, ← pow_add, Finset.card_inter_add_card_sdiff]

/-- Exact even-`t` identity Eq. (9) in Theorem 2. -/
theorem rainsShadow_even_eq (n d : ℕ) (T : Finset (Fin n)) (hev : Even T.card) :
    rainsShadow n d T =
      2 * (1 - 1 / (d : ℝ)) ^ T.card * (1 + 1 / (d : ℝ)) ^ (n - T.card) -
        ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ max S.card (n - S.card))⁻¹ := by
  unfold rainsShadow
  have hpt : ∀ S : Finset (Fin n),
      ((d : ℝ) ^ min S.card (n - S.card))⁻¹ =
        ((d : ℝ) ^ S.card)⁻¹ + ((d : ℝ) ^ (n - S.card))⁻¹ -
          ((d : ℝ) ^ max S.card (n - S.card))⁻¹ := by
    intro S
    rcases le_total S.card (n - S.card) with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  have hsplit : ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ min S.card (n - S.card))⁻¹ =
      (∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ S.card)⁻¹) +
      (∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ (n - S.card))⁻¹) -
      (∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ max S.card (n - S.card))⁻¹) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [hpt S]
    ring
  rw [hsplit]
  have hcompl_eq : ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ (n - S.card))⁻¹ =
      ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ S.card)⁻¹ := by
    conv_lhs => rw [← Equiv.sum_comp (finsetComplEquiv n)]
    apply Finset.sum_congr rfl
    intro S _
    simp only [finsetComplEquiv, Equiv.coe_fn_mk]
    rw [neg_one_pow_compl_inter, hev.neg_one_pow, one_mul, card_compl_fin]
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    rw [Nat.sub_sub_self hle]
  rw [hcompl_eq]
  have hfac := sum_subset_factor n (1 / (d : ℝ)) T
  have hinv_pow : ∀ k : ℕ, (1 / (d : ℝ)) ^ k = ((d : ℝ) ^ k)⁻¹ := by
    intro k; rw [one_div, inv_pow]
  simp_rw [hinv_pow] at hfac
  rw [hfac]
  ring

/-- Sharp threshold algebraic equivalence: for `d ≥ 1`,
`1 - 1/d > 2/√d ↔ d > 3 + 2√2`. -/
theorem one_sub_inv_gt_two_div_sqrt_iff (d : ℝ) (hd : 1 ≤ d) :
    1 - 1 / d > 2 / Real.sqrt d ↔ d > 3 + 2 * Real.sqrt 2 := by
  have hd_pos : 0 < d := by linarith
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsq_sq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (le_of_lt hd_pos)
  have h2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have h1 : d - 1 > 2 * Real.sqrt d := by
      have hmul : (1 - 1 / d) * d > (2 / Real.sqrt d) * d := mul_lt_mul_of_pos_right h hd_pos
      have hl : (1 - 1 / d) * d = d - 1 := by field_simp [ne_of_gt hd_pos]
      have hr : (2 / Real.sqrt d) * d = 2 * Real.sqrt d := by
        calc (2 / Real.sqrt d) * d = (2 / Real.sqrt d) * (Real.sqrt d) ^ 2 := by rw [hsq_sq]
          _ = 2 * Real.sqrt d := by field_simp [ne_of_gt hsq_pos]
      linarith
    have h2 : (Real.sqrt d - 1) ^ 2 > 2 := by nlinarith [hsq_sq]
    have h3 : Real.sqrt d > 1 + Real.sqrt 2 := by
      have hge : 1 ≤ Real.sqrt d := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd
      nlinarith [h2_sq]
    nlinarith [hsq_sq, h2_sq]
  · intro h
    have h3 : Real.sqrt d > 1 + Real.sqrt 2 := by
      nlinarith [hsq_sq, h2_sq]
    have h1 : d - 1 > 2 * Real.sqrt d := by
      nlinarith [hsq_sq, h2_sq]
    have hl : (1 - 1 / d) * d = d - 1 := by field_simp [ne_of_gt hd_pos]
    have hr : (2 / Real.sqrt d) * d = 2 * Real.sqrt d := by
      calc (2 / Real.sqrt d) * d = (2 / Real.sqrt d) * (Real.sqrt d) ^ 2 := by rw [hsq_sq]
        _ = 2 * Real.sqrt d := by field_simp [ne_of_gt hsq_pos]
    nlinarith

/-- Outward-rounded rational bracket for `d_* = 3 + 2√2`:
`5.8284 < 3 + 2√2 < 5.8285`. -/
theorem threshold_bracket :
    (58284 / 10000 : ℝ) < 3 + 2 * Real.sqrt 2 ∧ 3 + 2 * Real.sqrt 2 < (58285 / 10000 : ℝ) := by
  have h2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · nlinarith
  · nlinarith

/-- Lower bound and strict positivity Eq. (10) in Theorem 2 for `d ≥ 6`, `n ≥ 2`, even `|T|`. -/
theorem rainsShadow_lower_bound (n d : ℕ) (hn : 2 ≤ n) (hd : 6 ≤ d)
    (T : Finset (Fin n)) (hev : Even T.card) :
    2 * (1 - 1 / (d : ℝ)) ^ n - (2 / Real.sqrt d) ^ n ≤ rainsShadow n d T ∧
      0 < 2 * (1 - 1 / (d : ℝ)) ^ n - (2 / Real.sqrt d) ^ n := by
  have hd_real : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsq_sq : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
  have hsub_pos : (0 : ℝ) < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) < 1 := by rw [div_lt_one hd_pos]; linarith
    linarith
  have hsub_le_add : 1 - 1 / (d : ℝ) ≤ 1 + 1 / (d : ℝ) := by
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  have hT_le : T.card ≤ n := by simpa using Finset.card_le_univ T
  have hlead : 2 * (1 - 1 / (d : ℝ)) ^ n ≤
      2 * (1 - 1 / (d : ℝ)) ^ T.card * (1 + 1 / (d : ℝ)) ^ (n - T.card) := by
    have hpow : (1 - 1 / (d : ℝ)) ^ (n - T.card) ≤ (1 + 1 / (d : ℝ)) ^ (n - T.card) :=
      pow_le_pow_left₀ (le_of_lt hsub_pos) hsub_le_add _
    calc 2 * (1 - 1 / (d : ℝ)) ^ n
        = 2 * (1 - 1 / (d : ℝ)) ^ (T.card + (n - T.card)) := by rw [Nat.add_sub_of_le hT_le]
      _ = 2 * (1 - 1 / (d : ℝ)) ^ T.card * (1 - 1 / (d : ℝ)) ^ (n - T.card) := by rw [pow_add]; ring
      _ ≤ 2 * (1 - 1 / (d : ℝ)) ^ T.card * (1 + 1 / (d : ℝ)) ^ (n - T.card) := by
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hrem : ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ max S.card (n - S.card))⁻¹ ≤
      (2 / Real.sqrt d) ^ n := by
    have hterm : ∀ S : Finset (Fin n),
        (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ max S.card (n - S.card))⁻¹ ≤ (Real.sqrt d)⁻¹ ^ n := by
      intro S
      have h1 : (-1 : ℝ) ^ (S ∩ T).card ≤ 1 := by
        rcases Nat.even_or_odd (S ∩ T).card with h | h
        · rw [h.neg_one_pow]
        · rw [h.neg_one_pow]; norm_num
      have hinv_nn : (0 : ℝ) ≤ ((d : ℝ) ^ max S.card (n - S.card))⁻¹ := by positivity
      have hmax : n ≤ 2 * max S.card (n - S.card) := by omega
      have hpow_le : (Real.sqrt d) ^ n ≤ (d : ℝ) ^ max S.card (n - S.card) := by
        calc (Real.sqrt d) ^ n
            ≤ (Real.sqrt d) ^ (2 * max S.card (n - S.card)) := by
              apply pow_le_pow_right₀
              · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
              · exact hmax
          _ = ((Real.sqrt d) ^ 2) ^ max S.card (n - S.card) := by rw [pow_mul]
          _ = (d : ℝ) ^ max S.card (n - S.card) := by rw [hsq_sq]
      have hinv_le : ((d : ℝ) ^ max S.card (n - S.card))⁻¹ ≤ (Real.sqrt d)⁻¹ ^ n := by
        rw [inv_pow]
        exact inv_anti₀ (pow_pos hsq_pos n) hpow_le
      calc (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ max S.card (n - S.card))⁻¹
          ≤ 1 * ((d : ℝ) ^ max S.card (n - S.card))⁻¹ := mul_le_mul_of_nonneg_right h1 hinv_nn
        _ = ((d : ℝ) ^ max S.card (n - S.card))⁻¹ := one_mul _
        _ ≤ (Real.sqrt d)⁻¹ ^ n := hinv_le
    calc ∑ S : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * ((d : ℝ) ^ max S.card (n - S.card))⁻¹
        ≤ ∑ _S : Finset (Fin n), (Real.sqrt d)⁻¹ ^ n := Finset.sum_le_sum (fun S _ => hterm S)
      _ = (Fintype.card (Finset (Fin n)) : ℝ) * (Real.sqrt d)⁻¹ ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ℝ) ^ n * (Real.sqrt d)⁻¹ ^ n := by
        rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      _ = (2 / Real.sqrt d) ^ n := by rw [← mul_pow, div_eq_mul_inv]
  have hgt : 2 / Real.sqrt d < 1 - 1 / (d : ℝ) := by
    rw [gt_iff_lt.symm, one_sub_inv_gt_two_div_sqrt_iff (d : ℝ) (by linarith)]
    linarith [threshold_bracket.2]
  have hpow_lt : (2 / Real.sqrt d) ^ n < (1 - 1 / (d : ℝ)) ^ n :=
    pow_lt_pow_left₀ hgt (by positivity) (by omega)
  constructor
  · rw [rainsShadow_even_eq n d T hev]
    linarith
  · have hpos_pow : 0 < (1 - 1 / (d : ℝ)) ^ n := pow_pos hsub_pos n
    linarith

/-- Identification of `rainsShadow n d Finset.univ` with the rational binomial sum `rainsShadowFullQ n d`. -/
lemma rainsShadow_univ_eq_cast (n d : ℕ) :
    rainsShadow n d Finset.univ = (rainsShadowFullQ n d : ℝ) := by
  unfold rainsShadow rainsShadowFullQ
  push_cast
  have hcard : ∀ j ∈ Finset.range (n + 1),
      ((Finset.univ.filter (fun S : Finset (Fin n) => S.card = j)).card : ℝ) = (n.choose j : ℝ) := by
    intro j _
    have : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = j)) = Finset.powersetCard j Finset.univ := by
      ext S; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card)
    (t := Finset.range (n + 1)) (fun S _ => by
      rw [Finset.mem_range]; have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega)]
  apply Finset.sum_congr rfl
  intro j hj
  have hconst : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = j),
      (-1 : ℝ) ^ (S ∩ Finset.univ).card * ((d : ℝ) ^ min S.card (n - S.card))⁻¹ =
      ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = j),
        (-1 : ℝ) ^ j * ((d : ℝ) ^ min j (n - j))⁻¹ := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.inter_univ, hS.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard j hj]
  ring

/-- Integer numerator `d^{n/2} * S_{[n]}(n, d)` for fast exact witness evaluation. -/
def rainsShadowFullInt (n d : ℕ) : ℤ :=
  ((List.range (n + 1)).map fun j =>
    (-1 : ℤ) ^ j * (n.choose j : ℤ) * (d : ℤ) ^ (n / 2 - min j (n - j))).sum

lemma rainsShadowFullQ_eq_int (n d : ℕ) (hd : 1 ≤ d) :
    rainsShadowFullQ n d = (rainsShadowFullInt n d : ℚ) / (d : ℚ) ^ (n / 2) := by
  unfold rainsShadowFullQ rainsShadowFullInt
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  have hpow_ne : (d : ℚ) ^ (n / 2) ≠ 0 := pow_ne_zero _ hd0
  rw [eq_div_iff hpow_ne, Finset.sum_mul]
  have hsum_list : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((d : ℚ) ^ min j (n - j))⁻¹ * (d : ℚ) ^ (n / 2) =
      ((List.range k).map fun j => (((-1 : ℤ) ^ j * (n.choose j : ℤ) * (d : ℤ) ^ (n / 2 - min j (n - j))) : ℚ)).sum := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      congr 1
      push_cast
      have hle : min k (n - k) ≤ n / 2 := by omega
      have hne : (d : ℚ) ^ min k (n - k) ≠ 0 := pow_ne_zero _ hd0
      have hnum : (d : ℚ) ^ (n / 2) = (d : ℚ) ^ min k (n - k) * (d : ℚ) ^ (n / 2 - min k (n - k)) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [mul_assoc, hnum, ← mul_assoc ((d : ℚ) ^ min k (n - k))⁻¹, inv_mul_cancel₀ hne, one_mul]
  rw [hsum_list (n + 1), Int.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp

/-- Four explicit negative witnesses Eq. (11) in Theorem 2 below Scott's bound for `d ∈ {2, 3, 4, 5}`. -/
theorem rainsShadow_negative_witnesses :
    rainsShadow 4 2 Finset.univ = -1 / 2 ∧
    rainsShadow 8 3 Finset.univ = -32 / 81 ∧
    rainsShadow 12 4 Finset.univ = -81 / 1024 ∧
    rainsShadow 28 5 Finset.univ = -29248 / 48828125 := by
  have hint : rainsShadowFullInt 4 2 = -2 ∧
      rainsShadowFullInt 8 3 = -32 ∧
      rainsShadowFullInt 12 4 = -324 ∧
      rainsShadowFullInt 28 5 = -29248 * 125 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rainsShadow_univ_eq_cast, rainsShadowFullQ_eq_int 4 2 (by omega), hint.1]; norm_num
  · rw [rainsShadow_univ_eq_cast, rainsShadowFullQ_eq_int 8 3 (by omega), hint.2.1]; norm_num
  · rw [rainsShadow_univ_eq_cast, rainsShadowFullQ_eq_int 12 4 (by omega), hint.2.2.1]; norm_num
  · rw [rainsShadow_univ_eq_cast, rainsShadowFullQ_eq_int 28 5 (by omega), hint.2.2.2]; norm_num

/-! ### Corollary 1: Complete Two-Copy Local-Unitary Barrier for `d ≥ 6` -/

/-- Eq. (12): Expectation of the minimal `(U(d) ⊗ Ū(d))^{⊗ n}`-invariant projector
`Q_0^{⊗ Sᶜ} ⊗ Q_1^{⊗ S}` on a pure `AME(n, d)` state `ρ ⊗ ρ^*`. -/
noncomputable def twoCopyRhoRhoStarExp (n d : ℕ) (S : Finset (Fin n)) : ℝ :=
  (d : ℝ)⁻¹ ^ n *
    ∑ J ∈ S.powerset,
      (-1 : ℝ) ^ (S.card - J.card) * (d : ℝ) ^ J.card *
        ((d : ℝ) ^ min (n - J.card) J.card)⁻¹

/-- Identification of Eq. (12) with the Shor–Laflamme weight enumerator:
`twoCopyRhoRhoStarExp n d S = d^{-n} * C(n, |S|)^{-1} * A_{|S|}(n, d)`. -/
lemma twoCopyRhoRhoStarExp_eq_shorLaflamme (n d : ℕ) (S : Finset (Fin n)) :
    twoCopyRhoRhoStarExp n d S =
      (d : ℝ)⁻¹ ^ n * ((n.choose S.card : ℝ))⁻¹ * (shorLaflammeA n d S.card : ℝ) := by
  have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hch_ne : (n.choose S.card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hS_le)
  unfold twoCopyRhoRhoStarExp shorLaflammeA
  push_cast
  have hcancel : (d : ℝ)⁻¹ ^ n * ((n.choose S.card : ℝ))⁻¹ *
      ((n.choose S.card : ℝ) * ∑ j ∈ Finset.range (S.card + 1),
        (-1 : ℝ) ^ (S.card - j) * (S.card.choose j : ℝ) * (d : ℝ) ^ j *
          ((d : ℝ) ^ min j (n - j))⁻¹) =
      (d : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (S.card + 1),
        (-1 : ℝ) ^ (S.card - j) * (S.card.choose j : ℝ) * (d : ℝ) ^ j *
          ((d : ℝ) ^ min j (n - j))⁻¹ := by
    field_simp [hch_ne]
  rw [hcancel]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun J : Finset (Fin n) => J.card)
    (t := Finset.range (S.card + 1)) (fun J hJ => by
      rw [Finset.mem_powerset] at hJ
      rw [Finset.mem_range]
      have := Finset.card_le_card hJ
      omega)]
  apply Finset.sum_congr rfl
  intro j _
  have hfilt : S.powerset.filter (fun J => J.card = j) = Finset.powersetCard j S := by
    ext J; simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst : ∑ J ∈ Finset.powersetCard j S,
      (-1 : ℝ) ^ (S.card - J.card) * (d : ℝ) ^ J.card * ((d : ℝ) ^ min (n - J.card) J.card)⁻¹ =
      ∑ _J ∈ Finset.powersetCard j S,
        (-1 : ℝ) ^ (S.card - j) * (d : ℝ) ^ j * ((d : ℝ) ^ min j (n - j))⁻¹ := by
    apply Finset.sum_congr rfl
    intro J hJ
    rw [Finset.mem_powersetCard] at hJ
    rw [hJ.2, min_comm]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

/-- **Corollary 1 (`cor:2copy-barrier`)**: For every `d ≥ 6` and `n ≥ 2`, the entire two-copy
single-state LU-invariant positivity system (all PSD commutant constraints on `ρ ⊗ ρ` and
`ρ ⊗ ρ^*`) is satisfied by the `AME(n, d)` marginals if and only if `(n, d)` satisfies Scott's bound. -/
theorem two_copy_barrier_ge_six (n d : ℕ) (hn : 2 ≤ n) (hd : 6 ≤ d) :
    ((∀ c : Finset (Fin n) → ℝ, (∀ T, 0 ≤ c T) →
        0 ≤ ∑ T : Finset (Fin n), c T * (2 : ℝ)⁻¹ ^ n * rainsShadow n d T) ∧
     (∀ c : Finset (Fin n) → ℝ, (∀ S, 0 ≤ c S) →
        0 ≤ ∑ S : Finset (Fin n), c S * twoCopyRhoRhoStarExp n d S)) ↔
      if Even n then n ≤ 2 * (d ^ 2 - 1) else n ≤ 2 * d * (d + 1) - 1 := by
  have hshadow_nn : ∀ T : Finset (Fin n), 0 ≤ rainsShadow n d T := by
    intro T
    rcases Nat.even_or_odd T.card with hev | hodd
    · have h := rainsShadow_lower_bound n d hn hd T hev
      linarith
    · rw [rainsShadow_odd_eq_zero n d T hodd]
  have h1_always : ∀ c : Finset (Fin n) → ℝ, (∀ T, 0 ≤ c T) →
      0 ≤ ∑ T : Finset (Fin n), c T * (2 : ℝ)⁻¹ ^ n * rainsShadow n d T := by
    intro c hc
    apply Finset.sum_nonneg
    intro T _
    exact mul_nonneg (mul_nonneg (hc T) (by positivity)) (hshadow_nn T)
  rw [← shorLaflamme_iff_scott n d hn (by omega)]
  constructor
  · rintro ⟨_, h2⟩ m hm
    -- Pick a subset `S : Finset (Fin n)` of cardinality `m`
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := m) (by
      rw [Finset.card_univ, Fintype.card_fin]; exact hm)
    have htest := h2 (fun U => if U = S then 1 else 0) (fun U => by split_ifs <;> norm_num)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htest
    rw [twoCopyRhoRhoStarExp_eq_shorLaflamme, hScard] at htest
    have hd_pos : (0 : ℝ) < (d : ℝ)⁻¹ ^ n := by positivity
    have hch_pos : (0 : ℝ) < ((n.choose m : ℝ))⁻¹ := by
      have : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
      exact inv_pos.mpr this
    have hA_real : (0 : ℝ) ≤ (shorLaflammeA n d m : ℝ) := by
      by_contra hneg
      push Not at hneg
      have : (d : ℝ)⁻¹ ^ n * ((n.choose m : ℝ))⁻¹ * (shorLaflammeA n d m : ℝ) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hd_pos hch_pos) hneg
      linarith
    exact_mod_cast hA_real
  · intro hA
    refine ⟨h1_always, ?_⟩
    intro c hc
    apply Finset.sum_nonneg
    intro S _
    rw [twoCopyRhoRhoStarExp_eq_shorLaflamme]
    have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hA_S : (0 : ℝ) ≤ (shorLaflammeA n d S.card : ℝ) := by exact_mod_cast hA S.card hS_le
    exact mul_nonneg (hc S) (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hA_S)

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers
