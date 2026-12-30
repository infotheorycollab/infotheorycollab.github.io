import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.Basic
import InfoTheory.PaperProofs.MacMaxErrorFiniteCodes
import InfoTheory.Bridge.Coding
import InfoTheory.Known.Entropy
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.RE
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Nat.Choose.Sum

/-!
# Theorem 3: Finite-Code Amplification and Uniform Lower Semicomputability

Formalizes Theorem 3 (`thm:lower-semicomp`) of `mac-maximal-error-switching`:

* `outerRateBound M e ξ`: the achievable outer rate `L(M, e, ξ) = (log₂ M - h₂(p) - p log₂(M - 1))⁺`
  for `M ≥ 2` and `0` for `M ≤ 1`, where `p = 2(e + ξ)`.
* `card_hammingBall_le`: nonasymptotic `M`-ary Hamming ball bound
  `V_M(N, ⌊p N⌋) ≤ 2^{N (h₂(p) + p log₂(M - 1))}` for `0 < p < 1/2` and `M ≥ 2`.
* `exists_gv_outer_code`: greedy Gilbert–Varshamov packing producing `C ⊆ (Fin N → Fin M)`
  with minimum Hamming distance `≥ r + 1` and `|C| * V_M(N, r) ≥ M^N`.
* `isMacMaxErrorAchievable_of_noisy_finite_code`: Theorem 3(a), any deterministic `(t, M₁, M₂)`
  code with maximal error `e < 1/4` amplifies to `(R₁, R₂) ∈ C_max(W)` whenever `Rᵢ = 0` or
  `Rᵢ < L(Mᵢ, e, ξ) / t`.
* `macMaxErrorRayCapacity_gt_iff_finite_cert` & `macMaxErrorRayCapacity_lower_semicomputable`:
  Theorem 3(b), uniform lower semicomputability of `C_{max,ray}(W, α, β)` via a `Partrec`
  dovetailing search over finite codes with exact rational error and rational log₂ bounds,
  and equivalence of uniform promise computability with uniform upper semicomputability.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-! ### 1. Nonasymptotic `M`-ary Hamming ball bound and greedy Gilbert–Varshamov packing -/

section HammingGV

/-- Nonasymptotic binomial tail bound: for `0 < p < 1/2` and `r ≤ p * N`,
    `∑_{j ≤ r} C(N, j) ≤ 2 ^ (N * binaryEntropy p)`. -/
lemma sum_choose_le_two_rpow_binaryEntropy {N r : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hr : (r : ℝ) ≤ p * (N : ℝ)) :
    (∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ)) ≤
      (2 : ℝ) ^ ((N : ℝ) * binaryEntropy p) := by
  have h1mp : 0 < 1 - p := by linarith
  have hratio_pos : 0 < p / (1 - p) := div_pos hp0 h1mp
  have hratio_le1 : p / (1 - p) ≤ 1 := by
    rw [div_le_one h1mp]; linarith
  -- Lower bound each term `j ≤ r` in `1 = (p + (1 - p))^N`
  have hterm : ∀ j ∈ Finset.range (r + 1),
      (2 : ℝ) ^ (-((N : ℝ) * binaryEntropy p)) * (Nat.choose N j : ℝ) ≤
        (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjN : j ≤ N := by
      have : (j : ℝ) ≤ (N : ℝ) := by
        have : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hjr
        nlinarith
      exact_mod_cast this
    have hj_le_pN : (j : ℝ) ≤ p * (N : ℝ) := (Nat.cast_le.mpr hjr).trans hr
    -- Rewrite `2^(-N h₂(p)) = p^(p N) * (1 - p)^((1 - p) N) = (1 - p)^N * (p / (1 - p))^(p N)`
    have h2pow : (2 : ℝ) ^ (-((N : ℝ) * binaryEntropy p)) =
        (1 - p) ^ N * (p / (1 - p)) ^ (p * (N : ℝ)) := by
      have hp_ne : p ≠ 0 := hp0.ne'
      have h1mp_ne : 1 - p ≠ 0 := h1mp.ne'
      have hbin : binaryEntropy p = -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by
        unfold binaryEntropy negPLogP log2 Real.logb
        simp only [not_le.mpr hp0, not_le.mpr h1mp, ↓reduceIte]
        ring
      rw [hbin]
      have hexp : -((N : ℝ) * -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))) =
          (p * (N : ℝ)) * Real.logb 2 p + ((1 - p) * (N : ℝ)) * Real.logb 2 (1 - p) := by ring
      rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        mul_comm (p * (N : ℝ)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hp0,
        mul_comm ((1 - p) * (N : ℝ)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) h1mp,
        Real.div_rpow hp0.le h1mp.le, ← Real.rpow_natCast (1 - p) N]
      have hpos_rpow : (0 : ℝ) < (1 - p) ^ (p * (N : ℝ)) := Real.rpow_pos_of_pos h1mp _
      rw [mul_div_assoc', eq_div_iff hpos_rpow.ne']
      calc p ^ (p * (N : ℝ)) * (1 - p) ^ ((1 - p) * (N : ℝ)) * (1 - p) ^ (p * (N : ℝ))
          = p ^ (p * (N : ℝ)) * ((1 - p) ^ ((1 - p) * (N : ℝ)) * (1 - p) ^ (p * (N : ℝ))) := by ring
        _ = p ^ (p * (N : ℝ)) * (1 - p) ^ ((1 - p) * (N : ℝ) + p * (N : ℝ)) := by
            rw [← Real.rpow_add h1mp]
        _ = (1 - p) ^ (N : ℝ) * p ^ (p * (N : ℝ)) := by
            have : (1 - p) * (N : ℝ) + p * (N : ℝ) = (N : ℝ) := by ring
            rw [this, mul_comm]
    rw [h2pow]
    -- Compare `(p / (1 - p))^(p N) ≤ (p / (1 - p))^j` since `0 < p / (1 - p) ≤ 1` and `j ≤ p N`
    have hrpow_le : (p / (1 - p)) ^ (p * (N : ℝ)) ≤ (p / (1 - p)) ^ j := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hj_le_pN
    have hident : (1 - p) ^ N * (p / (1 - p)) ^ j = p ^ j * (1 - p) ^ (N - j) := by
      rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero j h1mp.ne')]
      have hpow_add : (1 - p) ^ N = (1 - p) ^ (N - j) * (1 - p) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjN]
      rw [hpow_add]; ring
    have hmul := mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg h1mp.le N)
    rw [hident] at hmul
    have hch_nn : 0 ≤ (Nat.choose N j : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsum_le : (2 : ℝ) ^ (-((N : ℝ) * binaryEntropy p)) *
      (∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ)) ≤ 1 := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range (r + 1), (2 : ℝ) ^ (-((N : ℝ) * binaryEntropy p)) * (Nat.choose N j : ℝ)
        ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
          refine Finset.range_mono (Nat.succ_le_succ ?_)
          have : (r : ℝ) ≤ (N : ℝ) := by nlinarith
          exact_mod_cast this
      _ = (p + (1 - p)) ^ N := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := by simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) * binaryEntropy p) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_le hpos.le
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
    Real.rpow_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Cardinality of a Hamming sphere of radius `j` in `Fin N → Fin M` equals `C(N, j) * (M - 1)^j`. -/
lemma card_hammingSphere {N M : ℕ} (hM : 0 < M) (x : Fin N → Fin M) (j : ℕ) :
    (Finset.univ.filter (fun y : Fin N → Fin M => hammingDist x y = j)).card =
      Nat.choose N j * (M - 1) ^ j := by
  classical
  -- Partition by the support set `S = { i | y i ≠ x i }` of cardinality `j`
  have hpart : (Finset.univ.filter (fun y : Fin N → Fin M => hammingDist x y = j)).card =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        (Finset.univ.filter (fun y : Fin N → Fin M =>
          Finset.univ.filter (fun i => y i ≠ x i) = S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro h
        refine ⟨Finset.univ.filter (fun i => y i ≠ x i), ?_, rfl⟩
        simpa [hammingDist, ne_comm] using h
      · rintro ⟨S, hScard, hS⟩
        have hEq : Finset.univ.filter (fun i => x i ≠ y i) = S := by
          rw [← hS]; ext i; simp [ne_comm]
        rw [hammingDist, hEq, hScard]
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact hne (hy₁.symm.trans hy₂)
  rw [hpart]
  have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
      (Finset.univ.filter (fun y : Fin N → Fin M =>
        Finset.univ.filter (fun i => y i ≠ x i) = S)).card = (M - 1) ^ j := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    -- Bijection with `∀ i : S, { a : Fin M // a ≠ x i.1 }`
    let F := Finset.univ.filter (fun y : Fin N → Fin M =>
      Finset.univ.filter (fun i => y i ≠ x i) = S)
    have hbij : Fintype.card F = Fintype.card (∀ i : S, { a : Fin M // a ≠ x i.1 }) := by
      refine Fintype.card_congr
        { toFun := fun y i =>
            ⟨y.1 i.1, by
              have hy := (Finset.mem_filter.mp y.2).2
              have hi : i.1 ∈ Finset.univ.filter (fun k => y.1 k ≠ x k) := by rw [hy]; exact i.2
              exact (Finset.mem_filter.mp hi).2⟩
          invFun := fun f =>
            ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).1 else x i, by
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ S
              · simp [hi, (f ⟨i, hi⟩).2]
              · simp [hi]⟩
          left_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext; funext i
            have hy' := (Finset.mem_filter.mp hy).2
            by_cases hi : i ∈ S
            · simp [hi]
            · simp only [hi, ↓reduceDIte]
              have hnot : i ∉ Finset.univ.filter (fun k => y k ≠ x k) := by rw [hy']; exact hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              exact hnot.symm
          right_inv := fun f => by
            funext ⟨i, hi⟩
            apply Subtype.ext; simp [hi] }
    rw [Fintype.card_coe] at hbij
    rw [hbij, Fintype.card_pi]
    have hne_card : ∀ i : S, Fintype.card { a : Fin M // a ≠ x i.1 } = M - 1 := by
      intro i
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp_rw [hne_card, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS.2]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Nonasymptotic `M`-ary Hamming ball bound:**
    for `M ≥ 2`, `0 < p < 1/2`, and `r ≤ p * N`,
    `V_M(N, r) ≤ 2 ^ (N * (h₂(p) + p * log₂(M - 1)))`. -/
theorem card_hammingBall_le {N M r : ℕ} (hM : 2 ≤ M) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hr : (r : ℝ) ≤ p * (N : ℝ)) (x : Fin N → Fin M) :
    ((Finset.univ.filter (fun y : Fin N → Fin M => hammingDist x y ≤ r)).card : ℝ) ≤
      (2 : ℝ) ^ ((N : ℝ) * (binaryEntropy p + p * Real.logb 2 ((M - 1 : ℕ) : ℝ))) := by
  classical
  have hpart : (Finset.univ.filter (fun y : Fin N → Fin M => hammingDist x y ≤ r)).card =
      ∑ j ∈ Finset.range (r + 1),
        (Finset.univ.filter (fun y : Fin N → Fin M => hammingDist x y = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨hammingDist x y, h, rfl⟩, fun ⟨_, hj, heq⟩ => heq ▸ hj⟩
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact hne (hy₁.symm.trans hy₂)
  rw [hpart]
  simp_rw [card_hammingSphere (by omega : 0 < M) x]
  push_cast
  have hM1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M - 1 by omega)
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hM1
  have hterm : ∀ j ∈ Finset.range (r + 1),
      (Nat.choose N j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ j ≤
        (Nat.choose N j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (p * (N : ℝ)) := by
    intro j hj
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM1
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hr)
  calc ∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ j
      ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (p * (N : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (r + 1), (Nat.choose N j : ℝ)) *
          ((M - 1 : ℕ) : ℝ) ^ (p * (N : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ ((N : ℝ) * binaryEntropy p) * ((M - 1 : ℕ) : ℝ) ^ (p * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_choose_le_two_rpow_binaryEntropy hp0 hp1 hr) (by positivity)
    _ = (2 : ℝ) ^ ((N : ℝ) * (binaryEntropy p + p * Real.logb 2 ((M - 1 : ℕ) : ℝ))) := by
        rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        rw [show (N : ℝ) * (p * Real.logb 2 ((M - 1 : ℕ) : ℝ)) =
          Real.logb 2 ((M - 1 : ℕ) : ℝ) * (p * (N : ℝ)) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hM1_pos]

/-- Exact cardinality of a Hamming ball of radius `r` in `Fin N → Fin M` is independent of center. -/
private lemma card_hammingBall_eq {N M r : ℕ} (hM : 0 < M) (z : Fin N → Fin M) :
    (Finset.univ.filter (fun y : Fin N → Fin M => hammingDist z y ≤ r)).card =
      ∑ j ∈ Finset.range (r + 1), Nat.choose N j * (M - 1) ^ j := by
  classical
  have h1 : (Finset.univ.filter (fun y : Fin N → Fin M => hammingDist z y ≤ r)).card =
      ∑ j ∈ Finset.range (r + 1),
        (Finset.univ.filter (fun y : Fin N → Fin M => hammingDist z y = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨hammingDist z y, h, rfl⟩, fun ⟨_, hj, heq⟩ => heq ▸ hj⟩
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact hne (hy₁.symm.trans hy₂)
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => card_hammingSphere hM z j

/-- Abstract greedy packing on any finite type `α` (kept polymorphic so `whnf` never unfolds
    function-space `Fintype` instances). -/
private lemma exists_maximal_separated {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℕ) (hd_self : ∀ x, d x x = 0) (hd_symm : ∀ x y, d x y = d y x)
    (r B : ℕ) (hball : ∀ c : α, (Finset.univ.filter (fun y : α => d c y ≤ r)).card = B) :
    ∃ C : Finset α,
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → r + 1 ≤ d a b) ∧
      Fintype.card α ≤ C.card * B := by
  have hmax_ext : ∀ (k : ℕ) (C : Finset α),
      Fintype.card α - C.card = k →
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → r + 1 ≤ d a b) →
      ∃ C' : Finset α,
        (∀ a ∈ C', ∀ b ∈ C', a ≠ b → r + 1 ≤ d a b) ∧
        (Finset.univ : Finset α) ⊆
          C'.biUnion (fun c => Finset.univ.filter (fun y : α => d c y ≤ r)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro C hk hC_sep
      by_cases hcov : (Finset.univ : Finset α) ⊆
          C.biUnion (fun c => Finset.univ.filter (fun y : α => d c y ≤ r))
      · exact ⟨C, hC_sep, hcov⟩
      · rw [Finset.not_subset] at hcov
        obtain ⟨y, _, hy_not⟩ := hcov
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hy_not
        push Not at hy_not
        have hy_notC : y ∉ C := fun hyC => by
          have := hy_not y hyC; rw [hd_self] at this; omega
        have hsep' : ∀ a ∈ insert y C, ∀ b ∈ insert y C, a ≠ b → r + 1 ≤ d a b := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haC <;>
          rcases Finset.mem_insert.mp hb with rfl | hbC
          · exact (hab rfl).elim
          · rw [hd_symm]; exact Nat.succ_le_of_lt (hy_not b hbC)
          · exact Nat.succ_le_of_lt (hy_not a haC)
          · exact hC_sep a haC b hbC hab
        have hlt : Fintype.card α - (insert y C).card < k := by
          have hcard_ins : (insert y C).card = C.card + 1 := Finset.card_insert_of_notMem hy_notC
          have hle_univ : (insert y C).card ≤ Fintype.card α := Finset.card_le_univ _
          omega
        exact ih (Fintype.card α - (insert y C).card) hlt (insert y C) rfl hsep'
  obtain ⟨C, hC_sep, hcov⟩ := hmax_ext (Fintype.card α) ∅ (by simp) (by simp)
  refine ⟨C, hC_sep, ?_⟩
  calc Fintype.card α = (Finset.univ : Finset α).card := (Finset.card_univ).symm
    _ ≤ (C.biUnion (fun c => Finset.univ.filter (fun y => d c y ≤ r))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ c ∈ C, (Finset.univ.filter (fun y => d c y ≤ r)).card :=
        Finset.card_biUnion_le
    _ = C.card * B := by simp_rw [hball, Finset.sum_const, smul_eq_mul]

/-- **Greedy Gilbert–Varshamov packing:** for any `N, M, r` (`0 < M`), there exists a code
    `C : Finset (Fin N → Fin M)` with minimum Hamming distance `≥ r + 1` and
    `M^N ≤ C.card * V_M(N, r)`. -/
theorem exists_gv_outer_code (N M r : ℕ) (hM : 0 < M) :
    ∃ C : Finset (Fin N → Fin M),
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → r + 1 ≤ hammingDist a b) ∧
      M ^ N ≤ C.card *
        (Finset.univ.filter (fun y : Fin N → Fin M => hammingDist (fun _ => ⟨0, hM⟩) y ≤ r)).card := by
  obtain ⟨C, hC_sep, hcard⟩ := exists_maximal_separated
    (α := Fin N → Fin M) hammingDist hammingDist_self hammingDist_comm r
    (Finset.univ.filter (fun y : Fin N → Fin M => hammingDist (fun _ => ⟨0, hM⟩) y ≤ r)).card
    (fun c => by rw [card_hammingBall_eq hM c, card_hammingBall_eq hM])
  refine ⟨C, hC_sep, ?_⟩
  simpa [Fintype.card_fun, Fintype.card_fin] using hcard

end HammingGV

/-! ### 2. Finite-sum Chernoff tail bound for independent block errors -/

section ChernoffTail

/-- Elementary quadratic upper bound on `exp x` for `0 ≤ x ≤ 1`: `exp x ≤ 1 + x + x^2`. -/
private lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  -- Use Mathlib's `Real.exp_bound` or `Real.exp_le_one_add_of_nonpos` / MVT on `g(t) = 1 + t + t^2 - exp t`.
  -- Wait: `g(0) = 0`, `g'(t) = 1 + 2 t - exp t`. For `t ∈ [0, 1]`, `g''(t) = 2 - exp t`.
  -- Even simpler: `Real.exp_bound` gives `|exp x - (1 + x + x^2/2)| ≤ |x|^3 * ...`, or direct
  -- `Real.exp_bound'`! Let's check: `exp x ≤ 1 + x + x^2` on `[0, 1]` follows from `Real.exp_bound` with `n = 3`:
  -- `|exp x - (1 + x + x^2 / 2)| ≤ |x|^3 * ((3 + 1) / (3! * 3)) = x^3 * (4 / 18) = (2/9) x^3 ≤ (1/2) x^2`!
  have h := Real.exp_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx0]) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, div_one, Nat.cast_one, Nat.cast_ofNat,
    abs_of_nonneg hx0] at h
  have hupper := (abs_le.mp h).2
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith
  nlinarith

/-- Finite-sum Chernoff tail bound for independent block error indicators:
    given per-block probability distributions `P b` on `Ω` and bad events `Bad b` with
    `∑_{ω ∈ Bad b} P b ω ≤ e`, for any `ξ > 0` and `lam = min 1 (ξ / 2)`,
    the probability that at least `(e + ξ) * N` blocks fail is at most `exp(-N * lam * (ξ / 2))`. -/
lemma prod_block_error_tail {Ω : Type*} [Fintype Ω] {N : ℕ}
    (P : Fin N → Ω → ℝ) (hP_nn : ∀ b ω, 0 ≤ P b ω) (hP_sum : ∀ b, ∑ ω : Ω, P b ω = 1)
    (Bad : Fin N → Ω → Prop) [∀ b, DecidablePred (Bad b)]
    {e ξ : ℝ} (hBad : ∀ b, ∑ ω : Ω, (if Bad b ω then P b ω else 0) ≤ e) (hξ : 0 < ξ) :
    ∑ y : Fin N → Ω,
        (if (e + ξ) * (N : ℝ) ≤ ((Finset.univ.filter (fun b : Fin N => Bad b (y b))).card : ℝ)
         then ∏ b : Fin N, P b (y b) else 0) ≤
      Real.exp (-(N : ℝ) * min 1 (ξ / 2) * (ξ / 2)) := by
  set lam := min 1 (ξ / 2)
  have hlam_pos : 0 < lam := lt_min zero_lt_one (half_pos hξ)
  have hlam_le1 : lam ≤ 1 := min_le_left _ _
  have hlam_leξ : lam ≤ ξ / 2 := min_le_right _ _
  -- Step 1: Markov / Chernoff inequality
  have hmarkov : ∀ y : Fin N → Ω,
      (if (e + ξ) * (N : ℝ) ≤ ((Finset.univ.filter (fun b : Fin N => Bad b (y b))).card : ℝ)
       then ∏ b : Fin N, P b (y b) else 0) ≤
      Real.exp (-lam * (e + ξ) * (N : ℝ)) *
        ∏ b : Fin N, (P b (y b) * Real.exp (if Bad b (y b) then lam else 0)) := by
    intro y
    have hPprod_nn : 0 ≤ ∏ b : Fin N, P b (y b) := Finset.prod_nonneg fun b _ => hP_nn b (y b)
    have hexp_prod : ∏ b : Fin N, (P b (y b) * Real.exp (if Bad b (y b) then lam else 0)) =
        (∏ b : Fin N, P b (y b)) *
        Real.exp (lam * ((Finset.univ.filter (fun b : Fin N => Bad b (y b))).card : ℝ)) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hexp_prod]
    split_ifs with hge
    · have hexp_ge : 1 ≤ Real.exp (-lam * (e + ξ) * (N : ℝ)) *
          Real.exp (lam * ((Finset.univ.filter (fun b : Fin N => Bad b (y b))).card : ℝ)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith
      nlinarith
    · positivity
  -- Step 2: Factor sum of product as product of sums
  have hfactor : ∑ y : Fin N → Ω,
        ∏ b : Fin N, (P b (y b) * Real.exp (if Bad b (y b) then lam else 0)) =
      ∏ b : Fin N, ∑ ω : Ω, (P b ω * Real.exp (if Bad b ω then lam else 0)) :=
    (Fintype.prod_sum (fun b ω => P b ω * Real.exp (if Bad b ω then lam else 0))).symm
  -- Step 3: Bound each factor `∑ ω, P b ω * exp(lam * I_b) ≤ exp(lam * e + lam^2)`
  have hsingle : ∀ b : Fin N,
      ∑ ω : Ω, (P b ω * Real.exp (if Bad b ω then lam else 0)) ≤ Real.exp (lam * e + lam ^ 2) := by
    intro b
    have hsplit : ∑ ω : Ω, (P b ω * Real.exp (if Bad b ω then lam else 0)) =
        1 + (Real.exp lam - 1) * (∑ ω : Ω, if Bad b ω then P b ω else 0) := by
      calc ∑ ω : Ω, (P b ω * Real.exp (if Bad b ω then lam else 0))
          = ∑ ω : Ω, (P b ω + (Real.exp lam - 1) * (if Bad b ω then P b ω else 0)) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs
            · ring
            · simp
        _ = (∑ ω : Ω, P b ω) + (Real.exp lam - 1) * (∑ ω : Ω, if Bad b ω then P b ω else 0) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 1 + (Real.exp lam - 1) * (∑ ω : Ω, if Bad b ω then P b ω else 0) := by
            rw [hP_sum b]
    rw [hsplit]
    have hexp_ge1 : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam_pos.le)
    have h1 : 1 + (Real.exp lam - 1) * (∑ ω : Ω, if Bad b ω then P b ω else 0) ≤
        1 + (Real.exp lam - 1) * e := by
      have := mul_le_mul_of_nonneg_left (hBad b) hexp_ge1
      linarith
    have he_le1 : e ≤ 1 ∨ 1 < e := le_or_gt e 1
    -- Actually, we only need `0 ≤ e` (from `0 ≤ ∑_Bad P ≤ e`):
    have he_nn : 0 ≤ e :=
      le_trans (Finset.sum_nonneg fun ω _ => by split_ifs; exact hP_nn b ω; exact le_rfl) (hBad b)
    have hexp_ub := exp_le_one_add_add_sq hlam_pos.le hlam_le1
    have h2 : 1 + (Real.exp lam - 1) * e ≤ 1 + (lam + lam ^ 2) * e := by
      have := mul_le_mul_of_nonneg_right (show Real.exp lam - 1 ≤ lam + lam ^ 2 by linarith) he_nn
      linarith
    have h3 : 1 + (lam + lam ^ 2) * e ≤ Real.exp ((lam + lam ^ 2) * e) := by
      linarith [Real.add_one_le_exp ((lam + lam ^ 2) * e)]
    -- Wait: if `e ≤ 1`, then `(lam + lam^2) * e ≤ lam * e + lam^2`!
    -- What if `e > 1`? We only ever use this with `e < 1/4 ≤ 1`, OR note `∑_Bad P ≤ ∑ P = 1`!
    -- Even better: `∑_Bad P ≤ min e 1 ≤ 1`, so we can replace `e` by `min e 1` in the `lam^2` term!
    have hsum_le1 : (∑ ω : Ω, if Bad b ω then P b ω else 0) ≤ 1 := by
      rw [← hP_sum b]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs
      · exact le_rfl
      · exact hP_nn b ω
    have h4 : 1 + (Real.exp lam - 1) * (∑ ω : Ω, if Bad b ω then P b ω else 0) ≤
        1 + lam * e + lam ^ 2 := by
      have hterm1 : (Real.exp lam - 1) * (∑ ω : Ω, if Bad b ω then P b ω else 0) ≤
          (lam + lam ^ 2) * (∑ ω : Ω, if Bad b ω then P b ω else 0) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (Finset.sum_nonneg fun ω _ => by split_ifs; exact hP_nn b ω; exact le_rfl)
      nlinarith [hBad b, hsum_le1, sq_nonneg lam]
    exact h4.trans (by linarith [Real.add_one_le_exp (lam * e + lam ^ 2)])
  calc ∑ y : Fin N → Ω,
          (if (e + ξ) * (N : ℝ) ≤ ((Finset.univ.filter (fun b : Fin N => Bad b (y b))).card : ℝ)
           then ∏ b : Fin N, P b (y b) else 0)
      ≤ ∑ y : Fin N → Ω, Real.exp (-lam * (e + ξ) * (N : ℝ)) *
          ∏ b : Fin N, (P b (y b) * Real.exp (if Bad b (y b) then lam else 0)) :=
        Finset.sum_le_sum fun y _ => hmarkov y
    _ = Real.exp (-lam * (e + ξ) * (N : ℝ)) *
          ∏ b : Fin N, ∑ ω : Ω, (P b ω * Real.exp (if Bad b ω then lam else 0)) := by
        rw [← Finset.mul_sum, hfactor]
    _ ≤ Real.exp (-lam * (e + ξ) * (N : ℝ)) * ∏ _b : Fin N, Real.exp (lam * e + lam ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hprod_le : ∀ s : Finset (Fin N),
            ∏ b ∈ s, (∑ ω : Ω, P b ω * Real.exp (if Bad b ω then lam else 0)) ≤
              ∏ _b ∈ s, Real.exp (lam * e + lam ^ 2) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert b s hb ih =>
            rw [Finset.prod_insert hb, Finset.prod_insert hb]
            refine mul_le_mul (hsingle b) ih ?_ (Real.exp_pos _).le
            exact Finset.prod_nonneg fun c _ =>
              Finset.sum_nonneg fun ω _ => mul_nonneg (hP_nn c ω) (Real.exp_pos _).le
        exact hprod_le Finset.univ
    _ = Real.exp (-lam * (e + ξ) * (N : ℝ) + (N : ℝ) * (lam * e + lam ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
          ← Real.exp_add]
    _ ≤ Real.exp (-(N : ℝ) * lam * (ξ / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hNlam : 0 ≤ (N : ℝ) * lam := mul_nonneg hNnn hlam_pos.le
        nlinarith [hNlam, hlam_leξ]

end ChernoffTail

/-! ### 3. Theorem 3(a): Finite-to-Asymptotic Amplification for `e < 1/4` -/

section Amplification

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Outer-code achievable rate `L(M, e, ξ)` from Theorem 3(a):
    `0` when `M ≤ 1`, and `(log₂ M - h₂(2(e + ξ)) - 2(e + ξ) log₂(M - 1))⁺` when `M ≥ 2`. -/
noncomputable def outerRateBound (M : ℕ) (e ξ : ℝ) : ℝ :=
  if M ≤ 1 then 0
  else max (Real.logb 2 (M : ℝ) - binaryEntropy (2 * (e + ξ)) -
    2 * (e + ξ) * Real.logb 2 ((M - 1 : ℕ) : ℝ)) 0

/-- **Theorem 3(a) (Finite-to-asymptotic amplification):**
    If there exists a deterministic `(t, M₁, M₂)` block code for `W` with maximal error
    `e < 1/4` and `ξ > 0` with `2(e + ξ) < 1/2`, then every `(R₁, R₂) ∈ ℝ_≥0²` with
    `Rᵢ = 0 ∨ Rᵢ < L(Mᵢ, e, ξ) / t` belongs to `C_max(W)`. -/
theorem isMacMaxErrorAchievable_of_noisy_finite_code [Nonempty X₁] [Nonempty X₂]
    (W : DMC (X₁ × X₂) Y) {t M₁ M₂ : ℕ} (ht : 0 < t) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (f₁ : Fin M₁ → Fin t → X₁) (f₂ : Fin M₂ → Fin t → X₂)
    (dec : (Fin t → Y) → Fin M₁ × Fin M₂)
    {e ξ : ℝ} (he_err : ∀ m₁ m₂, macMsgPairError W t M₁ M₂ f₁ f₂ dec m₁ m₂ ≤ e)
    (hξ : 0 < ξ) (hp_lt : 2 * (e + ξ) < 1 / 2)
    {R₁ R₂ : ℝ} (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂)
    (hR₁ : R₁ = 0 ∨ R₁ < outerRateBound M₁ e ξ / (t : ℝ))
    (hR₂ : R₂ = 0 ∨ R₂ < outerRateBound M₂ e ξ / (t : ℝ)) :
    IsMacMaxErrorAchievable W R₁ R₂ := by
  classical
  have he_nn : 0 ≤ e := by
    have h0 := he_err ⟨0, hM₁⟩ ⟨0, hM₂⟩
    have hnn : 0 ≤ macMsgPairError W t M₁ M₂ f₁ f₂ dec ⟨0, hM₁⟩ ⟨0, hM₂⟩ := by
      unfold macMsgPairError
      exact Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact Finset.prod_nonneg fun _ _ => W.nonneg _ _
        · exact le_rfl
    exact hnn.trans h0
  set p := 2 * (e + ξ)
  have hp0 : 0 < p := by dsimp only [p]; linarith
  set lam := min 1 (ξ / 2)
  have hlam_pos : 0 < lam := lt_min zero_lt_one (half_pos hξ)
  have hrate_pos : 0 < lam * (ξ / 2) := mul_pos hlam_pos (half_pos hξ)
  -- Helper: for user `i` with alphabet size `M`, for all large `n` there is an outer code
  -- `C ⊆ (Fin (n / t) → Fin M)` of size `≥ max 1 ⌊2^(n R)⌋` and minimum distance `> 2(e + ξ)(n / t)`
  -- (or singleton if `R = 0`).
  have hex_outer : ∀ (M : ℕ) (hM : 0 < M) (R : ℝ), 0 ≤ R →
      (R = 0 ∨ R < outerRateBound M e ξ / (t : ℝ)) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        let N := n / t
        ∃ C : Finset (Fin N → Fin M),
          (∀ a ∈ C, ∀ b ∈ C, a ≠ b → Nat.floor (p * (N : ℝ)) + 1 ≤ hammingDist a b) ∧
          Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ C.card := by
    intro M hM R hR0 hR
    rcases hR with rfl | hR_lt
    · refine ⟨0, fun n _ => ?_⟩
      dsimp only
      refine ⟨{fun _ => ⟨0, hM⟩}, ?_, by simp⟩
      intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact (hab (ha.trans hb.symm)).elim
    · -- `R < outerRateBound M e ξ / t` implies `outerRateBound M e ξ > 0`, hence `M ≥ 2`
      set L := outerRateBound M e ξ
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      have hL_pos : 0 < L := by
        have : 0 < L / (t : ℝ) := lt_of_le_of_lt hR0 hR_lt
        exact (div_pos_iff_of_pos_right ht_pos).mp this
      have hM2 : 2 ≤ M := by
        by_contra hlt
        have hM1 : M ≤ 1 := by omega
        have hL0 : L = 0 := by simp [L, outerRateBound, hM1]
        linarith
      have hL_eq : L = Real.logb 2 (M : ℝ) - binaryEntropy p - p * Real.logb 2 ((M - 1 : ℕ) : ℝ) := by
        have hnot : ¬ (M ≤ 1) := by omega
        have hmax : max (Real.logb 2 (M : ℝ) - binaryEntropy p - p * Real.logb 2 ((M - 1 : ℕ) : ℝ)) 0 =
            Real.logb 2 (M : ℝ) - binaryEntropy p - p * Real.logb 2 ((M - 1 : ℕ) : ℝ) := by
          by_contra hne
          have hle : Real.logb 2 (M : ℝ) - binaryEntropy p - p * Real.logb 2 ((M - 1 : ℕ) : ℝ) ≤ 0 := by
            by_contra hgt; push Not at hgt; exact hne (max_eq_left hgt.le)
          have : L = 0 := by simp [L, outerRateBound, hnot, p, max_eq_right hle]
          linarith
        simpa [L, outerRateBound, hnot, p] using hmax
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / (L / (t : ℝ) - R))
      refine ⟨max N₀ t, fun n hn => ?_⟩
      dsimp only
      set N := n / t
      set rN := Nat.floor (p * (N : ℝ))
      obtain ⟨C, hC_sep, hC_gv⟩ := exists_gv_outer_code N M rN hM
      refine ⟨C, hC_sep, ?_⟩
      -- Show `2^(N L) ≤ C.card` via `card_hammingBall_le`
      have hball := card_hammingBall_le hM2 hp0 hp_lt
        (Nat.floor_le (mul_nonneg hp0.le (Nat.cast_nonneg N))) (fun _ : Fin N => (⟨0, hM⟩ : Fin M))
      have hball_pos : (0 : ℝ) < ((Finset.univ.filter
          (fun y : Fin N → Fin M => hammingDist (fun _ => ⟨0, hM⟩) y ≤ rN)).card : ℝ) := by
        have hmem : (fun _ : Fin N => (⟨0, hM⟩ : Fin M)) ∈ Finset.univ.filter
            (fun y : Fin N → Fin M => hammingDist (fun _ => ⟨0, hM⟩) y ≤ rN) := by simp
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
      have hC_ge : (2 : ℝ) ^ ((N : ℝ) * L) ≤ (C.card : ℝ) := by
        have hMN : ((M ^ N : ℕ) : ℝ) = (2 : ℝ) ^ ((N : ℝ) * Real.logb 2 (M : ℝ)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hM), Real.rpow_natCast]
          push_cast; rfl
        have hgv_real : ((M ^ N : ℕ) : ℝ) ≤ (C.card : ℝ) *
            ((Finset.univ.filter (fun y : Fin N → Fin M =>
              hammingDist (fun _ => ⟨0, hM⟩) y ≤ rN)).card : ℝ) := by exact_mod_cast hC_gv
        rw [hMN] at hgv_real
        have h1 : (2 : ℝ) ^ ((N : ℝ) * Real.logb 2 (M : ℝ)) ≤
            (C.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (binaryEntropy p + p * Real.logb 2 ((M - 1 : ℕ) : ℝ))) :=
          hgv_real.trans (mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg _))
        have h2 : (2 : ℝ) ^ ((N : ℝ) * Real.logb 2 (M : ℝ)) =
            (2 : ℝ) ^ ((N : ℝ) * L) *
              (2 : ℝ) ^ ((N : ℝ) * (binaryEntropy p + p * Real.logb 2 ((M - 1 : ℕ) : ℝ))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; rw [hL_eq]; ring
        rw [h2] at h1
        exact le_of_mul_le_mul_right h1 (by positivity)
      -- Show `n * R ≤ N * L`
      have hNR : (n : ℝ) * R ≤ (N : ℝ) * L := by
        have hN_ge : (n : ℝ) / (t : ℝ) - 1 < (N : ℝ) := by
          have hdiv := Nat.div_add_mod n t
          have hmod := Nat.mod_lt n ht
          have hlt : (n : ℝ) < (t : ℝ) * (N : ℝ) + (t : ℝ) := by
            have : n < t * N + t := by dsimp only [N]; omega
            exact_mod_cast this
          have := (div_lt_iff₀ ht_pos).mpr (by linarith : (n : ℝ) < ((N : ℝ) + 1) * (t : ℝ))
          linarith
        have hgap : 0 < L / (t : ℝ) - R := sub_pos.mpr hR_lt
        have hn_gt : L / (L / (t : ℝ) - R) < (n : ℝ) :=
          lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hn)
        have hkey : L < (n : ℝ) * (L / (t : ℝ) - R) := (div_lt_iff₀ hgap).mp hn_gt
        have hmul : ((n : ℝ) / (t : ℝ) - 1) * L = (n : ℝ) * (L / (t : ℝ)) - L := by ring
        nlinarith
      have hC_ge1 : (1 : ℝ) ≤ (C.card : ℝ) :=
        le_trans (Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg N) hL_pos.le)) hC_ge
      refine max_le (by exact_mod_cast hC_ge1) (Nat.floor_le_of_le ?_)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hNR).trans hC_ge
  -- Now prove `IsMacMaxErrorAchievable W R₁ R₂`
  obtain ⟨N₁, hN₁⟩ := hex_outer M₁ hM₁ R₁ hR₁0 hR₁
  obtain ⟨N₂, hN₂⟩ := hex_outer M₂ hM₂ R₂ hR₂0 hR₂
  refine ⟨hR₁0, hR₂0, fun ε hε => ?_⟩
  -- Pick `N₃` so that `exp(-⌊n/t⌋ * lam * (ξ / 2)) ≤ ε` for all `n ≥ N₃`
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 (-Real.log ε) / (lam * (ξ / 2)))
  refine ⟨max (max N₁ N₂) (t * (K + 1)), fun n hn => ?_⟩
  dsimp only
  set N := n / t
  have hNt : t * N ≤ n := Nat.mul_div_le n t
  obtain ⟨C₁, hC₁_sep, hC₁_card⟩ := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  obtain ⟨C₂, hC₂_sep, hC₂_card⟩ := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  set K₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  set K₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  -- Embeddings `Fin K₁ ↪ C₁` and `Fin K₂ ↪ C₂`
  let eC₁ : Fin C₁.card ≃ C₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe C₁)).symm
  let eC₂ : Fin C₂.card ≃ C₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe C₂)).symm
  let c₁ : Fin K₁ → (Fin N → Fin M₁) := fun m₁ => (eC₁ (Fin.castLE hC₁_card m₁)).1
  let c₂ : Fin K₂ → (Fin N → Fin M₂) := fun m₂ => (eC₂ (Fin.castLE hC₂_card m₂)).1
  -- Outer encoders via `MacMaxErrorFiniteCodes.blockEnc`
  let g₁ : Fin K₁ → Fin n → X₁ := fun m₁ =>
    MacMaxErrorFiniteCodes.blockEnc ht N n f₁ (c₁ m₁)
  let g₂ : Fin K₂ → Fin n → X₂ := fun m₂ =>
    MacMaxErrorFiniteCodes.blockEnc ht N n f₂ (c₂ m₂)
  -- Minimum-Hamming-distance decoders onto `Fin K₁` and `Fin K₂`
  have hK₁pos : 0 < K₁ := max_one_floor_rpow_pos n R₁
  have hK₂pos : 0 < K₂ := max_one_floor_rpow_pos n R₂
  let outerDec₁ (w : Fin N → Fin M₁) : Fin K₁ :=
    if h : ∃ m₁ : Fin K₁, (hammingDist (c₁ m₁) w : ℝ) < (e + ξ) * (N : ℝ)
    then Classical.choose h else ⟨0, hK₁pos⟩
  let outerDec₂ (w : Fin N → Fin M₂) : Fin K₂ :=
    if h : ∃ m₂ : Fin K₂, (hammingDist (c₂ m₂) w : ℝ) < (e + ξ) * (N : ℝ)
    then Classical.choose h else ⟨0, hK₂pos⟩
  let fullDec : (Fin n → Y) → Fin K₁ × Fin K₂ := fun y =>
    let inner := MacMaxErrorFiniteCodes.blockDec hNt dec y
    (outerDec₁ inner.1, outerDec₂ inner.2)
  refine ⟨g₁, g₂, fullDec, fun m₁ m₂ => ?_⟩
  -- Uniqueness of minimum-distance decoding when `hammingDist (c_i m_i) w < (e + ξ) N`
  have hdec₁_ok : ∀ w : Fin N → Fin M₁, (hammingDist (c₁ m₁) w : ℝ) < (e + ξ) * (N : ℝ) →
      outerDec₁ w = m₁ := by
    intro w hw
    have hex : ∃ m : Fin K₁, (hammingDist (c₁ m) w : ℝ) < (e + ξ) * (N : ℝ) := ⟨m₁, hw⟩
    simp only [outerDec₁, hex, ↓reduceDIte]
    set m' := Classical.choose hex
    have hm' : (hammingDist (c₁ m') w : ℝ) < (e + ξ) * (N : ℝ) := Classical.choose_spec hex
    by_contra hne
    have hcm_ne : c₁ m' ≠ c₁ m₁ := fun heq =>
      hne (Fin.castLE_injective hC₁_card (eC₁.injective (Subtype.ext heq)))
    have hsep := hC₁_sep (c₁ m') (eC₁ _).2 (c₁ m₁) (eC₁ _).2 hcm_ne
    have htri := hammingDist_triangle (c₁ m') w (c₁ m₁)
    rw [hammingDist_comm w (c₁ m₁)] at htri
    have hlt_fl : p * (N : ℝ) < (Nat.floor (p * (N : ℝ)) + 1 : ℝ) := Nat.lt_floor_add_one _
    have hsep_r : (Nat.floor (p * (N : ℝ)) + 1 : ℝ) ≤ (hammingDist (c₁ m') (c₁ m₁) : ℝ) := by
      exact_mod_cast hsep
    have htri_r : (hammingDist (c₁ m') (c₁ m₁) : ℝ) ≤
        (hammingDist (c₁ m') w : ℝ) + (hammingDist (c₁ m₁) w : ℝ) := by exact_mod_cast htri
    dsimp only [p] at hlt_fl
    linarith
  have hdec₂_ok : ∀ w : Fin N → Fin M₂, (hammingDist (c₂ m₂) w : ℝ) < (e + ξ) * (N : ℝ) →
      outerDec₂ w = m₂ := by
    intro w hw
    have hex : ∃ m : Fin K₂, (hammingDist (c₂ m) w : ℝ) < (e + ξ) * (N : ℝ) := ⟨m₂, hw⟩
    simp only [outerDec₂, hex, ↓reduceDIte]
    set m' := Classical.choose hex
    have hm' : (hammingDist (c₂ m') w : ℝ) < (e + ξ) * (N : ℝ) := Classical.choose_spec hex
    by_contra hne
    have hcm_ne : c₂ m' ≠ c₂ m₂ := fun heq =>
      hne (Fin.castLE_injective hC₂_card (eC₂.injective (Subtype.ext heq)))
    have hsep := hC₂_sep (c₂ m') (eC₂ _).2 (c₂ m₂) (eC₂ _).2 hcm_ne
    have htri := hammingDist_triangle (c₂ m') w (c₂ m₂)
    rw [hammingDist_comm w (c₂ m₂)] at htri
    have hlt_fl : p * (N : ℝ) < (Nat.floor (p * (N : ℝ)) + 1 : ℝ) := Nat.lt_floor_add_one _
    have hsep_r : (Nat.floor (p * (N : ℝ)) + 1 : ℝ) ≤ (hammingDist (c₂ m') (c₂ m₂) : ℝ) := by
      exact_mod_cast hsep
    have htri_r : (hammingDist (c₂ m') (c₂ m₂) : ℝ) ≤
        (hammingDist (c₂ m') w : ℝ) + (hammingDist (c₂ m₂) w : ℝ) := by exact_mod_cast htri
    dsimp only [p] at hlt_fl
    linarith
  -- Split `Fin n → Y` into `(Fin N → Fin t → Y) × (Fin (n - t * N) → Y)`
  let rem := n - t * N
  have hrem_eq : t * N + rem = n := Nat.add_sub_of_le hNt
  let splitY : (Fin n → Y) ≃ (Fin N → Fin t → Y) × (Fin rem → Y) :=
    { toFun := fun y =>
        (fun b j => y ⟨t * b.val + j.val, MacMaxErrorFiniteCodes.blk_lt hNt b j⟩,
         fun r => y ⟨t * N + r.val, by omega⟩)
      invFun := fun p i =>
        if h : i.val < t * N then
          p.1 ⟨i.val / t, (Nat.div_lt_iff_lt_mul ht).2 (by rw [Nat.mul_comm]; exact h)⟩
              ⟨i.val % t, Nat.mod_lt _ ht⟩
        else p.2 ⟨i.val - t * N, by omega⟩
      left_inv := fun y => by
        funext i
        dsimp only
        split_ifs with h
        · congr 1; apply Fin.ext; exact Nat.div_add_mod i.val t
        · congr 1; apply Fin.ext; dsimp only [rem]; omega
      right_inv := fun ⟨a, b⟩ => by
        ext k j
        · have hlt : t * k.val + j.val < t * N := by
            have : t * k.val + j.val < t * (k.val + 1) := by
              rw [Nat.mul_succ]; exact Nat.add_lt_add_left j.isLt _
            exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ k.isLt)
          simp only [hlt, ↓reduceDIte]
          have hdiv : (t * k.val + j.val) / t = k.val := by
            rw [Nat.mul_add_div ht, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          have hmod : (t * k.val + j.val) % t = j.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          congr 1
          · exact Fin.ext hdiv
          · exact Fin.ext hmod
        · have hge : ¬ (t * N + k.val < t * N) := by omega
          simp only [hge, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only [rem]; omega }
  -- Channel transition probability factors across the `N` blocks and the `rem` padding symbols
  let Pblock : Fin N → (Fin t → Y) → ℝ := fun b yb =>
    ∏ j : Fin t, W.trans (f₁ (c₁ m₁ b) j, f₂ (c₂ m₂ b) j) (yb j)
  let Prem : (Fin rem → Y) → ℝ := fun yr =>
    ∏ r : Fin rem, W.trans (g₁ m₁ ⟨t * N + r.val, by omega⟩, g₂ m₂ ⟨t * N + r.val, by omega⟩) (yr r)
  have htrans_split : ∀ y : Fin n → Y,
      (∏ i : Fin n, W.trans (g₁ m₁ i, g₂ m₂ i) (y i)) =
        (∏ b : Fin N, Pblock b ((splitY y).1 b)) * Prem (splitY y).2 := by
    intro y
    -- Reindex `Fin n` via `Fin (t * N) ⊕ Fin rem` and `Fin N × Fin t`
    let idxEquiv : (Fin N × Fin t) ⊕ Fin rem ≃ Fin n :=
      { toFun := fun s => match s with
          | Sum.inl (b, j) => ⟨t * b.val + j.val, MacMaxErrorFiniteCodes.blk_lt hNt b j⟩
          | Sum.inr r => ⟨t * N + r.val, by omega⟩
        invFun := fun i =>
          if h : i.val < t * N then
            Sum.inl (⟨i.val / t, (Nat.div_lt_iff_lt_mul ht).2 (by rw [Nat.mul_comm]; exact h)⟩,
                     ⟨i.val % t, Nat.mod_lt _ ht⟩)
          else Sum.inr ⟨i.val - t * N, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl bj =>
            rcases bj with ⟨b, j⟩
            have hlt : t * b.val + j.val < t * N := by
              have : t * b.val + j.val < t * (b.val + 1) := by
                rw [Nat.mul_succ]; exact Nat.add_lt_add_left j.isLt _
              exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ b.isLt)
            simp only [hlt, ↓reduceDIte]
            congr 1
            exact Prod.ext
              (Fin.ext (by dsimp only; rw [Nat.mul_add_div ht, Nat.div_eq_of_lt j.isLt, Nat.add_zero]))
              (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]))
          | inr r =>
            have hge : ¬ (t * N + r.val < t * N) := by omega
            simp only [hge, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only [rem]; omega
        right_inv := fun i => by
          dsimp only
          split_ifs with h
          · apply Fin.ext; exact Nat.div_add_mod i.val t
          · apply Fin.ext; dsimp only [rem]; omega }
    rw [← Equiv.prod_comp idxEquiv, Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [idxEquiv, g₁, g₂, Pblock, splitY, Equiv.coe_fn_mk]
    rw [MacMaxErrorFiniteCodes.blockEnc_apply ht hNt,
      MacMaxErrorFiniteCodes.blockEnc_apply ht hNt]
  -- If `fullDec y ≠ (m₁, m₂)`, then at least `(e + ξ) * N` blocks had `dec ((splitY y).1 b) ≠ (c₁ m₁ b, c₂ m₂ b)`
  let Bad : Fin N → (Fin t → Y) → Prop := fun b yb => dec yb ≠ (c₁ m₁ b, c₂ m₂ b)
  have herr_imp : ∀ y : Fin n → Y, fullDec y ≠ (m₁, m₂) →
      (e + ξ) * (N : ℝ) ≤ ((Finset.univ.filter (fun b : Fin N => Bad b ((splitY y).1 b))).card : ℝ) := by
    intro y hy
    by_contra hlt
    push Not at hlt
    apply hy
    have hd₁ : hammingDist (c₁ m₁) (MacMaxErrorFiniteCodes.blockDec hNt dec y).1 ≤
        (Finset.univ.filter (fun b : Fin N => Bad b ((splitY y).1 b))).card := by
      unfold hammingDist
      refine Finset.card_le_card fun b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      intro heq
      apply hb
      exact (congrArg Prod.fst heq).symm
    have hd₂ : hammingDist (c₂ m₂) (MacMaxErrorFiniteCodes.blockDec hNt dec y).2 ≤
        (Finset.univ.filter (fun b : Fin N => Bad b ((splitY y).1 b))).card := by
      unfold hammingDist
      refine Finset.card_le_card fun b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      intro heq
      apply hb
      exact (congrArg Prod.snd heq).symm
    have h1 : outerDec₁ (MacMaxErrorFiniteCodes.blockDec hNt dec y).1 = m₁ :=
      hdec₁_ok _ (lt_of_le_of_lt (Nat.cast_le.mpr hd₁) hlt)
    have h2 : outerDec₂ (MacMaxErrorFiniteCodes.blockDec hNt dec y).2 = m₂ :=
      hdec₂_ok _ (lt_of_le_of_lt (Nat.cast_le.mpr hd₂) hlt)
    exact Prod.ext h1 h2
  -- Sum over `y : Fin n → Y`, marginalize out `yr : Fin rem → Y`, and apply `prod_block_error_tail`
  have hPblock_nn : ∀ b yb, 0 ≤ Pblock b yb := fun b yb =>
    Finset.prod_nonneg fun _ _ => W.nonneg _ _
  have hPblock_sum : ∀ b, ∑ yb : Fin t → Y, Pblock b yb = 1 := fun b =>
    (W.power t).sum_one (fun j => (f₁ (c₁ m₁ b) j, f₂ (c₂ m₂ b) j))
  have hPrem_sum : ∑ yr : Fin rem → Y, Prem yr = 1 :=
    (W.power rem).sum_one (fun r => (g₁ m₁ ⟨t * N + r.val, by omega⟩, g₂ m₂ ⟨t * N + r.val, by omega⟩))
  have hBad_le : ∀ b, ∑ yb : Fin t → Y, (if Bad b yb then Pblock b yb else 0) ≤ e :=
    fun b => he_err (c₁ m₁ b) (c₂ m₂ b)
  have htail := prod_block_error_tail Pblock hPblock_nn hPblock_sum Bad hBad_le hξ
  have herr_le_tail : macMsgPairError W n K₁ K₂ g₁ g₂ fullDec m₁ m₂ ≤
      Real.exp (-(N : ℝ) * lam * (ξ / 2)) := by
    unfold macMsgPairError
    calc ∑ y : Fin n → Y, (if fullDec y ≠ (m₁, m₂) then ∏ i : Fin n, W.trans (g₁ m₁ i, g₂ m₂ i) (y i) else 0)
        ≤ ∑ y : Fin n → Y,
            (if (e + ξ) * (N : ℝ) ≤ ((Finset.univ.filter (fun b : Fin N => Bad b ((splitY y).1 b))).card : ℝ)
             then (∏ b : Fin N, Pblock b ((splitY y).1 b)) * Prem (splitY y).2 else 0) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [htrans_split y]
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 (herr_imp y h1)).elim
          · exact mul_nonneg (Finset.prod_nonneg fun b _ => hPblock_nn b _)
              (Finset.prod_nonneg fun _ _ => W.nonneg _ _)
          · exact le_rfl
      _ = (∑ yb : Fin N → Fin t → Y,
            (if (e + ξ) * (N : ℝ) ≤ ((Finset.univ.filter (fun b : Fin N => Bad b (yb b))).card : ℝ)
             then ∏ b : Fin N, Pblock b (yb b) else 0)) * (∑ yr : Fin rem → Y, Prem yr) := by
          rw [← Equiv.sum_comp splitY.symm, Fintype.sum_prod_type]
          simp only [Equiv.apply_symm_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun yb _ => ?_
          split_ifs <;> simp [Finset.mul_sum]
      _ = ∑ yb : Fin N → Fin t → Y,
            (if (e + ξ) * (N : ℝ) ≤ ((Finset.univ.filter (fun b : Fin N => Bad b (yb b))).card : ℝ)
             then ∏ b : Fin N, Pblock b (yb b) else 0) := by rw [hPrem_sum, mul_one]
      _ ≤ Real.exp (-(N : ℝ) * lam * (ξ / 2)) := htail
  refine herr_le_tail.trans ?_
  -- Finally, `N ≥ K + 1 > max 0 (-log ε) / (lam * (ξ / 2))` gives `exp(-N * lam * (ξ / 2)) ≤ ε`
  have hN_ge_K : K + 1 ≤ N := by
    have h1 : t * (K + 1) ≤ n := le_trans (le_max_right _ _) hn
    exact (Nat.le_div_iff_mul_le ht).mpr (by rw [Nat.mul_comm]; exact h1)
  have hK_lt : max 0 (-Real.log ε) / (lam * (ξ / 2)) < (N : ℝ) := by
    have h1 : (K : ℝ) < (N : ℝ) := by exact_mod_cast (show K < N by omega)
    exact lt_trans hK h1
  have hprod_gt : -Real.log ε < (N : ℝ) * (lam * (ξ / 2)) := by
    have h2 := (div_lt_iff₀ hrate_pos).mp hK_lt
    exact lt_of_le_of_lt (le_max_right _ _) h2
  have hexp_le : Real.exp (-(N : ℝ) * lam * (ξ / 2)) ≤ Real.exp (Real.log ε) := by
    refine Real.exp_le_exp.mpr ?_; linarith
  rwa [Real.exp_log hε] at hexp_le

end Amplification

/-! ### 4. Theorem 3(b): Finite-Code Witness Equivalence and Uniform Lower Semicomputability -/

section LowerSemicomputability

/-- Exact rational maximal-error probability of a finite `(t, M₁, M₂)` code on a rational
    weight-table DM-MAC `macOfWeights v hv`. -/
def rationalMaxError {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (t M₁ M₂ : ℕ) (f₁ : Fin M₁ → Fin t → Fin k₁) (f₂ : Fin M₂ → Fin t → Fin k₂)
    (dec : (Fin t → Fin kY) → Fin M₁ × Fin M₂) : ℚ :=
  let pairErrQ (m₁ : Fin M₁) (m₂ : Fin M₂) : ℚ :=
    ∑ y : Fin t → Fin kY,
      if dec y ≠ (m₁, m₂) then
        ∏ i : Fin t, (v (f₁ m₁ i) (f₂ m₂ i) (y i) : ℚ) /
          (∑ y' : Fin kY, (v (f₁ m₁ i) (f₂ m₂ i) y' : ℚ))
      else 0
  Finset.univ.fold max 0 (fun p : Fin M₁ × Fin M₂ => pairErrQ p.1 p.2)

/-- `rationalMaxError` equals the real maximal error of the code on `macOfWeights v hv`. -/
lemma rationalMaxError_cast_ge {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    {t M₁ M₂ : ℕ} (f₁ : Fin M₁ → Fin t → Fin k₁) (f₂ : Fin M₂ → Fin t → Fin k₂)
    (dec : (Fin t → Fin kY) → Fin M₁ × Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    macMsgPairError (macOfWeights v hv) t M₁ M₂ f₁ f₂ dec m₁ m₂ ≤
      (rationalMaxError v t M₁ M₂ f₁ f₂ dec : ℝ) := by
  let pairErrQ (a : Fin M₁) (b : Fin M₂) : ℚ :=
    ∑ y : Fin t → Fin kY,
      if dec y ≠ (a, b) then
        ∏ i : Fin t, (v (f₁ a i) (f₂ b i) (y i) : ℚ) /
          (∑ y' : Fin kY, (v (f₁ a i) (f₂ b i) y' : ℚ))
      else 0
  have hcast : (pairErrQ m₁ m₂ : ℝ) =
      macMsgPairError (macOfWeights v hv) t M₁ M₂ f₁ f₂ dec m₁ m₂ := by
    unfold macMsgPairError macOfWeights
    simp only [pairErrQ, Rat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp only [Rat.cast_prod, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
    · simp
  rw [← hcast]
  have hle : pairErrQ m₁ m₂ ≤ rationalMaxError v t M₁ M₂ f₁ f₂ dec := by
    unfold rationalMaxError
    have hfold : ∀ (s : Finset (Fin M₁ × Fin M₂)), (m₁, m₂) ∈ s →
        pairErrQ m₁ m₂ ≤ s.fold max 0 (fun p : Fin M₁ × Fin M₂ => pairErrQ p.1 p.2) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hs with rfl | hms
        · exact le_max_left _ _
        · exact (ih hms).trans (le_max_right _ _)
    exact hfold Finset.univ (Finset.mem_univ _)
  exact_mod_cast hle

lemma rationalMaxError_le_of_forall {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    {t M₁ M₂ : ℕ} (f₁ : Fin M₁ → Fin t → Fin k₁) (f₂ : Fin M₂ → Fin t → Fin k₂)
    (dec : (Fin t → Fin kY) → Fin M₁ × Fin M₂) {e : ℝ} (he : 0 ≤ e)
    (herr : ∀ m₁ m₂, macMsgPairError (macOfWeights v hv) t M₁ M₂ f₁ f₂ dec m₁ m₂ ≤ e) :
    (rationalMaxError v t M₁ M₂ f₁ f₂ dec : ℝ) ≤ e := by
  let pairErrQ (a : Fin M₁) (b : Fin M₂) : ℚ :=
    ∑ y : Fin t → Fin kY,
      if dec y ≠ (a, b) then
        ∏ i : Fin t, (v (f₁ a i) (f₂ b i) (y i) : ℚ) /
          (∑ y' : Fin kY, (v (f₁ a i) (f₂ b i) y' : ℚ))
      else 0
  have hfold : ∀ (s : Finset (Fin M₁ × Fin M₂)),
      ((s.fold max 0 (fun p => pairErrQ p.1 p.2) : ℚ) : ℝ) ≤ e := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using he
    | insert p s hp ih =>
      rw [Finset.fold_insert hp, Rat.cast_max]
      refine max_le ?_ ih
      have hcast : (pairErrQ p.1 p.2 : ℝ) =
          macMsgPairError (macOfWeights v hv) t M₁ M₂ f₁ f₂ dec p.1 p.2 := by
        unfold macMsgPairError macOfWeights
        simp only [pairErrQ, Rat.cast_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · simp only [Rat.cast_prod, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
        · simp
      rw [hcast]
      exact herr p.1 p.2
  exact hfold Finset.univ

/-- **Theorem 3(b) (Exact finite-code witness characterization of `C_{max,ray} > r`):**
    For any rational DM-MAC `W = macOfWeights v hv`, nonzero nonnegative rational ray `(α, β)`,
    and rational threshold `r : ℚ`, `C_{max,ray}(W, α, β) > r` holds iff either `r < 0` or
    there exists a finite `(t, M₁, M₂)` code `(f₁, f₂, dec)` and rational `ξ > 0` such that
    `2(e + ξ) < 1/2` (where `e = rationalMaxError v t M₁ M₂ f₁ f₂ dec`) and
    `(α = 0 ∨ r * α < outerRateBound M₁ e ξ / t)` and `(β = 0 ∨ r * β < outerRateBound M₂ e ξ / t)`. -/
theorem macMaxErrorRayCapacity_gt_iff_finite_cert
    {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkY : 0 < kY)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) (r : ℚ) :
    (r : ℝ) < macMaxErrorRayCapacity (macOfWeights v hv) α β ↔
      r < 0 ∨
      ∃ (t M₁ M₂ : ℕ) (_ : 0 < t) (_ : 0 < M₁) (_ : 0 < M₂)
        (f₁ : Fin M₁ → Fin t → Fin k₁) (f₂ : Fin M₂ → Fin t → Fin k₂)
        (dec : (Fin t → Fin kY) → Fin M₁ × Fin M₂) (ξ : ℚ),
        0 < ξ ∧
        2 * (rationalMaxError v t M₁ M₂ f₁ f₂ dec + ξ) < (1 : ℚ) / 2 ∧
        (α = 0 ∨ (r : ℝ) * α < outerRateBound M₁ (rationalMaxError v t M₁ M₂ f₁ f₂ dec) ξ / (t : ℝ)) ∧
        (β = 0 ∨ (r : ℝ) * β < outerRateBound M₂ (rationalMaxError v t M₁ M₂ f₁ f₂ dec) ξ / (t : ℝ)) := by
  haveI : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
  haveI : Nonempty (Fin k₂) := ⟨⟨0, hk₂⟩⟩
  haveI : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
  set W := macOfWeights v hv
  constructor
  · intro hlt
    by_cases hr0 : r < 0
    · exact Or.inl hr0
    · right
      push Not at hr0
      have hr0_r : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      -- Pick `r' ∈ (r, C_ray)` with `(r' α, r' β) ∈ C_max(W)`
      have hne : ({ s : ℝ | 0 ≤ s ∧ IsMacMaxErrorAchievable W (s * α) (s * β) }).Nonempty :=
        ⟨0, le_rfl, by simpa using InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.isMacMaxErrorAchievable_zero W⟩
      obtain ⟨r', ⟨hr'0, hr'_ach⟩, hr'_gt⟩ := exists_lt_of_lt_csSup hne hlt
      have hr'_pos : 0 < r' := lt_of_le_of_lt hr0_r hr'_gt
      -- Pick rational `e₀, ξ > 0` with `2(e₀ + ξ) < 1/2` and `(1 - 2(e₀ + ξ)) * r' > r`
      set gap := (r' - (r : ℝ)) / (8 * r')
      have hgap_pos : 0 < gap := div_pos (by linarith) (by positivity)
      obtain ⟨ξ, hξ_pos, hξ_lt⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 16) gap by positivity)
      have hξ_q : (0 : ℚ) < ξ := by exact_mod_cast hξ_pos
      have hξ_lt16 : (ξ : ℝ) < 1 / 16 := lt_of_lt_of_le hξ_lt (min_le_left _ _)
      have hξ_ltg : (ξ : ℝ) < gap := lt_of_lt_of_le hξ_lt (min_le_right _ _)
      -- Take `e₀ := ξ` (so `2(e₀ + ξ) = 4 ξ < 1/4 < 1/2` and `(1 - 4 ξ) r' > r`)
      have h4ξ_lt : 4 * (ξ : ℝ) < 1 / 2 := by linarith
      have h1m4ξ : (r : ℝ) < (1 - 4 * (ξ : ℝ)) * r' := by
        have : 4 * (ξ : ℝ) * r' < (r' - (r : ℝ)) / 2 := by
          have h1 : (ξ : ℝ) < (r' - (r : ℝ)) / (8 * r') := hξ_ltg
          have h2 := (lt_div_iff₀ (show (0 : ℝ) < 8 * r' by positivity)).mp h1
          linarith
        linarith
      -- Obtain a length-`t` code for `(r' α, r' β)` with maximal error `≤ ξ` for sufficiently large `t`
      obtain ⟨N, hN⟩ := hr'_ach.2.2 (ξ : ℝ) hξ_pos
      -- Pick `t ≥ max N 1` large enough that `(1 - 4 ξ) * (r' * α - 1/t) - 1/t > r * α` (if `α > 0`)
      -- and similarly for `β > 0`.
      set margin := ((1 - 4 * (ξ : ℝ)) * r' - (r : ℝ))
      have hmargin_pos : 0 < margin := sub_pos.mpr h1m4ξ
      obtain ⟨T₁, hT₁⟩ := exists_nat_gt (2 / (margin * (if 0 < α then α else 1)))
      obtain ⟨T₂, hT₂⟩ := exists_nat_gt (2 / (margin * (if 0 < β then β else 1)))
      obtain ⟨T₃, hT₃⟩ := exists_nat_gt (2 / (r' * (if 0 < α then α else 1)))
      obtain ⟨T₄, hT₄⟩ := exists_nat_gt (2 / (r' * (if 0 < β then β else 1)))
      set t := max (max N 1) (max (max T₁ T₂) (max T₃ T₄))
      have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) (le_max_left _ _))
      have htN : N ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
      set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * (r' * α))))
      set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * (r' * β))))
      obtain ⟨f₁, f₂, dec, herr⟩ := hN t htN
      have hM₁_pos : 0 < M₁ := max_one_floor_rpow_pos t (r' * α)
      have hM₂_pos : 0 < M₂ := max_one_floor_rpow_pos t (r' * β)
      set eQ := rationalMaxError v t M₁ M₂ f₁ f₂ dec
      have heQ_le : (eQ : ℝ) ≤ (ξ : ℝ) := rationalMaxError_le_of_forall v hv f₁ f₂ dec hξ_pos.le herr
      have heQ_nn : (0 : ℝ) ≤ (eQ : ℝ) := by
        have h0 := rationalMaxError_cast_ge v hv f₁ f₂ dec ⟨0, hM₁_pos⟩ ⟨0, hM₂_pos⟩
        have hnn : 0 ≤ macMsgPairError W t M₁ M₂ f₁ f₂ dec ⟨0, hM₁_pos⟩ ⟨0, hM₂_pos⟩ := by
          unfold macMsgPairError
          exact Finset.sum_nonneg fun y _ => by
            split_ifs; exact Finset.prod_nonneg fun _ _ => W.nonneg _ _; exact le_rfl
        exact hnn.trans h0
      have hp_lt_q : 2 * (eQ + ξ) < (1 : ℚ) / 2 := by
        rw [← Rat.cast_lt (K := ℝ)]
        push_cast
        linarith
      -- Helper for each positive coordinate `c > 0`
      have hcoord : ∀ (c : ℝ) (hc : 0 < c) (Tc1 Tc2 : ℕ),
          2 / (margin * c) < (Tc1 : ℝ) → 2 / (r' * c) < (Tc2 : ℝ) →
          Tc1 ≤ t → Tc2 ≤ t →
          (r : ℝ) * c <
            outerRateBound (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * (r' * c))))) eQ ξ / (t : ℝ) := by
        intro c hc Tc1 Tc2 hTc1 hTc2 ht1 ht2
        set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * (r' * c))))
        have ht_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
        have htrc : 2 < (t : ℝ) * (r' * c) := by
          have h1 : 2 / (r' * c) < (t : ℝ) := lt_of_lt_of_le hTc2 (by exact_mod_cast ht2)
          have h2 := (div_lt_iff₀ (mul_pos hr'_pos hc)).mp h1
          linarith
        have hM2 : 2 ≤ M := by
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) * (r' * c)) := by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) htrc.le
            norm_num at this; exact this
          have hfl : 4 ≤ Nat.floor ((2 : ℝ) ^ ((t : ℝ) * (r' * c))) := Nat.le_floor h4
          exact le_trans (by norm_num) (le_trans hfl (le_max_right 1 _))
        have hnot1 : ¬ (M ≤ 1) := by omega
        -- `log₂ M ≥ t * r' * c - 1`
        have hlogM : (t : ℝ) * (r' * c) - 1 ≤ Real.logb 2 (M : ℝ) := by
          have hhalf : (2 : ℝ) ^ ((t : ℝ) * (r' * c)) / 2 ≤ (M : ℝ) := by
            have hfl : (2 : ℝ) ^ ((t : ℝ) * (r' * c)) - 1 <
                (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * (r' * c))) : ℝ) := Nat.sub_one_lt_floor _
            have hfl_le : (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * (r' * c))) : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast le_max_right 1 _
            have h1_le : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
            by_cases h2 : (2 : ℝ) ^ ((t : ℝ) * (r' * c)) ≤ 2 <;> linarith
          have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hhalf
          rw [Real.logb_div (by positivity) (by norm_num),
            Real.logb_rpow (by norm_num) (by norm_num),
            Real.logb_self_eq_one one_lt_two] at hlog
          exact hlog
        -- `log₂(M - 1) ≤ log₂ M`, `binaryEntropy (2(eQ + ξ)) ≤ 1`, and `2(eQ + ξ) ≤ 4 ξ`
        have hlogM1 : Real.logb 2 ((M - 1 : ℕ) : ℝ) ≤ Real.logb 2 (M : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast (show 0 < M - 1 by omega))
            (by exact_mod_cast Nat.sub_le M 1)
        have hbin_le1 : binaryEntropy (2 * ((eQ : ℝ) + (ξ : ℝ))) ≤ 1 :=
          InfoTheory.Known.binaryEntropy_le_one (by linarith) (by linarith)
        have h2eξ_le : 2 * ((eQ : ℝ) + (ξ : ℝ)) ≤ 4 * (ξ : ℝ) := by linarith
        have hlogM_nn : 0 ≤ Real.logb 2 (M : ℝ) :=
          Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ M by omega))
        have hL_ge : (1 - 4 * (ξ : ℝ)) * Real.logb 2 (M : ℝ) - 1 ≤ outerRateBound M eQ ξ := by
          unfold outerRateBound
          simp only [hnot1, ↓reduceIte]
          refine le_trans ?_ (le_max_left _ _)
          have h1 : 2 * ((eQ : ℝ) + (ξ : ℝ)) * Real.logb 2 ((M - 1 : ℕ) : ℝ) ≤
              4 * (ξ : ℝ) * Real.logb 2 (M : ℝ) := by
            have h2e_nn : 0 ≤ 2 * ((eQ : ℝ) + (ξ : ℝ)) := by linarith
            have hlogM1_nn : 0 ≤ Real.logb 2 ((M - 1 : ℕ) : ℝ) :=
              Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ M - 1 by omega))
            nlinarith
          linarith
        have hmargin_t : 2 < (t : ℝ) * (margin * c) := by
          have h1 : 2 / (margin * c) < (t : ℝ) := lt_of_lt_of_le hTc1 (by exact_mod_cast ht1)
          have h2 := (div_lt_iff₀ (mul_pos hmargin_pos hc)).mp h1
          linarith
        rw [lt_div_iff₀ ht_r]
        have h1m4_nn : 0 ≤ 1 - 4 * (ξ : ℝ) := by linarith
        have hmul_log := mul_le_mul_of_nonneg_left hlogM h1m4_nn
        dsimp only [margin] at hmargin_t
        nlinarith
      refine ⟨t, M₁, M₂, ht_pos, hM₁_pos, hM₂_pos, f₁, f₂, dec, ξ, hξ_q, hp_lt_q, ?_, ?_⟩
      · rcases eq_or_lt_of_le hα with rfl | hα_pos
        · exact Or.inl rfl
        · right
          refine hcoord α hα_pos T₁ T₃ (by simpa [hα_pos] using hT₁) (by simpa [hα_pos] using hT₃)
            (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
            (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · exact Or.inl rfl
        · right
          refine hcoord β hβ_pos T₂ T₄ (by simpa [hβ_pos] using hT₂) (by simpa [hβ_pos] using hT₄)
            (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  · -- Reverse direction: any witness certifies `C_{max,ray}(W, α, β) > r`
    rintro (hr_neg | ⟨t, M₁, M₂, ht, hM₁, hM₂, f₁, f₂, dec, ξ, hξ, hp_lt, h1, h2⟩)
    · have hnn := InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxErrorRayCapacity_nonneg
        W hα hβ hsum
      have hr_neg_r : (r : ℝ) < 0 := by exact_mod_cast hr_neg
      linarith
    · by_cases hr_neg : (r : ℝ) < 0
      · have hnn := InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxErrorRayCapacity_nonneg
          W hα hβ hsum
        linarith
      · push Not at hr_neg
        set eQ := rationalMaxError v t M₁ M₂ f₁ f₂ dec
        -- Pick `γ > 0` small enough that `(r + γ) α < L₁ / t` (when `α > 0`) and `(r + γ) β < L₂ / t` (when `β > 0`)
        set g₁ := if h : 0 < α then (outerRateBound M₁ eQ ξ / (t : ℝ) - (r : ℝ) * α) / (2 * α) else 1
        set g₂ := if h : 0 < β then (outerRateBound M₂ eQ ξ / (t : ℝ) - (r : ℝ) * β) / (2 * β) else 1
        have hg₁ : 0 < g₁ := by
          dsimp only [g₁]; split_ifs with h
          · rcases h1 with rfl | h1lt
            · exact (lt_irrefl 0 h).elim
            · exact div_pos (by linarith) (by positivity)
          · norm_num
        have hg₂ : 0 < g₂ := by
          dsimp only [g₂]; split_ifs with h
          · rcases h2 with rfl | h2lt
            · exact (lt_irrefl 0 h).elim
            · exact div_pos (by linarith) (by positivity)
          · norm_num
        set γ := min g₁ g₂
        have hγ_pos : 0 < γ := lt_min hg₁ hg₂
        have hach : IsMacMaxErrorAchievable W (((r : ℝ) + γ) * α) (((r : ℝ) + γ) * β) := by
          refine isMacMaxErrorAchievable_of_noisy_finite_code W ht hM₁ hM₂ f₁ f₂ dec
            (fun m₁ m₂ => rationalMaxError_cast_ge v hv f₁ f₂ dec m₁ m₂)
            (show (0 : ℝ) < (ξ : ℝ) by exact_mod_cast hξ)
            (by have h := Rat.cast_lt (K := ℝ).mpr hp_lt; push_cast at h; exact h)
            (mul_nonneg (by linarith) hα) (mul_nonneg (by linarith) hβ) ?_ ?_
          · rcases eq_or_lt_of_le hα with rfl | hα_pos
            · exact Or.inl (by ring)
            · right
              have hγ_le : γ ≤ (outerRateBound M₁ eQ ξ / (t : ℝ) - (r : ℝ) * α) / (2 * α) := by
                calc γ ≤ g₁ := min_le_left _ _
                  _ = _ := by simp [g₁, hα_pos]
              have hmul := (le_div_iff₀ (show 0 < 2 * α by positivity)).mp hγ_le
              rcases h1 with rfl | h1lt
              · exact (lt_irrefl 0 hα_pos).elim
              · nlinarith
          · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
            · exact Or.inl (by ring)
            · right
              have hγ_le : γ ≤ (outerRateBound M₂ eQ ξ / (t : ℝ) - (r : ℝ) * β) / (2 * β) := by
                calc γ ≤ g₂ := min_le_right _ _
                  _ = _ := by simp [g₂, hβ_pos]
              have hmul := (le_div_iff₀ (show 0 < 2 * β by positivity)).mp hγ_le
              rcases h2 with rfl | h2lt
              · exact (lt_irrefl 0 hβ_pos).elim
              · nlinarith
        have hle := MacMaxErrorFiniteCodes.le_macMaxErrorRayCapacity_of_achievable W hα hβ hsum
          (by linarith) hach
        linarith

/-- Nonnegative rational value represented by `(p, q) : ℕ × ℕ`, namely `(p : ℝ) / ((q + 1 : ℕ) : ℝ)`. -/
noncomputable def ratPairVal (pq : ℕ × ℕ) : ℝ := (pq.1 : ℝ) / ((pq.2 + 1 : ℕ) : ℝ)

/-- **Theorem 3(b) (Promise computability ↔ upper semicomputability, given lower semicomputability):**
    For any nonnegative real-valued function `F : ι → ℝ`, if `F` is lower semicomputable
    (there is a partial recursive predicate `L : ι × (ℕ × ℕ) →. Unit` halting iff
    `p / (q + 1) < F x`), then existence of a computable promise decider for `F x ≶ p / (q + 1)`
    with gap `1 / (prec + 1)` is equivalent to existence of an upper semidecider
    `U : ι × (ℕ × ℕ) →. Unit` halting iff `F x < p / (q + 1)`. -/
theorem promise_computable_iff_upper_semicomputable {ι : Type*} [Primcodable ι]
    (F : ι → ℝ) (hF_nn : ∀ x, 0 ≤ F x)
    (hL : ∃ L : ι × (ℕ × ℕ) →. Unit, Partrec L ∧ ∀ x pq, (L (x, pq)).Dom ↔ ratPairVal pq < F x) :
    (∃ D : ι × (ℕ × ℕ) × ℕ → Bool, Computable D ∧
      ∀ (x : ι) (pq : ℕ × ℕ) (prec : ℕ),
        (F x ≤ ratPairVal pq - (1 : ℝ) / ((prec + 1 : ℕ) : ℝ) → D (x, pq, prec) = true) ∧
        (ratPairVal pq + (1 : ℝ) / ((prec + 1 : ℕ) : ℝ) ≤ F x → D (x, pq, prec) = false)) ↔
    (∃ U : ι × (ℕ × ℕ) →. Unit, Partrec U ∧ ∀ x pq, (U (x, pq)).Dom ↔ F x < ratPairVal pq) := by
  constructor
  · -- Promise decider → upper semidecider:
    -- Test `2*(q+1) ≤ p*(k+1)` AND `D (x, r - 2/(k+1), k) = true`.
    rintro ⟨D, hD_comp, hD_spec⟩
    let shiftSub : (ℕ × ℕ) × ℕ → ℕ × ℕ := fun ⟨⟨p, q⟩, k⟩ =>
      (p * (k + 1) - 2 * (q + 1), (q + 1) * (k + 1) - 1)
    have hshift_val : ∀ (pq : ℕ × ℕ) (k : ℕ), 2 * (pq.2 + 1) ≤ pq.1 * (k + 1) →
        ratPairVal (shiftSub (pq, k)) = ratPairVal pq - (2 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rintro ⟨p, q⟩ k hle
      unfold ratPairVal shiftSub
      have hpos : 1 ≤ (q + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos k)
      have hden : ((q + 1) * (k + 1) - 1 + 1 : ℕ) = (q + 1) * (k + 1) := Nat.sub_add_cancel hpos
      rw [hden, Nat.cast_sub hle]
      push_cast
      have hq : ((q : ℝ) + 1) ≠ 0 := by positivity
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hq, hk]
    have hshift_prim : Primrec shiftSub := by
      have hp : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
      have hq1 : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.2 + 1) :=
        Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
      have hk1 : Primrec (fun x : (ℕ × ℕ) × ℕ => x.2 + 1) :=
        Primrec.succ.comp Primrec.snd
      have hnum : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1 * (x.2 + 1) - 2 * (x.1.2 + 1)) :=
        Primrec.nat_sub.comp (Primrec.nat_mul.comp hp hk1) (Primrec.nat_mul.comp (Primrec.const 2) hq1)
      have hden : Primrec (fun x : (ℕ × ℕ) × ℕ => (x.1.2 + 1) * (x.2 + 1) - 1) :=
        Primrec.pred.comp (Primrec.nat_mul.comp hq1 hk1)
      exact hnum.pair hden
    let test : (ι × (ℕ × ℕ)) × ℕ → Bool := fun a =>
      decide (2 * (a.1.2.2 + 1) ≤ a.1.2.1 * (a.2 + 1)) && D (a.1.1, shiftSub (a.1.2, a.2), a.2)
    have htest_comp : Computable test := by
      have h1 : Computable (fun a : (ι × (ℕ × ℕ)) × ℕ => a.1.1) :=
        Computable.fst.comp Computable.fst
      have harg : Computable (fun a : (ι × (ℕ × ℕ)) × ℕ => (a.1.2, a.2)) :=
        (Computable.snd.comp Computable.fst).pair Computable.snd
      have h2 : Computable (fun a : (ι × (ℕ × ℕ)) × ℕ => shiftSub (a.1.2, a.2)) :=
        (hshift_prim.to_comp.comp harg).of_eq fun _ => rfl
      have hD' : Computable (fun a : (ι × (ℕ × ℕ)) × ℕ => D (a.1.1, shiftSub (a.1.2, a.2), a.2)) :=
        (hD_comp.comp (h1.pair (h2.pair Computable.snd))).of_eq fun _ => rfl
      have hcond : Computable (fun a : (ι × (ℕ × ℕ)) × ℕ =>
          decide (2 * (a.1.2.2 + 1) ≤ a.1.2.1 * (a.2 + 1))) := by
        have hp : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.1) := Primrec.fst.comp Primrec.fst
        have hq1 : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.2 + 1) :=
          Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
        have hk1 : Primrec (fun a : (ℕ × ℕ) × ℕ => a.2 + 1) := Primrec.succ.comp Primrec.snd
        have hle_bool : Primrec (fun a : (ℕ × ℕ) × ℕ =>
            decide (2 * (a.1.2 + 1) ≤ a.1.1 * (a.2 + 1))) := by
          have hsub0 : Primrec (fun a : (ℕ × ℕ) × ℕ =>
              decide (2 * (a.1.2 + 1) - a.1.1 * (a.2 + 1) = 0)) :=
            (Primrec.eq.comp
              (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) hq1)
                (Primrec.nat_mul.comp hp hk1))
              (Primrec.const 0)).decide
          exact hsub0.of_eq fun a => by
            by_cases h : 2 * (a.1.2 + 1) ≤ a.1.1 * (a.2 + 1)
            · simp [h, Nat.sub_eq_zero_of_le h]
            · have hne : 2 * (a.1.2 + 1) - a.1.1 * (a.2 + 1) ≠ 0 := by omega
              simp [h, hne]
        exact (hle_bool.to_comp.comp harg).of_eq fun _ => rfl
      exact (Computable.cond hcond hD' (Computable.const false)).of_eq fun a => by
        dsimp only [test]; cases decide (2 * (a.1.2.2 + 1) ≤ a.1.2.1 * (a.2 + 1)) <;> rfl
    let U : ι × (ℕ × ℕ) →. Unit := fun p =>
      (Nat.rfind (fun k => Part.some (test (p, k)))).map (fun _ => ())
    refine ⟨U, ?_, fun x pq => ?_⟩
    · exact Partrec.map (Partrec.rfind (Partrec.some.comp htest_comp)) (Computable.const ()).partrec
    · have hdom : (U (x, pq)).Dom ↔ ∃ k : ℕ, test ((x, pq), k) = true := by
        simp only [U, Part.map_Dom]
        let f : ℕ →. Bool := fun k => Part.some (test ((x, pq), k))
        change (Nat.rfind f).Dom ↔ _
        rw [Nat.rfind_dom]
        constructor
        · rintro ⟨k, hk, _⟩; exact ⟨k, (Part.mem_some_iff.mp hk).symm⟩
        · rintro ⟨k, hk⟩; exact ⟨k, Part.mem_some_iff.mpr hk.symm, fun _ => Part.some_dom _⟩
      rw [hdom]
      constructor
      · rintro ⟨k, hk⟩
        simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hk
        obtain ⟨hle, hDtrue⟩ := hk
        by_contra hge
        push Not at hge
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hfalse := (hD_spec x (shiftSub (pq, k)) k).2 (by
          rw [hshift_val pq k hle]
          have h2split : (2 : ℝ) / ((k + 1 : ℕ) : ℝ) =
              (1 : ℝ) / ((k + 1 : ℕ) : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by ring
          have : (0 : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
          linarith)
        rw [hDtrue] at hfalse
        exact Bool.noConfusion hfalse
      · intro hlt
        obtain ⟨k, hk⟩ := exists_nat_gt (3 / (ratPairVal pq - F x))
        refine ⟨k, ?_⟩
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have h3le : (3 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ratPairVal pq - F x := by
          have h1 : 3 / (ratPairVal pq - F x) < ((k + 1 : ℕ) : ℝ) := by
            have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
            exact lt_of_lt_of_le hk this
          have h2 := (div_lt_iff₀ (sub_pos.mpr hlt)).mp h1
          exact (div_le_iff₀ hkpos).mpr (by linarith)
        have h3split : (3 : ℝ) / ((k + 1 : ℕ) : ℝ) =
            (2 : ℝ) / ((k + 1 : ℕ) : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by ring
        have hle : 2 * (pq.2 + 1) ≤ pq.1 * (k + 1) := by
          have h2le : (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ratPairVal pq := by
            have : (0 : ℝ) ≤ F x := hF_nn x
            have : (0 : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
            linarith
          have hqpos : (0 : ℝ) < ((pq.2 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
          unfold ratPairVal at h2le
          have hmul : (2 : ℝ) * ((pq.2 + 1 : ℕ) : ℝ) ≤ (pq.1 : ℝ) * ((k + 1 : ℕ) : ℝ) := by
            have := (div_le_div_iff₀ hkpos hqpos).mp h2le
            linarith
          exact_mod_cast hmul
        have htrue := (hD_spec x (shiftSub (pq, k)) k).1 (by
          rw [hshift_val pq k hle]; linarith)
        simp only [test, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hle, htrue⟩
  · -- Upper semidecider + lower semidecider → promise decider via `Partrec.merge'`
    rintro ⟨U, hU_rec, hU_spec⟩
    obtain ⟨L, hL_rec, hL_spec⟩ := hL
    let addHalf : (ℕ × ℕ) × ℕ → ℕ × ℕ := fun ⟨⟨p, q⟩, prec⟩ =>
      (p * (2 * (prec + 1)) + (q + 1), (q + 1) * (2 * (prec + 1)) - 1)
    let subHalf : (ℕ × ℕ) × ℕ → ℕ × ℕ := fun ⟨⟨p, q⟩, prec⟩ =>
      (p * (2 * (prec + 1)) - (q + 1), (q + 1) * (2 * (prec + 1)) - 1)
    have hadd_val : ∀ (pq : ℕ × ℕ) (prec : ℕ),
        ratPairVal (addHalf (pq, prec)) = ratPairVal pq + (1 : ℝ) / (2 * ((prec + 1 : ℕ) : ℝ)) := by
      rintro ⟨p, q⟩ prec
      unfold ratPairVal addHalf
      have hpos : 1 ≤ (q + 1) * (2 * (prec + 1)) :=
        Nat.mul_pos (Nat.succ_pos q) (Nat.mul_pos (by norm_num) (Nat.succ_pos prec))
      have hden : ((q + 1) * (2 * (prec + 1)) - 1 + 1 : ℕ) = (q + 1) * (2 * (prec + 1)) :=
        Nat.sub_add_cancel hpos
      rw [hden]
      push_cast
      have hq : ((q : ℝ) + 1) ≠ 0 := by positivity
      have hp : ((prec : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hq, hp]
    have hsub_val : ∀ (pq : ℕ × ℕ) (prec : ℕ), pq.2 + 1 ≤ pq.1 * (2 * (prec + 1)) →
        ratPairVal (subHalf (pq, prec)) = ratPairVal pq - (1 : ℝ) / (2 * ((prec + 1 : ℕ) : ℝ)) := by
      rintro ⟨p, q⟩ prec hle
      unfold ratPairVal subHalf
      have hpos : 1 ≤ (q + 1) * (2 * (prec + 1)) :=
        Nat.mul_pos (Nat.succ_pos q) (Nat.mul_pos (by norm_num) (Nat.succ_pos prec))
      have hden : ((q + 1) * (2 * (prec + 1)) - 1 + 1 : ℕ) = (q + 1) * (2 * (prec + 1)) :=
        Nat.sub_add_cancel hpos
      rw [hden, Nat.cast_sub hle]
      push_cast
      have hq : ((q : ℝ) + 1) ≠ 0 := by positivity
      have hp : ((prec : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hq, hp]
    have hadd_prim : Primrec addHalf := by
      have hp : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
      have hq1 : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.2 + 1) :=
        Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
      have h2p : Primrec (fun x : (ℕ × ℕ) × ℕ => 2 * (x.2 + 1)) :=
        Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd)
      have hnum : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1 * (2 * (x.2 + 1)) + (x.1.2 + 1)) :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp hp h2p) hq1
      have hden : Primrec (fun x : (ℕ × ℕ) × ℕ => (x.1.2 + 1) * (2 * (x.2 + 1)) - 1) :=
        Primrec.pred.comp (Primrec.nat_mul.comp hq1 h2p)
      exact hnum.pair hden
    have hsub_prim : Primrec subHalf := by
      have hp : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
      have hq1 : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.2 + 1) :=
        Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
      have h2p : Primrec (fun x : (ℕ × ℕ) × ℕ => 2 * (x.2 + 1)) :=
        Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd)
      have hnum : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1 * (2 * (x.2 + 1)) - (x.1.2 + 1)) :=
        Primrec.nat_sub.comp (Primrec.nat_mul.comp hp h2p) hq1
      have hden : Primrec (fun x : (ℕ × ℕ) × ℕ => (x.1.2 + 1) * (2 * (x.2 + 1)) - 1) :=
        Primrec.pred.comp (Primrec.nat_mul.comp hq1 h2p)
      exact hnum.pair hden
    let pU : ι × (ℕ × ℕ) × ℕ →. Bool := fun ⟨x, pq, prec⟩ =>
      (U (x, addHalf (pq, prec))).map (fun _ => true)
    let pL : ι × (ℕ × ℕ) × ℕ →. Bool := fun ⟨x, pq, prec⟩ =>
      if pq.2 + 1 ≤ pq.1 * (2 * (prec + 1)) then
        (L (x, subHalf (pq, prec))).map (fun _ => false)
      else Part.some false
    have hpU_rec : Partrec pU :=
      Partrec.map (hU_rec.comp (Computable.fst.pair (hadd_prim.to_comp.comp Computable.snd)))
        (Computable.const true).partrec
    have hpL_rec : Partrec pL := by
      have hcond : Computable (fun a : ι × (ℕ × ℕ) × ℕ =>
          decide (a.2.1.2 + 1 ≤ a.2.1.1 * (2 * (a.2.2 + 1)))) := by
        have hp : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
        have hq1 : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.2 + 1) :=
          Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
        have h2p : Primrec (fun x : (ℕ × ℕ) × ℕ => 2 * (x.2 + 1)) :=
          Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd)
        have hsub0 : Primrec (fun x : (ℕ × ℕ) × ℕ =>
            decide ((x.1.2 + 1) - x.1.1 * (2 * (x.2 + 1)) = 0)) :=
          (Primrec.eq.comp (Primrec.nat_sub.comp hq1 (Primrec.nat_mul.comp hp h2p))
            (Primrec.const 0)).decide
        have hbool : Primrec (fun x : (ℕ × ℕ) × ℕ =>
            decide (x.1.2 + 1 ≤ x.1.1 * (2 * (x.2 + 1)))) :=
          hsub0.of_eq fun x => by
            by_cases h : x.1.2 + 1 ≤ x.1.1 * (2 * (x.2 + 1))
            · simp [h, Nat.sub_eq_zero_of_le h]
            · have hne : (x.1.2 + 1) - x.1.1 * (2 * (x.2 + 1)) ≠ 0 := by omega
              simp [h, hne]
        exact (hbool.to_comp.comp Computable.snd).of_eq fun _ => rfl
      have hthen : Partrec (fun a : ι × (ℕ × ℕ) × ℕ =>
          (L (a.1, subHalf (a.2.1, a.2.2))).map (fun _ => false)) :=
        Partrec.map (hL_rec.comp (Computable.fst.pair (hsub_prim.to_comp.comp Computable.snd)))
          (Computable.const false).partrec
      have helse : Partrec (fun _ : ι × (ℕ × ℕ) × ℕ => Part.some false) :=
        (Computable.const false).partrec
      exact (Partrec.cond hcond hthen helse).of_eq fun ⟨x, pq, prec⟩ => by
        dsimp only [pL]
        by_cases h : pq.2 + 1 ≤ pq.1 * (2 * (prec + 1)) <;> simp [h]
    obtain ⟨M, hM_rec, hM_spec⟩ := Partrec.merge' hpU_rec hpL_rec
    have hM_total : ∀ p : ι × (ℕ × ℕ) × ℕ, (M p).Dom := by
      rintro ⟨x, pq, prec⟩
      have hprec_pos : (0 : ℝ) < ((prec + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos prec)
      have hhalf_pos : (0 : ℝ) < (1 : ℝ) / (2 * ((prec + 1 : ℕ) : ℝ)) := by positivity
      rcases lt_or_ge (F x) (ratPairVal pq + (1 : ℝ) / (2 * ((prec + 1 : ℕ) : ℝ))) with hlt | hge
      · have hdomU : (pU (x, pq, prec)).Dom := by
          simp only [pU, Part.map_Dom, hU_spec, hadd_val]
          exact hlt
        exact (hM_spec (x, pq, prec)).2.2 (Or.inl hdomU)
      · have hdomL : (pL (x, pq, prec)).Dom := by
          dsimp only [pL]
          split_ifs with hle
          · simp only [Part.map_Dom, hL_spec, hsub_val pq prec hle]
            linarith
          · exact Part.some_dom false
        exact (hM_spec (x, pq, prec)).2.2 (Or.inr hdomL)
    let D : ι × (ℕ × ℕ) × ℕ → Bool := fun p => (M p).get (hM_total p)
    have hD_comp : Computable D :=
      Partrec.of_eq hM_rec (fun p => (Part.some_get (hM_total p)).symm)
    refine ⟨D, hD_comp, fun x pq prec => ?_⟩
    have hprec_pos : (0 : ℝ) < ((prec + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos prec)
    have hmem : D (x, pq, prec) ∈ M (x, pq, prec) := Part.get_mem (hM_total (x, pq, prec))
    have hcases := (hM_spec (x, pq, prec)).1 (D (x, pq, prec)) hmem
    have h2eq : (1 : ℝ) / ((prec + 1 : ℕ) : ℝ) = 2 * ((1 : ℝ) / (2 * ((prec + 1 : ℕ) : ℝ))) := by ring
    have hhalf_pos : (0 : ℝ) < (1 : ℝ) / (2 * ((prec + 1 : ℕ) : ℝ)) := by positivity
    constructor
    · intro hle
      rcases hcases with hU | hL
      · simp only [pU, Part.mem_map_iff] at hU
        obtain ⟨_, _, htr⟩ := hU; exact htr.symm
      · dsimp only [pL] at hL
        split_ifs at hL with hsub_ok
        · simp only [Part.mem_map_iff] at hL
          obtain ⟨_, hdom, _⟩ := hL
          have hgt := (hL_spec x _).mp (Part.dom_iff_mem.mpr ⟨_, hdom⟩)
          rw [hsub_val pq prec hsub_ok] at hgt
          linarith
        · exfalso
          have hlt_nat : pq.1 * (2 * (prec + 1)) < pq.2 + 1 := by omega
          have hlt_real : (pq.1 : ℝ) * (2 * ((prec + 1 : ℕ) : ℝ)) < ((pq.2 + 1 : ℕ) : ℝ) := by
            exact_mod_cast hlt_nat
          have hqpos : (0 : ℝ) < ((pq.2 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
          have hr_lt : ratPairVal pq < (1 : ℝ) / (2 * ((prec + 1 : ℕ) : ℝ)) := by
            unfold ratPairVal
            rw [div_lt_div_iff₀ hqpos (by positivity)]
            linarith
          have hF0 : 0 ≤ F x := hF_nn x
          linarith
    · intro hge
      rcases hcases with hU | hL
      · simp only [pU, Part.mem_map_iff] at hU
        obtain ⟨_, hdom, _⟩ := hU
        have hlt := (hU_spec x _).mp (Part.dom_iff_mem.mpr ⟨_, hdom⟩)
        rw [hadd_val] at hlt
        linarith
      · dsimp only [pL] at hL
        split_ifs at hL with hsub_ok
        · simp only [Part.mem_map_iff] at hL
          obtain ⟨_, _, hfl⟩ := hL; exact hfl.symm
        · simp only [Part.mem_some_iff] at hL
          exact hL

end LowerSemicomputability

end InfoTheory.PaperProofs.MacMaxErrorSwitching
