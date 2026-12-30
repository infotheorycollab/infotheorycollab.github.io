import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.Barriers
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.RudnevLieKlein
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Decoupled RIP Bound on `Φ_T` (Theorem 1)

This module proves Theorem 1 (`main_decoupled_rip`) from the paper:
for any prime `p ≡ 3 (mod 4)`, nonempty `T ⊆ F_p` (`1 ≤ L = |T| ≤ p`), and `1 ≤ k ≤ p^2`,
`δ_k(Φ_T) ≤ Δ_k(Φ_T) ≤ C * ((√(k log₂(2k)) + min(√(kL), k^{3/5} + L log₂(2L))) / p + k / p^2)`,
where `C = mainRipConst C_Z C_1 C_R c_R` depends only on the published constants of
Zahl (2022) and Rudnev (2018), independent of `p, T, k`.

Structure:
- Section 1: Frobenius norm bound, Schur's test, and dyadic block reduction (`xᵀ A_S x ≤ 3 ‖W‖`).
- Section 2: Dyadic geometric summation helpers.
- Section 3: Branch 1 (`1 ≤ k ≤ p^2`): `λ_max(A_S) ≲ √(k log₂(2k)) + √(kL)`.
- Section 4: Branch 2 (`1 ≤ k ≤ p^{5/3}`): `λ_max(A_S) ≲ √(k log₂(2k)) + k^{3/5} + L log₂(2L)`.
- Section 5: Theorem 1 (`main_decoupled_rip`), combining Branches 1–2 with Theorem 3(a)–(b).
-/

namespace InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

open scoped Matrix BigOperators

private lemma sum_biUnion_le_sum_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b + ∑ b ∈ t a ∩ s.biUnion t, f b =
        ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := Finset.sum_union_inter
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

section MatrixNormsAndDyadicReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Frobenius bound on a quadratic form: `uᵀ W u ≤ ‖W‖_F ‖u‖₂²`. -/
lemma quadForm_le_frobenius (W : Matrix ι ι ℝ) (u : ι → ℝ) :
    quadForm W u ≤ Real.sqrt (∑ a : ι, ∑ b : ι, (W a b) ^ 2) * l2NormSq u := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (ι × ι)))
    (f := fun p => W p.1 p.2) (g := fun p => u p.1 * u p.2)
  have hL : ∑ p : ι × ι, W p.1 p.2 * (u p.1 * u p.2) = quadForm W u := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hR1 : ∑ p : ι × ι, (W p.1 p.2) ^ 2 = ∑ a : ι, ∑ b : ι, (W a b) ^ 2 := by
    rw [Fintype.sum_prod_type]
  have hR2 : ∑ p : ι × ι, (u p.1 * u p.2) ^ 2 = (l2NormSq u) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, l2NormSq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hL, hR1, hR2] at hcs
  have hW_nn : 0 ≤ ∑ a : ι, ∑ b : ι, (W a b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu_nn : 0 ≤ l2NormSq u := l2NormSq_nonneg u
  have hsq : (quadForm W u) ^ 2 ≤ (Real.sqrt (∑ a : ι, ∑ b : ι, (W a b) ^ 2) * l2NormSq u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hW_nn]
    exact hcs
  have hrhs_nn : 0 ≤ Real.sqrt (∑ a : ι, ∑ b : ι, (W a b) ^ 2) * l2NormSq u :=
    mul_nonneg (Real.sqrt_nonneg _) hu_nn
  nlinarith [sq_nonneg (quadForm W u - Real.sqrt (∑ a : ι, ∑ b : ι, (W a b) ^ 2) * l2NormSq u)]

/-- Schur's test for a symmetric nonnegative matrix: if every row sum is `≤ M`, then
`uᵀ W u ≤ M ‖u‖₂²`. -/
lemma quadForm_le_schur (W : Matrix ι ι ℝ)
    (hsym : ∀ a b, W a b = W b a) (hnn : ∀ a b, 0 ≤ W a b)
    {M : ℝ} (hrow : ∀ a, ∑ b : ι, W a b ≤ M) (u : ι → ℝ) :
    quadForm W u ≤ M * l2NormSq u := by
  have hpt : ∀ a b, u a * W a b * u b ≤ W a b * (u a ^ 2 + u b ^ 2) / 2 := fun a b => by
    have h0 : 0 ≤ W a b * (u a - u b) ^ 2 := mul_nonneg (hnn a b) (sq_nonneg _)
    nlinarith
  have hsum : quadForm W u ≤ ∑ a : ι, ∑ b : ι, W a b * (u a ^ 2 + u b ^ 2) / 2 :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
  have hsplit : ∑ a : ι, ∑ b : ι, W a b * (u a ^ 2 + u b ^ 2) / 2 =
      (∑ a : ι, u a ^ 2 * ∑ b : ι, W a b) / 2 + (∑ b : ι, u b ^ 2 * ∑ a : ι, W a b) / 2 := by
    have h1 : ∀ a b : ι, W a b * (u a ^ 2 + u b ^ 2) / 2 =
        (u a ^ 2 * W a b) / 2 + (u b ^ 2 * W a b) / 2 := fun a b => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    · congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  have h1 : ∑ a : ι, u a ^ 2 * ∑ b : ι, W a b ≤ M * l2NormSq u := by
    calc ∑ a : ι, u a ^ 2 * ∑ b : ι, W a b
        ≤ ∑ a : ι, u a ^ 2 * M :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (sq_nonneg _)
      _ = M * l2NormSq u := by rw [← Finset.sum_mul, mul_comm]; rfl
  have h2 : ∑ b : ι, u b ^ 2 * ∑ a : ι, W a b ≤ M * l2NormSq u := by
    calc ∑ b : ι, u b ^ 2 * ∑ a : ι, W a b
        = ∑ b : ι, u b ^ 2 * ∑ a : ι, W b a :=
          Finset.sum_congr rfl fun b _ => congrArg _ (Finset.sum_congr rfl fun a _ => hsym a b)
      _ ≤ ∑ b : ι, u b ^ 2 * M :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hrow b) (sq_nonneg _)
      _ = M * l2NormSq u := by rw [← Finset.sum_mul, mul_comm]; rfl
  linarith

/-- Dyadic block reduction (`main.tex` eqs. (16)–(17)):
For any nonempty `S ⊆ V'` and nonnegative unit vector `x : V' → ℝ` supported on `S`,
let `m := Nat.log 2 S.card`. There exist dyadic blocks `B : Fin (m + 1) → Finset (F4 p)`
and weights `u : Fin (m + 1) → ℝ` with `B j ⊆ V'`, `|B j| ≤ 2^j`, `u j ≥ 0`, `‖u‖₂² ≤ 3`,
such that `xᵀ A_{V'} x ≤ uᵀ W u` for every nonnegative matrix `W` dominating
`E(B_a, B_b) / √(2^a · 2^b)`. -/
lemma dyadic_block_reduction {p : ℕ} [Fact p.Prime] (V' : Finset (F4 p))
    (S : Finset V') (hSne : S.Nonempty)
    {x : V' → ℝ} (hx_supp : vecSupport x ⊆ S) (hx_nn : ∀ v, 0 ≤ x v) (hx_norm : l2NormSq x = 1) :
    let m := Nat.log 2 S.card
    ∃ (B : Fin (m + 1) → Finset (F4 p)) (u : Fin (m + 1) → ℝ),
      (∀ j, B j ⊆ V') ∧
      (∀ j, (B j).card ≤ 2 ^ j.1) ∧
      (∀ j, 0 ≤ u j) ∧
      l2NormSq u ≤ 3 ∧
      ∀ (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
        (∀ i j, (E_ordered (B i) (B j) : ℝ) / Real.sqrt ((2 ^ i.1 : ℝ) * (2 ^ j.1 : ℝ)) ≤ W i j) →
        quadForm (voSubAdj V') x ≤ quadForm W u := by
  intro m
  have hSpos : 0 < S.card := hSne.card_pos
  have h2m_le : 2 ^ m ≤ S.card := Nat.pow_log_le_self 2 (Nat.ne_of_gt hSpos)
  have hS_lt : S.card < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) S.card
  -- Sort `S` in nonincreasing order of `x` via `Tuple.sort` on `-x`.
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f : Fin S.card → ℝ := fun i => -x (e i).1
  let σ : Equiv.Perm (Fin S.card) := Tuple.sort f
  let π : Fin S.card ≃ S := σ.trans e
  have hπ_anti : ∀ i₁ i₂ : Fin S.card, i₁ ≤ i₂ → x (π i₂).1 ≤ x (π i₁).1 := by
    intro i₁ i₂ hle
    have hmon := Tuple.monotone_sort f hle
    simp only [Function.comp_apply, f] at hmon
    change x (e (σ i₂)).1 ≤ x (e (σ i₁)).1
    linarith
  -- Dyadic index blocks `idxSet j = {i : Fin S.card | 2^j - 1 ≤ i.1 < 2^(j+1) - 1}`.
  let idxSet : Fin (m + 1) → Finset (Fin S.card) := fun j =>
    Finset.univ.filter (fun i : Fin S.card => 2 ^ j.1 - 1 ≤ i.1 ∧ i.1 < 2 ^ (j.1 + 1) - 1)
  have hlead_lt : ∀ j : Fin (m + 1), 2 ^ j.1 - 1 < S.card := fun j => by
    have hpow : 2 ^ j.1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp j.2)
    have h1 : 1 ≤ 2 ^ j.1 := Nat.one_le_pow j.1 2 (by omega)
    omega
  let lead : Fin (m + 1) → Fin S.card := fun j => ⟨2 ^ j.1 - 1, hlead_lt j⟩
  let B : Fin (m + 1) → Finset (F4 p) := fun j => (idxSet j).image (fun i => (π i).1.1)
  let u : Fin (m + 1) → ℝ := fun j => Real.sqrt (2 ^ j.1 : ℝ) * x (π (lead j)).1
  have hidx_card_le : ∀ j : Fin (m + 1), (idxSet j).card ≤ 2 ^ j.1 := by
    intro j
    have hsub : (idxSet j).image Fin.val ⊆ Finset.Ico (2 ^ j.1 - 1) (2 ^ (j.1 + 1) - 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Ico.mpr h
    have hinj : (idxSet j).card = ((idxSet j).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    rw [hinj]
    calc ((idxSet j).image Fin.val).card
        ≤ (Finset.Ico (2 ^ j.1 - 1) (2 ^ (j.1 + 1) - 1)).card := Finset.card_le_card hsub
      _ = (2 ^ (j.1 + 1) - 1) - (2 ^ j.1 - 1) := Nat.card_Ico _ _
      _ = 2 ^ j.1 := by
          have h1 : 1 ≤ 2 ^ j.1 := Nat.one_le_pow j.1 2 (by omega)
          rw [pow_succ]; omega
  have hidx_full : ∀ j : Fin (m + 1), 1 ≤ j.1 →
      (idxSet ⟨j.1 - 1, by omega⟩).card = 2 ^ (j.1 - 1) := by
    intro j hj
    have h2j_le : 2 ^ j.1 - 1 < S.card := hlead_lt j
    have hbi : Finset.Ico (2 ^ (j.1 - 1) - 1) (2 ^ j.1 - 1) ⊆
        (idxSet ⟨j.1 - 1, by omega⟩).image Fin.val := by
      intro k hk
      have hmem := Finset.mem_Ico.mp hk
      have hk_lt : k < S.card := lt_trans hmem.2 h2j_le
      refine Finset.mem_image.mpr ⟨⟨k, hk_lt⟩, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, ?_⟩
      have : j.1 - 1 + 1 = j.1 := by omega
      rw [this]; exact hmem.2
    have hinj : (idxSet ⟨j.1 - 1, by omega⟩).card =
        ((idxSet ⟨j.1 - 1, by omega⟩).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    have hge : 2 ^ (j.1 - 1) ≤ (idxSet ⟨j.1 - 1, by omega⟩).card := by
      rw [hinj]
      calc 2 ^ (j.1 - 1)
          = (2 ^ j.1 - 1) - (2 ^ (j.1 - 1) - 1) := by
              have h1 : 1 ≤ 2 ^ (j.1 - 1) := Nat.one_le_pow _ 2 (by omega)
              have h2 : 2 ^ j.1 = 2 ^ (j.1 - 1) * 2 := by
                conv_lhs => rw [show j.1 = (j.1 - 1) + 1 by omega, pow_succ]
              omega
        _ = (Finset.Ico (2 ^ (j.1 - 1) - 1) (2 ^ j.1 - 1)).card := (Nat.card_Ico _ _).symm
        _ ≤ ((idxSet ⟨j.1 - 1, by omega⟩).image Fin.val).card := Finset.card_le_card hbi
    exact le_antisymm (hidx_card_le ⟨j.1 - 1, by omega⟩) hge
  -- Every `i : Fin S.card` belongs to a unique `idxSet j`.
  have hidx_disj : Pairwise fun j₁ j₂ : Fin (m + 1) => Disjoint (idxSet j₁) (idxSet j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : 2 ^ (j₁.1 + 1) ≤ 2 ^ j₂.1 := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have : 2 ^ (j₂.1 + 1) ≤ 2 ^ j₁.1 := Nat.pow_le_pow_right (by omega) hgt
      omega
  have hidx_cover : Finset.univ.biUnion idxSet = (Finset.univ : Finset (Fin S.card)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    let k := Nat.log 2 (i.1 + 1)
    have hk_le : k ≤ m := Nat.log_mono_right (by omega : i.1 + 1 ≤ S.card)
    refine ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · have hk_def : k = Nat.log 2 (i.1 + 1) := rfl
      dsimp only; rw [hk_def]; have := Nat.pow_log_le_self 2 (by omega : i.1 + 1 ≠ 0); omega
    · have hk_def : k = Nat.log 2 (i.1 + 1) := rfl
      dsimp only; rw [hk_def]; have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (i.1 + 1); omega
  -- Sum of `x(π i)^2` over `Fin S.card` equals `l2NormSq x = 1`.
  have hsum_pi_sq : ∑ i : Fin S.card, (x (π i).1) ^ 2 = 1 := by
    have h1 : ∑ i : Fin S.card, (x (π i).1) ^ 2 = ∑ v ∈ S, (x v) ^ 2 := by
      rw [← Finset.sum_attach S (fun v => (x v) ^ 2)]
      exact Fintype.sum_equiv π (fun i => (x (π i).1) ^ 2) (fun v => (x v.1) ^ 2) (fun _ => rfl)
    rw [h1, ← hx_norm, l2NormSq]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro v _ hvS
    have h0 : x v = 0 := by
      by_contra hne
      exact hvS (hx_supp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    simp [h0]
  -- Prove `l2NormSq u ≤ 3`.
  have hu_norm : l2NormSq u ≤ 3 := by
    have hu_sq : ∀ j : Fin (m + 1), (u j) ^ 2 = (2 ^ j.1 : ℝ) * (x (π (lead j)).1) ^ 2 := fun j => by
      simp only [u, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 ^ j.1 : ℝ))]
    have hu0 : (u ⟨0, Nat.zero_lt_succ m⟩) ^ 2 ≤ 1 := by
      rw [hu_sq]; simp only [pow_zero, one_mul]
      rw [← hsum_pi_sq]
      exact Finset.single_le_sum (f := fun i : Fin S.card => (x (π i).1) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ (lead ⟨0, Nat.zero_lt_succ m⟩))
    have huprev : ∀ j : Fin (m + 1), 1 ≤ j.1 →
        (u j) ^ 2 ≤ 2 * ∑ i ∈ idxSet ⟨j.1 - 1, by omega⟩, (x (π i).1) ^ 2 := by
      intro j hj
      rw [hu_sq]
      have hle_each : ∀ i ∈ idxSet ⟨j.1 - 1, by omega⟩,
          (x (π (lead j)).1) ^ 2 ≤ (x (π i).1) ^ 2 := by
        intro i hi
        have him : i.1 < 2 ^ (j.1 - 1 + 1) - 1 := (Finset.mem_filter.mp hi).2.2
        have hile : i ≤ lead j := by
          change i.1 ≤ 2 ^ j.1 - 1
          have : j.1 - 1 + 1 = j.1 := by omega
          rw [this] at him; omega
        have hxle := hπ_anti i (lead j) hile
        exact pow_le_pow_left₀ (hx_nn _) hxle 2
      have hsum_ge : ((idxSet ⟨j.1 - 1, by omega⟩).card : ℝ) * (x (π (lead j)).1) ^ 2 ≤
          ∑ i ∈ idxSet ⟨j.1 - 1, by omega⟩, (x (π i).1) ^ 2 := by
        calc ((idxSet ⟨j.1 - 1, by omega⟩).card : ℝ) * (x (π (lead j)).1) ^ 2
            = ∑ _i ∈ idxSet ⟨j.1 - 1, by omega⟩, (x (π (lead j)).1) ^ 2 := by simp
          _ ≤ ∑ i ∈ idxSet ⟨j.1 - 1, by omega⟩, (x (π i).1) ^ 2 := Finset.sum_le_sum hle_each
      rw [hidx_full j hj] at hsum_ge
      have hpow2 : (2 ^ j.1 : ℝ) = 2 * ((2 ^ (j.1 - 1) : ℕ) : ℝ) := by
        push_cast
        conv_lhs => rw [show j.1 = (j.1 - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow2]; linarith
    have hsplit_u : l2NormSq u = (u ⟨0, Nat.zero_lt_succ m⟩) ^ 2 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ j.1), (u j) ^ 2 := by
      unfold l2NormSq
      have h0mem : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      constructor
      · intro hne; have := Fin.val_ne_of_ne hne; dsimp only at this; omega
      · intro h1 h0; subst h0; dsimp only at h1; omega
    have hsum_prev : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ j.1),
        ∑ i ∈ idxSet ⟨j.1 - 1, by omega⟩, (x (π i).1) ^ 2 ≤ 1 := by
      have hinj : Set.InjOn (fun j : Fin (m + 1) => (⟨j.1 - 1, by omega⟩ : Fin (m + 1)))
          (Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ j.1) : Set (Fin (m + 1))) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : 1 ≤ j₁.1 := (Finset.mem_filter.mp hj₁).2
        have h2 : 1 ≤ j₂.1 := (Finset.mem_filter.mp hj₂).2
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Fin.ext (by omega)
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ j.1),
              ∑ i ∈ idxSet ⟨j.1 - 1, by omega⟩, (x (π i).1) ^ 2
          = ∑ k ∈ (Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ j.1)).image
                (fun j : Fin (m + 1) => (⟨j.1 - 1, by omega⟩ : Fin (m + 1))),
              ∑ i ∈ idxSet k, (x (π i).1) ^ 2 :=
            (Finset.sum_image (f := fun k => ∑ i ∈ idxSet k, (x (π i).1) ^ 2) hinj).symm
        _ ≤ ∑ k : Fin (m + 1), ∑ i ∈ idxSet k, (x (π i).1) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = ∑ i ∈ Finset.univ.biUnion idxSet, (x (π i).1) ^ 2 :=
            (Finset.sum_biUnion fun a _ b _ hab => hidx_disj hab).symm
        _ = 1 := by rw [hidx_cover]; exact hsum_pi_sq
    have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ j.1), (u j) ^ 2 ≤ 2 := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ j.1), (u j) ^ 2
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ j.1),
              2 * ∑ i ∈ idxSet ⟨j.1 - 1, by omega⟩, (x (π i).1) ^ 2 :=
            Finset.sum_le_sum fun j hj => huprev j (Finset.mem_filter.mp hj).2
        _ = 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 1 ≤ j.1),
              ∑ i ∈ idxSet ⟨j.1 - 1, by omega⟩, (x (π i).1) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * 1 := by linarith
        _ = 2 := by ring
    linarith
  refine ⟨B, u, ?_, ?_, ?_, hu_norm, ?_⟩
  · intro j x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (π i).1.2
  · intro j
    exact (Finset.card_image_le).trans (hidx_card_le j)
  · intro j
    exact mul_nonneg (Real.sqrt_nonneg _) (hx_nn _)
  · intro W hW
    -- Express `quadForm (voSubAdj V') x` over `Fin S.card × Fin S.card`, then split by `idxSet`.
    have hqf_S : quadForm (voSubAdj V') x =
        ∑ i₁ : Fin S.card, ∑ i₂ : Fin S.card,
          x (π i₁).1 * (voSubAdj V' (π i₁).1 (π i₂).1) * x (π i₂).1 := by
      have h1 : quadForm (voSubAdj V') x =
          ∑ v₁ ∈ S, ∑ v₂ ∈ S, x v₁ * voSubAdj V' v₁ v₂ * x v₂ := by
        unfold quadForm
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          intro v₂ _ hv₂
          have h0 : x v₂ = 0 := by
            by_contra hne; exact hv₂ (hx_supp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
          simp [h0]
        · intro v₁ _ hv₁
          have h0 : x v₁ = 0 := by
            by_contra hne; exact hv₁ (hx_supp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
          simp [h0]
      rw [h1, ← Finset.sum_attach S]
      refine (Fintype.sum_equiv π _ _ ?_).symm
      intro i₁
      rw [← Finset.sum_attach S]
      exact Fintype.sum_equiv π
        (fun i₂ => x (π i₁).1 * voSubAdj V' (π i₁).1 (π i₂).1 * x (π i₂).1)
        (fun v₂ => x (π i₁).1 * voSubAdj V' (π i₁).1 v₂.1 * x v₂.1)
        (fun _ => rfl)
    rw [hqf_S]
    have hbi : ∀ g : Fin S.card → ℝ, ∑ i : Fin S.card, g i = ∑ a : Fin (m + 1), ∑ i ∈ idxSet a, g i := by
      intro g
      rw [← hidx_cover, Finset.sum_biUnion fun a _ b _ hab => hidx_disj hab]
    rw [hbi]
    simp_rw [hbi]
    -- Swap the middle two sums (`i₁ ∈ idxSet a` and `b : Fin (m + 1)`).
    have hswap : ∀ a : Fin (m + 1),
        ∑ i₁ ∈ idxSet a, ∑ b : Fin (m + 1), ∑ i₂ ∈ idxSet b,
          x (π i₁).1 * voSubAdj V' (π i₁).1 (π i₂).1 * x (π i₂).1 =
        ∑ b : Fin (m + 1), ∑ i₁ ∈ idxSet a, ∑ i₂ ∈ idxSet b,
          x (π i₁).1 * voSubAdj V' (π i₁).1 (π i₂).1 * x (π i₂).1 := fun _ => Finset.sum_comm
    simp_rw [hswap]
    unfold quadForm
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hsq_a : 0 < Real.sqrt (2 ^ a.1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq_b : 0 < Real.sqrt (2 ^ b.1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hblock : ∑ i₁ ∈ idxSet a, ∑ i₂ ∈ idxSet b,
        x (π i₁).1 * voSubAdj V' (π i₁).1 (π i₂).1 * x (π i₂).1 ≤
        (u a / Real.sqrt (2 ^ a.1 : ℝ)) * (u b / Real.sqrt (2 ^ b.1 : ℝ)) *
          (E_ordered (B a) (B b) : ℝ) := by
      have hua : u a / Real.sqrt (2 ^ a.1 : ℝ) = x (π (lead a)).1 := by
        simp only [u]; field_simp [ne_of_gt hsq_a]
      have hub : u b / Real.sqrt (2 ^ b.1 : ℝ) = x (π (lead b)).1 := by
        simp only [u]; field_simp [ne_of_gt hsq_b]
      rw [hua, hub]
      -- Bound each term by `x(π(lead a)) * x(π(lead b)) * 1_{voAdj}`.
      have hterm : ∑ i₁ ∈ idxSet a, ∑ i₂ ∈ idxSet b,
          x (π i₁).1 * voSubAdj V' (π i₁).1 (π i₂).1 * x (π i₂).1 ≤
          ∑ i₁ ∈ idxSet a, ∑ i₂ ∈ idxSet b,
            (x (π (lead a)).1 * x (π (lead b)).1) * (if voAdj (π i₁).1.1 (π i₂).1.1 then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i₁ hi₁ => Finset.sum_le_sum fun i₂ hi₂ => ?_
        have h1 : x (π i₁).1 ≤ x (π (lead a)).1 :=
          hπ_anti (lead a) i₁ (Finset.mem_filter.mp hi₁).2.1
        have h2 : x (π i₂).1 ≤ x (π (lead b)).1 :=
          hπ_anti (lead b) i₂ (Finset.mem_filter.mp hi₂).2.1
        simp only [voSubAdj, voAdjMat, Matrix.submatrix_apply, Matrix.of_apply]
        split_ifs
        · nlinarith [hx_nn (π i₁).1, hx_nn (π i₂).1]
        · simp
      refine hterm.trans ?_
      simp_rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx_nn _) (hx_nn _))
      -- Count pairs `(i₁, i₂) ∈ idxSet a ×ˢ idxSet b` with `voAdj` ≤ `E_ordered (B a) (B b)`.
      have hcnt : ∑ i₁ ∈ idxSet a, ∑ i₂ ∈ idxSet b, (if voAdj (π i₁).1.1 (π i₂).1.1 then (1 : ℝ) else 0) =
          (((idxSet a ×ˢ idxSet b).filter (fun p => voAdj (π p.1).1.1 (π p.2).1.1)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by split_ifs <;> simp
      rw [hcnt]
      have hnat : ((idxSet a ×ˢ idxSet b).filter (fun p => voAdj (π p.1).1.1 (π p.2).1.1)).card ≤
          E_ordered (B a) (B b) := by
        unfold E_ordered
        refine Finset.card_le_card_of_injOn (fun p => ((π p.1).1.1, (π p.2).1.1)) ?_ ?_
        · intro p hp
          have h := Finset.mem_filter.mp hp
          have hm := Finset.mem_product.mp h.1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hm.1, Finset.mem_image_of_mem _ hm.2⟩, h.2⟩
        · intro p₁ _ p₂ _ heq
          simp only [Prod.mk.injEq] at heq
          have h1 : p₁.1 = p₂.1 := π.injective (Subtype.ext (Subtype.ext heq.1))
          have h2 : p₁.2 = p₂.2 := π.injective (Subtype.ext (Subtype.ext heq.2))
          exact Prod.ext h1 h2
      exact_mod_cast hnat
    refine hblock.trans ?_
    have hmul : (u a / Real.sqrt (2 ^ a.1 : ℝ)) * (u b / Real.sqrt (2 ^ b.1 : ℝ)) *
        (E_ordered (B a) (B b) : ℝ) =
        u a * ((E_ordered (B a) (B b) : ℝ) / Real.sqrt ((2 ^ a.1 : ℝ) * (2 ^ b.1 : ℝ))) * u b := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 ^ a.1 : ℝ))]
      ring
    rw [hmul]
    have hWa := hW a b
    have hua_nn : 0 ≤ u a := mul_nonneg (Real.sqrt_nonneg _) (hx_nn _)
    have hub_nn : 0 ≤ u b := mul_nonneg (Real.sqrt_nonneg _) (hx_nn _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWa hua_nn) hub_nn

end MatrixNormsAndDyadicReduction

section DyadicSummationHelpers

/-- Geometric series upper bound: for `0 ≤ q < 1`, `∑ r ∈ range n, q^r ≤ 1 / (1 - q)`. -/
lemma sum_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ r ∈ Finset.range n, q ^ r ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q]
  have hmul : (∑ r ∈ Finset.range n, q ^ r) * (1 - q) = 1 - q ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [hmul]
  have : 0 ≤ q ^ n := pow_nonneg hq0 n
  linarith

/-- Weighted geometric series upper bound: for `0 ≤ q < 1`,
`∑ r ∈ range n, (r + 1) * q^r ≤ 1 / (1 - q)^2`. -/
lemma sum_r_plus_one_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ r ∈ Finset.range n, ((r : ℝ) + 1) * q ^ r ≤ 1 / (1 - q) ^ 2 := by
  have h1q : 0 < 1 - q := by linarith
  have hstep : (∑ r ∈ Finset.range n, ((r : ℝ) + 1) * q ^ r) * (1 - q) =
      (∑ r ∈ Finset.range n, q ^ r) - (n : ℝ) * q ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Finset.sum_range_succ, pow_succ]
      push_cast; ring
  have hle1 : (∑ r ∈ Finset.range n, ((r : ℝ) + 1) * q ^ r) * (1 - q) ≤ 1 / (1 - q) := by
    rw [hstep]
    have hnn : 0 ≤ (n : ℝ) * q ^ n := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)
    linarith [sum_geom_le hq0 hq1 n]
  rw [le_div_iff₀ (pow_pos h1q 2)]
  have h1 := (le_div_iff₀ h1q).mp hle1
  linarith [show (∑ r ∈ Finset.range n, ((r : ℝ) + 1) * q ^ r) * (1 - q) ^ 2 =
    ((∑ r ∈ Finset.range n, ((r : ℝ) + 1) * q ^ r) * (1 - q)) * (1 - q) by ring]

/-- Elementary bound: `∑ j : Fin (m + 1), ((2 : ℝ) ^ j.1) ^ γ ≤ (1 / (1 - 2^(-γ))) * ((2 : ℝ) ^ m) ^ γ`
for `γ > 0`. -/
lemma sum_dyadic_rpow_le (m : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∑ j : Fin (m + 1), ((2 : ℝ) ^ j.1) ^ γ ≤
      (1 / (1 - (2 : ℝ) ^ (-γ))) * ((2 : ℝ) ^ m) ^ γ := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-γ) := by positivity
  have hq1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hrew : ∑ j : Fin (m + 1), ((2 : ℝ) ^ j.1) ^ γ =
      ((2 : ℝ) ^ m) ^ γ * ∑ r ∈ Finset.range (m + 1), ((2 : ℝ) ^ (-γ)) ^ r := by
    rw [Finset.mul_sum]
    have h1 : ∑ j : Fin (m + 1), ((2 : ℝ) ^ j.1) ^ γ =
        ∑ r ∈ Finset.range (m + 1), ((2 : ℝ) ^ (m - r)) ^ γ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ((2 : ℝ) ^ j) ^ γ) (m + 1)]
      rw [← Finset.sum_range_reflect (fun j => ((2 : ℝ) ^ j) ^ γ) (m + 1)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have : m + 1 - 1 - r = m - r := by omega
      rw [this]
    rw [h1]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Real.rpow_natCast (2 : ℝ) (m - r), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Nat.cast_sub hrm]; ring
  rw [hrew, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_geom_le hq0 hq1 (m + 1)) (by positivity)

/-- Elementary numerical bound: `1 / (1 - 2^(-1/3))^2 ≤ 24`. -/
lemma inv_one_sub_two_neg_third_sq_le :
    1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 ≤ 24 := by
  have hpow : (2 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 795 / 1000 := by
    have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 3) = ((1 / 2 : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num), ← one_div (2 : ℝ)]
    rw [h1]
    have h3 : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ (795 / 1000 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnn1 : 0 ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hnn2 : 0 ≤ (795 / 1000 : ℝ) := by norm_num
    by_contra hgt; push Not at hgt
    have : (795 / 1000 : ℝ) ^ 3 < ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
      pow_lt_pow_left₀ hgt hnn2 (by norm_num)
    linarith
  have h1m : (205 / 1000 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(1 : ℝ) / 3) := by linarith
  have hsq : (205 / 1000 : ℝ) ^ 2 ≤ (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1m 2
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Schur row-sum bound for `√(min(2^i, 2^j) / max(2^i, 2^j))`: every row sum is `≤ 6`. -/
lemma schur_half_power (m : ℕ) (i : Fin (m + 1)) :
    ∑ j : Fin (m + 1), Real.sqrt (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) /
      max ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)) ≤ 6 := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
  have hq1 : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hinv_le : 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) ≤ 7 / 2 := by
    have h2 : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 71 / 100 := by
      have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 2) = (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
          ← Real.inv_rpow (by norm_num), one_div]
      rw [h1]
      have hsq : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤ (71 / 100 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) by positivity]
    rw [div_le_iff₀ (by linarith)]; linarith
  -- Split into `j.1 ≤ i.1` and `i.1 < j.1`.
  have hsplit : ∑ j : Fin (m + 1), Real.sqrt (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) /
        max ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 ≤ i.1),
        Real.sqrt (((2 : ℝ) ^ j.1) / ((2 : ℝ) ^ i.1))) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 ≤ i.1),
        Real.sqrt (((2 : ℝ) ^ i.1) / ((2 : ℝ) ^ j.1))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m + 1) => j.1 ≤ i.1)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hle : (2 : ℝ) ^ j.1 ≤ (2 : ℝ) ^ i.1 :=
        pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hj).2
      rw [min_eq_right hle, max_eq_left hle]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : i.1 < j.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hle : (2 : ℝ) ^ i.1 ≤ (2 : ℝ) ^ j.1 :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt hlt)
      rw [min_eq_left hle, max_eq_right hle]
  rw [hsplit]
  have hterm_pow : ∀ a b : ℕ, a ≤ b →
      Real.sqrt (((2 : ℝ) ^ a) / ((2 : ℝ) ^ b)) = ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (b - a) := by
    intro a b hab
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_natCast (2 : ℝ) b,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 2)) (b - a),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; rw [Nat.cast_sub hab]; ring
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 ≤ i.1),
      Real.sqrt (((2 : ℝ) ^ j.1) / ((2 : ℝ) ^ i.1)) ≤ 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) := by
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 ≤ i.1),
            Real.sqrt (((2 : ℝ) ^ j.1) / ((2 : ℝ) ^ i.1))
        = ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 ≤ i.1),
            ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (i.1 - j.1) :=
          Finset.sum_congr rfl fun j hj => hterm_pow j.1 i.1 (Finset.mem_filter.mp hj).2
      _ = ∑ r ∈ (Finset.univ.filter (fun j : Fin (m + 1) => j.1 ≤ i.1)).image (fun j => i.1 - j.1),
            ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ r := by
          refine (Finset.sum_image ?_).symm
          intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          dsimp only at heq
          exact Fin.ext (by omega)
      _ ≤ ∑ r ∈ Finset.range (i.1 + 1), ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr => by
              rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
              exact Finset.mem_range.mpr (by omega))
            (fun _ _ _ => pow_nonneg hq0 _)
      _ ≤ 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) := sum_geom_le hq0 hq1 (i.1 + 1)
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 ≤ i.1),
      Real.sqrt (((2 : ℝ) ^ i.1) / ((2 : ℝ) ^ j.1)) ≤
      (2 : ℝ) ^ (-(1 : ℝ) / 2) * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))) := by
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 ≤ i.1),
            Real.sqrt (((2 : ℝ) ^ i.1) / ((2 : ℝ) ^ j.1))
        = ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 ≤ i.1),
            ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (j.1 - i.1) :=
          Finset.sum_congr rfl fun j hj =>
            hterm_pow i.1 j.1 (le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2))
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 ≤ i.1),
            (2 : ℝ) ^ (-(1 : ℝ) / 2) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (j.1 - i.1 - 1) :=
          Finset.sum_congr rfl fun j hj => by
            have hlt : i.1 < j.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
            have hsub : j.1 - i.1 = (j.1 - i.1 - 1) + 1 := by omega
            conv_lhs => rw [hsub]
            rw [pow_succ, mul_comm]
      _ = (2 : ℝ) ^ (-(1 : ℝ) / 2) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 ≤ i.1),
              ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (j.1 - i.1 - 1) := (Finset.mul_sum _ _ _).symm
      _ = (2 : ℝ) ^ (-(1 : ℝ) / 2) *
            ∑ r ∈ (Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 ≤ i.1)).image
                (fun j => j.1 - i.1 - 1),
              ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ r := by
          congr 1; refine (Finset.sum_image ?_).symm
          intro j₁ hj₁ j₂ hj₂ heq
          have h1 : i.1 < j₁.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hj₁).2
          have h2 : i.1 < j₂.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hj₂).2
          dsimp only at heq
          exact Fin.ext (by omega)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) * ∑ r ∈ Finset.range (m + 1), ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ r :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun r hr => by
                rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
                exact Finset.mem_range.mpr (by omega))
              (fun _ _ _ => pow_nonneg hq0 _))
            hq0
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (sum_geom_le hq0 hq1 (m + 1)) hq0
  -- `(1 + q) / (1 - q) = 2 / (1 - q) - 1 ≤ 2 * (7/2) - 1 = 6`!
  have hcomb : 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) +
      (2 : ℝ) ^ (-(1 : ℝ) / 2) * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))) =
      2 * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))) - 1 := by
    have hne : 1 - (2 : ℝ) ^ (-(1 : ℝ) / 2) ≠ 0 := by linarith
    calc 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) +
          (2 : ℝ) ^ (-(1 : ℝ) / 2) * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)))
        = (1 + (2 : ℝ) ^ (-(1 : ℝ) / 2)) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
      _ = 2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2)) - 1 := by
          rw [eq_sub_iff_add_eq, div_add_one hne]; ring
      _ = 2 * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 2))) - 1 := by ring
  linarith

/-- For `n ≥ 1`, `1 ≤ Real.logb 2 (2 * n)` and `(Nat.log 2 n : ℝ) + 1 ≤ Real.logb 2 (2 * n)`. -/
lemma nat_log_add_one_le_logb {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n : ℝ) + 1) ≤ Real.logb 2 (2 * (n : ℝ)) := by
  have h2pow : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 2 * (n : ℝ) := by
    have hnat : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hcast : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    rw [pow_succ, mul_comm]; push_cast at hcast; linarith
  have h1 : Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 n + 1)) ≤ Real.logb 2 (2 * (n : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h2pow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  push_cast at h1; exact h1

lemma one_le_logb_two_mul {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.logb 2 (2 * x) := by
  have h1 : Real.logb 2 2 ≤ Real.logb 2 (2 * x) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  rwa [Real.logb_self_eq_one (by norm_num)] at h1

end DyadicSummationHelpers

section Branch1SpectralBound

variable {p : ℕ}

private lemma card_affine_line_image_inter_VPrimeT_le [Fact p.Prime]
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (u₀ d : F4 p) (hd : d ≠ 0) :
    (Finset.univ.image (fun t : ZMod p => u₀ + t • d) ∩ VPrimeT N T).card ≤ 3 * T.card := by
  have hsub : Finset.univ.image (fun t : ZMod p => u₀ + t • d) ∩ VPrimeT N T ⊆
      (Finset.univ.filter (fun t : ZMod p => u₀ + t • d ∈ VPrimeT N T)).image (fun t => u₀ + t • d) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨himg, hV⟩
    rcases Finset.mem_image.mp himg with ⟨t, _, rfl⟩
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_affine_line_inter_VPrimeT_le N T u₀ d hd))

/-- Dyadic summation of `r_P(U)^2` over `r_P(U) ≥ 3` via `ZahlThm18`:
`∑_{r_P(U) ≥ 3} r_P(U)^2 ≤ 16 C_Z √L s^{3/2}` for `U ⊆ V'_T` with `1 ≤ |U| ≤ p^2`. -/
lemma sum_rP_sq_zahl [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (hz18 : ZahlThm18 p)
    (U : Finset (F4 p)) (hU_sub : U ⊆ VPrimeT N T) (hU_p2 : U.card ≤ p ^ 2) :
    ∑ P ∈ Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card),
        ((P ∩ U).card : ℝ) ^ 2 ≤
      32 * hz18.C_Z * Real.sqrt (T.card : ℝ) * (U.card : ℝ) ^ ((3 : ℝ) / 2) := by
  set s := U.card
  set L := T.card
  have hL_pos : 1 ≤ L := Finset.Nonempty.card_pos hT
  have hCZ_nn : 0 ≤ hz18.C_Z := le_of_lt hz18.hCZ_pos
  by_cases hs0 : s = 0
  · have hempty : Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card) = ∅ := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, hle⟩
      have : (P ∩ U).card ≤ s := Finset.card_le_card Finset.inter_subset_right
      omega
    rw [hempty, Finset.sum_empty]; positivity
  -- Partition `{P : IsPencil P ∧ 3 ≤ r_P(U)}` into dyadic buckets `3 * 2^j ≤ r_P(U) < 3 * 2^(j+1)`.
  let J := Nat.log 2 L + 1
  let Bucket : ℕ → Finset (Finset (F4 p)) := fun j =>
    Finset.univ.filter (fun P : Finset (F4 p) =>
      IsPencil P ∧ 3 * 2 ^ j ≤ (P ∩ U).card ∧ (P ∩ U).card < 3 * 2 ^ (j + 1))
  have hcover : Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card) ⊆
      (Finset.range J).biUnion Bucket := by
    intro P hP
    rcases (Finset.mem_filter.mp hP).2 with ⟨hPen, hge3⟩
    have hle3L : (P ∩ U).card ≤ 3 * L := by
      rcases hPen with ⟨u₀, d, hd0, _, rfl⟩
      calc (Finset.univ.image (fun t : ZMod p => u₀ + t • d) ∩ U).card
          ≤ (Finset.univ.image (fun t : ZMod p => u₀ + t • d) ∩ VPrimeT N T).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left hU_sub)
        _ ≤ 3 * L := card_affine_line_image_inter_VPrimeT_le N T u₀ d hd0
    let j := Nat.log 2 ((P ∩ U).card / 3)
    have hq_pos : 1 ≤ (P ∩ U).card / 3 := by omega
    have hj_lt : j < J := by
      have h1 : j ≤ Nat.log 2 L := Nat.log_mono_right (by omega)
      omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPen, ?_, ?_⟩⟩
    · have hj_def : j = Nat.log 2 ((P ∩ U).card / 3) := rfl
      rw [hj_def]; have := Nat.pow_log_le_self 2 (by omega : (P ∩ U).card / 3 ≠ 0); omega
    · have hj_def : j = Nat.log 2 ((P ∩ U).card / 3) := rfl
      rw [hj_def]; have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) ((P ∩ U).card / 3); omega
  have hsum_le : ∑ P ∈ Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card),
        ((P ∩ U).card : ℝ) ^ 2 ≤
      ∑ j ∈ Finset.range J, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 := by
    calc _ ≤ ∑ P ∈ (Finset.range J).biUnion Bucket, ((P ∩ U).card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => sq_nonneg _
      _ ≤ ∑ j ∈ Finset.range J, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 :=
            sum_biUnion_le_sum_nonneg _ _ _ fun _ => sq_nonneg _
  -- Bound each bucket `j` by `(6 * 2^j)^2 * C_Z * (s / (3 * 2^j))^(3/2) = 12 / √3 * C_Z * s^(3/2) * (2^j)^(1/2)`.
  have hbucket : ∀ j ∈ Finset.range J,
      ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 ≤
        7 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := by
    intro j _
    let h := 3 * 2 ^ j
    have hh3 : 3 ≤ h := by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega); omega
    have hB_sub : Bucket j ⊆ Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ h ≤ (P ∩ U).card) := by
      intro P hP; have hm := (Finset.mem_filter.mp hP).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, hm.2.1⟩
    have hcard_le : ((Bucket j).card : ℝ) ≤ hz18.C_Z * ((s : ℝ) / (h : ℝ)) ^ ((3 : ℝ) / 2) := by
      have h1 : ((Bucket j).card : ℝ) ≤
          ((Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ h ≤ (P ∩ U).card)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hB_sub
      exact h1.trans (hz18.rich_pencils_le U h hU_p2 hh3)
    have hterm : ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 ≤
        ((Bucket j).card : ℝ) * (2 * (h : ℝ)) ^ 2 := by
      calc ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2
          ≤ ∑ _P ∈ Bucket j, (2 * (h : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun P hP => ?_
            have hlt : (P ∩ U).card < 3 * 2 ^ (j + 1) := (Finset.mem_filter.mp hP).2.2.2
            have hle : ((P ∩ U).card : ℝ) ≤ 2 * (h : ℝ) := by
              have : (P ∩ U).card ≤ 2 * h := by simp only [h, pow_succ]; omega
              exact_mod_cast this
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
        _ = ((Bucket j).card : ℝ) * (2 * (h : ℝ)) ^ 2 := by simp
    refine hterm.trans ?_
    have hmul := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg (2 * (h : ℝ)))
    refine hmul.trans ?_
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hdiv : ((s : ℝ) / (h : ℝ)) ^ ((3 : ℝ) / 2) * (2 * (h : ℝ)) ^ 2 =
        4 * (s : ℝ) ^ ((3 : ℝ) / 2) * (h : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.div_rpow (Nat.cast_nonneg _) (le_of_lt hh_pos)]
      have hh2 : (h : ℝ) ^ (2 : ℕ) = (h : ℝ) ^ ((3 : ℝ) / 2) * (h : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hh_pos, ← Real.rpow_natCast]; norm_num
      have hne : (h : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hh_pos _)
      calc (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ ((3 : ℝ) / 2) * (2 * (h : ℝ)) ^ 2
          = 4 * (s : ℝ) ^ ((3 : ℝ) / 2) * ((h : ℝ) ^ (2 : ℕ) / (h : ℝ) ^ ((3 : ℝ) / 2)) := by ring
        _ = 4 * (s : ℝ) ^ ((3 : ℝ) / 2) * (h : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [hh2, mul_div_cancel_left₀ _ hne]
    have hh_r : (h : ℝ) ^ ((1 : ℝ) / 2) = (3 : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := by
      have : (h : ℝ) = 3 * (2 : ℝ) ^ j := by simp only [h]; push_cast; ring
      rw [this, Real.mul_rpow (by norm_num) (by positivity)]
    have h3_le : 4 * (3 : ℝ) ^ ((1 : ℝ) / 2) ≤ 7 := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 3 ≤ 7 / 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    calc hz18.C_Z * ((s : ℝ) / (h : ℝ)) ^ ((3 : ℝ) / 2) * (2 * (h : ℝ)) ^ 2
        = hz18.C_Z * (((s : ℝ) / (h : ℝ)) ^ ((3 : ℝ) / 2) * (2 * (h : ℝ)) ^ 2) := by ring
      _ = hz18.C_Z * (4 * (3 : ℝ) ^ ((1 : ℝ) / 2)) * (s : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := by
          rw [hdiv, hh_r]; ring
      _ ≤ hz18.C_Z * 7 * (s : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := by
          have hnn : 0 ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := by positivity
          have h1 : hz18.C_Z * (4 * (3 : ℝ) ^ ((1 : ℝ) / 2)) ≤ hz18.C_Z * 7 :=
            mul_le_mul_of_nonneg_left h3_le hCZ_nn
          rw [mul_assoc (hz18.C_Z * (4 * (3 : ℝ) ^ ((1 : ℝ) / 2))), mul_assoc (hz18.C_Z * 7)]
          exact mul_le_mul_of_nonneg_right h1 hnn
      _ = 7 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := by ring
  -- Sum over `j < J = Nat.log 2 L + 1`.
  have hgeom : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) ≤ 4 * Real.sqrt (L : ℝ) := by
    have h1 := sum_dyadic_rpow_le (Nat.log 2 L) (γ := (1 : ℝ) / 2) (by norm_num)
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))] at h1
    have hpowL : ((2 : ℝ) ^ Nat.log 2 L) ^ ((1 : ℝ) / 2) ≤ Real.sqrt (L : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      have hnat : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast hnat
    have hinv : 1 / (1 - (2 : ℝ) ^ (-((1 : ℝ) / 2))) ≤ 4 := by
      have h2 : (2 : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 3 / 4 := by
        have h1' : (2 : ℝ) ^ (-((1 : ℝ) / 2)) = (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← one_div (2 : ℝ)]
        rw [h1']
        have hsq : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤ (3 / 4 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) by positivity]
      rw [div_le_iff₀ (by linarith)]; linarith
    have hq1 : (2 : ℝ) ^ (-((1 : ℝ) / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have h2 : (1 / (1 - (2 : ℝ) ^ (-((1 : ℝ) / 2)))) * ((2 : ℝ) ^ Nat.log 2 L) ^ ((1 : ℝ) / 2) ≤
        4 * Real.sqrt (L : ℝ) :=
      mul_le_mul hinv hpowL (by positivity) (by norm_num)
    exact h1.trans h2
  calc ∑ P ∈ Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card),
          ((P ∩ U).card : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.range J, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 := hsum_le
    _ ≤ ∑ j ∈ Finset.range J, 7 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) :=
        Finset.sum_le_sum hbucket
    _ = (7 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2)) * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (7 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2)) * (4 * Real.sqrt (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 32 * hz18.C_Z * Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) := by
        have hnn : 0 ≤ hz18.C_Z * Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) := by positivity
        linarith

/-- Decomposition `E(X, Y) ≤ E_low(X, Y) + ∑_{r_P(X) ≥ 3, r_P(Y) ≥ 3} r_P(X) r_P(Y)`. -/
lemma E_ordered_le_E_low_add_ge3 [Fact p.Prime] (X Y : Finset (F4 p)) :
    (E_ordered X Y : ℝ) ≤ (E_low X Y : ℝ) +
      ∑ P ∈ Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ 3 ≤ (P ∩ X).card ∧ 3 ≤ (P ∩ Y).card),
        ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) := by
  let Hi := Finset.univ.filter (fun P : Finset (F4 p) =>
    IsPencil P ∧ 3 ≤ (P ∩ X).card ∧ 3 ≤ (P ∩ Y).card)
  have hsub : (X ×ˢ Y).filter (fun xy => voAdj xy.1 xy.2) ⊆
      ((X ×ˢ Y).filter (fun xy => voAdj xy.1 xy.2 ∧
        ∃ P : Finset (F4 p), IsPencil P ∧ xy.1 ∈ P ∧ xy.2 ∈ P ∧
          min (P ∩ X).card (P ∩ Y).card ≤ 2)) ∪
      Hi.biUnion (fun P => (P ∩ X) ×ˢ (P ∩ Y)) := by
    intro ⟨x, y⟩ hxy
    have h := Finset.mem_filter.mp hxy
    have hm := Finset.mem_product.mp h.1
    obtain ⟨P, ⟨hP, hxP, hyP⟩, _⟩ := exists_unique_pencil_of_adj h.2
    by_cases hmin : min (P ∩ X).card (P ∩ Y).card ≤ 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h.1, h.2, P, hP, hxP, hyP, hmin⟩)
    · push Not at hmin
      have hP_hi : P ∈ Hi := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hP, by omega, by omega⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨P, hP_hi, Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hxP, hm.1⟩, Finset.mem_inter.mpr ⟨hyP, hm.2⟩⟩⟩)
  have hnat : E_ordered X Y ≤ E_low X Y + ∑ P ∈ Hi, (P ∩ X).card * (P ∩ Y).card := by
    calc E_ordered X Y
        ≤ E_low X Y + (Hi.biUnion (fun P => (P ∩ X) ×ˢ (P ∩ Y))).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ E_low X Y + ∑ P ∈ Hi, ((P ∩ X) ×ˢ (P ∩ Y)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ = E_low X Y + ∑ P ∈ Hi, (P ∩ X).card * (P ∩ Y).card := by
          congr 1; refine Finset.sum_congr rfl fun P _ => Finset.card_product _ _
  have hcast : (E_ordered X Y : ℝ) ≤ (E_low X Y : ℝ) + ∑ P ∈ Hi, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) := by
    exact_mod_cast hnat
  exact hcast

/-- Branch 1 constant depending only on `C_Z, C_1`. -/
def branch1Const (C_Z C_1 : ℝ) : ℝ :=
  30 * (120 * C_Z + 24 * C_1 ^ 2 + 32 * C_Z + 20)

set_option maxHeartbeats 1200000 in
/-- Branch 1 spectral bound (`main.tex` §4.1):
For all `1 ≤ k ≤ p^2` and `S ⊆ V'_T` with `1 ≤ |S| ≤ k`,
`λ_max(A_S) ≤ branch1Const C_Z C_1 * (√(k log₂(2k)) + √(k L))`. -/
theorem branch1_spectral_bound [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (hz18 : ZahlThm18 p) (hz32 : ZahlLem32 p)
    {k : ℕ} (hk : 1 ≤ k) (hkp2 : k ≤ p ^ 2)
    (S : Finset (VPrimeT N T)) (hSne : S.Nonempty) (hSk : S.card ≤ k) :
    maxRayleigh (voSubAdj (VPrimeT N T)) S ≤
      branch1Const hz18.C_Z hz32.C_1 *
        (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (T.card : ℝ))) := by
  set L := T.card
  have hL_pos : 1 ≤ L := Finset.Nonempty.card_pos hT
  have hCZ := le_of_lt hz18.hCZ_pos
  have hC1 := hz32.hC1_ge
  let K_peel : ℝ := 120 * hz18.C_Z + 24 * hz32.C_1 ^ 2 + 18
  let K_sq : ℝ := 32 * hz18.C_Z
  let K_tot : ℝ := K_peel + K_sq + 1
  have hKp_ge : 1 ≤ K_peel := by simp only [K_peel]; nlinarith
  have hKsq_nn : 0 ≤ K_sq := by simp only [K_sq]; linarith
  have hKtot_pos : 0 < K_tot := by simp only [K_tot]; linarith
  -- Reduce `maxRayleigh` to nonnegative unit vectors `x` supported on `S`.
  refine csSup_le (nonempty_rayleighSet (voSubAdj (VPrimeT N T)) hSne) ?_
  rintro r ⟨x, hx_supp, hx_norm, rfl⟩
  let y : VPrimeT N T → ℝ := fun v => |x v|
  have hy_supp : vecSupport y ⊆ S := by rwa [vecSupport_abs]
  have hy_nn : ∀ v, 0 ≤ y v := fun v => abs_nonneg _
  have hy_norm : l2NormSq y = 1 := l2NormSq_abs x ▸ hx_norm
  have hxy : quadForm (voSubAdj (VPrimeT N T)) x ≤ quadForm (voSubAdj (VPrimeT N T)) y := by
    calc quadForm (voSubAdj (VPrimeT N T)) x
        ≤ |quadForm (voSubAdj (VPrimeT N T)) x| := le_abs_self _
      _ ≤ quadForm (absMatrix (voSubAdj (VPrimeT N T))) y := abs_quadForm_le_absMatrix _ x
      _ = quadForm (voSubAdj (VPrimeT N T)) y := by
          congr 1; ext u v; simp [absMatrix, voSubAdj, voAdjMat]; split_ifs <;> simp
  refine hxy.trans ?_
  -- Apply `dyadic_block_reduction`.
  let m := Nat.log 2 S.card
  obtain ⟨B, u, hB_sub, hB_card, hu_nn, hu_norm, hdyad⟩ :=
    dyadic_block_reduction (VPrimeT N T) S hSne hy_supp hy_nn hy_norm
  have h2m_le_k : 2 ^ m ≤ k := (Nat.pow_log_le_self 2 (Nat.ne_of_gt hSne.card_pos)).trans hSk
  have hm_le_logk : m ≤ Nat.log 2 k := Nat.log_mono_right hSk
  -- Define symmetric matrices `Wlog`, `Wsq`, `Wmin` on `Fin (m + 1)`.
  let Wlog : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    Real.sqrt ((2 : ℝ) ^ (max i.1 j.1))
  let Wsq : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    Real.sqrt (L : ℝ) * (((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1)) ^ ((1 : ℝ) / 4)
  let Wmin : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    min (Real.sqrt (((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1)))
        ((L : ℝ) * Real.sqrt (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) / max ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)))
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := K_tot • (Wlog + Wsq + Wmin)
  -- Verify entrywise domination `E(B i, B j) / √(2^i · 2^j) ≤ W i j`.
  have hdom : ∀ i j : Fin (m + 1),
      (E_ordered (B i) (B j) : ℝ) / Real.sqrt (((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1)) ≤ W i j := by
    intro i j
    set a := 2 ^ (min i.1 j.1)
    set b := 2 ^ (max i.1 j.1)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hab : a ≤ b := Nat.pow_le_pow_right (by omega) (min_le_max)
    have hbp2 : b ≤ p ^ 2 := by
      have : max i.1 j.1 ≤ m := max_le (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)
      exact (Nat.pow_le_pow_right (by omega) this).trans (h2m_le_k.trans hkp2)
    have hprod_eq : ((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1) = (a : ℝ) * (b : ℝ) := by
      rcases le_total i.1 j.1 with h | h <;>
        simp [a, b, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
    -- Bound `E_low (B i) (B j)` by both `K_peel * (b √a + L a)` and trivial `a * b`.
    have hElow_peel : (E_low (B i) (B j) : ℝ) ≤ K_peel * ((b : ℝ) * Real.sqrt (a : ℝ) + (L : ℝ) * (a : ℝ)) := by
      rcases le_total i.1 j.1 with hij | hji
      · have ha' : (B i).card ≤ a := by simpa [a, min_eq_left hij] using hB_card i
        have hb' : (B j).card ≤ b := by simpa [b, max_eq_right hij] using hB_card j
        exact asymmetric_conic_peeling hp4 N T hT hz18 hz32 (B i) (B j)
          (hB_sub i) (hB_sub j) ha' hb' hab hbp2
      · rw [E_low_symm]
        have ha' : (B j).card ≤ a := by simpa [a, min_eq_right hji] using hB_card j
        have hb' : (B i).card ≤ b := by simpa [b, max_eq_left hji] using hB_card i
        exact asymmetric_conic_peeling hp4 N T hT hz18 hz32 (B j) (B i)
          (hB_sub j) (hB_sub i) ha' hb' hab hbp2
    have hElow_triv : (E_low (B i) (B j) : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
      have h1 : E_low (B i) (B j) ≤ (B i).card * (B j).card := by
        calc E_low (B i) (B j) ≤ (B i ×ˢ B j).card := Finset.card_filter_le _ _
          _ = (B i).card * (B j).card := Finset.card_product _ _
      have h2 : ((B i).card : ℝ) * ((B j).card : ℝ) ≤ ((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1) :=
        mul_le_mul (by exact_mod_cast hB_card i) (by exact_mod_cast hB_card j)
          (Nat.cast_nonneg _) (by positivity)
      rw [hprod_eq] at h2
      exact (by exact_mod_cast h1 : (E_low (B i) (B j) : ℝ) ≤ _).trans h2
    have hElow_min : (E_low (B i) (B j) : ℝ) ≤
        K_peel * ((b : ℝ) * Real.sqrt (a : ℝ) + min ((a : ℝ) * (b : ℝ)) ((L : ℝ) * (a : ℝ))) := by
      rcases le_total ((a : ℝ) * (b : ℝ)) ((L : ℝ) * (a : ℝ)) with h | h
      · rw [min_eq_left h]
        have hnn : 0 ≤ (b : ℝ) * Real.sqrt (a : ℝ) := by positivity
        nlinarith
      · rw [min_eq_right h]; exact hElow_peel
    -- Bound `E_{≥3, ≥3}(B i, B j)` by Cauchy–Schwarz + `sum_rP_sq_zahl`.
    have hEge3 : ∑ P ∈ Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ 3 ≤ (P ∩ B i).card ∧ 3 ≤ (P ∩ B j).card),
          ((P ∩ B i).card : ℝ) * ((P ∩ B j).card : ℝ) ≤
        K_sq * Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4) := by
      let Hi := Finset.univ.filter (fun P : Finset (F4 p) =>
        IsPencil P ∧ 3 ≤ (P ∩ B i).card ∧ 3 ≤ (P ∩ B j).card)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Hi)
        (f := fun P => ((P ∩ B i).card : ℝ)) (g := fun P => ((P ∩ B j).card : ℝ))
      have hsub_i : Hi ⊆ Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ B i).card) := by
        intro P hP; have h := (Finset.mem_filter.mp hP).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
      have hsub_j : Hi ⊆ Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ B j).card) := by
        intro P hP; have h := (Finset.mem_filter.mp hP).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.2⟩
      have hBi_p2 : (B i).card ≤ p ^ 2 :=
        (hB_card i).trans ((Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp i.2)).trans (h2m_le_k.trans hkp2))
      have hBj_p2 : (B j).card ≤ p ^ 2 :=
        (hB_card j).trans ((Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp j.2)).trans (h2m_le_k.trans hkp2))
      have hsi : ∑ P ∈ Hi, ((P ∩ B i).card : ℝ) ^ 2 ≤
          K_sq * Real.sqrt (L : ℝ) * ((2 : ℝ) ^ i.1) ^ ((3 : ℝ) / 2) := by
        calc ∑ P ∈ Hi, ((P ∩ B i).card : ℝ) ^ 2
            ≤ ∑ P ∈ Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ B i).card),
                ((P ∩ B i).card : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_i fun _ _ _ => sq_nonneg _
          _ ≤ K_sq * Real.sqrt (L : ℝ) * ((B i).card : ℝ) ^ ((3 : ℝ) / 2) :=
              sum_rP_sq_zahl hp4 N T hT hz18 (B i) (hB_sub i) hBi_p2
          _ ≤ K_sq * Real.sqrt (L : ℝ) * ((2 : ℝ) ^ i.1) ^ ((3 : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hB_card i) (by norm_num)
      have hsj : ∑ P ∈ Hi, ((P ∩ B j).card : ℝ) ^ 2 ≤
          K_sq * Real.sqrt (L : ℝ) * ((2 : ℝ) ^ j.1) ^ ((3 : ℝ) / 2) := by
        calc ∑ P ∈ Hi, ((P ∩ B j).card : ℝ) ^ 2
            ≤ ∑ P ∈ Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ B j).card),
                ((P ∩ B j).card : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_j fun _ _ _ => sq_nonneg _
          _ ≤ K_sq * Real.sqrt (L : ℝ) * ((B j).card : ℝ) ^ ((3 : ℝ) / 2) :=
              sum_rP_sq_zahl hp4 N T hT hz18 (B j) (hB_sub j) hBj_p2
          _ ≤ K_sq * Real.sqrt (L : ℝ) * ((2 : ℝ) ^ j.1) ^ ((3 : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hB_card j) (by norm_num)
      have hprod_sq : (∑ P ∈ Hi, ((P ∩ B i).card : ℝ) * ((P ∩ B j).card : ℝ)) ^ 2 ≤
          (K_sq * Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4)) ^ 2 := by
        have hrhs : (K_sq * Real.sqrt (L : ℝ) * ((2 : ℝ) ^ i.1) ^ ((3 : ℝ) / 2)) *
            (K_sq * Real.sqrt (L : ℝ) * ((2 : ℝ) ^ j.1) ^ ((3 : ℝ) / 2)) =
            (K_sq * Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4)) ^ 2 := by
          have h1 : ((2 : ℝ) ^ i.1) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ j.1) ^ ((3 : ℝ) / 2) =
              (((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4)) ^ 2 := by
            rw [← Real.mul_rpow (by positivity) (by positivity), hprod_eq,
              ← Real.rpow_natCast (((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4)) 2,
              ← Real.rpow_mul (by positivity)]
            norm_num
          calc (K_sq * Real.sqrt (L : ℝ) * ((2 : ℝ) ^ i.1) ^ ((3 : ℝ) / 2)) *
                  (K_sq * Real.sqrt (L : ℝ) * ((2 : ℝ) ^ j.1) ^ ((3 : ℝ) / 2))
              = (K_sq * Real.sqrt (L : ℝ)) ^ 2 *
                  (((2 : ℝ) ^ i.1) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ j.1) ^ ((3 : ℝ) / 2)) := by ring
            _ = (K_sq * Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4)) ^ 2 := by
                rw [h1]; ring
        rw [← hrhs]
        exact hcs.trans (mul_le_mul hsi hsj (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hnn_L : 0 ≤ ∑ P ∈ Hi, ((P ∩ B i).card : ℝ) * ((P ∩ B j).card : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hnn_R : 0 ≤ K_sq * Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4) := by positivity
      nlinarith
    -- Combine `E_low` and `E_{≥3,≥3}` and divide by `√(ab)`.
    have hE_tot := (E_ordered_le_E_low_add_ge3 (B i) (B j)).trans (add_le_add hElow_min hEge3)
    have hsq_ab : 0 < Real.sqrt ((a : ℝ) * (b : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [hprod_eq, div_le_iff₀ hsq_ab]
    -- Simplify `W i j * √(ab)`.
    have hW_eval : W i j = K_tot * (Real.sqrt (b : ℝ) +
        Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((1 : ℝ) / 4) +
        min (Real.sqrt ((a : ℝ) * (b : ℝ))) ((L : ℝ) * Real.sqrt ((a : ℝ) / (b : ℝ)))) := by
      simp only [W, Wlog, Wsq, Wmin, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
      rw [hprod_eq]
      have hmin_eq : min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) = (a : ℝ) := by
        rcases le_total i.1 j.1 with h | h
        · rw [min_eq_left (pow_le_pow_right₀ (by norm_num) h)]; simp [a, min_eq_left h]
        · rw [min_eq_right (pow_le_pow_right₀ (by norm_num) h)]; simp [a, min_eq_right h]
      have hmax_eq : max ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) = (b : ℝ) := by
        rcases le_total i.1 j.1 with h | h
        · rw [max_eq_right (pow_le_pow_right₀ (by norm_num) h)]; simp [b, max_eq_right h]
        · rw [max_eq_left (pow_le_pow_right₀ (by norm_num) h)]; simp [b, max_eq_left h]
      have hb_eq : ((2 : ℝ) ^ (max i.1 j.1)) = (b : ℝ) := by simp [b]
      rw [hmin_eq, hmax_eq, hb_eq]
    rw [hW_eval]
    have ht1 : Real.sqrt (b : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)) = (b : ℝ) * Real.sqrt (a : ℝ) := by
      rw [Real.sqrt_mul (le_of_lt ha_pos)]
      calc Real.sqrt (b : ℝ) * (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
          = (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) * Real.sqrt (a : ℝ) := by ring
        _ = (b : ℝ) * Real.sqrt (a : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hb_pos)]
    have ht2 : ((a : ℝ) * (b : ℝ)) ^ ((1 : ℝ) / 4) * Real.sqrt ((a : ℝ) * (b : ℝ)) =
        ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
    have ht3 : min (Real.sqrt ((a : ℝ) * (b : ℝ))) ((L : ℝ) * Real.sqrt ((a : ℝ) / (b : ℝ))) *
        Real.sqrt ((a : ℝ) * (b : ℝ)) = min ((a : ℝ) * (b : ℝ)) ((L : ℝ) * (a : ℝ)) := by
      rw [min_mul_of_nonneg _ _ (le_of_lt hsq_ab), Real.mul_self_sqrt (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.sqrt_mul (by positivity), div_mul_eq_mul_div,
        show (a : ℝ) * ((a : ℝ) * (b : ℝ)) = ((a : ℝ) * (a : ℝ)) * (b : ℝ) by ring,
        mul_div_cancel_right₀ _ (ne_of_gt hb_pos), Real.sqrt_mul_self (le_of_lt ha_pos)]
    have hmul_rhs : K_tot * (Real.sqrt (b : ℝ) +
        Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((1 : ℝ) / 4) +
        min (Real.sqrt ((a : ℝ) * (b : ℝ))) ((L : ℝ) * Real.sqrt ((a : ℝ) / (b : ℝ)))) *
        Real.sqrt ((a : ℝ) * (b : ℝ)) =
        K_tot * ((b : ℝ) * Real.sqrt (a : ℝ) +
          Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4) +
          min ((a : ℝ) * (b : ℝ)) ((L : ℝ) * (a : ℝ))) := by
      calc _ = K_tot * (Real.sqrt (b : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)) +
            Real.sqrt (L : ℝ) * (((a : ℝ) * (b : ℝ)) ^ ((1 : ℝ) / 4) * Real.sqrt ((a : ℝ) * (b : ℝ))) +
            min (Real.sqrt ((a : ℝ) * (b : ℝ))) ((L : ℝ) * Real.sqrt ((a : ℝ) / (b : ℝ))) *
              Real.sqrt ((a : ℝ) * (b : ℝ))) := by ring
        _ = _ := by rw [ht1, ht2, ht3]
    rw [hmul_rhs]
    have hnn1 : 0 ≤ (b : ℝ) * Real.sqrt (a : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4) := by positivity
    have hnn3 : 0 ≤ min ((a : ℝ) * (b : ℝ)) ((L : ℝ) * (a : ℝ)) := le_min (by positivity) (by positivity)
    have hKp_le : K_peel ≤ K_tot := by simp only [K_tot]; linarith
    have hKsq_le : K_sq ≤ K_tot := by simp only [K_tot]; linarith
    have hstep1 : K_peel * ((b : ℝ) * Real.sqrt (a : ℝ) + min ((a : ℝ) * (b : ℝ)) ((L : ℝ) * (a : ℝ))) ≤
        K_tot * ((b : ℝ) * Real.sqrt (a : ℝ) + min ((a : ℝ) * (b : ℝ)) ((L : ℝ) * (a : ℝ))) :=
      mul_le_mul_of_nonneg_right hKp_le (add_nonneg hnn1 hnn3)
    have hstep2 : K_sq * Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4) ≤
        K_tot * (Real.sqrt (L : ℝ) * ((a : ℝ) * (b : ℝ)) ^ ((3 : ℝ) / 4)) := by
      rw [mul_assoc K_sq]
      exact mul_le_mul_of_nonneg_right hKsq_le hnn2
    linarith only [hE_tot, hstep1, hstep2]
  -- Apply `hdyad` and split `quadForm W u = K_tot * (quadForm Wlog u + quadForm Wsq u + quadForm Wmin u)`.
  refine (hdyad W hdom).trans ?_
  rw [quadForm_smul, quadForm_add, quadForm_add]
  -- Bound 1: `‖Wlog‖_F ≤ 2 √(k log₂(2k))`.
  have hWlog_F : Real.sqrt (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wlog i j) ^ 2) ≤
      2 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
    have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wlog i j) ^ 2 ≤
        4 * ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
      have h1 : ∀ i j : Fin (m + 1), (Wlog i j) ^ 2 ≤ (2 : ℝ) ^ i.1 + (2 : ℝ) ^ j.1 := fun i j => by
        simp only [Wlog, Matrix.of_apply, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ max i.1 j.1)]
        rcases le_total i.1 j.1 with h | h
        · rw [max_eq_right h]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ i.1 by positivity]
        · rw [max_eq_left h]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j.1 by positivity]
      have h2m_sum : ∑ i : Fin (m + 1), (2 : ℝ) ^ i.1 ≤ 2 * (k : ℝ) := by
        have hgeom := sum_dyadic_rpow_le m (γ := 1) (by norm_num)
        simp only [Real.rpow_one] at hgeom
        have hinv : 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))) = 2 := by
          rw [Real.rpow_neg_one]; norm_num
        rw [hinv] at hgeom
        have h2mk : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast h2m_le_k
        linarith
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) := by
        have h1' : ((m : ℝ) + 1) ≤ (Nat.log 2 k : ℝ) + 1 := by
          have : (m : ℝ) ≤ (Nat.log 2 k : ℝ) := by exact_mod_cast hm_le_logk
          linarith
        push_cast; exact h1'.trans (nat_log_add_one_le_logb hk)
      calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wlog i j) ^ 2
          ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ((2 : ℝ) ^ i.1 + (2 : ℝ) ^ j.1) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
        _ = 2 * ((m + 1 : ℕ) : ℝ) * ∑ i : Fin (m + 1), (2 : ℝ) ^ i.1 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 2 * Real.logb 2 (2 * (k : ℝ)) * (2 * (k : ℝ)) := by
            have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), (2 : ℝ) ^ i.1 := Finset.sum_nonneg fun _ _ => by positivity
            have hlog_nn : 0 ≤ Real.logb 2 (2 * (k : ℝ)) := by
              linarith [one_le_logb_two_mul (by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ))]
            nlinarith
        _ = 4 * ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by ring
    calc Real.sqrt (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wlog i j) ^ 2)
        ≤ Real.sqrt (4 * ((k : ℝ) * Real.logb 2 (2 * (k : ℝ)))) := Real.sqrt_le_sqrt hsum
      _ = 2 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  -- Bound 2: `‖Wsq‖_F ≤ 4 √(k L)`.
  have hWsq_F : Real.sqrt (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wsq i j) ^ 2) ≤
      4 * Real.sqrt ((k : ℝ) * (L : ℝ)) := by
    have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wsq i j) ^ 2 ≤ 16 * ((k : ℝ) * (L : ℝ)) := by
      have hfac : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wsq i j) ^ 2 =
          (L : ℝ) * (∑ i : Fin (m + 1), ((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 2)) ^ 2 := by
        have hpt : ∀ i j : Fin (m + 1), (Wsq i j) ^ 2 =
            (L : ℝ) * (((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ j.1) ^ ((1 : ℝ) / 2)) := by
          intro i j
          simp only [Wsq, Matrix.of_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
          congr 1
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show (1 : ℝ) / 4 * (2 : ℕ) = (1 : ℝ) / 2 by norm_num,
            Real.mul_rpow (by positivity) (by positivity)]
        simp_rw [hpt, ← Finset.mul_sum, sq, Finset.sum_mul]
      rw [hfac]
      have hgeom : ∑ i : Fin (m + 1), ((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 2) ≤ 4 * Real.sqrt (k : ℝ) := by
        have h1 := sum_dyadic_rpow_le m (γ := (1 : ℝ) / 2) (by norm_num)
        have hinv : 1 / (1 - (2 : ℝ) ^ (-((1 : ℝ) / 2))) ≤ 4 := by
          have h2 : (2 : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 3 / 4 := by
            have h1' : (2 : ℝ) ^ (-((1 : ℝ) / 2)) = (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← one_div (2 : ℝ)]
            rw [h1']
            have hsq : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤ (3 / 4 : ℝ) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) by positivity]
          rw [div_le_iff₀ (by linarith)]; linarith
        have hpowk : ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) ≤ Real.sqrt (k : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_sqrt (by exact_mod_cast h2m_le_k)
        exact h1.trans (mul_le_mul hinv hpowk (by positivity) (by norm_num))
      have hsq : (∑ i : Fin (m + 1), ((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 2)) ^ 2 ≤ 16 * (k : ℝ) := by
        calc _ ≤ (4 * Real.sqrt (k : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeom 2
          _ = 16 * (k : ℝ) := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; norm_num
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    calc Real.sqrt (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wsq i j) ^ 2)
        ≤ Real.sqrt (16 * ((k : ℝ) * (L : ℝ))) := Real.sqrt_le_sqrt hsum
      _ = 4 * Real.sqrt ((k : ℝ) * (L : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by norm_num]
  -- Bound 3: `quadForm Wmin u ≤ 6 * √(k L) * l2NormSq u` (Frobenius if `k ≤ L`, Schur if `k > L`).
  have hWmin_qf : quadForm Wmin u ≤ 6 * Real.sqrt ((k : ℝ) * (L : ℝ)) * l2NormSq u := by
    by_cases hkL : k ≤ L
    · refine (quadForm_le_frobenius Wmin u).trans (mul_le_mul_of_nonneg_right ?_ (l2NormSq_nonneg u))
      have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wmin i j) ^ 2 ≤ 4 * ((k : ℝ) * (L : ℝ)) := by
        have hpt : ∀ i j : Fin (m + 1), (Wmin i j) ^ 2 ≤ ((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1) := fun i j => by
          have hle : Wmin i j ≤ Real.sqrt (((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1)) := min_le_left _ _
          have hnn : 0 ≤ Wmin i j := le_min (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg L) (Real.sqrt_nonneg _))
          calc (Wmin i j) ^ 2 ≤ (Real.sqrt (((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1))) ^ 2 :=
                pow_le_pow_left₀ hnn hle 2
            _ = ((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1) := Real.sq_sqrt (by positivity)
        have h2m_sum : ∑ i : Fin (m + 1), (2 : ℝ) ^ i.1 ≤ 2 * (k : ℝ) := by
          have hgeom := sum_dyadic_rpow_le m (γ := 1) (by norm_num)
          simp only [Real.rpow_one] at hgeom
          have hinv : 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))) = 2 := by rw [Real.rpow_neg_one]; norm_num
          rw [hinv] at hgeom
          have h2mk : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast h2m_le_k
          linarith
        calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wmin i j) ^ 2
            ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
          _ = (∑ i : Fin (m + 1), (2 : ℝ) ^ i.1) ^ 2 := by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * (k : ℝ)) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2m_sum 2
          _ ≤ 4 * ((k : ℝ) * (L : ℝ)) := by
              have : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hkL
              nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc Real.sqrt (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Wmin i j) ^ 2)
          ≤ Real.sqrt (4 * ((k : ℝ) * (L : ℝ))) := Real.sqrt_le_sqrt hsum
        _ = 2 * Real.sqrt ((k : ℝ) * (L : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        _ ≤ 6 * Real.sqrt ((k : ℝ) * (L : ℝ)) := by linarith [Real.sqrt_nonneg ((k : ℝ) * (L : ℝ))]
    · push Not at hkL
      refine quadForm_le_schur Wmin ?_ ?_ ?_ u
      · intro i j; simp only [Wmin, Matrix.of_apply, mul_comm, min_comm, max_comm]
      · intro i j; exact le_min (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg L) (Real.sqrt_nonneg _))
      · intro i
        have hrow : ∑ j : Fin (m + 1), Wmin i j ≤ 6 * (L : ℝ) := by
          calc ∑ j : Fin (m + 1), Wmin i j
              ≤ ∑ j : Fin (m + 1), (L : ℝ) * Real.sqrt (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) /
                  max ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)) :=
                Finset.sum_le_sum fun j _ => min_le_right _ _
            _ = (L : ℝ) * ∑ j : Fin (m + 1), Real.sqrt (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) /
                  max ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)) := (Finset.mul_sum _ _ _).symm
            _ ≤ (L : ℝ) * 6 := mul_le_mul_of_nonneg_left (schur_half_power m i) (Nat.cast_nonneg _)
            _ = 6 * (L : ℝ) := by ring
        have hL_le : (L : ℝ) ≤ Real.sqrt ((k : ℝ) * (L : ℝ)) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
          have : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hkL
          nlinarith [Nat.cast_nonneg (α := ℝ) L]
        linarith
  -- Combine all three bounds with `l2NormSq u ≤ 3`!
  have h1 := (quadForm_le_frobenius Wlog u).trans
    (mul_le_mul hWlog_F hu_norm (l2NormSq_nonneg u) (by positivity))
  have h2 := (quadForm_le_frobenius Wsq u).trans
    (mul_le_mul hWsq_F hu_norm (l2NormSq_nonneg u) (by positivity))
  have h3 := hWmin_qf.trans
    (mul_le_mul_of_nonneg_left hu_norm (by positivity))
  have hsum_qf : quadForm Wlog u + quadForm Wsq u + quadForm Wmin u ≤
      30 * (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (L : ℝ))) := by
    have hnn1 : 0 ≤ Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ Real.sqrt ((k : ℝ) * (L : ℝ)) := Real.sqrt_nonneg _
    linarith
  have hKtot_le : 30 * K_tot ≤ branch1Const hz18.C_Z hz32.C_1 := by
    simp only [K_tot, K_peel, K_sq, branch1Const]; linarith
  have hterm_nn : 0 ≤ Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (L : ℝ)) := by
    positivity
  calc K_tot * (quadForm Wlog u + quadForm Wsq u + quadForm Wmin u)
      ≤ K_tot * (30 * (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (L : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_qf (le_of_lt hKtot_pos)
    _ = (30 * K_tot) * (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (L : ℝ))) := by ring
    _ ≤ branch1Const hz18.C_Z hz32.C_1 *
        (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hKtot_le hterm_nn

end Branch1SpectralBound

section Branch2SpectralBound

variable {p : ℕ}

/-- The four non-linear terms of `B_rich s L h`: `B_rich s L h = P_main s L h + s / h`. -/
noncomputable def P_main (s L h : ℝ) : ℝ :=
  s ^ 2 / h ^ 4 + s ^ ((3 : ℝ) / 2) / h ^ 2 + Real.sqrt L * s ^ ((3 : ℝ) / 2) / h ^ 3 + L * s / h ^ 3

/-- The main moment bound `M_main(s, L)` on `P_main(U)` in `main.tex` eq. (20). -/
noncomputable def M_main (s L : ℝ) : ℝ :=
  s ^ ((8 : ℝ) / 5) + s ^ ((3 : ℝ) / 2) * Real.logb 2 (2 * L) +
    L ^ ((1 : ℝ) / 6) * s ^ ((3 : ℝ) / 2) + L ^ ((1 : ℝ) / 3) * s ^ ((4 : ℝ) / 3)

/-- Normalized function `f_main(s, L) = M_main(s, L) / s`. -/
noncomputable def f_main (s L : ℝ) : ℝ :=
  s ^ ((3 : ℝ) / 5) + s ^ ((1 : ℝ) / 2) * Real.logb 2 (2 * L) +
    L ^ ((1 : ℝ) / 6) * s ^ ((1 : ℝ) / 2) + L ^ ((1 : ℝ) / 3) * s ^ ((1 : ℝ) / 3)

lemma M_main_eq_mul_f_main {s L : ℝ} (hs : 0 < s) :
    M_main s L = s * f_main s L := by
  unfold M_main f_main
  have h1 : s * s ^ ((3 : ℝ) / 5) = s ^ ((8 : ℝ) / 5) := by
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; norm_num
  have h2 : s * s ^ ((1 : ℝ) / 2) = s ^ ((3 : ℝ) / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; norm_num
  have h3 : s * s ^ ((1 : ℝ) / 3) = s ^ ((4 : ℝ) / 3) := by
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; norm_num
  calc s ^ ((8 : ℝ) / 5) + s ^ ((3 : ℝ) / 2) * Real.logb 2 (2 * L) +
        L ^ ((1 : ℝ) / 6) * s ^ ((3 : ℝ) / 2) + L ^ ((1 : ℝ) / 3) * s ^ ((4 : ℝ) / 3)
      = (s * s ^ ((3 : ℝ) / 5)) + (s * s ^ ((1 : ℝ) / 2)) * Real.logb 2 (2 * L) +
        L ^ ((1 : ℝ) / 6) * (s * s ^ ((1 : ℝ) / 2)) + L ^ ((1 : ℝ) / 3) * (s * s ^ ((1 : ℝ) / 3)) := by
          rw [h1, h2, h3]
    _ = s * (s ^ ((3 : ℝ) / 5) + s ^ ((1 : ℝ) / 2) * Real.logb 2 (2 * L) +
        L ^ ((1 : ℝ) / 6) * s ^ ((1 : ℝ) / 2) + L ^ ((1 : ℝ) / 3) * s ^ ((1 : ℝ) / 3)) := by ring

/-- Dyadic sum below a threshold `H`: for `α > 0`, `H > 0`,
`∑_{j ∈ S, 3·2^j ≤ H} (3·2^j)^α ≤ (1 / (1 - 2^(-α))) * H^α`. -/
lemma sum_dyadic_three_le_H (S : Finset ℕ) {α H : ℝ} (hα : 0 < α) (hH : 0 < H) :
    ∑ j ∈ S.filter (fun j => 3 * (2 : ℝ) ^ j ≤ H), (3 * (2 : ℝ) ^ j) ^ α ≤
      (1 / (1 - (2 : ℝ) ^ (-α))) * H ^ α := by
  let F := S.filter (fun j => 3 * (2 : ℝ) ^ j ≤ H)
  by_cases hne : F.Nonempty
  · let jmax := F.max' hne
    have hjmax_mem : jmax ∈ F := Finset.max'_mem F hne
    have hjmax_le : 3 * (2 : ℝ) ^ jmax ≤ H := (Finset.mem_filter.mp hjmax_mem).2
    have hq0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
    have hq1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hF_sub : F ⊆ Finset.range (jmax + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F j hj))
    calc ∑ j ∈ F, (3 * (2 : ℝ) ^ j) ^ α
        ≤ ∑ j ∈ Finset.range (jmax + 1), (3 * (2 : ℝ) ^ j) ^ α :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ => by positivity
      _ = (3 : ℝ) ^ α * ∑ j ∈ Finset.range (jmax + 1), ((2 : ℝ) ^ j) ^ α := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => Real.mul_rpow (by norm_num) (by positivity)
      _ = (3 : ℝ) ^ α * ∑ j : Fin (jmax + 1), ((2 : ℝ) ^ j.1) ^ α := by
          rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((2 : ℝ) ^ j) ^ α)]
      _ ≤ (3 : ℝ) ^ α * ((1 / (1 - (2 : ℝ) ^ (-α))) * ((2 : ℝ) ^ jmax) ^ α) :=
          mul_le_mul_of_nonneg_left (sum_dyadic_rpow_le jmax hα) (by positivity)
      _ = (1 / (1 - (2 : ℝ) ^ (-α))) * (3 * (2 : ℝ) ^ jmax) ^ α := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ ≤ (1 / (1 - (2 : ℝ) ^ (-α))) * H ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hjmax_le (le_of_lt hα))
            (div_nonneg (by norm_num) (by linarith))
  · change ∑ j ∈ F, (3 * (2 : ℝ) ^ j) ^ α ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hq1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by positivity)

/-- Dyadic sum above a threshold `H`: for `β > 0`, `H > 0`,
`∑_{j ∈ S, H < 3·2^j} (3·2^j)^(-β) ≤ (1 / (1 - 2^(-β))) * H^(-β)`. -/
lemma sum_dyadic_three_gt_H (S : Finset ℕ) {β H : ℝ} (hβ : 0 < β) (hH : 0 < H) :
    ∑ j ∈ S.filter (fun j => ¬ 3 * (2 : ℝ) ^ j ≤ H), (3 * (2 : ℝ) ^ j) ^ (-β) ≤
      (1 / (1 - (2 : ℝ) ^ (-β))) * H ^ (-β) := by
  let F := S.filter (fun j => ¬ 3 * (2 : ℝ) ^ j ≤ H)
  by_cases hne : F.Nonempty
  · let jmin := F.min' hne
    let jmax := F.max' hne
    have hjmin_mem : jmin ∈ F := Finset.min'_mem F hne
    have hjmin_gt : H < 3 * (2 : ℝ) ^ jmin := lt_of_not_ge (Finset.mem_filter.mp hjmin_mem).2
    have hq0 : 0 ≤ (2 : ℝ) ^ (-β) := by positivity
    have hq1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hfactor : ∀ j ∈ F, (3 * (2 : ℝ) ^ j) ^ (-β) =
        (3 * (2 : ℝ) ^ jmin) ^ (-β) * ((2 : ℝ) ^ (-β)) ^ (j - jmin) := by
      intro j hj
      have hge : jmin ≤ j := Finset.min'_le F j hj
      have hpow : (3 * (2 : ℝ) ^ j) = (3 * (2 : ℝ) ^ jmin) * (2 : ℝ) ^ (j - jmin) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hge]
      rw [hpow, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (2 : ℝ) (j - jmin), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) (j - jmin), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hsum : ∑ j ∈ F, (3 * (2 : ℝ) ^ j) ^ (-β) ≤
        (3 * (2 : ℝ) ^ jmin) ^ (-β) * (1 / (1 - (2 : ℝ) ^ (-β))) := by
      calc ∑ j ∈ F, (3 * (2 : ℝ) ^ j) ^ (-β)
          = ∑ j ∈ F, (3 * (2 : ℝ) ^ jmin) ^ (-β) * ((2 : ℝ) ^ (-β)) ^ (j - jmin) :=
            Finset.sum_congr rfl hfactor
        _ = (3 * (2 : ℝ) ^ jmin) ^ (-β) * ∑ j ∈ F, ((2 : ℝ) ^ (-β)) ^ (j - jmin) :=
            (Finset.mul_sum _ _ _).symm
        _ = (3 * (2 : ℝ) ^ jmin) ^ (-β) * ∑ r ∈ F.image (fun j => j - jmin), ((2 : ℝ) ^ (-β)) ^ r := by
            congr 1; refine (Finset.sum_image ?_).symm
            intro j₁ hj₁ j₂ hj₂ heq
            have h1 : jmin ≤ j₁ := Finset.min'_le F j₁ hj₁
            have h2 : jmin ≤ j₂ := Finset.min'_le F j₂ hj₂
            dsimp only at heq
            omega
        _ ≤ (3 * (2 : ℝ) ^ jmin) ^ (-β) * ∑ r ∈ Finset.range (jmax - jmin + 1), ((2 : ℝ) ^ (-β)) ^ r :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun r hr => by
                  rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
                  have hle : j ≤ jmax := Finset.le_max' F j hj
                  exact Finset.mem_range.mpr (by omega))
                (fun _ _ _ => pow_nonneg hq0 _))
              (by positivity)
        _ ≤ (3 * (2 : ℝ) ^ jmin) ^ (-β) * (1 / (1 - (2 : ℝ) ^ (-β))) :=
            mul_le_mul_of_nonneg_left (sum_geom_le hq0 hq1 _) (by positivity)
    have hmono : (3 * (2 : ℝ) ^ jmin) ^ (-β) ≤ H ^ (-β) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hH)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hH β)
        (Real.rpow_le_rpow (le_of_lt hH) (le_of_lt hjmin_gt) (le_of_lt hβ))
    calc ∑ j ∈ F, (3 * (2 : ℝ) ^ j) ^ (-β)
        ≤ (1 / (1 - (2 : ℝ) ^ (-β))) * (3 * (2 : ℝ) ^ jmin) ^ (-β) := by linarith
      _ ≤ (1 / (1 - (2 : ℝ) ^ (-β))) * H ^ (-β) :=
          mul_le_mul_of_nonneg_left hmono (div_nonneg (by norm_num) (by linarith))
  · change ∑ j ∈ F, (3 * (2 : ℝ) ^ j) ^ (-β) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hq1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by positivity)

/-- Auxiliary constant `C_0` from Lemma 4 (`rudnev_lie_klein_rich_pencils`). -/
def rudnevC0 (C_Z C_1 C_R : ℝ) : ℝ :=
  max 2 (max (64 * C_R * C_Z)
    (max (600 * C_R ^ 2)
      (max (20000 * C_R * (C_Z + C_1 ^ 2 + 1)) (3000 * C_R))))

set_option maxHeartbeats 4000000 in
/-- Branch 2 pencil-moment partition (`main.tex` eqs. (19)–(20)):
For `U ⊆ V'_T` with `1 ≤ s = |U| ≤ p^{5/3}` and `1 ≤ L = |T| ≤ p`,
there is a partition `{P : IsPencil P, 3 ≤ r_P(U)} = P_lin ∪ P_main` satisfying:
1. `∑_{P ∈ P_lin} r_P(U) ≤ 4 C_0 s log₂(2L)`,
2. `∑_{P ∈ P_lin} r_P(U)^2 ≤ 48 C_0 L s`,
3. `∑_{P ∈ P_main} r_P(U)^2 ≤ C_main * M_main(s, L)`. -/
lemma branch2_pencil_moments [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (hz18 : ZahlThm18 p) (hz32 : ZahlLem32 p) (hrud : RudnevThm1 p)
    (U : Finset (F4 p)) (hU_sub : U ⊆ VPrimeT N T)
    (hU_pos : 1 ≤ U.card) (hU_p53 : (U.card : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3)) :
    let C_0 := rudnevC0 hz18.C_Z hz32.C_1 hrud.C_R
    let C_main := 16 * hz18.C_Z * Real.sqrt (10 * C_0 / hrud.c_R) + 48 * (2 * C_0 + hz18.C_Z)
    ∃ (P_lin P_main_set : Finset (Finset (F4 p))),
      (Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card) ⊆
        P_lin ∪ P_main_set) ∧
      (∑ P ∈ P_lin, ((P ∩ U).card : ℝ) ≤ 4 * C_0 * (U.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ))) ∧
      (∑ P ∈ P_lin, ((P ∩ U).card : ℝ) ^ 2 ≤ 48 * C_0 * (T.card : ℝ) * (U.card : ℝ)) ∧
      (∑ P ∈ P_main_set, ((P ∩ U).card : ℝ) ^ 2 ≤ C_main * M_main (U.card : ℝ) (T.card : ℝ)) := by
  intro C_0 C_main
  set s := U.card
  set L := T.card
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hU_pos
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hU_pos
  have hL_pos_nat : 1 ≤ L := Finset.Nonempty.card_pos hT
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos_nat
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos_nat
  have hL_le_p : (L : ℝ) ≤ (p : ℝ) := by
    have : T.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ T
    rw [ZMod.card p] at this; exact_mod_cast this
  have hp3 : 3 ≤ p := p_ge_three_of_mod_four hp4
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hU_p2 : s ≤ p ^ 2 := by
    have h1 : (s : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by
      refine hU_p53.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
    exact_mod_cast h1
  have hC0_ge2 : 2 ≤ C_0 := le_max_left _ _
  have hCZ_nn : 0 ≤ hz18.C_Z := le_of_lt hz18.hCZ_pos
  have hc0_pos : 0 < hrud.c_R / 2 := div_pos hrud.hcR_pos (by norm_num)
  let All3 := Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ U).card)
  let J := Nat.log 2 L + 1
  let hval : ℕ → ℕ := fun j => 3 * 2 ^ j
  let Rich : ℕ → Finset (Finset (F4 p)) := fun j =>
    Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ hval j ≤ (P ∩ U).card)
  let Bucket : ℕ → Finset (Finset (F4 p)) := fun j =>
    Finset.univ.filter (fun P : Finset (F4 p) =>
      IsPencil P ∧ hval j ≤ (P ∩ U).card ∧ (P ∩ U).card < 2 * hval j)
  let isLin : ℕ → Prop := fun j => ((Rich j).card : ℝ) ≤ 2 * C_0 * ((s : ℝ) / (hval j : ℝ))
  let J_lin := (Finset.range J).filter isLin
  let J_main := (Finset.range J).filter (fun j => ¬ isLin j)
  let P_lin := J_lin.biUnion Bucket
  let P_main_set := J_main.biUnion Bucket
  -- Cover `All3 ⊆ P_lin ∪ P_main_set`.
  have hcover : All3 ⊆ P_lin ∪ P_main_set := by
    intro P hP
    rcases (Finset.mem_filter.mp hP).2 with ⟨hPen, hge3⟩
    have hle3L : (P ∩ U).card ≤ 3 * L := by
      rcases hPen with ⟨u₀, d, hd0, _, rfl⟩
      calc (Finset.univ.image (fun t : ZMod p => u₀ + t • d) ∩ U).card
          ≤ (Finset.univ.image (fun t : ZMod p => u₀ + t • d) ∩ VPrimeT N T).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left hU_sub)
        _ ≤ 3 * L := card_affine_line_image_inter_VPrimeT_le N T u₀ d hd0
    let j := Nat.log 2 ((P ∩ U).card / 3)
    have hj_lt : j < J := by
      have : j ≤ Nat.log 2 L := Nat.log_mono_right (by omega)
      omega
    have hPB : P ∈ Bucket j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPen, ?_, ?_⟩
      · have hj_def : j = Nat.log 2 ((P ∩ U).card / 3) := rfl
        rw [hj_def]; have := Nat.pow_log_le_self 2 (by omega : (P ∩ U).card / 3 ≠ 0); simp only [hval]; omega
      · have hj_def : j = Nat.log 2 ((P ∩ U).card / 3) := rfl
        rw [hj_def]; have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) ((P ∩ U).card / 3)
        simp only [hval]; omega
    by_cases hlj : isLin j
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hlj⟩, hPB⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hlj⟩, hPB⟩)
  -- Helper: `Bucket j ⊆ Rich j`.
  have hB_sub_R : ∀ j, Bucket j ⊆ Rich j := fun j P hP => by
    have h := (Finset.mem_filter.mp hP).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
  -- 1. Linear moment on `P_lin`.
  have hlin1 : ∑ P ∈ P_lin, ((P ∩ U).card : ℝ) ≤ 4 * C_0 * (s : ℝ) * Real.logb 2 (2 * (L : ℝ)) := by
    have h1 : ∑ P ∈ P_lin, ((P ∩ U).card : ℝ) ≤ ∑ j ∈ J_lin, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) :=
      sum_biUnion_le_sum_nonneg _ _ _ fun _ => Nat.cast_nonneg _
    have h2 : ∀ j ∈ J_lin, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ≤ 4 * C_0 * (s : ℝ) := by
      intro j hj
      have hlj : ((Rich j).card : ℝ) ≤ 2 * C_0 * ((s : ℝ) / (hval j : ℝ)) := (Finset.mem_filter.mp hj).2
      have hcard_le : ((Bucket j).card : ℝ) ≤ ((Rich j).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hB_sub_R j)
      have hh_pos : (0 : ℝ) < (hval j : ℝ) := by
        have : 0 < hval j := by simp only [hval]; positivity
        exact_mod_cast this
      calc ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ)
          ≤ ∑ _P ∈ Bucket j, (2 * (hval j : ℝ)) :=
            Finset.sum_le_sum fun P hP => by
              have : (P ∩ U).card ≤ 2 * hval j := le_of_lt (Finset.mem_filter.mp hP).2.2.2
              exact_mod_cast this
        _ = ((Bucket j).card : ℝ) * (2 * (hval j : ℝ)) := by simp
        _ ≤ (2 * C_0 * ((s : ℝ) / (hval j : ℝ))) * (2 * (hval j : ℝ)) :=
            mul_le_mul_of_nonneg_right (hcard_le.trans hlj) (by positivity)
        _ = 4 * C_0 * (s : ℝ) := by field_simp [ne_of_gt hh_pos]; ring
    have hJ_le : (J_lin.card : ℝ) ≤ Real.logb 2 (2 * (L : ℝ)) := by
      have hsub : J_lin.card ≤ J := (Finset.card_filter_le _ _).trans (by simp)
      have hcast : (J_lin.card : ℝ) ≤ (Nat.log 2 L : ℝ) + 1 := by
        have : (J_lin.card : ℝ) ≤ (J : ℝ) := by exact_mod_cast hsub
        simpa [J] using this
      exact hcast.trans (nat_log_add_one_le_logb hL_pos_nat)
    calc ∑ P ∈ P_lin, ((P ∩ U).card : ℝ)
        ≤ ∑ j ∈ J_lin, (4 * C_0 * (s : ℝ)) := h1.trans (Finset.sum_le_sum h2)
      _ = (J_lin.card : ℝ) * (4 * C_0 * (s : ℝ)) := by simp
      _ ≤ Real.logb 2 (2 * (L : ℝ)) * (4 * C_0 * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 4 * C_0 * (s : ℝ) * Real.logb 2 (2 * (L : ℝ)) := by ring
  -- 2. Quadratic moment on `P_lin`.
  have hlin2 : ∑ P ∈ P_lin, ((P ∩ U).card : ℝ) ^ 2 ≤ 48 * C_0 * (L : ℝ) * (s : ℝ) := by
    have h1 : ∑ P ∈ P_lin, ((P ∩ U).card : ℝ) ^ 2 ≤ ∑ j ∈ J_lin, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 :=
      sum_biUnion_le_sum_nonneg _ _ _ fun _ => sq_nonneg _
    have h2 : ∀ j ∈ J_lin, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 ≤ 24 * C_0 * (s : ℝ) * (2 : ℝ) ^ j := by
      intro j hj
      have hlj : ((Rich j).card : ℝ) ≤ 2 * C_0 * ((s : ℝ) / (hval j : ℝ)) := (Finset.mem_filter.mp hj).2
      have hcard_le : ((Bucket j).card : ℝ) ≤ ((Rich j).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hB_sub_R j)
      have hh_pos : (0 : ℝ) < (hval j : ℝ) := by
        have : 0 < hval j := by simp only [hval]; positivity
        exact_mod_cast this
      calc ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2
          ≤ ∑ _P ∈ Bucket j, (2 * (hval j : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun P hP => by
              have : ((P ∩ U).card : ℝ) ≤ 2 * (hval j : ℝ) := by
                have := le_of_lt (Finset.mem_filter.mp hP).2.2.2; exact_mod_cast this
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
        _ = ((Bucket j).card : ℝ) * (2 * (hval j : ℝ)) ^ 2 := by simp
        _ ≤ (2 * C_0 * ((s : ℝ) / (hval j : ℝ))) * (2 * (hval j : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (hcard_le.trans hlj) (sq_nonneg _)
        _ = 8 * C_0 * (s : ℝ) * (hval j : ℝ) := by field_simp [ne_of_gt hh_pos]; ring
        _ = 24 * C_0 * (s : ℝ) * (2 : ℝ) ^ j := by simp only [hval]; push_cast; ring
    have hsum_pow : ∑ j ∈ Finset.range J, (2 : ℝ) ^ j ≤ 2 * (L : ℝ) := by
      have hgeom := sum_dyadic_rpow_le (Nat.log 2 L) (γ := 1) (by norm_num)
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((2 : ℝ) ^ j) ^ (1 : ℝ))] at hgeom
      simp only [Real.rpow_one] at hgeom
      have hinv : 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))) = 2 := by rw [Real.rpow_neg_one]; norm_num
      rw [hinv] at hgeom
      have h2L : (2 : ℝ) ^ Nat.log 2 L ≤ (L : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : L ≠ 0)
      linarith
    calc ∑ P ∈ P_lin, ((P ∩ U).card : ℝ) ^ 2
        ≤ ∑ j ∈ J_lin, (24 * C_0 * (s : ℝ) * (2 : ℝ) ^ j) := h1.trans (Finset.sum_le_sum h2)
      _ ≤ ∑ j ∈ Finset.range J, (24 * C_0 * (s : ℝ) * (2 : ℝ) ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (24 * C_0 * (s : ℝ)) * ∑ j ∈ Finset.range J, (2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ (24 * C_0 * (s : ℝ)) * (2 * (L : ℝ)) := mul_le_mul_of_nonneg_left hsum_pow (by positivity)
      _ = 48 * C_0 * (L : ℝ) * (s : ℝ) := by ring
  -- 3. Quadratic moment on `P_main_set`: split `J_main` into cutoff vs non-cutoff scales.
  let c_0 := hrud.c_R / 2
  let J_cut := J_main.filter (fun j => c_0 * (p : ℝ) ^ 2 ≤ C_0 * B_rich (s : ℝ) (L : ℝ) (hval j : ℝ))
  let J_ok := J_main.filter (fun j => ¬ c_0 * (p : ℝ) ^ 2 ≤ C_0 * B_rich (s : ℝ) (L : ℝ) (hval j : ℝ))
  have hmain_split : ∑ P ∈ P_main_set, ((P ∩ U).card : ℝ) ^ 2 ≤
      (∑ j ∈ J_cut, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2) +
      (∑ j ∈ J_ok, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2) := by
    have h1 : ∑ P ∈ P_main_set, ((P ∩ U).card : ℝ) ^ 2 ≤
        ∑ j ∈ J_main, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 :=
      sum_biUnion_le_sum_nonneg _ _ _ fun _ => sq_nonneg _
    rwa [← Finset.sum_filter_add_sum_filter_not J_main
      (fun j => c_0 * (p : ℝ) ^ 2 ≤ C_0 * B_rich (s : ℝ) (L : ℝ) (hval j : ℝ))] at h1
  -- 3a. Cutoff scales `J_cut`: every `j ∈ J_cut` has `hval j ≤ κ1 * H_0`.
  let κ : ℝ := 5 * C_0 / c_0
  let κ1 : ℝ := max 1 κ
  have hκ1_ge1 : 1 ≤ κ1 := le_max_left _ _
  have hκ_le_κ1 : κ ≤ κ1 := le_max_right _ _
  let H_0 : ℝ := max 1 (max ((s : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ((1 : ℝ) / 2))
    (max ((s : ℝ) ^ ((3 : ℝ) / 4) / (p : ℝ))
      (max ((L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ((2 : ℝ) / 3))
           ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((1 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3)))))
  have hH0_ge1 : 1 ≤ H_0 := le_max_left _ _
  have hcut_le : ∀ j ∈ J_cut, 3 * (2 : ℝ) ^ j ≤ κ1 * H_0 := by
    intro j hj
    have hge : c_0 * (p : ℝ) ^ 2 ≤ C_0 * B_rich (s : ℝ) (L : ℝ) (hval j : ℝ) := (Finset.mem_filter.mp hj).2
    let h : ℝ := 3 * (2 : ℝ) ^ j
    have hh_eq : (hval j : ℝ) = h := by simp only [hval, h]; push_cast; ring
    have hh_pos : 0 < h := by positivity
    rw [hh_eq] at hge
    have hB_ge : 5 * ((p : ℝ) ^ 2 / κ) ≤ B_rich (s : ℝ) (L : ℝ) h := by
      simp only [κ]
      rw [mul_div_assoc', div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [hge]
    have hB_ge1 : 5 * ((p : ℝ) ^ 2 / κ1) ≤ B_rich (s : ℝ) (L : ℝ) h := by
      have h1 : (p : ℝ) ^ 2 / κ1 ≤ (p : ℝ) ^ 2 / κ :=
        div_le_div_of_nonneg_left (by positivity) (by simp only [κ]; positivity) hκ_le_κ1
      linarith
    -- One of the 5 terms of `B_rich` is `≥ p^2 / (5 * κ1)`... wait: `5 * (p^2 / κ)` already has the 5!
    -- Indeed: `5 * (p^2 / (5 * C_0 / c_0)) = c_0 * p^2 / C_0 ≤ B_rich`, so ONE of the 5 terms is `≥ p^2 / κ ≥ p^2 / κ1`!
    unfold B_rich at hB_ge1
    by_cases ht1 : (p : ℝ) ^ 2 / κ1 ≤ (s : ℝ) ^ 2 / h ^ 4
    · have h4 : h ^ (4 : ℕ) ≤ κ1 * (s : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at ht1
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hle : h ≤ (κ1 * (s : ℝ) ^ 2 / (p : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := by
        have h1 := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast h 4, ← Real.rpow_mul (le_of_lt hh_pos)] at h1
        norm_num at h1; exact h1
      have hrhs : (κ1 * (s : ℝ) ^ 2 / (p : ℝ) ^ 2) ^ ((1 : ℝ) / 4) ≤
          κ1 * ((s : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_mul (le_of_lt hs_pos),
          ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (le_of_lt hp_pos)]
        norm_num
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le hκ1_ge1 (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans (by simp))
          (by positivity)
      exact (hle.trans hrhs).trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    by_cases ht2 : (p : ℝ) ^ 2 / κ1 ≤ (s : ℝ) ^ ((3 : ℝ) / 2) / h ^ 2
    · have h2 : h ^ (2 : ℕ) ≤ κ1 * (s : ℝ) ^ ((3 : ℝ) / 2) / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at ht2
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hle : h ≤ (κ1 * (s : ℝ) ^ ((3 : ℝ) / 2) / (p : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
        have h1 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast h 2, ← Real.rpow_mul (le_of_lt hh_pos)] at h1
        norm_num at h1; exact h1
      have hrhs : (κ1 * (s : ℝ) ^ ((3 : ℝ) / 2) / (p : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤
          κ1 * ((s : ℝ) ^ ((3 : ℝ) / 4) / (p : ℝ)) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (le_of_lt hs_pos), ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (le_of_lt hp_pos)]
        norm_num
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le hκ1_ge1 (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans (by simp))
          (by positivity)
      exact (hle.trans hrhs).trans (mul_le_mul_of_nonneg_left
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity))
    by_cases ht3 : (p : ℝ) ^ 2 / κ1 ≤ Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / h ^ 3
    · have h3 : h ^ (3 : ℕ) ≤ κ1 * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2)) / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at ht3
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hle : h ≤ (κ1 * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2)) / (p : ℝ) ^ 2) ^ ((1 : ℝ) / 3) := by
        have h1 := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast h 3, ← Real.rpow_mul (le_of_lt hh_pos)] at h1
        norm_num at h1; exact h1
      have hrhs : (κ1 * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2)) / (p : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ≤
          κ1 * ((L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ((2 : ℝ) / 3)) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (le_of_lt hL_pos), ← Real.rpow_mul (le_of_lt hs_pos),
          ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (le_of_lt hp_pos)]
        norm_num
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le hκ1_ge1 (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans (by simp))
          (by positivity)
      exact (hle.trans hrhs).trans (mul_le_mul_of_nonneg_left
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (by positivity))
    by_cases ht4 : (p : ℝ) ^ 2 / κ1 ≤ (L : ℝ) * (s : ℝ) / h ^ 3
    · have h3 : h ^ (3 : ℕ) ≤ κ1 * ((L : ℝ) * (s : ℝ)) / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at ht4
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hle : h ≤ (κ1 * ((L : ℝ) * (s : ℝ)) / (p : ℝ) ^ 2) ^ ((1 : ℝ) / 3) := by
        have h1 := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast h 3, ← Real.rpow_mul (le_of_lt hh_pos)] at h1
        norm_num at h1; exact h1
      have hrhs : (κ1 * ((L : ℝ) * (s : ℝ)) / (p : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ≤
          κ1 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((1 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3)) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (le_of_lt hp_pos)]
        norm_num
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le hκ1_ge1 (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans (by simp))
          (by positivity)
      exact (hle.trans hrhs).trans (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (by positivity))
    · have ht5 : (p : ℝ) ^ 2 / κ1 ≤ (s : ℝ) / h := by linarith
      have hle : h ≤ κ1 * ((s : ℝ) / (p : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hh_pos] at ht5
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
      have hsp2 : (s : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hU_p2
      exact (hle.trans (by nlinarith)).trans (mul_le_mul_of_nonneg_left hH0_ge1 (by positivity))
  -- Bound `s^{3/2} * H_0^{1/2} ≤ s^{8/5} + L^{1/6} * s^{3/2}`.
  have hH0_bound : (s : ℝ) ^ ((3 : ℝ) / 2) * H_0 ^ ((1 : ℝ) / 2) ≤
      (s : ℝ) ^ ((8 : ℝ) / 5) + (L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2) := by
    have hp_ge_s35 : (s : ℝ) ^ ((3 : ℝ) / 5) ≤ (p : ℝ) := by
      have h1 := Real.rpow_le_rpow (le_of_lt hs_pos) hU_p53 (by norm_num : (0 : ℝ) ≤ 3 / 5)
      rw [← Real.rpow_mul (le_of_lt hp_pos)] at h1; norm_num at h1; exact h1
    have hmax_le : H_0 ^ ((1 : ℝ) / 2) ≤ max ((s : ℝ) ^ ((1 : ℝ) / 10)) ((L : ℝ) ^ ((1 : ℝ) / 6)) := by
      have hbase : H_0 ≤ max ((s : ℝ) ^ ((1 : ℝ) / 5)) ((L : ℝ) ^ ((1 : ℝ) / 3)) := by
        refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
        · exact (Real.one_le_rpow hs_ge1 (by norm_num)).trans (le_max_left _ _)
        · have h1 : (s : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ((1 : ℝ) / 2) ≤ (s : ℝ) ^ ((1 : ℝ) / 5) := by
            rw [div_le_iff₀ (by positivity)]
            calc (s : ℝ) ^ ((1 : ℝ) / 2)
                = (s : ℝ) ^ ((1 : ℝ) / 5) * (s : ℝ) ^ ((3 : ℝ) / 10) := by
                  rw [← Real.rpow_add hs_pos]; norm_num
              _ = (s : ℝ) ^ ((1 : ℝ) / 5) * ((s : ℝ) ^ ((3 : ℝ) / 5)) ^ ((1 : ℝ) / 2) := by
                  rw [← Real.rpow_mul (le_of_lt hs_pos)]; norm_num
              _ ≤ (s : ℝ) ^ ((1 : ℝ) / 5) * (p : ℝ) ^ ((1 : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by positivity) hp_ge_s35 (by norm_num)) (by positivity)
          exact h1.trans (le_max_left _ _)
        · have h2 : (s : ℝ) ^ ((3 : ℝ) / 4) / (p : ℝ) ≤ (s : ℝ) ^ ((1 : ℝ) / 5) := by
            rw [div_le_iff₀ hp_pos]
            calc (s : ℝ) ^ ((3 : ℝ) / 4)
                ≤ (s : ℝ) ^ ((4 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
              _ = (s : ℝ) ^ ((1 : ℝ) / 5) * (s : ℝ) ^ ((3 : ℝ) / 5) := by
                  rw [← Real.rpow_add hs_pos]; norm_num
              _ ≤ (s : ℝ) ^ ((1 : ℝ) / 5) * (p : ℝ) :=
                  mul_le_mul_of_nonneg_left hp_ge_s35 (by positivity)
          exact h2.trans (le_max_left _ _)
        · have h3 : (L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ((2 : ℝ) / 3) ≤
              (s : ℝ) ^ ((1 : ℝ) / 5) := by
            have hLp : (L : ℝ) ^ ((1 : ℝ) / 6) ≤ (p : ℝ) ^ ((1 : ℝ) / 6) :=
              Real.rpow_le_rpow (le_of_lt hL_pos) hL_le_p (by norm_num)
            have h1 : (L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ((2 : ℝ) / 3) ≤
                (s : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hp_eq : (p : ℝ) ^ ((2 : ℝ) / 3) = (p : ℝ) ^ ((1 : ℝ) / 6) * (p : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_add hp_pos]; norm_num
              rw [hp_eq]
              have hnn : 0 ≤ (s : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ ((1 : ℝ) / 2) := by positivity
              nlinarith
            have h2 : (s : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ ((1 : ℝ) / 2) ≤ (s : ℝ) ^ ((1 : ℝ) / 5) := by
              rw [div_le_iff₀ (by positivity)]
              calc (s : ℝ) ^ ((1 : ℝ) / 2)
                  = (s : ℝ) ^ ((1 : ℝ) / 5) * ((s : ℝ) ^ ((3 : ℝ) / 5)) ^ ((1 : ℝ) / 2) := by
                    rw [← Real.rpow_mul (le_of_lt hs_pos), ← Real.rpow_add hs_pos]; norm_num
                _ ≤ (s : ℝ) ^ ((1 : ℝ) / 5) * (p : ℝ) ^ ((1 : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (by positivity) hp_ge_s35 (by norm_num)) (by positivity)
            exact h1.trans h2
          exact h3.trans (le_max_left _ _)
        · have h4 : (L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((1 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3) ≤
              (L : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [mul_div_assoc, mul_le_iff_le_one_right (by positivity), div_le_one (by positivity)]
            calc (s : ℝ) ^ ((1 : ℝ) / 3)
                ≤ ((p : ℝ) ^ ((5 : ℝ) / 3)) ^ ((1 : ℝ) / 3) :=
                  Real.rpow_le_rpow (le_of_lt hs_pos) hU_p53 (by norm_num)
              _ = (p : ℝ) ^ ((5 : ℝ) / 9) := by rw [← Real.rpow_mul (le_of_lt hp_pos)]; norm_num
              _ ≤ (p : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
          exact h4.trans (le_max_right _ _)
      have hpow := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine hpow.trans ?_
      rcases le_total ((s : ℝ) ^ ((1 : ℝ) / 5)) ((L : ℝ) ^ ((1 : ℝ) / 3)) with h | h
      · rw [max_eq_right h, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
      · rw [max_eq_left h, ← Real.rpow_mul (le_of_lt hs_pos)]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hmax_le (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ ((3 : ℝ) / 2))
    refine hmul.trans ?_
    have hsum_max : max ((s : ℝ) ^ ((1 : ℝ) / 10)) ((L : ℝ) ^ ((1 : ℝ) / 6)) ≤
        (s : ℝ) ^ ((1 : ℝ) / 10) + (L : ℝ) ^ ((1 : ℝ) / 6) :=
      max_le (by linarith [show (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) by positivity])
             (by linarith [show (0 : ℝ) ≤ (s : ℝ) ^ ((1 : ℝ) / 10) by positivity])
    calc (s : ℝ) ^ ((3 : ℝ) / 2) * max ((s : ℝ) ^ ((1 : ℝ) / 10)) ((L : ℝ) ^ ((1 : ℝ) / 6))
        ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * ((s : ℝ) ^ ((1 : ℝ) / 10) + (L : ℝ) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hsum_max (by positivity)
      _ = (s : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ ((1 : ℝ) / 10) + (L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2) := by ring
      _ = (s : ℝ) ^ ((8 : ℝ) / 5) + (L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add hs_pos]; norm_num
  -- Bound the `J_cut` sum using `ZahlThm18` + `sum_dyadic_three_le_H`.
  have hJcut_sum : ∑ j ∈ J_cut, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 ≤
      16 * hz18.C_Z * Real.sqrt κ1 * M_main (s : ℝ) (L : ℝ) := by
    have hterm : ∀ j ∈ J_cut, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 ≤
        4 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := by
      intro j _
      have hh3 : 3 ≤ hval j := by simp only [hval]; have := Nat.one_le_pow j 2 (by omega); omega
      have hcard_le : ((Bucket j).card : ℝ) ≤ hz18.C_Z * ((s : ℝ) / (hval j : ℝ)) ^ ((3 : ℝ) / 2) :=
        (by exact_mod_cast Finset.card_le_card (hB_sub_R j) : ((Bucket j).card : ℝ) ≤ ((Rich j).card : ℝ)).trans
          (hz18.rich_pencils_le U (hval j) hU_p2 hh3)
      have hh_pos : (0 : ℝ) < (hval j : ℝ) := by exact_mod_cast (by omega : 0 < hval j)
      have hsum_b : ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 ≤ ((Bucket j).card : ℝ) * (2 * (hval j : ℝ)) ^ 2 := by
        calc _ ≤ ∑ _P ∈ Bucket j, (2 * (hval j : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun P hP => pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast le_of_lt (Finset.mem_filter.mp hP).2.2.2) 2
          _ = _ := by simp
      refine hsum_b.trans ((mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)).trans ?_)
      have hdiv : ((s : ℝ) / (hval j : ℝ)) ^ ((3 : ℝ) / 2) * (2 * (hval j : ℝ)) ^ 2 =
          4 * (s : ℝ) ^ ((3 : ℝ) / 2) * (hval j : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.div_rpow (le_of_lt hs_pos) (le_of_lt hh_pos)]
        have hh2 : (hval j : ℝ) ^ (2 : ℕ) = (hval j : ℝ) ^ ((3 : ℝ) / 2) * (hval j : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hh_pos, ← Real.rpow_natCast]; norm_num
        have hne : (hval j : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hh_pos _)
        calc (s : ℝ) ^ ((3 : ℝ) / 2) / (hval j : ℝ) ^ ((3 : ℝ) / 2) * (2 * (hval j : ℝ)) ^ 2
            = 4 * (s : ℝ) ^ ((3 : ℝ) / 2) * ((hval j : ℝ) ^ (2 : ℕ) / (hval j : ℝ) ^ ((3 : ℝ) / 2)) := by ring
          _ = 4 * (s : ℝ) ^ ((3 : ℝ) / 2) * (hval j : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [hh2, mul_div_cancel_left₀ _ hne]
      have hh_cast : (hval j : ℝ) = 3 * (2 : ℝ) ^ j := by simp only [hval]; push_cast; ring
      rw [mul_assoc, hdiv, hh_cast]; ring_nf; rfl
    have hsub_cut : J_cut ⊆ J_cut.filter (fun j => 3 * (2 : ℝ) ^ j ≤ κ1 * H_0) :=
      fun j hj => Finset.mem_filter.mpr ⟨hj, hcut_le j hj⟩
    have hinv4 : 1 / (1 - (2 : ℝ) ^ (-((1 : ℝ) / 2))) ≤ 4 := by
      have h2 : (2 : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 3 / 4 := by
        have h1' : (2 : ℝ) ^ (-((1 : ℝ) / 2)) = (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← one_div (2 : ℝ)]
        rw [h1']
        have hsq : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤ (3 / 4 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) by positivity]
      rw [div_le_iff₀ (by linarith)]; linarith
    have hsum_dyad := sum_dyadic_three_le_H J_cut (α := (1 : ℝ) / 2) (H := κ1 * H_0) (by norm_num) (by positivity)
    have hM_ge : (s : ℝ) ^ ((8 : ℝ) / 5) + (L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2) ≤
        M_main (s : ℝ) (L : ℝ) := by
      unfold M_main
      have hlog : 0 ≤ Real.logb 2 (2 * (L : ℝ)) := by linarith [one_le_logb_two_mul hL_ge1]
      linarith [show (0 : ℝ) ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * Real.logb 2 (2 * (L : ℝ)) by positivity,
                show (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((4 : ℝ) / 3) by positivity]
    calc ∑ j ∈ J_cut, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2
        ≤ ∑ j ∈ J_cut, 4 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) :=
          Finset.sum_le_sum hterm
      _ = (4 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2)) * ∑ j ∈ J_cut, (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2)) *
            ∑ j ∈ J_cut.filter (fun j => 3 * (2 : ℝ) ^ j ≤ κ1 * H_0), (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_cut fun _ _ _ => by positivity) (by positivity)
      _ ≤ (4 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2)) *
            ((1 / (1 - (2 : ℝ) ^ (-((1 : ℝ) / 2)))) * (κ1 * H_0) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsum_dyad (by positivity)
      _ ≤ (4 * hz18.C_Z * (s : ℝ) ^ ((3 : ℝ) / 2)) * (4 * (κ1 * H_0) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv4 (by positivity)) (by positivity)
      _ = 16 * hz18.C_Z * Real.sqrt κ1 * ((s : ℝ) ^ ((3 : ℝ) / 2) * H_0 ^ ((1 : ℝ) / 2)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow]; ring
      _ ≤ 16 * hz18.C_Z * Real.sqrt κ1 * M_main (s : ℝ) (L : ℝ) :=
          mul_le_mul_of_nonneg_left (hH0_bound.trans hM_ge) (by positivity)
  -- 3b. Non-cutoff scales `J_ok`: apply Lemma 4 (`rudnev_lie_klein_rich_pencils`) + `ZahlThm18`!
  have hJok_sum : ∑ j ∈ J_ok, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 ≤
      24 * (2 * C_0 + hz18.C_Z) * M_main (s : ℝ) (L : ℝ) := by
    have hpt : ∀ j ∈ J_ok, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 ≤
        4 * (2 * C_0 + hz18.C_Z) *
          (min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
               ((s : ℝ) ^ 2 * (3 * (2 : ℝ) ^ j) ^ (-(2 : ℝ))) +
           (s : ℝ) ^ ((3 : ℝ) / 2) +
           min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
               (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ))) +
           min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
               ((L : ℝ) * (s : ℝ) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ)))) := by
      intro j hj
      have hj_main : j ∈ J_main := (Finset.mem_filter.mp hj).1
      have hsmall : C_0 * B_rich (s : ℝ) (L : ℝ) (hval j : ℝ) < c_0 * (p : ℝ) ^ 2 :=
        lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hnlin : 2 * C_0 * ((s : ℝ) / (hval j : ℝ)) < ((Rich j).card : ℝ) :=
        lt_of_not_ge (Finset.mem_filter.mp hj_main).2
      have hj_lt : j < J := Finset.mem_range.mp (Finset.mem_filter.mp hj_main).1
      have hh3 : 3 ≤ hval j := by simp only [hval]; have := Nat.one_le_pow j 2 (by omega); omega
      have hh3L : hval j ≤ 3 * L := by
        have h1 : 2 ^ j ≤ 2 ^ Nat.log 2 L := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
        simp only [hval]; omega
      have hrlk := rudnev_lie_klein_rich_pencils hp4 N T hT hz18 hz32 hrud U hU_sub hU_pos hU_p2
        (hval j) hh3 hh3L hsmall
      have hB_split : B_rich (s : ℝ) (L : ℝ) (hval j : ℝ) =
          P_main (s : ℝ) (L : ℝ) (hval j : ℝ) + (s : ℝ) / (hval j : ℝ) := by
        unfold B_rich P_main; ring
      rw [hB_split] at hrlk
      have hrlk' : ((Rich j).card : ℝ) ≤ C_0 * (P_main (s : ℝ) (L : ℝ) (hval j : ℝ) + (s : ℝ) / (hval j : ℝ)) := hrlk
      have hR_main : ((Rich j).card : ℝ) ≤ 2 * C_0 * P_main (s : ℝ) (L : ℝ) (hval j : ℝ) := by linarith only [hrlk', hnlin]
      have hR_zahl : ((Rich j).card : ℝ) ≤ hz18.C_Z * ((s : ℝ) / (hval j : ℝ)) ^ ((3 : ℝ) / 2) :=
        hz18.rich_pencils_le U (hval j) hU_p2 hh3
      let h : ℝ := 3 * (2 : ℝ) ^ j
      have hh_cast : (hval j : ℝ) = h := by simp only [hval, h]; push_cast; ring
      have hh_pos : 0 < h := by positivity
      have hR_min : ((Rich j).card : ℝ) ≤
          (2 * C_0 + hz18.C_Z) * min (((s : ℝ) / h) ^ ((3 : ℝ) / 2)) (P_main (s : ℝ) (L : ℝ) h) := by
        rw [← hh_cast, mul_min_of_nonneg _ _ (by positivity)]
        refine le_min ?_ ?_
        · exact hR_zahl.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        · exact hR_main.trans (mul_le_mul_of_nonneg_right (by linarith) (by unfold P_main; positivity))
      have hsum_b : ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2 ≤ ((Rich j).card : ℝ) * (4 * h ^ 2) := by
        have hcard_le : ((Bucket j).card : ℝ) ≤ ((Rich j).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (hB_sub_R j)
        calc ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2
            ≤ ∑ _P ∈ Bucket j, (2 * (hval j : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun P hP => pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast le_of_lt (Finset.mem_filter.mp hP).2.2.2) 2
          _ = ((Bucket j).card : ℝ) * (4 * h ^ 2) := by rw [hh_cast, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ((Rich j).card : ℝ) * (4 * h ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      refine hsum_b.trans ((mul_le_mul_of_nonneg_right hR_min (by positivity)).trans ?_)
      have hmin_add : ∀ A B₁ B₂ B₃ B₄ : ℝ, 0 ≤ A → 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ B₃ → 0 ≤ B₄ →
          min A (B₁ + B₂ + B₃ + B₄) ≤ min A B₁ + B₂ + min A B₃ + min A B₄ := by
        intro A B₁ B₂ B₃ B₄ hA h1 h2 h3 h4
        rcases le_total A B₁ with hAB1 | hB1A
        · rw [min_eq_left hAB1]; linarith [min_le_left A (B₁ + B₂ + B₃ + B₄), le_min hA h3, le_min hA h4]
        · rcases le_total A B₃ with hAB3 | hB3A
          · rw [min_eq_left hAB3]; linarith [min_le_left A (B₁ + B₂ + B₃ + B₄), le_min hA h1, le_min hA h4]
          · rcases le_total A B₄ with hAB4 | hB4A
            · rw [min_eq_left hAB4]; linarith [min_le_left A (B₁ + B₂ + B₃ + B₄), le_min hA h1, le_min hA h3]
            · rw [min_eq_right hB1A, min_eq_right hB3A, min_eq_right hB4A]
              exact min_le_right _ _
      have hrew_mul : min (((s : ℝ) / h) ^ ((3 : ℝ) / 2)) (P_main (s : ℝ) (L : ℝ) h) * h ^ 2 =
          min ((s : ℝ) ^ ((3 : ℝ) / 2) * h ^ ((1 : ℝ) / 2))
              ((s : ℝ) ^ 2 * h ^ (-(2 : ℝ)) + (s : ℝ) ^ ((3 : ℝ) / 2) +
                Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) * h ^ (-(1 : ℝ)) +
                (L : ℝ) * (s : ℝ) * h ^ (-(1 : ℝ))) := by
        rw [min_mul_of_nonneg _ _ (sq_nonneg h)]
        congr 1
        · rw [Real.div_rpow (le_of_lt hs_pos) (le_of_lt hh_pos)]
          have hh2 : h ^ (2 : ℕ) = h ^ ((3 : ℝ) / 2) * h ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hh_pos, ← Real.rpow_natCast]; norm_num
          have hne : h ^ ((3 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hh_pos _)
          calc (s : ℝ) ^ ((3 : ℝ) / 2) / h ^ ((3 : ℝ) / 2) * h ^ (2 : ℕ)
              = ((s : ℝ) ^ ((3 : ℝ) / 2) * h ^ ((1 : ℝ) / 2)) * (h ^ ((3 : ℝ) / 2) / h ^ ((3 : ℝ) / 2)) := by
                rw [hh2]; ring
            _ = (s : ℝ) ^ ((3 : ℝ) / 2) * h ^ ((1 : ℝ) / 2) := by rw [div_self hne, mul_one]
        · unfold P_main
          have hne : h ≠ 0 := ne_of_gt hh_pos
          have hm2 : h ^ (-(2 : ℝ)) = (h ^ (2 : ℕ))⁻¹ := by
            rw [Real.rpow_neg (le_of_lt hh_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hm1 : h ^ (-(1 : ℝ)) = h⁻¹ := by rw [Real.rpow_neg_one]
          rw [hm2, hm1]; field_simp [hne]
      calc (2 * C_0 + hz18.C_Z) * min (((s : ℝ) / h) ^ ((3 : ℝ) / 2)) (P_main (s : ℝ) (L : ℝ) h) * (4 * h ^ 2)
          = 4 * (2 * C_0 + hz18.C_Z) * (min (((s : ℝ) / h) ^ ((3 : ℝ) / 2)) (P_main (s : ℝ) (L : ℝ) h) * h ^ 2) := by ring
        _ = 4 * (2 * C_0 + hz18.C_Z) * _ := by rw [hrew_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (hmin_add _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity) (by positivity))
            (by positivity)
    -- Sum each of the 4 terms over `j ∈ J_ok` using `sum_dyadic_three_le_H` & `sum_dyadic_three_gt_H`.
    have hinv_half : 1 / (1 - (2 : ℝ) ^ (-((1 : ℝ) / 2))) ≤ 4 := by
      have h2 : (2 : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 3 / 4 := by
        have h1' : (2 : ℝ) ^ (-((1 : ℝ) / 2)) = (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← one_div (2 : ℝ)]
        rw [h1']
        have hsq : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤ (3 / 4 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) by positivity]
      rw [div_le_iff₀ (by linarith)]; linarith
    have hinv_one : 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))) = 2 := by rw [Real.rpow_neg_one]; norm_num
    have hinv_two : 1 / (1 - (2 : ℝ) ^ (-(2 : ℝ))) ≤ 2 := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]; norm_num
    have hS1 : ∑ j ∈ J_ok, min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
          ((s : ℝ) ^ 2 * (3 * (2 : ℝ) ^ j) ^ (-(2 : ℝ))) ≤ 6 * (s : ℝ) ^ ((8 : ℝ) / 5) := by
      let H1 := (s : ℝ) ^ ((1 : ℝ) / 5)
      rw [← Finset.sum_filter_add_sum_filter_not J_ok (fun j => 3 * (2 : ℝ) ^ j ≤ H1)]
      have ha : ∑ j ∈ J_ok.filter (fun j => 3 * (2 : ℝ) ^ j ≤ H1),
          min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
              ((s : ℝ) ^ 2 * (3 * (2 : ℝ) ^ j) ^ (-(2 : ℝ))) ≤ 4 * (s : ℝ) ^ ((8 : ℝ) / 5) := by
        calc _ ≤ ∑ j ∈ J_ok.filter (fun j => 3 * (2 : ℝ) ^ j ≤ H1),
                (s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) :=
              Finset.sum_le_sum fun _ _ => min_le_left _ _
          _ = (s : ℝ) ^ ((3 : ℝ) / 2) * ∑ j ∈ J_ok.filter (fun j => 3 * (2 : ℝ) ^ j ≤ H1),
                (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := (Finset.mul_sum _ _ _).symm
          _ ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * ((1 / (1 - (2 : ℝ) ^ (-((1 : ℝ) / 2)))) * H1 ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (sum_dyadic_three_le_H J_ok (α := (1 : ℝ) / 2) (by norm_num) (by positivity)) (by positivity)
          _ ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * (4 * H1 ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_half (by positivity)) (by positivity)
          _ = 4 * (s : ℝ) ^ ((8 : ℝ) / 5) := by
              simp only [H1]; rw [← Real.rpow_mul (le_of_lt hs_pos)]
              have : (s : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ ((1 : ℝ) / 5 * ((1 : ℝ) / 2)) = (s : ℝ) ^ ((8 : ℝ) / 5) := by
                rw [← Real.rpow_add hs_pos]; norm_num
              linarith
      have hb : ∑ j ∈ J_ok.filter (fun j => ¬ 3 * (2 : ℝ) ^ j ≤ H1),
          min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
              ((s : ℝ) ^ 2 * (3 * (2 : ℝ) ^ j) ^ (-(2 : ℝ))) ≤ 2 * (s : ℝ) ^ ((8 : ℝ) / 5) := by
        calc _ ≤ ∑ j ∈ J_ok.filter (fun j => ¬ 3 * (2 : ℝ) ^ j ≤ H1),
                (s : ℝ) ^ 2 * (3 * (2 : ℝ) ^ j) ^ (-(2 : ℝ)) :=
              Finset.sum_le_sum fun _ _ => min_le_right _ _
          _ = (s : ℝ) ^ 2 * ∑ j ∈ J_ok.filter (fun j => ¬ 3 * (2 : ℝ) ^ j ≤ H1),
                (3 * (2 : ℝ) ^ j) ^ (-(2 : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ (s : ℝ) ^ 2 * ((1 / (1 - (2 : ℝ) ^ (-(2 : ℝ)))) * H1 ^ (-(2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (sum_dyadic_three_gt_H J_ok (by norm_num) (by positivity)) (by positivity)
          _ ≤ (s : ℝ) ^ 2 * (2 * H1 ^ (-(2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_two (by positivity)) (by positivity)
          _ = 2 * (s : ℝ) ^ ((8 : ℝ) / 5) := by
              simp only [H1]; rw [← Real.rpow_mul (le_of_lt hs_pos), ← Real.rpow_natCast (s : ℝ) 2]
              have : (s : ℝ) ^ ((2 : ℕ) : ℝ) * (s : ℝ) ^ ((1 : ℝ) / 5 * -(2 : ℝ)) = (s : ℝ) ^ ((8 : ℝ) / 5) := by
                rw [← Real.rpow_add hs_pos]; norm_num
              linarith
      linarith
    have hS2 : ∑ _j ∈ J_ok, (s : ℝ) ^ ((3 : ℝ) / 2) ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * Real.logb 2 (2 * (L : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : (J_ok.card : ℝ) ≤ Real.logb 2 (2 * (L : ℝ)) := by
        have h1 : J_ok.card ≤ J := ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
        have h2 : (J_ok.card : ℝ) ≤ (Nat.log 2 L : ℝ) + 1 := by
          have : (J_ok.card : ℝ) ≤ (J : ℝ) := by exact_mod_cast h1
          simpa [J] using this
        exact h2.trans (nat_log_add_one_le_logb hL_pos_nat)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard (by positivity)
    have hS3 : ∑ j ∈ J_ok, min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
          (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ))) ≤
          6 * ((L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2)) := by
      let H3 := (L : ℝ) ^ ((1 : ℝ) / 3)
      rw [← Finset.sum_filter_add_sum_filter_not J_ok (fun j => 3 * (2 : ℝ) ^ j ≤ H3)]
      have ha : ∑ j ∈ J_ok.filter (fun j => 3 * (2 : ℝ) ^ j ≤ H3),
          min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
              (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ))) ≤
          4 * ((L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2)) := by
        calc _ ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * ∑ j ∈ J_ok.filter (fun j => 3 * (2 : ℝ) ^ j ≤ H3),
                (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => min_le_left _ _
          _ ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * (4 * H3 ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left
                ((sum_dyadic_three_le_H J_ok (α := (1 : ℝ) / 2) (by norm_num) (by positivity)).trans
                  (mul_le_mul_of_nonneg_right hinv_half (by positivity))) (by positivity)
          _ = 4 * ((L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2)) := by
              simp only [H3]; rw [← Real.rpow_mul (le_of_lt hL_pos)]; norm_num; ring
      have hb : ∑ j ∈ J_ok.filter (fun j => ¬ 3 * (2 : ℝ) ^ j ≤ H3),
          min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
              (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ))) ≤
          2 * ((L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2)) := by
        calc _ ≤ (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2)) *
                ∑ j ∈ J_ok.filter (fun j => ¬ 3 * (2 : ℝ) ^ j ≤ H3), (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => min_le_right _ _
          _ ≤ (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2)) * (2 * H3 ^ (-(1 : ℝ))) := by
              have h1 := sum_dyadic_three_gt_H J_ok (β := 1) (H := H3) (by norm_num) (by positivity)
              rw [hinv_one] at h1
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * ((L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2)) := by
              simp only [H3]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hL_pos)]
              have hL16 : (L : ℝ) ^ ((1 : ℝ) / 2) * (L : ℝ) ^ ((1 : ℝ) / 3 * -(1 : ℝ)) = (L : ℝ) ^ ((1 : ℝ) / 6) := by
                rw [← Real.rpow_add hL_pos]; norm_num
              calc (L : ℝ) ^ ((1 : ℝ) / 2) * (s : ℝ) ^ ((3 : ℝ) / 2) * (2 * (L : ℝ) ^ ((1 : ℝ) / 3 * -(1 : ℝ)))
                  = 2 * ((L : ℝ) ^ ((1 : ℝ) / 2) * (L : ℝ) ^ ((1 : ℝ) / 3 * -(1 : ℝ))) * (s : ℝ) ^ ((3 : ℝ) / 2) := by ring
                _ = 2 * ((L : ℝ) ^ ((1 : ℝ) / 6) * (s : ℝ) ^ ((3 : ℝ) / 2)) := by rw [hL16]; ring
      linarith
    have hS4 : ∑ j ∈ J_ok, min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
          ((L : ℝ) * (s : ℝ) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ))) ≤
          6 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((4 : ℝ) / 3)) := by
      let H4 := (L : ℝ) ^ ((2 : ℝ) / 3) * (s : ℝ) ^ (-(1 : ℝ) / 3)
      rw [← Finset.sum_filter_add_sum_filter_not J_ok (fun j => 3 * (2 : ℝ) ^ j ≤ H4)]
      have ha : ∑ j ∈ J_ok.filter (fun j => 3 * (2 : ℝ) ^ j ≤ H4),
          min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
              ((L : ℝ) * (s : ℝ) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ))) ≤
          4 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((4 : ℝ) / 3)) := by
        calc _ ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * ∑ j ∈ J_ok.filter (fun j => 3 * (2 : ℝ) ^ j ≤ H4),
                (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => min_le_left _ _
          _ ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * (4 * H4 ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left
                ((sum_dyadic_three_le_H J_ok (α := (1 : ℝ) / 2) (by norm_num) (by positivity)).trans
                  (mul_le_mul_of_nonneg_right hinv_half (by positivity))) (by positivity)
          _ = 4 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((4 : ℝ) / 3)) := by
              simp only [H4]
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hL_pos),
                ← Real.rpow_mul (le_of_lt hs_pos)]
              have : (s : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ (-(1 : ℝ) / 3 * ((1 : ℝ) / 2)) = (s : ℝ) ^ ((4 : ℝ) / 3) := by
                rw [← Real.rpow_add hs_pos]; norm_num
              have hL13 : (L : ℝ) ^ ((2 : ℝ) / 3 * ((1 : ℝ) / 2)) = (L : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
              rw [hL13]
              calc (s : ℝ) ^ ((3 : ℝ) / 2) * (4 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ (-(1 : ℝ) / 3 * ((1 : ℝ) / 2))))
                  = 4 * ((L : ℝ) ^ ((1 : ℝ) / 3) * ((s : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ (-(1 : ℝ) / 3 * ((1 : ℝ) / 2)))) := by ring
                _ = 4 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((4 : ℝ) / 3)) := by rw [this]
      have hb : ∑ j ∈ J_ok.filter (fun j => ¬ 3 * (2 : ℝ) ^ j ≤ H4),
          min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
              ((L : ℝ) * (s : ℝ) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ))) ≤
          2 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((4 : ℝ) / 3)) := by
        calc _ ≤ ((L : ℝ) * (s : ℝ)) *
                ∑ j ∈ J_ok.filter (fun j => ¬ 3 * (2 : ℝ) ^ j ≤ H4), (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => min_le_right _ _
          _ ≤ ((L : ℝ) * (s : ℝ)) * (2 * H4 ^ (-(1 : ℝ))) := by
              have h1 := sum_dyadic_three_gt_H J_ok (β := 1) (H := H4) (by norm_num) (by positivity)
              rw [hinv_one] at h1
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((4 : ℝ) / 3)) := by
              simp only [H4]
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hL_pos),
                ← Real.rpow_mul (le_of_lt hs_pos)]
              have hL1 : (L : ℝ) * (L : ℝ) ^ ((2 : ℝ) / 3 * -(1 : ℝ)) = (L : ℝ) ^ ((1 : ℝ) / 3) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (L : ℝ)]
                rw [← Real.rpow_add hL_pos]; norm_num
              have hs1 : (s : ℝ) * (s : ℝ) ^ (-(1 : ℝ) / 3 * -(1 : ℝ)) = (s : ℝ) ^ ((4 : ℝ) / 3) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (s : ℝ)]
                rw [← Real.rpow_add hs_pos]; norm_num
              calc (L : ℝ) * (s : ℝ) * (2 * ((L : ℝ) ^ ((2 : ℝ) / 3 * -(1 : ℝ)) * (s : ℝ) ^ (-(1 : ℝ) / 3 * -(1 : ℝ))))
                  = 2 * (((L : ℝ) * (L : ℝ) ^ ((2 : ℝ) / 3 * -(1 : ℝ))) * ((s : ℝ) * (s : ℝ) ^ (-(1 : ℝ) / 3 * -(1 : ℝ)))) := by ring
                _ = 2 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (s : ℝ) ^ ((4 : ℝ) / 3)) := by rw [hL1, hs1]
      linarith
    have hsum_all := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum_all
    simp_rw [Finset.sum_add_distrib] at hsum_all
    have h6M : (∑ j ∈ J_ok, min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
            ((s : ℝ) ^ 2 * (3 * (2 : ℝ) ^ j) ^ (-(2 : ℝ)))) +
        (∑ _j ∈ J_ok, (s : ℝ) ^ ((3 : ℝ) / 2)) +
        (∑ j ∈ J_ok, min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
            (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ)))) +
        (∑ j ∈ J_ok, min ((s : ℝ) ^ ((3 : ℝ) / 2) * (3 * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))
            ((L : ℝ) * (s : ℝ) * (3 * (2 : ℝ) ^ j) ^ (-(1 : ℝ)))) ≤ 6 * M_main (s : ℝ) (L : ℝ) := by
      unfold M_main
      have hlog : 0 ≤ Real.logb 2 (2 * (L : ℝ)) := by linarith [one_le_logb_two_mul hL_ge1]
      linarith [show (0 : ℝ) ≤ (s : ℝ) ^ ((3 : ℝ) / 2) * Real.logb 2 (2 * (L : ℝ)) by positivity]
    calc ∑ j ∈ J_ok, ∑ P ∈ Bucket j, ((P ∩ U).card : ℝ) ^ 2
        ≤ 4 * (2 * C_0 + hz18.C_Z) * (6 * M_main (s : ℝ) (L : ℝ)) :=
          hsum_all.trans (mul_le_mul_of_nonneg_left h6M (by positivity))
      _ = 24 * (2 * C_0 + hz18.C_Z) * M_main (s : ℝ) (L : ℝ) := by ring
  -- Combine `hJcut_sum` and `hJok_sum`, using `√κ1 ≤ √(10 C_0 / c_R) + 1`.
  have hsqrt_κ1 : Real.sqrt κ1 ≤ Real.sqrt (10 * C_0 / hrud.c_R) + 1 := by
    have hκ_eq : κ = 10 * C_0 / hrud.c_R := by simp only [κ, c_0]; ring
    rcases le_total 1 κ with h | h
    · rw [show κ1 = κ by exact max_eq_right h, hκ_eq]; linarith
    · rw [show κ1 = 1 by exact max_eq_left h, Real.sqrt_one]
      linarith [Real.sqrt_nonneg (10 * C_0 / hrud.c_R)]
  have hM_nn : 0 ≤ M_main (s : ℝ) (L : ℝ) := by
    unfold M_main
    have hlog : 0 ≤ Real.logb 2 (2 * (L : ℝ)) := by linarith [one_le_logb_two_mul hL_ge1]
    positivity
  have hmain_tot : ∑ P ∈ P_main_set, ((P ∩ U).card : ℝ) ^ 2 ≤ C_main * M_main (s : ℝ) (L : ℝ) := by
    have hcoef : 16 * hz18.C_Z * Real.sqrt κ1 + 24 * (2 * C_0 + hz18.C_Z) ≤ C_main := by
      simp only [C_main]; nlinarith
    calc ∑ P ∈ P_main_set, ((P ∩ U).card : ℝ) ^ 2
        ≤ (16 * hz18.C_Z * Real.sqrt κ1 + 24 * (2 * C_0 + hz18.C_Z)) * M_main (s : ℝ) (L : ℝ) := by
          linarith [hmain_split, hJcut_sum, hJok_sum]
      _ ≤ C_main * M_main (s : ℝ) (L : ℝ) := mul_le_mul_of_nonneg_right hcoef hM_nn
  exact ⟨P_lin, P_main_set, hcover, hlin1, hlin2, hmain_tot⟩

/-- Weighted AM–GM / case split (`main.tex` §4.1 end):
for `k ≥ 1` and `L ≥ 1`, `f_main k L ≤ 20 * (k^{3/5} + L)`. -/
lemma f_main_le_k35_add_L {k L : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L) :
    f_main k L ≤ 20 * (k ^ ((3 : ℝ) / 5) + L) := by
  unfold f_main
  have hk_pos : 0 < k := by linarith
  have hL_pos : 0 < L := by linarith
  -- Term 2: `k^{1/2} * log₂(2L) ≤ 16 * (k^{3/5} + L)`.
  have ht2 : k ^ ((1 : ℝ) / 2) * Real.logb 2 (2 * L) ≤ 16 * (k ^ ((3 : ℝ) / 5) + L) := by
    have hlog_le : ∀ x : ℝ, 1 ≤ x → Real.logb 2 (2 * x) ≤ 16 * x ^ ((1 : ℝ) / 10) := by
      intro x hx
      have hx_pos : 0 < x := by linarith
      have hln : Real.log (2 * x) ≤ 10 * (2 * x) ^ ((1 : ℝ) / 10) := by
        have h1 : Real.log ((2 * x) ^ ((1 : ℝ) / 10)) ≤ (2 * x) ^ ((1 : ℝ) / 10) := by
          have hpos : 0 < (2 * x) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos (by linarith) ((1 : ℝ) / 10)
          linarith [Real.log_le_sub_one_of_pos hpos]
        rw [Real.log_rpow (by linarith)] at h1; linarith
      have hln2 : (69 / 100 : ℝ) ≤ Real.log 2 := by
        have h2 := Real.log_two_gt_d9; linarith
      have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 11 / 10 := by
        have h10 : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ (11 / 10 : ℝ) ^ (10 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 11 / 10) (by norm_num : 10 ≠ 0)
        linarith
      rw [Real.logb, div_le_iff₀ (by linarith : 0 < Real.log 2)]
      calc Real.log (2 * x) ≤ 10 * (2 * x) ^ ((1 : ℝ) / 10) := hln
        _ = 10 * ((2 : ℝ) ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10)) := by
            rw [Real.mul_rpow (by norm_num) (le_of_lt hx_pos)]
        _ ≤ 10 * ((11 / 10 : ℝ) * x ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2pow (by positivity)) (by norm_num)
        _ = 11 * x ^ ((1 : ℝ) / 10) := by ring
        _ ≤ 16 * x ^ ((1 : ℝ) / 10) * Real.log 2 := by
            have : (0 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by positivity
            nlinarith
    by_cases hLk : L ≤ k
    · have hlogL : Real.logb 2 (2 * L) ≤ Real.logb 2 (2 * k) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      calc k ^ ((1 : ℝ) / 2) * Real.logb 2 (2 * L)
          ≤ k ^ ((1 : ℝ) / 2) * (16 * k ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left (hlogL.trans (hlog_le k hk)) (by positivity)
        _ = 16 * k ^ ((3 : ℝ) / 5) := by
            rw [← mul_assoc, mul_comm (k ^ ((1 : ℝ) / 2)) 16, mul_assoc, ← Real.rpow_add hk_pos]; norm_num
        _ ≤ 16 * (k ^ ((3 : ℝ) / 5) + L) := by linarith
    · push Not at hLk
      have hkL : k ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (le_of_lt hk_pos) (le_of_lt hLk) (by norm_num)
      calc k ^ ((1 : ℝ) / 2) * Real.logb 2 (2 * L)
          ≤ L ^ ((1 : ℝ) / 2) * (16 * L ^ ((1 : ℝ) / 10)) :=
            mul_le_mul hkL (hlog_le L hL) (by linarith [one_le_logb_two_mul hL]) (by positivity)
        _ = 16 * L ^ ((3 : ℝ) / 5) := by
            rw [← mul_assoc, mul_comm (L ^ ((1 : ℝ) / 2)) 16, mul_assoc, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ 16 * L := by
            have : L ^ ((3 : ℝ) / 5) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
            rw [Real.rpow_one] at this; linarith
        _ ≤ 16 * (k ^ ((3 : ℝ) / 5) + L) := by linarith [show (0 : ℝ) ≤ k ^ ((3 : ℝ) / 5) by positivity]
  -- Term 3: `L^{1/6} * k^{1/2} ≤ L + k^{3/5}` (weighted AM–GM via `L^{1/6} * (k^{3/5})^{5/6} ≤ max(L, k^{3/5})`).
  have ht3 : L ^ ((1 : ℝ) / 6) * k ^ ((1 : ℝ) / 2) ≤ k ^ ((3 : ℝ) / 5) + L := by
    let M := max (k ^ ((3 : ℝ) / 5)) L
    have hL_M : L ≤ M := le_max_right _ _
    have hk_M : k ^ ((3 : ℝ) / 5) ≤ M := le_max_left _ _
    have hM_nn : 0 ≤ M := le_trans (le_of_lt hL_pos) hL_M
    have hk12 : k ^ ((1 : ℝ) / 2) = (k ^ ((3 : ℝ) / 5)) ^ ((5 : ℝ) / 6) := by
      rw [← Real.rpow_mul (le_of_lt hk_pos)]; norm_num
    calc L ^ ((1 : ℝ) / 6) * k ^ ((1 : ℝ) / 2)
        = L ^ ((1 : ℝ) / 6) * (k ^ ((3 : ℝ) / 5)) ^ ((5 : ℝ) / 6) := by rw [hk12]
      _ ≤ M ^ ((1 : ℝ) / 6) * M ^ ((5 : ℝ) / 6) :=
          mul_le_mul (Real.rpow_le_rpow (le_of_lt hL_pos) hL_M (by norm_num))
            (Real.rpow_le_rpow (by positivity) hk_M (by norm_num)) (by positivity) (by positivity)
      _ = M := by
          rw [← Real.rpow_add (lt_of_lt_of_le hL_pos hL_M)]; norm_num
      _ ≤ k ^ ((3 : ℝ) / 5) + L := max_le (by linarith) (by linarith [show (0 : ℝ) ≤ k ^ ((3 : ℝ) / 5) by positivity])
  -- Term 4: `L^{1/3} * k^{1/3} ≤ k^{3/5} + L`.
  have ht4 : L ^ ((1 : ℝ) / 3) * k ^ ((1 : ℝ) / 3) ≤ k ^ ((3 : ℝ) / 5) + L := by
    let M := max (k ^ ((3 : ℝ) / 5)) L
    have hL_M : L ≤ M := le_max_right _ _
    have hk_M : k ^ ((3 : ℝ) / 5) ≤ M := le_max_left _ _
    have hk13 : k ^ ((1 : ℝ) / 3) ≤ (k ^ ((3 : ℝ) / 5)) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul (le_of_lt hk_pos)]
      exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    calc L ^ ((1 : ℝ) / 3) * k ^ ((1 : ℝ) / 3)
        ≤ M ^ ((1 : ℝ) / 3) * M ^ ((2 : ℝ) / 3) :=
          mul_le_mul (Real.rpow_le_rpow (le_of_lt hL_pos) hL_M (by norm_num))
            (hk13.trans (Real.rpow_le_rpow (by positivity) hk_M (by norm_num)))
            (by positivity) (by positivity)
      _ = M := by rw [← Real.rpow_add (lt_of_lt_of_le hL_pos hL_M)]; norm_num
      _ ≤ k ^ ((3 : ℝ) / 5) + L := max_le (by linarith) (by linarith [show (0 : ℝ) ≤ k ^ ((3 : ℝ) / 5) by positivity])
  linarith [show (0 : ℝ) ≤ k ^ ((3 : ℝ) / 5) by positivity]

/-- Explicit constant for Branch 2 depending only on `C_Z, C_1, C_R, c_R`. -/
noncomputable def branch2Const (C_Z C_1 C_R c_R : ℝ) : ℝ :=
  let C_0 := rudnevC0 C_Z C_1 C_R
  let K_peel := 120 * C_Z + 24 * C_1 ^ 2 + 18
  let C_main := 16 * C_Z * Real.sqrt (10 * C_0 / c_R) + 48 * (2 * C_0 + C_Z)
  let K_b2 := K_peel + 12 * C_0 + C_main + 48 * C_0 + 1
  2000 * K_b2

set_option maxHeartbeats 4000000 in
/-- Branch 2 spectral bound (`main.tex` §4.1):
For `1 ≤ k ≤ p^{5/3}` and `S ⊆ V'_T` with `1 ≤ |S| ≤ k`,
`λ_max(A_S) ≤ branch2Const * (√(k log₂(2k)) + k^{3/5} + L log₂(2L))`. -/
theorem branch2_spectral_bound [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (hz18 : ZahlThm18 p) (hz32 : ZahlLem32 p) (hrud : RudnevThm1 p)
    {k : ℕ} (hk : 1 ≤ k) (hkp53 : (k : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3))
    (S : Finset (VPrimeT N T)) (hSne : S.Nonempty) (hSk : S.card ≤ k) :
    maxRayleigh (voSubAdj (VPrimeT N T)) S ≤
      branch2Const hz18.C_Z hz32.C_1 hrud.C_R hrud.c_R *
        (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
          (k : ℝ) ^ ((3 : ℝ) / 5) + (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ))) := by
  set L := T.card
  have hL_pos_nat : 1 ≤ L := Finset.Nonempty.card_pos hT
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos_nat
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp3 : 3 ≤ p := p_ge_three_of_mod_four hp4
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hkp2 : k ≤ p ^ 2 := by
    have h1 : (k : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) :=
      hkp53.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num))
    exact_mod_cast h1
  let C_0 := rudnevC0 hz18.C_Z hz32.C_1 hrud.C_R
  let K_peel := 120 * hz18.C_Z + 24 * hz32.C_1 ^ 2 + 18
  let C_main := 16 * hz18.C_Z * Real.sqrt (10 * C_0 / hrud.c_R) + 48 * (2 * C_0 + hz18.C_Z)
  let K_b2 := K_peel + 12 * C_0 + C_main + 48 * C_0 + 1
  have hC0_ge2 : 2 ≤ C_0 := le_max_left _ _
  have hCZ_nn : 0 ≤ hz18.C_Z := le_of_lt hz18.hCZ_pos
  have hC1_ge : 1 ≤ hz32.C_1 := hz32.hC1_ge
  have hKp_ge : 1 ≤ K_peel := by simp only [K_peel]; nlinarith
  have hCmain_nn : 0 ≤ C_main := by simp only [C_main]; positivity
  have hKb2_pos : 0 < K_b2 := by simp only [K_b2]; linarith
  refine csSup_le (nonempty_rayleighSet (voSubAdj (VPrimeT N T)) hSne) ?_
  rintro r ⟨x, hx_supp, hx_norm, rfl⟩
  let y : VPrimeT N T → ℝ := fun v => |x v|
  have hy_supp : vecSupport y ⊆ S := by rwa [vecSupport_abs]
  have hy_nn : ∀ v, 0 ≤ y v := fun v => abs_nonneg _
  have hy_norm : l2NormSq y = 1 := l2NormSq_abs x ▸ hx_norm
  have hxy : quadForm (voSubAdj (VPrimeT N T)) x ≤ quadForm (voSubAdj (VPrimeT N T)) y := by
    calc quadForm (voSubAdj (VPrimeT N T)) x
        ≤ |quadForm (voSubAdj (VPrimeT N T)) x| := le_abs_self _
      _ ≤ quadForm (absMatrix (voSubAdj (VPrimeT N T))) y := abs_quadForm_le_absMatrix _ x
      _ = quadForm (voSubAdj (VPrimeT N T)) y := by
          congr 1; ext u v; simp [absMatrix, voSubAdj, voAdjMat]; split_ifs <;> simp
  refine hxy.trans ?_
  let m := Nat.log 2 S.card
  obtain ⟨B, u, hB_sub, hB_card, hu_nn, hu_norm, hdyad⟩ :=
    dyadic_block_reduction (VPrimeT N T) S hSne hy_supp hy_nn hy_norm
  have h2m_le_k : 2 ^ m ≤ k := (Nat.pow_log_le_self 2 (Nat.ne_of_gt hSne.card_pos)).trans hSk
  have hm_le_logk : m ≤ Nat.log 2 k := Nat.log_mono_right hSk
  have hlogL_ge1 : 1 ≤ Real.logb 2 (2 * (L : ℝ)) := one_le_logb_two_mul hL_ge1
  have hf_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ f_main s (L : ℝ) := fun s hs => by
    unfold f_main; positivity
  -- Define symmetric matrices `W1` and `W2 = W2a + W2b + W2c` on `Fin (m + 1)`.
  let W1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    (L : ℝ) * Real.logb 2 (2 * (L : ℝ)) *
      Real.sqrt (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) / max ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1))
  let W2a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    Real.sqrt ((2 : ℝ) ^ (max i.1 j.1))
  let W2b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    Real.sqrt (f_main ((2 : ℝ) ^ i.1) (L : ℝ) * f_main ((2 : ℝ) ^ j.1) (L : ℝ))
  let W2c : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    Real.sqrt ((L : ℝ) * f_main (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)) (L : ℝ))
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := K_b2 • (W1 + (W2a + W2b + W2c))
  -- Verify entrywise domination `E(B i, B j) / √(2^i · 2^j) ≤ W i j`.
  have hdom : ∀ i j : Fin (m + 1),
      (E_ordered (B i) (B j) : ℝ) / Real.sqrt (((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1)) ≤ W i j := by
    intro i j
    set a := 2 ^ (min i.1 j.1)
    set b := 2 ^ (max i.1 j.1)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hab : a ≤ b := Nat.pow_le_pow_right (by omega) min_le_max
    have hbp2 : b ≤ p ^ 2 := by
      have : max i.1 j.1 ≤ m := max_le (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)
      exact (Nat.pow_le_pow_right (by omega) this).trans (h2m_le_k.trans hkp2)
    have hprod_eq : ((2 : ℝ) ^ i.1) * ((2 : ℝ) ^ j.1) = (a : ℝ) * (b : ℝ) := by
      rcases le_total i.1 j.1 with h | h <;>
        simp [a, b, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
    -- Helper: bound `E_ordered X Y` for any `X, Y ⊆ V'_T` with `|X| ≤ a`, `|Y| ≤ b`, `a ≤ b ≤ k`.
    have hpair : ∀ (X Y : Finset (F4 p)), X ⊆ VPrimeT N T → Y ⊆ VPrimeT N T →
        X.card ≤ a → Y.card ≤ b →
        (E_ordered X Y : ℝ) ≤
          K_peel * ((b : ℝ) * Real.sqrt (a : ℝ) + (L : ℝ) * (a : ℝ)) +
          12 * C_0 * (L : ℝ) * (a : ℝ) * Real.logb 2 (2 * (L : ℝ)) +
          C_main * Real.sqrt (M_main (a : ℝ) (L : ℝ) * M_main (b : ℝ) (L : ℝ)) +
          Real.sqrt (C_main * M_main (a : ℝ) (L : ℝ) * (48 * C_0 * (L : ℝ) * (b : ℝ))) := by
      intro X Y hX_sub hY_sub hXa hYb
      have hElow := asymmetric_conic_peeling hp4 N T hT hz18 hz32 X Y hX_sub hY_sub hXa hYb hab hbp2
      refine (E_ordered_le_E_low_add_ge3 X Y).trans ?_
      -- If `X = ∅` or `Y = ∅`, the `≥ 3` sum is 0.
      by_cases hX0 : X.card = 0
      · have hempty : Finset.univ.filter (fun P : Finset (F4 p) =>
            IsPencil P ∧ 3 ≤ (P ∩ X).card ∧ 3 ≤ (P ∩ Y).card) = ∅ := by
          ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, h3, _⟩
          have : (P ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right; omega
        rw [hempty, Finset.sum_empty, add_zero]
        have h1 : 0 ≤ 12 * C_0 * (L : ℝ) * (a : ℝ) * Real.logb 2 (2 * (L : ℝ)) := by positivity
        have h2 : 0 ≤ C_main * Real.sqrt (M_main (a : ℝ) (L : ℝ) * M_main (b : ℝ) (L : ℝ)) := by positivity
        have h3 : 0 ≤ Real.sqrt (C_main * M_main (a : ℝ) (L : ℝ) * (48 * C_0 * (L : ℝ) * (b : ℝ))) := by positivity
        linarith
      by_cases hY0 : Y.card = 0
      · have hempty : Finset.univ.filter (fun P : Finset (F4 p) =>
            IsPencil P ∧ 3 ≤ (P ∩ X).card ∧ 3 ≤ (P ∩ Y).card) = ∅ := by
          ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, h3⟩
          have : (P ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right; omega
        rw [hempty, Finset.sum_empty, add_zero]
        have h1 : 0 ≤ 12 * C_0 * (L : ℝ) * (a : ℝ) * Real.logb 2 (2 * (L : ℝ)) := by positivity
        have h2 : 0 ≤ C_main * Real.sqrt (M_main (a : ℝ) (L : ℝ) * M_main (b : ℝ) (L : ℝ)) := by positivity
        have h3 : 0 ≤ Real.sqrt (C_main * M_main (a : ℝ) (L : ℝ) * (48 * C_0 * (L : ℝ) * (b : ℝ))) := by positivity
        linarith
      have hXp53 : (X.card : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) := by
        have h1 : X.card ≤ k := (hXa.trans hab).trans
          ((Nat.pow_le_pow_right (by omega) (max_le (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2))).trans h2m_le_k)
        exact (by exact_mod_cast h1 : (X.card : ℝ) ≤ (k : ℝ)).trans hkp53
      have hYp53 : (Y.card : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3) := by
        have h1 : Y.card ≤ k := hYb.trans
          ((Nat.pow_le_pow_right (by omega) (max_le (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2))).trans h2m_le_k)
        exact (by exact_mod_cast h1 : (Y.card : ℝ) ≤ (k : ℝ)).trans hkp53
      obtain ⟨PlX, PmX, hcovX, hlin1X, _, hmainX⟩ :=
        branch2_pencil_moments hp4 N T hT hz18 hz32 hrud X hX_sub (by omega) hXp53
      obtain ⟨PlY, PmY, hcovY, _, hlin2Y, hmainY⟩ :=
        branch2_pencil_moments hp4 N T hT hz18 hz32 hrud Y hY_sub (by omega) hYp53
      let Hi := Finset.univ.filter (fun P : Finset (F4 p) =>
        IsPencil P ∧ 3 ≤ (P ∩ X).card ∧ 3 ≤ (P ∩ Y).card)
      have hHi_sub : Hi ⊆ (Hi ∩ PlX) ∪ ((Hi ∩ (PmX ∩ PmY)) ∪ (Hi ∩ (PmX ∩ PlY))) := by
        intro P hP
        have h := (Finset.mem_filter.mp hP).2
        have hPX : P ∈ PlX ∪ PmX := hcovX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩)
        have hPY : P ∈ PlY ∪ PmY := hcovY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.2⟩)
        rcases Finset.mem_union.mp hPX with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hP, h1⟩)
        · rcases Finset.mem_union.mp hPY with h3 | h4
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hP, Finset.mem_inter.mpr ⟨h2, h3⟩⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hP, Finset.mem_inter.mpr ⟨h2, h4⟩⟩))
      have hM_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → M_main x (L : ℝ) ≤ M_main y (L : ℝ) := by
        intro x y hx hxy; unfold M_main
        have h1 := Real.rpow_le_rpow hx hxy (by norm_num : (0 : ℝ) ≤ 8 / 5)
        have h2 := Real.rpow_le_rpow hx hxy (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have h3 := Real.rpow_le_rpow hx hxy (by norm_num : (0 : ℝ) ≤ 4 / 3)
        have hlog_nn : 0 ≤ Real.logb 2 (2 * (L : ℝ)) := by linarith
        nlinarith [show (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) by positivity,
                   show (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) by positivity]
      have hMX_le : M_main (X.card : ℝ) (L : ℝ) ≤ M_main (a : ℝ) (L : ℝ) :=
        hM_mono (Nat.cast_nonneg _) (by exact_mod_cast hXa)
      have hMY_le : M_main (Y.card : ℝ) (L : ℝ) ≤ M_main (b : ℝ) (L : ℝ) :=
        hM_mono (Nat.cast_nonneg _) (by exact_mod_cast hYb)
      have hpart1 : ∑ P ∈ Hi ∩ PlX, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) ≤
          12 * C_0 * (L : ℝ) * (a : ℝ) * Real.logb 2 (2 * (L : ℝ)) := by
        calc ∑ P ∈ Hi ∩ PlX, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ)
            ≤ ∑ P ∈ Hi ∩ PlX, ((P ∩ X).card : ℝ) * (3 * (L : ℝ)) := by
              refine Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hPen : IsPencil P := (Finset.mem_filter.mp (Finset.mem_inter.mp hP).1).2.1
              rcases hPen with ⟨u₀, d, hd0, _, rfl⟩
              have hle3L : (Finset.univ.image (fun t : ZMod p => u₀ + t • d) ∩ Y).card ≤ 3 * L :=
                (Finset.card_le_card (Finset.inter_subset_inter_left hY_sub)).trans
                  (card_affine_line_image_inter_VPrimeT_le N T u₀ d hd0)
              exact_mod_cast hle3L
          _ = (3 * (L : ℝ)) * ∑ P ∈ Hi ∩ PlX, ((P ∩ X).card : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ ≤ (3 * (L : ℝ)) * ∑ P ∈ PlX, ((P ∩ X).card : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => Nat.cast_nonneg _)
                (by positivity)
          _ ≤ (3 * (L : ℝ)) * (4 * C_0 * (X.card : ℝ) * Real.logb 2 (2 * (L : ℝ))) :=
              mul_le_mul_of_nonneg_left hlin1X (by positivity)
          _ ≤ (3 * (L : ℝ)) * (4 * C_0 * (a : ℝ) * Real.logb 2 (2 * (L : ℝ))) := by
              have hXa_r : (X.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hXa
              have hlogL : 0 ≤ Real.logb 2 (2 * (L : ℝ)) := by linarith [one_le_logb_two_mul hL_ge1]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXa_r (by positivity)) hlogL)
                (by positivity)
          _ = 12 * C_0 * (L : ℝ) * (a : ℝ) * Real.logb 2 (2 * (L : ℝ)) := by ring
      have hcs_aux : ∀ (F : Finset (Finset (F4 p))) (A B : ℝ), 0 ≤ A → 0 ≤ B →
          ∑ P ∈ F, ((P ∩ X).card : ℝ) ^ 2 ≤ A → ∑ P ∈ F, ((P ∩ Y).card : ℝ) ^ 2 ≤ B →
          ∑ P ∈ F, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) ≤ Real.sqrt (A * B) := by
        intro F A B hA hB hSA hSB
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := F)
          (f := fun P => ((P ∩ X).card : ℝ)) (g := fun P => ((P ∩ Y).card : ℝ))
        have hsq : (∑ P ∈ F, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ)) ^ 2 ≤ (Real.sqrt (A * B)) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hA hB)]
          exact hcs.trans (mul_le_mul hSA hSB (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA)
        have hnn : 0 ≤ ∑ P ∈ F, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        nlinarith [Real.sqrt_nonneg (A * B)]
      have hpart2 : ∑ P ∈ Hi ∩ (PmX ∩ PmY), ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) ≤
          C_main * Real.sqrt (M_main (a : ℝ) (L : ℝ) * M_main (b : ℝ) (L : ℝ)) := by
        have h1 := hcs_aux (Hi ∩ (PmX ∩ PmY)) (C_main * M_main (a : ℝ) (L : ℝ)) (C_main * M_main (b : ℝ) (L : ℝ))
          (mul_nonneg hCmain_nn (by unfold M_main; positivity))
          (mul_nonneg hCmain_nn (by unfold M_main; positivity))
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right.trans Finset.inter_subset_left)
            fun _ _ _ => sq_nonneg _).trans (hmainX.trans (mul_le_mul_of_nonneg_left hMX_le hCmain_nn)))
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right.trans Finset.inter_subset_right)
            fun _ _ _ => sq_nonneg _).trans (hmainY.trans (mul_le_mul_of_nonneg_left hMY_le hCmain_nn)))
        refine h1.trans_eq ?_
        rw [show C_main * M_main (a : ℝ) (L : ℝ) * (C_main * M_main (b : ℝ) (L : ℝ)) =
            C_main ^ 2 * (M_main (a : ℝ) (L : ℝ) * M_main (b : ℝ) (L : ℝ)) by ring,
          Real.sqrt_mul (sq_nonneg C_main), Real.sqrt_sq hCmain_nn]
      have hpart3 : ∑ P ∈ Hi ∩ (PmX ∩ PlY), ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) ≤
          Real.sqrt (C_main * M_main (a : ℝ) (L : ℝ) * (48 * C_0 * (L : ℝ) * (b : ℝ))) := by
        refine hcs_aux (Hi ∩ (PmX ∩ PlY)) (C_main * M_main (a : ℝ) (L : ℝ)) (48 * C_0 * (L : ℝ) * (b : ℝ))
          (mul_nonneg hCmain_nn (by unfold M_main; positivity)) (by positivity)
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right.trans Finset.inter_subset_left)
            fun _ _ _ => sq_nonneg _).trans (hmainX.trans (mul_le_mul_of_nonneg_left hMX_le hCmain_nn)))
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right.trans Finset.inter_subset_right)
            fun _ _ _ => sq_nonneg _).trans (hlin2Y.trans (by
              have : (Y.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hYb
              nlinarith [show (0 : ℝ) ≤ 48 * C_0 * (L : ℝ) by positivity])))
      have hHi_sum : ∑ P ∈ Hi, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) ≤
          (∑ P ∈ Hi ∩ PlX, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ)) +
          (∑ P ∈ Hi ∩ (PmX ∩ PmY), ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ)) +
          (∑ P ∈ Hi ∩ (PmX ∩ PlY), ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ)) := by
        have hunion_le : ∀ (A B : Finset (Finset (F4 p))),
            ∑ P ∈ A ∪ B, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) ≤
              (∑ P ∈ A, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ)) +
              (∑ P ∈ B, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ)) := fun A B => by
          have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
            (f := fun P => ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ))
          have hnn : 0 ≤ ∑ P ∈ A ∩ B, ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ) :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          linarith only [h, hnn]
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun P => ((P ∩ X).card : ℝ) * ((P ∩ Y).card : ℝ))
          hHi_sub fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h2 := hunion_le (Hi ∩ PlX) ((Hi ∩ (PmX ∩ PmY)) ∪ (Hi ∩ (PmX ∩ PlY)))
        have h3 := hunion_le (Hi ∩ (PmX ∩ PmY)) (Hi ∩ (PmX ∩ PlY))
        linarith only [h1, h2, h3]
      linarith only [hElow, hHi_sum, hpart1, hpart2, hpart3]
    -- Apply `hpair` to `(B i, B j)` (or `(B j, B i)` if `j < i`) and divide by `√(ab)`.
    have hE_ord : (E_ordered (B i) (B j) : ℝ) ≤
        K_peel * ((b : ℝ) * Real.sqrt (a : ℝ) + (L : ℝ) * (a : ℝ)) +
        12 * C_0 * (L : ℝ) * (a : ℝ) * Real.logb 2 (2 * (L : ℝ)) +
        C_main * Real.sqrt (M_main (a : ℝ) (L : ℝ) * M_main (b : ℝ) (L : ℝ)) +
        Real.sqrt (C_main * M_main (a : ℝ) (L : ℝ) * (48 * C_0 * (L : ℝ) * (b : ℝ))) := by
      rcases le_total i.1 j.1 with hij | hji
      · exact hpair (B i) (B j) (hB_sub i) (hB_sub j)
          (by simpa [a, min_eq_left hij] using hB_card i)
          (by simpa [b, max_eq_right hij] using hB_card j)
      · rw [E_ordered_symm]
        exact hpair (B j) (B i) (hB_sub j) (hB_sub i)
          (by simpa [a, min_eq_right hji] using hB_card j)
          (by simpa [b, max_eq_left hji] using hB_card i)
    have hsq_ab : 0 < Real.sqrt ((a : ℝ) * (b : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [hprod_eq, div_le_iff₀ hsq_ab]
    have hW_eval : W i j = K_b2 * ((L : ℝ) * Real.logb 2 (2 * (L : ℝ)) * Real.sqrt ((a : ℝ) / (b : ℝ)) +
        (Real.sqrt (b : ℝ) + Real.sqrt (f_main (a : ℝ) (L : ℝ) * f_main (b : ℝ) (L : ℝ)) +
         Real.sqrt ((L : ℝ) * f_main (a : ℝ) (L : ℝ)))) := by
      simp only [W, W1, W2a, W2b, W2c, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
      have hmin_eq : min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) = (a : ℝ) := by
        rcases le_total i.1 j.1 with h | h
        · rw [min_eq_left (pow_le_pow_right₀ (by norm_num) h)]; simp [a, min_eq_left h]
        · rw [min_eq_right (pow_le_pow_right₀ (by norm_num) h)]; simp [a, min_eq_right h]
      have hmax_eq : max ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) = (b : ℝ) := by
        rcases le_total i.1 j.1 with h | h
        · rw [max_eq_right (pow_le_pow_right₀ (by norm_num) h)]; simp [b, max_eq_right h]
        · rw [max_eq_left (pow_le_pow_right₀ (by norm_num) h)]; simp [b, max_eq_left h]
      have hff_eq : f_main ((2 : ℝ) ^ i.1) (L : ℝ) * f_main ((2 : ℝ) ^ j.1) (L : ℝ) =
          f_main (a : ℝ) (L : ℝ) * f_main (b : ℝ) (L : ℝ) := by
        rcases le_total i.1 j.1 with h | h
        · simp [a, b, min_eq_left h, max_eq_right h]
        · simp [a, b, min_eq_right h, max_eq_left h, mul_comm]
      have hb_eq : ((2 : ℝ) ^ (max i.1 j.1)) = (b : ℝ) := by simp [b]
      rw [hmin_eq, hmax_eq, hff_eq, hb_eq]
    rw [hW_eval]
    have ht1 : Real.sqrt ((a : ℝ) / (b : ℝ)) * Real.sqrt ((a : ℝ) * (b : ℝ)) = (a : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div,
        show (a : ℝ) * ((a : ℝ) * (b : ℝ)) = ((a : ℝ) * (a : ℝ)) * (b : ℝ) by ring,
        mul_div_cancel_right₀ _ (ne_of_gt hb_pos), Real.sqrt_mul_self (le_of_lt ha_pos)]
    have ht2 : Real.sqrt (b : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)) = (b : ℝ) * Real.sqrt (a : ℝ) := by
      rw [Real.sqrt_mul (le_of_lt ha_pos)]
      calc Real.sqrt (b : ℝ) * (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
          = (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) * Real.sqrt (a : ℝ) := by ring
        _ = (b : ℝ) * Real.sqrt (a : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hb_pos)]
    have ht3 : Real.sqrt (f_main (a : ℝ) (L : ℝ) * f_main (b : ℝ) (L : ℝ)) * Real.sqrt ((a : ℝ) * (b : ℝ)) =
        Real.sqrt (M_main (a : ℝ) (L : ℝ) * M_main (b : ℝ) (L : ℝ)) := by
      rw [← Real.sqrt_mul (mul_nonneg (hf_nn _ (le_of_lt ha_pos)) (hf_nn _ (le_of_lt hb_pos))),
        M_main_eq_mul_f_main ha_pos, M_main_eq_mul_f_main hb_pos]
      congr 1; ring
    have ht4 : Real.sqrt ((L : ℝ) * f_main (a : ℝ) (L : ℝ)) * Real.sqrt ((a : ℝ) * (b : ℝ)) =
        Real.sqrt (M_main (a : ℝ) (L : ℝ) * ((L : ℝ) * (b : ℝ))) := by
      rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (hf_nn _ (le_of_lt ha_pos))),
        M_main_eq_mul_f_main ha_pos]
      congr 1; ring
    have h48 : Real.sqrt (C_main * M_main (a : ℝ) (L : ℝ) * (48 * C_0 * (L : ℝ) * (b : ℝ))) ≤
        (C_main + 48 * C_0) * Real.sqrt (M_main (a : ℝ) (L : ℝ) * ((L : ℝ) * (b : ℝ))) := by
      rw [show C_main * M_main (a : ℝ) (L : ℝ) * (48 * C_0 * (L : ℝ) * (b : ℝ)) =
          (C_main * (48 * C_0)) * (M_main (a : ℝ) (L : ℝ) * ((L : ℝ) * (b : ℝ))) by ring,
        Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hLa_log : (L : ℝ) * (a : ℝ) ≤ (L : ℝ) * (a : ℝ) * Real.logb 2 (2 * (L : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hlogL_ge1
    have hmul_rhs : K_b2 * ((L : ℝ) * Real.logb 2 (2 * (L : ℝ)) * Real.sqrt ((a : ℝ) / (b : ℝ)) +
        (Real.sqrt (b : ℝ) + Real.sqrt (f_main (a : ℝ) (L : ℝ) * f_main (b : ℝ) (L : ℝ)) +
         Real.sqrt ((L : ℝ) * f_main (a : ℝ) (L : ℝ)))) * Real.sqrt ((a : ℝ) * (b : ℝ)) =
        K_b2 * ((L : ℝ) * (a : ℝ) * Real.logb 2 (2 * (L : ℝ)) + (b : ℝ) * Real.sqrt (a : ℝ) +
          Real.sqrt (M_main (a : ℝ) (L : ℝ) * M_main (b : ℝ) (L : ℝ)) +
          Real.sqrt (M_main (a : ℝ) (L : ℝ) * ((L : ℝ) * (b : ℝ)))) := by
      calc _ = K_b2 * ((L : ℝ) * Real.logb 2 (2 * (L : ℝ)) * (Real.sqrt ((a : ℝ) / (b : ℝ)) * Real.sqrt ((a : ℝ) * (b : ℝ))) +
            (Real.sqrt (b : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ))) +
            (Real.sqrt (f_main (a : ℝ) (L : ℝ) * f_main (b : ℝ) (L : ℝ)) * Real.sqrt ((a : ℝ) * (b : ℝ))) +
            (Real.sqrt ((L : ℝ) * f_main (a : ℝ) (L : ℝ)) * Real.sqrt ((a : ℝ) * (b : ℝ)))) := by ring
        _ = _ := by rw [ht1, ht2, ht3, ht4]; ring
    rw [hmul_rhs]
    have hnn1 : 0 ≤ (L : ℝ) * (a : ℝ) * Real.logb 2 (2 * (L : ℝ)) := by positivity
    have hnn2 : 0 ≤ (b : ℝ) * Real.sqrt (a : ℝ) := by positivity
    have hnn3 : 0 ≤ Real.sqrt (M_main (a : ℝ) (L : ℝ) * M_main (b : ℝ) (L : ℝ)) := Real.sqrt_nonneg _
    have hnn4 : 0 ≤ Real.sqrt (M_main (a : ℝ) (L : ℝ) * ((L : ℝ) * (b : ℝ))) := Real.sqrt_nonneg _
    have hK1 : K_peel + 12 * C_0 ≤ K_b2 := by simp only [K_b2]; linarith
    have hK2 : C_main + 48 * C_0 ≤ K_b2 := by simp only [K_b2]; linarith
    nlinarith
  -- Apply `hdyad` and evaluate `quadForm W1 u` (Schur) and `quadForm (W2a + W2b + W2c) u` (Frobenius).
  refine (hdyad W hdom).trans ?_
  rw [quadForm_smul, quadForm_add, quadForm_add, quadForm_add]
  -- 1. `quadForm W1 u ≤ 18 * L * log₂(2L)` by Schur's test (`schur_half_power`).
  have hW1_qf : quadForm W1 u ≤ 18 * ((L : ℝ) * Real.logb 2 (2 * (L : ℝ))) := by
    have hschur : quadForm W1 u ≤ (6 * ((L : ℝ) * Real.logb 2 (2 * (L : ℝ)))) * l2NormSq u := by
      refine quadForm_le_schur W1 ?_ ?_ ?_ u
      · intro i j; simp only [W1, Matrix.of_apply, min_comm, max_comm]
      · intro i j; simp only [W1, Matrix.of_apply]; positivity
      · intro i
        calc ∑ j : Fin (m + 1), W1 i j
            = ((L : ℝ) * Real.logb 2 (2 * (L : ℝ))) *
                ∑ j : Fin (m + 1), Real.sqrt (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1) /
                  max ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)) := (Finset.mul_sum _ _ _).symm
          _ ≤ ((L : ℝ) * Real.logb 2 (2 * (L : ℝ))) * 6 :=
              mul_le_mul_of_nonneg_left (schur_half_power m i) (by positivity)
          _ = 6 * ((L : ℝ) * Real.logb 2 (2 * (L : ℝ))) := by ring
    exact hschur.trans (by nlinarith [show (0 : ℝ) ≤ (L : ℝ) * Real.logb 2 (2 * (L : ℝ)) by positivity])
  -- 2. `quadForm W2a u ≤ 6 * √(k log₂(2k))` (same Frobenius bound as `Wlog`).
  have hW2a_qf : quadForm W2a u ≤ 6 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
    have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (W2a i j) ^ 2 ≤
        4 * ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
      have h1 : ∀ i j : Fin (m + 1), (W2a i j) ^ 2 ≤ (2 : ℝ) ^ i.1 + (2 : ℝ) ^ j.1 := fun i j => by
        simp only [W2a, Matrix.of_apply, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ max i.1 j.1)]
        rcases le_total i.1 j.1 with h | h
        · rw [max_eq_right h]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ i.1 by positivity]
        · rw [max_eq_left h]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j.1 by positivity]
      have h2m_sum : ∑ i : Fin (m + 1), (2 : ℝ) ^ i.1 ≤ 2 * (k : ℝ) := by
        have hgeom := sum_dyadic_rpow_le m (γ := 1) (by norm_num)
        simp only [Real.rpow_one] at hgeom
        rw [show 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))) = 2 by rw [Real.rpow_neg_one]; norm_num] at hgeom
        have : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast h2m_le_k
        linarith
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) := by
        have : (m : ℝ) ≤ (Nat.log 2 k : ℝ) := by exact_mod_cast hm_le_logk
        push_cast; linarith [nat_log_add_one_le_logb hk]
      calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (W2a i j) ^ 2
          ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ((2 : ℝ) ^ i.1 + (2 : ℝ) ^ j.1) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
        _ = 2 * ((m + 1 : ℕ) : ℝ) * ∑ i : Fin (m + 1), (2 : ℝ) ^ i.1 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 4 * ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
            have hlog_nn : 0 ≤ Real.logb 2 (2 * (k : ℝ)) := by linarith [one_le_logb_two_mul hk_ge1]
            have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), (2 : ℝ) ^ i.1 := Finset.sum_nonneg fun _ _ => by positivity
            nlinarith
    have hF : Real.sqrt (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (W2a i j) ^ 2) ≤
        2 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
      calc _ ≤ Real.sqrt (4 * ((k : ℝ) * Real.logb 2 (2 * (k : ℝ)))) := Real.sqrt_le_sqrt hsum
        _ = 2 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    exact (quadForm_le_frobenius W2a u).trans
      ((mul_le_mul hF hu_norm (l2NormSq_nonneg u) (by positivity)).trans (by linarith))
  -- Helper: `∑ i : Fin (m + 1), f_main (2^i) L ≤ 5 * f_main k L` and
  -- `∑ i : Fin (m + 1), (m - i + 1) * f_main (2^i) L ≤ 24 * f_main k L`.
  have hinv_third : 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 5 := by
    have hsq := inv_one_sub_two_neg_third_sq_le
    have hq1 : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hnn : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) := div_nonneg (by norm_num) (by linarith)
    have h1 : (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3))) ^ 2 ≤ 24 := by simpa [one_div, inv_pow] using hsq
    nlinarith
  have hf_sum : ∑ i : Fin (m + 1), f_main ((2 : ℝ) ^ i.1) (L : ℝ) ≤ 5 * f_main (k : ℝ) (L : ℝ) := by
    have hterm : ∀ γ : ℝ, (1 : ℝ) / 3 ≤ γ →
        ∑ i : Fin (m + 1), ((2 : ℝ) ^ i.1) ^ γ ≤ 5 * (k : ℝ) ^ γ := by
      intro γ hγ
      have h1 := sum_dyadic_rpow_le m (γ := γ) (by linarith)
      have hq : (2 : ℝ) ^ (-γ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hq1 : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      have hinv : 1 / (1 - (2 : ℝ) ^ (-γ)) ≤ 5 :=
        (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)).trans hinv_third
      have h2mk : ((2 : ℝ) ^ m) ^ γ ≤ (k : ℝ) ^ γ :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2m_le_k) (by linarith)
      exact h1.trans (mul_le_mul hinv h2mk (by positivity) (by norm_num))
    unfold f_main
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 := hterm ((3 : ℝ) / 5) (by norm_num)
    have h2 := hterm ((1 : ℝ) / 2) (by norm_num)
    have h3 := hterm ((1 : ℝ) / 3) (by norm_num)
    nlinarith [show (0 : ℝ) ≤ Real.logb 2 (2 * (L : ℝ)) by linarith,
               show (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) by positivity,
               show (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) by positivity]
  have hf_wsum : ∑ i : Fin (m + 1), ((m - i.1 + 1 : ℕ) : ℝ) * f_main ((2 : ℝ) ^ i.1) (L : ℝ) ≤
      24 * f_main (k : ℝ) (L : ℝ) := by
    have hterm : ∀ γ : ℝ, (1 : ℝ) / 3 ≤ γ →
        ∑ i : Fin (m + 1), ((m - i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i.1) ^ γ ≤ 24 * (k : ℝ) ^ γ := by
      intro γ hγ
      have hq0 : 0 ≤ (2 : ℝ) ^ (-γ) := by positivity
      have hq1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hrew : ∑ i : Fin (m + 1), ((m - i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i.1) ^ γ =
          ((2 : ℝ) ^ m) ^ γ * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) + 1) * ((2 : ℝ) ^ (-γ)) ^ r := by
        rw [Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun i : ℕ => ((m - i + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ γ),
          ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsub1 : m + 1 - 1 - r = m - r := by omega
        have hsub2 : m - (m - r) = r := by omega
        rw [hsub1, hsub2]; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) (m - r), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : (2 : ℝ) ^ ((m : ℝ) * γ) * (2 : ℝ) ^ (-γ * (r : ℝ)) =
            (2 : ℝ) ^ (((m - r : ℕ) : ℝ) * γ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hrm]; congr 1; ring
        linarith [show ((r : ℝ) + 1) * (2 : ℝ) ^ (((m - r : ℕ) : ℝ) * γ) =
          (2 : ℝ) ^ ((m : ℝ) * γ) * (((r : ℝ) + 1) * (2 : ℝ) ^ (-γ * (r : ℝ))) by rw [← hexp]; ring]
      rw [hrew]
      have h1 := sum_r_plus_one_geom_le hq0 hq1 (m + 1)
      have hq : (2 : ℝ) ^ (-γ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hq1' : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      have hinv : 1 / (1 - (2 : ℝ) ^ (-γ)) ^ 2 ≤ 24 :=
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) 2)
          (pow_le_pow_left₀ (by linarith) (by linarith) 2)).trans inv_one_sub_two_neg_third_sq_le
      have h2mk : ((2 : ℝ) ^ m) ^ γ ≤ (k : ℝ) ^ γ :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2m_le_k) (by linarith)
      calc ((2 : ℝ) ^ m) ^ γ * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) + 1) * ((2 : ℝ) ^ (-γ)) ^ r
          ≤ ((2 : ℝ) ^ m) ^ γ * 24 := mul_le_mul_of_nonneg_left (h1.trans hinv) (by positivity)
        _ ≤ (k : ℝ) ^ γ * 24 := mul_le_mul_of_nonneg_right h2mk (by norm_num)
        _ = 24 * (k : ℝ) ^ γ := by ring
    unfold f_main
    have hsplit : ∀ i : Fin (m + 1), ((m - i.1 + 1 : ℕ) : ℝ) *
        (((2 : ℝ) ^ i.1) ^ ((3 : ℝ) / 5) + ((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 2) * Real.logb 2 (2 * (L : ℝ)) +
          (L : ℝ) ^ ((1 : ℝ) / 6) * ((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 2) +
          (L : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 3)) =
        ((m - i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i.1) ^ ((3 : ℝ) / 5) +
        (((m - i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 2)) * Real.logb 2 (2 * (L : ℝ)) +
        (L : ℝ) ^ ((1 : ℝ) / 6) * (((m - i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 2)) +
        (L : ℝ) ^ ((1 : ℝ) / 3) * (((m - i.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i.1) ^ ((1 : ℝ) / 3)) := fun _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 := hterm ((3 : ℝ) / 5) (by norm_num)
    have h2 := hterm ((1 : ℝ) / 2) (by norm_num)
    have h3 := hterm ((1 : ℝ) / 3) (by norm_num)
    nlinarith [show (0 : ℝ) ≤ Real.logb 2 (2 * (L : ℝ)) by linarith,
               show (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) by positivity,
               show (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) by positivity]
  -- 3. `quadForm W2b u ≤ 15 * f_main k L` by Frobenius.
  have hW2b_qf : quadForm W2b u ≤ 15 * f_main (k : ℝ) (L : ℝ) := by
    have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (W2b i j) ^ 2 ≤ (5 * f_main (k : ℝ) (L : ℝ)) ^ 2 := by
      have hfac : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (W2b i j) ^ 2 =
          (∑ i : Fin (m + 1), f_main ((2 : ℝ) ^ i.1) (L : ℝ)) ^ 2 := by
        have hpt : ∀ i j : Fin (m + 1), (W2b i j) ^ 2 =
            f_main ((2 : ℝ) ^ i.1) (L : ℝ) * f_main ((2 : ℝ) ^ j.1) (L : ℝ) := fun i j => by
          simp only [W2b, Matrix.of_apply]
          exact Real.sq_sqrt (mul_nonneg (hf_nn _ (by positivity)) (hf_nn _ (by positivity)))
        simp_rw [hpt, sq, Finset.sum_mul, Finset.mul_sum]
      rw [hfac]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hf_nn _ (by positivity)) hf_sum 2
    have hF : Real.sqrt (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (W2b i j) ^ 2) ≤ 5 * f_main (k : ℝ) (L : ℝ) :=
      (Real.sqrt_le_sqrt hsum).trans (by rw [Real.sqrt_sq (mul_nonneg (by norm_num) (hf_nn _ (by positivity)))])
    exact (quadForm_le_frobenius W2b u).trans
      ((mul_le_mul hF hu_norm (l2NormSq_nonneg u)
        (mul_nonneg (by norm_num) (hf_nn _ (by positivity)))).trans (by linarith))
  -- 4. `quadForm W2c u ≤ 21 * (f_main k L + L)` by Frobenius (`‖W2c‖_F^2 ≤ 48 L f(k)`).
  have hW2c_qf : quadForm W2c u ≤ 21 * (f_main (k : ℝ) (L : ℝ) + (L : ℝ)) := by
    have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (W2c i j) ^ 2 ≤ 48 * (L : ℝ) * f_main (k : ℝ) (L : ℝ) := by
      have hpt : ∀ i j : Fin (m + 1), (W2c i j) ^ 2 =
          (L : ℝ) * f_main (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)) (L : ℝ) := fun i j => by
        simp only [W2c, Matrix.of_apply]
        exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hf_nn _ (le_min (by positivity) (by positivity))))
      simp_rw [hpt]
      have hsym_split : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (L : ℝ) * f_main (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)) (L : ℝ) ≤
          2 * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.1 ≤ j.1),
            (L : ℝ) * f_main ((2 : ℝ) ^ i.1) (L : ℝ) := by
        have h1 : ∀ i j : Fin (m + 1),
            (L : ℝ) * f_main (min ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ j.1)) (L : ℝ) ≤
            (if i.1 ≤ j.1 then (L : ℝ) * f_main ((2 : ℝ) ^ i.1) (L : ℝ) else 0) +
            (if j.1 ≤ i.1 then (L : ℝ) * f_main ((2 : ℝ) ^ j.1) (L : ℝ) else 0) := by
          intro i j
          rcases le_total i.1 j.1 with hij | hji
          · rw [min_eq_left (pow_le_pow_right₀ (by norm_num) hij), if_pos hij]
            split_ifs <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (hf_nn ((2 : ℝ) ^ j.1) (by positivity))]
          · rw [min_eq_right (pow_le_pow_right₀ (by norm_num) hji), if_pos hji]
            split_ifs <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (hf_nn ((2 : ℝ) ^ i.1) (by positivity))]
        calc _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              ((if i.1 ≤ j.1 then (L : ℝ) * f_main ((2 : ℝ) ^ i.1) (L : ℝ) else 0) +
               (if j.1 ≤ i.1 then (L : ℝ) * f_main ((2 : ℝ) ^ j.1) (L : ℝ) else 0)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
          _ = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                if i.1 ≤ j.1 then (L : ℝ) * f_main ((2 : ℝ) ^ i.1) (L : ℝ) else 0) +
              (∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
                if j.1 ≤ i.1 then (L : ℝ) * f_main ((2 : ℝ) ^ j.1) (L : ℝ) else 0) := by
              simp_rw [Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
          _ = 2 * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.1 ≤ j.1),
                (L : ℝ) * f_main ((2 : ℝ) ^ i.1) (L : ℝ) := by
              simp_rw [← Finset.sum_filter]; ring
      refine hsym_split.trans ?_
      have hcard_ge : ∀ i : Fin (m + 1),
          (Finset.univ.filter (fun j : Fin (m + 1) => i.1 ≤ j.1)).card ≤ m - i.1 + 1 := by
        intro i
        have hsub : (Finset.univ.filter (fun j : Fin (m + 1) => i.1 ≤ j.1)).image Fin.val ⊆
            Finset.Ico i.1 (m + 1) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        calc _ ≤ (Finset.Ico i.1 (m + 1)).card := Finset.card_le_card hsub
          _ = m + 1 - i.1 := Nat.card_Ico _ _
          _ = m - i.1 + 1 := by omega
      calc 2 * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.1 ≤ j.1),
              (L : ℝ) * f_main ((2 : ℝ) ^ i.1) (L : ℝ)
          ≤ 2 * (L : ℝ) * ∑ i : Fin (m + 1), ((m - i.1 + 1 : ℕ) : ℝ) * f_main ((2 : ℝ) ^ i.1) (L : ℝ) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hc : ((Finset.univ.filter (fun j : Fin (m + 1) => i.1 ≤ j.1)).card : ℝ) ≤
                ((m - i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_ge i
            have hnn : 0 ≤ (L : ℝ) * f_main ((2 : ℝ) ^ i.1) (L : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) (hf_nn _ (by positivity))
            nlinarith
        _ ≤ 2 * (L : ℝ) * (24 * f_main (k : ℝ) (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hf_wsum (by positivity)
        _ = 48 * (L : ℝ) * f_main (k : ℝ) (L : ℝ) := by ring
    have hF : Real.sqrt (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (W2c i j) ^ 2) ≤
        7 * (f_main (k : ℝ) (L : ℝ) + (L : ℝ)) := by
      have h48 : 48 * (L : ℝ) * f_main (k : ℝ) (L : ℝ) ≤ (7 * (f_main (k : ℝ) (L : ℝ) + (L : ℝ))) ^ 2 := by
        nlinarith [sq_nonneg (f_main (k : ℝ) (L : ℝ) - (L : ℝ)),
                   hf_nn (k : ℝ) (by positivity), Nat.cast_nonneg (α := ℝ) L]
      calc _ ≤ Real.sqrt ((7 * (f_main (k : ℝ) (L : ℝ) + (L : ℝ))) ^ 2) := Real.sqrt_le_sqrt (hsum.trans h48)
        _ = 7 * (f_main (k : ℝ) (L : ℝ) + (L : ℝ)) :=
            Real.sqrt_sq (mul_nonneg (by norm_num) (add_nonneg (hf_nn _ (by positivity)) (Nat.cast_nonneg _)))
    exact (quadForm_le_frobenius W2c u).trans
      ((mul_le_mul hF hu_norm (l2NormSq_nonneg u)
        (mul_nonneg (by norm_num) (add_nonneg (hf_nn _ (by positivity)) (Nat.cast_nonneg _)))).trans (by linarith))
  -- Combine all 4 bounds and apply `f_main_le_k35_add_L`!
  have hf_le := f_main_le_k35_add_L hk_ge1 hL_ge1
  have hL_le_Llog : (L : ℝ) ≤ (L : ℝ) * Real.logb 2 (2 * (L : ℝ)) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hlogL_ge1
  have hsum_tot : quadForm W1 u + (quadForm W2a u + quadForm W2b u + quadForm W2c u) ≤
      2000 * (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
        (k : ℝ) ^ ((3 : ℝ) / 5) + (L : ℝ) * Real.logb 2 (2 * (L : ℝ))) := by
    have hnn1 : 0 ≤ Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) := by positivity
    have hnn3 : 0 ≤ (L : ℝ) * Real.logb 2 (2 * (L : ℝ)) := by positivity
    linarith
  have hconst_eq : branch2Const hz18.C_Z hz32.C_1 hrud.C_R hrud.c_R = 2000 * K_b2 := rfl
  rw [hconst_eq]
  calc K_b2 * (quadForm W1 u + (quadForm W2a u + quadForm W2b u + quadForm W2c u))
      ≤ K_b2 * (2000 * (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
          (k : ℝ) ^ ((3 : ℝ) / 5) + (L : ℝ) * Real.logb 2 (2 * (L : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_tot (le_of_lt hKb2_pos)
    _ = 2000 * K_b2 * (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
          (k : ℝ) ^ ((3 : ℝ) / 5) + (L : ℝ) * Real.logb 2 (2 * (L : ℝ))) := by ring

end Branch2SpectralBound

section Theorem1MainRip

variable {p : ℕ}

/-- Explicit absolute constant for Theorem 1 (`main_decoupled_rip`), depending ONLY on the
published constants `C_Z, C_1, C_R, c_R` (independent of `p, T, k`). -/
noncomputable def mainRipConst (C_Z C_1 C_R c_R : ℝ) : ℝ :=
  max 2 (2 * max (branch1Const C_Z C_1) (branch2Const C_Z C_1 C_R c_R))

lemma mainRipConst_ge_two (C_Z C_1 C_R c_R : ℝ) :
    2 ≤ mainRipConst C_Z C_1 C_R c_R :=
  le_max_left _ _

/-- Theorem 1 (`main_decoupled_rip`):
For every prime `p ≡ 3 (mod 4)`, anisotropic cubic `N`, nonempty `T ⊆ F_p` (`1 ≤ L = |T| ≤ p`),
and integer `1 ≤ k ≤ p^2`,
`δ_k(Φ_T) ≤ Δ_k(Φ_T) ≤ C * ((√(k log₂(2k)) + min(√(kL), k^{3/5} + L log₂(2L))) / p + k / p^2)`,
where `C = mainRipConst C_Z C_1 C_R c_R` is independent of `p, T, k`. -/
theorem main_decoupled_rip [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (hz18 : ZahlThm18 p) (hz32 : ZahlLem32 p) (hrud : RudnevThm1 p)
    {k : ℕ} (hk : 1 ≤ k) (hkp2 : k ≤ p ^ 2) :
    ripConstant (voSubGram (VPrimeT N T)) k ≤
      phaseAgnosticRipConstant (voSubGram (VPrimeT N T)) k ∧
    phaseAgnosticRipConstant (voSubGram (VPrimeT N T)) k ≤
      mainRipConst hz18.C_Z hz32.C_1 hrud.C_R hrud.c_R *
        ((Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
          min (Real.sqrt ((k : ℝ) * (T.card : ℝ)))
              ((k : ℝ) ^ ((3 : ℝ) / 5) + (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ)))) / (p : ℝ) +
          (k : ℝ) / (p : ℝ) ^ 2) := by
  have hVne : (VPrimeT N T).Nonempty := by
    have hcard := card_VPrimeT N T
    have hpos : 0 < (VPrimeT N T).card := by
      rw [hcard]; have := Finset.Nonempty.card_pos hT; have := (Fact.out : Nat.Prime p).pos; positivity
    exact Finset.card_pos.mp hpos
  have hgap := barrier_phase_gap hp4 (VPrimeT N T) hk hVne
  refine ⟨hgap.2.1, ?_⟩
  have hp3 : 3 ≤ p := p_ge_three_of_mod_four hp4
  have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_ge1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hT
  have hmu_le : vo_mu p ≤ 2 / (p : ℝ) := by
    unfold vo_mu
    rw [div_le_div_iff₀ (by nlinarith) hp_pos]
    nlinarith
  have hnu_le : ((k : ℝ) - 1) * vo_nu p ≤ (k : ℝ) / (p : ℝ) ^ 2 := by
    unfold vo_nu
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let C := mainRipConst hz18.C_Z hz32.C_1 hrud.C_R hrud.c_R
  have hC_ge2 : 2 ≤ C := mainRipConst_ge_two _ _ _ _
  have hC_b1 : 2 * branch1Const hz18.C_Z hz32.C_1 ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (le_max_right _ _)
  have hC_b2 : 2 * branch2Const hz18.C_Z hz32.C_1 hrud.C_R hrud.c_R ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (le_max_right _ _)
  -- Helper: bound `Δ_k` whenever every `S` has `λ_max(A_S) ≤ B`.
  have hfrom_rayleigh : ∀ B : ℝ, 0 ≤ B →
      (∀ S : Finset (VPrimeT N T), S.Nonempty → S.card ≤ k → maxRayleigh (voSubAdj (VPrimeT N T)) S ≤ B) →
      phaseAgnosticRipConstant (voSubGram (VPrimeT N T)) k ≤ 2 * B / (p : ℝ) + (k : ℝ) / (p : ℝ) ^ 2 := by
    intro B hB hB_bound
    have hΛ_ne : { r : ℝ | ∃ S : Finset (VPrimeT N T), S.Nonempty ∧ S.card ≤ k ∧
        r = maxRayleigh (voSubAdj (VPrimeT N T)) S }.Nonempty := by
      rcases hVne with ⟨v, hv⟩
      exact ⟨maxRayleigh (voSubAdj (VPrimeT N T)) {⟨v, hv⟩}, {⟨v, hv⟩}, Finset.singleton_nonempty _,
        by simp [hk], rfl⟩
    have hΛ_le : sSup { r : ℝ | ∃ S : Finset (VPrimeT N T), S.Nonempty ∧ S.card ≤ k ∧
        r = maxRayleigh (voSubAdj (VPrimeT N T)) S } ≤ B := by
      refine csSup_le hΛ_ne ?_
      rintro r ⟨S, hSne, hSk, rfl⟩
      exact hB_bound S hSne hSk
    have hmu_pos := vo_mu_pos hp4
    calc phaseAgnosticRipConstant (voSubGram (VPrimeT N T)) k
        ≤ vo_mu p * sSup _ + ((k : ℝ) - 1) * vo_nu p := hgap.2.2
      _ ≤ vo_mu p * B + (k : ℝ) / (p : ℝ) ^ 2 := by nlinarith
      _ ≤ (2 / (p : ℝ)) * B + (k : ℝ) / (p : ℝ) ^ 2 := by nlinarith
      _ = 2 * B / (p : ℝ) + (k : ℝ) / (p : ℝ) ^ 2 := by ring
  -- Branch 1 bound (holds for all `1 ≤ k ≤ p^2`).
  have hΔ_b1 : phaseAgnosticRipConstant (voSubGram (VPrimeT N T)) k ≤
      C * ((Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (T.card : ℝ))) / (p : ℝ) +
        (k : ℝ) / (p : ℝ) ^ 2) := by
    have hB_nn : 0 ≤ branch1Const hz18.C_Z hz32.C_1 *
        (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (T.card : ℝ))) := by
      have h1 : 0 ≤ branch1Const hz18.C_Z hz32.C_1 := by
        unfold branch1Const; have := hz18.hCZ_pos; have := hz32.hC1_ge; positivity
      positivity
    have h1 := hfrom_rayleigh _ hB_nn fun S hSne hSk =>
      branch1_spectral_bound hp4 N T hT hz18 hz32 hk hkp2 S hSne hSk
    refine h1.trans ?_
    have hterm_nn : 0 ≤ (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
        Real.sqrt ((k : ℝ) * (T.card : ℝ))) / (p : ℝ) := by positivity
    have hkp2_nn : 0 ≤ (k : ℝ) / (p : ℝ) ^ 2 := by positivity
    rw [mul_add C, show 2 * (branch1Const hz18.C_Z hz32.C_1 *
        (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (T.card : ℝ)))) / (p : ℝ) =
        (2 * branch1Const hz18.C_Z hz32.C_1) *
        ((Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) + Real.sqrt ((k : ℝ) * (T.card : ℝ))) / (p : ℝ)) by ring]
    nlinarith
  -- Branch 2 bound (holds for `1 ≤ k ≤ p^{5/3}` via `branch2_spectral_bound`, and for `k > p^{5/3}` via Theorem 3(b)!).
  have hΔ_b2 : phaseAgnosticRipConstant (voSubGram (VPrimeT N T)) k ≤
      C * ((Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
        ((k : ℝ) ^ ((3 : ℝ) / 5) + (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ)))) / (p : ℝ) +
        (k : ℝ) / (p : ℝ) ^ 2) := by
    by_cases hkp53 : (k : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 3)
    · have hB_nn : 0 ≤ branch2Const hz18.C_Z hz32.C_1 hrud.C_R hrud.c_R *
          (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
            (k : ℝ) ^ ((3 : ℝ) / 5) + (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ))) := by
        have h1 : 0 ≤ branch2Const hz18.C_Z hz32.C_1 hrud.C_R hrud.c_R := by
          unfold branch2Const rudnevC0
          have := hz18.hCZ_pos; have := hz32.hC1_ge; have := hrud.hCR_ge; have := hrud.hcR_pos
          have : (2 : ℝ) ≤ max 2 (max (64 * hrud.C_R * hz18.C_Z)
            (max (600 * hrud.C_R ^ 2)
              (max (20000 * hrud.C_R * (hz18.C_Z + hz32.C_1 ^ 2 + 1)) (3000 * hrud.C_R)))) := le_max_left _ _
          positivity
        have hlogL : 0 ≤ Real.logb 2 (2 * (T.card : ℝ)) := by linarith [one_le_logb_two_mul hL_ge1]
        positivity
      have h1 := hfrom_rayleigh _ hB_nn fun S hSne hSk =>
        branch2_spectral_bound hp4 N T hT hz18 hz32 hrud hk hkp53 S hSne hSk
      refine h1.trans ?_
      have hlogL : 0 ≤ Real.logb 2 (2 * (T.card : ℝ)) := by linarith [one_le_logb_two_mul hL_ge1]
      have hterm_nn : 0 ≤ (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
          ((k : ℝ) ^ ((3 : ℝ) / 5) + (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ)))) / (p : ℝ) := by positivity
      have hkp2_nn : 0 ≤ (k : ℝ) / (p : ℝ) ^ 2 := by positivity
      rw [mul_add C, show 2 * (branch2Const hz18.C_Z hz32.C_1 hrud.C_R hrud.c_R *
          (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
            (k : ℝ) ^ ((3 : ℝ) / 5) + (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ)))) / (p : ℝ) =
          (2 * branch2Const hz18.C_Z hz32.C_1 hrud.C_R hrud.c_R) *
          ((Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
            ((k : ℝ) ^ ((3 : ℝ) / 5) + (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ)))) / (p : ℝ)) by ring]
      nlinarith
    · push Not at hkp53
      -- Theorem 3(b): `Δ_k < 1 + 2k/p^2 < k^{3/5}/p + 2k/p^2 ≤ C * (...)`!
      have hcap := (barrier_ambient_cap hp4 (VPrimeT N T) hk hVne).2
      have h1_lt : 1 < (k : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ) := by
        rw [one_lt_div hp_pos]
        have h1 := Real.rpow_lt_rpow (by positivity) hkp53 (by norm_num : (0 : ℝ) < 3 / 5)
        rw [← Real.rpow_mul (le_of_lt hp_pos)] at h1; norm_num at h1; exact h1
      have hlogL : 0 ≤ Real.logb 2 (2 * (T.card : ℝ)) := by linarith [one_le_logb_two_mul hL_ge1]
      have hrest_nn : 0 ≤ (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
          (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ))) / (p : ℝ) := by positivity
      have hkp2_nn : 0 ≤ (k : ℝ) / (p : ℝ) ^ 2 := by positivity
      have hsplit : (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
          ((k : ℝ) ^ ((3 : ℝ) / 5) + (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ)))) / (p : ℝ) =
          (k : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ) +
          (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
            (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ))) / (p : ℝ) := by ring
      rw [hsplit]
      have h2_le : 1 + 2 * (k : ℝ) / (p : ℝ) ^ 2 ≤
          C * ((k : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ) +
            (Real.sqrt ((k : ℝ) * Real.logb 2 (2 * (k : ℝ))) +
              (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ))) / (p : ℝ) +
            (k : ℝ) / (p : ℝ) ^ 2) := by
        have h2k : 2 * ((k : ℝ) / (p : ℝ) ^ 2) = 2 * (k : ℝ) / (p : ℝ) ^ 2 := by ring
        nlinarith only [hC_ge2, h1_lt, hrest_nn, hkp2_nn, h2k]
      linarith only [hcap, h2_le]
  -- Combine `hΔ_b1` and `hΔ_b2` via `le_min`!
  rcases le_total (Real.sqrt ((k : ℝ) * (T.card : ℝ)))
      ((k : ℝ) ^ ((3 : ℝ) / 5) + (T.card : ℝ) * Real.logb 2 (2 * (T.card : ℝ))) with h | h
  · rw [min_eq_left h]; exact hΔ_b1
  · rw [min_eq_right h]; exact hΔ_b2

end Theorem1MainRip

end InfoTheory.PaperProofs.ExplicitRipMatricesBarriers
