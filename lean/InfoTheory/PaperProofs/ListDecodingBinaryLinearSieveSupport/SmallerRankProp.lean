import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.SmallerRank

/-!
# Section V (Part 2): Exponential Decay of Smaller-Rank Lists

Formalizes **Proposition 2 (`prop:smaller-rank`)**:
Fix `(q, U, p)` and any constant `C > 0`. For every sufficiently large fixed `L ≥ L₀(q, U, p)`,
there exists `c_sr = c_sr(q, U, p, L) > 0` such that, uniformly for all `m ≥ 1` and all
`0 ≤ k ≤ min(d m, ⌊K + C log_q m⌋)`,
`Pr_{C ~ kSubspaces}[C contains a feasible (L+1)-list of affine rank ℓ < L] = O(e^{-c_sr m})`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section SmallerRankProp

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance (priority := low) instFintypeOfFiniteSRP {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-- Predicate: `C ≤ U^m` contains a feasible `(L + 1)`-list of distinct codewords inside some
Hamming ball of radius `⌊p b m⌋` whose affine rank is strictly less than `L`. -/
def HasSmallerRankList {b m L : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (p : ℝ)
    (C : Submodule 𝔽 (Fin m → U)) : Prop :=
  ∃ (y : Fin m → Fin b → 𝔽) (c : Fin (L + 1) → Fin m → U),
    Function.Injective c ∧
    (∀ i : Fin (L + 1), c i ∈ C) ∧
    (∀ i : Fin (L + 1), blockHammingDist (embedBlock U (c i)) y ≤ Nat.floor (p * (b * m : ℝ))) ∧
    Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range fun i : Fin L => c i.castSucc - c (Fin.last L))) < L

/-- Standard entropy bound on Hamming ball volume in `𝔽^{b m}`:
for any `τ ∈ (0, 1 - 1/q)` and `m ≥ 1`, `|B_q^{bm}(0, ⌊τ b m⌋)| ≤ q^{m b h_q(τ)}`. -/
lemma ball_card_le_qEntropy {b m : ℕ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
        blockHammingWt x ≤ Nat.floor (τ * (b * m : ℝ))).card : ℝ) ≤
      (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hq1_pos : (0 : ℝ) < (Fintype.card 𝔽 : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card 𝔽 := by exact_mod_cast hq2
    linarith
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have h1τ_pos : 0 < 1 - τ := by linarith [show 0 < 1 / (Fintype.card 𝔽 : ℝ) by positivity]
  let z : ℝ := τ / (((Fintype.card 𝔽 : ℝ) - 1) * (1 - τ))
  have hz0 : 0 < z := by positivity
  have hz1 : z < 1 := by
    dsimp only [z]
    rw [div_lt_one (by positivity)]
    have h1 : τ < ((Fintype.card 𝔽 : ℝ) - 1) / (Fintype.card 𝔽 : ℝ) := by
      have hrew : 1 - 1 / (Fintype.card 𝔽 : ℝ) = ((Fintype.card 𝔽 : ℝ) - 1) / (Fintype.card 𝔽 : ℝ) := by
        field_simp [hq_pos.ne']
      linarith
    have h2 := (lt_div_iff₀ hq_pos).mp h1
    nlinarith
  -- `∑_{x : Fin m → Fin b → 𝔽} z^{wt(x)} = (1 + (q - 1) z)^{b m}`
  have hsum_all : (∑ x : Fin m → Fin b → 𝔽, z ^ blockHammingWt x) =
      (1 + ((Fintype.card 𝔽 : ℝ) - 1) * z) ^ (b * m) := by
    have hsingle : (∑ y : Fin b → 𝔽, z ^ hammingWt y) = (1 + ((Fintype.card 𝔽 : ℝ) - 1) * z) ^ b := by
      have hcoord : ∀ j : Fin b, (∑ α : 𝔽, if α = 0 then (1 : ℝ) else z) = 1 + ((Fintype.card 𝔽 : ℝ) - 1) * z := by
        intro _
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : 𝔽))]
        simp only [↓reduceIte]
        have hnz : ∀ α ∈ univ.erase (0 : 𝔽), (if α = 0 then (1 : ℝ) else z) = z :=
          fun α hα => if_neg (mem_erase.mp hα).1
        rw [Finset.sum_congr rfl hnz, Finset.sum_const, Finset.card_erase_of_mem (mem_univ 0),
            Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      calc ∑ y : Fin b → 𝔽, z ^ hammingWt y
          = ∑ y : Fin b → 𝔽, ∏ j : Fin b, (if y j = 0 then (1 : ℝ) else z) := by
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
            rfl
        _ = ∏ j : Fin b, ∑ α : 𝔽, (if α = 0 then (1 : ℝ) else z) :=
            (Fintype.prod_sum (fun (_ : Fin b) (α : 𝔽) => if α = 0 then (1 : ℝ) else z)).symm
        _ = (1 + ((Fintype.card 𝔽 : ℝ) - 1) * z) ^ b := by
            rw [Finset.prod_congr rfl fun j _ => hcoord j, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ∑ x : Fin m → Fin b → 𝔽, z ^ blockHammingWt x
        = ∑ x : Fin m → Fin b → 𝔽, ∏ i : Fin m, z ^ hammingWt (x i) := by
          apply Finset.sum_congr rfl; intro x _; unfold blockHammingWt; rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ i : Fin m, ∑ y : Fin b → 𝔽, z ^ hammingWt y :=
          (Fintype.prod_sum (fun (_ : Fin m) (y : Fin b → 𝔽) => z ^ hammingWt y)).symm
      _ = ((1 + ((Fintype.card 𝔽 : ℝ) - 1) * z) ^ b) ^ m := by
          rw [Finset.prod_congr rfl fun _ _ => hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (1 + ((Fintype.card 𝔽 : ℝ) - 1) * z) ^ (b * m) := by rw [← pow_mul]
  -- Exact identity: `(1 + (q - 1) z)^{b m} * z^{-τ b m} = q^{m b h_q(τ)}`!
  have h1pz : 1 + ((Fintype.card 𝔽 : ℝ) - 1) * z = 1 / (1 - τ) := by
    dsimp only [z]; field_simp [hq1_pos.ne', h1τ_pos.ne']; ring
  have hrhs_eq : (1 + ((Fintype.card 𝔽 : ℝ) - 1) * z) ^ (b * m) * z ^ (-τ * (b * m : ℝ)) =
      (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ) := by
    have h1pz_pos : 0 < 1 + ((Fintype.card 𝔽 : ℝ) - 1) * z := by rw [h1pz]; positivity
    rw [← Real.rpow_natCast (1 + ((Fintype.card 𝔽 : ℝ) - 1) * z) (b * m),
        Real.rpow_def_of_pos h1pz_pos, Real.rpow_def_of_pos hz0, Real.rpow_def_of_pos hq_pos,
        ← Real.exp_add]
    congr 1
    rw [h1pz, Real.log_div one_ne_zero h1τ_pos.ne', Real.log_one, zero_sub]
    have hlogz : Real.log z = Real.log τ - Real.log ((Fintype.card 𝔽 : ℝ) - 1) - Real.log (1 - τ) := by
      dsimp only [z]
      rw [Real.log_div hτ0.ne' (by positivity), Real.log_mul hq1_pos.ne' h1τ_pos.ne']; ring
    rw [hlogz]
    unfold qEntropy logq
    rw [Nat.cast_mul]
    field_simp [hlogq_pos.ne']
    ring
  rw [← hrhs_eq, ← hsum_all, mul_comm (∑ x : Fin m → Fin b → 𝔽, z ^ blockHammingWt x), Finset.mul_sum]
  calc ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
          blockHammingWt x ≤ Nat.floor (τ * (b * m : ℝ))).card : ℝ)
      = ∑ _x ∈ univ.filter (fun x : Fin m → Fin b → 𝔽 =>
          blockHammingWt x ≤ Nat.floor (τ * (b * m : ℝ))), (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ univ.filter (fun x : Fin m → Fin b → 𝔽 =>
          blockHammingWt x ≤ Nat.floor (τ * (b * m : ℝ))),
          z ^ (-τ * (b * m : ℝ)) * z ^ blockHammingWt x := by
        apply Finset.sum_le_sum; intro x hx
        have hwt : blockHammingWt x ≤ Nat.floor (τ * (b * m : ℝ)) := (mem_filter.mp hx).2
        have hwt_le : (blockHammingWt x : ℝ) ≤ τ * (b * m : ℝ) :=
          le_trans (by exact_mod_cast hwt) (Nat.floor_le (by positivity))
        rw [← Real.rpow_natCast z (blockHammingWt x), ← Real.rpow_add hz0]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz0 hz1.le (by linarith)
    _ ≤ ∑ x : Fin m → Fin b → 𝔽, z ^ (-τ * (b * m : ℝ)) * z ^ blockHammingWt x :=
        Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (Real.rpow_pos_of_pos hz0 _).le (pow_nonneg hz0.le _)

/-- Exact sum of `(cosetBudget O)^{ℓ + 1}` over all cosets `O` of `U^m`:
`∑_O M_O^{ℓ + 1} = q^{m (ℓ + 1) F} * (1 + (q^{b - d} - 1) β^{ℓ + 1})^m`. -/
lemma sum_cosetBudget_pow {b m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {p z_star : ℝ} (ℓ : ℕ) :
    (∑ O : Fin m → (Fin b → 𝔽) ⧸ U, (cosetBudget U p z_star O) ^ (ℓ + 1)) =
      (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p) *
        (1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1)) ^ m := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have h1 : ∀ O : Fin m → (Fin b → 𝔽) ⧸ U,
      (cosetBudget U p z_star O) ^ (ℓ + 1) =
        (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * ((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p) *
          ∏ i : Fin m, (if O i ≠ 0 then (cosetBeta U z_star) ^ (ℓ + 1) else 1) := by
    intro O
    unfold cosetBudget
    rw [mul_pow, ← Real.rpow_natCast ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p)) (ℓ + 1),
        ← Real.rpow_mul hq_pos.le]
    congr 1
    · congr 1; ring
    · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul, mul_comm, pow_mul]
      rfl
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun (_ : Fin m) (O' : (Fin b → 𝔽) ⧸ U) =>
      if O' ≠ 0 then (cosetBeta U z_star) ^ (ℓ + 1) else 1)]
  have hcoord : ∀ _i : Fin m,
      (∑ O' : (Fin b → 𝔽) ⧸ U, if O' ≠ 0 then (cosetBeta U z_star) ^ (ℓ + 1) else 1) =
        1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1) := by
    intro _
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : (Fin b → 𝔽) ⧸ U))]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hnz : ∀ O' ∈ univ.erase (0 : (Fin b → 𝔽) ⧸ U),
        (if O' ≠ 0 then (cosetBeta U z_star) ^ (ℓ + 1) else 1) = (cosetBeta U z_star) ^ (ℓ + 1) :=
      fun O' hO' => if_pos (mem_erase.mp hO').1
    have hcard_ge1 : 1 ≤ Fintype.card ((Fin b → 𝔽) ⧸ U) := Fintype.card_pos_iff.mpr ⟨0⟩
    rw [Finset.sum_congr rfl hnz, Finset.sum_const, Finset.card_erase_of_mem (mem_univ 0),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hcard_ge1, Nat.cast_one]
  rw [Finset.prod_congr rfl fun i _ => hcoord i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 800000 in
/-- Helper for Proposition 2 (Regime 1): given a `2`-increasing chain `v : Fin J₀ → Fin (ℓ + 1) → 𝔽`
and a fixed shift `u_shift`, the number of `(ℓ + 1)`-tuples `x` in `(O ∩ B(0, R))^{ℓ + 1}` satisfying
`wt(∑ i, v j i • x i + u_shift) ≤ R` for all `j : Fin J₀` is at most
`(z_*^{-1} M_O)^{ℓ + 1} * q^{-J₀ γ m}`. -/
lemma count_regime1_fixed_shift {b m ℓ J₀ : ℕ} (hm : 1 ≤ m)
    (U : Submodule 𝔽 (Fin b → 𝔽)) {p z_star γ : ℝ}
    (hp0 : 0 ≤ p) (hz0 : 0 < z_star) (hz1 : z_star < 1)
    (hF : innerRateExp U p =
      logq (Fintype.card 𝔽) (innerWeightEnum U z_star) - (b : ℝ) * p * logq (Fintype.card 𝔽) z_star)
    (hpair : ∀ (O : Fin m → (Fin b → 𝔽) ⧸ U) (a₁ a₂ : 𝔽ˣ) (w : Fin m → Fin b → 𝔽),
      ((univ.filter fun xy : (Fin m → Fin b → 𝔽) × (Fin m → Fin b → 𝔽) =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.1 i) = O i) ∧
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.2 i) = O i) ∧
          blockHammingWt xy.1 ≤ Nat.floor (p * (b * m : ℝ)) ∧
          blockHammingWt xy.2 ≤ Nat.floor (p * (b * m : ℝ)) ∧
          blockHammingWt (fun i => (a₁ : 𝔽) • xy.1 i + (a₂ : 𝔽) • xy.2 i + w i) ≤
            Nat.floor (p * (b * m : ℝ))).card : ℝ) ≤
        z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)))
    (O : Fin m → (Fin b → 𝔽) ⧸ U) (v : Fin J₀ → Fin (ℓ + 1) → 𝔽)
    (hchain : IsTwoIncreasingChain v) (u_shift : Fin m → Fin b → 𝔽) :
    ((univ.filter fun x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽) =>
        (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x r i) = O i) ∧
          blockHammingWt (x r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
        (∀ j : Fin J₀, blockHammingWt (fun i => (∑ r : Fin (ℓ + 1), v j r • x r i) + u_shift i) ≤
          Nat.floor (p * (b * m : ℝ)))).card : ℝ) ≤
      (z_star⁻¹ * cosetBudget U p z_star O) ^ (ℓ + 1) * (Fintype.card 𝔽 : ℝ) ^ (-(J₀ : ℝ) * γ * (m : ℝ)) := by
  let R : ℕ := Nat.floor (p * (b * m : ℝ))
  let B_O : Finset (Fin m → Fin b → 𝔽) := univ.filter fun y =>
    (∀ i : Fin m, Submodule.Quotient.mk (p := U) (y i) = O i) ∧ blockHammingWt y ≤ R
  have hB_O_le : (B_O.card : ℝ) ≤ z_star⁻¹ * cosetBudget U p z_star O := by
    have h1 := ball_in_coset_le U hp0 hz0 hz1 hF O
    obtain ⟨hβ0, hβ1⟩ := cosetBeta_mem_Ioo U hz0 hz1
    have hβpow : (cosetBeta U z_star) ^ (nonzeroCosetCount O) ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    have hM_nn : 0 ≤ z_star⁻¹ * cosetBudget U p z_star O := by unfold cosetBudget; positivity
    exact h1.trans (mul_le_of_le_one_right hM_nn hβpow)
  -- Extract two fresh distinct coordinates `p₁ j, p₂ j` for each `j : Fin J₀`
  have hex_fresh : ∀ j : Fin J₀, ∃ p₁ p₂ : Fin (ℓ + 1), p₁ ≠ p₂ ∧
      v j p₁ ≠ 0 ∧ v j p₂ ≠ 0 ∧
      (∀ j' : Fin J₀, j' < j → v j' p₁ = 0 ∧ v j' p₂ = 0) := by
    intro j
    have h2 : 2 ≤ (univ.filter fun c : Fin (ℓ + 1) => v j c ≠ 0 ∧ ∀ i : Fin J₀, i < j → v i c = 0).card :=
      hchain j
    have h1lt : 1 < (univ.filter fun c : Fin (ℓ + 1) => v j c ≠ 0 ∧ ∀ i : Fin J₀, i < j → v i c = 0).card :=
      lt_of_lt_of_le (by norm_num : 1 < 2) h2
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1lt
    simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
    exact ⟨p₁, p₂, hne, hp₁.1, hp₂.1, fun j' hj' => ⟨hp₁.2 j' hj', hp₂.2 j' hj'⟩⟩
  choose p₁ p₂ hp_ne hp1_nz hp2_nz hp_fresh using hex_fresh
  -- Define `used k = ⋃_{j < k} {p₁ j, p₂ j}` and `rem k = univ \ used k`
  let used : ℕ → Finset (Fin (ℓ + 1)) := fun k =>
    (univ.filter fun j : Fin J₀ => j.1 < k).biUnion fun j => {p₁ j, p₂ j}
  -- Note: for `j < k`, `p₁ j, p₂ j` are disjoint from `used j`!
  have hp_not_used : ∀ j : Fin J₀, p₁ j ∉ used j.1 ∧ p₂ j ∉ used j.1 := by
    intro j
    constructor <;> intro hmem
    · rcases mem_biUnion.mp hmem with ⟨j', hj', hpair_mem⟩
      have hj'_lt : j' < j := (mem_filter.mp hj').2
      rcases mem_insert.mp hpair_mem with heq | hmem2
      · exact hp1_nz j' (heq ▸ (hp_fresh j j' hj'_lt).1)
      · exact hp2_nz j' ((mem_singleton.mp hmem2) ▸ (hp_fresh j j' hj'_lt).1)
    · rcases mem_biUnion.mp hmem with ⟨j', hj', hpair_mem⟩
      have hj'_lt : j' < j := (mem_filter.mp hj').2
      rcases mem_insert.mp hpair_mem with heq | hmem2
      · exact hp1_nz j' (heq ▸ (hp_fresh j j' hj'_lt).2)
      · exact hp2_nz j' ((mem_singleton.mp hmem2) ▸ (hp_fresh j j' hj'_lt).2)
  -- Fix the coordinates outside `used J₀`, and induct on `k ≤ J₀` for the coordinates in `used k`!
  -- Actually, even cleaner: induct on `k ≤ J₀` directly for the count of maps `x : Fin (ℓ + 1) → _`:
  -- Wait: `x` restricted to `(univ \ used J₀) ∪ used k` has cardinality `|univ \ used J₀| + 2 k`!
  have hcard_used : ∀ k ≤ J₀, (used k).card = 2 * k := by
    intro k hk
    induction k with
    | zero =>
      have : used 0 = ∅ := by ext r; simp [used]
      rw [this, Finset.card_empty]
    | succ k ih =>
      let jk : Fin J₀ := ⟨k, hk⟩
      have hstep : used (k + 1) = insert (p₁ jk) (insert (p₂ jk) (used k)) := by
        ext r; simp only [used, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨j, hj, hmem⟩
          by_cases hjk : j.1 = k
          · have : j = jk := Fin.ext hjk
            subst this; rcases hmem with rfl | rfl <;> tauto
          · right; right; exact ⟨j, by omega, hmem⟩
        · rintro (rfl | rfl | ⟨j, hj, hmem⟩)
          · exact ⟨jk, by dsimp only [jk]; omega, Or.inl rfl⟩
          · exact ⟨jk, by dsimp only [jk]; omega, Or.inr rfl⟩
          · exact ⟨j, by omega, hmem⟩
      rw [hstep, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, ih (by omega)]
      · omega
      · exact (hp_not_used jk).2
      · intro h; rcases mem_insert.mp h with heq | hmem
        · exact hp_ne jk heq
        · exact (hp_not_used jk).1 hmem
  -- Induct on `k ≤ J₀`: number of assignments `x : {r // r ∈ (univ \ used J₀) ∪ used k} → _`,
  -- satisfying `∀ r, x r ∈ B_O` and the first `k` chain constraints!
  let dom : ℕ → Finset (Fin (ℓ + 1)) := fun k => (univ \ used J₀) ∪ used k
  have hdom_card : ∀ k ≤ J₀, (dom k).card = (ℓ + 1 - 2 * J₀) + 2 * k := by
    intro k hk
    have hsub : used k ⊆ used J₀ := by
      intro r hr; rcases mem_biUnion.mp hr with ⟨j, hj, hmem⟩
      exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, lt_of_lt_of_le (mem_filter.mp hj).2 hk⟩, hmem⟩
    have hdisj : Disjoint (univ \ used J₀) (used k) :=
      Disjoint.mono_right hsub disjoint_sdiff_self_left
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcard_used J₀ le_rfl, hcard_used k hk]
  -- Helper: for `j < k`, every `r` with `v j r ≠ 0` lies in `dom k`!
  -- Wait: why? Because `r ∉ dom k` means `r ∈ used J₀ \ used k`, so `r ∈ {p₁ j', p₂ j'}` for some `j' ≥ k > j`,
  -- which implies `v j r = 0` by `hp_fresh j' j`!!
  have hsupp_in_dom : ∀ (k : ℕ) (j : Fin J₀), j.1 < k → ∀ r : Fin (ℓ + 1), v j r ≠ 0 → r ∈ dom k := by
    intro k j hjk r hr
    by_contra hnot
    have hr_usedJ : r ∈ used J₀ := by
      by_contra hn; exact hnot (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ r, hn⟩))
    have hr_not_k : r ∉ used k := fun h => hnot (mem_union_right _ h)
    rcases mem_biUnion.mp hr_usedJ with ⟨j', _, hmem⟩
    have hj'_ge : k ≤ j'.1 := by
      by_contra hlt; push Not at hlt
      exact hr_not_k (mem_biUnion.mpr ⟨j', mem_filter.mpr ⟨mem_univ j', hlt⟩, hmem⟩)
    have hjj' : j < j' := Fin.lt_def.mpr (lt_of_lt_of_le hjk hj'_ge)
    rcases mem_insert.mp hmem with rfl | h2
    · exact hr (hp_fresh j' j hjj').1
    · exact hr ((mem_singleton.mp h2) ▸ (hp_fresh j' j hjj').2)
  -- Inductive bound on `k ≤ J₀`!
  have hind : ∀ (k : ℕ) (hk : k ≤ J₀),
      ((univ.filter fun x : {r : Fin (ℓ + 1) // r ∈ dom k} → (Fin m → Fin b → 𝔽) =>
          (∀ r, x r ∈ B_O) ∧
          (∀ j : Fin J₀, (hj : j.1 < k) →
            blockHammingWt (fun i =>
              (∑ r : {r : Fin (ℓ + 1) // r ∈ dom k}, v j r.1 • x r i) + u_shift i) ≤ R)).card : ℝ) ≤
        (z_star⁻¹ * cosetBudget U p z_star O) ^ ((dom k).card) *
          (Fintype.card 𝔽 : ℝ) ^ (-(k : ℝ) * γ * (m : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
      have hcard_eq : (univ.filter fun x : {r : Fin (ℓ + 1) // r ∈ dom 0} → (Fin m → Fin b → 𝔽) =>
            (∀ r, x r ∈ B_O) ∧
            (∀ j : Fin J₀, (hj : j.1 < 0) →
              blockHammingWt (fun i =>
                (∑ r : {r : Fin (ℓ + 1) // r ∈ dom 0}, v j r.1 • x r i) + u_shift i) ≤ R)).card =
          B_O.card ^ (dom 0).card := by
        have h1 : (univ.filter fun x : {r : Fin (ℓ + 1) // r ∈ dom 0} → (Fin m → Fin b → 𝔽) =>
              (∀ r, x r ∈ B_O) ∧
              (∀ j : Fin J₀, (hj : j.1 < 0) →
                blockHammingWt (fun i =>
                  (∑ r : {r : Fin (ℓ + 1) // r ∈ dom 0}, v j r.1 • x r i) + u_shift i) ≤ R)) =
            Fintype.piFinset (fun _ : {r : Fin (ℓ + 1) // r ∈ dom 0} => B_O) := by
          ext x; simp [Fintype.mem_piFinset]
        rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [hcard_eq, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_O_le _
    | succ k ih =>
      let jk : Fin J₀ := ⟨k, hk⟩
      have hsub_dom : dom k ⊆ dom (k + 1) := by
        intro r hr
        rcases mem_union.mp hr with h1 | h2
        · exact mem_union_left _ h1
        · rcases mem_biUnion.mp h2 with ⟨j, hj, hmem⟩
          exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, by
            have := (mem_filter.mp hj).2; omega⟩, hmem⟩)
      have hp1_not : p₁ jk ∉ dom k := by
        intro h; rcases mem_union.mp h with h1 | h2
        · exact (mem_sdiff.mp h1).2 (mem_biUnion.mpr ⟨jk, mem_filter.mpr ⟨mem_univ jk, hk⟩, mem_insert_self _ _⟩)
        · exact (hp_not_used jk).1 h2
      have hp2_not : p₂ jk ∉ dom k := by
        intro h; rcases mem_union.mp h with h1 | h2
        · exact (mem_sdiff.mp h1).2 (mem_biUnion.mpr ⟨jk, mem_filter.mpr ⟨mem_univ jk, hk⟩, mem_insert_of_mem (mem_singleton_self _)⟩)
        · exact (hp_not_used jk).2 h2
      have hdom_succ : dom (k + 1) = insert (p₁ jk) (insert (p₂ jk) (dom k)) := by
        ext r; simp only [dom, used, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro (h | ⟨j, hj, hmem⟩)
          · right; right; exact Or.inl h
          · by_cases hjk : j.1 = k
            · have : j = jk := Fin.ext hjk
              subst this; rcases hmem with rfl | rfl <;> tauto
            · right; right; exact Or.inr ⟨j, by omega, hmem⟩
        · rintro (rfl | rfl | h | ⟨j, hj, hmem⟩)
          · exact Or.inr ⟨jk, by dsimp only [jk]; omega, Or.inl rfl⟩
          · exact Or.inr ⟨jk, by dsimp only [jk]; omega, Or.inr rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, by omega, hmem⟩
      have hdom_card_succ : (dom (k + 1)).card = (dom k).card + 2 := by
        rw [hdom_succ, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
        · exact hp2_not
        · intro h; rcases mem_insert.mp h with heq | hmem
          · exact hp_ne jk heq
          · exact hp1_not hmem
      -- Fiber `S_{k+1}` over the restriction to `dom k`!
      let S_prev := univ.filter fun x : {r : Fin (ℓ + 1) // r ∈ dom k} → (Fin m → Fin b → 𝔽) =>
        (∀ r, x r ∈ B_O) ∧
        (∀ j : Fin J₀, (hj : j.1 < k) →
          blockHammingWt (fun i =>
            (∑ r : {r : Fin (ℓ + 1) // r ∈ dom k}, v j r.1 • x r i) + u_shift i) ≤ R)
      let S_curr := univ.filter fun x : {r : Fin (ℓ + 1) // r ∈ dom (k + 1)} → (Fin m → Fin b → 𝔽) =>
        (∀ r, x r ∈ B_O) ∧
        (∀ j : Fin J₀, (hj : j.1 < k + 1) →
          blockHammingWt (fun i =>
            (∑ r : {r : Fin (ℓ + 1) // r ∈ dom (k + 1)}, v j r.1 • x r i) + u_shift i) ≤ R)
      let restr : ({r : Fin (ℓ + 1) // r ∈ dom (k + 1)} → (Fin m → Fin b → 𝔽)) →
          ({r : Fin (ℓ + 1) // r ∈ dom k} → (Fin m → Fin b → 𝔽)) :=
        fun x r => x ⟨r.1, hsub_dom r.2⟩
      have hmaps : ∀ x ∈ S_curr, restr x ∈ S_prev := by
        intro x hx
        simp only [S_curr, S_prev, mem_filter, mem_univ, true_and] at hx ⊢
        refine ⟨fun r => hx.1 ⟨r.1, hsub_dom r.2⟩, fun j hj => ?_⟩
        have hsum_eq : ∀ i : Fin m,
            (∑ r : {r : Fin (ℓ + 1) // r ∈ dom k}, v j r.1 • restr x r i) =
            (∑ r : {r : Fin (ℓ + 1) // r ∈ dom (k + 1)}, v j r.1 • x r i) := by
          intro i
          symm
          have hzero : ∀ r : {r : Fin (ℓ + 1) // r ∈ dom (k + 1)}, r.1 ∉ dom k → v j r.1 • x r i = 0 := by
            intro r hnot
            have : v j r.1 = 0 := by by_contra hnz; exact hnot (hsupp_in_dom k j hj r.1 hnz)
            rw [this, zero_smul]
          rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset {r : Fin (ℓ + 1) // r ∈ dom (k + 1)})
            (fun r => r.1 ∈ dom k)]
          have h2 : ∑ r ∈ univ.filter (fun r : {r : Fin (ℓ + 1) // r ∈ dom (k + 1)} => r.1 ∉ dom k),
              v j r.1 • x r i = 0 :=
            Finset.sum_eq_zero fun r hr => hzero r (mem_filter.mp hr).2
          rw [h2, add_zero]
          symm
          refine Finset.sum_nbij (fun r : {r : Fin (ℓ + 1) // r ∈ dom k} => ⟨r.1, hsub_dom r.2⟩) ?_ ?_ ?_ ?_
          · intro r _; exact mem_filter.mpr ⟨mem_univ _, r.2⟩
          · intro r₁ _ r₂ _ h; have hv := congr_arg Subtype.val h; exact Subtype.ext hv
          · intro r hr; exact ⟨⟨r.1, (mem_filter.mp hr).2⟩, mem_univ _, rfl⟩
          · intro r _; rfl
        simp_rw [hsum_eq]; exact hx.2 j (by omega)
      -- Each fiber over `x₀ ∈ S_prev` is bounded by `z_*^{-2} M_O^2 q^{-γ m}` via `hpair`!
      have hfib_le : ∀ x₀ ∈ S_prev,
          ((S_curr.filter fun x => restr x = x₀).card : ℝ) ≤
            z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)) := by
        intro x₀ _
        let a₁ : 𝔽ˣ := Units.mk0 (v jk (p₁ jk)) (hp1_nz jk)
        let a₂ : 𝔽ˣ := Units.mk0 (v jk (p₂ jk)) (hp2_nz jk)
        let w : Fin m → Fin b → 𝔽 := fun i =>
          (∑ r : {r : Fin (ℓ + 1) // r ∈ dom k}, v jk r.1 • x₀ r i) + u_shift i
        have hp1_in : p₁ jk ∈ dom (k + 1) := by rw [hdom_succ]; exact mem_insert_self _ _
        have hp2_in : p₂ jk ∈ dom (k + 1) := by rw [hdom_succ]; exact mem_insert_of_mem (mem_insert_self _ _)
        have hinj_card : (S_curr.filter fun x => restr x = x₀).card ≤
            (univ.filter fun xy : (Fin m → Fin b → 𝔽) × (Fin m → Fin b → 𝔽) =>
              (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.1 i) = O i) ∧
              (∀ i : Fin m, Submodule.Quotient.mk (p := U) (xy.2 i) = O i) ∧
              blockHammingWt xy.1 ≤ R ∧ blockHammingWt xy.2 ≤ R ∧
              blockHammingWt (fun i => (a₁ : 𝔽) • xy.1 i + (a₂ : 𝔽) • xy.2 i + w i) ≤ R).card := by
          refine Finset.card_le_card_of_injOn (fun x => (x ⟨p₁ jk, hp1_in⟩, x ⟨p₂ jk, hp2_in⟩)) ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, S_curr, mem_filter, mem_univ, true_and] at hx ⊢
            have h1 := mem_filter.mp (hx.1.1 ⟨p₁ jk, hp1_in⟩)
            have h2 := mem_filter.mp (hx.1.1 ⟨p₂ jk, hp2_in⟩)
            refine ⟨h1.2.1, h2.2.1, h1.2.2, h2.2.2, ?_⟩
            have hjk_bd := hx.1.2 jk (Nat.lt_succ_self k)
            -- Rewrite the sum over `dom (k + 1)` as `a₁ • x(p₁) + a₂ • x(p₂) + ∑_{dom k} v jk r • x₀ r`!
            have hsum_split : ∀ i : Fin m,
                (a₁ : 𝔽) • x ⟨p₁ jk, hp1_in⟩ i + (a₂ : 𝔽) • x ⟨p₂ jk, hp2_in⟩ i + w i =
                (∑ r : {r : Fin (ℓ + 1) // r ∈ dom (k + 1)}, v jk r.1 • x r i) + u_shift i := by
              intro i
              have hsplit_sum : (∑ r : {r : Fin (ℓ + 1) // r ∈ dom (k + 1)}, v jk r.1 • x r i) =
                  v jk (p₁ jk) • x ⟨p₁ jk, hp1_in⟩ i + v jk (p₂ jk) • x ⟨p₂ jk, hp2_in⟩ i +
                  ∑ r : {r : Fin (ℓ + 1) // r ∈ dom k}, v jk r.1 • x₀ r i := by
                have he1 : (⟨p₁ jk, hp1_in⟩ : {r // r ∈ dom (k + 1)}) ∈ univ := mem_univ _
                rw [← Finset.add_sum_erase _ _ he1]
                have he2 : (⟨p₂ jk, hp2_in⟩ : {r // r ∈ dom (k + 1)}) ∈ univ.erase ⟨p₁ jk, hp1_in⟩ :=
                  mem_erase.mpr ⟨fun h => hp_ne jk (congr_arg Subtype.val h).symm, mem_univ _⟩
                rw [← Finset.add_sum_erase _ _ he2, ← add_assoc]
                congr 1
                symm
                refine Finset.sum_nbij (fun r : {r // r ∈ dom k} => ⟨r.1, hsub_dom r.2⟩) ?_ ?_ ?_ ?_
                · intro r _
                  simp only [Finset.mem_coe, mem_erase, mem_univ, and_true]
                  exact ⟨fun h => hp2_not (by have hv : r.1 = p₂ jk := congr_arg Subtype.val h; rw [← hv]; exact r.2),
                         fun h => hp1_not (by have hv : r.1 = p₁ jk := congr_arg Subtype.val h; rw [← hv]; exact r.2)⟩
                · intro r₁ _ r₂ _ h; have hv := congr_arg Subtype.val h; exact Subtype.ext hv
                · intro r hr
                  simp only [Finset.mem_coe, mem_erase, mem_univ, and_true] at hr
                  have hr_in : r.1 ∈ dom k := by
                    have h : r.1 ∈ insert (p₁ jk) (insert (p₂ jk) (dom k)) := by rw [← hdom_succ]; exact r.2
                    rcases mem_insert.mp h with h1 | h2
                    · exact absurd (Subtype.ext h1) hr.2
                    · rcases mem_insert.mp h2 with h2' | h3
                      · exact absurd (Subtype.ext h2') hr.1
                      · exact h3
                  exact ⟨⟨r.1, hr_in⟩, mem_univ _, rfl⟩
                · intro r _; rw [← hx.2]
              rw [hsplit_sum]; dsimp only [a₁, a₂, w]; simp only [Units.val_mk0]; abel
            simpa [hsum_split] using hjk_bd
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, mem_filter] at hx₁ hx₂
            funext r
            have hr : r.1 ∈ insert (p₁ jk) (insert (p₂ jk) (dom k)) := by rw [← hdom_succ]; exact r.2
            rcases mem_insert.mp hr with h1 | h2
            · have : r = ⟨p₁ jk, hp1_in⟩ := Subtype.ext h1
              rw [this]; exact congr_arg Prod.fst heq
            · rcases mem_insert.mp h2 with h2' | h3
              · have : r = ⟨p₂ jk, hp2_in⟩ := Subtype.ext h2'
                rw [this]; exact congr_arg Prod.snd heq
              · have hrest1 := congr_fun hx₁.2 ⟨r.1, h3⟩
                have hrest2 := congr_fun hx₂.2 ⟨r.1, h3⟩
                exact hrest1.trans hrest2.symm
        exact (Nat.cast_le.mpr hinj_card).trans (hpair O a₁ a₂ w)
      have htot := Finset.card_eq_sum_card_fiberwise (f := restr) (s := S_curr) (t := S_prev) hmaps
      calc (S_curr.card : ℝ)
          = ∑ x₀ ∈ S_prev, ((S_curr.filter fun x => restr x = x₀).card : ℝ) := by
            rw [htot, Nat.cast_sum]
        _ ≤ ∑ _x₀ ∈ S_prev, (z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ))) :=
            Finset.sum_le_sum hfib_le
        _ = (S_prev.card : ℝ) * (z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ))) := by
            simp
        _ ≤ ((z_star⁻¹ * cosetBudget U p z_star O) ^ (dom k).card * (Fintype.card 𝔽 : ℝ) ^ (-(k : ℝ) * γ * (m : ℝ))) *
              (z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2 * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right (ih (by omega)) (by unfold cosetBudget; positivity)
        _ = (z_star⁻¹ * cosetBudget U p z_star O) ^ (dom (k + 1)).card *
              (Fintype.card 𝔽 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γ * (m : ℝ)) := by
            have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
            rw [hdom_card_succ, pow_add, mul_pow]
            have hexp : (Fintype.card 𝔽 : ℝ) ^ (-(k : ℝ) * γ * (m : ℝ)) * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ)) =
                (Fintype.card 𝔽 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * γ * (m : ℝ)) := by
              rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
            calc _ = ((z_star⁻¹ * cosetBudget U p z_star O) ^ (dom k).card *
                      (z_star⁻¹ ^ 2 * (cosetBudget U p z_star O) ^ 2)) *
                     ((Fintype.card 𝔽 : ℝ) ^ (-(k : ℝ) * γ * (m : ℝ)) * (Fintype.card 𝔽 : ℝ) ^ (-γ * (m : ℝ))) := by ring
              _ = _ := by rw [hexp]; ring
  -- Apply `hind J₀ le_rfl` and note `dom J₀ = univ`!
  have hdom_univ : dom J₀ = univ := by
    ext r; simp only [dom, mem_union, mem_sdiff, mem_univ, true_and, iff_true]; exact em' _
  have hcard_domJ : (dom J₀).card = ℓ + 1 := by rw [hdom_univ, Finset.card_univ, Fintype.card_fin]
  have hfinal := hind J₀ le_rfl
  rw [hcard_domJ] at hfinal
  have hbij_top : (univ.filter fun x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽) =>
        (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x r i) = O i) ∧
          blockHammingWt (x r) ≤ R) ∧
        (∀ j : Fin J₀, blockHammingWt (fun i => (∑ r : Fin (ℓ + 1), v j r • x r i) + u_shift i) ≤ R)).card =
      (univ.filter fun x : {r : Fin (ℓ + 1) // r ∈ dom J₀} → (Fin m → Fin b → 𝔽) =>
        (∀ r, x r ∈ B_O) ∧
        (∀ j : Fin J₀, (hj : j.1 < J₀) →
          blockHammingWt (fun i =>
            (∑ r : {r : Fin (ℓ + 1) // r ∈ dom J₀}, v j r.1 • x r i) + u_shift i) ≤ R)).card := by
    refine Finset.card_nbij (fun x r => x r.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨fun r => mem_filter.mpr ⟨mem_univ _, hx.1 r.1⟩, fun j _ => ?_⟩
      have hsum_eq : ∀ i : Fin m,
          (∑ r : {r : Fin (ℓ + 1) // r ∈ dom J₀}, v j r.1 • x r.1 i) =
          ∑ r : Fin (ℓ + 1), v j r • x r i := by
        intro i
        refine Finset.sum_nbij (fun r => r.1) (fun _ _ => mem_univ _) (fun _ _ _ _ h => Subtype.ext h)
          (fun r _ => ⟨⟨r, hdom_univ ▸ mem_univ r⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
      simp_rw [hsum_eq]; exact hx.2 j
    · intro x₁ _ x₂ _ heq; funext r; exact congr_fun heq ⟨r, hdom_univ ▸ mem_univ r⟩
    · intro x hx
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨fun r => x ⟨r, hdom_univ ▸ mem_univ r⟩, ?_, by funext r; rfl⟩
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨fun r => (mem_filter.mp (hx.1 ⟨r, hdom_univ ▸ mem_univ r⟩)).2, fun j => ?_⟩
      have hsum_eq : ∀ i : Fin m,
          (∑ r : Fin (ℓ + 1), v j r • x ⟨r, hdom_univ ▸ mem_univ r⟩ i) =
          ∑ r : {r : Fin (ℓ + 1) // r ∈ dom J₀}, v j r.1 • x r i := by
        intro i
        symm
        refine Finset.sum_nbij (fun r => r.1) (fun _ _ => mem_univ _) (fun _ _ _ _ h => Subtype.ext h)
          (fun r _ => ⟨⟨r, hdom_univ ▸ mem_univ r⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
      simpa [hsum_eq] using hx.2 j j.2
  rw [hbij_top]; exact hfinal

/-- Helper for Proposition 2 (Regime 2, Subcase 2a):
For a single pivot constraint `(a, p_idx, coeff)` with `∑ r, coeff r = 1 - a`, `coeff p_idx = 0`,
and `coeff r₀ ≠ 0` for some `r₀ ≠ p_idx`, the number of pairs `(O, x)` with `x r ∈ O ∩ B(0, R)`,
`x 1 - x 0, ..., x ℓ - x 0` linearly independent with minimum distance `> τ b m`, and
`wt(∑ r, coeff r • x r) ≤ ⌊τ b m⌋` is at most
`q^{m b h_q(τ)} * (z_*^{-1} q^{m F})^ℓ`. -/
lemma count_regime2_subcase2a {b m ℓ : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    {p z_star τ : ℝ} (hp0 : 0 ≤ p) (hz0 : 0 < z_star) (hz1 : z_star < 1)
    (hF : innerRateExp U p =
      logq (Fintype.card 𝔽) (innerWeightEnum U z_star) - (b : ℝ) * p * logq (Fintype.card 𝔽) z_star)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 - 1 / (Fintype.card 𝔽 : ℝ))
    (a : 𝔽) (coeff : Fin (ℓ + 1) → 𝔽)
    (hsum_c : ∑ r : Fin (ℓ + 1), coeff r = 1 - a)
    (r₀ : Fin (ℓ + 1)) (hr₀ : coeff r₀ ≠ 0) :
    ((univ.filter fun Ox : (Fin m → (Fin b → 𝔽) ⧸ U) × (Fin (ℓ + 1) → (Fin m → Fin b → 𝔽)) =>
        (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (Ox.2 r i) = Ox.1 i) ∧
          blockHammingWt (Ox.2 r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
        (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
          Nat.floor (τ * (b * m : ℝ)) < blockHammingWt (fun i => ∑ r, c r • Ox.2 r i)) ∧
        blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), coeff r • Ox.2 r i) ≤
          Nat.floor (τ * (b * m : ℝ))).card : ℝ) ≤
      (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ) *
        (z_star⁻¹ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p)) ^ ℓ := by
  let R : ℕ := Nat.floor (p * (b * m : ℝ))
  let Rτ : ℕ := Nat.floor (τ * (b * m : ℝ))
  let S_all := univ.filter fun Ox : (Fin m → (Fin b → 𝔽) ⧸ U) × (Fin (ℓ + 1) → (Fin m → Fin b → 𝔽)) =>
    (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (Ox.2 r i) = Ox.1 i) ∧
      blockHammingWt (Ox.2 r) ≤ R) ∧
    (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
      Rτ < blockHammingWt (fun i => ∑ r, c r • Ox.2 r i)) ∧
    blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), coeff r • Ox.2 r i) ≤ Rτ
  by_cases ha1 : a = 1
  · -- If `a = 1`, `∑ coeff r = 0` and `coeff r₀ ≠ 0`, so `S_all = ∅`!
    have hemp : S_all = ∅ := by
      ext Ox; simp only [S_all, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨_, hdist, hle⟩
      have hsum0 : ∑ r : Fin (ℓ + 1), coeff r = 0 := by rw [hsum_c, ha1, sub_self]
      have hgt := hdist coeff hsum0 ⟨r₀, hr₀⟩
      omega
    rw [show _ = (S_all.card : ℝ) from rfl, hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · -- `1 - a ≠ 0`, so `v = ∑ coeff r • x r` uniquely determines `O`!
    have h1a_nz : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    let Bτ : Finset (Fin m → Fin b → 𝔽) := univ.filter fun v => blockHammingWt v ≤ Rτ
    -- Fiber `S_all` over `v = fun i => ∑ r, coeff r • Ox.2 r i ∈ Bτ`
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun Ox : (Fin m → (Fin b → 𝔽) ⧸ U) × (Fin (ℓ + 1) → (Fin m → Fin b → 𝔽)) =>
        fun i : Fin m => ∑ r : Fin (ℓ + 1), coeff r • Ox.2 r i)
      (s := S_all) (t := Bτ)
      (fun Ox hOx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hOx).2.2.2⟩)
    -- For each fixed `v ∈ Bτ`, `O` is uniquely determined and the remaining `ℓ` vectors (`r ≠ r₀`) determine `x r₀`!
    have hper_v : ∀ v ∈ Bτ,
        ((S_all.filter fun Ox => (fun i => ∑ r, coeff r • Ox.2 r i) = v).card : ℝ) ≤
          (z_star⁻¹ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p)) ^ ℓ := by
      intro v _
      let O_v : Fin m → (Fin b → 𝔽) ⧸ U := fun i => (1 - a)⁻¹ • Submodule.Quotient.mk (p := U) (v i)
      let B_Ov : Finset (Fin m → Fin b → 𝔽) := univ.filter fun y =>
        (∀ i : Fin m, Submodule.Quotient.mk (p := U) (y i) = O_v i) ∧ blockHammingWt y ≤ R
      have hcard_le : (S_all.filter fun Ox => (fun i => ∑ r, coeff r • Ox.2 r i) = v).card ≤
          (Fintype.piFinset fun _ : {r : Fin (ℓ + 1) // r ≠ r₀} => B_Ov).card := by
        refine Finset.card_le_card_of_injOn (fun Ox r => Ox.2 r.1) ?_ ?_
        · intro Ox hOx
          simp only [Finset.mem_coe, S_all, mem_filter, mem_univ, true_and, Fintype.mem_piFinset] at hOx ⊢
          have hO_eq : Ox.1 = O_v := by
            funext i
            have hv_i : ∑ r : Fin (ℓ + 1), coeff r • Ox.2 r i = v i := congr_fun hOx.2 i
            have hmk : Submodule.Quotient.mk (p := U) (v i) = (1 - a) • Ox.1 i := by
              rw [← hv_i]
              change Submodule.mkQ U (∑ r : Fin (ℓ + 1), coeff r • Ox.2 r i) = (1 - a) • Ox.1 i
              rw [map_sum]
              have h1 : ∀ r : Fin (ℓ + 1), Submodule.mkQ U (coeff r • Ox.2 r i) = coeff r • Ox.1 i := by
                intro r; rw [map_smul, Submodule.mkQ_apply, (hOx.1.1 r).1 i]
              simp_rw [h1, ← Finset.sum_smul, hsum_c]
            dsimp only [O_v]; rw [hmk, smul_smul, inv_mul_cancel₀ h1a_nz, one_smul]
          intro r
          simp only [B_Ov, mem_filter, mem_univ, true_and]
          rw [← hO_eq]; exact hOx.1.1 r.1
        · intro Ox₁ hOx₁ Ox₂ hOx₂ heq
          simp only [Finset.mem_coe, S_all, mem_filter, mem_univ, true_and] at hOx₁ hOx₂
          have hO1 : Ox₁.1 = O_v := by
            funext i
            have hv_i : ∑ r : Fin (ℓ + 1), coeff r • Ox₁.2 r i = v i := congr_fun hOx₁.2 i
            have hmk : Submodule.Quotient.mk (p := U) (v i) = (1 - a) • Ox₁.1 i := by
              rw [← hv_i]
              change Submodule.mkQ U (∑ r : Fin (ℓ + 1), coeff r • Ox₁.2 r i) = (1 - a) • Ox₁.1 i
              rw [map_sum]
              have h1 : ∀ r : Fin (ℓ + 1), Submodule.mkQ U (coeff r • Ox₁.2 r i) = coeff r • Ox₁.1 i := by
                intro r; rw [map_smul, Submodule.mkQ_apply, (hOx₁.1.1 r).1 i]
              simp_rw [h1, ← Finset.sum_smul, hsum_c]
            dsimp only [O_v]; rw [hmk, smul_smul, inv_mul_cancel₀ h1a_nz, one_smul]
          have hO2 : Ox₂.1 = O_v := by
            funext i
            have hv_i : ∑ r : Fin (ℓ + 1), coeff r • Ox₂.2 r i = v i := congr_fun hOx₂.2 i
            have hmk : Submodule.Quotient.mk (p := U) (v i) = (1 - a) • Ox₂.1 i := by
              rw [← hv_i]
              change Submodule.mkQ U (∑ r : Fin (ℓ + 1), coeff r • Ox₂.2 r i) = (1 - a) • Ox₂.1 i
              rw [map_sum]
              have h1 : ∀ r : Fin (ℓ + 1), Submodule.mkQ U (coeff r • Ox₂.2 r i) = coeff r • Ox₂.1 i := by
                intro r; rw [map_smul, Submodule.mkQ_apply, (hOx₂.1.1 r).1 i]
              simp_rw [h1, ← Finset.sum_smul, hsum_c]
            dsimp only [O_v]; rw [hmk, smul_smul, inv_mul_cancel₀ h1a_nz, one_smul]
          apply Prod.ext (hO1.trans hO2.symm)
          funext r i
          by_cases hrr : r = r₀
          · rw [hrr]
            have hv1 : coeff r₀ • Ox₁.2 r₀ i + ∑ r' ∈ univ.erase r₀, coeff r' • Ox₁.2 r' i = v i := by
              rw [Finset.add_sum_erase _ (fun r' => coeff r' • Ox₁.2 r' i) (mem_univ r₀)]; exact congr_fun hOx₁.2 i
            have hv2 : coeff r₀ • Ox₂.2 r₀ i + ∑ r' ∈ univ.erase r₀, coeff r' • Ox₂.2 r' i = v i := by
              rw [Finset.add_sum_erase _ (fun r' => coeff r' • Ox₂.2 r' i) (mem_univ r₀)]; exact congr_fun hOx₂.2 i
            have hsum_eq : ∑ r' ∈ univ.erase r₀, coeff r' • Ox₁.2 r' i =
                ∑ r' ∈ univ.erase r₀, coeff r' • Ox₂.2 r' i := by
              apply Finset.sum_congr rfl; intro r' hr'
              have hne : r' ≠ r₀ := (mem_erase.mp hr').1
              have hEq : Ox₁.2 r' i = Ox₂.2 r' i := congr_fun (congr_fun heq ⟨r', hne⟩) i
              rw [hEq]
            have hv1' : coeff r₀ • Ox₁.2 r₀ i + ∑ r' ∈ univ.erase r₀, coeff r' • Ox₂.2 r' i = v i := by
              rwa [← hsum_eq]
            have hsmul : coeff r₀ • Ox₁.2 r₀ i = coeff r₀ • Ox₂.2 r₀ i := add_right_cancel (hv1'.trans hv2.symm)
            exact smul_right_injective _ hr₀ hsmul
          · exact congr_fun (congr_fun heq ⟨r, hrr⟩) i
      have hpi_card : (Fintype.piFinset fun _ : {r : Fin (ℓ + 1) // r ≠ r₀} => B_Ov).card = B_Ov.card ^ ℓ := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
            Fintype.card_fin, Fintype.card_unique]
        rfl
      have hBOv_le : (B_Ov.card : ℝ) ≤ z_star⁻¹ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p) := by
        have h1 := ball_in_coset_le U hp0 hz0 hz1 hF O_v
        obtain ⟨hβ0, hβ1⟩ := cosetBeta_mem_Ioo U hz0 hz1
        have hβ1' : (cosetBeta U z_star) ^ (nonzeroCosetCount O_v) ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
        unfold cosetBudget at h1
        have hpos : (0 : ℝ) ≤ z_star⁻¹ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p) := by positivity
        calc (B_Ov.card : ℝ)
            ≤ z_star⁻¹ * ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p) *
                (cosetBeta U z_star) ^ nonzeroCosetCount O_v) * (cosetBeta U z_star) ^ nonzeroCosetCount O_v := h1
          _ = (z_star⁻¹ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p)) *
                ((cosetBeta U z_star) ^ nonzeroCosetCount O_v * (cosetBeta U z_star) ^ nonzeroCosetCount O_v) := by ring
          _ ≤ (z_star⁻¹ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p)) * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hβ1' hβ1' (pow_nonneg hβ0.le _) zero_le_one) hpos
          _ = _ := by ring
      calc ((S_all.filter fun Ox => (fun i => ∑ r, coeff r • Ox.2 r i) = v).card : ℝ)
          ≤ (B_Ov.card : ℝ) ^ ℓ := by rw [← Nat.cast_pow, ← hpi_card]; exact_mod_cast hcard_le
        _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hBOv_le ℓ
    change (S_all.card : ℝ) ≤ _
    rw [hfib, Nat.cast_sum]
    calc ∑ v ∈ Bτ, ((S_all.filter fun Ox => (fun i => ∑ r, coeff r • Ox.2 r i) = v).card : ℝ)
        ≤ ∑ _v ∈ Bτ, (z_star⁻¹ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p)) ^ ℓ :=
          Finset.sum_le_sum hper_v
      _ = (Bτ.card : ℝ) * (z_star⁻¹ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p)) ^ ℓ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (ball_card_le_qEntropy hτ0 hτ1) (by positivity)

/-- Helper for Proposition 2 (Regime 2, Subcase 2b):
Given a fixed coset `O` and `J` strictly increasing triangular pivot constraints `a_j x_{p_j} + v_j`
with `p : Fin J → Fin (ℓ + 1)` strictly increasing and `v_j` supported on `< p_j`, the number of
`(ℓ + 1)`-tuples `x` in `(O ∩ B(0, R))^{ℓ + 1}` with `wt(v_j) > τ b m` and `wt(a_j x_{p_j} + v_j) ≤ R`
for all `j : Fin J` is at most `(z_*^{-1} M_O)^{ℓ + 1} * q^{-J γ' m}`. -/
lemma count_regime2_subcase2b {b m ℓ J : ℕ} (hm : 1 ≤ m)
    (U : Submodule 𝔽 (Fin b → 𝔽)) {p z_star τ γ' : ℝ}
    (hp0 : 0 ≤ p) (hz0 : 0 < z_star) (hz1 : z_star < 1)
    (hF : innerRateExp U p =
      logq (Fintype.card 𝔽) (innerWeightEnum U z_star) - (b : ℝ) * p * logq (Fintype.card 𝔽) z_star)
    (hcs : ∀ (O : Fin m → (Fin b → 𝔽) ⧸ U) (a : 𝔽ˣ) (v : Fin m → Fin b → 𝔽),
      (∀ i : Fin m, Submodule.Quotient.mk (p := U) (v i) = (1 - (a : 𝔽)) • O i) →
      τ * (b : ℝ) * (m : ℝ) < (blockHammingWt v : ℝ) →
      ((univ.filter fun x : Fin m → Fin b → 𝔽 =>
          (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x i) = O i) ∧
          blockHammingWt x ≤ Nat.floor (p * (b * m : ℝ)) ∧
          blockHammingWt (fun i => (a : 𝔽) • x i + v i) ≤ Nat.floor (p * (b * m : ℝ))).card : ℝ) ≤
        z_star⁻¹ * cosetBudget U p z_star O * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ)))
    (O : Fin m → (Fin b → 𝔽) ⧸ U)
    (piv : Fin J → Fin (ℓ + 1)) (hpiv_mono : StrictMono piv)
    (a_piv : Fin J → 𝔽ˣ) (c_piv : Fin J → Fin (ℓ + 1) → 𝔽)
    (hc_supp : ∀ (j : Fin J) (r : Fin (ℓ + 1)), piv j ≤ r → c_piv j r = 0)
    (hc_sum : ∀ j : Fin J, ∑ r : Fin (ℓ + 1), c_piv j r = 1 - (a_piv j : 𝔽)) :
    ((univ.filter fun x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽) =>
        (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x r i) = O i) ∧
          blockHammingWt (x r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
        (∀ j : Fin J,
          τ * (b : ℝ) * (m : ℝ) < (blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), c_piv j r • x r i) : ℝ) ∧
          blockHammingWt (fun i => (a_piv j : 𝔽) • x (piv j) i + ∑ r : Fin (ℓ + 1), c_piv j r • x r i) ≤
            Nat.floor (p * (b * m : ℝ)))).card : ℝ) ≤
      (z_star⁻¹ * cosetBudget U p z_star O) ^ (ℓ + 1) * (Fintype.card 𝔽 : ℝ) ^ (-(J : ℝ) * γ' * (m : ℝ)) := by
  let R : ℕ := Nat.floor (p * (b * m : ℝ))
  let B_O : Finset (Fin m → Fin b → 𝔽) := univ.filter fun y =>
    (∀ i : Fin m, Submodule.Quotient.mk (p := U) (y i) = O i) ∧ blockHammingWt y ≤ R
  have hB_O_le : (B_O.card : ℝ) ≤ z_star⁻¹ * cosetBudget U p z_star O := by
    have h1 := ball_in_coset_le U hp0 hz0 hz1 hF O
    obtain ⟨hβ0, hβ1⟩ := cosetBeta_mem_Ioo U hz0 hz1
    have hβpow : (cosetBeta U z_star) ^ (nonzeroCosetCount O) ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    have hM_nn : 0 ≤ z_star⁻¹ * cosetBudget U p z_star O := by unfold cosetBudget; positivity
    exact h1.trans (mul_le_of_le_one_right hM_nn hβpow)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  -- Induct on `k ≤ ℓ + 1`: count of `x : Fin k → (Fin m → Fin b → 𝔽)` satisfying `x r ∈ B_O` and
  -- every pivot constraint with `(piv j).1 < k`!
  let pivCount : ℕ → ℕ := fun k => (univ.filter fun j : Fin J => (piv j).1 < k).card
  have hind : ∀ (k : ℕ) (hk : k ≤ ℓ + 1),
      ((univ.filter fun x : Fin k → (Fin m → Fin b → 𝔽) =>
          (∀ r : Fin k, x r ∈ B_O) ∧
          (∀ j : Fin J, (hj : (piv j).1 < k) →
            τ * (b : ℝ) * (m : ℝ) < (blockHammingWt (fun i =>
              ∑ r : Fin k, c_piv j ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) : ℝ) ∧
            blockHammingWt (fun i =>
              (a_piv j : 𝔽) • x ⟨(piv j).1, hj⟩ i +
              ∑ r : Fin k, c_piv j ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) ≤ R)).card : ℝ) ≤
        (z_star⁻¹ * cosetBudget U p z_star O) ^ k *
          (Fintype.card 𝔽 : ℝ) ^ (-(pivCount k : ℝ) * γ' * (m : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      have hp0_cnt : pivCount 0 = 0 := by simp [pivCount]
      rw [hp0_cnt]; simp only [pow_zero, Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
      have hcard1 : (univ.filter fun x : Fin 0 → (Fin m → Fin b → 𝔽) =>
            (∀ r : Fin 0, x r ∈ B_O) ∧
            (∀ j : Fin J, (hj : (piv j).1 < 0) →
              τ * (b : ℝ) * (m : ℝ) < (blockHammingWt (fun i =>
                ∑ r : Fin 0, c_piv j ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) : ℝ) ∧
              blockHammingWt (fun i =>
                (a_piv j : 𝔽) • x ⟨(piv j).1, hj⟩ i +
                ∑ r : Fin 0, c_piv j ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) ≤ R)).card ≤ 1 := by
        have := Finset.card_le_univ (univ.filter fun x : Fin 0 → (Fin m → Fin b → 𝔽) =>
          (∀ r : Fin 0, x r ∈ B_O) ∧
          (∀ j : Fin J, (hj : (piv j).1 < 0) →
            τ * (b : ℝ) * (m : ℝ) < (blockHammingWt (fun i =>
              ∑ r : Fin 0, c_piv j ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) : ℝ) ∧
            blockHammingWt (fun i =>
              (a_piv j : 𝔽) • x ⟨(piv j).1, hj⟩ i +
              ∑ r : Fin 0, c_piv j ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) ≤ R))
        simpa using this
      exact_mod_cast hcard1
    | succ k ih =>
      -- Fiber over `x ∘ Fin.castSucc : Fin k → _`:
      let S_prev := univ.filter fun x : Fin k → (Fin m → Fin b → 𝔽) =>
        (∀ r : Fin k, x r ∈ B_O) ∧
        (∀ j : Fin J, (hj : (piv j).1 < k) →
          τ * (b : ℝ) * (m : ℝ) < (blockHammingWt (fun i =>
            ∑ r : Fin k, c_piv j ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ • x r i) : ℝ) ∧
          blockHammingWt (fun i =>
            (a_piv j : 𝔽) • x ⟨(piv j).1, hj⟩ i +
            ∑ r : Fin k, c_piv j ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ • x r i) ≤ R)
      let S_curr := univ.filter fun x : Fin (k + 1) → (Fin m → Fin b → 𝔽) =>
        (∀ r : Fin (k + 1), x r ∈ B_O) ∧
        (∀ j : Fin J, (hj : (piv j).1 < k + 1) →
          τ * (b : ℝ) * (m : ℝ) < (blockHammingWt (fun i =>
            ∑ r : Fin (k + 1), c_piv j ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) : ℝ) ∧
          blockHammingWt (fun i =>
            (a_piv j : 𝔽) • x ⟨(piv j).1, hj⟩ i +
            ∑ r : Fin (k + 1), c_piv j ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) ≤ R)
      let restr : (Fin (k + 1) → (Fin m → Fin b → 𝔽)) → (Fin k → (Fin m → Fin b → 𝔽)) :=
        fun x r => x r.castSucc
      have hmaps : ∀ x ∈ S_curr, restr x ∈ S_prev := by
        intro x hx
        simp only [S_curr, S_prev, mem_filter, mem_univ, true_and] at hx ⊢
        refine ⟨fun r => hx.1 r.castSucc, fun j hj => ?_⟩
        have hsum_eq : ∀ i : Fin m,
            (∑ r : Fin k, c_piv j ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ • restr x r i) =
            ∑ r : Fin (k + 1), c_piv j ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i := by
          intro i
          rw [Fin.sum_univ_castSucc]
          have hlast0 : c_piv j ⟨k, hk⟩ = 0 := hc_supp j ⟨k, hk⟩ (by exact Fin.mk_le_mk.mpr (by omega))
          simp [hlast0, restr]
        have hcur := hx.2 j (by omega)
        simpa [hsum_eq, restr] using hcur
      have htot := Finset.card_eq_sum_card_fiberwise (f := restr) (s := S_curr) (t := S_prev) hmaps
      by_cases hex_piv : ∃ j₀ : Fin J, (piv j₀).1 = k
      · obtain ⟨j₀, hj₀⟩ := hex_piv
        have hpiv_succ : pivCount (k + 1) = pivCount k + 1 := by
          dsimp only [pivCount]
          have hstep : (univ.filter fun j : Fin J => (piv j).1 < k + 1) =
              insert j₀ (univ.filter fun j : Fin J => (piv j).1 < k) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
            constructor
            · intro hlt
              by_cases heq : (piv j).1 = k
              · left; exact hpiv_mono.injective (Fin.ext (heq.trans hj₀.symm))
              · right; omega
            · rintro (rfl | hlt) <;> omega
          rw [hstep, Finset.card_insert_of_notMem (by simp [hj₀])]
        have hfib_le : ∀ x₀ ∈ S_prev,
            ((S_curr.filter fun x => restr x = x₀).card : ℝ) ≤
              z_star⁻¹ * cosetBudget U p z_star O * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ)) := by
          intro x₀ hx₀
          let v₀ : Fin m → Fin b → 𝔽 := fun i =>
            ∑ r : Fin k, c_piv j₀ ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ • x₀ r i
          by_cases hv_big : τ * (b : ℝ) * (m : ℝ) < (blockHammingWt v₀ : ℝ)
          · have hv_coset : ∀ i : Fin m, Submodule.Quotient.mk (p := U) (v₀ i) = (1 - (a_piv j₀ : 𝔽)) • O i := by
              intro i
              have hsum_c : ∑ r : Fin k, c_piv j₀ ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ = 1 - (a_piv j₀ : 𝔽) := by
                rw [← hc_sum j₀]
                symm
                rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin (ℓ + 1))) (fun r => r.1 < k)]
                have h2 : ∑ r ∈ univ.filter (fun r : Fin (ℓ + 1) => ¬ r.1 < k), c_piv j₀ r = 0 :=
                  Finset.sum_eq_zero fun r hr => hc_supp j₀ r (Fin.mk_le_mk.mpr (by
                    have := (mem_filter.mp hr).2; omega))
                rw [h2, add_zero]
                symm
                refine Finset.sum_nbij (fun r : Fin k => (⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ : Fin (ℓ + 1))) ?_ ?_ ?_ ?_
                · intro r _; exact mem_filter.mpr ⟨mem_univ _, r.2⟩
                · intro r₁ _ r₂ _ h; have hv := congr_arg Fin.val h; exact Fin.ext hv
                · intro r hr; exact ⟨⟨r.1, (mem_filter.mp hr).2⟩, mem_univ _, Fin.ext rfl⟩
                · intro r _; rfl
              change Submodule.mkQ U (∑ r : Fin k, c_piv j₀ ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ • x₀ r i) = _
              rw [map_sum]
              have h1 : ∀ r : Fin k, Submodule.mkQ U (c_piv j₀ ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ • x₀ r i) =
                  c_piv j₀ ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ • O i := by
                intro r; rw [map_smul, Submodule.mkQ_apply, (mem_filter.mp ((mem_filter.mp hx₀).2.1 r)).2.1 i]
              simp_rw [h1, ← Finset.sum_smul, hsum_c]
            have hinj : (S_curr.filter fun x => restr x = x₀).card ≤
                (univ.filter fun y : Fin m → Fin b → 𝔽 =>
                  (∀ i : Fin m, Submodule.Quotient.mk (p := U) (y i) = O i) ∧
                  blockHammingWt y ≤ R ∧
                  blockHammingWt (fun i => (a_piv j₀ : 𝔽) • y i + v₀ i) ≤ R).card := by
              refine Finset.card_le_card_of_injOn (fun x => x (Fin.last k)) ?_ ?_
              · intro x hx
                simp only [Finset.mem_coe, S_curr, mem_filter, mem_univ, true_and] at hx ⊢
                have hlast := mem_filter.mp (hx.1.1 (Fin.last k))
                refine ⟨hlast.2.1, hlast.2.2, ?_⟩
                have hcur := (hx.1.2 j₀ (by omega)).2
                have hsum_eq : ∀ i : Fin m,
                    (∑ r : Fin (k + 1), c_piv j₀ ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) = v₀ i := by
                  intro i; rw [Fin.sum_univ_castSucc]
                  have hlast0 : c_piv j₀ ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩ = 0 :=
                    hc_supp j₀ _ (Fin.mk_le_mk.mpr (by simp; omega))
                  rw [hlast0, zero_smul, add_zero]
                  apply Finset.sum_congr rfl; intro r _; rw [← hx.2]; rfl
                have hlast_eq : x ⟨(piv j₀).1, by omega⟩ = x (Fin.last k) := by
                  congr 1; exact Fin.ext hj₀
                simpa [hsum_eq, hlast_eq] using hcur
              · intro x₁ hx₁ x₂ hx₂ heq
                simp only [Finset.mem_coe, mem_filter] at hx₁ hx₂
                funext r
                rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
                · exact (congr_fun hx₁.2 r').trans (congr_fun hx₂.2 r').symm
                · exact heq
            exact (Nat.cast_le.mpr hinj).trans (hcs O (a_piv j₀) v₀ hv_coset hv_big)
          · -- If `wt(v₀) ≤ τ b m`, fiber is empty!
            have hemp : S_curr.filter (fun x => restr x = x₀) = ∅ := by
              ext x; simp only [S_curr, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
              rintro ⟨⟨_, h2⟩, hres⟩
              have hcur := (h2 j₀ (by omega)).1
              have hsum_eq : ∀ i : Fin m,
                  (∑ r : Fin (k + 1), c_piv j₀ ⟨r.1, lt_of_lt_of_le r.2 hk⟩ • x r i) = v₀ i := by
                intro i; rw [Fin.sum_univ_castSucc]
                have hlast0 : c_piv j₀ ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩ = 0 :=
                  hc_supp j₀ _ (Fin.mk_le_mk.mpr (by simp; omega))
                rw [hlast0, zero_smul, add_zero]
                apply Finset.sum_congr rfl; intro r _; rw [← hres]; rfl
              exact hv_big (by simpa [hsum_eq] using hcur)
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            have hβ0 := (cosetBeta_mem_Ioo U hz0 hz1).1
            unfold cosetBudget; positivity
        calc (S_curr.card : ℝ)
            = ∑ x₀ ∈ S_prev, ((S_curr.filter fun x => restr x = x₀).card : ℝ) := by rw [htot, Nat.cast_sum]
          _ ≤ ∑ _x₀ ∈ S_prev, (z_star⁻¹ * cosetBudget U p z_star O * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ))) :=
              Finset.sum_le_sum hfib_le
          _ = (S_prev.card : ℝ) * (z_star⁻¹ * cosetBudget U p z_star O * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ))) := by simp
          _ ≤ ((z_star⁻¹ * cosetBudget U p z_star O) ^ k * (Fintype.card 𝔽 : ℝ) ^ (-(pivCount k : ℝ) * γ' * (m : ℝ))) *
                (z_star⁻¹ * cosetBudget U p z_star O * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ))) :=
              mul_le_mul_of_nonneg_right (ih (by omega)) (by
                have hβ0 := (cosetBeta_mem_Ioo U hz0 hz1).1; unfold cosetBudget; positivity)
          _ = (z_star⁻¹ * cosetBudget U p z_star O) ^ (k + 1) *
                (Fintype.card 𝔽 : ℝ) ^ (-(pivCount (k + 1) : ℝ) * γ' * (m : ℝ)) := by
              rw [hpiv_succ, pow_succ]
              have hexp : (Fintype.card 𝔽 : ℝ) ^ (-(pivCount k : ℝ) * γ' * (m : ℝ)) * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ)) =
                  (Fintype.card 𝔽 : ℝ) ^ (-((pivCount k + 1 : ℕ) : ℝ) * γ' * (m : ℝ)) := by
                rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
              calc _ = ((z_star⁻¹ * cosetBudget U p z_star O) ^ k * (z_star⁻¹ * cosetBudget U p z_star O)) *
                       ((Fintype.card 𝔽 : ℝ) ^ (-(pivCount k : ℝ) * γ' * (m : ℝ)) * (Fintype.card 𝔽 : ℝ) ^ (-γ' * (m : ℝ))) := by ring
                _ = _ := by rw [hexp]
      · -- `k` is not a pivot index: `pivCount (k + 1) = pivCount k` and fiber size `≤ |B_O|`
        have hpiv_eq : pivCount (k + 1) = pivCount k := by
          dsimp only [pivCount]; congr 1; ext j
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro hlt; by_contra hge; exact hex_piv ⟨j, by omega⟩
          · intro hlt; omega
        have hfib_le : ∀ x₀ ∈ S_prev, ((S_curr.filter fun x => restr x = x₀).card : ℝ) ≤
            z_star⁻¹ * cosetBudget U p z_star O := by
          intro x₀ _
          have hinj : (S_curr.filter fun x => restr x = x₀).card ≤ B_O.card := by
            refine Finset.card_le_card_of_injOn (fun x => x (Fin.last k)) ?_ ?_
            · intro x hx; exact (mem_filter.mp (mem_filter.mp hx).1).2.1 (Fin.last k)
            · intro x₁ hx₁ x₂ hx₂ heq
              simp only [Finset.mem_coe, mem_filter] at hx₁ hx₂
              funext r
              rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
              · exact (congr_fun hx₁.2 r').trans (congr_fun hx₂.2 r').symm
              · exact heq
          exact (Nat.cast_le.mpr hinj).trans hB_O_le
        calc (S_curr.card : ℝ)
            = ∑ x₀ ∈ S_prev, ((S_curr.filter fun x => restr x = x₀).card : ℝ) := by rw [htot, Nat.cast_sum]
          _ ≤ ∑ _x₀ ∈ S_prev, (z_star⁻¹ * cosetBudget U p z_star O) := Finset.sum_le_sum hfib_le
          _ = (S_prev.card : ℝ) * (z_star⁻¹ * cosetBudget U p z_star O) := by simp
          _ ≤ ((z_star⁻¹ * cosetBudget U p z_star O) ^ k * (Fintype.card 𝔽 : ℝ) ^ (-(pivCount k : ℝ) * γ' * (m : ℝ))) *
                (z_star⁻¹ * cosetBudget U p z_star O) :=
              mul_le_mul_of_nonneg_right (ih (by omega)) (by
                have hβ0 := (cosetBeta_mem_Ioo U hz0 hz1).1; unfold cosetBudget; positivity)
          _ = (z_star⁻¹ * cosetBudget U p z_star O) ^ (k + 1) *
                (Fintype.card 𝔽 : ℝ) ^ (-(pivCount (k + 1) : ℝ) * γ' * (m : ℝ)) := by
              rw [hpiv_eq, pow_succ]; ring
  have hpiv_all : pivCount (ℓ + 1) = J := by
    dsimp only [pivCount]
    have : (univ.filter fun j : Fin J => (piv j).1 < ℓ + 1) = univ := by
      ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; exact (piv j).isLt
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hfinal := hind (ℓ + 1) le_rfl
  rw [hpiv_all] at hfinal
  refine le_trans (le_of_eq ?_) hfinal
  congr 2; ext x; simp only [B_O, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j _ => ?_⟩
    simpa [Fin.eta] using h2 j
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    simpa [Fin.eta] using h2 j (piv j).isLt

set_option maxHeartbeats 1600000 in
/-- Helper: Any feasible `(L + 1)`-list in `C` of affine rank `ℓ < L` gives an affine basis
`x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽)` in a single coset `O` of `U^m` realizing an affine pattern
`S` of size `L + 1` containing the standard basis, with `W(x) = span{x r - x 0} ≤ C` of dimension `ℓ`. -/
private lemma extract_smaller_rank_pattern {b m L : ℕ} (hL : 2 ≤ L)
    (U : Submodule 𝔽 (Fin b → 𝔽)) (p : ℝ) (C : Submodule 𝔽 (Fin m → U))
    (hC : HasSmallerRankList (L := L) U p C) :
    ∃ (ℓ : ℕ), 1 ≤ ℓ ∧ ℓ < L ∧ L + 1 ≤ Fintype.card 𝔽 ^ ℓ ∧
      ∃ (S : Finset (Fin (ℓ + 1) → 𝔽)),
        S.card = L + 1 ∧
        (∀ s ∈ S, ∑ r : Fin (ℓ + 1), s r = 1) ∧
        (∀ r : Fin (ℓ + 1), Pi.single (M := fun _ => 𝔽) r (1 : 𝔽) ∈ S) ∧
      ∃ (O : Fin m → (Fin b → 𝔽) ⧸ U) (x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽)),
        (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x r i) = O i) ∧
          blockHammingWt (x r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
        (∀ s ∈ S, blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), s r • x r i) ≤
          Nat.floor (p * (b * m : ℝ))) ∧
        (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) →
          ∃ u : Fin m → U, u ∈ C ∧ embedBlock U u = (fun i => ∑ r, c r • x r i)) ∧
        (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
          (fun i => ∑ r, c r • x r i) ≠ 0) ∧
        ∃ W : Submodule 𝔽 (Fin m → U),
          Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
          (∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => x r.succ i - x 0 i)) := by
  obtain ⟨y, c, hc_inj, hc_mem, hc_dist, hrank_lt⟩ := hC
  let W : Submodule 𝔽 (Fin m → U) :=
    Submodule.span 𝔽 (Set.range fun i : Fin L => c i.castSucc - c (Fin.last L))
  let ℓ : ℕ := Module.finrank 𝔽 W
  have hℓ_lt : ℓ < L := hrank_lt
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hℓ0
    have h01 : c ⟨0, by omega⟩ - c (Fin.last L) = 0 := by
      have hmem : c ⟨0, by omega⟩ - c (Fin.last L) ∈ W :=
        Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      rwa [hWbot, Submodule.mem_bot] at hmem
    have heq := hc_inj (sub_eq_zero.mp h01)
    have hval := congr_arg Fin.val heq
    simp at hval; omega
  have hW_le_C : W ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact C.sub_mem (hc_mem i.castSucc) (hc_mem (Fin.last L))
  -- `c i - c (Fin.last L)` are `L + 1` distinct elements of `W`, so `L + 1 ≤ |W| = q^ℓ`
  have hcard_W : L + 1 ≤ Fintype.card 𝔽 ^ ℓ := by
    have h1 : Fintype.card (Fin (L + 1)) ≤ Fintype.card W := by
      have hmem : ∀ i : Fin (L + 1), c i - c (Fin.last L) ∈ W := by
        intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact Submodule.subset_span ⟨j, rfl⟩
        · rw [sub_self]; exact W.zero_mem
      refine Fintype.card_le_of_injective (fun i : Fin (L + 1) => ⟨c i - c (Fin.last L), hmem i⟩) ?_
      intro i₁ i₂ heq
      exact hc_inj (sub_left_injective (congr_arg Subtype.val heq))
    rw [Fintype.card_fin, Module.card_eq_pow_finrank (K := 𝔽) (V := W)] at h1
    exact h1
  -- Extract a basis of `W` from the spanning family `fun i : Fin L => c i.castSucc - c (Fin.last L)`!
  let gen : Fin L → W := fun i => ⟨c i.castSucc - c (Fin.last L), Submodule.subset_span ⟨i, rfl⟩⟩
  have hspan_top : Submodule.span 𝔽 (Set.range gen) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have himg : W.subtype '' Set.range gen = Set.range (fun i : Fin L => c i.castSucc - c (Fin.last L)) := by
      ext v; simp [gen]
    rw [himg]
  -- Actually, `Module.Basis.exists_subset_basis` directly gives a subset of `Set.range gen` forming a basis of `W`!
  -- Let's use `exists_linearIndependent` directly on `Set.range gen` (or `Module.finBasis 𝔽 W` — wait,
  -- we need the basis elements to be AMONG `c i - c (Fin.last L)` so `e_0, ..., e_ℓ ∈ S`!).
  -- `exists_linearIndependent` gives `I ⊆ Set.range gen` linearly independent spanning `W`!
  obtain ⟨B_set, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent 𝔽 (Set.range gen)
  have hB_fin : B_set.Finite := Set.toFinite B_set
  let B_fin : Finset W := hB_fin.toFinset
  have hB_li_finset : LinearIndependent 𝔽 (fun b : B_fin => b.1) :=
    hB_li.comp (fun b : B_fin => (⟨b.1, hB_fin.mem_toFinset.mp b.2⟩ : B_set))
      (fun _ _ h => Subtype.ext (congr_arg (Subtype.val : B_set → W) h))
  have hB_card : B_fin.card = ℓ := by
    have hspan_W : Submodule.span 𝔽 (B_fin : Set W) = ⊤ := by
      have hcoe : (B_fin : Set W) = B_set := hB_fin.coe_toFinset
      rw [hcoe, hB_span, hspan_top]
    have hdim := finrank_span_eq_card hB_li_finset
    have hran : Set.range (fun b : B_fin => b.1) = (B_fin : Set W) := by
      ext w; exact ⟨by rintro ⟨b, rfl⟩; exact b.2, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
    rw [hran, hspan_W, finrank_top, Fintype.card_coe] at hdim
    exact hdim.symm
  let eB : Fin ℓ ≃ B_fin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB_card])).symm
  let B_vec : Fin ℓ → W := fun r => (eB r).1
  have hB_li_fin : LinearIndependent 𝔽 B_vec := hB_li_finset.comp eB eB.injective
  have hB_span_fin : Submodule.span 𝔽 (Set.range B_vec) = ⊤ := by
    have hr : Set.range B_vec = (B_fin : Set W) := by
      ext w; simp only [Set.mem_range, B_vec, Finset.mem_coe]
      exact ⟨fun ⟨r, hr⟩ => hr ▸ (eB r).2, fun hw => ⟨eB.symm ⟨w, hw⟩, by simp⟩⟩
    rw [hr, hB_fin.coe_toFinset, hB_span, hspan_top]
  let bas : Module.Basis (Fin ℓ) 𝔽 W := Module.Basis.mk hB_li_fin (le_of_eq hB_span_fin.symm)
  -- Define shifted error vectors `x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽)`
  -- `y' = y - embedBlock U (c (Fin.last L))`, `x 0 = -y'`, `x r.succ = embedBlock U (B_vec r).1 - y'`
  let y' : Fin m → Fin b → 𝔽 := fun i => y i - embedBlock U (c (Fin.last L)) i
  let O : Fin m → (Fin b → 𝔽) ⧸ U := fun i => Submodule.Quotient.mk (p := U) (-y' i)
  let x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽) :=
    Fin.cons (fun i => -y' i) (fun r i => embedBlock U (B_vec r).1 i - y' i)
  -- Express every `c i - c (Fin.last L) ∈ W` in basis `bas`:
  have hmem_W : ∀ i : Fin (L + 1), c i - c (Fin.last L) ∈ W := by
    intro i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Submodule.subset_span ⟨j, rfl⟩
    · rw [sub_self]; exact W.zero_mem
  let coeff_i : Fin (L + 1) → Fin (ℓ + 1) → 𝔽 := fun i =>
    let coords := bas.repr ⟨c i - c (Fin.last L), hmem_W i⟩
    Fin.cons (1 - ∑ r : Fin ℓ, coords r) (fun r => coords r)
  let S : Finset (Fin (ℓ + 1) → 𝔽) := univ.image coeff_i
  have hcoeff_inj : Function.Injective coeff_i := by
    intro i₁ i₂ heq
    have hcoords : ∀ r : Fin ℓ, bas.repr ⟨c i₁ - c (Fin.last L), hmem_W i₁⟩ r =
        bas.repr ⟨c i₂ - c (Fin.last L), hmem_W i₂⟩ r := fun r => by
      have := congr_fun heq r.succ
      simpa [coeff_i] using this
    have hrepr : bas.repr ⟨c i₁ - c (Fin.last L), hmem_W i₁⟩ =
        bas.repr ⟨c i₂ - c (Fin.last L), hmem_W i₂⟩ := Finsupp.ext hcoords
    exact hc_inj (sub_left_injective (congr_arg Subtype.val (bas.repr.injective hrepr)))
  refine ⟨ℓ, hℓ_pos, hℓ_lt, hcard_W, S, ?_, ?_, ?_, O, x, ?_, ?_, ?_, ?_, W, rfl, hW_le_C, ?_⟩
  · dsimp only [S]; rw [Finset.card_image_of_injective _ hcoeff_inj, Finset.card_univ, Fintype.card_fin]
  · intro s hs; rcases mem_image.mp hs with ⟨i, _, rfl⟩
    rw [Fin.sum_univ_succ]; simp [coeff_i]
  · intro r
    refine Fin.cases ?_ (fun r' => ?_) r
    · -- `Pi.single 0 1 = coeff_i (Fin.last L)`
      refine mem_image.mpr ⟨Fin.last L, mem_univ _, ?_⟩
      funext k
      have hzeroW : (⟨c (Fin.last L) - c (Fin.last L), hmem_W (Fin.last L)⟩ : W) = 0 :=
        Subtype.ext (sub_self _)
      have hrepr0 : bas.repr ⟨c (Fin.last L) - c (Fin.last L), hmem_W (Fin.last L)⟩ = 0 := by
        rw [hzeroW]; exact bas.repr.map_zero
      refine Fin.cases ?_ (fun k' => ?_) k
      · dsimp only [coeff_i]; rw [hrepr0]; simp
      · dsimp only [coeff_i]; rw [hrepr0]; simp [Pi.single_eq_of_ne (Fin.succ_ne_zero k')]
    · -- `Pi.single r'.succ 1 = coeff_i j.castSucc` where `gen j = B_vec r'`
      have hmem_ran : B_vec r' ∈ Set.range gen := hB_sub (hB_fin.mem_toFinset.mp (eB r').2)
      rcases hmem_ran with ⟨j, hj⟩
      refine mem_image.mpr ⟨j.castSucc, mem_univ _, ?_⟩
      have hrepr : bas.repr ⟨c j.castSucc - c (Fin.last L), hmem_W j.castSucc⟩ = Finsupp.single r' 1 := by
        have h1 : (⟨c j.castSucc - c (Fin.last L), hmem_W j.castSucc⟩ : W) = bas r' := by
          dsimp only [bas]; rw [Module.Basis.coe_mk]; exact hj
        rw [h1, bas.repr_self]
      funext k
      refine Fin.cases ?_ (fun k' => ?_) k
      · simp [coeff_i, hrepr, Finsupp.single_apply, Finset.sum_ite_eq', Fin.succ_ne_zero]
      · simp only [coeff_i, Fin.cons_succ, hrepr, Finsupp.single_apply]
        by_cases hk : k' = r'
        · subst hk; simp
        · simp [hk, Ne.symm hk, Pi.single_eq_of_ne (fun h => hk (Fin.succ_injective _ h))]
  · -- Each `x r` lies in `O ∩ B(0, R)`
    intro r
    refine Fin.cases ?_ (fun r' => ?_) r
    · refine ⟨fun _ => rfl, ?_⟩
      have hdist := hc_dist (Fin.last L)
      have heq : blockHammingWt (x 0) = blockHammingDist (embedBlock U (c (Fin.last L))) y := by
        unfold blockHammingDist; congr 1; funext i; simp [x, y']
      rw [heq]; exact hdist
    · have hmem_ran : B_vec r' ∈ Set.range gen := hB_sub (hB_fin.mem_toFinset.mp (eB r').2)
      rcases hmem_ran with ⟨j, hj⟩
      refine ⟨fun i => ?_, ?_⟩
      · simp only [x, O, Fin.cons_succ]
        change Submodule.Quotient.mk (p := U) (((B_vec r').1 i).1 - y' i) = Submodule.Quotient.mk (p := U) (-y' i)
        rw [sub_eq_add_neg, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero U).mpr ((B_vec r').1 i).2, zero_add]
      · have hdist := hc_dist j.castSucc
        have heq : blockHammingWt (x r'.succ) = blockHammingDist (embedBlock U (c j.castSucc)) y := by
          unfold blockHammingDist; congr 1; funext i
          have hB : (B_vec r').1 = c j.castSucc - c (Fin.last L) := congr_arg Subtype.val hj.symm
          simp only [x, Fin.cons_succ, y', hB, embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Submodule.coe_sub]
          abel
        rw [heq]; exact hdist
  · -- Each `s ∈ S` gives `wt(∑ r, s r • x r) ≤ R`
    intro s hs
    rcases mem_image.mp hs with ⟨j, _, rfl⟩
    have hdist := hc_dist j
    have hcomb : ∀ i : Fin m, (∑ r : Fin (ℓ + 1), coeff_i j r • x r i) =
        embedBlock U (c j) i - y i := by
      intro i
      rw [Fin.sum_univ_succ]
      simp only [coeff_i, Fin.cons_zero, Fin.cons_succ, x]
      have hlin : ∑ r : Fin ℓ, bas.repr ⟨c j - c (Fin.last L), hmem_W j⟩ r • embedBlock U (B_vec r).1 i =
          embedBlock U (c j - c (Fin.last L)) i := by
        have hsum_W := bas.sum_repr ⟨c j - c (Fin.last L), hmem_W j⟩
        have hcoe : (∑ r : Fin ℓ, bas.repr ⟨c j - c (Fin.last L), hmem_W j⟩ r • (B_vec r).1) =
            c j - c (Fin.last L) := by
          have := congr_arg Subtype.val hsum_W
          simpa [bas, Submodule.coe_sum, SetLike.val_smul] using this
        conv_rhs => rw [← hcoe]
        simp [embedBlock, Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, SetLike.val_smul]
      have hsplit : ∑ r : Fin ℓ, bas.repr ⟨c j - c (Fin.last L), hmem_W j⟩ r • (embedBlock U (B_vec r).1 i - y' i) =
          (∑ r : Fin ℓ, bas.repr ⟨c j - c (Fin.last L), hmem_W j⟩ r • embedBlock U (B_vec r).1 i) -
          (∑ r : Fin ℓ, bas.repr ⟨c j - c (Fin.last L), hmem_W j⟩ r) • y' i := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [hsplit, hlin, sub_smul, one_smul, smul_neg]
      simp only [y', embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Submodule.coe_sub]; abel
    have heq : blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), coeff_i j r • x r i) =
        blockHammingDist (embedBlock U (c j)) y := by
      unfold blockHammingDist; congr 1; funext i; exact hcomb i
    rw [heq]; exact hdist
  · -- Zero-sum combination lies in `C`
    intro a ha0
    refine ⟨∑ r : Fin ℓ, a r.succ • (B_vec r).1, C.sum_mem fun r _ => C.smul_mem _ (hW_le_C (B_vec r).2), ?_⟩
    funext i
    rw [Fin.sum_univ_succ]
    have ha_0 : a 0 = -(∑ r : Fin ℓ, a r.succ) := eq_neg_of_add_eq_zero_left (by rwa [Fin.sum_univ_succ] at ha0)
    rw [ha_0]
    have hsplit : ∑ r : Fin ℓ, a r.succ • x r.succ i =
        (∑ r : Fin ℓ, a r.succ • embedBlock U (B_vec r).1 i) - (∑ r : Fin ℓ, a r.succ) • y' i := by
      simp_rw [x, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hsplit]
    have h0 : (-(∑ r : Fin ℓ, a r.succ)) • x 0 i = (∑ r : Fin ℓ, a r.succ) • y' i := by
      simp [x]
    rw [h0]
    simp only [embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, SetLike.val_smul]
    abel
  · -- Nontrivial zero-sum combination is nonzero!
    intro a ha0 ⟨r₀, hr₀⟩ hzero
    have hlin0 : ∑ r : Fin ℓ, a r.succ • B_vec r = 0 := by
      apply Subtype.ext; funext i; apply Subtype.ext
      have hi := congr_fun hzero i
      rw [Fin.sum_univ_succ] at hi
      have ha_0 : a 0 = -(∑ r : Fin ℓ, a r.succ) := eq_neg_of_add_eq_zero_left (by rwa [Fin.sum_univ_succ] at ha0)
      rw [ha_0] at hi
      have hsplit : ∑ r : Fin ℓ, a r.succ • x r.succ i =
          (∑ r : Fin ℓ, a r.succ • embedBlock U (B_vec r).1 i) - (∑ r : Fin ℓ, a r.succ) • y' i := by
        simp_rw [x, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [hsplit] at hi
      have h0 : (-(∑ r : Fin ℓ, a r.succ)) • x 0 i = (∑ r : Fin ℓ, a r.succ) • y' i := by simp [x]
      rw [h0] at hi
      have hsum_zero : ∑ r : Fin ℓ, a r.succ • embedBlock U (B_vec r).1 i = 0 := by
        simpa [add_sub_cancel_left] using hi
      have hcoe_sum : ((∑ r : Fin ℓ, a r.succ • B_vec r).1 i).1 =
          ∑ r : Fin ℓ, a r.succ • embedBlock U (B_vec r).1 i := by
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, embedBlock,
          LinearMap.coe_mk, AddHom.coe_mk]
      rw [hcoe_sum]
      exact hsum_zero
    have hall0 : ∀ r : Fin ℓ, a r.succ = 0 := by
      have hlin_bas : ∑ r : Fin ℓ, a r.succ • bas r = 0 := by
        have hEq : ∀ r : Fin ℓ, bas r = B_vec r := fun r => by dsimp only [bas]; rw [Module.Basis.coe_mk]
        simp_rw [hEq]; exact hlin0
      have hsymm : bas.repr.symm (Finsupp.equivFunOnFinite.symm (fun r : Fin ℓ => a r.succ)) = 0 := by
        rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
        · exact hlin_bas
        · intro _; exact zero_smul _ _
      have hf0 : Finsupp.equivFunOnFinite.symm (fun r : Fin ℓ => a r.succ) = 0 :=
        bas.repr.symm.injective (hsymm.trans bas.repr.symm.map_zero.symm)
      intro r
      exact congr_arg (fun f => f r) hf0
    revert hr₀
    refine Fin.cases ?_ (fun r' => ?_) r₀
    · intro h0; rw [Fin.sum_univ_succ] at ha0
      simp only [hall0, Finset.sum_const_zero, add_zero] at ha0; exact h0 ha0
    · intro hr'; exact hr' (hall0 r')
  · -- `x r.succ - x 0 = embedBlock U (B_vec r)`
    intro r
    refine ⟨(B_vec r).1, (B_vec r).2, ?_⟩
    funext i; simp [x, embedBlock]

/-- Helper: `qEntropy q τ → 0` as `τ → 0⁺`, so for any `ε > 0` there exists `τ ∈ (0, 1 - 1/q)`
with `qEntropy q τ < ε`. -/
lemma exists_tau_qEntropy_lt {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 - 1 / (q : ℝ) ∧ qEntropy q τ < ε := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := logq_pos_base hq
  -- Note `qEntropy q τ → 0` as `τ → 0` by continuity of `-x log x` at `0`!
  have hcont : ContinuousAt (fun x : ℝ => qEntropy q x) 0 := by
    unfold qEntropy logq
    have h1 : ContinuousAt (fun x : ℝ => x * Real.log x) 0 := Real.continuous_mul_log.continuousAt
    have h2 : ContinuousAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) 0 :=
      Real.continuous_mul_log.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
    have h3 : ContinuousAt (fun x : ℝ => x * (Real.log ((q : ℝ) - 1) / Real.log (q : ℝ))) 0 :=
      (continuous_id.mul continuous_const).continuousAt
    have h4 : ContinuousAt (fun x : ℝ => -(x * Real.log x / Real.log (q : ℝ))) 0 :=
      (h1.div_const _).neg
    have h5 : ContinuousAt (fun x : ℝ => -((1 - x) * Real.log (1 - x) / Real.log (q : ℝ))) 0 :=
      (h2.div_const _).neg
    have heq : (fun x : ℝ => -(x * (Real.log x / Real.log (q : ℝ))) -
        (1 - x) * (Real.log (1 - x) / Real.log (q : ℝ)) +
        x * (Real.log ((q : ℝ) - 1) / Real.log (q : ℝ))) =
        (fun x : ℝ => -(x * Real.log x / Real.log (q : ℝ)) +
          -((1 - x) * Real.log (1 - x) / Real.log (q : ℝ)) +
          x * (Real.log ((q : ℝ) - 1) / Real.log (q : ℝ))) := by
      ext x; ring
    have heq : qEntropy q =
        (fun x : ℝ => -(x * Real.log x / Real.log (q : ℝ)) +
          -((1 - x) * Real.log (1 - x) / Real.log (q : ℝ)) +
          x * (Real.log ((q : ℝ) - 1) / Real.log (q : ℝ))) := by
      ext x; unfold qEntropy logq; ring
    change ContinuousAt (qEntropy q) 0
    rw [heq]
    exact (h4.add h5).add h3
  have hval0 : qEntropy q 0 = 0 := by unfold qEntropy logq; simp
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε
  let τ : ℝ := min (δ / 2) ((1 - 1 / (q : ℝ)) / 2)
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; exact_mod_cast (by omega : 1 < q)
    linarith
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : τ < 1 - 1 / (q : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdist : dist τ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlt := hδ hdist
  rw [hval0, Real.dist_eq, sub_zero] at hlt
  exact ⟨τ, hτ0, hτ1, (le_abs_self _).trans_lt hlt⟩

/-- Union bound on the probability that a uniform `k`-subspace `C ≤ U^m` contains a nonzero
codeword of Hamming weight `≤ ⌊τ b m⌋`: at most `q^{m b h_q(τ) - (d m - k)}`. -/
lemma prob_small_weight_codeword_le {b m k : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hk : k ≤ Module.finrank 𝔽 U * m) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    (((kSubspaces U m k).filter fun C =>
        ∃ u : Fin m → U, u ∈ C ∧ u ≠ 0 ∧ blockHammingWt (embedBlock U u) ≤ Nat.floor (τ * (b * m : ℝ))).card : ℝ) /
      ((kSubspaces U m k).card : ℝ) ≤
      (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ -
        ((Module.finrank 𝔽 U * m - k : ℕ) : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hdim_Um : Module.finrank 𝔽 (Fin m → U) = Module.finrank 𝔽 U * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  let S_bad : Finset (Fin m → U) := univ.filter fun u =>
    u ≠ 0 ∧ blockHammingWt (embedBlock U u) ≤ Nat.floor (τ * (b * m : ℝ))
  -- Union bound over `u ∈ S_bad`
  have hcard_union : ((kSubspaces U m k).filter fun C =>
        ∃ u : Fin m → U, u ∈ C ∧ u ≠ 0 ∧ blockHammingWt (embedBlock U u) ≤ Nat.floor (τ * (b * m : ℝ))).card ≤
      ∑ u ∈ S_bad, ((kSubspaces U m k).filter fun C => Submodule.span 𝔽 {u} ≤ C).card := by
    have hsub : ((kSubspaces U m k).filter fun C =>
          ∃ u : Fin m → U, u ∈ C ∧ u ≠ 0 ∧ blockHammingWt (embedBlock U u) ≤ Nat.floor (τ * (b * m : ℝ))) ⊆
        S_bad.biUnion (fun u => (kSubspaces U m k).filter fun C => Submodule.span 𝔽 {u} ≤ C) := by
      intro C hC
      simp only [mem_filter] at hC
      obtain ⟨u, huC, hunz, huwt⟩ := hC.2
      rw [Finset.mem_biUnion]
      refine ⟨u, mem_filter.mpr ⟨mem_univ u, hunz, huwt⟩, mem_filter.mpr ⟨hC.1, ?_⟩⟩
      rw [Submodule.span_singleton_le_iff_mem]; exact huC
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hper_u : ∀ u ∈ S_bad,
      (((kSubspaces U m k).filter fun C => Submodule.span 𝔽 {u} ≤ C).card : ℝ) /
        ((kSubspaces U m k).card : ℝ) ≤
      (Fintype.card 𝔽 : ℝ) ^ (-((Module.finrank 𝔽 U * m - k : ℕ) : ℝ)) := by
    intro u hu
    have hunz : u ≠ 0 := (mem_filter.mp hu).2.1
    have hW1 : Module.finrank 𝔽 (Submodule.span 𝔽 ({u} : Set (Fin m → U))) = 1 :=
      finrank_span_singleton hunz
    have hle := subspace_incl_prob_le (V := Fin m → U) (k := k) (ℓ := 1)
      (hdim_Um ▸ hk) (Submodule.span 𝔽 {u}) hW1
    rw [hdim_Um, Nat.cast_one, mul_one] at hle
    have hfilt_eq : ((kSubspaces U m k).filter fun C => Submodule.span 𝔽 {u} ≤ C) =
        (univ.filter fun C : Submodule 𝔽 (Fin m → U) => Module.finrank 𝔽 C = k ∧ Submodule.span 𝔽 {u} ≤ C) := by
      ext C; simp [kSubspaces, and_assoc]
    rw [hfilt_eq]
    exact hle
  have hSbad_le : (S_bad.card : ℝ) ≤ (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ) := by
    have hinj : S_bad.card ≤ (univ.filter fun x : Fin m → Fin b → 𝔽 =>
        blockHammingWt x ≤ Nat.floor (τ * (b * m : ℝ))).card := by
      refine Finset.card_le_card_of_injOn (embedBlock U) ?_ ?_
      · intro u hu; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.2⟩
      · intro u₁ _ u₂ _ heq; funext i; exact Subtype.ext (congr_fun heq i)
    exact (Nat.cast_le.mpr hinj).trans (ball_card_le_qEntropy hτ0 hτ1)
  calc (((kSubspaces U m k).filter fun C =>
          ∃ u : Fin m → U, u ∈ C ∧ u ≠ 0 ∧ blockHammingWt (embedBlock U u) ≤ Nat.floor (τ * (b * m : ℝ))).card : ℝ) /
        ((kSubspaces U m k).card : ℝ)
      ≤ (∑ u ∈ S_bad, (((kSubspaces U m k).filter fun C => Submodule.span 𝔽 {u} ≤ C).card : ℝ)) /
          ((kSubspaces U m k).card : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_union) (Nat.cast_nonneg _)
    _ = ∑ u ∈ S_bad, (((kSubspaces U m k).filter fun C => Submodule.span 𝔽 {u} ≤ C).card : ℝ) /
          ((kSubspaces U m k).card : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ _u ∈ S_bad, (Fintype.card 𝔽 : ℝ) ^ (-((Module.finrank 𝔽 U * m - k : ℕ) : ℝ)) :=
        Finset.sum_le_sum hper_u
    _ = (S_bad.card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((Module.finrank 𝔽 U * m - k : ℕ) : ℝ)) := by simp
    _ ≤ (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ) *
          (Fintype.card 𝔽 : ℝ) ^ (-((Module.finrank 𝔽 U * m - k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hSbad_le (Real.rpow_pos_of_pos hq_pos _).le
    _ = (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ -
          ((Module.finrank 𝔽 U * m - k : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hq_pos, sub_eq_add_neg]

set_option maxHeartbeats 2400000 in
/-- **Proposition 2 (`prop:smaller-rank`)**: Exponential Decay of Smaller-Rank Lists.
For every fixed `(q, U, p)`, there exists `L₀ ≥ 2` such that for every fixed `L ≥ L₀`,
there is a rate `c_sr > 0` with the following property. For any `C_win ≥ 0`, there is
a constant `C_sr > 0` such that uniformly for all `m ≥ 1` and all
`k ≤ d * m` with `(k : ℝ) ≤ K + C_win * log_q m`,
`Pr[C contains a feasible (L+1)-list of affine rank ℓ < L] ≤ C_sr * exp(-c_sr * m)`. -/
theorem prop_smaller_rank {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ c_sr : ℝ, 0 < c_sr ∧ ∀ C_win ≥ (0 : ℝ), ∃ C_sr : ℝ, 0 < C_sr ∧
        ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), k ≤ Module.finrank 𝔽 U * m →
          (k : ℝ) ≤ thresholdDim U L p m +
            C_win * logq (Fintype.card 𝔽) (m : ℝ) →
          (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := L) U p C).card : ℝ) /
            ((kSubspaces U m k).card : ℝ) ≤ C_sr * Real.exp (-c_sr * (m : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hq_pos : (0 : ℝ) < Fintype.card 𝔽 := by positivity
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  have hb_pos : 0 < b := by
    by_contra hb0; have : b = 0 := by omega
    subst this
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun _ => funext fun i => i.elim0, fun h => h ▸ U.zero_mem⟩
    rw [hbot, finrank_bot] at hd; omega
  obtain ⟨z_star, γ, hz_mem, hγ_pos, hF_eq, hpair⟩ := lem_pair_save U hU hd hp0 hp1
  have hz0 : 0 < z_star := hz_mem.1
  have hz1 : z_star < 1 := hz_mem.2
  obtain ⟨hβ0, hβ1⟩ := cosetBeta_mem_Ioo U hz0 hz1
  obtain ⟨z_s', ⟨_, _, _, _, hF_pos, _, hF_lt_d⟩, _⟩ := lem_inner_unique_minimizer U hU hd hp0 hp1
  obtain ⟨z_s'', t_q, c₃, C₃, _, _, ht_q_ge, hc₃_pos, hC₃_nn, _, hH_asymp, _⟩ :=
    lem_Q_tilt_asymp U hU hd hp0 hp1
  -- Step 1: Choose `J₀ ≥ 1` with `J₀ * γ > b + 2 * F`, and set `C₀ = q^(2 * J₀)`
  let J₀ : ℕ := Nat.ceil (((b : ℝ) + 2 * innerRateExp U p) / γ) + 1
  have hJ₀_ge1 : 1 ≤ J₀ := by dsimp only [J₀]; omega
  have hJ₀_gt : (b : ℝ) + 2 * innerRateExp U p < (J₀ : ℝ) * γ := by
    have h1 : ((b : ℝ) + 2 * innerRateExp U p) / γ < (J₀ : ℝ) := by
      have hceil := Nat.le_ceil (((b : ℝ) + 2 * innerRateExp U p) / γ)
      dsimp only [J₀]; push_cast; linarith
    exact (div_lt_iff₀ hγ_pos).mp h1
  let C₀ : ℕ := Fintype.card 𝔽 ^ (2 * J₀)
  have hC₀_pos : 0 < C₀ := pow_pos (by omega) _
  -- Step 2: Choose `τ ∈ (0, 1 - 1/q)` with `b * qEntropy q τ < F / (4 * C₀)`
  obtain ⟨τ, hτ0, hτ1, hτ_ent⟩ := exists_tau_qEntropy_lt hq2
    (ε := innerRateExp U p / (4 * (C₀ : ℝ) * (b : ℝ))) (by positivity)
  have hb_ent_lt : (b : ℝ) * qEntropy (Fintype.card 𝔽) τ < innerRateExp U p / (4 * (C₀ : ℝ)) := by
    have h1 := mul_lt_mul_of_pos_left hτ_ent (by positivity : (0 : ℝ) < b)
    have hrew : (b : ℝ) * (innerRateExp U p / (4 * (C₀ : ℝ) * (b : ℝ))) =
        innerRateExp U p / (4 * (C₀ : ℝ)) := by field_simp [(by positivity : (0 : ℝ) < b).ne']
    linarith
  have hτ_lt1 : τ < 1 := lt_trans hτ1 (by linarith [show (0 : ℝ) < 1 / (Fintype.card 𝔽 : ℝ) by positivity])
  -- Step 3: Get `γ' > 0` from Lemma 9(2)
  obtain ⟨γ', hγ'_pos, hcs⟩ := lem_cs_shifted_ball U hU hd hp0.le hz0 hz1 hF_eq hτ0 hτ_lt1
  -- Step 4: Choose `N₀ ≥ q^2` with `(Nat.log q N₀ - 1) * γ' > 2 * F`
  let k_log : ℕ := Nat.ceil (2 * innerRateExp U p / γ') + 2
  let N₀ : ℕ := Fintype.card 𝔽 ^ k_log
  have hN₀_ge : ∀ N ≥ N₀, 2 * innerRateExp U p < ((max 1 (Nat.log (Fintype.card 𝔽) N - 1) : ℕ) : ℝ) * γ' := by
    intro N hN
    have hlog_ge : k_log ≤ Nat.log (Fintype.card 𝔽) N := by
      rw [Nat.le_log_iff_pow_le (by omega) (by
        have : 0 < N₀ := pow_pos (by omega) _; omega)]
      exact hN
    have h1 : 2 * innerRateExp U p / γ' < ((max 1 (Nat.log (Fintype.card 𝔽) N - 1) : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil (2 * innerRateExp U p / γ')
      have hle2 : Nat.ceil (2 * innerRateExp U p / γ') + 1 ≤ max 1 (Nat.log (Fintype.card 𝔽) N - 1) := by
        dsimp only [k_log] at hlog_ge; omega
      have hcast : (Nat.ceil (2 * innerRateExp U p / γ') : ℝ) + 1 ≤
          ((max 1 (Nat.log (Fintype.card 𝔽) N - 1) : ℕ) : ℝ) := by exact_mod_cast hle2
      linarith
    exact (div_lt_iff₀ hγ'_pos).mp h1
  -- Step 5: Pick threshold `L₀` large enough for all `o_t(1)` terms to be `< ε_mar`
  let ε_mar : ℝ := min (innerRateExp U p / 8) (min (γ' / 8) (innerRateExp U p / (16 * (C₀ : ℝ))))
  have hε_mar_pos : 0 < ε_mar := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- (a) `log_q(1 + (q^{b-d} - 1) * β^{ℓ + 1}) < ε_mar` for all `ℓ ≥ ℓ_min`
  have hex_ℓmin : ∃ ℓ_min : ℕ, ∀ ℓ ≥ ℓ_min,
      logq (Fintype.card 𝔽) (1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1)) < ε_mar := by
    have hlim : Filter.Tendsto (fun ℓ : ℕ =>
        ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun ℓ : ℕ => (cosetBeta U z_star) ^ (ℓ + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).comp (Filter.tendsto_add_atTop_nat 1)
      simpa using h1.const_mul ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim (ε_mar * Real.log (Fintype.card 𝔽 : ℝ)) (by positivity)
    refine ⟨M, fun ℓ hℓ => ?_⟩
    have h1 := hM ℓ hℓ
    have hcard_ge1 : (1 : ℝ) ≤ Fintype.card ((Fin b → 𝔽) ⧸ U) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : (Fin b → 𝔽) ⧸ U)⟩)
    have hnn : 0 ≤ ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1) := by
      exact mul_nonneg (by linarith) (pow_nonneg hβ0.le _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    unfold logq
    rw [div_lt_iff₀ hlogq_pos]
    calc Real.log (1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1))
        ≤ ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1) := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1))]
      _ < ε_mar * Real.log (Fintype.card 𝔽 : ℝ) := h1
  obtain ⟨ℓ_min, hℓ_min⟩ := hex_ℓmin
  -- (b) `C₃ * exp(-c₃ * (L + 1)) < ε_mar` for all `L ≥ L_q`
  have hex_Lq : ∃ L_q : ℕ, ∀ L ≥ L_q, C₃ * Real.exp (-c₃ * ((L + 1 : ℕ) : ℝ)) < ε_mar := by
    have hlim : Filter.Tendsto (fun L : ℕ => C₃ * Real.exp (-c₃ * ((L + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-c₃ * (n : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hc₃_pos) tendsto_natCast_atTop_atTop)
      simpa using (h1.comp (Filter.tendsto_add_atTop_nat 1)).const_mul C₃
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim ε_mar hε_mar_pos
    refine ⟨M, fun L hL => ?_⟩
    have h1 := hM L hL
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  obtain ⟨L_q, hL_q⟩ := hex_Lq
  let L_N0 : ℕ := Nat.ceil (innerRateExp U p * (N₀ : ℝ) / (γ' / 4)) + 1
  let L₀ : ℕ := max (max (max 2 t_q) (max (Fintype.card 𝔽 ^ ℓ_min) L_q)) (max (2 * C₀) L_N0)
  refine ⟨L₀, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _), ?_⟩
  intro L hL
  have hL2 : 2 ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL
  have hLtq : t_q ≤ L + 1 := by
    have : t_q ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hL
    omega
  have hLq_le : L_q ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL)
  have hL_C0 : 2 * C₀ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hL_N0 : L_N0 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hL_ℓmin : Fintype.card 𝔽 ^ ℓ_min ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
  -- From `lem_Q_tilt_asymp`, `|H - (L + 1) F| ≤ C₃ e^{-c₃ (L + 1)} < ε_mar`
  obtain ⟨hH_err, hH_pos_div, _⟩ := hH_asymp (L + 1) hLtq
  have hH_err_lt : |saddleEntropy U (L + 1) p - ((L + 1 : ℕ) : ℝ) * innerRateExp U p| < ε_mar :=
    lt_of_le_of_lt hH_err (hL_q L hLq_le)
  have hH_ge : ((L + 1 : ℕ) : ℝ) * innerRateExp U p - ε_mar < saddleEntropy U (L + 1) p := by
    linarith [(abs_lt.mp hH_err_lt).1]
  have hH_div_ge : innerRateExp U p + (innerRateExp U p - ε_mar) / (L : ℝ) < saddleEntropy U (L + 1) p / (L : ℝ) := by
    have hL_pos : (0 : ℝ) < L := by positivity
    conv_lhs => arg 1; rw [← mul_div_cancel_right₀ (innerRateExp U p) hL_pos.ne']
    rw [← add_div]
    apply div_lt_div_of_pos_right _ hL_pos
    have : innerRateExp U p * (L : ℝ) + (innerRateExp U p - ε_mar) =
        ((L + 1 : ℕ) : ℝ) * innerRateExp U p - ε_mar := by push_cast; ring
    linarith
  -- Per-block base-`q` margin `δ_blk > 0`
  let δ_blk : ℝ := min (innerRateExp U p / 4) (min (γ' / 4) (innerRateExp U p / (8 * (C₀ : ℝ))))
  have hδ_blk_pos : 0 < δ_blk := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let c_sr : ℝ := (δ_blk / 2) * Real.log (Fintype.card 𝔽 : ℝ)
  refine ⟨c_sr, by positivity, ?_⟩
  intro C_win hC_win
  -- Window `O(log m)` factor: for all `m ≥ 1`, `q^{((a + 1)/L + C_win) * L * log_q m} * q^{-δ_blk * m} ≤ M_win * q^{-(δ_blk / 2) * m}`
  let W_log : ℝ := ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) * (L : ℝ)
  have hW_log_nn : 0 ≤ W_log := by
    dsimp only [W_log, parityExp]; split_ifs <;> positivity
  have hex_Mwin : ∃ M_win > (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
      (Fintype.card 𝔽 : ℝ) ^ (W_log * logq (Fintype.card 𝔽) (m : ℝ) - δ_blk * (m : ℝ)) ≤
        M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) := by
    let α : ℝ := (δ_blk * Real.log (Fintype.card 𝔽 : ℝ)) / (4 * (W_log + 1))
    have hα_pos : 0 < α := by positivity
    let C_exp : ℝ := (W_log / Real.log (Fintype.card 𝔽 : ℝ)) * (-Real.log α)
    refine ⟨(Fintype.card 𝔽 : ℝ) ^ C_exp, Real.rpow_pos_of_pos hq_pos _, fun m hm => ?_⟩
    rw [← Real.rpow_add hq_pos]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Fintype.card 𝔽))
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlog_le : Real.log (m : ℝ) ≤ α * (m : ℝ) - Real.log α := by
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hα_pos hm_pos)
      rw [Real.log_mul hα_pos.ne' hm_pos.ne'] at h1; linarith
    have h1 : W_log * logq (Fintype.card 𝔽) (m : ℝ) ≤
        (W_log / Real.log (Fintype.card 𝔽 : ℝ)) * (α * (m : ℝ)) + C_exp := by
      unfold logq; dsimp only [C_exp]
      have hrew : W_log * (Real.log (m : ℝ) / Real.log (Fintype.card 𝔽 : ℝ)) =
          (W_log / Real.log (Fintype.card 𝔽 : ℝ)) * Real.log (m : ℝ) := by ring
      rw [hrew]
      have h2 := mul_le_mul_of_nonneg_left hlog_le (div_nonneg hW_log_nn hlogq_pos.le)
      linarith
    have h2 : (W_log / Real.log (Fintype.card 𝔽 : ℝ)) * (α * (m : ℝ)) ≤ (δ_blk / 4) * (m : ℝ) := by
      dsimp only [α]
      have hrew : (W_log / Real.log (Fintype.card 𝔽 : ℝ)) *
          ((δ_blk * Real.log (Fintype.card 𝔽 : ℝ)) / (4 * (W_log + 1)) * (m : ℝ)) =
          (W_log / (W_log + 1)) * ((δ_blk / 4) * (m : ℝ)) := by
        field_simp [hlogq_pos.ne', (by positivity : (0 : ℝ) < W_log + 1).ne']
      rw [hrew]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    have h3 : (δ_blk / 4) * (m : ℝ) - δ_blk * (m : ℝ) ≤ -(δ_blk / 2) * (m : ℝ) := by nlinarith
    linarith
  obtain ⟨M_win, hM_win_pos, hM_win⟩ := hex_Mwin
  -- Total constant `C_pat` absorbing the `O_L(1)` patterns and `z_*^{-(L+1)}` factors
  let N_pat : ℕ := ∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card (Finset (Fin (ℓ + 1) → 𝔽)))
  let C_pat : ℝ := (1 + (N_pat : ℝ) * (L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1)) * M_win
  refine ⟨C_pat, mul_pos (by positivity) hM_win_pos, ?_⟩
  intro m hm k hk_le hk_win
  have hm_pos : (0 : ℝ) < m := by positivity
  let s : ℕ := Module.finrank 𝔽 U * m - k
  have hlogm_nn : 0 ≤ logq (Fintype.card 𝔽) (m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) hlogq_pos.le
  have hs_ge : (m : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ)) -
      ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) * logq (Fintype.card 𝔽) (m : ℝ) ≤ (s : ℝ) := by
    have hcast : (s : ℝ) = (Module.finrank 𝔽 U : ℝ) * (m : ℝ) - (k : ℝ) := by
      dsimp only [s]; rw [Nat.cast_sub hk_le, Nat.cast_mul]
    unfold thresholdDim at hk_win
    have h1L : 0 ≤ (1 / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) := by positivity
    have hadd : ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) * logq (Fintype.card 𝔽) (m : ℝ) =
        (parityExp (Fintype.card 𝔽) L / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) +
        C_win * logq (Fintype.card 𝔽) (m : ℝ) + (1 / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ) := by ring
    linarith
  -- Bound `Pr[HasSmallerRankList C] ≤ Pr[¬ ℰ_dist] + ∑_{1 ≤ ℓ < L} ∑_{S valid} Pr[realizes (ℓ, S) ∧ ℰ_dist]`
  let E_dist_bad : Finset (Submodule 𝔽 (Fin m → U)) := (kSubspaces U m k).filter fun C =>
    ∃ u : Fin m → U, u ∈ C ∧ u ≠ 0 ∧ blockHammingWt (embedBlock U u) ≤ Nat.floor (τ * (b * m : ℝ))
  -- 1) Bound `Pr[E_dist_bad]` by `M_win * q^{-(δ_blk / 2) * m}`
  have hprob_dist : (E_dist_bad.card : ℝ) / ((kSubspaces U m k).card : ℝ) ≤
      M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) := by
    have h1 := prob_small_weight_codeword_le U hk_le hτ0 hτ1
    refine h1.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Fintype.card 𝔽)) ?_).trans (hM_win m hm))
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hW1 : ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) * logq (Fintype.card 𝔽) (m : ℝ) ≤
        W_log * logq (Fintype.card 𝔽) (m : ℝ) := by
      dsimp only [W_log]
      have : ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) ≤
          ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) * (L : ℝ) :=
        le_mul_of_one_le_right (by dsimp only [parityExp]; split_ifs <;> positivity) hL1
      exact mul_le_mul_of_nonneg_right this hlogm_nn
    have hF_mar : (b : ℝ) * qEntropy (Fintype.card 𝔽) τ - saddleEntropy U (L + 1) p / (L : ℝ) ≤ -δ_blk := by
      have hC0_ge1 : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀_pos
      have hε1 : ε_mar ≤ innerRateExp U p / 8 := min_le_left _ _
      have hδ1 : δ_blk ≤ innerRateExp U p / 4 := min_le_left _ _
      have h1' : (b : ℝ) * qEntropy (Fintype.card 𝔽) τ ≤ innerRateExp U p / 4 := by
        have : innerRateExp U p / (4 * (C₀ : ℝ)) ≤ innerRateExp U p / 4 :=
          div_le_div_of_nonneg_left hF_pos.le (by norm_num) (by linarith)
        linarith
      have h2' : innerRateExp U p < saddleEntropy U (L + 1) p / (L : ℝ) := by
        have : 0 < (innerRateExp U p - ε_mar) / (L : ℝ) := div_pos (by linarith) (by positivity)
        linarith [hH_div_ge]
      linarith
    nlinarith
  -- 2) Bound each fixed `(ℓ, S)` (`1 ≤ ℓ < L`, `L + 1 ≤ q^ℓ`, valid pattern `S`)
  let validPat : ∀ ℓ : ℕ, Finset (Finset (Fin (ℓ + 1) → 𝔽)) := fun ℓ =>
    univ.filter fun S : Finset (Fin (ℓ + 1) → 𝔽) =>
      S.card = L + 1 ∧ (∀ s ∈ S, ∑ r : Fin (ℓ + 1), s r = 1) ∧
      (∀ r : Fin (ℓ + 1), Pi.single (M := fun _ => 𝔽) r (1 : 𝔽) ∈ S)
  let realizesPat : ∀ (ℓ : ℕ) (S : Finset (Fin (ℓ + 1) → 𝔽)), Submodule 𝔽 (Fin m → U) → Prop :=
    fun ℓ S C =>
      ∃ (O : Fin m → (Fin b → 𝔽) ⧸ U) (x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽)),
        (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x r i) = O i) ∧
          blockHammingWt (x r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
        (∀ s ∈ S, blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), s r • x r i) ≤
          Nat.floor (p * (b * m : ℝ))) ∧
        (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
          Nat.floor (τ * (b * m : ℝ)) < blockHammingWt (fun i => ∑ r, c r • x r i)) ∧
        ∃ W : Submodule 𝔽 (Fin m → U), Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
          (∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => x r.succ i - x 0 i))
  have hper_pat : ∀ ℓ ∈ Finset.Ico 1 L, L + 1 ≤ Fintype.card 𝔽 ^ ℓ →
      ∀ S ∈ validPat ℓ,
        (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ) /
          ((kSubspaces U m k).card : ℝ) ≤
        ((L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1)) * M_win *
          (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) := by
    intro ℓ hℓ_mem hℓ_pow S hS_mem
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ_mem).1
    have hℓL : ℓ < L := (Finset.mem_Ico.mp hℓ_mem).2
    have hS_valid := (mem_filter.mp hS_mem).2
    have hℓ_ge_min : ℓ_min ≤ ℓ := by
      by_contra hlt; push Not at hlt
      have hpow : Fintype.card 𝔽 ^ ℓ < Fintype.card 𝔽 ^ ℓ_min :=
        Nat.pow_lt_pow_right (by omega) hlt
      omega
    have hlog_coset : logq (Fintype.card 𝔽)
        (1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1)) < ε_mar :=
      hℓ_min ℓ hℓ_ge_min
    -- Common helper: given any `F_Ox : Finset ((Fin m → (Fin b → 𝔽) ⧸ U) × (Fin (ℓ + 1) → _))` covering
    -- all `(O, x)` witnesses of `realizesPat ℓ S C`, we have
    -- `Pr[realizesPat ℓ S C] ≤ |F_Ox| * q^{-s * ℓ}`!
    have hunion_Ox : ∀ (F_Ox : Finset ((Fin m → (Fin b → 𝔽) ⧸ U) × (Fin (ℓ + 1) → (Fin m → Fin b → 𝔽)))),
        (∀ C ∈ kSubspaces U m k, realizesPat ℓ S C →
          ∃ Ox ∈ F_Ox,
            (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
              (fun i => ∑ r, c r • Ox.2 r i) ≠ 0) ∧
            ∃ W : Submodule 𝔽 (Fin m → U), Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
              ∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => Ox.2 r.succ i - Ox.2 0 i)) →
        (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ) / ((kSubspaces U m k).card : ℝ) ≤
          (F_Ox.card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) := by
      intro F_Ox hcov
      have hdim_Um : Module.finrank 𝔽 (Fin m → U) = Module.finrank 𝔽 U * m := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      have hsub : ((kSubspaces U m k).filter fun C => realizesPat ℓ S C) ⊆
          F_Ox.biUnion (fun Ox => (kSubspaces U m k).filter fun C =>
            (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
              (fun i => ∑ r, c r • Ox.2 r i) ≠ 0) ∧
            ∃ W : Submodule 𝔽 (Fin m → U), Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
              ∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => Ox.2 r.succ i - Ox.2 0 i)) := by
        intro C hC
        simp only [mem_filter] at hC
        obtain ⟨Ox, hOx, hli, W, hW⟩ := hcov C hC.1 hC.2
        exact Finset.mem_biUnion.mpr ⟨Ox, hOx, mem_filter.mpr ⟨hC.1, hli, W, hW⟩⟩
      have hcard_le := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hper_Ox : ∀ Ox ∈ F_Ox,
          (((kSubspaces U m k).filter fun C =>
            (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
              (fun i => ∑ r, c r • Ox.2 r i) ≠ 0) ∧
            ∃ W : Submodule 𝔽 (Fin m → U), Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
              ∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => Ox.2 r.succ i - Ox.2 0 i)).card : ℝ) /
            ((kSubspaces U m k).card : ℝ) ≤ (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) := by
        intro Ox _
        by_cases hne : ((kSubspaces U m k).filter fun C =>
            (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
              (fun i => ∑ r, c r • Ox.2 r i) ≠ 0) ∧
            ∃ W : Submodule 𝔽 (Fin m → U), Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
              ∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => Ox.2 r.succ i - Ox.2 0 i)).Nonempty
        · obtain ⟨C₀, hC₀⟩ := hne
          obtain ⟨hli_x, W₀, _, _, hW₀_gen⟩ := (mem_filter.mp hC₀).2
          choose u_r _ hu_r_eq using hW₀_gen
          let W_span : Submodule 𝔽 (Fin m → U) := Submodule.span 𝔽 (Set.range u_r)
          have hu_li : LinearIndependent 𝔽 u_r := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            by_contra hnot; push Not at hnot
            obtain ⟨r₀, hr₀⟩ := hnot
            let c : Fin (ℓ + 1) → 𝔽 := Fin.cons (-(∑ r : Fin ℓ, g r)) g
            have hc0 : ∑ r : Fin (ℓ + 1), c r = 0 := by
              rw [Fin.sum_univ_succ]; simp [c, Fin.cons_zero, Fin.cons_succ]
            have hcnz : ∃ r, c r ≠ 0 := ⟨r₀.succ, by simpa [c, Fin.cons_succ] using hr₀⟩
            apply hli_x c hc0 hcnz
            funext i
            rw [Fin.sum_univ_succ]
            have h1 : (-(∑ r : Fin ℓ, g r)) • Ox.2 0 i + ∑ r : Fin ℓ, g r • Ox.2 r.succ i =
                ∑ r : Fin ℓ, g r • (Ox.2 r.succ i - Ox.2 0 i) := by
              simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul]; abel
            dsimp only [c]; rw [Fin.cons_zero]; simp_rw [Fin.cons_succ]; rw [h1]
            have h2 : ∑ r : Fin ℓ, g r • (Ox.2 r.succ i - Ox.2 0 i) =
                embedBlock U (∑ r : Fin ℓ, g r • u_r r) i := by
              have h3 : ∀ r : Fin ℓ, Ox.2 r.succ i - Ox.2 0 i = embedBlock U (u_r r) i :=
                fun r => (congr_fun (hu_r_eq r) i).symm
              simp_rw [h3]; simp [embedBlock, Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, SetLike.val_smul]
            rw [h2, hg]; simp [embedBlock]
          have hW_dim : Module.finrank 𝔽 W_span = ℓ := by
            rw [finrank_span_eq_card hu_li, Fintype.card_fin]
          have hsub_W : ((kSubspaces U m k).filter fun C =>
                (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
                  (fun i => ∑ r, c r • Ox.2 r i) ≠ 0) ∧
                ∃ W : Submodule 𝔽 (Fin m → U), Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
                  ∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => Ox.2 r.succ i - Ox.2 0 i)) ⊆
              (univ.filter fun C : Submodule 𝔽 (Fin m → U) => Module.finrank 𝔽 C = k ∧ W_span ≤ C) := by
            intro C hC
            have hCk : Module.finrank 𝔽 C = k := (mem_filter.mp (mem_filter.mp hC).1).2
            obtain ⟨_, W, _, hWC, hWgen⟩ := (mem_filter.mp hC).2
            refine mem_filter.mpr ⟨mem_univ C, hCk, ?_⟩
            rw [Submodule.span_le]
            rintro _ ⟨r, rfl⟩
            obtain ⟨u', hu'W, hu'eq⟩ := hWgen r
            have heq_u : u_r r = u' := by
              funext i; apply Subtype.ext; exact congr_fun ((hu_r_eq r).trans hu'eq.symm) i
            rw [heq_u]; exact hWC hu'W
          have hincl := subspace_incl_prob_le (V := Fin m → U) (k := k) (ℓ := ℓ) (hdim_Um ▸ hk_le) W_span hW_dim
          rw [hdim_Um] at hincl
          exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_W) (Nat.cast_nonneg _)).trans hincl
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
      calc (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ) / ((kSubspaces U m k).card : ℝ)
          ≤ (∑ Ox ∈ F_Ox, (((kSubspaces U m k).filter fun C =>
              (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
                (fun i => ∑ r, c r • Ox.2 r i) ≠ 0) ∧
              ∃ W : Submodule 𝔽 (Fin m → U), Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
                ∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => Ox.2 r.succ i - Ox.2 0 i)).card : ℝ)) /
              ((kSubspaces U m k).card : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
        _ = ∑ Ox ∈ F_Ox, _ := Finset.sum_div _ _ _
        _ ≤ ∑ _Ox ∈ F_Ox, (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) := Finset.sum_le_sum hper_Ox
        _ = (F_Ox.card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) := by simp
    -- Split into Regime 1 (`L + 1 > C₀ * (ℓ + 1)`) and Regime 2 (`L + 1 ≤ C₀ * (ℓ + 1)`)!
    have hW_log_ℓ : ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) *
        logq (Fintype.card 𝔽) (m : ℝ) * (ℓ : ℝ) ≤ W_log * logq (Fintype.card 𝔽) (m : ℝ) := by
      dsimp only [W_log]
      have hℓ_le : (ℓ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hℓL.le
      have hnn : 0 ≤ ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) := by
        dsimp only [parityExp]; split_ifs <;> positivity
      have h1 := mul_le_mul_of_nonneg_left hℓ_le hnn
      calc ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) *
              logq (Fintype.card 𝔽) (m : ℝ) * (ℓ : ℝ)
          = ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) * (ℓ : ℝ) *
              logq (Fintype.card 𝔽) (m : ℝ) := by ring
        _ ≤ ((parityExp (Fintype.card 𝔽) L + 1) / (L : ℝ) + C_win) * (L : ℝ) *
              logq (Fintype.card 𝔽) (m : ℝ) := mul_le_mul_of_nonneg_right h1 hlogm_nn
    have hz_pow_le : z_star⁻¹ ^ (ℓ + 1) ≤ z_star⁻¹ ^ (L + 1) :=
      pow_le_pow_right₀ ((one_le_inv₀ hz0).mpr hz1.le) (by omega)
    have hcoset_sum_le : (∑ O : Fin m → (Fin b → 𝔽) ⧸ U, (cosetBudget U p z_star O) ^ (ℓ + 1)) ≤
        (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p + ε_mar)) := by
      rw [sum_cosetBudget_pow U ℓ]
      have hpos_b : 0 < 1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1) := by
        have hcard_ge1 : (1 : ℝ) ≤ Fintype.card ((Fin b → 𝔽) ⧸ U) := by
          exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : (Fin b → 𝔽) ⧸ U)⟩)
        have : 0 ≤ ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1) :=
          mul_nonneg (by linarith) (pow_nonneg hβ0.le _)
        linarith
      have hpow_eq : (1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1)) ^ m =
          (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * logq (Fintype.card 𝔽)
            (1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos_b, Real.rpow_def_of_pos hq_pos]
        congr 1; unfold logq; field_simp [hlogq_pos.ne']
      rw [hpow_eq, ← Real.rpow_add hq_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Fintype.card 𝔽))
      have h1 : (m : ℝ) * logq (Fintype.card 𝔽)
          (1 + ((Fintype.card ((Fin b → 𝔽) ⧸ U) : ℝ) - 1) * (cosetBeta U z_star) ^ (ℓ + 1)) ≤
          (m : ℝ) * ε_mar := mul_le_mul_of_nonneg_left hlog_coset.le hm_pos.le
      linarith
    by_cases hreg1 : C₀ * (ℓ + 1) < L + 1
    · -- Regime 1: Apply Lemma 7 (`lem_two_increasing_chain`) + `count_regime1_fixed_shift`!
      have hS_gt : (1 + (Fintype.card 𝔽).choose 2 * (ℓ + 1)) * Fintype.card 𝔽 ^ (2 * (J₀ - 1)) < S.card := by
        rw [hS_valid.1]
        have hch : 1 + (Fintype.card 𝔽).choose 2 * (ℓ + 1) ≤ Fintype.card 𝔽 ^ 2 * (ℓ + 1) := by
          have h1 : (Fintype.card 𝔽).choose 2 ≤ Fintype.card 𝔽 * (Fintype.card 𝔽 - 1) / 2 := le_of_eq (Nat.choose_two_right _)
          have h2 : (Fintype.card 𝔽).choose 2 + 1 ≤ Fintype.card 𝔽 ^ 2 := by
            have : Fintype.card 𝔽 * (Fintype.card 𝔽 - 1) / 2 < Fintype.card 𝔽 * Fintype.card 𝔽 := by
              calc Fintype.card 𝔽 * (Fintype.card 𝔽 - 1) / 2
                  ≤ Fintype.card 𝔽 * (Fintype.card 𝔽 - 1) := Nat.div_le_self _ _
                _ < Fintype.card 𝔽 * Fintype.card 𝔽 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            rw [sq]; omega
          calc 1 + (Fintype.card 𝔽).choose 2 * (ℓ + 1)
              ≤ (1 + (Fintype.card 𝔽).choose 2) * (ℓ + 1) := by rw [add_mul, one_mul]; omega
            _ ≤ Fintype.card 𝔽 ^ 2 * (ℓ + 1) := Nat.mul_le_mul_right _ (by omega)
        calc (1 + (Fintype.card 𝔽).choose 2 * (ℓ + 1)) * Fintype.card 𝔽 ^ (2 * (J₀ - 1))
            ≤ (Fintype.card 𝔽 ^ 2 * (ℓ + 1)) * Fintype.card 𝔽 ^ (2 * (J₀ - 1)) :=
              Nat.mul_le_mul_right _ hch
          _ = C₀ * (ℓ + 1) := by
              dsimp only [C₀]
              have hpow : Fintype.card 𝔽 ^ 2 * Fintype.card 𝔽 ^ (2 * (J₀ - 1)) = Fintype.card 𝔽 ^ (2 * J₀) := by
                rw [← pow_add]; congr 1; omega
              linarith [show (Fintype.card 𝔽 ^ 2 * (ℓ + 1)) * Fintype.card 𝔽 ^ (2 * (J₀ - 1)) =
                (Fintype.card 𝔽 ^ 2 * Fintype.card 𝔽 ^ (2 * (J₀ - 1))) * (ℓ + 1) by ring,
                congr_arg (· * (ℓ + 1)) hpow]
          _ < L + 1 := hreg1
      obtain ⟨w_pat, hw_pat, v_chain, hv_in, hv_chain⟩ :=
        lem_two_increasing_chain (by omega : 1 ≤ ℓ + 1) hJ₀_ge1 S hS_gt
      let F_Ox : Finset ((Fin m → (Fin b → 𝔽) ⧸ U) × (Fin (ℓ + 1) → (Fin m → Fin b → 𝔽))) :=
        univ.filter fun Ox =>
          (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (Ox.2 r i) = Ox.1 i) ∧
            blockHammingWt (Ox.2 r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
          (∀ j : Fin J₀, blockHammingWt (fun i =>
            (∑ r : Fin (ℓ + 1), v_chain j r • Ox.2 r i) + (∑ r : Fin (ℓ + 1), w_pat r • Ox.2 r i)) ≤
            Nat.floor (p * (b * m : ℝ)))
      have hcov : ∀ C ∈ kSubspaces U m k, realizesPat ℓ S C →
          ∃ Ox ∈ F_Ox,
            (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
              (fun i => ∑ r, c r • Ox.2 r i) ≠ 0) ∧
            ∃ W : Submodule 𝔽 (Fin m → U), Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
              ∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => Ox.2 r.succ i - Ox.2 0 i) := by
        intro C _ ⟨O, x, hx_in, hx_S, hx_dist, W, hW⟩
        refine ⟨(O, x), mem_filter.mpr ⟨mem_univ _, hx_in, fun j => ?_⟩, ?_, W, hW⟩
        · have hmemS : v_chain j + w_pat ∈ S := hv_in j
          have hbd := hx_S (v_chain j + w_pat) hmemS
          have heq : (fun i => (∑ r : Fin (ℓ + 1), v_chain j r • x r i) + ∑ r : Fin (ℓ + 1), w_pat r • x r i) =
              (fun i => ∑ r : Fin (ℓ + 1), (v_chain j + w_pat) r • x r i) := by
            funext i; rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro r _; simp [add_smul]
          rwa [heq]
        · intro c hc0 hcnz hzero
          have hgt := hx_dist c hc0 hcnz
          have h0 : blockHammingWt (0 : Fin m → Fin b → 𝔽) = 0 := by simp [blockHammingWt, hammingWt]
          rw [hzero, h0] at hgt; omega
      have hF_card : (F_Ox.card : ℝ) ≤
          (Fintype.card 𝔽 : ℝ) ^ ((b : ℝ) * (m : ℝ)) * z_star⁻¹ ^ (ℓ + 1) *
            (∑ O : Fin m → (Fin b → 𝔽) ⧸ U, (cosetBudget U p z_star O) ^ (ℓ + 1)) *
            (Fintype.card 𝔽 : ℝ) ^ (-(J₀ : ℝ) * γ * (m : ℝ)) := by
        -- Fiber `F_Ox` over `(O, u_shift)` where `u_shift i = ∑ r, w_pat r • x r i`
        let f_proj : ((Fin m → (Fin b → 𝔽) ⧸ U) × (Fin (ℓ + 1) → (Fin m → Fin b → 𝔽))) →
            ((Fin m → (Fin b → 𝔽) ⧸ U) × (Fin m → Fin b → 𝔽)) :=
          fun Ox => (Ox.1, fun i => ∑ r : Fin (ℓ + 1), w_pat r • Ox.2 r i)
        have hfib := Finset.card_eq_sum_card_fiberwise (f := f_proj) (s := F_Ox) (t := univ) (fun _ _ => mem_univ _)
        rw [hfib, Nat.cast_sum, Fintype.sum_prod_type]
        have hper_Ou : ∀ (O : Fin m → (Fin b → 𝔽) ⧸ U) (u_shift : Fin m → Fin b → 𝔽),
            ((F_Ox.filter fun Ox => f_proj Ox = (O, u_shift)).card : ℝ) ≤
              (z_star⁻¹ * cosetBudget U p z_star O) ^ (ℓ + 1) * (Fintype.card 𝔽 : ℝ) ^ (-(J₀ : ℝ) * γ * (m : ℝ)) := by
          intro O u_shift
          have hinj : (F_Ox.filter fun Ox => f_proj Ox = (O, u_shift)).card ≤
              (univ.filter fun x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽) =>
                (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x r i) = O i) ∧
                  blockHammingWt (x r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
                (∀ j : Fin J₀, blockHammingWt (fun i =>
                  (∑ r : Fin (ℓ + 1), v_chain j r • x r i) + u_shift i) ≤
                  Nat.floor (p * (b * m : ℝ)))).card := by
            refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
            · intro Ox hOx
              simp only [Finset.mem_coe, F_Ox, f_proj, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hOx ⊢
              rw [← hOx.2.1, ← hOx.2.2]; exact hOx.1
            · intro Ox₁ hOx₁ Ox₂ hOx₂ heq
              simp only [Finset.mem_coe, f_proj, mem_filter, Prod.mk.injEq] at hOx₁ hOx₂
              exact Prod.ext (hOx₁.2.1.trans hOx₂.2.1.symm) heq
          exact (Nat.cast_le.mpr hinj).trans (count_regime1_fixed_shift hm U hp0.le hz0 hz1 hF_eq
            (hpair m hm) O v_chain hv_chain u_shift)
        calc ∑ O : Fin m → (Fin b → 𝔽) ⧸ U, ∑ u_shift : Fin m → Fin b → 𝔽,
              ((F_Ox.filter fun Ox => f_proj Ox = (O, u_shift)).card : ℝ)
            ≤ ∑ O : Fin m → (Fin b → 𝔽) ⧸ U, ∑ _u_shift : Fin m → Fin b → 𝔽,
                (z_star⁻¹ * cosetBudget U p z_star O) ^ (ℓ + 1) * (Fintype.card 𝔽 : ℝ) ^ (-(J₀ : ℝ) * γ * (m : ℝ)) :=
              Finset.sum_le_sum fun O _ => Finset.sum_le_sum fun u_shift _ => hper_Ou O u_shift
          _ = (Fintype.card (Fin m → Fin b → 𝔽) : ℝ) * z_star⁻¹ ^ (ℓ + 1) *
                (∑ O : Fin m → (Fin b → 𝔽) ⧸ U, (cosetBudget U p z_star O) ^ (ℓ + 1)) *
                (Fintype.card 𝔽 : ℝ) ^ (-(J₀ : ℝ) * γ * (m : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
              rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
          _ = _ := by
              have hcard_u : (Fintype.card (Fin m → Fin b → 𝔽) : ℝ) = (Fintype.card 𝔽 : ℝ) ^ ((b : ℝ) * (m : ℝ)) := by
                simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Real.rpow_natCast,
                  ← Real.rpow_mul hq_pos.le]
              rw [hcard_u]
      -- Combine exponents: `b + (ℓ + 1) F + ε_mar - J₀ γ - ℓ (H / L) ≤ -δ_blk`!
      have hexp_reg1 : (b : ℝ) * (m : ℝ) + (m : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p + ε_mar) +
          (-(J₀ : ℝ) * γ * (m : ℝ)) + (-((s : ℝ) * (ℓ : ℝ))) ≤
          W_log * logq (Fintype.card 𝔽) (m : ℝ) - δ_blk * (m : ℝ) := by
        have hε1 : ε_mar ≤ innerRateExp U p / 8 := min_le_left _ _
        have hδ1 : δ_blk ≤ innerRateExp U p / 4 := min_le_left _ _
        have hH_ℓ : (ℓ : ℝ) * innerRateExp U p ≤ (ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ)) := by
          have : innerRateExp U p < saddleEntropy U (L + 1) p / (L : ℝ) := by
            have : 0 < (innerRateExp U p - ε_mar) / (L : ℝ) := div_pos (by linarith) (by positivity)
            linarith [hH_div_ge]
          exact mul_le_mul_of_nonneg_left this.le (Nat.cast_nonneg ℓ)
        have hstep : (b : ℝ) + ((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p + ε_mar - (J₀ : ℝ) * γ -
            (ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ)) ≤ -δ_blk := by
          push_cast; linarith [hJ₀_gt]
        have hsℓ : (m : ℝ) * ((ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ))) -
            W_log * logq (Fintype.card 𝔽) (m : ℝ) ≤ (s : ℝ) * (ℓ : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hs_ge (Nat.cast_nonneg ℓ)
          linarith [hW_log_ℓ]
        have hstep_m := mul_le_mul_of_nonneg_left hstep hm_pos.le
        linarith [hstep_m, hsℓ]
      calc (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ) / ((kSubspaces U m k).card : ℝ)
          ≤ (F_Ox.card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) := hunion_Ox F_Ox hcov
        _ ≤ ((Fintype.card 𝔽 : ℝ) ^ ((b : ℝ) * (m : ℝ)) * z_star⁻¹ ^ (ℓ + 1) *
              (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p + ε_mar)) *
              (Fintype.card 𝔽 : ℝ) ^ (-(J₀ : ℝ) * γ * (m : ℝ))) *
              (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hq_pos _).le
            exact hF_card.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoset_sum_le (by positivity))
              (Real.rpow_pos_of_pos hq_pos _).le)
        _ = z_star⁻¹ ^ (ℓ + 1) * (Fintype.card 𝔽 : ℝ) ^
              ((b : ℝ) * (m : ℝ) + (m : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p + ε_mar) +
               (-(J₀ : ℝ) * γ * (m : ℝ)) + (-((s : ℝ) * (ℓ : ℝ)))) := by
            rw [Real.rpow_add hq_pos, Real.rpow_add hq_pos, Real.rpow_add hq_pos]; ring
        _ ≤ z_star⁻¹ ^ (ℓ + 1) * (M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (by omega : 1 ≤ Fintype.card 𝔽)) hexp_reg1).trans (hM_win m hm)) (by positivity)
        _ ≤ ((L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1)) * M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) := by
            have hL1 : (1 : ℝ) ≤ L + 1 := by exact_mod_cast (by omega : 1 ≤ L + 1)
            have h1 : z_star⁻¹ ^ (ℓ + 1) ≤ (L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1) := by
              have hp : 0 ≤ z_star⁻¹ ^ (L + 1) := pow_nonneg (inv_nonneg.mpr hz0.le) (L + 1)
              have h2 : z_star⁻¹ ^ (L + 1) + 1 ≤ (L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1) :=
                le_mul_of_one_le_left (by linarith) hL1
              linarith [hz_pow_le]
            exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
    · -- Regime 2: `L + 1 ≤ C₀ * (ℓ + 1)` — apply Lemma 9(1) (`lem_triangular_pivot_extraction`)!
      push Not at hreg1
      let N : ℕ := L - ℓ
      have hN1 : 1 ≤ N := by omega
      have hScard_N : S.card = ℓ + 1 + N := by rw [hS_valid.1]; omega
      let J : ℕ := max 1 (Nat.log (Fintype.card 𝔽) N - 1)
      have hJ_le : J ≤ L + 1 := by
        dsimp only [J]
        have hlog : Nat.log (Fintype.card 𝔽) N ≤ N := Nat.log_le_self _ _
        omega
      obtain ⟨B_pat, c_mat, piv, hB_inS, hB_li, hpiv_mono, _, hc_inS, hc_sum1, hc_piv_nz, hc_above0, hc_ne_piv⟩ :=
        lem_triangular_pivot_extraction (ℓ := ℓ) (N := N) hN1 S hS_valid.2.1 hS_valid.2.2 hScard_N
      -- Define residual coefficients `c_res j r = if r = piv j then 0 else c_mat j r`
      let a_piv : Fin J → 𝔽ˣ := fun j => Units.mk0 (c_mat j (piv j)) (hc_piv_nz j)
      let c_res : Fin J → Fin (ℓ + 1) → 𝔽 := fun j r => if r = piv j then 0 else c_mat j r
      have hc_res_supp : ∀ (j : Fin J) (r : Fin (ℓ + 1)), piv j ≤ r → c_res j r = 0 := by
        intro j r hr
        by_cases heq : r = piv j
        · simp [c_res, heq]
        · simp [c_res, heq, hc_above0 j r (lt_of_le_of_ne hr (Ne.symm heq))]
      have hc_res_sum : ∀ j : Fin J, ∑ r : Fin (ℓ + 1), c_res j r = 1 - (a_piv j : 𝔽) := by
        intro j
        have h1 := hc_sum1 j
        rw [← Finset.add_sum_erase _ _ (mem_univ (piv j))] at h1
        have h2 : ∑ r : Fin (ℓ + 1), c_res j r = ∑ r ∈ univ.erase (piv j), c_mat j r := by
          rw [← Finset.add_sum_erase _ _ (mem_univ (piv j))]
          simp only [c_res, ↓reduceIte, zero_add]
          apply Finset.sum_congr rfl; intro r hr; simp [(mem_erase.mp hr).1]
        rw [h2]; dsimp only [a_piv]; simp only [Units.val_mk0]; exact eq_sub_of_add_eq' h1
      have hex_r0 : ∀ j : Fin J, ∃ r₀ : Fin (ℓ + 1), c_res j r₀ ≠ 0 := by
        intro j
        by_contra hall; push Not at hall
        apply hc_ne_piv j
        have ha1 : c_mat j (piv j) = 1 := by
          have h1 := hc_res_sum j
          simp only [hall, Finset.sum_const_zero] at h1
          dsimp only [a_piv] at h1; simp only [Units.val_mk0] at h1
          exact (sub_eq_zero.mp h1.symm).symm
        have hzero_other : ∀ r : Fin (ℓ + 1), r ≠ piv j → c_mat j r = 0 := by
          intro r hr; have := hall r; simpa [c_res, hr] using this
        rw [Finset.sum_eq_single (piv j)]
        · rw [ha1, one_smul]
        · intro r _ hr; rw [hzero_other r hr, zero_smul]
        · intro h0; exact absurd (mem_univ _) h0
      choose r0_piv hr0_piv using hex_r0
      -- Define `F_2a (j)` and `F_2b` in the transformed basis `x' i = ∑ r, B_pat i r • x r`!
      -- Notice `x ↦ x'` is an invertible linear map (since `B_pat` is a basis of `𝔽^{ℓ+1}`), so `F_Ox`
      -- can be parametrized directly by `(O, x')`!
      -- Wait: if `(O, x)` realizes `S`, let `x' k i = ∑ r, B_pat k r • x r i`.
      -- Then `x'` has the EXACT SAME `O` (since `∑ r, B_pat k r = 1`), `x' k ∈ O ∩ B(0, R)` (since `B_pat k ∈ S`),
      -- and the EXACT SAME linear span `W` (since `B_pat` is invertible, so `span {x' r.succ - x' 0} = span {x r.succ - x 0}`),
      -- and `∀ j, a_piv j • x' (piv j) + ∑ r, c_res j r • x' r = ∑ r, (∑ k, c_mat j k • B_pat k) r • x r ∈ B(0, R)`!
      let F_2a : Fin J → Finset ((Fin m → (Fin b → 𝔽) ⧸ U) × (Fin (ℓ + 1) → (Fin m → Fin b → 𝔽))) :=
        fun j => univ.filter fun Ox =>
          (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (Ox.2 r i) = Ox.1 i) ∧
            blockHammingWt (Ox.2 r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
          (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
            Nat.floor (τ * (b * m : ℝ)) < blockHammingWt (fun i => ∑ r, c r • Ox.2 r i)) ∧
          blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), c_res j r • Ox.2 r i) ≤
            Nat.floor (τ * (b * m : ℝ))
      let F_2b : Finset ((Fin m → (Fin b → 𝔽) ⧸ U) × (Fin (ℓ + 1) → (Fin m → Fin b → 𝔽))) :=
        univ.filter fun Ox =>
          (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (Ox.2 r i) = Ox.1 i) ∧
            blockHammingWt (Ox.2 r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
          (∀ j : Fin J,
            τ * (b : ℝ) * (m : ℝ) < (blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), c_res j r • Ox.2 r i) : ℝ) ∧
            blockHammingWt (fun i => (a_piv j : 𝔽) • Ox.2 (piv j) i + ∑ r : Fin (ℓ + 1), c_res j r • Ox.2 r i) ≤
              Nat.floor (p * (b * m : ℝ)))
      let F_Ox := F_2b ∪ (univ : Finset (Fin J)).biUnion F_2a
      have hcov : ∀ C ∈ kSubspaces U m k, realizesPat ℓ S C →
          ∃ Ox ∈ F_Ox,
            (∀ c : Fin (ℓ + 1) → 𝔽, (∑ r, c r = 0) → (∃ r, c r ≠ 0) →
              (fun i => ∑ r, c r • Ox.2 r i) ≠ 0) ∧
            ∃ W : Submodule 𝔽 (Fin m → U), Module.finrank 𝔽 W = ℓ ∧ W ≤ C ∧
              ∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => Ox.2 r.succ i - Ox.2 0 i) := by
        intro C _ ⟨O, x, hx_in, hx_S, hx_dist, W, hW_dim, hW_le, hW_gen⟩
        let x' : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽) := fun k i => ∑ r : Fin (ℓ + 1), B_pat k r • x r i
        have hB_sum1 : ∀ k : Fin (ℓ + 1), ∑ r : Fin (ℓ + 1), B_pat k r = 1 :=
          fun k => hS_valid.2.1 (B_pat k) (hB_inS k)
        have hx'_in : ∀ k : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x' k i) = O i) ∧
            blockHammingWt (x' k) ≤ Nat.floor (p * (b * m : ℝ)) := by
          intro k
          refine ⟨fun i => ?_, hx_S (B_pat k) (hB_inS k)⟩
          change Submodule.mkQ U (∑ r : Fin (ℓ + 1), B_pat k r • x r i) = O i
          rw [map_sum]
          have h1 : ∀ r : Fin (ℓ + 1), Submodule.mkQ U (B_pat k r • x r i) = B_pat k r • O i := by
            intro r; rw [map_smul, Submodule.mkQ_apply, (hx_in r).1 i]
          simp_rw [h1, ← Finset.sum_smul, hB_sum1 k, one_smul]
        have hx'_dist : ∀ c : Fin (ℓ + 1) → 𝔽, (∑ k, c k = 0) → (∃ k, c k ≠ 0) →
            Nat.floor (τ * (b * m : ℝ)) < blockHammingWt (fun i => ∑ k, c k • x' k i) := by
          intro c hc0 ⟨k₀, hk₀⟩
          let c' : Fin (ℓ + 1) → 𝔽 := fun r => ∑ k : Fin (ℓ + 1), c k * B_pat k r
          have hc'0 : ∑ r : Fin (ℓ + 1), c' r = 0 := by
            dsimp only [c']; rw [Finset.sum_comm]
            have h1 : ∀ k, ∑ r, c k * B_pat k r = c k := fun k => by rw [← Finset.mul_sum, hB_sum1 k, mul_one]
            simp_rw [h1]; exact hc0
          have hc'nz : ∃ r, c' r ≠ 0 := by
            by_contra hall; push Not at hall
            have hlin0 : ∑ k : Fin (ℓ + 1), c k • B_pat k = 0 := by
              funext r; simpa [c', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall r
            exact hk₀ (Fintype.linearIndependent_iff.mp hB_li c hlin0 k₀)
          have heq_sum : (fun i => ∑ k, c k • x' k i) = (fun i => ∑ r, c' r • x r i) := by
            funext i; dsimp only [x', c']
            simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]; rw [Finset.sum_comm]
          rw [heq_sum]; exact hx_dist c' hc'0 hc'nz
        have hx'_W : ∀ r : Fin ℓ, ∃ u ∈ W, embedBlock U u = (fun i => x' r.succ i - x' 0 i) := by
          intro r
          choose u_k hu_k_mem hu_k_eq using hW_gen
          let coeff : Fin (ℓ + 1) → 𝔽 := fun k => B_pat r.succ k - B_pat 0 k
          have hcoeff0 : ∑ k : Fin (ℓ + 1), coeff k = 0 := by
            dsimp only [coeff]; rw [Finset.sum_sub_distrib, hB_sum1 r.succ, hB_sum1 0, sub_self]
          refine ⟨∑ k : Fin ℓ, coeff k.succ • u_k k, W.sum_mem fun k _ => W.smul_mem _ (hu_k_mem k), ?_⟩
          funext i
          have h1 : x' r.succ i - x' 0 i = ∑ k : Fin (ℓ + 1), coeff k • x k i := by
            dsimp only [x', coeff]; rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro k _; rw [sub_smul]
          rw [h1, Fin.sum_univ_succ]
          have hc0 : coeff 0 = -(∑ k : Fin ℓ, coeff k.succ) :=
            eq_neg_of_add_eq_zero_left (by rwa [Fin.sum_univ_succ] at hcoeff0)
          rw [hc0]
          have h2 : (-(∑ k : Fin ℓ, coeff k.succ)) • x 0 i + ∑ k : Fin ℓ, coeff k.succ • x k.succ i =
              ∑ k : Fin ℓ, coeff k.succ • (x k.succ i - x 0 i) := by
            simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul]; abel
          rw [h2]
          have h3 : ∀ k : Fin ℓ, x k.succ i - x 0 i = embedBlock U (u_k k) i :=
            fun k => (congr_fun (hu_k_eq k) i).symm
          simp_rw [h3]; simp [embedBlock, Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, SetLike.val_smul]
        refine ⟨(O, x'), ?_, fun c hc0 hcnz hzero => ?_, W, hW_dim, hW_le, hx'_W⟩
        · by_cases h2a : ∃ j : Fin J,
              blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), c_res j r • x' r i) ≤ Nat.floor (τ * (b * m : ℝ))
          · obtain ⟨j, hj⟩ := h2a
            exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ _, hx'_in, hx'_dist, hj⟩⟩)
          · push Not at h2a
            refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx'_in, fun j => ⟨?_, ?_⟩⟩)
            · have hlt : Nat.floor (τ * (b * m : ℝ)) < blockHammingWt (fun i => ∑ r, c_res j r • x' r i) := h2a j
              have hcast : (Nat.floor (τ * (b * m : ℝ)) : ℝ) + 1 ≤
                  (blockHammingWt (fun i => ∑ r, c_res j r • x' r i) : ℝ) := by exact_mod_cast hlt
              linarith [Nat.lt_floor_add_one (τ * (b * m : ℝ))]
            · have hmemS := hc_inS j
              have hbd := hx_S (∑ k : Fin (ℓ + 1), c_mat j k • B_pat k) hmemS
              have heq : (fun i => (a_piv j : 𝔽) • x' (piv j) i + ∑ r : Fin (ℓ + 1), c_res j r • x' r i) =
                  (fun i => ∑ r : Fin (ℓ + 1), (∑ k : Fin (ℓ + 1), c_mat j k • B_pat k) r • x r i) := by
                funext i
                have h1 : (a_piv j : 𝔽) • x' (piv j) i + ∑ r : Fin (ℓ + 1), c_res j r • x' r i =
                    ∑ k : Fin (ℓ + 1), c_mat j k • x' k i := by
                  rw [← Finset.add_sum_erase _ (fun k => c_mat j k • x' k i) (mem_univ (piv j))]
                  dsimp only [a_piv]; simp only [Units.val_mk0]
                  congr 1
                  rw [← Finset.add_sum_erase _ (fun r => c_res j r • x' r i) (mem_univ (piv j))]
                  simp only [c_res, ↓reduceIte, zero_smul, zero_add]
                  apply Finset.sum_congr rfl; intro r hr; simp [(mem_erase.mp hr).1]
                rw [h1]; dsimp only [x']
                simp_rw [Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, smul_smul]
                rw [Finset.sum_comm]
              rwa [heq]
        · have hgt := hx'_dist c hc0 hcnz
          have h0 : blockHammingWt (0 : Fin m → Fin b → 𝔽) = 0 := by simp [blockHammingWt, hammingWt]
          rw [hzero, h0] at hgt; omega
      -- Bound `F_Ox.card ≤ F_2b.card + ∑ j, (F_2a j).card`
      have hF_le : (F_Ox.card : ℝ) ≤ (F_2b.card : ℝ) + ∑ j : Fin J, ((F_2a j).card : ℝ) := by
        have h1 : F_Ox.card ≤ F_2b.card + ((univ : Finset (Fin J)).biUnion F_2a).card := Finset.card_union_le _ _
        have h2 : ((univ : Finset (Fin J)).biUnion F_2a).card ≤ ∑ j : Fin J, (F_2a j).card := Finset.card_biUnion_le
        exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
      -- Subcase 2a bound for each `j : Fin J`: `(F_2a j).card * q^{-s * ℓ} ≤ z_*^{-ℓ} * M_win * q^{-(δ_blk / 2) * m}`
      have h2a_bd : ∀ j : Fin J, ((F_2a j).card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) ≤
          z_star⁻¹ ^ (L + 1) * M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) := by
        intro j
        have hcnt := count_regime2_subcase2a (m := m) U hp0.le hz0 hz1 hF_eq hτ0 hτ1 (a_piv j : 𝔽) (c_res j)
          (hc_res_sum j) (r0_piv j) (hr0_piv j)
        have hℓ_ratio : (1 : ℝ) / (2 * (C₀ : ℝ)) ≤ (ℓ : ℝ) / (L : ℝ) := by
          have hL_pos : (0 : ℝ) < L := by positivity
          rw [div_le_div_iff₀ (by positivity) hL_pos]
          have h1 : L ≤ 2 * C₀ * ℓ :=
            calc L ≤ L + 1 := Nat.le_succ _
              _ ≤ C₀ * (ℓ + 1) := hreg1
              _ ≤ C₀ * (2 * ℓ) := Nat.mul_le_mul_left C₀ (by omega)
              _ = 2 * C₀ * ℓ := by ring
          have hcast : (L : ℝ) ≤ 2 * (C₀ : ℝ) * (ℓ : ℝ) := by exact_mod_cast h1
          linarith
        have hexp_2a : (m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ + (m : ℝ) * innerRateExp U p * (ℓ : ℝ) +
            (-((s : ℝ) * (ℓ : ℝ))) ≤ W_log * logq (Fintype.card 𝔽) (m : ℝ) - δ_blk * (m : ℝ) := by
          have hε3 : ε_mar ≤ innerRateExp U p / (16 * (C₀ : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
          have hδ3 : δ_blk ≤ innerRateExp U p / (8 * (C₀ : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
          have hdiff : (ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ) - innerRateExp U p) ≥
              innerRateExp U p / (2 * (C₀ : ℝ)) - ε_mar := by
            have h1 : (innerRateExp U p - ε_mar) / (L : ℝ) < saddleEntropy U (L + 1) p / (L : ℝ) - innerRateExp U p := by
              linarith [hH_div_ge]
            have h2 := mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg ℓ)
            have h3 : (ℓ : ℝ) * ((innerRateExp U p - ε_mar) / (L : ℝ)) =
                ((ℓ : ℝ) / (L : ℝ)) * (innerRateExp U p - ε_mar) := by ring
            have h4 : (1 / (2 * (C₀ : ℝ))) * (innerRateExp U p - ε_mar) ≤
                ((ℓ : ℝ) / (L : ℝ)) * (innerRateExp U p - ε_mar) :=
              mul_le_mul_of_nonneg_right hℓ_ratio (by linarith [show ε_mar ≤ innerRateExp U p / 8 from min_le_left _ _])
            have hC1 : (1 : ℝ) ≤ (C₀ : ℝ) := Nat.one_le_cast.mpr hC₀_pos
            have h5 : ε_mar / (2 * (C₀ : ℝ)) ≤ ε_mar :=
              div_le_self hε_mar_pos.le (by linarith)
            have h4' : innerRateExp U p / (2 * (C₀ : ℝ)) - ε_mar / (2 * (C₀ : ℝ)) =
                (1 / (2 * (C₀ : ℝ))) * (innerRateExp U p - ε_mar) := by ring
            linarith [h2, h3, h4, h4', h5]
          have hsℓ : (m : ℝ) * ((ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ))) -
              W_log * logq (Fintype.card 𝔽) (m : ℝ) ≤ (s : ℝ) * (ℓ : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hs_ge (Nat.cast_nonneg ℓ)
            linarith [hW_log_ℓ]
          have hstep : (b : ℝ) * qEntropy (Fintype.card 𝔽) τ + innerRateExp U p * (ℓ : ℝ) -
              (ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ)) ≤ -δ_blk := by
            have hdiff' : (ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ)) - (ℓ : ℝ) * innerRateExp U p ≥
                innerRateExp U p / (2 * (C₀ : ℝ)) - ε_mar := by
              linarith [hdiff, show (ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ) - innerRateExp U p) =
                (ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ)) - (ℓ : ℝ) * innerRateExp U p by ring]
            have hcomm : innerRateExp U p * (ℓ : ℝ) = (ℓ : ℝ) * innerRateExp U p := mul_comm _ _
            have hfrac : innerRateExp U p / (4 * (C₀ : ℝ)) + innerRateExp U p / (16 * (C₀ : ℝ)) +
                innerRateExp U p / (8 * (C₀ : ℝ)) ≤ innerRateExp U p / (2 * (C₀ : ℝ)) := by
              have hdiff_eq : innerRateExp U p / (2 * (C₀ : ℝ)) -
                  (innerRateExp U p / (4 * (C₀ : ℝ)) + innerRateExp U p / (16 * (C₀ : ℝ)) +
                   innerRateExp U p / (8 * (C₀ : ℝ))) = innerRateExp U p / (16 * (C₀ : ℝ)) := by ring
              have hpos : 0 ≤ innerRateExp U p / (16 * (C₀ : ℝ)) := by positivity
              linarith
            linarith [hb_ent_lt, hdiff', hε3, hδ3, hcomm, hfrac]
          have hstep_m := mul_le_mul_of_nonneg_left hstep hm_pos.le
          linarith [hstep_m, hsℓ]
        have hz_ℓ : z_star⁻¹ ^ ℓ ≤ z_star⁻¹ ^ (L + 1) :=
          pow_le_pow_right₀ ((one_le_inv₀ hz0).mpr hz1.le) (by omega)
        calc ((F_2a j).card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ)))
            ≤ ((Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ) *
                (z_star⁻¹ * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * innerRateExp U p)) ^ ℓ) *
                (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) :=
              mul_le_mul_of_nonneg_right hcnt (Real.rpow_pos_of_pos hq_pos _).le
          _ = z_star⁻¹ ^ ℓ * (Fintype.card 𝔽 : ℝ) ^
                ((m : ℝ) * (b : ℝ) * qEntropy (Fintype.card 𝔽) τ + (m : ℝ) * innerRateExp U p * (ℓ : ℝ) +
                 (-((s : ℝ) * (ℓ : ℝ)))) := by
              rw [mul_pow, ← Real.rpow_natCast ((Fintype.card 𝔽 : ℝ) ^ _) ℓ, ← Real.rpow_mul hq_pos.le,
                  Real.rpow_add hq_pos, Real.rpow_add hq_pos]; ring
          _ ≤ z_star⁻¹ ^ (L + 1) * (M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ))) :=
              mul_le_mul hz_ℓ ((Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (by omega : 1 ≤ Fintype.card 𝔽)) hexp_2a).trans (hM_win m hm))
                (Real.rpow_pos_of_pos hq_pos _).le (by positivity)
          _ = _ := by ring
      -- Subcase 2b bound: `F_2b.card * q^{-s * ℓ} ≤ z_*^{-(L+1)} * M_win * q^{-(δ_blk / 2) * m}`
      have h2b_bd : (F_2b.card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) ≤
          z_star⁻¹ ^ (L + 1) * M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) := by
        have hF2b_card : (F_2b.card : ℝ) ≤
            z_star⁻¹ ^ (ℓ + 1) * (∑ O : Fin m → (Fin b → 𝔽) ⧸ U, (cosetBudget U p z_star O) ^ (ℓ + 1)) *
              (Fintype.card 𝔽 : ℝ) ^ (-(J : ℝ) * γ' * (m : ℝ)) := by
          have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := F_2b) (t := univ) (fun _ _ => mem_univ _)
          rw [hfib, Nat.cast_sum]
          have hper_O : ∀ O : Fin m → (Fin b → 𝔽) ⧸ U,
              ((F_2b.filter fun Ox => Ox.1 = O).card : ℝ) ≤
                (z_star⁻¹ * cosetBudget U p z_star O) ^ (ℓ + 1) * (Fintype.card 𝔽 : ℝ) ^ (-(J : ℝ) * γ' * (m : ℝ)) := by
            intro O
            have hinj : (F_2b.filter fun Ox => Ox.1 = O).card ≤
                (univ.filter fun x : Fin (ℓ + 1) → (Fin m → Fin b → 𝔽) =>
                  (∀ r : Fin (ℓ + 1), (∀ i : Fin m, Submodule.Quotient.mk (p := U) (x r i) = O i) ∧
                    blockHammingWt (x r) ≤ Nat.floor (p * (b * m : ℝ))) ∧
                  (∀ j : Fin J,
                    τ * (b : ℝ) * (m : ℝ) < (blockHammingWt (fun i => ∑ r : Fin (ℓ + 1), c_res j r • x r i) : ℝ) ∧
                    blockHammingWt (fun i => (a_piv j : 𝔽) • x (piv j) i + ∑ r : Fin (ℓ + 1), c_res j r • x r i) ≤
                      Nat.floor (p * (b * m : ℝ)))).card := by
              refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
              · intro Ox hOx
                simp only [Finset.mem_coe, F_2b, mem_filter, mem_univ, true_and] at hOx ⊢
                rw [← hOx.2]; exact hOx.1
              · intro Ox₁ hOx₁ Ox₂ hOx₂ heq
                simp only [Finset.mem_coe, mem_filter] at hOx₁ hOx₂
                exact Prod.ext (hOx₁.2.trans hOx₂.2.symm) heq
            exact (Nat.cast_le.mpr hinj).trans (count_regime2_subcase2b hm U hp0.le hz0 hz1 hF_eq
              (hcs m hm) O piv hpiv_mono a_piv c_res hc_res_supp hc_res_sum)
          calc ∑ O : Fin m → (Fin b → 𝔽) ⧸ U, ((F_2b.filter fun Ox => Ox.1 = O).card : ℝ)
              ≤ ∑ O : Fin m → (Fin b → 𝔽) ⧸ U,
                  (z_star⁻¹ * cosetBudget U p z_star O) ^ (ℓ + 1) * (Fintype.card 𝔽 : ℝ) ^ (-(J : ℝ) * γ' * (m : ℝ)) :=
                Finset.sum_le_sum fun O _ => hper_O O
            _ = _ := by simp_rw [mul_pow]; rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hexp_2b : (m : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p + ε_mar) +
            (-(J : ℝ) * γ' * (m : ℝ)) + (-((s : ℝ) * (ℓ : ℝ))) ≤
            W_log * logq (Fintype.card 𝔽) (m : ℝ) - δ_blk * (m : ℝ) := by
          have hL_pos : (0 : ℝ) < L := by positivity
          have hε_le : ε_mar ≤ innerRateExp U p / 8 ∧ ε_mar ≤ γ' / 8 :=
            ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _)⟩
          have hδ_le : δ_blk ≤ innerRateExp U p / 4 ∧ δ_blk ≤ γ' / 4 :=
            ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _)⟩
          -- `((ℓ + 1) F - ℓ H / L) ≤ F * N / L + ε_mar`
          have hbase : ((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p - (ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ)) ≤
              innerRateExp U p * (N : ℝ) / (L : ℝ) + ε_mar := by
            have h1 := mul_le_mul_of_nonneg_left hH_div_ge.le (Nat.cast_nonneg ℓ)
            have hN_cast : (N : ℝ) = (L : ℝ) - (ℓ : ℝ) := by dsimp only [N]; rw [Nat.cast_sub hℓL.le]
            have hℓ_div : (ℓ : ℝ) * (ε_mar / (L : ℝ)) ≤ ε_mar := by
              have hrew' : (ℓ : ℝ) * (ε_mar / (L : ℝ)) = ((ℓ : ℝ) / (L : ℝ)) * ε_mar := by ring
              rw [hrew']
              exact mul_le_of_le_one_left hε_mar_pos.le ((div_le_one hL_pos).mpr (by exact_mod_cast hℓL.le))
            have hrew : ((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p -
                (ℓ : ℝ) * (innerRateExp U p + (innerRateExp U p - ε_mar) / (L : ℝ)) =
                innerRateExp U p * ((L : ℝ) - (ℓ : ℝ)) / (L : ℝ) + (ℓ : ℝ) * (ε_mar / (L : ℝ)) := by
              push_cast; field_simp [hL_pos.ne']; ring
            rw [hN_cast]; linarith
          have hmargin : innerRateExp U p * (N : ℝ) / (L : ℝ) + 2 * ε_mar - (J : ℝ) * γ' ≤ -δ_blk := by
            by_cases hNbig : N₀ ≤ N
            · have hJ_gt := hN₀_ge N hNbig
              have hN_le_L : (N : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast (by omega : N ≤ L))
              have hFN : innerRateExp U p * (N : ℝ) / (L : ℝ) ≤ innerRateExp U p := by
                rw [mul_div_assoc]; exact mul_le_of_le_one_right hF_pos.le hN_le_L
              linarith
            · push Not at hNbig
              have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (le_max_left 1 _)
              have hFN : innerRateExp U p * (N : ℝ) / (L : ℝ) ≤ γ' / 4 := by
                have h1 : innerRateExp U p * (N₀ : ℝ) / (γ' / 4) ≤ (L : ℝ) := by
                  have hceil := Nat.le_ceil (innerRateExp U p * (N₀ : ℝ) / (γ' / 4))
                  have hle : L_N0 ≤ L := hL_N0
                  dsimp only [L_N0] at hle
                  have hcast : (Nat.ceil (innerRateExp U p * (N₀ : ℝ) / (γ' / 4)) : ℝ) ≤ (L : ℝ) := by
                    exact_mod_cast (by omega : Nat.ceil _ ≤ L)
                  exact hceil.trans hcast
                have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < γ' / 4)).mp h1
                have h3 : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hNbig.le
                rw [div_le_iff₀ hL_pos]
                have h4 : innerRateExp U p * (N : ℝ) ≤ innerRateExp U p * (N₀ : ℝ) :=
                  mul_le_mul_of_nonneg_left h3 hF_pos.le
                linarith
              have hJγ : γ' ≤ (J : ℝ) * γ' := le_mul_of_one_le_left hγ'_pos.le hJ1
              linarith [hε_le.2, hδ_le.2]
          have hsℓ : (m : ℝ) * ((ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ))) -
              W_log * logq (Fintype.card 𝔽) (m : ℝ) ≤ (s : ℝ) * (ℓ : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hs_ge (Nat.cast_nonneg ℓ)
            linarith [hW_log_ℓ]
          have hstep : ((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p + ε_mar - (J : ℝ) * γ' -
              (ℓ : ℝ) * (saddleEntropy U (L + 1) p / (L : ℝ)) ≤ -δ_blk := by
            linarith [hbase, hmargin]
          have hstep_m := mul_le_mul_of_nonneg_left hstep hm_pos.le
          linarith [hstep_m, hsℓ]
        calc (F_2b.card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ)))
            ≤ (z_star⁻¹ ^ (ℓ + 1) * (Fintype.card 𝔽 : ℝ) ^ ((m : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p + ε_mar)) *
                (Fintype.card 𝔽 : ℝ) ^ (-(J : ℝ) * γ' * (m : ℝ))) *
                (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (hF2b_card.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoset_sum_le (by positivity))
                  (Real.rpow_pos_of_pos hq_pos _).le)) (Real.rpow_pos_of_pos hq_pos _).le
          _ = z_star⁻¹ ^ (ℓ + 1) * (Fintype.card 𝔽 : ℝ) ^
                ((m : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * innerRateExp U p + ε_mar) +
                 (-(J : ℝ) * γ' * (m : ℝ)) + (-((s : ℝ) * (ℓ : ℝ)))) := by
              rw [Real.rpow_add hq_pos, Real.rpow_add hq_pos]; ring
          _ ≤ z_star⁻¹ ^ (L + 1) * (M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ))) :=
              mul_le_mul hz_pow_le ((Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (by omega : 1 ≤ Fintype.card 𝔽)) hexp_2b).trans (hM_win m hm))
                (Real.rpow_pos_of_pos hq_pos _).le (by positivity)
          _ = _ := by ring
      -- Sum Subcase 2a and Subcase 2b!
      calc (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ) / ((kSubspaces U m k).card : ℝ)
          ≤ (F_Ox.card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) := hunion_Ox F_Ox hcov
        _ ≤ ((F_2b.card : ℝ) + ∑ j : Fin J, ((F_2a j).card : ℝ)) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) :=
            mul_le_mul_of_nonneg_right hF_le (Real.rpow_pos_of_pos hq_pos _).le
        _ = (F_2b.card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) +
              ∑ j : Fin J, ((F_2a j).card : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (-((s : ℝ) * (ℓ : ℝ))) := by
            rw [add_mul, Finset.sum_mul]
        _ ≤ z_star⁻¹ ^ (L + 1) * M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) +
              ∑ _j : Fin J, (z_star⁻¹ ^ (L + 1) * M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ))) :=
            add_le_add h2b_bd (Finset.sum_le_sum fun j _ => h2a_bd j)
        _ = ((1 + (J : ℝ)) * z_star⁻¹ ^ (L + 1)) * M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) := by
            simp; ring
        _ ≤ ((L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1)) * M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) := by
            have hJ_le_L : J ≤ L := by
              dsimp only [J]
              have : Nat.log (Fintype.card 𝔽) N ≤ N := Nat.log_le_self _ _
              omega
            have h1J : (1 : ℝ) + (J : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : 1 + J ≤ L + 1)
            have h2 : (1 + (J : ℝ)) * z_star⁻¹ ^ (L + 1) ≤ (L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1) :=
              mul_le_mul h1J (by linarith) (pow_nonneg (inv_nonneg.mpr hz0.le) _) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hM_win_pos.le)
              (Real.rpow_pos_of_pos hq_pos _).le
  -- Final union bound over `E_dist_bad` and all `(ℓ, S)`!
  have hsub_all : ((kSubspaces U m k).filter fun C => HasSmallerRankList (L := L) U p C) ⊆
      E_dist_bad ∪ (Finset.Ico 1 L).biUnion (fun ℓ =>
        if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
          (validPat ℓ).biUnion (fun S => (kSubspaces U m k).filter fun C => realizesPat ℓ S C)
        else ∅) := by
    intro C hC
    simp only [mem_filter] at hC
    by_cases hbad : C ∈ E_dist_bad
    · exact mem_union_left _ hbad
    · refine mem_union_right _ ?_
      obtain ⟨ℓ, hℓ1, hℓL, hℓpow, S, hScard, hSsum, hSstd, O, x, hx_in, hx_S, hx_C, hx_nz, W, hW⟩ :=
        extract_smaller_rank_pattern hL2 U p C hC.2
      refine mem_biUnion.mpr ⟨ℓ, Finset.mem_Ico.mpr ⟨hℓ1, hℓL⟩, ?_⟩
      rw [if_pos hℓpow]
      refine mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_univ S, hScard, hSsum, hSstd⟩,
        mem_filter.mpr ⟨hC.1, O, x, hx_in, hx_S, ?_, W, hW⟩⟩
      intro c hc0 hcnz
      obtain ⟨u, huC, hueq⟩ := hx_C c hc0
      have hunz : u ≠ 0 := by
        intro hu0; apply hx_nz c hc0 hcnz; rw [← hueq, hu0]; funext i; simp [embedBlock]
      by_contra hle; push Not at hle
      apply hbad
      exact mem_filter.mpr ⟨hC.1, u, huC, hunz, by rwa [hueq]⟩
  have hcard_all : (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := L) U p C).card : ℝ) ≤
      (E_dist_bad.card : ℝ) + ∑ ℓ ∈ Finset.Ico 1 L,
        if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
          ∑ S ∈ validPat ℓ, (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ)
        else 0 := by
    have h1 := (Finset.card_le_card hsub_all).trans (Finset.card_union_le _ _)
    have h2 : ((Finset.Ico 1 L).biUnion fun ℓ =>
          if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
            (validPat ℓ).biUnion (fun S => (kSubspaces U m k).filter fun C => realizesPat ℓ S C)
          else ∅).card ≤
        ∑ ℓ ∈ Finset.Ico 1 L,
          if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
            ∑ S ∈ validPat ℓ, ((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card
          else 0 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ℓ _ => ?_)
      split_ifs
      · exact Finset.card_biUnion_le
      · simp
    have h3 : ((kSubspaces U m k).filter fun C => HasSmallerRankList (L := L) U p C).card ≤
        E_dist_bad.card + ∑ ℓ ∈ Finset.Ico 1 L,
          if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
            ∑ S ∈ validPat ℓ, ((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card
          else 0 := h1.trans (Nat.add_le_add_left h2 _)
    have hcast : ((∑ ℓ ∈ Finset.Ico 1 L,
          if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
            ∑ S ∈ validPat ℓ, ((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card
          else 0 : ℕ) : ℝ) =
        ∑ ℓ ∈ Finset.Ico 1 L,
          if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
            ∑ S ∈ validPat ℓ, (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ)
          else 0 := by
      rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro ℓ _; split_ifs <;> simp
    have h4 : (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := L) U p C).card : ℝ) ≤
        (E_dist_bad.card : ℝ) + ((∑ ℓ ∈ Finset.Ico 1 L,
          if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
            ∑ S ∈ validPat ℓ, ((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card
          else 0 : ℕ) : ℝ) := by exact_mod_cast h3
    rwa [hcast] at h4
  have hpow_exp : (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) = Real.exp (-c_sr * (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hq_pos]; congr 1; dsimp only [c_sr]; ring
  calc (((kSubspaces U m k).filter fun C => HasSmallerRankList (L := L) U p C).card : ℝ) /
        ((kSubspaces U m k).card : ℝ)
      ≤ ((E_dist_bad.card : ℝ) + ∑ ℓ ∈ Finset.Ico 1 L,
          if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
            ∑ S ∈ validPat ℓ, (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ)
          else 0) / ((kSubspaces U m k).card : ℝ) :=
        div_le_div_of_nonneg_right hcard_all (Nat.cast_nonneg _)
    _ = (E_dist_bad.card : ℝ) / ((kSubspaces U m k).card : ℝ) +
        ∑ ℓ ∈ Finset.Ico 1 L,
          if L + 1 ≤ Fintype.card 𝔽 ^ ℓ then
            ∑ S ∈ validPat ℓ, (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ) /
              ((kSubspaces U m k).card : ℝ)
          else 0 := by
        rw [add_div, Finset.sum_div]; congr 1; apply Finset.sum_congr rfl; intro ℓ _
        split_ifs
        · rw [Finset.sum_div]
        · rw [zero_div]
    _ ≤ M_win * (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ)) +
        ∑ ℓ ∈ Finset.Ico 1 L,
          (Fintype.card (Finset (Fin (ℓ + 1) → 𝔽)) : ℝ) *
            (((L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1)) * M_win *
              (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ))) := by
        apply add_le_add hprob_dist
        apply Finset.sum_le_sum; intro ℓ hℓ
        split_ifs with hpow
        · calc ∑ S ∈ validPat ℓ, (((kSubspaces U m k).filter fun C => realizesPat ℓ S C).card : ℝ) /
                  ((kSubspaces U m k).card : ℝ)
              ≤ ∑ _S ∈ validPat ℓ, (((L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1)) * M_win *
                  (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ))) :=
                Finset.sum_le_sum fun S hS => hper_pat ℓ hℓ hpow S hS
            _ = ((validPat ℓ).card : ℝ) * (((L + 1 : ℝ) * (z_star⁻¹ ^ (L + 1) + 1)) * M_win *
                  (Fintype.card 𝔽 : ℝ) ^ (-(δ_blk / 2) * (m : ℝ))) := by simp
            _ ≤ (Fintype.card (Finset (Fin (ℓ + 1) → 𝔽)) : ℝ) * _ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (validPat ℓ)) (by positivity)
        · positivity
    _ = C_pat * Real.exp (-c_sr * (m : ℝ)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, hpow_exp]
        dsimp only [C_pat, N_pat]; ring

end SmallerRankProp

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
