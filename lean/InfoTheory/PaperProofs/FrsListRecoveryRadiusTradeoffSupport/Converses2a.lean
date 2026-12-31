import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.CoordConverse
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Theorem 6 (`thm:converses-2a`): Large-Rate Converses for `(2, 4)`, `(4, 2)`, and General `(2, a)`

Formalizes Theorem 6 of `paper/frs-list-recovery-radius-tradeoff/main.tex`:
1. Case `(2, 4)`: piecewise upper bound eq. (17) strictly below `Φ_{2,4}(R) = 7/8 - 7/6 R` on `(0, 3/11)`.
2. Case `(4, 2)`: piecewise upper bound eq. (18) strictly below `Φ_{4,2}(R) = 3/4 - 3/2 R` on `(0, 1/6)`.
3. General `(2, a)` for all `a ≥ 4`: piecewise upper bound eq. (19) with `s ≥ 2a - 1`, strict disproof
   of `Φ_{2,a}(R)` on `(0, R_max(2, a))`, and `R_max(2, a) → 1/2` as `a → ∞` (eq. (20)).
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Filter Topology

/-! ### Shared Infrastructure: Disjoint Block Partitions and Asymptotic `rhoStar` Helper -/

/-- Partition a subset of `Fin n` into `t` pairwise disjoint blocks of specified sizes whenever
`∑ j, sizes j ≤ n`. -/
lemma exists_disjoint_block_partition (n t : ℕ) (sizes : Fin t → ℕ)
    (hsum : ∑ j : Fin t, sizes j ≤ n) :
    ∃ B : Fin t → Finset (Fin n),
      (∀ j, (B j).card = sizes j) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) := by
  let pref : Fin t → ℕ := fun j => ∑ i : Fin t with i.val < j.val, sizes i
  have hpref_add : ∀ j : Fin t, pref j + sizes j ≤ ∑ i : Fin t, sizes i := fun j => by
    have hsub : (Finset.univ.filter fun i : Fin t => i.val ≤ j.val) =
        insert j (Finset.univ.filter fun i : Fin t => i.val < j.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.univ.filter fun i : Fin t => i.val < j.val := by simp
    calc
      pref j + sizes j = ∑ i ∈ insert j (Finset.univ.filter fun i : Fin t => i.val < j.val), sizes i := by
        rw [Finset.sum_insert hnot]; ring
      _ = ∑ i ∈ Finset.univ.filter fun i : Fin t => i.val ≤ j.val, sizes i := by rw [hsub]
      _ ≤ ∑ i : Fin t, sizes i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hpref_lt : ∀ j₁ j₂ : Fin t, j₁.val < j₂.val → pref j₁ + sizes j₁ ≤ pref j₂ := fun j₁ j₂ hlt => by
    have hsub : insert j₁ (Finset.univ.filter fun i : Fin t => i.val < j₁.val) ⊆
        Finset.univ.filter fun i : Fin t => i.val < j₂.val := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | h' <;> omega
    have hnot : j₁ ∉ Finset.univ.filter fun i : Fin t => i.val < j₁.val := by simp
    calc
      pref j₁ + sizes j₁ = ∑ i ∈ insert j₁ (Finset.univ.filter fun i : Fin t => i.val < j₁.val), sizes i := by
        rw [Finset.sum_insert hnot]; ring
      _ ≤ pref j₂ := Finset.sum_le_sum_of_subset hsub
  let B : Fin t → Finset (Fin n) := fun j =>
    Finset.univ.filter fun i : Fin n => pref j ≤ i.val ∧ i.val < pref j + sizes j
  refine ⟨B, ?_, ?_⟩
  · intro j
    have hle_n : pref j + sizes j ≤ n := le_trans (hpref_add j) hsum
    let f : Fin (sizes j) → Fin n := fun r => ⟨pref j + r.val, by have := r.isLt; omega⟩
    have hf_inj : Function.Injective f := fun r₁ r₂ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [f] at this; omega)
    have himg : Finset.univ.image f = B j := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, B, Finset.mem_filter]
      constructor
      · rintro ⟨r, rfl⟩; dsimp only [f]; have := r.isLt; omega
      · rintro ⟨h1, h2⟩; exact ⟨⟨i.val - pref j, by omega⟩, Fin.ext (by dsimp only [f]; omega)⟩
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  · intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hpref_lt j₁ j₂ hlt; omega
    · have := hpref_lt j₂ j₁ hgt; omega

/-- Convert an asymptotic finite-`n` non-list-recoverability theorem (valid for all `s ≥ s_min`,
all `n ≥ n₀`, and every valid FRS instance) into `rhoStar R ℓ a ≤ U`. -/
lemma rhoStar_le_of_asymptotic_not_LR {R U : ℝ} {ℓ a s_min : ℕ}
    (hR0 : 0 < R) (hR1 : R < 1) (hU0 : 0 ≤ U) (hs_min : 1 ≤ s_min)
    (hnot : ∀ s ≥ s_min, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (γ : F) (α : Fin n → F),
        ValidFRS F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α →
        ¬ IsFRSListRecoverable F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α (U + ε) ℓ (ℓ ^ a - 1)) :
    rhoStar R ℓ a ≤ U := by
  apply rhoStar_le_of_not_achievable hU0
  intro ρ hρ_gt _ hAch
  rcases hAch with ⟨_, _, s₀, hs₀⟩
  let s := max s₀ s_min
  have hs_pos : 1 ≤ s := le_trans hs_min (le_max_right _ _)
  let ε := (ρ - U) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨n₀, hn₀⟩ := hnot s (le_max_right _ _) ε hε
  obtain ⟨n₁, hn₁⟩ := hs₀ s (le_max_left _ _)
  obtain ⟨N_k, hN_k⟩ := exists_nat_gt ((1 : ℝ) / (R * (s : ℝ)))
  let n := max (max n₀ n₁) (N_k + 1)
  have hn_pos : 1 ≤ n := by omega
  have hk_pos : 1 ≤ ⌊R * (s : ℝ) * (n : ℝ)⌋₊ := by
    rw [Nat.one_le_floor_iff]
    have hs_r : (0 : ℝ) < (s : ℝ) := by positivity
    have h1 : (1 : ℝ) / (R * (s : ℝ)) < (n : ℝ) := by
      have : (N_k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N_k < n)
      linarith
    have h2 := (div_lt_iff₀ (mul_pos hR0 hs_r)).mp h1
    linarith [show (n : ℝ) * (R * (s : ℝ)) = R * (s : ℝ) * (n : ℝ) by ring]
  have hk_le : ⌊R * (s : ℝ) * (n : ℝ)⌋₊ ≤ s * n := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_mul]; nlinarith [show (0 : ℝ) ≤ (s : ℝ) * (n : ℝ) by positivity]
  obtain ⟨p, hp_fact, γ, α, _, hV⟩ :=
    exists_validFRS_prime s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ hs_pos hn_pos hk_pos hk_le
  have hLR := hn₁ n (by omega) (ZMod p) γ α hV
  have hnotLR := hn₀ n (by omega) (ZMod p) γ α hV
  apply hnotLR
  intro Slist hSlist Mset hMdeg hMmiss
  exact hLR Slist hSlist Mset hMdeg fun f hf =>
    le_trans (hMmiss f hf) (mul_le_mul_of_nonneg_right (by dsimp only [ε]; linarith) (Nat.cast_nonneg n))

/-- Helper: if `f` vanishes on all `s` fold coordinates of block `i`, then `frsCodeword γ α f i = 0`. -/
lemma frsCodeword_eq_zero_of_eval_zero {F : Type} [Field F] {s n : ℕ}
    {γ : F} {α : Fin n → F} {f : Polynomial F} {i : Fin n}
    (h : ∀ t : Fin s, f.eval (γ ^ t.val * α i) = 0) :
    frsCodeword (s := s) γ α f i = 0 := by
  funext t; exact h t

/-- Helper: `frsCodeword γ α (f + g) i = frsCodeword γ α f i + frsCodeword γ α g i`. -/
lemma frsCodeword_add {F : Type} [Field F] {s n : ℕ}
    (γ : F) (α : Fin n → F) (f g : Polynomial F) (i : Fin n) :
    frsCodeword (s := s) γ α (f + g) i =
      frsCodeword (s := s) γ α f i + frsCodeword (s := s) γ α g i := by
  funext t; simp [frsCodeword]

/-- Helper: `eval` distributes over `Finset.sum`. -/
lemma polynomial_eval_finset_sum {F : Type} [Field F] {ι : Type*} (S : Finset ι)
    (f : ι → Polynomial F) (x : F) :
    (∑ j ∈ S, f j).eval x = ∑ j ∈ S, (f j).eval x :=
  map_sum (Polynomial.evalRingHom x) f S

/-- Helper: `frsCodeword γ α (∑ j ∈ s, f j) i = ∑ j ∈ s, frsCodeword γ α (f j) i`. -/
lemma frsCodeword_sum {F : Type} [Field F] {ι : Type*} {s n : ℕ}
    (γ : F) (α : Fin n → F) (S : Finset ι) (f : ι → Polynomial F) (i : Fin n) :
    frsCodeword (s := s) γ α (∑ j ∈ S, f j) i =
      ∑ j ∈ S, frsCodeword (s := s) γ α (f j) i := by
  funext t; simp [frsCodeword, polynomial_eval_finset_sum]

/-- Helper: `0/1` linear combinations of a linearly independent family are injective. -/
lemma linearIndependent_bin_sum {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ} {v : Fin m → V} (hli : LinearIndependent F v) (b₁ b₂ : Fin m → Bool)
    (heq : (∑ j : Fin m, if b₁ j then v j else 0) = (∑ j : Fin m, if b₂ j then v j else 0)) :
    b₁ = b₂ := by
  have hsub : ∑ j : Fin m, ((if b₁ j then (1 : F) else 0) - (if b₂ j then (1 : F) else 0)) • v j = 0 := by
    have h0 : (∑ j : Fin m, if b₁ j then v j else 0) - (∑ j : Fin m, if b₂ j then v j else 0) = 0 :=
      sub_eq_zero.mpr heq
    rw [← h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases b₁ j <;> cases b₂ j <;> simp
  have hzero := Fintype.linearIndependent_iff.mp hli _ hsub
  funext j
  have hj := hzero j
  cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp [h1, h2] at hj ⊢

/-- Helper: floor/division bounds for `z = ⌊R * s * n⌋₊ / s - 1`. -/
lemma z_bounds_of_floor (R : ℝ) (hR0 : 0 < R) (s n : ℕ) (hs : 1 ≤ s) (h5 : 5 < R * (n : ℝ)) :
    let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
    let z := k / s - 1
    1 ≤ k / s ∧ R * (n : ℝ) - 3 < (z : ℝ) ∧ (z : ℝ) ≤ R * (n : ℝ) := by
  intro k z
  have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hk_ge : R * (s : ℝ) * (n : ℝ) - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (R * (s : ℝ) * (n : ℝ)); linarith
  have hk_le : (k : ℝ) ≤ R * (s : ℝ) * (n : ℝ) := Nat.floor_le (by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith)
  have hks1 : 1 ≤ k / s := by
    have hsk : (s : ℝ) < (k : ℝ) := by
      have : 5 * (s : ℝ) < R * (s : ℝ) * (n : ℝ) := by nlinarith
      linarith
    have : s ≤ k := by exact_mod_cast le_of_lt hsk
    exact Nat.div_pos this (by omega)
  have hz_ge : R * (n : ℝ) - 3 < (z : ℝ) := by
    have hdiv : (k : ℝ) / (s : ℝ) - 1 < ((k / s : ℕ) : ℝ) := by
      have h1 : k < s * (k / s + 1) := by
        have := Nat.lt_div_mul_add (a := k) (b := s) (by omega); nlinarith
      have h2 : (k : ℝ) < (s : ℝ) * (((k / s : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      have h3 := (div_lt_iff₀ hs_r).mpr (by linarith : (k : ℝ) < (((k / s : ℕ) : ℝ) + 1) * (s : ℝ))
      linarith
    have hz_cast : (z : ℝ) = ((k / s : ℕ) : ℝ) - 1 := Nat.cast_sub hks1
    have hk_div : R * (n : ℝ) - 1 / (s : ℝ) < (k : ℝ) / (s : ℝ) := by
      rw [lt_div_iff₀ hs_r]; nlinarith [div_mul_cancel₀ (1 : ℝ) (ne_of_gt hs_r)]
    have h1s : 1 / (s : ℝ) ≤ 1 := by rw [div_le_one hs_r]; exact hs1_r
    linarith
  have hz_le : (z : ℝ) ≤ R * (n : ℝ) := by
    have h1 : s * z ≤ k := le_trans (Nat.mul_le_mul_left s (Nat.sub_le _ _)) (Nat.mul_div_le k s)
    have h2 : (s : ℝ) * (z : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    nlinarith
  exact ⟨hks1, hz_ge, hz_le⟩

/-- Helper: if every message in a `Finset` `Mset` of size `M` hits `Slist` on at least `H` blocks,
and `(n - H : ℝ) ≤ ρ * n`, then the FRS code is NOT `(ρ, ℓ, M - 1)`-list-recoverable. -/
lemma not_isFRSListRecoverable_of_hits {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s n k ℓ M H : ℕ} {γ : F} {α : Fin n → F} {ρ : ℝ}
    (hM : 1 ≤ M)
    (Slist : Fin n → Finset (Fin s → F)) (hSlist : ∀ i, (Slist i).card ≤ ℓ)
    (Mset : Finset (Polynomial F)) (hM_card : Mset.card = M)
    (hM_deg : ∀ f ∈ Mset, f ∈ Polynomial.degreeLT F k)
    (hM_hits : ∀ f ∈ Mset, H ≤ frsHitCount (frsCodeword (s := s) γ α f) Slist)
    (hH_le_n : H ≤ n)
    (hmiss_le : ((n - H : ℕ) : ℝ) ≤ ρ * (n : ℝ)) :
    ¬ IsFRSListRecoverable F s n k γ α ρ ℓ (M - 1) := by
  intro hLR
  have hcard_le := hLR Slist hSlist Mset hM_deg fun f hf => by
    have hhit := hM_hits f hf
    have hsum := frsMissCount_add_frsHitCount (frsCodeword (s := s) γ α f) Slist
    have hmiss_nat : frsMissCount (frsCodeword (s := s) γ α f) Slist ≤ n - H := by omega
    exact le_trans (by exact_mod_cast hmiss_nat) hmiss_le
  omega

/-! ### Step 1: Path-of-5-Squares Converse for `(2, 4)` on `(0, 2/41]` -/

private def path5Bcoeff (m : Fin 16) (r : Fin 10) : Bool :=
  if m.val < 4 then decide (r.val < 2 * (m.val + 1))
  else if m.val = 4 then false
  else if m.val < 10 then decide (r.val < 2 * (m.val - 5) ∨ r.val = 2 * (m.val - 5))
  else if m.val < 15 then decide (r.val < 2 * (m.val - 10) ∨ r.val = 2 * (m.val - 10) + 1)
  else true

private lemma path5_even_ok : ∀ (r₀ : Fin 10) (m₀ : Fin 16), r₀.val % 2 = 0 →
    let j₀ := r₀.val / 2
    (m₀.val = (if j₀ = 0 then 4 else j₀ - 1) ∨
     m₀.val = 5 + j₀ ∨ m₀.val = 10 + j₀ ∨
     m₀.val = (if j₀ = 4 then 15 else j₀)) →
    (∀ r' : Fin 10, r' ≠ r₀ → path5Bcoeff m₀ r' = path5Bcoeff ⟨if j₀ = 0 then 4 else j₀ - 1, by split_ifs <;> omega⟩ r') ∨
    (∀ r' : Fin 10, r' ≠ r₀ → path5Bcoeff m₀ r' = path5Bcoeff ⟨10 + j₀, by omega⟩ r') := by decide

private lemma path5_odd_ok : ∀ (r₀ : Fin 10) (m₀ : Fin 16), r₀.val % 2 ≠ 0 →
    let j₀ := r₀.val / 2
    (m₀.val = (if j₀ = 0 then 4 else j₀ - 1) ∨
     m₀.val = 5 + j₀ ∨ m₀.val = 10 + j₀ ∨
     m₀.val = (if j₀ = 4 then 15 else j₀)) →
    (∀ r' : Fin 10, r' ≠ r₀ → path5Bcoeff m₀ r' = path5Bcoeff ⟨if j₀ = 0 then 4 else j₀ - 1, by split_ifs <;> omega⟩ r') ∨
    (∀ r' : Fin 10, r' ≠ r₀ → path5Bcoeff m₀ r' = path5Bcoeff ⟨5 + j₀, by omega⟩ r') := by decide

/-- Step 1 of Theorem 6: Path-of-5-Squares converse for `(2, 4)` on `0 < R ≤ 1/22` and `1/22 ≤ R ≤ 2/41`. -/
theorem converses_24_path_of_5_squares (R : ℝ) (hR0 : 0 < R) (hR_le : R ≤ 2 / 41) :
    (R ≤ 1 / 22 → rhoStar R 2 4 ≤ 7 / 8 - 5 / 4 * R) ∧
    (1 / 22 ≤ R → rhoStar R 2 4 ≤ 5 / 6 - 1 / 3 * R) := by
  -- Unified finite-n construction for any R ∈ (0, 2/41], s ≥ 10
  have hfinite : ∀ s : ℕ, 10 ≤ s → ∀ n : ℕ, 10 ≤ n →
      let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
      let z := k / s - 1
      1 ≤ z → 10 * z ≤ n →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (γ : F) (α : Fin n → F),
        ValidFRS F s n k γ α →
        let n' := n - 10 * z
        -- Either regime 1 (0 < R ≤ 1/22) or regime 2 (1/22 ≤ R ≤ 2/41)
        ∀ H : ℕ, H ≤ n →
          (2 * z ≤ H ∧ H - 2 * z ≤ n' ∧
            (if 4 * z ≤ H then 4 * (H - 4 * z) + 12 * (H - 2 * z) else 12 * (H - 2 * z)) ≤ 2 * n') →
          ¬ IsFRSListRecoverable F s n k γ α (((n - H : ℕ) : ℝ) / (n : ℝ)) 2 (2 ^ 4 - 1) := by
    classical
    intro s hs n hn k z hz1 h10z F _ _ _ γ α hV n' H hHn ⟨hH2z, hdef_le, hdef_sum⟩
    -- 10 disjoint block groups B 0 .. B 9 of size z
    obtain ⟨B, hB_card, hB_disj⟩ := exists_disjoint_block_partition n 10 (fun _ => z) (by simpa using h10z)
    have hB_bud : ∀ j : Fin 10, s * (B j).card + 10 ≤ k := fun j => by
      rw [hB_card j]
      have h1 : s * (k / s) ≤ k := Nat.mul_div_le k s
      have h2 : 1 ≤ k / s := by omega
      have h3 : s * (k / s - 1) + s = s * (k / s) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right s h2)]
      dsimp only [z]; omega
    obtain ⟨fg, hfg_deg, hfg_van, hfg_li⟩ := exists_vanishing_indep_polys γ α 10 B hB_bud
    -- f j = fg (2*j), g j = fg (2*j + 1) for j : Fin 5
    let f : Fin 5 → Polynomial F := fun j => fg ⟨2 * j.val, by omega⟩
    let g : Fin 5 → Polynomial F := fun j => fg ⟨2 * j.val + 1, by omega⟩
    -- 16 messages indexed by Fin 16:
    --   0..3: shared vertices v_1..v_4 (index m = 0..3 → v_{m+1} = ∑_{t ≤ m} (f t + g t))
    --   4: v_0 = 0
    --   5..9: v_{j} + f j for j = 0..4
    --   10..14: v_{j} + g j for j = 0..4
    --   15: v_5 = v_4 + f 4 + g 4
    let v : Fin 6 → Polynomial F := fun m =>
      ∑ t : Fin 5 with t.val < m.val, (f t + g t)
    -- Coefficient vector of each of the 16 messages in the basis fg : Fin 10 → Polynomial F
    let coeff : Fin 16 → Fin 10 → F := fun m r =>
      if hm : m.val < 4 then
        -- v_{m+1}: 1 on 0 .. 2*m+1
        if r.val < 2 * (m.val + 1) then 1 else 0
      else if hm4 : m.val = 4 then
        0
      else if hm10 : m.val < 10 then
        -- v_j + f j where j = m - 5
        let j := m.val - 5
        if r.val < 2 * j ∨ r.val = 2 * j then 1 else 0
      else if hm15 : m.val < 15 then
        -- v_j + g j where j = m - 10
        let j := m.val - 10
        if r.val < 2 * j ∨ r.val = 2 * j + 1 then 1 else 0
      else
        -- v_5: all 1s
        1
    let msg : Fin 16 → Polynomial F := fun m => ∑ r : Fin 10, Polynomial.C (coeff m r) * fg r
    have hcoeff_inj : Function.Injective coeff := by
      intro m₁ m₂ heq
      -- Check each pair by deciding on Fin 16 × Fin 16 using indicator in Bool!
      let bcoeff : Fin 16 → Fin 10 → Bool := fun m r =>
        if m.val < 4 then decide (r.val < 2 * (m.val + 1))
        else if m.val = 4 then false
        else if m.val < 10 then decide (r.val < 2 * (m.val - 5) ∨ r.val = 2 * (m.val - 5))
        else if m.val < 15 then decide (r.val < 2 * (m.val - 10) ∨ r.val = 2 * (m.val - 10) + 1)
        else true
      have hcb : ∀ m r, coeff m r = if bcoeff m r then 1 else 0 := fun m r => by
        dsimp only [coeff, bcoeff]
        split_ifs <;> simp_all <;> omega
      have hb_eq : bcoeff m₁ = bcoeff m₂ := by
        funext r
        have hr := congrFun heq r
        rw [hcb m₁ r, hcb m₂ r] at hr
        cases h1 : bcoeff m₁ r <;> cases h2 : bcoeff m₂ r <;> simp [h1, h2] at hr ⊢
      have hb_inj : ∀ a b : Fin 16, (∀ r : Fin 10, bcoeff a r = bcoeff b r) → a = b := by decide
      exact hb_inj m₁ m₂ (congrFun hb_eq)
    have hmsg_inj : Function.Injective msg := by
      intro m₁ m₂ heq
      apply hcoeff_inj
      have hsub : ∑ r : Fin 10, (coeff m₁ r - coeff m₂ r) • fg r = 0 := by
        have h1 : msg m₁ - msg m₂ = 0 := sub_eq_zero.mpr heq
        rw [← h1]; dsimp only [msg]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.smul_eq_C_mul, map_sub, sub_mul]
      have hzero := Fintype.linearIndependent_iff.mp hfg_li (fun r => coeff m₁ r - coeff m₂ r) hsub
      funext r; exact sub_eq_zero.mp (hzero r)
    have hmsg_deg : ∀ m : Fin 16, msg m ∈ Polynomial.degreeLT F k := fun m => by
      dsimp only [msg]
      refine Submodule.sum_mem _ fun r _ => ?_
      rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hfg_deg r)
    -- Assigned blocks: on B (2*j) (where f j vanishes) and B (2*j + 1) (where g j vanishes),
    -- list the 2 collapsed symbols of square Q_j = {v_j, v_j + f_j, v_j + g_j, v_j + f_j + g_j}!
    -- Specifically:
    --   on B (2*j): {cw(v_j), cw(v_j + g_j)} (since f_j = 0 on B (2*j), v_j + f_j = v_j and v_j + f_j + g_j = v_j + g_j)
    --   on B (2*j + 1): {cw(v_j), cw(v_j + f_j)} (since g_j = 0 on B (2*j+1), v_j + g_j = v_j and v_j + f_j + g_j = v_j + f_j)
    let U_blocks : Finset (Fin n) := Finset.univ.biUnion B
    have hU_card : U_blocks.card = 10 * z := by
      rw [Finset.card_biUnion (fun a _ b _ hne => hB_disj a b hne)]
      simp [hB_card]
    let R_blocks : Finset (Fin n) := Finset.univ \ U_blocks
    have hR_card : R_blocks.card = n' := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU_card]
    -- Deficits for round-robin filling on R_blocks
    let d_def : Fin 16 → ℕ := fun m =>
      if m.val < 4 then H - 4 * z else H - 2 * z
    have hd_le : ∀ m : Fin 16, d_def m ≤ R_blocks.card := fun m => by
      rw [hR_card]; dsimp only [d_def]; split_ifs <;> omega
    have hd_sum : ∑ m : Fin 16, d_def m ≤ 2 * R_blocks.card := by
      rw [hR_card]
      have hsum_eq : ∑ m : Fin 16, d_def m = 4 * (H - 4 * z) + 12 * (H - 2 * z) := by
        dsimp only [d_def]
        rw [Fin.sum_univ_eq_sum_range (fun x => if x < 4 then H - 4 * z else H - 2 * z) 16]
        simp [Finset.sum_range_succ]; omega
      rw [hsum_eq]
      split_ifs at hdef_sum with h4z
      · exact hdef_sum
      · have h0 : H - 4 * z = 0 := by omega
        omega
    obtain ⟨S_rem, hS_rem_card, hS_rem_hits⟩ :=
      round_robin_fill (s := s) γ α 2 R_blocks msg d_def hd_le hd_sum
    -- Define Slist on all Fin n
    let vj_msg (j : Fin 5) : Polynomial F :=
      if h0 : j.val = 0 then msg ⟨4, by omega⟩ else msg ⟨j.val - 1, by omega⟩
    let Slist : Fin n → Finset (Fin s → F) := fun i =>
      if hi : ∃ r : Fin 10, i ∈ B r then
        let r := Classical.choose hi
        let j : Fin 5 := ⟨r.val / 2, by omega⟩
        if r.val % 2 = 0 then
          {frsCodeword (s := s) γ α (vj_msg j) i,
           frsCodeword (s := s) γ α (msg ⟨10 + j.val, by omega⟩) i}
        else
          {frsCodeword (s := s) γ α (vj_msg j) i,
           frsCodeword (s := s) γ α (msg ⟨5 + j.val, by omega⟩) i}
      else S_rem i
    have hSlist_card : ∀ i : Fin n, (Slist i).card ≤ 2 := fun i => by
      by_cases hi : ∃ r : Fin 10, i ∈ B r
      · simp only [Slist, dif_pos hi]
        split_ifs <;> exact le_trans (Finset.card_insert_le _ _) (by simp)
      · simp only [Slist, dif_neg hi]
        apply hS_rem_card
        rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, fun h => hi (Finset.mem_biUnion.mp h |>.imp fun r hr => hr.2)⟩
    -- Helper: for any r : Fin 10 and i ∈ B r, if (coeff m - coeff m') is supported only on {r},
    -- then frsCodeword (msg m) i = frsCodeword (msg m') i!
    have hcw_eq_on_B : ∀ (r : Fin 10) (i : Fin n), i ∈ B r → ∀ (m₁ m₂ : Fin 16),
        (∀ r' : Fin 10, r' ≠ r → coeff m₁ r' = coeff m₂ r') →
        frsCodeword (s := s) γ α (msg m₁) i = frsCodeword (s := s) γ α (msg m₂) i := by
      intro r i hi m₁ m₂ hdiff
      funext t
      simp only [frsCodeword, msg, polynomial_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun r' _ => ?_
      by_cases hr' : r' = r
      · subst hr'; rw [hfg_van r' i hi t, mul_zero, mul_zero]
      · rw [hdiff r' hr']
    -- Check that on B r (r = 2*j or 2*j+1), the 4 vertices of Q_j hit Slist!
    have hhit_on_B : ∀ (r : Fin 10) (i : Fin n), i ∈ B r →
        let j : Fin 5 := ⟨r.val / 2, by omega⟩
        ∀ m : Fin 16,
          (m.val = (if j.val = 0 then 4 else j.val - 1) ∨
           m.val = 5 + j.val ∨ m.val = 10 + j.val ∨
           m.val = (if j.val = 4 then 15 else j.val)) →
          frsCodeword (s := s) γ α (msg m) i ∈ Slist i := by
      intro r i hi j m hm
      have hex : ∃ r' : Fin 10, i ∈ B r' := ⟨r, hi⟩
      have hchoose : Classical.choose hex = r := by
        have hmem := Classical.choose_spec hex
        by_contra hne
        exact Finset.disjoint_left.mp (hB_disj _ _ hne) hmem hi
      simp only [Slist, dif_pos hex, hchoose]
      -- Verify coeff agrees outside r with one of the two listed messages!
      have hdiff_check : ∀ (m₁ m₂ : Fin 16) (r₀ : Fin 10),
          (∀ r' : Fin 10, r' ≠ r₀ → path5Bcoeff m₁ r' = path5Bcoeff m₂ r') →
          ∀ r' : Fin 10, r' ≠ r₀ → coeff m₁ r' = coeff m₂ r' := by
        intro m₁ m₂ r₀ hb r' hr'
        have hcb' : ∀ m r, coeff m r = if path5Bcoeff m r then 1 else 0 := fun m r => by
          dsimp only [coeff, path5Bcoeff]
          by_cases h4 : m.val < 4
          · simp only [h4, ↓reduceDIte, ↓reduceIte]; by_cases h : r.val < 2 * (m.val + 1) <;> simp [h]
          · by_cases he4 : m.val = 4
            · simp [h4, he4]
            · by_cases h10 : m.val < 10
              · simp only [h4, he4, h10, ↓reduceDIte, ↓reduceIte]
                by_cases h : r.val < 2 * (m.val - 5) ∨ r.val = 2 * (m.val - 5) <;> simp [h]
              · by_cases h15 : m.val < 15
                · simp only [h4, he4, h10, h15, ↓reduceDIte, ↓reduceIte]
                  by_cases h : r.val < 2 * (m.val - 10) ∨ r.val = 2 * (m.val - 10) + 1 <;> simp [h]
                · simp [h4, he4, h10, h15]
        rw [hcb' m₁ r', hcb' m₂ r', hb r' hr']
      by_cases hpar : r.val % 2 = 0
      · rw [if_pos hpar]
        rw [Finset.mem_insert]
        rcases path5_even_ok r m hpar hm with h1 | h2
        · left
          have hvj : vj_msg j = msg ⟨if j.val = 0 then 4 else j.val - 1, by split_ifs <;> omega⟩ := by
            dsimp only [vj_msg]; split_ifs <;> rfl
          rw [hvj]
          exact hcw_eq_on_B r i hi m _ (hdiff_check m _ r h1)
        · right; rw [Finset.mem_singleton]
          exact hcw_eq_on_B r i hi m ⟨10 + j.val, by omega⟩ (hdiff_check m _ r h2)
      · rw [if_neg hpar]
        rw [Finset.mem_insert]
        rcases path5_odd_ok r m hpar hm with h1 | h2
        · left
          have hvj : vj_msg j = msg ⟨if j.val = 0 then 4 else j.val - 1, by split_ifs <;> omega⟩ := by
            dsimp only [vj_msg]; split_ifs <;> rfl
          rw [hvj]
          exact hcw_eq_on_B r i hi m _ (hdiff_check m _ r h1)
        · right; rw [Finset.mem_singleton]
          exact hcw_eq_on_B r i hi m ⟨5 + j.val, by omega⟩ (hdiff_check m _ r h2)
    -- Now count hits for each message m : Fin 16!
    let Mset : Finset (Polynomial F) := Finset.univ.image msg
    have hMset_card : Mset.card = 16 := by
      rw [Finset.card_image_of_injective _ hmsg_inj, Finset.card_univ, Fintype.card_fin]
    have hMset_hits : ∀ f ∈ Mset, H ≤ frsHitCount (frsCodeword (s := s) γ α f) Slist := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩
      -- Hits on R_blocks ≥ d_def m
      have hR_sub : (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg m) i ∈ S_rem i) ⊆
          (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg m) i ∈ Slist i) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiR, hmem⟩
        refine Finset.mem_filter.mpr ⟨hiR, ?_⟩
        have hnotU : ¬ ∃ r : Fin 10, i ∈ B r := fun ⟨r, hr⟩ =>
          (Finset.mem_sdiff.mp hiR).2 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩)
        simpa [Slist, dif_neg hnotU] using hmem
      have hR_ge : d_def m ≤ (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg m) i ∈ Slist i).card :=
        le_trans (hS_rem_hits m) (Finset.card_le_card hR_sub)
      -- Assigned blocks in U_blocks: 4 blocks if m < 4, 2 blocks if m ≥ 4
      let asgnR : Finset (Fin 10) := Finset.univ.filter fun r =>
        let j := r.val / 2
        m.val = (if j = 0 then 4 else j - 1) ∨
        m.val = 5 + j ∨ m.val = 10 + j ∨
        m.val = (if j = 4 then 15 else j)
      have hasgn_card : asgnR.card = if m.val < 4 then 4 else 2 := by
        have hdec : ∀ m₀ : Fin 16,
            (Finset.univ.filter fun r : Fin 10 =>
              let j := r.val / 2
              m₀.val = (if j = 0 then 4 else j - 1) ∨
              m₀.val = 5 + j ∨ m₀.val = 10 + j ∨
              m₀.val = (if j = 4 then 15 else j)).card = if m₀.val < 4 then 4 else 2 := by decide
        exact hdec m
      let A_m : Finset (Fin n) := asgnR.biUnion B
      have hA_card : A_m.card = (if m.val < 4 then 4 else 2) * z := by
        rw [Finset.card_biUnion (fun a _ b _ hne => hB_disj a b hne)]
        simp [hB_card, hasgn_card]
      have hA_sub_hits : A_m ⊆ (Finset.univ.filter fun i => frsCodeword (s := s) γ α (msg m) i ∈ Slist i) := by
        intro i hi
        rcases Finset.mem_biUnion.mp hi with ⟨r, hr, hiB⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit_on_B r i hiB m (Finset.mem_filter.mp hr).2⟩
      have hA_disj_R : Disjoint A_m (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg m) i ∈ Slist i) := by
        rw [Finset.disjoint_left]
        intro i hiA hiR
        rcases Finset.mem_biUnion.mp hiA with ⟨r, _, hiB⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiR).1).2
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hiB⟩)
      have htot : A_m.card + (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg m) i ∈ Slist i).card ≤
          frsHitCount (frsCodeword (s := s) γ α (msg m)) Slist := by
        rw [← Finset.card_union_of_disjoint hA_disj_R]
        refine Finset.card_le_card (Finset.union_subset hA_sub_hits fun i hi => ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      rw [hA_card] at htot
      dsimp only [d_def] at hR_ge
      split_ifs at htot hR_ge <;> omega
    exact not_isFRSListRecoverable_of_hits (by norm_num) Slist hSlist_card Mset hMset_card
      (fun f hf => by rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩; exact hmsg_deg m)
      hMset_hits hHn (le_of_eq (div_mul_cancel₀ _ (by exact_mod_cast (by omega : n ≠ 0))).symm)
  -- Now deduce both rate regimes!
  constructor
  · -- Regime 1: 0 < R ≤ 1/22 → rhoStar R 2 4 ≤ 7/8 - 5/4 * R
    intro hR_122
    apply rhoStar_le_of_asymptotic_not_LR hR0 (by linarith) (by linarith) (by norm_num : 1 ≤ 10)
    intro s hs ε hε
    -- Choose N large enough that z = ⌊k/s⌋ - 1 = Rn - O(1) gives H = ⌊(2n + 20z)/16⌋ ≥ (1/8 + 5/4 R - ε) n
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (5 / R)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (10 / ε)
    refine ⟨max (max N₁ N₂) 100, fun n hn F _ _ _ γ α hV => ?_⟩
    let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
    let z := k / s - 1
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hRn5 : 5 < R * (n : ℝ) := by
      have h1 : (5 : ℝ) / R < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast (by omega : N₁ ≤ n))
      have := (div_lt_iff₀ hR0).mp h1; linarith
    obtain ⟨_, hz_ge_r, hz_le_r⟩ := z_bounds_of_floor R hR0 s n (by omega) hRn5
    have hz1 : 1 ≤ z := by
      have : (1 : ℝ) < (z : ℝ) := by linarith
      exact_mod_cast le_of_lt this
    have h10z : 10 * z ≤ n := by
      have : (10 * z : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    -- Use H := min (4 * z) ((2 * n + 4 * z) / 12) if 4*z > (2*n + 20*z)/16 else (2*n + 20*z)/16!
    -- Even simpler: let H := (2 * n + 20 * z) / 16 when 4 * z ≤ (2 * n + 20 * z) / 16, else 4 * z!
    -- Wait: at R ≤ 1/22, (2n + 20z)/16 ≥ (2n + 20Rn - 60)/16 ≥ 4Rn ≥ 4z EXCEPT possibly by O(1) at R = 1/22!
    -- Using H := min ((2 * n + 20 * z) / 16) ((2 * n + 4 * z) / 12) handles BOTH cases uniformly with ZERO O(1) boundary issue!
    -- Wait: if 4*z ≤ (2*n + 20*z)/16, then 64*z ≤ 2*n + 20*z ↔ 44*z ≤ 2*n ↔ 22*z ≤ n, AND then (2*n + 20*z)/16 ≤ (2*n + 4*z)/12!
    -- If 22*z > n, then (2*n + 4*z)/12 < 4*z!
    -- WAIT A SECOND! Check that algebra:
    --   22 * z ≤ n  ⟹  4 * z ≤ (2 * n + 20 * z) / 16 (since 64*z ≤ 2*n + 20*z)
    --   AND since z ≤ R*n ≤ n/22, we ALWAYS have 22 * z ≤ n!!
    have h22z : 22 * z ≤ n := by
      have : (22 * z : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    let H := (2 * n + 20 * z) / 16
    have h4z_le_H : 4 * z ≤ H := by dsimp only [H]; omega
    have hH_le_n : H ≤ n := by dsimp only [H]; omega
    have hdef_le : H - 2 * z ≤ n - 10 * z := by dsimp only [H]; omega
    have hdef_sum : (if 4 * z ≤ H then 4 * (H - 4 * z) + 12 * (H - 2 * z) else 12 * (H - 2 * z)) ≤ 2 * (n - 10 * z) := by
      rw [if_pos h4z_le_H]; dsimp only [H]; omega
    have hnot := hfinite s hs n (by omega) hz1 h10z F γ α hV H hH_le_n ⟨le_trans (by omega : 2 * z ≤ 4 * z) h4z_le_H, hdef_le, hdef_sum⟩
    intro hLR; apply hnot
    -- Show ((n - H) : ℝ) / n ≤ (7/8 - 5/4 R) + ε
    have hle : ((n - H : ℕ) : ℝ) / (n : ℝ) ≤ 7 / 8 - 5 / 4 * R + ε := by
      rw [div_le_iff₀ hn_r, Nat.cast_sub hH_le_n]
      have hH_ge : (2 * (n : ℝ) + 20 * (z : ℝ)) / 16 - 1 < (H : ℝ) := by
        have h1 : 2 * n + 20 * z < 16 * (H + 1) := by dsimp only [H]; omega
        have h2 : 2 * (n : ℝ) + 20 * (z : ℝ) < 16 * ((H : ℝ) + 1) := by exact_mod_cast h1
        linarith
      have h10_lt : 10 < ε * (n : ℝ) := by
        have h1 : 10 / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast (by omega : N₂ ≤ n))
        have := (div_lt_iff₀ hε).mp h1; linarith
      linarith
    intro Slist hSlist Mset hMdeg hMmiss
    exact hLR Slist hSlist Mset hMdeg fun f hf =>
      le_trans (hMmiss f hf) (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))
  · -- Regime 2: 1/22 ≤ R ≤ 2/41 → rhoStar R 2 4 ≤ 5/6 - 1/3 * R
    intro hR_ge
    apply rhoStar_le_of_asymptotic_not_LR hR0 (by linarith) (by linarith) (by norm_num : 1 ≤ 10)
    intro s hs ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (5 / R)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (15 / ε)
    refine ⟨max (max N₁ N₂) 100, fun n hn F _ _ _ γ α hV => ?_⟩
    let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
    let z := k / s - 1
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hRn5 : 5 < R * (n : ℝ) := by
      have h1 : (5 : ℝ) / R < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast (by omega : N₁ ≤ n))
      have := (div_lt_iff₀ hR0).mp h1; linarith
    obtain ⟨_, hz_ge_r, hz_le_r⟩ := z_bounds_of_floor R hR0 s n (by omega) hRn5
    have hz1 : 1 ≤ z := by
      have : (1 : ℝ) < (z : ℝ) := by linarith
      exact_mod_cast le_of_lt this
    have h10z : 10 * z ≤ n := by
      have : (10 * z : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    let H := min (4 * z) ((2 * n + 4 * z) / 12)
    have hH_le_n : H ≤ n := by dsimp only [H]; omega
    have hH_ge_2z : 2 * z ≤ H := by
      have h1 : 2 * z ≤ (2 * n + 4 * z) / 12 := by omega
      exact le_min (by omega) h1
    have hdef_le : H - 2 * z ≤ n - 10 * z := by dsimp only [H]; omega
    have hdef_sum : (if 4 * z ≤ H then 4 * (H - 4 * z) + 12 * (H - 2 * z) else 12 * (H - 2 * z)) ≤ 2 * (n - 10 * z) := by
      split_ifs <;> dsimp only [H] at * <;> omega
    have hnot := hfinite s hs n (by omega) hz1 h10z F γ α hV H hH_le_n ⟨hH_ge_2z, hdef_le, hdef_sum⟩
    intro hLR; apply hnot
    have hle : ((n - H : ℕ) : ℝ) / (n : ℝ) ≤ 5 / 6 - 1 / 3 * R + ε := by
      rw [div_le_iff₀ hn_r, Nat.cast_sub hH_le_n]
      have hH_ge : min (4 * (z : ℝ)) ((2 * (n : ℝ) + 4 * (z : ℝ)) / 12 - 1) ≤ (H : ℝ) := by
        dsimp only [H]
        rw [Nat.cast_min]
        refine le_min (le_trans (min_le_left _ _) (le_of_eq (by rw [Nat.cast_mul, Nat.cast_ofNat]))) ?_
        refine le_trans (min_le_right _ _) ?_
        have h1 : 2 * n + 4 * z < 12 * ((2 * n + 4 * z) / 12 + 1) := by omega
        have h2 : 2 * (n : ℝ) + 4 * (z : ℝ) < 12 * ((((2 * n + 4 * z) / 12 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        linarith
      have h15_lt : 15 < ε * (n : ℝ) := by
        have h1 : 15 / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast (by omega : N₂ ≤ n))
        have := (div_lt_iff₀ hε).mp h1; linarith
      have h1 : (1 / 6 + 1 / 3 * R) * (n : ℝ) - 15 ≤ 4 * (z : ℝ) := by nlinarith
      have h2 : (1 / 6 + 1 / 3 * R) * (n : ℝ) - 15 ≤ (2 * (n : ℝ) + 4 * (z : ℝ)) / 12 - 1 := by nlinarith
      have h3 : (1 / 6 + 1 / 3 * R) * (n : ℝ) - 15 ≤ (H : ℝ) := le_trans (le_min h1 h2) hH_ge
      linarith
    intro Slist hSlist Mset hMdeg hMmiss
    exact hLR Slist hSlist Mset hMdeg fun f hf =>
      le_trans (hMmiss f hf) (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))

/-! ### Step 2: Symmetric `2^(a-1)`-Bridge Two-Cube for General `(2, a)` (`a ≥ 4`, `s ≥ 2a - 1`) -/

/-- Excess parameter `G_a := ((a - 1) / (a - 2)) * (2^a - 4) + 1` in Theorem 6(3). -/
def bridgeGa (a : ℕ) : ℝ :=
  ((a : ℝ) - 1) / ((a : ℝ) - 2) * ((2 ^ a : ℝ) - 4) + 1

/-- First transition rate `R_1(a) := (a - 2) / (3a - 4)` in Theorem 6(3). -/
def bridgeR1 (a : ℕ) : ℝ :=
  ((a : ℝ) - 2) / (3 * (a : ℝ) - 4)

/-- Second transition rate `R_2(a) := (a - 2) / (2(a - 1))` in Theorem 6(3). -/
def bridgeR2 (a : ℕ) : ℝ :=
  ((a : ℝ) - 2) / (2 * ((a : ℝ) - 1))

/-- Disproof horizon `R_max(2, a)` in Theorem 6(3) (eq. (20)). -/
def bridgeRmax (a : ℕ) : ℝ :=
  if a = 4 then 3 / 11
  else if a = 5 then 6 / 17
  else (((a : ℝ) - 1) / (2 * (a : ℝ))) * (((2 ^ a : ℝ) - 4) / ((2 ^ a : ℝ) - 2))

/-- Finite-`n` Symmetric `2^(a-1)`-Bridge Two-Cube construction for any `a ≥ 4` and `s ≥ 2a - 1`:
produces `2^a` distinct messages in `F[X]_{<k}` and size-`2` input lists such that EVERY message
receives at least `H = (a - 1) * z₁ + z₂ + z₂ / 2 + (2 * n') / 2^a` hits. -/
theorem symmetric_bridge_2a_finite (a : ℕ) (ha : 4 ≤ a)
    {s n k : ℕ} (hs : 2 * a - 1 ≤ s)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (γ : F) (α : Fin n → F)
    (hV : ValidFRS F s n k γ α) :
    let h := 2 ^ (a - 1)
    let M := 2 ^ a
    let z := k / s - 1
    let z₁ := min (z / (a - 2)) (n / (2 * (a - 1)))
    let c_bud := min z (n - 2 * (a - 1) * z₁)
    let z₂ := c_bud / h
    let n' := n - 2 * (a - 1) * z₁ - h * z₂
    let H := (a - 1) * z₁ + z₂ + z₂ / 2 + (2 * n') / M
    1 ≤ k / s →
    H ≤ n →
    ¬ IsFRSListRecoverable F s n k γ α (((n - H : ℕ) : ℝ) / (n : ℝ)) 2 (M - 1) := by
  classical
  intro h M z z₁ c_bud z₂ n' H hks1 hHn
  have hM_eq : M = 2 * h := by dsimp only [M, h]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hh_pos : 0 < h := Nat.pow_pos (by norm_num)
  have hM_pos : 1 ≤ M := by omega
  have hz1_le_z : (a - 2) * z₁ ≤ z := by
    have : z₁ ≤ z / (a - 2) := min_le_left _ _
    exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le z (a - 2))
  have hz1_le_n : 2 * (a - 1) * z₁ ≤ n := by
    have : z₁ ≤ n / (2 * (a - 1)) := min_le_right _ _
    exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le n (2 * (a - 1)))
  have hz2_le_z : h * z₂ ≤ z := by
    have h1 : h * z₂ ≤ c_bud := Nat.mul_div_le c_bud h
    exact le_trans h1 (min_le_left _ _)
  have htot_le_n : 2 * (a - 1) * z₁ + h * z₂ ≤ n := by
    have h1 : h * z₂ ≤ n - 2 * (a - 1) * z₁ := le_trans (Nat.mul_div_le c_bud h) (min_le_right _ _)
    omega
  -- Partition blocks into A_0..A_{a-2}, B_0..B_{a-2} (size z₁ each) and C_0..C_{h-1} (size z₂ each)
  let t := 2 * (a - 1) + h
  let sizes : Fin t → ℕ := fun idx => if idx.val < 2 * (a - 1) then z₁ else z₂
  have hsizes_sum : ∑ idx : Fin t, sizes idx = 2 * (a - 1) * z₁ + h * z₂ := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < 2 * (a - 1) then z₁ else z₂) t]
    have hsplit : Finset.range t = Finset.range (2 * (a - 1)) ∪ Finset.Ico (2 * (a - 1)) t := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; dsimp only [t]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega)]
    have h1 : ∑ i ∈ Finset.range (2 * (a - 1)), (if i < 2 * (a - 1) then z₁ else z₂) = 2 * (a - 1) * z₁ := by
      rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)]
      simp [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ i ∈ Finset.Ico (2 * (a - 1)) t, (if i < 2 * (a - 1) then z₁ else z₂) = h * z₂ := by
      rw [Finset.sum_congr rfl fun i hi => if_neg (by have := (Finset.mem_Ico.mp hi).1; omega)]
      simp [Finset.sum_const, Nat.card_Ico, smul_eq_mul, t]
    rw [h1, h2]
  obtain ⟨Grp, hGrp_card, hGrp_disj⟩ :=
    exists_disjoint_block_partition n t sizes (hsizes_sum ▸ htot_le_n)
  let A_grp : Fin (a - 1) → Finset (Fin n) := fun j => Grp ⟨j.val, by dsimp only [t]; omega⟩
  let B_grp : Fin (a - 1) → Finset (Fin n) := fun j => Grp ⟨(a - 1) + j.val, by dsimp only [t]; omega⟩
  let C_grp : Fin h → Finset (Fin n) := fun m => Grp ⟨2 * (a - 1) + m.val, by dsimp only [t]; omega⟩
  have hA_card : ∀ j, (A_grp j).card = z₁ := fun j => by
    dsimp only [A_grp]; rw [hGrp_card]; dsimp only [sizes]; rw [if_pos (by omega)]
  have hB_card : ∀ j, (B_grp j).card = z₁ := fun j => by
    dsimp only [B_grp]; rw [hGrp_card]; dsimp only [sizes]; rw [if_pos (by omega)]
  have hC_card : ∀ m, (C_grp m).card = z₂ := fun m => by
    dsimp only [C_grp]; rw [hGrp_card]; dsimp only [sizes]; rw [if_neg (by omega)]
  -- Build 2*(a-1) linearly independent vanishing polynomials f_j, g_j
  let Van : Fin (2 * (a - 1)) → Finset (Fin n) := fun idx =>
    if hj : idx.val < a - 1 then
      (Finset.univ.erase ⟨idx.val, hj⟩).biUnion A_grp
    else
      (Finset.univ.erase ⟨idx.val - (a - 1), by omega⟩).biUnion B_grp
  have hVan_bud : ∀ idx : Fin (2 * (a - 1)), s * (Van idx).card + 2 * (a - 1) ≤ k := fun idx => by
    have hcard_le : (Van idx).card ≤ (a - 2) * z₁ := by
      dsimp only [Van]
      split_ifs with hj
      · refine le_trans Finset.card_biUnion_le ?_
        simp [hA_card, Finset.card_erase_of_mem (Finset.mem_univ _), smul_eq_mul]
        have : a - 1 - 1 = a - 2 := by omega
        rw [this]
      · refine le_trans Finset.card_biUnion_le ?_
        simp [hB_card, Finset.card_erase_of_mem (Finset.mem_univ _), smul_eq_mul]
        have : a - 1 - 1 = a - 2 := by omega
        rw [this]
    have hsz : s * z + s ≤ k := by
      have h1 : s * (k / s) ≤ k := Nat.mul_div_le k s
      have h2 : s * (k / s - 1) + s = s * (k / s) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right s hks1)]
      dsimp only [z]; omega
    have h1 : s * (Van idx).card ≤ s * z := Nat.mul_le_mul_left s (le_trans hcard_le hz1_le_z)
    omega
  obtain ⟨fg, hfg_deg, hfg_van, hfg_li⟩ :=
    exists_vanishing_indep_polys γ α (2 * (a - 1)) Van hVan_bud
  let f : Fin (a - 1) → Polynomial F := fun j => fg ⟨j.val, by omega⟩
  let g : Fin (a - 1) → Polynomial F := fun j => fg ⟨(a - 1) + j.val, by omega⟩
  -- Enumerate {0, 1}^{a-1} via eBits : Fin h ≃ (Fin (a - 1) → Bool)
  let eBits : Fin h ≃ (Fin (a - 1) → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [h])).symm
  let u_msg : Fin h → Polynomial F := fun m =>
    ∑ j : Fin (a - 1), if eBits m j then f j else 0
  let v_msg : Fin h → Polynomial F := fun m =>
    ∑ j : Fin (a - 1), if eBits m j then g j else 0
  -- Construct bridge polynomial f_bridge ∉ span(fg) matching u_m - v_m on C_m
  let C_all : Finset (Fin n) := Finset.univ.biUnion C_grp
  have hC_all_card : C_all.card = h * z₂ := by
    rw [Finset.card_biUnion (fun m₁ _ m₂ _ hne => hGrp_disj _ _ (by intro heq; exact hne (Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega))))]
    rw [Finset.sum_congr rfl fun m _ => hC_card m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let target : Fin n → Fin s → F := fun i t =>
    if hi : ∃ m : Fin h, i ∈ C_grp m then
      let m := Classical.choose hi
      (u_msg m - v_msg m).eval (γ ^ t.val * α i)
    else 0
  let fgSub : Fin (2 * (a - 1)) → Polynomial.degreeLT F k := fun j => ⟨fg j, hfg_deg j⟩
  let U_span : Submodule F (Polynomial.degreeLT F k) := Submodule.span F (Set.range fgSub)
  haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
  have hU_dim : Module.finrank F U_span < 2 * a - 1 := by
    have hle : Module.finrank F U_span ≤ 2 * (a - 1) := by
      have hU_eq : U_span = LinearMap.range (Fintype.linearCombination F fgSub) := by
        dsimp only [U_span]; exact (Fintype.range_linearCombination F fgSub).symm
      rw [hU_eq]
      calc Module.finrank F (LinearMap.range (Fintype.linearCombination F fgSub))
          ≤ Module.finrank F (Fin (2 * (a - 1)) → F) := LinearMap.finrank_range_le _
        _ = 2 * (a - 1) := by simp
    omega
  have hC_bud : s * C_all.card + (2 * a - 1) ≤ k := by
    rw [hC_all_card]
    have hsz : s * z + s ≤ k := by
      have h1 : s * (k / s) ≤ k := Nat.mul_div_le k s
      have h2 : s * (k / s - 1) + s = s * (k / s) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right s hks1)]
      dsimp only [z]; omega
    have : s * (h * z₂) ≤ s * z := Nat.mul_le_mul_left s hz2_le_z
    omega
  obtain ⟨f_br, hf_br_notU, hf_br_eval⟩ :=
    exists_lagrange_bridge_poly hV C_all target U_span (2 * a - 1) hU_dim hC_bud
  -- Define the M = 2*h messages: msg ⟨m, _⟩ = u_msg m for m < h, msg ⟨h + m, _⟩ = f_br.val + v_msg m
  let msg : Fin M → Polynomial F := fun idx =>
    if hm : idx.val < h then u_msg ⟨idx.val, hm⟩
    else f_br.val + v_msg ⟨idx.val - h, by omega⟩
  have hmsg_deg : ∀ idx : Fin M, msg idx ∈ Polynomial.degreeLT F k := fun idx => by
    dsimp only [msg]
    split_ifs with hm
    · refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs; exact hfg_deg _; exact Submodule.zero_mem _
    · refine Submodule.add_mem _ f_br.property (Submodule.sum_mem _ fun j _ => ?_)
      split_ifs; exact hfg_deg _; exact Submodule.zero_mem _
  have hu_mem_U : ∀ m : Fin h, (⟨u_msg m, by
      refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ : Polynomial.degreeLT F k) ∈ U_span := by
    intro m
    have heq : (⟨u_msg m, by
        refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ : Polynomial.degreeLT F k) =
        ∑ j : Fin (a - 1), if eBits m j then fgSub ⟨j.val, by omega⟩ else 0 := by
      apply Subtype.ext; simp [u_msg, f, fgSub, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    rw [heq]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    · exact Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩
    · exact Submodule.zero_mem _
  have hv_mem_U : ∀ m : Fin h, (⟨v_msg m, by
      refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ : Polynomial.degreeLT F k) ∈ U_span := by
    intro m
    have heq : (⟨v_msg m, by
        refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ : Polynomial.degreeLT F k) =
        ∑ j : Fin (a - 1), if eBits m j then fgSub ⟨(a - 1) + j.val, by omega⟩ else 0 := by
      apply Subtype.ext; simp [v_msg, g, fgSub, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    rw [heq]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    · exact Submodule.subset_span ⟨⟨(a - 1) + j.val, by omega⟩, rfl⟩
    · exact Submodule.zero_mem _
  have hmsg_inj : Function.Injective msg := by
    intro idx₁ idx₂ heq
    dsimp only [msg] at heq
    split_ifs at heq with h1 h2 h2
    · have hf_li : LinearIndependent F f :=
        hfg_li.comp (fun j : Fin (a - 1) => ⟨j.val, by omega⟩) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hbits := linearIndependent_bin_sum hf_li (eBits ⟨idx₁.val, h1⟩) (eBits ⟨idx₂.val, h2⟩) heq
      have hm : (⟨idx₁.val, h1⟩ : Fin h).val = (⟨idx₂.val, h2⟩ : Fin h).val := congrArg Fin.val (eBits.injective hbits)
      exact Fin.ext hm
    · exfalso; apply hf_br_notU
      have hsub : f_br = ⟨u_msg ⟨idx₁.val, h1⟩, by
          refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ -
        ⟨v_msg ⟨idx₂.val - h, by omega⟩, by
          refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ := by
        apply Subtype.ext; change f_br.val = u_msg _ - v_msg _
        rw [heq]; ring
      rw [hsub]; exact U_span.sub_mem (hu_mem_U _) (hv_mem_U _)
    · exfalso; apply hf_br_notU
      have hsub : f_br = ⟨u_msg ⟨idx₂.val, h2⟩, by
          refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ -
        ⟨v_msg ⟨idx₁.val - h, by omega⟩, by
          refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ := by
        apply Subtype.ext; change f_br.val = u_msg _ - v_msg _
        rw [← heq]; ring
      rw [hsub]; exact U_span.sub_mem (hu_mem_U _) (hv_mem_U _)
    · have hv_eq : v_msg ⟨idx₁.val - h, by omega⟩ = v_msg ⟨idx₂.val - h, by omega⟩ := add_left_cancel heq
      have hg_li : LinearIndependent F g :=
        hfg_li.comp (fun j : Fin (a - 1) => ⟨(a - 1) + j.val, by omega⟩)
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      have hbits := linearIndependent_bin_sum hg_li (eBits ⟨idx₁.val - h, by omega⟩) (eBits ⟨idx₂.val - h, by omega⟩) hv_eq
      have hm : (⟨idx₁.val - h, by omega⟩ : Fin h).val = (⟨idx₂.val - h, by omega⟩ : Fin h).val :=
        congrArg Fin.val (eBits.injective hbits)
      dsimp only at hm; exact Fin.ext (by omega)
  -- Remaining blocks R_blocks = univ \ (biUnion Grp) of size n'
  let U_blocks : Finset (Fin n) := Finset.univ.biUnion Grp
  have hU_card : U_blocks.card = 2 * (a - 1) * z₁ + h * z₂ := by
    rw [Finset.card_biUnion (fun i _ j _ hne => hGrp_disj i j hne)]
    simp only [hGrp_card]; exact hsizes_sum
  let R_blocks : Finset (Fin n) := Finset.univ \ U_blocks
  have hR_card : R_blocks.card = n' := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU_card]
    dsimp only [n']; rw [Nat.sub_add_eq]
  -- Round-robin fill on R_blocks with equal deficit (2 * n') / M for every message!
  let d_rem : ℕ := (2 * n') / M
  have hd_le : ∀ _ : Fin M, d_rem ≤ R_blocks.card := fun _ => by
    rw [hR_card]; dsimp only [d_rem]
    have h2M : 2 ≤ M := by
      dsimp only [M]; calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (2 * n') / M ≤ (M * n') / M := Nat.div_le_div_right (Nat.mul_le_mul_right n' h2M)
      _ = n' := Nat.mul_div_cancel_left n' hM_pos
  have hd_sum : ∑ _ : Fin M, d_rem ≤ 2 * R_blocks.card := by
    rw [hR_card]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, d_rem]
    exact Nat.mul_div_le (2 * n') M
  obtain ⟨S_rem, hS_rem_card, hS_rem_hits⟩ :=
    round_robin_fill (s := s) γ α 2 R_blocks msg (fun _ => d_rem) hd_le hd_sum
  -- On each C_grp m (size z₂), split into two disjoint subsets C1 m, C2 m of size z₂ / 2 each
  have hex_Csplit : ∀ m : Fin h, ∃ C1 C2 : Finset (Fin n),
      C1 ⊆ C_grp m ∧ C2 ⊆ C_grp m ∧ Disjoint C1 C2 ∧ C1.card = z₂ / 2 ∧ C2.card = z₂ / 2 := by
    intro m
    have hle1 : z₂ / 2 ≤ (C_grp m).card := by rw [hC_card m]; exact Nat.div_le_self z₂ 2
    obtain ⟨C1, hC1_sub, hC1_card⟩ := Finset.exists_subset_card_eq hle1
    have hle2 : z₂ / 2 ≤ (C_grp m \ C1).card := by
      rw [Finset.card_sdiff_of_subset hC1_sub, hC_card m, hC1_card]; omega
    obtain ⟨C2, hC2_sub, hC2_card⟩ := Finset.exists_subset_card_eq hle2
    exact ⟨C1, C2, hC1_sub, le_trans hC2_sub Finset.sdiff_subset,
      Disjoint.mono_right hC2_sub Finset.disjoint_sdiff, hC1_card, hC2_card⟩
  choose C1 C2 hC1_sub hC2_sub hC12_disj hC1_card hC2_card using hex_Csplit
  -- Define size-2 input lists Slist on all Fin n!
  let nextM (m : Fin h) : Fin h := ⟨(m.val + 1) % h, Nat.mod_lt _ hh_pos⟩
  let Slist : Fin n → Finset (Fin s → F) := fun i =>
    if hi : ∃ idx : Fin t, i ∈ Grp idx then
      let idx := Classical.choose hi
      if hA : idx.val < a - 1 then
        let j : Fin (a - 1) := ⟨idx.val, hA⟩
        {0, frsCodeword (s := s) γ α (f j) i}
      else if hB : idx.val < 2 * (a - 1) then
        let j : Fin (a - 1) := ⟨idx.val - (a - 1), by omega⟩
        {frsCodeword (s := s) γ α f_br.val i, frsCodeword (s := s) γ α (f_br.val + g j) i}
      else
        let m : Fin h := ⟨idx.val - 2 * (a - 1), by dsimp only [t] at idx; omega⟩
        if i ∈ C1 m then
          {frsCodeword (s := s) γ α (u_msg m) i, frsCodeword (s := s) γ α (u_msg (nextM m)) i}
        else if i ∈ C2 m then
          {frsCodeword (s := s) γ α (u_msg m) i, frsCodeword (s := s) γ α (f_br.val + v_msg (nextM m)) i}
        else
          {frsCodeword (s := s) γ α (u_msg m) i}
    else S_rem i
  have hSlist_card : ∀ i : Fin n, (Slist i).card ≤ 2 := fun i => by
    by_cases hi : ∃ idx : Fin t, i ∈ Grp idx
    · simp only [Slist, dif_pos hi]
      split_ifs <;> first
        | exact le_trans (Finset.card_insert_le _ _) (by simp)
        | exact by simp
    · simp only [Slist, dif_neg hi]
      apply hS_rem_card
      rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, fun h => hi (Finset.mem_biUnion.mp h |>.imp fun r hr => hr.2)⟩
  -- Helper: on A_grp j, u_msg m ∈ Slist i for every m : Fin h!
  have hu_on_A : ∀ (m : Fin h) (j : Fin (a - 1)) (i : Fin n), i ∈ A_grp j →
      frsCodeword (s := s) γ α (u_msg m) i ∈ Slist i := by
    intro m j i hi
    have hex : ∃ idx : Fin t, i ∈ Grp idx := ⟨⟨j.val, by dsimp only [t]; omega⟩, hi⟩
    have hch : Classical.choose hex = ⟨j.val, by dsimp only [t]; omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hi
    simp only [Slist, dif_pos hex, hch, j.isLt, ↓reduceDIte]
    have hcw : frsCodeword (s := s) γ α (u_msg m) i =
        if eBits m j then frsCodeword (s := s) γ α (f j) i else 0 := by
      funext t_s
      simp only [frsCodeword, u_msg, polynomial_eval_finset_sum]
      rw [Finset.sum_eq_single j]
      · split_ifs <;> simp [frsCodeword]
      · intro j' _ hne
        split_ifs
        · exact hfg_van ⟨j'.val, by omega⟩ i (by
            dsimp only [Van]; rw [dif_pos j'.isLt]
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, hi⟩) t_s
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcw]; split_ifs <;> simp
  -- Helper: on B_grp j, f_br + v_msg m ∈ Slist i for every m : Fin h!
  have hv_on_B : ∀ (m : Fin h) (j : Fin (a - 1)) (i : Fin n), i ∈ B_grp j →
      frsCodeword (s := s) γ α (f_br.val + v_msg m) i ∈ Slist i := by
    intro m j i hi
    have hex : ∃ idx : Fin t, i ∈ Grp idx := ⟨⟨(a - 1) + j.val, by dsimp only [t]; omega⟩, hi⟩
    have hch : Classical.choose hex = ⟨(a - 1) + j.val, by dsimp only [t]; omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hi
    have hnotA : ¬ ((a - 1) + j.val < a - 1) := by omega
    have hisB : (a - 1) + j.val < 2 * (a - 1) := by omega
    simp only [Slist, dif_pos hex, hch, hnotA, hisB, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hcw : frsCodeword (s := s) γ α (f_br.val + v_msg m) i =
        if eBits m j then frsCodeword (s := s) γ α (f_br.val + g j) i
        else frsCodeword (s := s) γ α f_br.val i := by
      funext t_s
      simp only [frsCodeword, Polynomial.eval_add, v_msg, polynomial_eval_finset_sum]
      rw [Finset.sum_eq_single j]
      · split_ifs <;> simp [frsCodeword]
      · intro j' _ hne
        split_ifs
        · exact hfg_van ⟨(a - 1) + j'.val, by omega⟩ i (by
            dsimp only [Van]; rw [dif_neg (by omega)]
            simp only [Nat.add_sub_cancel_left]
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, hi⟩) t_s
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcw]; split_ifs <;> simp
  -- Helper: on C_grp m, f_br + v_msg m has the SAME codeword as u_msg m!
  have hbridge_eq : ∀ (m : Fin h) (i : Fin n), i ∈ C_grp m →
      frsCodeword (s := s) γ α (f_br.val + v_msg m) i = frsCodeword (s := s) γ α (u_msg m) i := by
    intro m i hi
    funext t_s
    have hi_all : i ∈ C_all := Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hi⟩
    have hev := hf_br_eval i hi_all t_s
    have hex : ∃ m' : Fin h, i ∈ C_grp m' := ⟨m, hi⟩
    have hch : Classical.choose hex = m := by
      by_contra hne
      exact Finset.disjoint_left.mp (hGrp_disj _ _ (by intro hEq; exact hne (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega))))
        (Classical.choose_spec hex) hi
    simp only [target, dif_pos hex, hch, Polynomial.eval_sub] at hev
    simp only [frsCodeword, Polynomial.eval_add, hev]; ring
  -- Helper: on C_grp m, u_msg m ∈ Slist i; on C1 (prev m), u_msg m ∈ Slist i; on C2 (prev m), f_br + v_msg m ∈ Slist i!
  have hC_self : ∀ (m : Fin h) (i : Fin n), i ∈ C_grp m →
      frsCodeword (s := s) γ α (u_msg m) i ∈ Slist i := by
    intro m i hi
    have hex : ∃ idx : Fin t, i ∈ Grp idx := ⟨⟨2 * (a - 1) + m.val, by dsimp only [t]; omega⟩, hi⟩
    have hch : Classical.choose hex = ⟨2 * (a - 1) + m.val, by dsimp only [t]; omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hi
    have h1 : ¬ (2 * (a - 1) + m.val < a - 1) := by omega
    have h2 : ¬ (2 * (a - 1) + m.val < 2 * (a - 1)) := by omega
    simp only [Slist, dif_pos hex, hch, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    split_ifs <;> simp
  let prevM (m : Fin h) : Fin h := ⟨(m.val + h - 1) % h, Nat.mod_lt _ hh_pos⟩
  have hnext_prev : ∀ m : Fin h, nextM (prevM m) = m := fun m => by
    apply Fin.ext; dsimp only [nextM, prevM]
    have h1 : (m.val + h - 1) % h + 1 ≡ (m.val + h - 1) + 1 [MOD h] :=
      Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
    have h2 : (m.val + h - 1) + 1 = m.val + h := by omega
    rw [Nat.ModEq] at h1; rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt] at h1
    exact h1
  have hprev_ne : ∀ m : Fin h, prevM m ≠ m := fun m hEq => by
    have h1 := congrArg Fin.val hEq
    dsimp only [prevM] at h1
    have hh2 : 2 ≤ h := by
      dsimp only [h]; calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_cases hm0 : m.val = 0
    · rw [hm0, zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · have : m.val + h - 1 = h + (m.val - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hC1_prev : ∀ (m : Fin h) (i : Fin n), i ∈ C1 (prevM m) →
      frsCodeword (s := s) γ α (u_msg m) i ∈ Slist i := by
    intro m i hi
    have hiC : i ∈ C_grp (prevM m) := hC1_sub _ hi
    have hex : ∃ idx : Fin t, i ∈ Grp idx := ⟨⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩, hiC⟩
    have hch : Classical.choose hex = ⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hiC
    have h1 : ¬ (2 * (a - 1) + (prevM m).val < a - 1) := by omega
    have h2 : ¬ (2 * (a - 1) + (prevM m).val < 2 * (a - 1)) := by omega
    simp only [Slist, dif_pos hex, hch, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, hi, ↓reduceIte,
      hnext_prev]
    simp
  have hC2_prev : ∀ (m : Fin h) (i : Fin n), i ∈ C2 (prevM m) →
      frsCodeword (s := s) γ α (f_br.val + v_msg m) i ∈ Slist i := by
    intro m i hi
    have hiC : i ∈ C_grp (prevM m) := hC2_sub _ hi
    have hnotC1 : i ∉ C1 (prevM m) := Finset.disjoint_right.mp (hC12_disj _) hi
    have hex : ∃ idx : Fin t, i ∈ Grp idx := ⟨⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩, hiC⟩
    have hch : Classical.choose hex = ⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hiC
    have h1 : ¬ (2 * (a - 1) + (prevM m).val < a - 1) := by omega
    have h2 : ¬ (2 * (a - 1) + (prevM m).val < 2 * (a - 1)) := by omega
    simp only [Slist, dif_pos hex, hch, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, hnotC1, hi,
      ↓reduceIte, hnext_prev]
    simp
  -- Count hits for every message in Mset = Finset.univ.image msg!
  let Mset : Finset (Polynomial F) := Finset.univ.image msg
  have hMset_card : Mset.card = M := by
    rw [Finset.card_image_of_injective _ hmsg_inj, Finset.card_univ, Fintype.card_fin]
  have hMset_hits : ∀ f_p ∈ Mset, H ≤ frsHitCount (frsCodeword (s := s) γ α f_p) Slist := by
    intro f_p hf_p
    rcases Finset.mem_image.mp hf_p with ⟨idx, _, rfl⟩
    let hitSet := Finset.univ.filter fun i : Fin n => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i
    have hR_sub : (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ S_rem i) ⊆
        R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiR, hmem⟩
      have hnotU : ¬ ∃ r : Fin t, i ∈ Grp r := fun ⟨r, hr⟩ =>
        (Finset.mem_sdiff.mp hiR).2 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩)
      exact Finset.mem_filter.mpr ⟨hiR, by simpa [Slist, dif_neg hnotU] using hmem⟩
    have hR_ge : d_rem ≤ (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i).card :=
      le_trans (hS_rem_hits idx) (Finset.card_le_card hR_sub)
    by_cases hm : idx.val < h
    · let m : Fin h := ⟨idx.val, hm⟩
      have hmsg_eq : msg idx = u_msg m := dif_pos hm
      let S1 := (Finset.univ : Finset (Fin (a - 1))).biUnion A_grp
      let S2 := C_grp m
      let S3 := C1 (prevM m)
      let S4 := R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i
      have hS1_card : S1.card = (a - 1) * z₁ := by
        rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hGrp_disj _ _ (by intro hEq; exact hne (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega))))]
        rw [Finset.sum_congr rfl fun j _ => hA_card j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hS2_card : S2.card = z₂ := hC_card m
      have hS3_card : S3.card = z₂ / 2 := hC1_card (prevM m)
      have hS4_ge : d_rem ≤ S4.card := hR_ge
      have hS1_sub : S1 ⊆ hitSet := fun i hi => by
        rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hu_on_A m j i hj⟩
      have hS2_sub : S2 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hC_self m i hi⟩
      have hS3_sub : S3 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hC1_prev m i hi⟩
      have hS4_sub : S4 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
        rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hGrp_disj ⟨j.val, by dsimp only [t]; omega⟩ ⟨2 * (a - 1) + m.val, by dsimp only [t]; omega⟩
          (by intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega)) hj hi2
      have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun i hi12 hi3 => by
        have hiC := hC1_sub _ hi3
        rcases Finset.mem_union.mp hi12 with hi1 | hi2
        · rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
          exact Finset.disjoint_left.mp (hGrp_disj ⟨j.val, by dsimp only [t]; omega⟩ ⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩
            (by intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega)) hj hiC
        · exact Finset.disjoint_left.mp (hGrp_disj ⟨2 * (a - 1) + m.val, by dsimp only [t]; omega⟩ ⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩
            (by intro hEq; exact (hprev_ne m).symm (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)))) hi2 hiC
      have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun i hi123 hi4 => by
        have hnotU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi4).1).2
        rcases Finset.mem_union.mp hi123 with hi12 | hi3
        · rcases Finset.mem_union.mp hi12 with hi1 | hi2
          · rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
            exact hnotU (Finset.mem_biUnion.mpr ⟨⟨j.val, by dsimp only [t]; omega⟩, Finset.mem_univ _, hj⟩)
          · exact hnotU (Finset.mem_biUnion.mpr ⟨⟨2 * (a - 1) + m.val, by dsimp only [t]; omega⟩, Finset.mem_univ _, hi2⟩)
        · exact hnotU (Finset.mem_biUnion.mpr ⟨⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩, Finset.mem_univ _, hC1_sub _ hi3⟩)
      have hcard := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub) hS4_sub)
      rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
        Finset.card_union_of_disjoint hd12, hS1_card, hS2_card, hS3_card] at hcard
      change H ≤ hitSet.card; dsimp only [H, d_rem] at hR_ge ⊢; omega
    · let m : Fin h := ⟨idx.val - h, by omega⟩
      have hmsg_eq : msg idx = f_br.val + v_msg m := dif_neg hm
      let S1 := (Finset.univ : Finset (Fin (a - 1))).biUnion B_grp
      let S2 := C_grp m
      let S3 := C2 (prevM m)
      let S4 := R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i
      have hS1_card : S1.card = (a - 1) * z₁ := by
        rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hGrp_disj _ _ (by intro hEq; exact hne (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega))))]
        rw [Finset.sum_congr rfl fun j _ => hB_card j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hS2_card : S2.card = z₂ := hC_card m
      have hS3_card : S3.card = z₂ / 2 := hC2_card (prevM m)
      have hS4_ge : d_rem ≤ S4.card := hR_ge
      have hS1_sub : S1 ⊆ hitSet := fun i hi => by
        rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hv_on_B m j i hj⟩
      have hS2_sub : S2 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq, hbridge_eq m i hi]; exact hC_self m i hi⟩
      have hS3_sub : S3 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hC2_prev m i hi⟩
      have hS4_sub : S4 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
        rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hGrp_disj ⟨(a - 1) + j.val, by dsimp only [t]; omega⟩ ⟨2 * (a - 1) + m.val, by dsimp only [t]; omega⟩
          (by intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega)) hj hi2
      have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun i hi12 hi3 => by
        have hiC := hC2_sub _ hi3
        rcases Finset.mem_union.mp hi12 with hi1 | hi2
        · rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
          exact Finset.disjoint_left.mp (hGrp_disj ⟨(a - 1) + j.val, by dsimp only [t]; omega⟩ ⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩
            (by intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega)) hj hiC
        · exact Finset.disjoint_left.mp (hGrp_disj ⟨2 * (a - 1) + m.val, by dsimp only [t]; omega⟩ ⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩
            (by intro hEq; exact (hprev_ne m).symm (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)))) hi2 hiC
      have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun i hi123 hi4 => by
        have hnotU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi4).1).2
        rcases Finset.mem_union.mp hi123 with hi12 | hi3
        · rcases Finset.mem_union.mp hi12 with hi1 | hi2
          · rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
            exact hnotU (Finset.mem_biUnion.mpr ⟨⟨(a - 1) + j.val, by dsimp only [t]; omega⟩, Finset.mem_univ _, hj⟩)
          · exact hnotU (Finset.mem_biUnion.mpr ⟨⟨2 * (a - 1) + m.val, by dsimp only [t]; omega⟩, Finset.mem_univ _, hi2⟩)
        · exact hnotU (Finset.mem_biUnion.mpr ⟨⟨2 * (a - 1) + (prevM m).val, by dsimp only [t]; omega⟩, Finset.mem_univ _, hC2_sub _ hi3⟩)
      have hcard := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub) hS4_sub)
      rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
        Finset.card_union_of_disjoint hd12, hS1_card, hS2_card, hS3_card] at hcard
      change H ≤ hitSet.card; dsimp only [H, d_rem] at hR_ge ⊢; omega
  exact not_isFRSListRecoverable_of_hits hM_pos Slist hSlist_card Mset hMset_card
    (fun f_p hf_p => by rcases Finset.mem_image.mp hf_p with ⟨idx, _, rfl⟩; exact hmsg_deg idx)
    hMset_hits hHn (le_of_eq (div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hV.hn))).symm)

set_option maxHeartbeats 600000 in
/-- **Theorem 6 (`thm:converses-2a`), Part 3a (Piecewise Upper Bound eq. (19) for General `(2, a)`, `a ≥ 4`)**. -/
theorem theorem_converses_2a_general_bound (a : ℕ) (ha : 4 ≤ a) (R : ℝ)
    (hR0 : 0 < R) (hR_lt : R < ((a : ℝ) - 1) / (a : ℝ)) :
    (R ≤ bridgeR1 a → rhoStar R 2 a ≤ 1 - (2 + bridgeGa a * R) / (2 ^ a : ℝ)) ∧
    (bridgeR1 a ≤ R → R ≤ bridgeR2 a →
      rhoStar R 2 a ≤ 1 - 3 / (2 ^ a : ℝ) - (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (1 - 6 / (2 ^ a : ℝ)) * R) ∧
    (bridgeR2 a ≤ R → rhoStar R 2 a ≤ 1 / 2) := by
  have ha_r : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha2_pos : (0 : ℝ) < (a : ℝ) - 2 := by linarith
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by linarith
  have h3a4_pos : (0 : ℝ) < 3 * (a : ℝ) - 4 := by linarith
  have hR_lt1 : R < 1 := by
    have : ((a : ℝ) - 1) / (a : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h2a_ge16 : (16 : ℝ) ≤ (2 ^ a : ℝ) := by
    have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    norm_num at this; exact_mod_cast this
  have h2a_pos : (0 : ℝ) < (2 ^ a : ℝ) := by linarith
  let h := 2 ^ (a - 1)
  let M := 2 ^ a
  have hM_eq : (M : ℝ) = (2 ^ a : ℝ) := by dsimp only [M]; push_cast; rfl
  have hh_eq : (h : ℝ) = (2 ^ a : ℝ) / 2 := by
    have : 2 * h = M := by dsimp only [M, h]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have : 2 * (h : ℝ) = (2 ^ a : ℝ) := by rw [← hM_eq]; exact_mod_cast this
    linarith
  -- Helper: lower bound on H / n from symmetric_bridge_2a_finite!
  have hrho_of_Hlb : ∀ (U : ℝ), 0 ≤ U →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        ∀ z : ℕ, R * (n : ℝ) - 3 < (z : ℝ) → (z : ℝ) ≤ R * (n : ℝ) →
        let z₁ := min (z / (a - 2)) (n / (2 * (a - 1)))
        let c_bud := min z (n - 2 * (a - 1) * z₁)
        let z₂ := c_bud / h
        let n' := n - 2 * (a - 1) * z₁ - h * z₂
        let H := (a - 1) * z₁ + z₂ + z₂ / 2 + (2 * n') / M
        (1 - U) * (n : ℝ) - C ≤ (H : ℝ)) →
      rhoStar R 2 a ≤ U := by
    intro U hU0 hHlb
    apply rhoStar_le_of_asymptotic_not_LR hR0 hR_lt1 hU0 (by omega : 1 ≤ 2 * a - 1)
    intro s hs ε hε
    obtain ⟨C, hC_pos, hC⟩ := hHlb ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (5 / R)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C / ε)
    refine ⟨max (max N₁ N₂) 10, fun n hn F _ _ _ γ α hV => ?_⟩
    let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
    let z := k / s - 1
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hRn5 : 5 < R * (n : ℝ) := by
      have h1 : (5 : ℝ) / R < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast (by omega : N₁ ≤ n))
      have := (div_lt_iff₀ hR0).mp h1; linarith
    obtain ⟨hks1, hz_ge, hz_le⟩ := z_bounds_of_floor R hR0 s n (by omega) hRn5
    let z₁ := min (z / (a - 2)) (n / (2 * (a - 1)))
    let c_bud := min z (n - 2 * (a - 1) * z₁)
    let z₂ := c_bud / h
    let n' := n - 2 * (a - 1) * z₁ - h * z₂
    let H := (a - 1) * z₁ + z₂ + z₂ / 2 + (2 * n') / M
    have hHn : H ≤ n := by
      have hz1_le : 2 * (a - 1) * z₁ ≤ n :=
        le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) (Nat.mul_div_le n (2 * (a - 1)))
      have hz2_le : h * z₂ ≤ n - 2 * (a - 1) * z₁ :=
        le_trans (Nat.mul_div_le c_bud h) (min_le_right _ _)
      have hh8 : 8 ≤ h := by
        dsimp only [h]; calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hM16 : 16 ≤ M := by
        dsimp only [M]; calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      have h1 : z₂ + z₂ / 2 ≤ h * z₂ := by
        have : 2 * z₂ ≤ h * z₂ := Nat.mul_le_mul_right z₂ (by omega)
        omega
      have h2 : (2 * n') / M ≤ n' := by
        calc (2 * n') / M ≤ (M * n') / M := Nat.div_le_div_right (Nat.mul_le_mul_right n' (by omega))
          _ = n' := Nat.mul_div_cancel_left n' (by omega)
      have h3 : (a - 1) * z₁ ≤ 2 * (a - 1) * z₁ := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
      dsimp only [H, n'] at h1 h2 h3 ⊢; omega
    have hnot := symmetric_bridge_2a_finite a ha hs F γ α hV hks1 hHn
    intro hLR; apply hnot
    have hH_ge := hC n (by omega) z hz_ge hz_le
    have hle : ((n - H : ℕ) : ℝ) / (n : ℝ) ≤ U + ε := by
      rw [div_le_iff₀ hn_r, Nat.cast_sub hHn]
      have hC_lt : C < ε * (n : ℝ) := by
        have h1 : C / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast (by omega : N₂ ≤ n))
        have := (div_lt_iff₀ hε).mp h1; linarith
      linarith
    intro Slist hSlist Mset hMdeg hMmiss
    exact hLR Slist hSlist Mset hMdeg fun f hf =>
      le_trans (hMmiss f hf) (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))
  -- Three regimes!
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: 0 < R ≤ R₁(a)
    intro hR1
    have hU0 : 0 ≤ 1 - (2 + bridgeGa a * R) / (2 ^ a : ℝ) := by
      have hGa_pos : 0 < bridgeGa a := by unfold bridgeGa; nlinarith [div_pos ha1_pos ha2_pos]
      have h1 : bridgeGa a * R ≤ bridgeGa a * bridgeR1 a := mul_le_mul_of_nonneg_left hR1 (le_of_lt hGa_pos)
      have h2 : bridgeGa a * bridgeR1 a = (((a : ℝ) - 1) * ((2 ^ a : ℝ) - 4) + ((a : ℝ) - 2)) / (3 * (a : ℝ) - 4) := by
        unfold bridgeGa bridgeR1; field_simp
      have h3 : 2 + bridgeGa a * bridgeR1 a ≤ (2 ^ a : ℝ) := by
        rw [h2]
        have h4 : 2 * (3 * (a : ℝ) - 4) + (((a : ℝ) - 1) * ((2 ^ a : ℝ) - 4) + ((a : ℝ) - 2)) ≤
            (2 ^ a : ℝ) * (3 * (a : ℝ) - 4) := by nlinarith
        have := (div_le_iff₀ h3a4_pos).mpr (by linarith : (((a : ℝ) - 1) * ((2 ^ a : ℝ) - 4) + ((a : ℝ) - 2)) ≤ ((2 ^ a : ℝ) - 2) * (3 * (a : ℝ) - 4))
        linarith
      have : (2 + bridgeGa a * R) / (2 ^ a : ℝ) ≤ 1 := (div_le_one h2a_pos).mpr (by linarith)
      linarith
    apply hrho_of_Hlb _ hU0
    intro ε _
    refine ⟨10 * (a : ℝ) + 10, by positivity, fun n hn z hz_ge hz_le => ?_⟩
    intro z₁ c_bud z₂ n' H
    -- Show z₁ ≥ R/(a-2) n - 4, z₂ ≥ R/h n - 4, n' ≥ (1 - (3a-4)/(a-2) R) n
    have hR_le_R2 : R ≤ bridgeR2 a := le_trans hR1 (by
      unfold bridgeR1 bridgeR2
      rw [div_le_div_iff₀ h3a4_pos (by linarith)]; nlinarith)
    have hz1_ge : R / ((a : ℝ) - 2) * (n : ℝ) - 4 ≤ (z₁ : ℝ) := by
      have h1 : (z : ℝ) / ((a : ℝ) - 2) - 1 ≤ ((z / (a - 2) : ℕ) : ℝ) := by
        have hlt : z < (a - 2) * (z / (a - 2) + 1) := by
          have := Nat.lt_div_mul_add (a := z) (b := a - 2) (by omega); nlinarith
        have hcast : (z : ℝ) < (((z / (a - 2) : ℕ) : ℝ) + 1) * ((a : ℝ) - 2) := by
          have : (z : ℝ) < ((a - 2 : ℕ) : ℝ) * (((z / (a - 2) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
          rw [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_ofNat] at this; linarith
        have := (div_lt_iff₀ ha2_pos).mpr hcast
        linarith
      have h2 : (n : ℝ) / (2 * ((a : ℝ) - 1)) - 1 ≤ ((n / (2 * (a - 1)) : ℕ) : ℝ) := by
        have hlt : n < 2 * (a - 1) * (n / (2 * (a - 1)) + 1) := by
          have := Nat.lt_div_mul_add (a := n) (b := 2 * (a - 1)) (by omega); nlinarith
        have hcast : (n : ℝ) < (((n / (2 * (a - 1)) : ℕ) : ℝ) + 1) * (2 * ((a : ℝ) - 1)) := by
          have : (n : ℝ) < ((2 * (a - 1) : ℕ) : ℝ) * (((n / (2 * (a - 1)) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at this
          linarith
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * ((a : ℝ) - 1))).mpr hcast
        linarith
      have h3 : R / ((a : ℝ) - 2) * (n : ℝ) ≤ (n : ℝ) / (2 * ((a : ℝ) - 1)) := by
        unfold bridgeR2 at hR_le_R2
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((a : ℝ) - 1))).mp hR_le_R2
        have h4 : R / ((a : ℝ) - 2) ≤ 1 / (2 * ((a : ℝ) - 1)) := by
          rw [div_le_div_iff₀ ha2_pos (by linarith)]; linarith
        nlinarith [show (n : ℝ) / (2 * ((a : ℝ) - 1)) = 1 / (2 * ((a : ℝ) - 1)) * (n : ℝ) by ring]
      have h4 : R / ((a : ℝ) - 2) * (n : ℝ) - 4 ≤ (z : ℝ) / ((a : ℝ) - 2) - 1 := by
        have hsub : (R * (n : ℝ) - 3) / ((a : ℝ) - 2) < (z : ℝ) / ((a : ℝ) - 2) :=
          div_lt_div_of_pos_right hz_ge ha2_pos
        have h3a : 3 / ((a : ℝ) - 2) ≤ 3 := by rw [div_le_iff₀ ha2_pos]; linarith
        have heq : (R * (n : ℝ) - 3) / ((a : ℝ) - 2) = R / ((a : ℝ) - 2) * (n : ℝ) - 3 / ((a : ℝ) - 2) := by ring
        linarith
      dsimp only [z₁]; rw [Nat.cast_min]; exact le_min (by linarith) (by linarith)
    have hz1_le : (z₁ : ℝ) ≤ R / ((a : ℝ) - 2) * (n : ℝ) := by
      have h1 : (a - 2) * z₁ ≤ z := le_trans (Nat.mul_le_mul_left _ (min_le_left _ _)) (Nat.mul_div_le z (a - 2))
      have h2 : ((a : ℝ) - 2) * (z₁ : ℝ) ≤ (z : ℝ) := by
        have : ((a - 2 : ℕ) : ℝ) * (z₁ : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_ofNat] at this
      have := (le_div_iff₀ ha2_pos).mpr (by linarith : (z₁ : ℝ) * ((a : ℝ) - 2) ≤ R * (n : ℝ))
      linarith [show R * (n : ℝ) / ((a : ℝ) - 2) = R / ((a : ℝ) - 2) * (n : ℝ) by ring]
    -- Show c_bud = z (up to O(1)): n - 2*(a-1)*z₁ ≥ R*n ≥ z!
    have hc_ge : R * (n : ℝ) - 3 ≤ (c_bud : ℝ) := by
      have h1 : 2 * ((a : ℝ) - 1) * (z₁ : ℝ) ≤ (n : ℝ) - R * (n : ℝ) := by
        unfold bridgeR1 at hR1
        have hRmul : R * (3 * (a : ℝ) - 4) ≤ (a : ℝ) - 2 := (le_div_iff₀ h3a4_pos).mp hR1
        have h2 : 2 * ((a : ℝ) - 1) * (R / ((a : ℝ) - 2) * (n : ℝ)) + R * (n : ℝ) =
            (R * (3 * (a : ℝ) - 4) / ((a : ℝ) - 2)) * (n : ℝ) := by field_simp; ring
        have h3 : R * (3 * (a : ℝ) - 4) / ((a : ℝ) - 2) ≤ 1 := (div_le_one ha2_pos).mpr hRmul
        nlinarith
      have hle_n : 2 * (a - 1) * z₁ ≤ n :=
        le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) (Nat.mul_div_le n (2 * (a - 1)))
      have hsub_cast : ((n - 2 * (a - 1) * z₁ : ℕ) : ℝ) = (n : ℝ) - 2 * ((a : ℝ) - 1) * (z₁ : ℝ) := by
        rw [Nat.cast_sub hle_n, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      dsimp only [c_bud]; rw [Nat.cast_min, hsub_cast]
      exact le_min (le_of_lt hz_ge) (by linarith)
    have hc_le : (c_bud : ℝ) ≤ R * (n : ℝ) := by
      dsimp only [c_bud]; exact le_trans (by exact_mod_cast min_le_left _ _) hz_le
    -- z₂ = c_bud / h satisfies R*n/h - 2 ≤ z₂ ≤ R*n/h
    have hz2_ge : (c_bud : ℝ) / (h : ℝ) - 1 ≤ (z₂ : ℝ) := by
      have hlt : c_bud < h * (z₂ + 1) := by
        dsimp only [z₂]
        have := Nat.lt_div_mul_add (a := c_bud) (b := h) (Nat.pow_pos (by norm_num))
        linarith [mul_comm h (c_bud / h + 1)]
      have hcast : (c_bud : ℝ) < ((z₂ : ℝ) + 1) * (h : ℝ) := by
        have : (c_bud : ℝ) < (h : ℝ) * ((z₂ : ℝ) + 1) := by exact_mod_cast hlt
        linarith
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (h : ℝ))).mpr hcast
      linarith
    have hz2_le : (h : ℝ) * (z₂ : ℝ) ≤ R * (n : ℝ) := by
      have h1 : h * z₂ ≤ c_bud := Nat.mul_div_le c_bud h
      have h2 : (h : ℝ) * (z₂ : ℝ) ≤ (c_bud : ℝ) := by exact_mod_cast h1
      linarith
    -- Put H = (a-1)*z₁ + z₂ + z₂/2 + (2*n')/M together!
    have hH_cast : ((a : ℝ) - 1) * (z₁ : ℝ) + (3 / 2 : ℝ) * (z₂ : ℝ) - 1 +
        (2 * ((n : ℝ) - 2 * ((a : ℝ) - 1) * (z₁ : ℝ) - (h : ℝ) * (z₂ : ℝ))) / (2 ^ a : ℝ) - 1 ≤ (H : ℝ) := by
      have hle_n : 2 * (a - 1) * z₁ ≤ n :=
        le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) (Nat.mul_div_le n (2 * (a - 1)))
      have hle_n2 : h * z₂ ≤ n - 2 * (a - 1) * z₁ :=
        le_trans (Nat.mul_div_le c_bud h) (min_le_right _ _)
      have hn'_cast : (n' : ℝ) = (n : ℝ) - 2 * ((a : ℝ) - 1) * (z₁ : ℝ) - (h : ℝ) * (z₂ : ℝ) := by
        dsimp only [n']
        rw [Nat.cast_sub hle_n2, Nat.cast_sub hle_n, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      have hz2_div : (z₂ : ℝ) / 2 - 1 ≤ ((z₂ / 2 : ℕ) : ℝ) := by
        have h1 : z₂ < 2 * (z₂ / 2 + 1) := by omega
        have h2 : (z₂ : ℝ) < 2 * (((z₂ / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        linarith
      have h2n'_div : (2 * (n' : ℝ)) / (2 ^ a : ℝ) - 1 ≤ (((2 * n') / M : ℕ) : ℝ) := by
        have h1 : 2 * n' < M * ((2 * n') / M + 1) := by
          have := Nat.lt_div_mul_add (a := 2 * n') (b := M) (Nat.pow_pos (by norm_num)); nlinarith
        have h2 : 2 * (n' : ℝ) < ((((2 * n') / M : ℕ) : ℝ) + 1) * (2 ^ a : ℝ) := by
          have : 2 * (n' : ℝ) < (2 ^ a : ℝ) * ((((2 * n') / M : ℕ) : ℝ) + 1) := by
            rw [← hM_eq]; exact_mod_cast h1
          linarith
        have := (div_lt_iff₀ h2a_pos).mpr h2
        linarith
      have hH_eq : (H : ℝ) = ((a : ℝ) - 1) * (z₁ : ℝ) + (z₂ : ℝ) + ((z₂ / 2 : ℕ) : ℝ) + (((2 * n') / M : ℕ) : ℝ) := by
        dsimp only [H]; push_cast [Nat.cast_sub (by omega : 1 ≤ a)]; ring
      rw [hH_eq, ← hn'_cast]; linarith
    -- Rewrite LHS of hH_cast as linear combination of n, z₁, z₂ with positive coefficients!
    have hlin : ((a : ℝ) - 1) * (z₁ : ℝ) + (3 / 2 : ℝ) * (z₂ : ℝ) +
        (2 * ((n : ℝ) - 2 * ((a : ℝ) - 1) * (z₁ : ℝ) - (h : ℝ) * (z₂ : ℝ))) / (2 ^ a : ℝ) =
        2 / (2 ^ a : ℝ) * (n : ℝ) +
        ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * (z₁ : ℝ) +
        (1 / 2 : ℝ) * (z₂ : ℝ) := by
      rw [hh_eq]; field_simp; ring
    have hcoeff1 : 0 ≤ ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) := by
      have : 4 / (2 ^ a : ℝ) ≤ 1 := (div_le_one h2a_pos).mpr (by linarith)
      nlinarith
    have hstep1 := mul_le_mul_of_nonneg_left hz1_ge hcoeff1
    have hz2_lb : 2 * R * (n : ℝ) / (2 ^ a : ℝ) - 2 ≤ (z₂ : ℝ) := by
      have h1 : (R * (n : ℝ) - 3) / (h : ℝ) ≤ (c_bud : ℝ) / (h : ℝ) :=
        div_le_div_of_nonneg_right hc_ge (by positivity)
      have hh8 : (8 : ℝ) ≤ (h : ℝ) := by rw [hh_eq]; linarith
      have h3h : 3 / (h : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hrew : (R * (n : ℝ) - 3) / (h : ℝ) = 2 * R * (n : ℝ) / (2 ^ a : ℝ) - 3 / (h : ℝ) := by
        rw [hh_eq]; field_simp
      linarith
    have htarget_eq : (1 - (1 - (2 + bridgeGa a * R) / (2 ^ a : ℝ))) * (n : ℝ) =
        2 / (2 ^ a : ℝ) * (n : ℝ) +
        ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * (R / ((a : ℝ) - 2) * (n : ℝ)) +
        (1 / 2 : ℝ) * (2 * R * (n : ℝ) / (2 ^ a : ℝ)) := by
      unfold bridgeGa; field_simp; ring
    have hstep1' : ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * (R / ((a : ℝ) - 2) * (n : ℝ)) -
        ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * 4 ≤ ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * (z₁ : ℝ) := by
      linarith [show ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * (R / ((a : ℝ) - 2) * (n : ℝ) - 4) =
        ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * (R / ((a : ℝ) - 2) * (n : ℝ)) -
        ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * 4 by ring]
    have hconst : ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * 4 + 3 ≤ 10 * (a : ℝ) + 10 := by
      have : 0 ≤ 4 / (2 ^ a : ℝ) := by positivity
      nlinarith
    have hH_cast' : 2 / (2 ^ a : ℝ) * (n : ℝ) +
        ((a : ℝ) - 1) * (1 - 4 / (2 ^ a : ℝ)) * (z₁ : ℝ) + (1 / 2 : ℝ) * (z₂ : ℝ) - 2 ≤ (H : ℝ) := by
      linarith [hH_cast, hlin]
    have h32 : (1 / 2 : ℝ) * (2 * R * (n : ℝ) / (2 ^ a : ℝ)) - 1 ≤ (1 / 2 : ℝ) * (z₂ : ℝ) := by
      linarith [hz2_lb]
    linarith [hH_cast', hstep1', h32, htarget_eq, hconst]
  · -- Regime 2: R₁(a) ≤ R ≤ R₂(a)
    intro hR1 hR2
    have hU0 : 0 ≤ 1 - 3 / (2 ^ a : ℝ) - (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (1 - 6 / (2 ^ a : ℝ)) * R := by
      have h6 : 0 ≤ 1 - 6 / (2 ^ a : ℝ) := by
        have : 6 / (2 ^ a : ℝ) ≤ 1 := (div_le_one h2a_pos).mpr (by linarith); linarith
      have h1 : (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (1 - 6 / (2 ^ a : ℝ)) * R ≤
          (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (1 - 6 / (2 ^ a : ℝ)) * bridgeR2 a :=
        mul_le_mul_of_nonneg_left hR2 (by positivity)
      have h2 : (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (1 - 6 / (2 ^ a : ℝ)) * bridgeR2 a =
          1 / 2 - 3 / (2 ^ a : ℝ) := by unfold bridgeR2; field_simp; ring
      linarith
    apply hrho_of_Hlb _ hU0
    intro ε _
    refine ⟨10 * (a : ℝ) + 20, by positivity, fun n hn z hz_ge hz_le => ?_⟩
    intro z₁ c_bud z₂ n' H
    have hz1_ge : R / ((a : ℝ) - 2) * (n : ℝ) - 4 ≤ (z₁ : ℝ) := by
      have h1 : (z : ℝ) / ((a : ℝ) - 2) - 1 ≤ ((z / (a - 2) : ℕ) : ℝ) := by
        have hlt : z < (a - 2) * (z / (a - 2) + 1) := by
          have := Nat.lt_div_mul_add (a := z) (b := a - 2) (by omega); nlinarith
        have hcast : (z : ℝ) < (((z / (a - 2) : ℕ) : ℝ) + 1) * ((a : ℝ) - 2) := by
          have : (z : ℝ) < ((a - 2 : ℕ) : ℝ) * (((z / (a - 2) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
          rw [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_ofNat] at this; linarith
        have := (div_lt_iff₀ ha2_pos).mpr hcast
        linarith
      have h2 : (n : ℝ) / (2 * ((a : ℝ) - 1)) - 1 ≤ ((n / (2 * (a - 1)) : ℕ) : ℝ) := by
        have hlt : n < 2 * (a - 1) * (n / (2 * (a - 1)) + 1) := by
          have := Nat.lt_div_mul_add (a := n) (b := 2 * (a - 1)) (by omega); nlinarith
        have hcast : (n : ℝ) < (((n / (2 * (a - 1)) : ℕ) : ℝ) + 1) * (2 * ((a : ℝ) - 1)) := by
          have : (n : ℝ) < ((2 * (a - 1) : ℕ) : ℝ) * (((n / (2 * (a - 1)) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at this
          linarith
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * ((a : ℝ) - 1))).mpr hcast
        linarith
      have h3 : R / ((a : ℝ) - 2) * (n : ℝ) ≤ (n : ℝ) / (2 * ((a : ℝ) - 1)) := by
        unfold bridgeR2 at hR2
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((a : ℝ) - 1))).mp hR2
        have h4 : R / ((a : ℝ) - 2) ≤ 1 / (2 * ((a : ℝ) - 1)) := by
          rw [div_le_div_iff₀ ha2_pos (by linarith)]; linarith
        nlinarith [show (n : ℝ) / (2 * ((a : ℝ) - 1)) = 1 / (2 * ((a : ℝ) - 1)) * (n : ℝ) by ring]
      have h4 : R / ((a : ℝ) - 2) * (n : ℝ) - 4 ≤ (z : ℝ) / ((a : ℝ) - 2) - 1 := by
        have hsub : (R * (n : ℝ) - 3) / ((a : ℝ) - 2) < (z : ℝ) / ((a : ℝ) - 2) :=
          div_lt_div_of_pos_right hz_ge ha2_pos
        have h3a : 3 / ((a : ℝ) - 2) ≤ 3 := by rw [div_le_iff₀ ha2_pos]; linarith
        have heq : (R * (n : ℝ) - 3) / ((a : ℝ) - 2) = R / ((a : ℝ) - 2) * (n : ℝ) - 3 / ((a : ℝ) - 2) := by ring
        linarith
      dsimp only [z₁]; rw [Nat.cast_min]; exact le_min (by linarith) (by linarith)
    have hz1_le : (z₁ : ℝ) ≤ R / ((a : ℝ) - 2) * (n : ℝ) := by
      have h1 : (a - 2) * z₁ ≤ z := le_trans (Nat.mul_le_mul_left _ (min_le_left _ _)) (Nat.mul_div_le z (a - 2))
      have h2 : ((a : ℝ) - 2) * (z₁ : ℝ) ≤ (z : ℝ) := by
        have : ((a - 2 : ℕ) : ℝ) * (z₁ : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_ofNat] at this
      have := (le_div_iff₀ ha2_pos).mpr (by linarith : (z₁ : ℝ) * ((a : ℝ) - 2) ≤ R * (n : ℝ))
      linarith [show R * (n : ℝ) / ((a : ℝ) - 2) = R / ((a : ℝ) - 2) * (n : ℝ) by ring]
    -- In Regime 2: lower bound c_bud ≥ (1 - 2*(a-1)/(a-2) * R) * n - 3
    have hH_simple : (1 - (1 - 3 / (2 ^ a : ℝ) - (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (1 - 6 / (2 ^ a : ℝ)) * R)) * (n : ℝ) -
        (10 * (a : ℝ) + 20) ≤ (H : ℝ) := by
      have hle_n : 2 * (a - 1) * z₁ ≤ n :=
        le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) (Nat.mul_div_le n (2 * (a - 1)))
      have hsub_cast : ((n - 2 * (a - 1) * z₁ : ℕ) : ℝ) = (n : ℝ) - 2 * ((a : ℝ) - 1) * (z₁ : ℝ) := by
        rw [Nat.cast_sub hle_n, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      -- Lower bound c_bud ≥ (1 - 2*(a-1)/(a-2) * R) * n - 3!
      have hc_ge' : (n : ℝ) - 2 * ((a : ℝ) - 1) * (R / ((a : ℝ) - 2) * (n : ℝ)) - 3 ≤ (c_bud : ℝ) := by
        dsimp only [c_bud]; rw [Nat.cast_min, hsub_cast]
        refine le_min ?_ (by nlinarith [hz1_le])
        unfold bridgeR1 at hR1
        have hRmul : (a : ℝ) - 2 ≤ R * (3 * (a : ℝ) - 4) := (div_le_iff₀ h3a4_pos).mp hR1
        have h2 : 2 * ((a : ℝ) - 1) * (R / ((a : ℝ) - 2) * (n : ℝ)) + R * (n : ℝ) =
            (R * (3 * (a : ℝ) - 4) / ((a : ℝ) - 2)) * (n : ℝ) := by field_simp; ring
        have h3 : 1 ≤ R * (3 * (a : ℝ) - 4) / ((a : ℝ) - 2) := (one_le_div ha2_pos).mpr hRmul
        nlinarith
      have hz2_ge : (c_bud : ℝ) / (h : ℝ) - 1 ≤ (z₂ : ℝ) := by
        have hlt : c_bud < h * (z₂ + 1) := by
          dsimp only [z₂]
          have := Nat.lt_div_mul_add (a := c_bud) (b := h) (Nat.pow_pos (by norm_num))
          linarith [mul_comm h (c_bud / h + 1)]
        have hcast : (c_bud : ℝ) < ((z₂ : ℝ) + 1) * (h : ℝ) := by
          have : (c_bud : ℝ) < (h : ℝ) * ((z₂ : ℝ) + 1) := by exact_mod_cast hlt
          linarith
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (h : ℝ))).mpr hcast
        linarith
      have hz2_div : (z₂ : ℝ) / 2 - 1 ≤ ((z₂ / 2 : ℕ) : ℝ) := by
        have h1 : z₂ < 2 * (z₂ / 2 + 1) := by omega
        have h2 : (z₂ : ℝ) < 2 * (((z₂ / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        linarith
      have hH_ge1 : ((a : ℝ) - 1) * (z₁ : ℝ) + (3 / 2 : ℝ) * (z₂ : ℝ) - 1 ≤ (H : ℝ) := by
        have h1 : (a - 1) * z₁ + z₂ + z₂ / 2 ≤ H := Nat.le_add_right _ _
        have h2 : ((a : ℝ) - 1) * (z₁ : ℝ) + (z₂ : ℝ) + ((z₂ / 2 : ℕ) : ℝ) ≤ (H : ℝ) := by
          have : (((a - 1) * z₁ + z₂ + z₂ / 2 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast h1
          rwa [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at this
        linarith
      have h3h : 3 / (h : ℝ) ≤ 1 := by
        have hh8 : (8 : ℝ) ≤ (h : ℝ) := by rw [hh_eq]; linarith
        exact (div_le_one (by positivity)).mpr (by linarith)
      have hz2_lb : ((n : ℝ) - 2 * ((a : ℝ) - 1) * (R / ((a : ℝ) - 2) * (n : ℝ))) / (h : ℝ) - 2 ≤ (z₂ : ℝ) := by
        have h1 : ((n : ℝ) - 2 * ((a : ℝ) - 1) * (R / ((a : ℝ) - 2) * (n : ℝ)) - 3) / (h : ℝ) ≤ (c_bud : ℝ) / (h : ℝ) :=
          div_le_div_of_nonneg_right hc_ge' (by positivity)
        have hrew : ((n : ℝ) - 2 * ((a : ℝ) - 1) * (R / ((a : ℝ) - 2) * (n : ℝ)) - 3) / (h : ℝ) =
            ((n : ℝ) - 2 * ((a : ℝ) - 1) * (R / ((a : ℝ) - 2) * (n : ℝ))) / (h : ℝ) - 3 / (h : ℝ) := by ring
        linarith
      have hident : ((a : ℝ) - 1) * (R / ((a : ℝ) - 2) * (n : ℝ)) +
          (3 / 2 : ℝ) * (((n : ℝ) - 2 * ((a : ℝ) - 1) * (R / ((a : ℝ) - 2) * (n : ℝ))) / (h : ℝ)) =
          (3 / (2 ^ a : ℝ) + (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (1 - 6 / (2 ^ a : ℝ)) * R) * (n : ℝ) := by
        rw [hh_eq]; field_simp; ring
      nlinarith
    exact hH_simple
  · -- Regime 3: R₂(a) ≤ R < (a - 1) / a → rhoStar R 2 a ≤ 1/2
    intro hR2
    apply hrho_of_Hlb (1 / 2) (by norm_num)
    intro ε _
    refine ⟨4 * (a : ℝ) + 10, by positivity, fun n hn z hz_ge hz_le => ?_⟩
    intro z₁ c_bud z₂ n' H
    have hz1_ge : (n : ℝ) / (2 * ((a : ℝ) - 1)) - 4 ≤ (z₁ : ℝ) := by
      have h1 : (z : ℝ) / ((a : ℝ) - 2) - 1 ≤ ((z / (a - 2) : ℕ) : ℝ) := by
        have hlt : z < (a - 2) * (z / (a - 2) + 1) := by
          have := Nat.lt_div_mul_add (a := z) (b := a - 2) (by omega); nlinarith
        have hcast : (z : ℝ) < (((z / (a - 2) : ℕ) : ℝ) + 1) * ((a : ℝ) - 2) := by
          have : (z : ℝ) < ((a - 2 : ℕ) : ℝ) * (((z / (a - 2) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
          rw [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_ofNat] at this; linarith
        have := (div_lt_iff₀ ha2_pos).mpr hcast
        linarith
      have h2 : (n : ℝ) / (2 * ((a : ℝ) - 1)) - 1 ≤ ((n / (2 * (a - 1)) : ℕ) : ℝ) := by
        have hlt : n < 2 * (a - 1) * (n / (2 * (a - 1)) + 1) := by
          have := Nat.lt_div_mul_add (a := n) (b := 2 * (a - 1)) (by omega); nlinarith
        have hcast : (n : ℝ) < (((n / (2 * (a - 1)) : ℕ) : ℝ) + 1) * (2 * ((a : ℝ) - 1)) := by
          have : (n : ℝ) < ((2 * (a - 1) : ℕ) : ℝ) * (((n / (2 * (a - 1)) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at this
          linarith
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * ((a : ℝ) - 1))).mpr hcast
        linarith
      have h3 : (n : ℝ) / (2 * ((a : ℝ) - 1)) ≤ R / ((a : ℝ) - 2) * (n : ℝ) := by
        unfold bridgeR2 at hR2
        have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ((a : ℝ) - 1))).mp hR2
        have h4 : 1 / (2 * ((a : ℝ) - 1)) ≤ R / ((a : ℝ) - 2) := by
          rw [div_le_div_iff₀ (by linarith) ha2_pos]; linarith
        nlinarith [show (n : ℝ) / (2 * ((a : ℝ) - 1)) = 1 / (2 * ((a : ℝ) - 1)) * (n : ℝ) by ring]
      have h4 : R / ((a : ℝ) - 2) * (n : ℝ) - 4 ≤ (z : ℝ) / ((a : ℝ) - 2) - 1 := by
        have hsub : (R * (n : ℝ) - 3) / ((a : ℝ) - 2) < (z : ℝ) / ((a : ℝ) - 2) :=
          div_lt_div_of_pos_right hz_ge ha2_pos
        have h3a : 3 / ((a : ℝ) - 2) ≤ 3 := by rw [div_le_iff₀ ha2_pos]; linarith
        have heq : (R * (n : ℝ) - 3) / ((a : ℝ) - 2) = R / ((a : ℝ) - 2) * (n : ℝ) - 3 / ((a : ℝ) - 2) := by ring
        linarith
      dsimp only [z₁]; rw [Nat.cast_min]; exact le_min (by linarith) (by linarith)
    have hH_ge : ((a : ℝ) - 1) * (z₁ : ℝ) ≤ (H : ℝ) := by
      have h1 : (a - 1) * z₁ ≤ H :=
        le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have h2 : ((a - 1 : ℕ) : ℝ) * (z₁ : ℝ) ≤ (H : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at h2
    have hident : ((a : ℝ) - 1) * ((n : ℝ) / (2 * ((a : ℝ) - 1))) = (1 / 2 : ℝ) * (n : ℝ) := by
      field_simp
    nlinarith

/-- Helper: `2^a > a^2 - a + 2` for all `a ≥ 4`, and `2^(a-1) > (a - 1)^2 + 1` for all `a ≥ 6`. -/
private lemma two_pow_gt_quad : ∀ a : ℕ, 4 ≤ a → a ^ 2 - a + 2 < 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have h1 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have h2 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by norm_num) (k + 1)
    have h3 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    have h4 : 3 * k ≤ k ^ 2 := by nlinarith
    have h5 : (k + 1) ^ 2 - (k + 1) + 2 = (k ^ 2 - k + 2) + 2 * k := by omega
    have h6 : 2 * k ≤ k ^ 2 - k + 2 := by omega
    linarith

private lemma two_pow_sub1_gt_quad : ∀ a : ℕ, 6 ≤ a → (a - 1) ^ 2 + 1 < 2 ^ (a - 1) := by
  intro a ha
  have h1 : 5 ≤ a - 1 := by omega
  have h2 : ∀ m : ℕ, 5 ≤ m → m ^ 2 + 1 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ 2 k]
      have h3 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have h4 : 2 * k + 1 ≤ k ^ 2 + 1 := by nlinarith
      linarith
  exact h2 (a - 1) h1

/-- **Theorem 6 (`thm:converses-2a`), Part 3b (Strict Disproof of `Φ_{2,a}(R)` on `(0, R_max(2, a))`
and Limit `R_max(2, a) → 1/2`)**. -/
theorem theorem_converses_2a_strict_disproof_and_limit :
    (∀ a : ℕ, 4 ≤ a → ∀ R : ℝ, 0 < R → R < bridgeRmax a → rhoStar R 2 a < Phi 2 a R) ∧
    Tendsto bridgeRmax atTop (𝓝 (1 / 2 : ℝ)) := by
  constructor
  · intro a ha R hR0 hR_lt
    have ha_r : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have ha2_pos : (0 : ℝ) < (a : ℝ) - 2 := by linarith
    have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by linarith
    have h2a_ge16 : (16 : ℝ) ≤ (2 ^ a : ℝ) := by
      have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      norm_num at this; exact_mod_cast this
    have h2a_pos : (0 : ℝ) < (2 ^ a : ℝ) := by linarith
    have hPhi_eq : Phi 2 a R = 1 - (2 : ℝ) / (2 ^ a : ℝ) -
        ((a : ℝ) / ((a : ℝ) - 1)) * (1 - (2 : ℝ) / (2 ^ a : ℝ)) * R := by
      unfold Phi
      have hcast : ((2 ^ a : ℕ) : ℝ) = (2 ^ a : ℝ) := by push_cast; rfl
      rw [hcast]; ring
    have hRmax_lt : bridgeRmax a < ((a : ℝ) - 1) / (a : ℝ) := by
      unfold bridgeRmax
      split_ifs with h4 h5
      · subst h4; norm_num
      · subst h5; norm_num
      · have hfrac : ((2 ^ a : ℝ) - 4) / ((2 ^ a : ℝ) - 2) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        have hpos : 0 < ((a : ℝ) - 1) / (2 * (a : ℝ)) := by positivity
        have h1 : (((a : ℝ) - 1) / (2 * (a : ℝ))) * (((2 ^ a : ℝ) - 4) / ((2 ^ a : ℝ) - 2)) <
            ((a : ℝ) - 1) / (2 * (a : ℝ)) := by nlinarith
        have h2 : ((a : ℝ) - 1) / (2 * (a : ℝ)) < ((a : ℝ) - 1) / (a : ℝ) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
        linarith
    obtain ⟨hreg1, hreg2, hreg3⟩ :=
      theorem_converses_2a_general_bound a ha R hR0 (lt_trans hR_lt hRmax_lt)
    by_cases h1 : R ≤ bridgeR1 a
    · refine lt_of_le_of_lt (hreg1 h1) ?_
      rw [hPhi_eq]
      -- Need G_a > (a/(a-1)) * (2^a - 2)
      have hquad : ((a : ℝ) ^ 2 - (a : ℝ) + 2) < (2 ^ a : ℝ) := by
        have hq := two_pow_gt_quad a ha
        have h1' : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
        have hcast : ((a ^ 2 - a + 2 : ℕ) : ℝ) < ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hq
        rw [Nat.cast_add, Nat.cast_sub h1', Nat.cast_pow, Nat.cast_pow] at hcast
        norm_num at hcast; linarith
      have hdiff : bridgeGa a - ((a : ℝ) / ((a : ℝ) - 1)) * ((2 ^ a : ℝ) - 2) =
          ((2 ^ a : ℝ) - ((a : ℝ) ^ 2 - (a : ℝ) + 2)) / (((a : ℝ) - 2) * ((a : ℝ) - 1)) := by
        unfold bridgeGa; field_simp; ring
      have hGa_gt : ((a : ℝ) / ((a : ℝ) - 1)) * ((2 ^ a : ℝ) - 2) < bridgeGa a := by
        have : 0 < ((2 ^ a : ℝ) - ((a : ℝ) ^ 2 - (a : ℝ) + 2)) / (((a : ℝ) - 2) * ((a : ℝ) - 1)) :=
          div_pos (by linarith) (mul_pos ha2_pos ha1_pos)
        linarith
      have hrew1 : 1 - (2 + bridgeGa a * R) / (2 ^ a : ℝ) =
          1 - 2 / (2 ^ a : ℝ) - (bridgeGa a / (2 ^ a : ℝ)) * R := by ring
      have hrew2 : ((a : ℝ) / ((a : ℝ) - 1)) * (1 - 2 / (2 ^ a : ℝ)) =
          (((a : ℝ) / ((a : ℝ) - 1)) * ((2 ^ a : ℝ) - 2)) / (2 ^ a : ℝ) := by field_simp
      rw [hrew1, hrew2]
      have : (((a : ℝ) / ((a : ℝ) - 1)) * ((2 ^ a : ℝ) - 2)) / (2 ^ a : ℝ) < bridgeGa a / (2 ^ a : ℝ) :=
        div_lt_div_of_pos_right hGa_gt h2a_pos
      nlinarith
    · push Not at h1
      by_cases h2 : R ≤ bridgeR2 a
      · refine lt_of_le_of_lt (hreg2 (le_of_lt h1) h2) ?_
        rw [hPhi_eq]
        -- Difference Phi - bound = (1 / 2^a) * (1 + (2^a - (4a^2 - 8a + 6)) / ((a-2)*(a-1)) * R)
        have hdiff_id : (1 - 2 / (2 ^ a : ℝ) - ((a : ℝ) / ((a : ℝ) - 1)) * (1 - 2 / (2 ^ a : ℝ)) * R) -
            (1 - 3 / (2 ^ a : ℝ) - (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (1 - 6 / (2 ^ a : ℝ)) * R) =
            (1 / (2 ^ a : ℝ)) * (1 + ((2 ^ a : ℝ) - (4 * (a : ℝ) ^ 2 - 8 * (a : ℝ) + 6)) /
              (((a : ℝ) - 2) * ((a : ℝ) - 1)) * R) := by
          field_simp; ring
        suffices hpos : 0 < 1 + ((2 ^ a : ℝ) - (4 * (a : ℝ) ^ 2 - 8 * (a : ℝ) + 6)) /
            (((a : ℝ) - 2) * ((a : ℝ) - 1)) * R by
          have : 0 < (1 / (2 ^ a : ℝ)) * (1 + ((2 ^ a : ℝ) - (4 * (a : ℝ) ^ 2 - 8 * (a : ℝ) + 6)) /
              (((a : ℝ) - 2) * ((a : ℝ) - 1)) * R) := mul_pos (by positivity) hpos
          linarith
        by_cases ha4 : a = 4
        · subst ha4; unfold bridgeRmax at hR_lt; norm_num at hR_lt ⊢; linarith
        · by_cases ha5 : a = 5
          · subst ha5; unfold bridgeRmax at hR_lt; norm_num at hR_lt ⊢; linarith
          · have ha6 : 6 ≤ a := by omega
            -- For a ≥ 6, even at R = R₂(a) = (a-2)/(2(a-1)), the numerator is positive because 2^(a-1) > (a-1)^2 + 1!
            have hq := two_pow_sub1_gt_quad a ha6
            have hq_r : ((a : ℝ) - 1) ^ 2 + 1 < (2 ^ (a - 1) : ℝ) := by
              have hcast : (((a - 1) ^ 2 + 1 : ℕ) : ℝ) < ((2 ^ (a - 1) : ℕ) : ℝ) := by exact_mod_cast hq
              rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at hcast
              norm_num at hcast; linarith
            have h2a_gt : 2 * ((a : ℝ) - 1) ^ 2 + 2 < (2 ^ a : ℝ) := by
              have hpow : (2 ^ a : ℝ) = 2 * (2 ^ (a - 1) : ℝ) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
              linarith
            -- 1 + (2^a - (4a^2 - 8a + 6))/((a-2)*(a-1)) * R > 0 on [0, R₂(a)]!
            -- Linear in R: at R = 0 it is 1 > 0; at R = R₂(a) = (a-2)/(2(a-1)) it is:
            -- 1 + (2^a - (4a^2 - 8a + 6)) / (2*(a-1)^2) = (2^a - 2(a-1)^2 - 4) / (2*(a-1)^2)
            -- Wait: let's check at a = 6: 2^6 = 64, 4*36 - 48 + 6 = 102, 64 - 102 = -38.
            -- At R₂(6) = 4/10 = 2/5: 1 + (-38)/(4*5) * (2/5) = 1 - 76/100 = 24/100 > 0!
            -- Indeed 2*(a-1)^2 + (2^a - (4a^2 - 8a + 6)) = 2^a - 2a^2 + 4a - 4 = 2^a - 2(a-1)^2 - 2 > 0!
            have hAtR2 : 0 < 1 + ((2 ^ a : ℝ) - (4 * (a : ℝ) ^ 2 - 8 * (a : ℝ) + 6)) /
                (((a : ℝ) - 2) * ((a : ℝ) - 1)) * bridgeR2 a := by
              have hrew : 1 + ((2 ^ a : ℝ) - (4 * (a : ℝ) ^ 2 - 8 * (a : ℝ) + 6)) /
                  (((a : ℝ) - 2) * ((a : ℝ) - 1)) * bridgeR2 a =
                  ((2 ^ a : ℝ) - (2 * ((a : ℝ) - 1) ^ 2 + 2)) / (2 * ((a : ℝ) - 1) ^ 2) := by
                unfold bridgeR2; field_simp; ring
              rw [hrew]; exact div_pos (by linarith) (by positivity)
            by_cases hslope : 0 ≤ ((2 ^ a : ℝ) - (4 * (a : ℝ) ^ 2 - 8 * (a : ℝ) + 6)) /
                (((a : ℝ) - 2) * ((a : ℝ) - 1))
            · nlinarith
            · nlinarith
      · -- Regime 3: R₂(a) < R < bridgeRmax a
        push Not at h2
        refine lt_of_le_of_lt (hreg3 (le_of_lt h2)) ?_
        -- Note: a ≥ 6 here since for a = 4, 3/11 < 1/3 = R₂(4), and for a = 5, 6/17 < 3/8 = R₂(5)!
        have ha6 : 6 ≤ a := by
          by_contra hlt; push Not at hlt
          have hcases : a = 4 ∨ a = 5 := by omega
          rcases hcases with rfl | rfl
          · unfold bridgeR2 at h2; unfold bridgeRmax at hR_lt; norm_num at h2 hR_lt; linarith
          · unfold bridgeR2 at h2; unfold bridgeRmax at hR_lt; norm_num at h2 hR_lt; linarith
        have hRmax_eq : bridgeRmax a =
            (((a : ℝ) - 1) / (2 * (a : ℝ))) * (((2 ^ a : ℝ) - 4) / ((2 ^ a : ℝ) - 2)) := by
          unfold bridgeRmax; rw [if_neg (by omega), if_neg (by omega)]
        rw [hRmax_eq] at hR_lt
        unfold Phi
        have hcast : ((2 ^ a : ℕ) : ℝ) = (2 ^ a : ℝ) := by push_cast; rfl
        rw [hcast]
        have h1 : (a : ℝ) * R / ((a : ℝ) - 1) < ((2 ^ a : ℝ) - 4) / (2 * ((2 ^ a : ℝ) - 2)) := by
          have hpos1 : 0 < (a : ℝ) / ((a : ℝ) - 1) := by positivity
          have := mul_lt_mul_of_pos_left hR_lt hpos1
          have hsimp : (a : ℝ) / ((a : ℝ) - 1) * ((((a : ℝ) - 1) / (2 * (a : ℝ))) *
              (((2 ^ a : ℝ) - 4) / ((2 ^ a : ℝ) - 2))) =
              ((2 ^ a : ℝ) - 4) / (2 * ((2 ^ a : ℝ) - 2)) := by field_simp
          linarith [show (a : ℝ) / ((a : ℝ) - 1) * R = (a : ℝ) * R / ((a : ℝ) - 1) by ring]
        have h2a2_pos : (0 : ℝ) < (2 ^ a : ℝ) - 2 := by linarith
        have h2' : 1 - (2 : ℝ) / (2 ^ a : ℝ) = ((2 ^ a : ℝ) - 2) / (2 ^ a : ℝ) := by field_simp
        have heq_half : (1 - (2 : ℝ) / (2 ^ a : ℝ)) *
            (1 - ((2 ^ a : ℝ) - 4) / (2 * ((2 ^ a : ℝ) - 2))) = 1 / 2 := by
          have hne1 : (2 ^ a : ℝ) ≠ 0 := ne_of_gt h2a_pos
          have hne2 : (2 ^ a : ℝ) - 2 ≠ 0 := ne_of_gt h2a2_pos
          field_simp [hne1, hne2]; ring
        have hpos_pref : 0 < 1 - (2 : ℝ) / (2 ^ a : ℝ) := by rw [h2']; exact div_pos h2a2_pos h2a_pos
        nlinarith
  · -- Limit: Tendsto bridgeRmax atTop (𝓝 (1 / 2))
    have hev : ∀ᶠ a : ℕ in atTop,
        bridgeRmax a = (((a : ℝ) - 1) / (2 * (a : ℝ))) * (((2 ^ a : ℝ) - 4) / ((2 ^ a : ℝ) - 2)) := by
      filter_upwards [Filter.eventually_ge_atTop 6] with a ha
      unfold bridgeRmax; rw [if_neg (by omega), if_neg (by omega)]
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun a : ℕ => ((a : ℝ) - 1) / (2 * (a : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hev1 : ∀ᶠ a : ℕ in atTop, ((a : ℝ) - 1) / (2 * (a : ℝ)) = 1 / 2 - (1 / 2) * (1 / (a : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with a ha
        have ha0 : (a : ℝ) ≠ 0 := by positivity
        field_simp
      rw [tendsto_congr' hev1]
      have hinv : Tendsto (fun a : ℕ => (1 : ℝ) / (a : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    have h2 : Tendsto (fun a : ℕ => ((2 ^ a : ℝ) - 4) / ((2 ^ a : ℝ) - 2)) atTop (𝓝 (1 : ℝ)) := by
      have hev2 : ∀ᶠ a : ℕ in atTop, ((2 ^ a : ℝ) - 4) / ((2 ^ a : ℝ) - 2) =
          1 - 2 / ((2 ^ a : ℝ) - 2) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with a ha
        have hge : (4 : ℝ) ≤ (2 ^ a : ℝ) := by
          have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
          norm_num at this; exact_mod_cast this
        have hne : (2 ^ a : ℝ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [tendsto_congr' hev2]
      have hpow : Tendsto (fun a : ℕ => (2 : ℝ) ^ a) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have hsub : Tendsto (fun a : ℕ => (2 : ℝ) ^ a - 2) atTop atTop :=
        hpow.atTop_add tendsto_const_nhds
      have hdiv0 : Tendsto (fun a : ℕ => (2 : ℝ) / ((2 : ℝ) ^ a - 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsub
      simpa using tendsto_const_nhds.sub hdiv0
    simpa using h1.mul h2

/-- **Theorem 6 (`thm:converses-2a`), Part 1 (Case `(2, 4)` Piecewise Converse eq. (17) and Strict Disproof on `(0, 3/11)`)**. -/
theorem theorem_converses_24 (R : ℝ) (hR0 : 0 < R) (hR_lt : R < 3 / 11) :
    (R ≤ 1 / 22 → rhoStar R 2 4 ≤ 7 / 8 - 5 / 4 * R) ∧
    (1 / 22 ≤ R → R ≤ 2 / 41 → rhoStar R 2 4 ≤ 5 / 6 - 1 / 3 * R) ∧
    (2 / 41 ≤ R → R ≤ 1 / 4 → rhoStar R 2 4 ≤ 7 / 8 - 19 / 16 * R) ∧
    (1 / 4 ≤ R → rhoStar R 2 4 ≤ 13 / 16 - 15 / 16 * R) ∧
    rhoStar R 2 4 < Phi 2 4 R := by
  obtain ⟨hgen1, hgen2, _⟩ := theorem_converses_2a_general_bound 4 (by norm_num) R hR0 (by norm_num; linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1; exact (converses_24_path_of_5_squares R hR0 (by linarith)).1 h1
  · intro h1 h2; exact (converses_24_path_of_5_squares R hR0 h2).2 h1
  · intro _ h2
    have hR1 : bridgeR1 4 = 1 / 4 := by unfold bridgeR1; norm_num
    have hGa : bridgeGa 4 = 19 := by unfold bridgeGa; norm_num
    have h := hgen1 (by rw [hR1]; exact h2)
    rw [hGa] at h; norm_num at h ⊢; linarith
  · intro h1
    have hR1 : bridgeR1 4 = 1 / 4 := by unfold bridgeR1; norm_num
    have hR2 : bridgeR2 4 = 1 / 3 := by unfold bridgeR2; norm_num
    have h := hgen2 (by rw [hR1]; exact h1) (by rw [hR2]; linarith)
    norm_num at h ⊢; linarith
  · exact theorem_converses_2a_strict_disproof_and_limit.1 4 (by norm_num) R hR0
      (by unfold bridgeRmax; norm_num; exact hR_lt)

/-! ### Step 3: Symmetric `8`-Bridge Converse for `(4, 2)` on `(0, 1/6)` -/

/-- Finite-`n` Symmetric `8`-Bridge construction for `(4, 2)` (`ℓ = 4, M = 16, s ≥ 7`):
every message receives at least `H = 3 * z + z₂ + 3 * (z₂ / 2) + n' / 4` hits. -/
theorem symmetric_bridge_42_finite {s n k : ℕ} (hs : 7 ≤ s)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (γ : F) (α : Fin n → F)
    (hV : ValidFRS F s n k γ α) :
    let z := k / s - 1
    let c_bud := min z (n - 6 * z)
    let z₂ := c_bud / 8
    let n' := n - 6 * z - 8 * z₂
    let H := 3 * z + z₂ + 3 * (z₂ / 2) + n' / 4
    1 ≤ k / s → 6 * z ≤ n → H ≤ n →
    ¬ IsFRSListRecoverable F s n k γ α (((n - H : ℕ) : ℝ) / (n : ℝ)) 4 (4 ^ 2 - 1) := by
  classical
  intro z c_bud z₂ n' H hks1 h6z hHn
  have hz2_le_z : 8 * z₂ ≤ z := le_trans (Nat.mul_div_le c_bud 8) (min_le_left _ _)
  have htot_le_n : 6 * z + 8 * z₂ ≤ n := by
    have : 8 * z₂ ≤ n - 6 * z := le_trans (Nat.mul_div_le c_bud 8) (min_le_right _ _)
    omega
  -- 14 disjoint block groups: A_0..A_2 (size z), B_0..B_2 (size z), C_0..C_7 (size z₂)
  let sizes : Fin 14 → ℕ := fun idx => if idx.val < 6 then z else z₂
  have hsizes_sum : ∑ idx : Fin 14, sizes idx = 6 * z + 8 * z₂ := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < 6 then z else z₂) 14]
    simp [Finset.sum_range_succ]; omega
  obtain ⟨Grp, hGrp_card, hGrp_disj⟩ :=
    exists_disjoint_block_partition n 14 sizes (hsizes_sum ▸ htot_le_n)
  let A_grp : Fin 3 → Finset (Fin n) := fun j => Grp ⟨j.val, by omega⟩
  let B_grp : Fin 3 → Finset (Fin n) := fun j => Grp ⟨3 + j.val, by omega⟩
  let C_grp : Fin 8 → Finset (Fin n) := fun m => Grp ⟨6 + m.val, by omega⟩
  have hA_card : ∀ j, (A_grp j).card = z := fun j => by
    dsimp only [A_grp]; rw [hGrp_card]; dsimp only [sizes]; rw [if_pos (by omega)]
  have hB_card : ∀ j, (B_grp j).card = z := fun j => by
    dsimp only [B_grp]; rw [hGrp_card]; dsimp only [sizes]; rw [if_pos (by omega)]
  have hC_card : ∀ m, (C_grp m).card = z₂ := fun m => by
    dsimp only [C_grp]; rw [hGrp_card]; dsimp only [sizes]; rw [if_neg (by omega)]
  -- 6 linearly independent polynomials vanishing on A_0, A_1, A_2, B_0, B_1, B_2 respectively
  let Van : Fin 6 → Finset (Fin n) := fun idx => Grp ⟨idx.val, by omega⟩
  have hVan_bud : ∀ idx : Fin 6, s * (Van idx).card + 6 ≤ k := fun idx => by
    dsimp only [Van]; rw [hGrp_card]; dsimp only [sizes]; rw [if_pos idx.isLt]
    have h1 : s * (k / s) ≤ k := Nat.mul_div_le k s
    have h2 : s * (k / s - 1) + s = s * (k / s) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right s hks1)]
    dsimp only [z]; omega
  obtain ⟨fg, hfg_deg, hfg_van, hfg_li⟩ := exists_vanishing_indep_polys γ α 6 Van hVan_bud
  let f : Fin 3 → Polynomial F := fun j => fg ⟨j.val, by omega⟩
  let g : Fin 3 → Polynomial F := fun j => fg ⟨3 + j.val, by omega⟩
  let eBits : Fin 8 ≃ (Fin 3 → Bool) := (Fintype.equivFinOfCardEq (by decide)).symm
  let u_msg : Fin 8 → Polynomial F := fun m => ∑ j : Fin 3, if eBits m j then f j else 0
  let v_msg : Fin 8 → Polynomial F := fun m => ∑ j : Fin 3, if eBits m j then g j else 0
  -- Bridge polynomial f_br ∉ span(fg) matching u_m - v_m on C_m
  let C_all : Finset (Fin n) := Finset.univ.biUnion C_grp
  have hC_all_card : C_all.card = 8 * z₂ := by
    rw [Finset.card_biUnion (fun m₁ _ m₂ _ hne => hGrp_disj _ _ (by intro hEq; exact hne (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega))))]
    rw [Finset.sum_congr rfl fun m _ => hC_card m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let target : Fin n → Fin s → F := fun i t =>
    if hi : ∃ m : Fin 8, i ∈ C_grp m then
      let m := Classical.choose hi
      (u_msg m - v_msg m).eval (γ ^ t.val * α i)
    else 0
  let fgSub : Fin 6 → Polynomial.degreeLT F k := fun j => ⟨fg j, hfg_deg j⟩
  let U_span : Submodule F (Polynomial.degreeLT F k) := Submodule.span F (Set.range fgSub)
  haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
  have hU_dim : Module.finrank F U_span < 7 := by
    have hU_eq : U_span = LinearMap.range (Fintype.linearCombination F fgSub) := by
      dsimp only [U_span]; exact (Fintype.range_linearCombination F fgSub).symm
    rw [hU_eq]
    have h1 : Module.finrank F (LinearMap.range (Fintype.linearCombination F fgSub)) ≤ 6 :=
      calc Module.finrank F (LinearMap.range (Fintype.linearCombination F fgSub))
          ≤ Module.finrank F (Fin 6 → F) := LinearMap.finrank_range_le _
        _ = 6 := by simp
    omega
  have hC_bud : s * C_all.card + 7 ≤ k := by
    rw [hC_all_card]
    have h1 : s * (k / s) ≤ k := Nat.mul_div_le k s
    have h2 : s * (k / s - 1) + s = s * (k / s) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right s hks1)]
    have h3 : s * (8 * z₂) ≤ s * z := Nat.mul_le_mul_left s hz2_le_z
    dsimp only [z] at h3 ⊢; omega
  obtain ⟨f_br, hf_br_notU, hf_br_eval⟩ :=
    exists_lagrange_bridge_poly hV C_all target U_span 7 hU_dim hC_bud
  let msg : Fin 16 → Polynomial F := fun idx =>
    if hm : idx.val < 8 then u_msg ⟨idx.val, hm⟩
    else f_br.val + v_msg ⟨idx.val - 8, by omega⟩
  have hmsg_deg : ∀ idx : Fin 16, msg idx ∈ Polynomial.degreeLT F k := fun idx => by
    dsimp only [msg]
    split_ifs with hm
    · refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _
    · refine Submodule.add_mem _ f_br.property (Submodule.sum_mem _ fun j _ => ?_)
      split_ifs; exact hfg_deg _; exact Submodule.zero_mem _
  have hu_mem_U : ∀ m : Fin 8, (⟨u_msg m, by
      refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ : Polynomial.degreeLT F k) ∈ U_span := by
    intro m
    have heq : (⟨u_msg m, by
        refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ : Polynomial.degreeLT F k) =
        ∑ j : Fin 3, if eBits m j then fgSub ⟨j.val, by omega⟩ else 0 := by
      apply Subtype.ext; simp [u_msg, f, fgSub, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    rw [heq]; refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs; exact Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩; exact Submodule.zero_mem _
  have hv_mem_U : ∀ m : Fin 8, (⟨v_msg m, by
      refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ : Polynomial.degreeLT F k) ∈ U_span := by
    intro m
    have heq : (⟨v_msg m, by
        refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ : Polynomial.degreeLT F k) =
        ∑ j : Fin 3, if eBits m j then fgSub ⟨3 + j.val, by omega⟩ else 0 := by
      apply Subtype.ext; simp [v_msg, g, fgSub, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    rw [heq]; refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs; exact Submodule.subset_span ⟨⟨3 + j.val, by omega⟩, rfl⟩; exact Submodule.zero_mem _
  have hmsg_inj : Function.Injective msg := by
    intro idx₁ idx₂ heq
    dsimp only [msg] at heq
    split_ifs at heq with h1 h2 h2
    · have hf_li : LinearIndependent F f :=
        hfg_li.comp (fun j : Fin 3 => ⟨j.val, by omega⟩) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hbits := linearIndependent_bin_sum hf_li (eBits ⟨idx₁.val, h1⟩) (eBits ⟨idx₂.val, h2⟩) heq
      have hm : (⟨idx₁.val, h1⟩ : Fin 8).val = (⟨idx₂.val, h2⟩ : Fin 8).val := congrArg Fin.val (eBits.injective hbits)
      exact Fin.ext hm
    · exfalso; apply hf_br_notU
      have hsub : f_br = ⟨u_msg ⟨idx₁.val, h1⟩, by
          refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ -
        ⟨v_msg ⟨idx₂.val - 8, by omega⟩, by
          refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ := by
        apply Subtype.ext; change f_br.val = u_msg _ - v_msg _; rw [heq]; ring
      rw [hsub]; exact U_span.sub_mem (hu_mem_U _) (hv_mem_U _)
    · exfalso; apply hf_br_notU
      have hsub : f_br = ⟨u_msg ⟨idx₂.val, h2⟩, by
          refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ -
        ⟨v_msg ⟨idx₁.val - 8, by omega⟩, by
          refine Submodule.sum_mem _ fun j _ => ?_; split_ifs; exact hfg_deg _; exact Submodule.zero_mem _⟩ := by
        apply Subtype.ext; change f_br.val = u_msg _ - v_msg _; rw [← heq]; ring
      rw [hsub]; exact U_span.sub_mem (hu_mem_U _) (hv_mem_U _)
    · have hv_eq : v_msg ⟨idx₁.val - 8, by omega⟩ = v_msg ⟨idx₂.val - 8, by omega⟩ := add_left_cancel heq
      have hg_li : LinearIndependent F g :=
        hfg_li.comp (fun j : Fin 3 => ⟨3 + j.val, by omega⟩)
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      have hbits := linearIndependent_bin_sum hg_li (eBits ⟨idx₁.val - 8, by omega⟩) (eBits ⟨idx₂.val - 8, by omega⟩) hv_eq
      have hm : (⟨idx₁.val - 8, by omega⟩ : Fin 8).val = (⟨idx₂.val - 8, by omega⟩ : Fin 8).val :=
        congrArg Fin.val (eBits.injective hbits)
      dsimp only at hm; exact Fin.ext (by omega)
  -- Remaining blocks R_blocks of size n'
  let U_blocks : Finset (Fin n) := Finset.univ.biUnion Grp
  have hU_card : U_blocks.card = 6 * z + 8 * z₂ := by
    rw [Finset.card_biUnion (fun i _ j _ hne => hGrp_disj i j hne)]
    simp only [hGrp_card]; exact hsizes_sum
  let R_blocks : Finset (Fin n) := Finset.univ \ U_blocks
  have hR_card : R_blocks.card = n' := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU_card]
    dsimp only [n']; rw [Nat.sub_add_eq]
  let d_rem : ℕ := n' / 4
  have hd_le : ∀ _ : Fin 16, d_rem ≤ R_blocks.card := fun _ => by rw [hR_card]; dsimp only [d_rem]; omega
  have hd_sum : ∑ _ : Fin 16, d_rem ≤ 4 * R_blocks.card := by
    rw [hR_card]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, d_rem]; omega
  obtain ⟨S_rem, hS_rem_card, hS_rem_hits⟩ :=
    round_robin_fill (s := s) γ α 4 R_blocks msg (fun _ => d_rem) hd_le hd_sum
  -- Split each C_grp m into disjoint C1 m, C2 m of size z₂ / 2 each
  have hex_Csplit : ∀ m : Fin 8, ∃ C1 C2 : Finset (Fin n),
      C1 ⊆ C_grp m ∧ C2 ⊆ C_grp m ∧ Disjoint C1 C2 ∧ C1.card = z₂ / 2 ∧ C2.card = z₂ / 2 := by
    intro m
    have hle1 : z₂ / 2 ≤ (C_grp m).card := by rw [hC_card m]; exact Nat.div_le_self z₂ 2
    obtain ⟨C1, hC1_sub, hC1_card⟩ := Finset.exists_subset_card_eq hle1
    have hle2 : z₂ / 2 ≤ (C_grp m \ C1).card := by
      rw [Finset.card_sdiff_of_subset hC1_sub, hC_card m, hC1_card]; omega
    obtain ⟨C2, hC2_sub, hC2_card⟩ := Finset.exists_subset_card_eq hle2
    exact ⟨C1, C2, hC1_sub, le_trans hC2_sub Finset.sdiff_subset,
      Disjoint.mono_right hC2_sub Finset.disjoint_sdiff, hC1_card, hC2_card⟩
  choose C1 C2 hC1_sub hC2_sub hC12_disj hC1_card hC2_card using hex_Csplit
  let shiftM (m : Fin 8) (d : ℕ) : Fin 8 := ⟨(m.val + d) % 8, Nat.mod_lt _ (by norm_num)⟩
  -- Size-4 lists on all Fin n:
  --   On A_grp j: {0, f j1, f j2, f j1 + f j2} where {j1, j2} = Fin 3 \ {j} (all 4 symbols of P_1!)
  --   On B_grp j: {f_br, f_br + g j1, f_br + g j2, f_br + g j1 + g j2}
  --   On C_grp m: slot 1 = u_msg m; on C1 m, slots 2,3,4 = u_msg (m+1), u_msg (m+2), u_msg (m+3);
  --               on C2 m, slots 2,3,4 = f_br + v_msg (m+1), f_br + v_msg (m+2), f_br + v_msg (m+3).
  let Slist : Fin n → Finset (Fin s → F) := fun i =>
    if hi : ∃ idx : Fin 14, i ∈ Grp idx then
      let idx := Classical.choose hi
      if hA : idx.val < 3 then
        let j : Fin 3 := ⟨idx.val, hA⟩
        (Finset.univ.filter fun m : Fin 8 => eBits m j = false).image fun m =>
          frsCodeword (s := s) γ α (u_msg m) i
      else if hB : idx.val < 6 then
        let j : Fin 3 := ⟨idx.val - 3, by omega⟩
        (Finset.univ.filter fun m : Fin 8 => eBits m j = false).image fun m =>
          frsCodeword (s := s) γ α (f_br.val + v_msg m) i
      else
        let m : Fin 8 := ⟨idx.val - 6, by omega⟩
        if i ∈ C1 m then
          {frsCodeword (s := s) γ α (u_msg m) i,
           frsCodeword (s := s) γ α (u_msg (shiftM m 1)) i,
           frsCodeword (s := s) γ α (u_msg (shiftM m 2)) i,
           frsCodeword (s := s) γ α (u_msg (shiftM m 3)) i}
        else if i ∈ C2 m then
          {frsCodeword (s := s) γ α (u_msg m) i,
           frsCodeword (s := s) γ α (f_br.val + v_msg (shiftM m 1)) i,
           frsCodeword (s := s) γ α (f_br.val + v_msg (shiftM m 2)) i,
           frsCodeword (s := s) γ α (f_br.val + v_msg (shiftM m 3)) i}
        else
          {frsCodeword (s := s) γ α (u_msg m) i}
    else S_rem i
  have hhalf_card : ∀ j : Fin 3, (Finset.univ.filter fun m : Fin 8 => eBits m j = false).card = 4 := by
    intro j
    have hbij : (Finset.univ.filter fun m : Fin 8 => eBits m j = false).card =
        (Finset.univ.filter fun b : Fin 3 → Bool => b j = false).card := by
      refine Finset.card_bij (fun m _ => eBits m) ?_ ?_ ?_
      · intro m hm; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩
      · intro m₁ _ m₂ _ h; exact eBits.injective h
      · intro b hb; exact ⟨eBits.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩, eBits.apply_symm_apply b⟩
    rw [hbij]
    have hdec : ∀ j₀ : Fin 3, (Finset.univ.filter fun b : Fin 3 → Bool => b j₀ = false).card = 4 := by decide
    exact hdec j
  have hSlist_card : ∀ i : Fin n, (Slist i).card ≤ 4 := fun i => by
    by_cases hi : ∃ idx : Fin 14, i ∈ Grp idx
    · simp only [Slist, dif_pos hi]
      split_ifs
      · exact le_trans Finset.card_image_le (le_of_eq (hhalf_card _))
      · exact le_trans Finset.card_image_le (le_of_eq (hhalf_card _))
      · exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
      · exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
      · simp
    · simp only [Slist, dif_neg hi]
      apply hS_rem_card
      rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, fun h => hi (Finset.mem_biUnion.mp h |>.imp fun r hr => hr.2)⟩
  -- Every u_msg m hits on A_grp j (since f j = 0 on A_grp j, clearing bit j gives a member of the filter!)
  have hu_on_A : ∀ (m : Fin 8) (j : Fin 3) (i : Fin n), i ∈ A_grp j →
      frsCodeword (s := s) γ α (u_msg m) i ∈ Slist i := by
    intro m j i hi
    have hex : ∃ idx : Fin 14, i ∈ Grp idx := ⟨⟨j.val, by omega⟩, hi⟩
    have hch : Classical.choose hex = ⟨j.val, by omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hi
    simp only [Slist, dif_pos hex, hch, j.isLt, ↓reduceDIte]
    let m' : Fin 8 := eBits.symm (Function.update (eBits m) j false)
    refine Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [m']⟩, ?_⟩
    funext t_s
    simp only [frsCodeword, u_msg, polynomial_eval_finset_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hjj : j' = j
    · subst hjj
      have h0 : (f j').eval (γ ^ t_s.val * α i) = 0 := hfg_van ⟨j'.val, by omega⟩ i hi t_s
      simp only [m', Equiv.apply_symm_apply, Function.update_self, Bool.false_eq_true, ↓reduceIte,
        Polynomial.eval_zero]
      split_ifs
      · exact h0.symm
      · simp
    · simp [m', Function.update_of_ne hjj]
  -- Every f_br + v_msg m hits on B_grp j!
  have hv_on_B : ∀ (m : Fin 8) (j : Fin 3) (i : Fin n), i ∈ B_grp j →
      frsCodeword (s := s) γ α (f_br.val + v_msg m) i ∈ Slist i := by
    intro m j i hi
    have hex : ∃ idx : Fin 14, i ∈ Grp idx := ⟨⟨3 + j.val, by omega⟩, hi⟩
    have hch : Classical.choose hex = ⟨3 + j.val, by omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hi
    have hnotA : ¬ (3 + j.val < 3) := by omega
    have hisB : 3 + j.val < 6 := by omega
    simp only [Slist, dif_pos hex, hch, hnotA, hisB, ↓reduceDIte, Nat.add_sub_cancel_left]
    let m' : Fin 8 := eBits.symm (Function.update (eBits m) j false)
    refine Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [m']⟩, ?_⟩
    funext t_s
    simp only [frsCodeword, Polynomial.eval_add, v_msg, polynomial_eval_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hjj : j' = j
    · subst hjj
      have h0 : (g j').eval (γ ^ t_s.val * α i) = 0 := hfg_van ⟨3 + j'.val, by omega⟩ i hi t_s
      simp only [m', Equiv.apply_symm_apply, Function.update_self, Bool.false_eq_true, ↓reduceIte,
        Polynomial.eval_zero]
      split_ifs
      · exact h0.symm
      · simp
    · simp [m', Function.update_of_ne hjj]
  -- On C_grp m, f_br + v_msg m = u_msg m
  have hbridge_eq : ∀ (m : Fin 8) (i : Fin n), i ∈ C_grp m →
      frsCodeword (s := s) γ α (f_br.val + v_msg m) i = frsCodeword (s := s) γ α (u_msg m) i := by
    intro m i hi
    funext t_s
    have hi_all : i ∈ C_all := Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hi⟩
    have hev := hf_br_eval i hi_all t_s
    have hex : ∃ m' : Fin 8, i ∈ C_grp m' := ⟨m, hi⟩
    have hch : Classical.choose hex = m := by
      by_contra hne
      exact Finset.disjoint_left.mp (hGrp_disj _ _ (by intro hEq; exact hne (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega))))
        (Classical.choose_spec hex) hi
    simp only [target, dif_pos hex, hch, Polynomial.eval_sub] at hev
    simp only [frsCodeword, Polynomial.eval_add, hev]; ring
  have hC_self : ∀ (m : Fin 8) (i : Fin n), i ∈ C_grp m →
      frsCodeword (s := s) γ α (u_msg m) i ∈ Slist i := by
    intro m i hi
    have hex : ∃ idx : Fin 14, i ∈ Grp idx := ⟨⟨6 + m.val, by omega⟩, hi⟩
    have hch : Classical.choose hex = ⟨6 + m.val, by omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hi
    simp only [Slist, dif_pos hex, hch, show ¬ (6 + m.val < 3) by omega, show ¬ (6 + m.val < 6) by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left]
    split_ifs <;> simp
  let backM (m : Fin 8) (d : Fin 3) : Fin 8 := ⟨(m.val + 8 - (d.val + 1)) % 8, Nat.mod_lt _ (by norm_num)⟩
  have hshift_back : ∀ (m : Fin 8) (d : Fin 3), shiftM (backM m d) (d.val + 1) = m := by decide
  have hback_inj : ∀ m : Fin 8, Function.Injective (backM m) := by
    intro m d₁ d₂ h; have hdec : ∀ m₀ : Fin 8, ∀ a b : Fin 3, backM m₀ a = backM m₀ b → a = b := by decide
    exact hdec m d₁ d₂ h
  have hback_ne : ∀ (m : Fin 8) (d : Fin 3), backM m d ≠ m := by decide
  have hC1_back : ∀ (m : Fin 8) (d : Fin 3) (i : Fin n), i ∈ C1 (backM m d) →
      frsCodeword (s := s) γ α (u_msg m) i ∈ Slist i := by
    intro m d i hi
    have hiC := hC1_sub _ hi
    have hex : ∃ idx : Fin 14, i ∈ Grp idx := ⟨⟨6 + (backM m d).val, by omega⟩, hiC⟩
    have hch : Classical.choose hex = ⟨6 + (backM m d).val, by omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hiC
    simp only [Slist, dif_pos hex, hch, show ¬ (6 + (backM m d).val < 3) by omega,
      show ¬ (6 + (backM m d).val < 6) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, hi, ↓reduceIte]
    fin_cases d
    · have h1 := hshift_back m 0; simp at h1; simp [h1]
    · have h1 := hshift_back m 1; simp at h1; simp [h1]
    · have h1 := hshift_back m 2; simp at h1; simp [h1]
  have hC2_back : ∀ (m : Fin 8) (d : Fin 3) (i : Fin n), i ∈ C2 (backM m d) →
      frsCodeword (s := s) γ α (f_br.val + v_msg m) i ∈ Slist i := by
    intro m d i hi
    have hiC := hC2_sub _ hi
    have hnotC1 := Finset.disjoint_right.mp (hC12_disj _) hi
    have hex : ∃ idx : Fin 14, i ∈ Grp idx := ⟨⟨6 + (backM m d).val, by omega⟩, hiC⟩
    have hch : Classical.choose hex = ⟨6 + (backM m d).val, by omega⟩ := by
      by_contra hne; exact Finset.disjoint_left.mp (hGrp_disj _ _ hne) (Classical.choose_spec hex) hiC
    simp only [Slist, dif_pos hex, hch, show ¬ (6 + (backM m d).val < 3) by omega,
      show ¬ (6 + (backM m d).val < 6) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, hnotC1, hi, ↓reduceIte]
    fin_cases d
    · have h1 := hshift_back m 0; simp at h1; simp [h1]
    · have h1 := hshift_back m 1; simp at h1; simp [h1]
    · have h1 := hshift_back m 2; simp at h1; simp [h1]
  -- Count hits for every message in Mset!
  let Mset : Finset (Polynomial F) := Finset.univ.image msg
  have hMset_card : Mset.card = 16 := by
    rw [Finset.card_image_of_injective _ hmsg_inj, Finset.card_univ, Fintype.card_fin]
  have hMset_hits : ∀ f_p ∈ Mset, H ≤ frsHitCount (frsCodeword (s := s) γ α f_p) Slist := by
    intro f_p hf_p
    rcases Finset.mem_image.mp hf_p with ⟨idx, _, rfl⟩
    let hitSet := Finset.univ.filter fun i : Fin n => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i
    have hR_sub : (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ S_rem i) ⊆
        R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiR, hmem⟩
      have hnotU : ¬ ∃ r : Fin 14, i ∈ Grp r := fun ⟨r, hr⟩ =>
        (Finset.mem_sdiff.mp hiR).2 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩)
      exact Finset.mem_filter.mpr ⟨hiR, by simpa [Slist, dif_neg hnotU] using hmem⟩
    have hR_ge : d_rem ≤ (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i).card :=
      le_trans (hS_rem_hits idx) (Finset.card_le_card hR_sub)
    by_cases hm : idx.val < 8
    · let m : Fin 8 := ⟨idx.val, hm⟩
      have hmsg_eq : msg idx = u_msg m := dif_pos hm
      let S1 := (Finset.univ : Finset (Fin 3)).biUnion A_grp
      let S2 := C_grp m
      let S3 := (Finset.univ : Finset (Fin 3)).biUnion fun d => C1 (backM m d)
      let S4 := R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i
      have hS1_card : S1.card = 3 * z := by
        rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hGrp_disj _ _ (by intro hEq; exact hne (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega))))]
        rw [Finset.sum_congr rfl fun j _ => hA_card j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hS4_ge : d_rem ≤ S4.card := hR_ge
      have hS3_card : S3.card = 3 * (z₂ / 2) := by
        rw [Finset.card_biUnion (fun d₁ _ d₂ _ hne => Finset.disjoint_left.mpr fun i hi1 hi2 =>
          Finset.disjoint_left.mp (hGrp_disj ⟨6 + (backM m d₁).val, by omega⟩ ⟨6 + (backM m d₂).val, by omega⟩
            (by intro hEq; exact hne (hback_inj m (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)))))
            (hC1_sub _ hi1) (hC1_sub _ hi2))]
        simp [hC1_card]
      have hS1_sub : S1 ⊆ hitSet := fun i hi => by
        rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hu_on_A m j i hj⟩
      have hS2_sub : S2 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hC_self m i hi⟩
      have hS3_sub : S3 ⊆ hitSet := fun i hi => by
        rcases Finset.mem_biUnion.mp hi with ⟨d, _, hd⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hC1_back m d i hd⟩
      have hS4_sub : S4 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
        rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hGrp_disj ⟨j.val, by omega⟩ ⟨6 + m.val, by omega⟩
          (by intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega)) hj hi2
      have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun i hi12 hi3 => by
        rcases Finset.mem_biUnion.mp hi3 with ⟨d, _, hd⟩
        have hiC := hC1_sub _ hd
        rcases Finset.mem_union.mp hi12 with hi1 | hi2
        · rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
          exact Finset.disjoint_left.mp (hGrp_disj ⟨j.val, by omega⟩ ⟨6 + (backM m d).val, by omega⟩
            (by intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega)) hj hiC
        · exact Finset.disjoint_left.mp (hGrp_disj ⟨6 + m.val, by omega⟩ ⟨6 + (backM m d).val, by omega⟩
            (by intro hEq; exact (hback_ne m d).symm (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)))) hi2 hiC
      have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun i hi123 hi4 => by
        have hnotU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi4).1).2
        rcases Finset.mem_union.mp hi123 with hi12 | hi3
        · rcases Finset.mem_union.mp hi12 with hi1 | hi2
          · rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
            exact hnotU (Finset.mem_biUnion.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, hj⟩)
          · exact hnotU (Finset.mem_biUnion.mpr ⟨⟨6 + m.val, by omega⟩, Finset.mem_univ _, hi2⟩)
        · rcases Finset.mem_biUnion.mp hi3 with ⟨d, _, hd⟩
          exact hnotU (Finset.mem_biUnion.mpr ⟨⟨6 + (backM m d).val, by omega⟩, Finset.mem_univ _, hC1_sub _ hd⟩)
      have hcard := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub) hS4_sub)
      rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
        Finset.card_union_of_disjoint hd12, hS1_card, hC_card m, hS3_card] at hcard
      change H ≤ hitSet.card; dsimp only [H, d_rem] at hR_ge ⊢; omega
    · let m : Fin 8 := ⟨idx.val - 8, by omega⟩
      have hmsg_eq : msg idx = f_br.val + v_msg m := dif_neg hm
      let S1 := (Finset.univ : Finset (Fin 3)).biUnion B_grp
      let S2 := C_grp m
      let S3 := (Finset.univ : Finset (Fin 3)).biUnion fun d => C2 (backM m d)
      let S4 := R_blocks.filter fun i => frsCodeword (s := s) γ α (msg idx) i ∈ Slist i
      have hS1_card : S1.card = 3 * z := by
        rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hGrp_disj _ _ (by intro hEq; exact hne (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega))))]
        rw [Finset.sum_congr rfl fun j _ => hB_card j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hS4_ge : d_rem ≤ S4.card := hR_ge
      have hS3_card : S3.card = 3 * (z₂ / 2) := by
        rw [Finset.card_biUnion (fun d₁ _ d₂ _ hne => Finset.disjoint_left.mpr fun i hi1 hi2 =>
          Finset.disjoint_left.mp (hGrp_disj ⟨6 + (backM m d₁).val, by omega⟩ ⟨6 + (backM m d₂).val, by omega⟩
            (by intro hEq; exact hne (hback_inj m (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)))))
            (hC2_sub _ hi1) (hC2_sub _ hi2))]
        simp [hC2_card]
      have hS1_sub : S1 ⊆ hitSet := fun i hi => by
        rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hv_on_B m j i hj⟩
      have hS2_sub : S2 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq, hbridge_eq m i hi]; exact hC_self m i hi⟩
      have hS3_sub : S3 ⊆ hitSet := fun i hi => by
        rcases Finset.mem_biUnion.mp hi with ⟨d, _, hd⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmsg_eq]; exact hC2_back m d i hd⟩
      have hS4_sub : S4 ⊆ hitSet := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
        rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hGrp_disj ⟨3 + j.val, by omega⟩ ⟨6 + m.val, by omega⟩
          (by intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega)) hj hi2
      have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun i hi12 hi3 => by
        rcases Finset.mem_biUnion.mp hi3 with ⟨d, _, hd⟩
        have hiC := hC2_sub _ hd
        rcases Finset.mem_union.mp hi12 with hi1 | hi2
        · rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
          exact Finset.disjoint_left.mp (hGrp_disj ⟨3 + j.val, by omega⟩ ⟨6 + (backM m d).val, by omega⟩
            (by intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega)) hj hiC
        · exact Finset.disjoint_left.mp (hGrp_disj ⟨6 + m.val, by omega⟩ ⟨6 + (backM m d).val, by omega⟩
            (by intro hEq; exact (hback_ne m d).symm (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)))) hi2 hiC
      have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun i hi123 hi4 => by
        have hnotU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi4).1).2
        rcases Finset.mem_union.mp hi123 with hi12 | hi3
        · rcases Finset.mem_union.mp hi12 with hi1 | hi2
          · rcases Finset.mem_biUnion.mp hi1 with ⟨j, _, hj⟩
            exact hnotU (Finset.mem_biUnion.mpr ⟨⟨3 + j.val, by omega⟩, Finset.mem_univ _, hj⟩)
          · exact hnotU (Finset.mem_biUnion.mpr ⟨⟨6 + m.val, by omega⟩, Finset.mem_univ _, hi2⟩)
        · rcases Finset.mem_biUnion.mp hi3 with ⟨d, _, hd⟩
          exact hnotU (Finset.mem_biUnion.mpr ⟨⟨6 + (backM m d).val, by omega⟩, Finset.mem_univ _, hC2_sub _ hd⟩)
      have hcard := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub) hS4_sub)
      rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
        Finset.card_union_of_disjoint hd12, hS1_card, hC_card m, hS3_card] at hcard
      change H ≤ hitSet.card; dsimp only [H, d_rem] at hR_ge ⊢; omega
  exact not_isFRSListRecoverable_of_hits (by norm_num) Slist hSlist_card Mset hMset_card
    (fun f_p hf_p => by rcases Finset.mem_image.mp hf_p with ⟨idx, _, rfl⟩; exact hmsg_deg idx)
    hMset_hits hHn (le_of_eq (div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hV.hn))).symm)

/-- **Theorem 6 (`thm:converses-2a`), Part 2 (Case `(4, 2)` Piecewise Converse eq. (18) and Strict Disproof on `(0, 1/6)`)**. -/
theorem theorem_converses_42 (R : ℝ) (hR0 : 0 < R) (hR_lt : R < 1 / 6) :
    (R ≤ 1 / 7 → rhoStar R 4 2 ≤ 3 / 4 - 25 / 16 * R) ∧
    (1 / 7 ≤ R → rhoStar R 4 2 ≤ 11 / 16 - 9 / 8 * R) ∧
    rhoStar R 4 2 < Phi 4 2 R := by
  have hrho_of_Hlb : ∀ (U : ℝ), 0 ≤ U →
      (∀ n : ℕ, 1 ≤ n → ∀ z : ℕ, R * (n : ℝ) - 3 < (z : ℝ) → (z : ℝ) ≤ R * (n : ℝ) →
        let c_bud := min z (n - 6 * z)
        let z₂ := c_bud / 8
        let n' := n - 6 * z - 8 * z₂
        let H := 3 * z + z₂ + 3 * (z₂ / 2) + n' / 4
        (1 - U) * (n : ℝ) - 25 ≤ (H : ℝ)) →
      rhoStar R 4 2 ≤ U := by
    intro U hU0 hHlb
    apply rhoStar_le_of_asymptotic_not_LR hR0 (by linarith) hU0 (by norm_num : 1 ≤ 7)
    intro s hs ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (5 / R)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (25 / ε)
    refine ⟨max (max N₁ N₂) 10, fun n hn F _ _ _ γ α hV => ?_⟩
    let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
    let z := k / s - 1
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hRn5 : 5 < R * (n : ℝ) := by
      have h1 : (5 : ℝ) / R < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast (by omega : N₁ ≤ n))
      have := (div_lt_iff₀ hR0).mp h1; linarith
    obtain ⟨hks1, hz_ge, hz_le⟩ := z_bounds_of_floor R hR0 s n (by omega) hRn5
    have h6z : 6 * z ≤ n := by
      have : (6 * z : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    let c_bud := min z (n - 6 * z)
    let z₂ := c_bud / 8
    let n' := n - 6 * z - 8 * z₂
    let H := 3 * z + z₂ + 3 * (z₂ / 2) + n' / 4
    have hHn : H ≤ n := by dsimp only [H, n', z₂, c_bud]; omega
    have hnot := symmetric_bridge_42_finite hs F γ α hV hks1 h6z hHn
    intro hLR; apply hnot
    have hH_ge := hHlb n (by omega) z hz_ge hz_le
    have hle : ((n - H : ℕ) : ℝ) / (n : ℝ) ≤ U + ε := by
      rw [div_le_iff₀ hn_r, Nat.cast_sub hHn]
      have h25_lt : 25 < ε * (n : ℝ) := by
        have h1 : 25 / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast (by omega : N₂ ≤ n))
        have := (div_lt_iff₀ hε).mp h1; linarith
      linarith
    intro Slist hSlist Mset hMdeg hMmiss
    exact hLR Slist hSlist Mset hMdeg fun f hf =>
      le_trans (hMmiss f hf) (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))
  have h1 : R ≤ 1 / 7 → rhoStar R 4 2 ≤ 3 / 4 - 25 / 16 * R := by
    intro hR1
    apply hrho_of_Hlb (3 / 4 - 25 / 16 * R) (by linarith)
    intro n _ z hz_ge hz_le c_bud z₂ n' H
    have h6z : 6 * z ≤ n := by
      have : ((6 * z : ℕ) : ℝ) ≤ (n : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
      exact_mod_cast this
    have h7z : 7 * z ≤ n := by
      have : ((7 * z : ℕ) : ℝ) ≤ (n : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
      exact_mod_cast this
    have hc_eq : c_bud = z := min_eq_left (by omega)
    have hz2_ge : (z : ℝ) / 8 - 1 < (z₂ : ℝ) := by
      have h1 : z < 8 * (z₂ + 1) := by dsimp only [z₂]; rw [hc_eq]; omega
      have h2 : (z : ℝ) < 8 * ((z₂ : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hz2_le : 8 * z₂ ≤ z := by dsimp only [z₂]; rw [hc_eq]; omega
    have hH_cast : 3 * (z : ℝ) + (5 / 2 : ℝ) * (z₂ : ℝ) - 3 +
        ((n : ℝ) - 6 * (z : ℝ) - 8 * (z₂ : ℝ)) / 4 - 1 ≤ (H : ℝ) := by
      have hn'_cast : (n' : ℝ) = (n : ℝ) - 6 * (z : ℝ) - 8 * (z₂ : ℝ) := by
        dsimp only [n']
        rw [Nat.cast_sub (by omega : 8 * z₂ ≤ n - 6 * z), Nat.cast_sub h6z]; push_cast; ring
      have hz2_div : (z₂ : ℝ) / 2 - 1 ≤ ((z₂ / 2 : ℕ) : ℝ) := by
        have h1 : z₂ < 2 * (z₂ / 2 + 1) := by omega
        have h2 : (z₂ : ℝ) < 2 * (((z₂ / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        linarith
      have hn'_div : (n' : ℝ) / 4 - 1 ≤ ((n' / 4 : ℕ) : ℝ) := by
        have h1 : n' < 4 * (n' / 4 + 1) := by omega
        have h2 : (n' : ℝ) < 4 * (((n' / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        linarith
      have hH_eq : (H : ℝ) = 3 * (z : ℝ) + (z₂ : ℝ) + 3 * ((z₂ / 2 : ℕ) : ℝ) + ((n' / 4 : ℕ) : ℝ) := by
        dsimp only [H]; push_cast; ring
      rw [hH_eq, ← hn'_cast]; linarith
    -- 3z + (5/2) z₂ + (n - 6z - 8z₂)/4 = n/4 + (3/2) z + (1/2) z₂ ≥ n/4 + (25/16) z - 1/2
    linarith
  have h2 : 1 / 7 ≤ R → rhoStar R 4 2 ≤ 11 / 16 - 9 / 8 * R := by
    intro hR1
    apply hrho_of_Hlb (11 / 16 - 9 / 8 * R) (by linarith)
    intro n _ z hz_ge hz_le c_bud z₂ n' H
    have h6z : 6 * z ≤ n := by
      have : ((6 * z : ℕ) : ℝ) ≤ (n : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
      exact_mod_cast this
    have hc_ge : (n : ℝ) - 6 * R * (n : ℝ) - 3 ≤ (c_bud : ℝ) := by
      dsimp only [c_bud]; rw [Nat.cast_min, Nat.cast_sub h6z]
      push_cast; exact le_min (by nlinarith) (by nlinarith)
    have hz2_ge : (c_bud : ℝ) / 8 - 1 < (z₂ : ℝ) := by
      have h1 : c_bud < 8 * (z₂ + 1) := by dsimp only [z₂]; omega
      have h2 : (c_bud : ℝ) < 8 * ((z₂ : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hH_cast : 3 * (z : ℝ) + (5 / 2 : ℝ) * (z₂ : ℝ) - 3 ≤ (H : ℝ) := by
      have h1 : 3 * z + z₂ + 3 * (z₂ / 2) ≤ H := Nat.le_add_right _ _
      have h2 : 3 * (z : ℝ) + (z₂ : ℝ) + 3 * ((z₂ / 2 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast h1
      have hz2_div : (z₂ : ℝ) / 2 - 1 ≤ ((z₂ / 2 : ℕ) : ℝ) := by
        have h1' : z₂ < 2 * (z₂ / 2 + 1) := by omega
        have h2' : (z₂ : ℝ) < 2 * (((z₂ / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h1'
        linarith
      linarith
    -- 3z + (5/2) z₂ ≥ 3(Rn - 3) + (5/16)(n - 6Rn - 3) - 5/2 = (5/16 + 9/8 R) n - ...
    linarith
  refine ⟨h1, h2, ?_⟩
  have hPhi : Phi 4 2 R = 3 / 4 - 3 / 2 * R := by unfold Phi; norm_num; ring
  rw [hPhi]
  by_cases h17 : R ≤ 1 / 7
  · exact lt_of_le_of_lt (h1 h17) (by linarith)
  · exact lt_of_le_of_lt (h2 (le_of_lt (not_le.mp h17))) (by linarith)

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
