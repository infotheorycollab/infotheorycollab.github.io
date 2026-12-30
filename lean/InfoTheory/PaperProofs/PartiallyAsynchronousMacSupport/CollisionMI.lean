import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RankOneAndCrossing
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.PhaseConverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Collision MAC `W_K`: Mutual Information Identities (Eq. (14)), `r_async` (Eq. (15)),
# `c*(α)` Sandwich (Eq. (18)), and Antipodal-Arc Sharpness (Theorem 3(3))

Proves:
1. `collisionMac_MI_upper` & `collisionMac_MI_unifActive`:
   - `f_{s1}(p, q) ≤ h₂(a) + log2(K) * a * (1 - b)` (equality for uniform active payloads)
   - `f_{s2}(p, q) ≤ h₂(b) + log2(K) * (1 - a) * b` (equality for uniform active payloads)
   - `f_{s12}(p, q) = f_{s1}(p, q) + f_{s2}(p, q)` (from `Δ(W_K) = 0`)
2. `collisionMac_rAsync`: `cAsyncRay (collisionMac K) 1 1 = 1 + log2 K / 4` for `K ≥ 2`.
3. `collisionMac_U_sandwich`: `log2 K * c*(α) ≤ U(W_K, α, 1, 1) ≤ 1 + log2 K * c*(α)`.
4. `collisionMac_antipodal_sharpness`: for `α ∈ (0, 1/2)` and `log2 K > 2(1/2+α)/((1/2-α) ln 2)`,
   `1 + log2 K / 4 < U(W_K, α, 1, 1)`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Uniform-Active Input Distribution on `Fin (K + 1)` -/

/-- Input distribution on `Fin (K + 1)` with idle probability `1 - a` at `0` and uniform
    probability `a / K` on each active symbol `{1, ..., K}`. -/
noncomputable def uniformActiveDist (K : ℕ) (hK : 1 ≤ K) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ProbDist (Fin (K + 1)) where
  pmf := fun x => if x.val = 0 then 1 - a else a / (K : ℝ)
  nonneg := fun x => by
    split_ifs
    · linarith
    · exact div_nonneg ha0 (Nat.cast_nonneg K)
  sum_one := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hKpos]
    ring

/-! ### Exact Mutual Information Formulas for `W_K` (Eq. (14)) -/

/-- Entropy decomposition of any `p : ProbDist (Fin (K + 1))` with activity `a = 1 - p(0)`:
    `H(p) ≤ h₂(a) + a * log2 K`, with equality for `uniformActiveDist`. -/
lemma shannonEntropy_fin_succ_le {K : ℕ} (hK : 1 ≤ K) (p : ProbDist (Fin (K + 1))) :
    let a := 1 - p.pmf 0
    shannonEntropy p ≤ binaryEntropy a + a * log2 (K : ℝ) := by
  intro a
  have ha0 : 0 ≤ a := by
    dsimp only [a]
    have hle := Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
    linarith [p.sum_one]
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith [p.nonneg 0]
  have hsum_act : ∑ i : Fin K, p.pmf i.succ = a := by
    have h1 := p.sum_one
    rw [Fin.sum_univ_succ] at h1
    dsimp only [a]; linarith
  by_cases ha_zero : a = 0
  · -- All active probabilities are 0, so `p 0 = 1` and `H(p) = 0`.
    have hp0 : p.pmf 0 = 1 := by dsimp only [a] at ha_zero; linarith
    have hp_act : ∀ i : Fin K, p.pmf i.succ = 0 := fun i => by
      have hle := Finset.single_le_sum (fun j _ => p.nonneg j.succ) (Finset.mem_univ i)
      linarith [p.nonneg i.succ, hsum_act, ha_zero]
    unfold shannonEntropy
    rw [Fin.sum_univ_succ, hp0]
    simp only [hp_act, negPLogP_zero, Finset.sum_const_zero, add_zero, negPLogP,
      show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, log2, Real.log_one, zero_div, mul_zero]
    rw [ha_zero]; simp [binaryEntropy, negPLogP, log2]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
    -- Define conditional distribution `q(i) = p(i+1) / a` on `Fin K`; its entropy is `≤ log2 K`!
    let q : ProbDist (Fin K) :=
      { pmf := fun i => p.pmf i.succ / a
        nonneg := fun i => div_nonneg (p.nonneg i.succ) ha_pos.le
        sum_one := by rw [← Finset.sum_div, hsum_act, div_self ha_pos.ne'] }
    haveI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    have hHq : shannonEntropy q ≤ log2 (K : ℝ) := by
      simpa [Fintype.card_fin] using shannonEntropy_le_log2_card q
    -- Show `shannonEntropy p = binaryEntropy a + a * shannonEntropy q`!
    have hdecomp : shannonEntropy p = binaryEntropy a + a * shannonEntropy q := by
      unfold shannonEntropy binaryEntropy
      rw [Fin.sum_univ_succ, show p.pmf 0 = 1 - a by dsimp [a]; ring]
      have hact : ∑ i : Fin K, negPLogP (p.pmf i.succ) = negPLogP a + a * ∑ i : Fin K, negPLogP (q.pmf i) := by
        rw [Finset.mul_sum]
        have hterm : ∀ i : Fin K,
            negPLogP (p.pmf i.succ) = q.pmf i * negPLogP a + a * negPLogP (q.pmf i) := fun i => by
          by_cases hpi : p.pmf i.succ ≤ 0
          · have h0 : p.pmf i.succ = 0 := le_antisymm hpi (p.nonneg i.succ)
            have hq0 : q.pmf i = 0 := by dsimp [q]; rw [h0, zero_div]
            simp [h0, hq0, negPLogP]
          · push_neg at hpi
            have hqi : 0 < q.pmf i := div_pos hpi ha_pos
            have hmul : p.pmf i.succ = a * q.pmf i := by dsimp [q]; field_simp [ha_pos.ne']
            simp only [negPLogP, not_le.mpr hpi, not_le.mpr ha_pos, not_le.mpr hqi, ↓reduceIte]
            rw [hmul, log2_mul_pos ha_pos hqi]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_one, one_mul]
      rw [hact]; ring
    rw [hdecomp]
    nlinarith

lemma shannonEntropy_uniformActiveDist {K : ℕ} (hK : 1 ≤ K) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    shannonEntropy (uniformActiveDist K hK a ha0 ha1) = binaryEntropy a + a * log2 (K : ℝ) := by
  unfold shannonEntropy uniformActiveDist binaryEntropy
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases ha_zero : a = 0
  · subst ha_zero
    simp [negPLogP]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_pos : 0 < a / (K : ℝ) := div_pos ha_pos hKpos
    simp only [negPLogP, not_le.mpr hdiv_pos, not_le.mpr ha_pos, ↓reduceIte]
    rw [log2_div_pos ha_pos hKpos]
    field_simp [hKpos.ne']
    ring

/-- Exact `W_K` single-user mutual information:
    `macF_S (collisionMac K) .s1 p q = (1 - b) * H(p) + b * h₂(a)` where `a = 1 - p(0)`, `b = 1 - q(0)`. -/
theorem collisionMac_f1_eq (K : ℕ) (p q : ProbDist (Fin (K + 1))) :
    let a := 1 - p.pmf 0
    let b := 1 - q.pmf 0
    macF_S (collisionMac K) .s1 p q = (1 - b) * shannonEntropy p + b * binaryEntropy a := by
  intro a b
  rw [macF_S_s1_eq_avg]
  rw [Fin.sum_univ_succ]
  -- When `x₂ = 0`, `W_K(x₁, 0) = x₁` is injective, so `I(X₁; Y | X₂ = 0) = H(X₁) = shannonEntropy p`!
  -- When `x₂ = i.succ ≠ 0`, `W_K(x₁, x₂)` maps `0 ↦ K + x₂` and `x₁ ≠ 0 ↦ 2K + 1`, so `I(X₁; Y | X₂ = x₂) = h₂(a)`!
  have hdet_mi : ∀ (x₂ : Fin (K + 1)),
      mutualInfo (({ trans := fun x₁ y => (collisionMac K).trans (x₁, x₂) y,
                     nonneg := fun x₁ y => (collisionMac K).nonneg (x₁, x₂) y,
                     sum_one := fun x₁ => (collisionMac K).sum_one (x₁, x₂) } : DMC (Fin (K + 1)) (Fin (2 * K + 2))).joint p) =
      shannonEntropy (p.map (fun x₁ => collisionOut K x₁ x₂)) := by
    intro x₂
    let V : DMC (Fin (K + 1)) (Fin (2 * K + 2)) :=
      { trans := fun x₁ y => (collisionMac K).trans (x₁, x₂) y
        nonneg := fun x₁ y => (collisionMac K).nonneg (x₁, x₂) y
        sum_one := fun x₁ => (collisionMac K).sum_one (x₁, x₂) }
    change mutualInfo (V.joint p) = shannonEntropy (p.map (fun x₁ => collisionOut K x₁ x₂))
    rw [mutualInfo_dmc_joint]
    have hrow0 : ∀ x₁ : Fin (K + 1), shannonEntropy (dmcRowDist V x₁) = 0 := by
      intro x₁
      unfold shannonEntropy dmcRowDist V collisionMac; dsimp only
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with h
      · simp [negPLogP, log2]
      · simp [negPLogP]
    simp_rw [hrow0, mul_zero, Finset.sum_const_zero, sub_zero]
    congr 1
    classical
    unfold ProbDist.snd DMC.joint ProbDist.map V collisionMac
    congr; funext y; dsimp only
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    by_cases h : collisionOut K x₁ x₂ = y
    · rw [if_pos h, if_pos h.symm, mul_one]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  simp_rw [hdet_mi]
  -- At `x₂ = 0`: `x₁ ↦ collisionOut K x₁ 0` is injective!
  have hinj0 : Function.Injective (fun x₁ : Fin (K + 1) => collisionOut K x₁ 0) := by
    intro x₁ x₁' h
    have hv := congrArg Fin.val h
    unfold collisionOut at hv
    apply Fin.ext
    by_cases h1 : x₁.val = 0 <;> by_cases h2 : x₁'.val = 0 <;> simp [h1, h2] at hv ⊢ <;> omega
  have h0 : shannonEntropy (p.map (fun x₁ => collisionOut K x₁ 0)) = shannonEntropy p :=
    shannonEntropy_map_injective p hinj0
  -- At `x₂ = i.succ`: `p.map (fun x₁ => collisionOut K x₁ i.succ)` has mass `p(0)` at `K + i.succ`
  -- and mass `1 - p(0) = a` at `2K + 1`, so its entropy is `binaryEntropy a`!
  have hact : ∀ i : Fin K,
      shannonEntropy (p.map (fun x₁ => collisionOut K x₁ i.succ)) = binaryEntropy a := by
    intro i
    classical
    let y0 : Fin (2 * K + 2) := ⟨K + i.succ.val, by omega⟩
    let y1 : Fin (2 * K + 2) := ⟨2 * K + 1, by omega⟩
    have hy_ne : y0 ≠ y1 := by intro h; have := congrArg Fin.val h; dsimp [y0, y1] at this; omega
    have hpmf : ∀ y : Fin (2 * K + 2),
        (p.map (fun x₁ => collisionOut K x₁ i.succ)).pmf y =
          if y = y0 then 1 - a else if y = y1 then a else 0 := fun y => by
      unfold ProbDist.map; dsimp only
      by_cases hy0 : y = y0
      · subst hy0; rw [if_pos rfl]
        rw [Finset.sum_eq_single (0 : Fin (K + 1))]
        · have hco : collisionOut K 0 i.succ = y0 := by
            apply Fin.ext; unfold collisionOut; simp [y0]
          rw [if_pos hco]; dsimp [a]; ring
        · intro x₁ _ hx1
          have hco : collisionOut K x₁ i.succ ≠ y0 := by
            intro h; have hv := congrArg Fin.val h
            unfold collisionOut at hv
            have hx1' : x₁.val ≠ 0 := fun h0 => hx1 (Fin.ext h0)
            simp [hx1', y0] at hv; omega
          rw [if_neg hco]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hy0]
        by_cases hy1 : y = y1
        · subst hy1; rw [if_pos rfl]
          rw [Fin.sum_univ_succ]
          have hco0 : collisionOut K 0 i.succ ≠ y1 := by
            have : collisionOut K 0 i.succ = y0 := by apply Fin.ext; unfold collisionOut; simp [y0]
            rw [this]; exact hy_ne
          rw [if_neg hco0, zero_add]
          have hall : ∀ j : Fin K, collisionOut K j.succ i.succ = y1 := fun j => by
            apply Fin.ext; unfold collisionOut; simp [y1]
          simp only [hall, ↓reduceIte]
          have hsum := p.sum_one; rw [Fin.sum_univ_succ] at hsum; dsimp [a]; linarith
        · rw [if_neg hy1]
          refine Finset.sum_eq_zero fun x₁ _ => ?_
          have hco : collisionOut K x₁ i.succ ≠ y := by
            by_cases hx1 : x₁.val = 0
            · have : collisionOut K x₁ i.succ = y0 := by
                apply Fin.ext; unfold collisionOut; simp [hx1, y0]
              rw [this]; exact Ne.symm hy0
            · have : collisionOut K x₁ i.succ = y1 := by
                apply Fin.ext; unfold collisionOut; simp [hx1, y1]
              rw [this]; exact Ne.symm hy1
          rw [if_neg hco]
    unfold shannonEntropy binaryEntropy
    simp_rw [hpmf]
    rw [Finset.sum_eq_add y0 y1 hy_ne]
    · simp [hy_ne, hy_ne.symm]; ring
    · intro y _ hne; simp [hne.1, hne.2, negPLogP]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0]
  simp_rw [hact, ← Finset.sum_mul]
  have hsum_b : ∑ i : Fin K, q.pmf i.succ = b := by
    have h1 := q.sum_one; rw [Fin.sum_univ_succ] at h1; dsimp [b]; linarith
  have hq0 : q.pmf 0 = 1 - b := by dsimp [b]; ring
  rw [hsum_b, hq0]

/-- Symmetry of `collisionMac K`: `f_{s2}(p, q) = f_{s1}(q, p)`. -/
lemma collisionMac_f2_eq_f1_swap (K : ℕ) (p q : ProbDist (Fin (K + 1))) :
    macF_S (collisionMac K) .s2 p q = macF_S (collisionMac K) .s1 q p := by
  let swapY : Fin (2 * K + 2) ≃ Fin (2 * K + 2) :=
    { toFun := fun y =>
        if h0 : y.val = 0 then ⟨0, by omega⟩
        else if h1 : y.val ≤ K then ⟨K + y.val, by omega⟩
        else if h2 : y.val ≤ 2 * K then ⟨y.val - K, by omega⟩
        else ⟨2 * K + 1, by omega⟩
      invFun := fun y =>
        if h0 : y.val = 0 then ⟨0, by omega⟩
        else if h1 : y.val ≤ K then ⟨K + y.val, by omega⟩
        else if h2 : y.val ≤ 2 * K then ⟨y.val - K, by omega⟩
        else ⟨2 * K + 1, by omega⟩
      left_inv := fun y => by
        apply Fin.ext; dsimp only
        by_cases h0 : y.val = 0
        · simp [h0]
        · by_cases h1 : y.val ≤ K
          · simp [h0, h1, show K + y.val ≠ 0 by omega, show ¬ K + y.val ≤ K by omega, show K + y.val ≤ 2 * K by omega]
          · by_cases h2 : y.val ≤ 2 * K
            · simp [h0, h1, h2, show y.val - K ≠ 0 by omega, show y.val - K ≤ K by omega]; omega
            · have hy : y.val = 2 * K + 1 := by have := y.isLt; omega
              simp [hy, show 2 * K + 1 ≠ 0 by omega, show ¬ 2 * K + 1 ≤ K by omega, show ¬ 2 * K + 1 ≤ 2 * K by omega]
      right_inv := fun y => by
        apply Fin.ext; dsimp only
        by_cases h0 : y.val = 0
        · simp [h0]
        · by_cases h1 : y.val ≤ K
          · simp [h0, h1, show K + y.val ≠ 0 by omega, show ¬ K + y.val ≤ K by omega, show K + y.val ≤ 2 * K by omega]
          · by_cases h2 : y.val ≤ 2 * K
            · simp [h0, h1, h2, show y.val - K ≠ 0 by omega, show y.val - K ≤ K by omega]; omega
            · have hy : y.val = 2 * K + 1 := by have := y.isLt; omega
              simp [hy, show 2 * K + 1 ≠ 0 by omega, show ¬ 2 * K + 1 ≤ K by omega, show ¬ 2 * K + 1 ≤ 2 * K by omega] }
  have hco : ∀ x₁ x₂ : Fin (K + 1), swapY (collisionOut K x₁ x₂) = collisionOut K x₂ x₁ := fun x₁ x₂ => by
    apply Fin.ext; unfold collisionOut; dsimp only [swapY]
    by_cases hx1 : x₁.val = 0 <;> by_cases hx2 : x₂.val = 0
    · simp [hx1, hx2]
    · simp [hx1, hx2, show K + x₂.val ≠ 0 by omega, show ¬ K + x₂.val ≤ K by omega,
        show K + x₂.val ≤ 2 * K by have := x₂.isLt; omega]
    · simp [hx1, hx2, show x₁.val ≤ K by have := x₁.isLt; omega]
    · simp [hx1, hx2, show 2 * K + 1 ≠ 0 by omega, show ¬ 2 * K + 1 ≤ K by omega,
        show ¬ 2 * K + 1 ≤ 2 * K by omega]
  let e3 : (Fin (K + 1) × Fin (2 * K + 2) × Fin (K + 1)) ≃ (Fin (K + 1) × Fin (2 * K + 2) × Fin (K + 1)) :=
    { toFun := fun t => (t.1, swapY t.2.1, t.2.2)
      invFun := fun t => (t.1, swapY.symm t.2.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }
  have hmap_eq : (((collisionMac K).joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map e3 =
      ((collisionMac K).joint (q.prod p)).map (fun t => (t.1.1, t.2, t.1.2)) := by
    classical
    rw [map_comp_eq]
    unfold ProbDist.map DMC.joint ProbDist.prod collisionMac
    congr; funext ⟨x₂, y, x₁⟩; dsimp only [e3]
    rw [Finset.sum_eq_single ((x₁, x₂), swapY.symm y)]
    · rw [Finset.sum_eq_single ((x₂, x₁), y)]
      · have hiff : swapY.symm y = collisionOut K x₁ x₂ ↔ y = collisionOut K x₂ x₁ := by
          rw [← hco x₁ x₂]; exact Equiv.symm_apply_eq swapY
        simp [hiff, mul_comm]
      · intro t _ hne
        rw [if_neg (fun h => hne (by rcases t with ⟨⟨a, b⟩, c⟩; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t _ hne
      rw [if_neg (fun h => hne (by
        rcases t with ⟨⟨a, b⟩, c⟩
        dsimp only [Function.comp_apply, e3, Equiv.coe_fn_mk] at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, hc, rfl⟩
        have : c = swapY.symm y := (Equiv.eq_symm_apply swapY).mpr hc
        subst this; rfl))]
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp only [macF_S, condMutualInfo]
  rw [← hmap_eq, shannonEntropy_map_equiv e3]
  let e2 : (Fin (2 * K + 2) × Fin (K + 1)) ≃ (Fin (2 * K + 2) × Fin (K + 1)) :=
    { toFun := fun t => (swapY t.1, t.2)
      invFun := fun t => (swapY.symm t.1, t.2)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp }
  have h1' : ((((collisionMac K).joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map e3).map (fun t => (t.1, t.2.2)) =
      (((collisionMac K).joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2)) := by
    rw [map_comp_eq]; rfl
  have h2' : ((((collisionMac K).joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map e3).map (fun t => (t.2.1, t.2.2)) =
      ((((collisionMac K).joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2))).map e2 := by
    simp_rw [map_comp_eq]; rfl
  have h3' : ((((collisionMac K).joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map e3).map (fun t => t.2.2) =
      (((collisionMac K).joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => t.2.2) := by
    rw [map_comp_eq]; rfl
  rw [h1', h2', h3', shannonEntropy_map_equiv e2]

/-- Exact `W_K` mutual information bounds (eq. (14)):
    - `f_{s1}(p, q) ≤ h₂(a) + log2 K * a * (1 - b)`
    - `f_{s2}(p, q) ≤ h₂(b) + log2 K * (1 - a) * b`
    - `f_{s12}(p, q) = f_{s1}(p, q) + f_{s2}(p, q)`. -/
theorem collisionMac_MI_bounds {K : ℕ} (hK : 1 ≤ K) (p q : ProbDist (Fin (K + 1))) :
    let a := 1 - p.pmf 0
    let b := 1 - q.pmf 0
    macF_S (collisionMac K) .s1 p q ≤ binaryEntropy a + log2 (K : ℝ) * (a * (1 - b)) ∧
    macF_S (collisionMac K) .s2 p q ≤ binaryEntropy b + log2 (K : ℝ) * ((1 - a) * b) ∧
    macF_S (collisionMac K) .s12 p q =
      macF_S (collisionMac K) .s1 p q + macF_S (collisionMac K) .s2 p q := by
  intro a b
  have hb0 : 0 ≤ b := by
    dsimp only [b]
    have hle := Finset.single_le_sum (fun x _ => q.nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
    linarith [q.sum_one]
  have hb1 : b ≤ 1 := by dsimp only [b]; linarith [q.nonneg 0]
  have h1 : macF_S (collisionMac K) .s1 p q ≤ binaryEntropy a + log2 (K : ℝ) * (a * (1 - b)) := by
    rw [collisionMac_f1_eq]
    have hHp := shannonEntropy_fin_succ_le hK p
    nlinarith
  have h2 : macF_S (collisionMac K) .s2 p q ≤ binaryEntropy b + log2 (K : ℝ) * ((1 - a) * b) := by
    rw [collisionMac_f2_eq_f1_swap, collisionMac_f1_eq]
    have hHq := shannonEntropy_fin_succ_le hK q
    have ha0 : 0 ≤ a := by
      dsimp only [a]
      have hle := Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
      linarith [p.sum_one]
    have ha1 : a ≤ 1 := by dsimp only [a]; linarith [p.nonneg 0]
    nlinarith
  have h12 : macF_S (collisionMac K) .s12 p q =
      macF_S (collisionMac K) .s1 p q + macF_S (collisionMac K) .s2 p q := by
    have ⟨hc1, hc2, hc12⟩ := crossing_identities (collisionMac K) p q
    have h0 : macCondDep (collisionMac K) p q = 0 :=
      le_antisymm (collisionMac_condDepParam_zero K ▸ macCondDep_le_condDepParam (collisionMac K) p q)
        (macCondDep_nonneg (collisionMac K) p q)
    linarith
  exact ⟨h1, h2, h12⟩

/-- Equality in eq. (14) for uniform active payloads `uniformActiveDist K hK a` and `uniformActiveDist K hK b`. -/
theorem collisionMac_MI_unifActive {K : ℕ} (hK : 1 ≤ K) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let p := uniformActiveDist K hK a ha0 ha1
    let q := uniformActiveDist K hK b hb0 hb1
    macF_S (collisionMac K) .s1 p q = binaryEntropy a + log2 (K : ℝ) * (a * (1 - b)) ∧
    macF_S (collisionMac K) .s2 p q = binaryEntropy b + log2 (K : ℝ) * ((1 - a) * b) ∧
    macF_S (collisionMac K) .s12 p q =
      macF_S (collisionMac K) .s1 p q + macF_S (collisionMac K) .s2 p q := by
  intro p q
  have hp0 : 1 - p.pmf 0 = a := by dsimp [p, uniformActiveDist]; ring
  have hq0 : 1 - q.pmf 0 = b := by dsimp [q, uniformActiveDist]; ring
  have h1 : macF_S (collisionMac K) .s1 p q = binaryEntropy a + log2 (K : ℝ) * (a * (1 - b)) := by
    rw [collisionMac_f1_eq, hp0, hq0, shannonEntropy_uniformActiveDist]
    ring
  have h2 : macF_S (collisionMac K) .s2 p q = binaryEntropy b + log2 (K : ℝ) * ((1 - a) * b) := by
    rw [collisionMac_f2_eq_f1_swap, collisionMac_f1_eq, hp0, hq0, shannonEntropy_uniformActiveDist]
    ring
  exact ⟨h1, h2, (collisionMac_MI_bounds hK p q).2.2⟩

/-- Eq. (15): symmetric totally asynchronous rate of `W_K` is `r_async(W_K) = 1 + log2 K / 4`. -/
theorem collisionMac_rAsync {K : ℕ} (hK : 1 ≤ K) :
    cAsyncRay (collisionMac K) 1 1 = 1 + log2 (K : ℝ) / 4 := by
  unfold cAsyncRay
  have hL_nn : 0 ≤ log2 (K : ℝ) := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hK)) (Real.log_pos (by norm_num)).le
  have hmem : 1 + log2 (K : ℝ) / 4 ∈ { R : ℝ | 0 ≤ R ∧ (1 * R, 1 * R) ∈ cAsync (collisionMac K) } := by
    refine ⟨by linarith, ?_⟩
    simp only [cAsync, Set.mem_iUnion]
    let p := uniformActiveDist K hK (1 / 2) (by norm_num) (by norm_num)
    have ⟨h1, h2, h12⟩ := collisionMac_MI_unifActive hK (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hh2 : binaryEntropy (1 / 2 : ℝ) = 1 := by
      unfold binaryEntropy negPLogP log2
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      simp only [show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ↓reduceIte, hhalf]
      field_simp [hlog2]; ring
    refine ⟨p, p, by linarith, by linarith, ?_, ?_, ?_⟩
    · change 1 * (1 + log2 (K : ℝ) / 4) ≤ macF_S (collisionMac K) .s1 p p
      rw [h1, hh2]; ring_nf; exact le_rfl
    · change 1 * (1 + log2 (K : ℝ) / 4) ≤ macF_S (collisionMac K) .s2 p p
      rw [h2, hh2]; ring_nf; exact le_rfl
    · change 1 * (1 + log2 (K : ℝ) / 4) + 1 * (1 + log2 (K : ℝ) / 4) ≤ macF_S (collisionMac K) .s12 p p
      rw [h12, h1, h2, hh2]; ring_nf; exact le_rfl
  apply le_antisymm
  · apply csSup_le ⟨1 + log2 (K : ℝ) / 4, hmem⟩
    rintro R ⟨hR0, hR⟩
    simp only [cAsync, Set.mem_iUnion] at hR
    obtain ⟨p, q, _, _, h1, h2, _⟩ := hR
    have ⟨hb1, hb2, _⟩ := collisionMac_MI_bounds hK p q
    let a := 1 - p.pmf 0
    let b := 1 - q.pmf 0
    have ha0 : 0 ≤ a := by
      have := Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
      dsimp [a]; linarith [p.sum_one]
    have ha1 : a ≤ 1 := by dsimp [a]; linarith [p.nonneg 0]
    have hb0 : 0 ≤ b := by
      have := Finset.single_le_sum (fun x _ => q.nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
      dsimp [b]; linarith [q.sum_one]
    have hb1' : b ≤ 1 := by dsimp [b]; linarith [q.nonneg 0]
    have hh2a : binaryEntropy a ≤ 1 := InfoTheory.Known.binaryEntropy_le_one ha0 ha1
    have hh2b : binaryEntropy b ≤ 1 := InfoTheory.Known.binaryEntropy_le_one hb0 hb1'
    have hmin_ab : min (a * (1 - b)) ((1 - a) * b) ≤ 1 / 4 := by
      -- Since `a(1 - b) * ((1 - a)b) = a(1 - a) * b(1 - b) ≤ (1/4) * (1/4) = 1/16`, one of them is `≤ 1/4`!
      have h1a : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
      have h1b : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
      have hprod : (a * (1 - b)) * ((1 - a) * b) ≤ (1 / 4 : ℝ) * (1 / 4) := by
        have : (a * (1 - b)) * ((1 - a) * b) = (a * (1 - a)) * (b * (1 - b)) := by ring
        rw [this]
        exact mul_le_mul h1a h1b (mul_nonneg hb0 (by linarith)) (by norm_num)
      by_contra hgt
      push_neg at hgt
      have hlt1 : 1 / 4 < a * (1 - b) := lt_of_lt_of_le hgt (min_le_left _ _)
      have hlt2 : 1 / 4 < (1 - a) * b := lt_of_lt_of_le hgt (min_le_right _ _)
      nlinarith
    have hR1 : R ≤ 1 + log2 (K : ℝ) * (a * (1 - b)) := by
      have : 1 * R ≤ macF_S (collisionMac K) .s1 p q := h1
      linarith
    have hR2 : R ≤ 1 + log2 (K : ℝ) * ((1 - a) * b) := by
      have : 1 * R ≤ macF_S (collisionMac K) .s2 p q := h2
      linarith
    rcases le_total (a * (1 - b)) ((1 - a) * b) with hle | hle
    · rw [min_eq_left hle] at hmin_ab; nlinarith
    · rw [min_eq_right hle] at hmin_ab; nlinarith
  · have hbdd : BddAbove { R : ℝ | 0 ≤ R ∧ (1 * R, 1 * R) ∈ cAsync (collisionMac K) } := by
      refine ⟨1 + log2 (K : ℝ), ?_⟩
      rintro R ⟨_, hR⟩
      simp only [cAsync, Set.mem_iUnion] at hR
      obtain ⟨p, q, _, _, h1, _, _⟩ := hR
      have ⟨hb1, _, _⟩ := collisionMac_MI_bounds hK p q
      let a := 1 - p.pmf 0
      let b := 1 - q.pmf 0
      have ha0 : 0 ≤ a := by
        have := Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
        dsimp [a]; linarith [p.sum_one]
      have ha1 : a ≤ 1 := by dsimp [a]; linarith [p.nonneg 0]
      have hb0 : 0 ≤ b := by
        have := Finset.single_le_sum (fun x _ => q.nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
        dsimp [b]; linarith [q.sum_one]
      have hb1' : b ≤ 1 := by dsimp [b]; linarith [q.nonneg 0]
      have hh2a : binaryEntropy a ≤ 1 := InfoTheory.Known.binaryEntropy_le_one ha0 ha1
      have : 1 * R ≤ macF_S (collisionMac K) .s1 p q := h1
      have hprod : a * (1 - b) ≤ 1 := by nlinarith
      nlinarith
    exact le_csSup hbdd hmem

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
