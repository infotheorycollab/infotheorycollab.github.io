import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import Lean.Util.CollectAxioms

/-! Finite reception marks for Channels A, I, and B and their exact marginal laws. -/

noncomputable section

open scoped BigOperators
open Set Finset

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 1. Pointwise-Coupled Channels and Full Stochastic Dominance -/

/-- Build an `MprChannel N` from a finite probability space `(Ω, w)` and a deterministic
    reception map `rec : Ω → Finset (Fin N) → Finset (Fin N)` with `rec ω S ⊆ S`. -/
def mprOfPointwise {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (rec : Ω → Finset (Fin N) → Finset (Fin N))
    (hsub : ∀ ω S, rec ω S ⊆ S) : MprChannel N where
  q S R := ∑ ω ∈ Finset.univ.filter (fun ω => rec ω S = R), w ω
  nonneg S R := Finset.sum_nonneg fun ω _ => hw ω
  support S R hnot := by
    apply Finset.sum_eq_zero; intro ω hω
    have heq := (Finset.mem_filter.mp hω).2
    exact absurd (heq ▸ hsub ω S) hnot
  sum_one S := by
    rw [← Finset.sum_biUnion]
    · have huniv : S.powerset.biUnion (fun R => Finset.univ.filter (fun ω => rec ω S = R)) =
          Finset.univ := by
        ext ω; simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        exact ⟨rec ω S, hsub ω S, rfl⟩
      rw [huniv, hsum]
    · intro R₁ _ R₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro ω h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)

/-- Marginal of a pointwise-coupled channel equals `∑_{ω : i ∈ rec ω S} w ω`. -/
lemma mprOfPointwise_marginal {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (rec : Ω → Finset (Fin N) → Finset (Fin N))
    (hsub : ∀ ω S, rec ω S ⊆ S) (S : Finset (Fin N)) (i : Fin N) :
    (mprOfPointwise w hw hsum rec hsub).marginal S i =
      ∑ ω ∈ Finset.univ.filter (fun ω => i ∈ rec ω S), w ω := by
  unfold MprChannel.marginal mprOfPointwise
  dsimp only
  rw [← Finset.sum_biUnion]
  · congr 1; ext ω
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨R, ⟨_, hiR⟩, rfl⟩; exact hiR
    · intro hi; exact ⟨rec ω S, ⟨hsub ω S, hi⟩, rfl⟩
  · intro R₁ _ R₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro ω h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- **Pointwise monotonicity implies Full Sample-Path Stochastic Dominance:**
    If `rec ω S' ∩ S ⊆ rec ω S` for all `ω` and `S ⊆ S'`, then `mprOfPointwise` satisfies
    `FullStochDom`. -/
theorem fullStochDom_of_pointwise {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (rec : Ω → Finset (Fin N) → Finset (Fin N))
    (hsub : ∀ ω S, rec ω S ⊆ S)
    (hmono : ∀ ω, ∀ ⦃S S' : Finset (Fin N)⦄, S ⊆ S' → rec ω S' ∩ S ⊆ rec ω S) :
    (mprOfPointwise w hw hsum rec hsub).FullStochDom := by
  intro S S' hSS' I hI
  unfold MprChannel.restrictedProb mprOfPointwise
  dsimp only
  have hrew : ∀ (U : Finset (Fin N)),
      ∑ R ∈ U.powerset.filter (fun R => R ∩ S ∈ I),
        ∑ ω ∈ Finset.univ.filter (fun ω => rec ω U = R), w ω =
      ∑ ω ∈ Finset.univ.filter (fun ω => rec ω U ∩ S ∈ I), w ω := by
    intro U
    rw [← Finset.sum_biUnion]
    · congr 1; ext ω
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨R, ⟨_, hRI⟩, rfl⟩; exact hRI
      · intro hRI; exact ⟨rec ω U, ⟨hsub ω U, hRI⟩, rfl⟩
    · intro R₁ _ R₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro ω h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hrew S', hrew S]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have h1 := hI.2 (rec ω S' ∩ S) hω (rec ω S) (hmono ω hSS') (hsub ω S)
    rwa [Finset.inter_eq_left.mpr (hsub ω S)]
  · intro ω _ _; exact hw ω

/-- **Pointwise channel comparison implies `StochDom`:**
    If `rec' ω S ⊆ rec ω S` for all `ω, S`, then `C'.StochDom C`. -/
theorem stochDom_of_pointwise {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (rec' rec : Ω → Finset (Fin N) → Finset (Fin N))
    (hsub' : ∀ ω S, rec' ω S ⊆ S) (hsub : ∀ ω S, rec ω S ⊆ S)
    (hle : ∀ ω S, rec' ω S ⊆ rec ω S) :
    (mprOfPointwise w hw hsum rec' hsub').StochDom (mprOfPointwise w hw hsum rec hsub) := by
  intro S I hI
  unfold MprChannel.restrictedProb mprOfPointwise
  dsimp only
  have hrew : ∀ (r : Ω → Finset (Fin N) → Finset (Fin N)) (hr : ∀ ω T, r ω T ⊆ T),
      ∑ R ∈ S.powerset.filter (fun R => R ∩ S ∈ I),
        ∑ ω ∈ Finset.univ.filter (fun ω => r ω S = R), w ω =
      ∑ ω ∈ Finset.univ.filter (fun ω => r ω S ∈ I), w ω := by
    intro r hr
    rw [← Finset.sum_biUnion]
    · congr 1; ext ω
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨R, ⟨hRS, hRI⟩, rfl⟩; rwa [Finset.inter_eq_left.mpr hRS] at hRI
      · intro hRI; exact ⟨r ω S, ⟨hr ω S, by rwa [Finset.inter_eq_left.mpr (hr ω S)]⟩, rfl⟩
    · intro R₁ _ R₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro ω h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hrew rec' hsub', hrew rec hsub]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hI.2 (rec' ω S) hω (rec ω S) (hle ω S) (hsub ω S)
  · intro ω _ _; exact hw ω

/-! ### 2. Explicit 3-User Channels `A`, `I`, `B` (Section III-A) -/

/-- Bernoulli weight on `Bool`: `true ↦ p`, `false ↦ 1 - p`. -/
def bernWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma bernWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bernWeight p b := by
  cases b <;> simp [bernWeight] <;> linarith

lemma bernWeight_sum (p : ℝ) : ∑ b : Bool, bernWeight p b = 1 := by
  simp [bernWeight]

/-- Channel A (maximally positively coupled on `{1, 2}` = users 2 and 3):
    `Ω = Bool × Bool` for `(W_1 ~ Bern(ε), U ~ Bern(q))`. -/
def channelA (q eps : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    MprChannel 3 :=
  mprOfPointwise
    (w := fun ω : Bool × Bool => bernWeight eps ω.1 * bernWeight q ω.2)
    (hw := fun ω => mul_nonneg (bernWeight_nonneg he0 he1 ω.1) (bernWeight_nonneg hq0 hq1 ω.2))
    (hsum := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, bernWeight_sum, mul_one, bernWeight_sum])
    (rec := fun ω S => S.filter (fun i =>
      if i = 0 then (S.card = 1 ∨ ω.1 = true) else ω.2 = true))
    (hsub := fun _ _ => Finset.filter_subset _ _)

/-- Channel I (independent receptions on `{1, 2}` = users 2 and 3):
    `Ω = Bool × Bool × Bool` for `(W_1 ~ Bern(ε), U_2 ~ Bern(q), U_3 ~ Bern(q))`. -/
def channelI (q eps : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    MprChannel 3 :=
  mprOfPointwise
    (w := fun ω : Bool × Bool × Bool =>
      bernWeight eps ω.1 * bernWeight q ω.2.1 * bernWeight q ω.2.2)
    (hw := fun ω => mul_nonneg (mul_nonneg (bernWeight_nonneg he0 he1 ω.1)
      (bernWeight_nonneg hq0 hq1 ω.2.1)) (bernWeight_nonneg hq0 hq1 ω.2.2))
    (hsum := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.sum_prod_type, bernWeight]
      ring)
    (rec := fun ω S => S.filter (fun i =>
      if i = 0 then (S.card = 1 ∨ ω.1 = true)
      else if i = 1 then ω.2.1 = true
      else ω.2.2 = true))
    (hsub := fun _ _ => Finset.filter_subset _ _)

/-- Channel B (maximally negatively coupled / capture on `{1, 2}` for `q ≤ 1/2`):
    `Ω = Bool × Fin 3` for `(W_1 ~ Bern(ε), V ∈ {0, 1, 2})` with weights `(q, 1 - 2q, q)`. -/
def triWeight (q : ℝ) (v : Fin 3) : ℝ :=
  if v = 0 then q else if v = 1 then 1 - 2 * q else q

lemma triWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hqh : q ≤ 1 / 2) (v : Fin 3) :
    0 ≤ triWeight q v := by
  fin_cases v <;> simp [triWeight] <;> linarith

lemma triWeight_sum (q : ℝ) : ∑ v : Fin 3, triWeight q v = 1 := by
  rw [Fin.sum_univ_three]; simp [triWeight]; ring

def channelB (q eps : ℝ) (hq0 : 0 ≤ q) (hqh : q ≤ 1 / 2) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    MprChannel 3 :=
  mprOfPointwise
    (w := fun ω : Bool × Fin 3 => bernWeight eps ω.1 * triWeight q ω.2)
    (hw := fun ω => mul_nonneg (bernWeight_nonneg he0 he1 ω.1) (triWeight_nonneg hq0 hqh ω.2))
    (hsum := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, triWeight_sum, mul_one, bernWeight_sum])
    (rec := fun ω S => S.filter (fun i =>
      if i = 0 then (S.card = 1 ∨ ω.1 = true)
      else if i = 1 then ω.2 = 0
      else ω.2 = 2))
    (hsub := fun _ _ => Finset.filter_subset _ _)

/-- Channels A, I, and B all satisfy full sample-path stochastic dominance. -/
theorem channels_AIB_fullStochDom {q eps : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqh : q ≤ 1 / 2) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    (channelA q eps hq0 hq1 he0 he1).FullStochDom ∧
    (channelI q eps hq0 hq1 he0 he1).FullStochDom ∧
    (channelB q eps hq0 hqh he0 he1).FullStochDom := by
  refine ⟨?_, ?_, ?_⟩
  · apply fullStochDom_of_pointwise
    intro ω S S' hSS' i hi
    simp only [Finset.mem_inter, Finset.mem_filter] at hi ⊢
    refine ⟨hi.2, ?_⟩
    split_ifs with h0
    · simp only [h0, ↓reduceIte] at hi
      rcases hi.1.2 with hcard | hw
      · left; have := Finset.card_le_card hSS'; have := Finset.one_le_card.mpr ⟨_, hi.2⟩; omega
      · right; exact hw
    · simpa [h0] using hi.1.2
  · apply fullStochDom_of_pointwise
    intro ω S S' hSS' i hi
    simp only [Finset.mem_inter, Finset.mem_filter] at hi ⊢
    refine ⟨hi.2, ?_⟩
    split_ifs with h0 h1
    · simp only [h0, ↓reduceIte] at hi
      rcases hi.1.2 with hcard | hw
      · left; have := Finset.card_le_card hSS'; have := Finset.one_le_card.mpr ⟨_, hi.2⟩; omega
      · right; exact hw
    · simpa [h0, h1] using hi.1.2
    · simpa [h0, h1] using hi.1.2
  · apply fullStochDom_of_pointwise
    intro ω S S' hSS' i hi
    simp only [Finset.mem_inter, Finset.mem_filter] at hi ⊢
    refine ⟨hi.2, ?_⟩
    split_ifs with h0 h1
    · simp only [h0, ↓reduceIte] at hi
      rcases hi.1.2 with hcard | hw
      · left; have := Finset.card_le_card hSS'; have := Finset.one_le_card.mpr ⟨_, hi.2⟩; omega
      · right; exact hw
    · simpa [h0, h1] using hi.1.2
    · simpa [h0, h1] using hi.1.2

/-- Exact marginals of Channels A, I, and B (proving they are identical!). -/
theorem channels_AIB_identical_marginals {q eps : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqh : q ≤ 1 / 2) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (S : Finset (Fin 3)) (i : Fin 3) :
    (channelA q eps hq0 hq1 he0 he1).marginal S i =
      (if i ∈ S then (if i = 0 then (if S.card = 1 then 1 else eps) else q) else 0) ∧
    (channelI q eps hq0 hq1 he0 he1).marginal S i =
      (if i ∈ S then (if i = 0 then (if S.card = 1 then 1 else eps) else q) else 0) ∧
    (channelB q eps hq0 hqh he0 he1).marginal S i =
      (if i ∈ S then (if i = 0 then (if S.card = 1 then 1 else eps) else q) else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold channelA
    rw [mprOfPointwise_marginal]
    by_cases hiS : i ∈ S
    · rw [if_pos hiS]
      fin_cases i
      · change (0 : Fin 3) ∈ S at hiS
        have hmem : ∀ ω : Bool × Bool,
            ((0 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true else ω.2 = true)) ↔
            (S.card = 1 ∨ ω.1 = true) := fun ω => by simp [hiS]
        change ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Bool =>
            (0 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true else ω.2 = true)),
            bernWeight eps ω.1 * bernWeight q ω.2 = if S.card = 1 then 1 else eps
        simp_rw [Finset.sum_filter, hmem]
        by_cases hc : S.card = 1
        · rw [if_pos hc]; simp [hc, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring
        · rw [if_neg hc]; simp [hc, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring
      · change (1 : Fin 3) ∈ S at hiS
        have hmem : ∀ ω : Bool × Bool,
            ((1 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true else ω.2 = true)) ↔
            (ω.2 = true) := fun ω => by simp [hiS]
        change ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Bool =>
            (1 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true else ω.2 = true)),
            bernWeight eps ω.1 * bernWeight q ω.2 = q
        simp_rw [Finset.sum_filter, hmem]
        simp [Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring
      · change (2 : Fin 3) ∈ S at hiS
        have hmem : ∀ ω : Bool × Bool,
            ((2 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true else ω.2 = true)) ↔
            (ω.2 = true) := fun ω => by simp [hiS]
        change ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Bool =>
            (2 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true else ω.2 = true)),
            bernWeight eps ω.1 * bernWeight q ω.2 = q
        simp_rw [Finset.sum_filter, hmem]
        simp [Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring
    · simp [hiS]
  · unfold channelI
    rw [mprOfPointwise_marginal]
    by_cases hiS : i ∈ S
    · rw [if_pos hiS]
      fin_cases i
      · change (0 : Fin 3) ∈ S at hiS
        have hmem : ∀ ω : Bool × Bool × Bool,
            ((0 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2.1 = true else ω.2.2 = true)) ↔
            (S.card = 1 ∨ ω.1 = true) := fun ω => by simp [hiS]
        change ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Bool × Bool =>
            (0 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2.1 = true else ω.2.2 = true)),
            bernWeight eps ω.1 * bernWeight q ω.2.1 * bernWeight q ω.2.2 =
            if S.card = 1 then 1 else eps
        simp_rw [Finset.sum_filter, hmem]
        by_cases hc : S.card = 1
        · rw [if_pos hc]; simp [hc, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight]; ring
        · rw [if_neg hc]; simp [hc, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight]; ring
      · change (1 : Fin 3) ∈ S at hiS
        have hmem : ∀ ω : Bool × Bool × Bool,
            ((1 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2.1 = true else ω.2.2 = true)) ↔
            (ω.2.1 = true) := fun ω => by simp [hiS]
        change ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Bool × Bool =>
            (1 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2.1 = true else ω.2.2 = true)),
            bernWeight eps ω.1 * bernWeight q ω.2.1 * bernWeight q ω.2.2 = q
        simp_rw [Finset.sum_filter, hmem]
        simp [Fintype.sum_prod_type, Fintype.sum_bool, bernWeight]; ring
      · change (2 : Fin 3) ∈ S at hiS
        have hmem : ∀ ω : Bool × Bool × Bool,
            ((2 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2.1 = true else ω.2.2 = true)) ↔
            (ω.2.2 = true) := fun ω => by simp [hiS]
        change ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Bool × Bool =>
            (2 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2.1 = true else ω.2.2 = true)),
            bernWeight eps ω.1 * bernWeight q ω.2.1 * bernWeight q ω.2.2 = q
        simp_rw [Finset.sum_filter, hmem]
        simp [Fintype.sum_prod_type, Fintype.sum_bool, bernWeight]; ring
    · simp [hiS]
  · unfold channelB
    rw [mprOfPointwise_marginal]
    by_cases hiS : i ∈ S
    · rw [if_pos hiS]
      fin_cases i
      · change (0 : Fin 3) ∈ S at hiS
        have hmem : ∀ ω : Bool × Fin 3,
            ((0 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2 = 0 else ω.2 = 2)) ↔
            (S.card = 1 ∨ ω.1 = true) := fun ω => by simp [hiS]
        change ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Fin 3 =>
            (0 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2 = 0 else ω.2 = 2)),
            bernWeight eps ω.1 * triWeight q ω.2 = if S.card = 1 then 1 else eps
        simp_rw [Finset.sum_filter, hmem]
        by_cases hc : S.card = 1
        · rw [if_pos hc]; simp [hc, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, bernWeight, triWeight]; ring
        · rw [if_neg hc]; simp [hc, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, bernWeight, triWeight]; ring
      · change (1 : Fin 3) ∈ S at hiS
        have hmem : ∀ ω : Bool × Fin 3,
            ((1 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2 = 0 else ω.2 = 2)) ↔
            (ω.2 = 0) := fun ω => by simp [hiS]
        change ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Fin 3 =>
            (1 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2 = 0 else ω.2 = 2)),
            bernWeight eps ω.1 * triWeight q ω.2 = q
        simp_rw [Finset.sum_filter, hmem]
        simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, bernWeight, triWeight]; ring
      · change (2 : Fin 3) ∈ S at hiS
        have hmem : ∀ ω : Bool × Fin 3,
            ((2 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2 = 0 else ω.2 = 2)) ↔
            (ω.2 = 2) := fun ω => by simp [hiS]
        change ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Fin 3 =>
            (2 : Fin 3) ∈ S.filter (fun j => if j = 0 then S.card = 1 ∨ ω.1 = true
              else if j = 1 then ω.2 = 0 else ω.2 = 2)),
            bernWeight eps ω.1 * triWeight q ω.2 = q
        simp_rw [Finset.sum_filter, hmem]
        simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, bernWeight, triWeight]; ring
    · simp [hiS]

open Lean Elab Command in
run_cmd do
  for n in [``mprOfPointwise_marginal,
      ``fullStochDom_of_pointwise,
      ``stochDom_of_pointwise,
      ``bernWeight_nonneg,
      ``bernWeight_sum,
      ``triWeight_nonneg,
      ``triWeight_sum,
      ``channels_AIB_fullStochDom,
      ``channels_AIB_identical_marginals] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
