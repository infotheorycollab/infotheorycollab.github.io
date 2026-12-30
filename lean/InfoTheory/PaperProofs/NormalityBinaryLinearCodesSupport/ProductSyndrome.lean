import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.General

/-!
# The two-group product check matrix: syndrome weights

The outside part of the product code is indexed by `[m] ⊔ [L] ⊔ ([m] × [L])`: a word is a triple
`(α, β, γ)` and its syndrome is `(p, q)` with `p_j = α_j + Σ_k γ_{jk}` and
`q_k = β_k + Σ_j γ_{jk}`.  The least weight of a triple with syndrome `(p, q)` is
`max(|p|, |q|)` (`syn_lower`, `decode`).
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes

/-- Weight of a vector over an arbitrary finite index type. -/
def ws {κ : Type*} [Fintype κ] (v : κ → ZMod 2) : ℕ := ∑ i, nz (v i)

theorem nz_add_le (a b : ZMod 2) : nz (a + b) ≤ nz a + nz b := by
  unfold nz; revert a b; decide

theorem nz_le_one (a : ZMod 2) : nz a ≤ 1 := by unfold nz; revert a; decide

theorem nz_add_one (a : ZMod 2) : nz (a + 1) + nz a = 1 := by unfold nz; revert a; decide

theorem nz_one : nz 1 = 1 := rfl

theorem nz_zero : nz 0 = 0 := rfl

theorem nz_eq_zero {a : ZMod 2} (h : nz a = 0) : a = 0 := by
  revert h; unfold nz; revert a; decide

theorem nz_sum_le {κ : Type*} (S : Finset κ) (f : κ → ZMod 2) :
    nz (∑ i ∈ S, f i) ≤ ∑ i ∈ S, nz (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nz]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nz_add_le _ _).trans (by omega)

section
variable {κ : Type*} [Fintype κ]

theorem ws_add_le (v w : κ → ZMod 2) : ws (v + w) ≤ ws v + ws w := by
  unfold ws; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => nz_add_le _ _

theorem ws_zero : ws (0 : κ → ZMod 2) = 0 := by simp [ws, nz]

theorem ws_le_card (v : κ → ZMod 2) : ws v ≤ Fintype.card κ := by
  unfold ws
  calc ∑ i, nz (v i) ≤ ∑ _i : κ, 1 := Finset.sum_le_sum fun i _ => nz_le_one _
    _ = Fintype.card κ := by simp

theorem ws_add_const_one (v : κ → ZMod 2) :
    ws (fun i => v i + 1) + ws v = Fintype.card κ := by
  unfold ws; rw [← Finset.sum_add_distrib]
  simp [nz_add_one]

theorem ws_eq_zero {v : κ → ZMod 2} (h : ws v = 0) : v = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
  exact nz_eq_zero this

theorem ws_pos {v : κ → ZMod 2} {i : κ} (h : v i ≠ 0) : 1 ≤ ws v := by
  unfold ws
  have : nz (v i) = 1 := by unfold nz; rw [if_neg h]
  rw [← this]
  exact Finset.single_le_sum (f := fun j => nz (v j)) (fun j _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem card_le_ws (v : κ → ZMod 2) (S : Finset κ) (h : ∀ a ∈ S, v a ≠ 0) : S.card ≤ ws v := by
  unfold ws
  calc S.card = ∑ a ∈ S, nz (v a) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun a ha => by unfold nz; rw [if_neg (h a ha)]
    _ ≤ ∑ a, nz (v a) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable [DecidableEq κ]

theorem ws_single (j : κ) : ws (Pi.single j (1 : ZMod 2)) = 1 := by
  unfold ws
  rw [Finset.sum_eq_single j]
  · simp [nz]
  · intro b _ hb; simp [Pi.single_apply, hb, nz]
  · simp

theorem ws_add_single_le (v : κ → ZMod 2) (j : κ) :
    ws (v + Pi.single j 1) ≤ ws v + 1 := (ws_add_le _ _).trans (by rw [ws_single])

theorem ws_add_single_of_ne {v : κ → ZMod 2} {j : κ} (h : v j ≠ 0) :
    ws (v + Pi.single j 1) + 1 = ws v := by
  have h1 : v j = 1 := zmod2_eq_one_of_ne_zero h
  unfold ws
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => nz (v i)) (Finset.mem_univ j)]
  have : ∑ i ∈ Finset.univ.erase j, nz ((v + Pi.single j (1 : ZMod 2) : κ → ZMod 2) i) =
      ∑ i ∈ Finset.univ.erase j, nz (v i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≠ j := Finset.ne_of_mem_erase hi
    simp [Pi.single_apply, this]
  rw [this]
  simp only [Pi.add_apply, Pi.single_eq_same, h1]
  have : nz (1 + 1) = 0 := rfl
  rw [this, nz_one]; omega

end

/-! ### Syndromes -/

variable {m L : ℕ}

/-- First syndrome component `p_j = α_j + Σ_k γ_{jk}`. -/
def synP (α : Fin m → ZMod 2) (γ : Fin m × Fin L → ZMod 2) (j : Fin m) : ZMod 2 :=
  α j + ∑ k, γ (j, k)

/-- Second syndrome component `q_k = β_k + Σ_j γ_{jk}`. -/
def synQ (β : Fin L → ZMod 2) (γ : Fin m × Fin L → ZMod 2) (k : Fin L) : ZMod 2 :=
  β k + ∑ j, γ (j, k)

theorem ws_synP_le (α : Fin m → ZMod 2) (γ : Fin m × Fin L → ZMod 2) :
    ws (synP α γ) ≤ ws α + ws γ := by
  unfold ws synP
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => (nz_add_le _ _).trans (by
    have := nz_sum_le Finset.univ (fun k => γ (j, k)); omega)

theorem ws_synQ_le (β : Fin L → ZMod 2) (γ : Fin m × Fin L → ZMod 2) :
    ws (synQ β γ) ≤ ws β + ws γ := by
  unfold ws synQ
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => (nz_add_le _ _).trans (by
    have := nz_sum_le Finset.univ (fun j => γ (j, k)); omega)

/-- Lower bound: a triple has weight at least `max(|p|, |q|)`. -/
theorem syn_lower (α : Fin m → ZMod 2) (β : Fin L → ZMod 2) (γ : Fin m × Fin L → ZMod 2) :
    max (ws (synP α γ)) (ws (synQ β γ)) ≤ ws α + ws β + ws γ := by
  have := ws_synP_le α γ; have := ws_synQ_le β γ
  exact max_le (by omega) (by omega)

theorem sum_single_pair (j : Fin m) (k : Fin L) (j' : Fin m) :
    ∑ k', (Pi.single (j, k) (1 : ZMod 2) : Fin m × Fin L → ZMod 2) (j', k') =
      (Pi.single j (1 : ZMod 2) : Fin m → ZMod 2) j' := by
  by_cases h : j' = j
  · subst h; rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  · simp [Pi.single_apply, h]

theorem sum_single_pair' (j : Fin m) (k : Fin L) (k' : Fin L) :
    ∑ j', (Pi.single (j, k) (1 : ZMod 2) : Fin m × Fin L → ZMod 2) (j', k') =
      (Pi.single k (1 : ZMod 2) : Fin L → ZMod 2) k' := by
  by_cases h : k' = k
  · subst h; rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  · simp [Pi.single_apply, h]

/-- Decoding: every syndrome `(p, q)` is reached by a triple of weight `≤ max(|p|, |q|)`. -/
theorem decode : ∀ (N : ℕ) (p : Fin m → ZMod 2) (q : Fin L → ZMod 2), ws p + ws q ≤ N →
    ∃ (α : Fin m → ZMod 2) (β : Fin L → ZMod 2) (γ : Fin m × Fin L → ZMod 2),
      synP α γ = p ∧ synQ β γ = q ∧ ws α + ws β + ws γ ≤ max (ws p) (ws q) := by
  intro N
  induction N with
  | zero =>
    intro p q h
    have hp : p = 0 := ws_eq_zero (by omega)
    have hq : q = 0 := ws_eq_zero (by omega)
    refine ⟨0, 0, 0, ?_, ?_, ?_⟩
    · funext j; simp [synP, hp]
    · funext k; simp [synQ, hq]
    · simp [ws_zero]
  | succ N ih =>
    intro p q h
    by_cases hp : ∃ j, p j ≠ 0
    · obtain ⟨j, hj⟩ := hp
      have ep := ws_add_single_of_ne hj
      by_cases hq : ∃ k, q k ≠ 0
      · obtain ⟨k, hk⟩ := hq
        have eq' := ws_add_single_of_ne hk
        obtain ⟨α, β, γ, h1, h2, h3⟩ :=
          ih (p + Pi.single j 1) (q + Pi.single k 1) (by omega)
        refine ⟨α, β, γ + Pi.single (j, k) 1, ?_, ?_, ?_⟩
        · funext j'
          have := congrFun h1 j'
          simp only [synP, Pi.add_apply, Finset.sum_add_distrib] at this ⊢
          rw [sum_single_pair, ← add_assoc, this]
          simp only [Pi.add_apply, add_assoc, ← two_mul]
          rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
        · funext k'
          have := congrFun h2 k'
          simp only [synQ, Pi.add_apply, Finset.sum_add_distrib] at this ⊢
          rw [sum_single_pair', ← add_assoc, this]
          simp only [Pi.add_apply, add_assoc, ← two_mul]
          rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
        · have := ws_add_single_le γ (j, k)
          have : max (ws (p + Pi.single j 1)) (ws (q + Pi.single k 1)) + 1 =
              max (ws p) (ws q) := by
            rw [← ep, ← eq']; omega
          omega
      · push Not at hq
        have hq0 : q = 0 := funext hq
        obtain ⟨α, β, γ, h1, h2, h3⟩ := ih (p + Pi.single j 1) q (by omega)
        refine ⟨α + Pi.single j 1, β, γ, ?_, h2, ?_⟩
        · funext j'
          have := congrFun h1 j'
          simp only [synP, Pi.add_apply] at this ⊢
          rw [add_right_comm, this, add_assoc, ← two_mul,
            show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
        · have := ws_add_single_le α j
          have hq' : ws q = 0 := by rw [hq0, ws_zero]
          rw [hq'] at h3 ⊢
          have : max (ws (p + Pi.single j 1)) 0 + 1 = max (ws p) 0 := by
            rw [← ep]; omega
          omega
    · push Not at hp
      have hp0 : p = 0 := funext hp
      have hp' : ws p = 0 := by rw [hp0, ws_zero]
      by_cases hq : ∃ k, q k ≠ 0
      · obtain ⟨k, hk⟩ := hq
        have eq' := ws_add_single_of_ne hk
        obtain ⟨α, β, γ, h1, h2, h3⟩ := ih p (q + Pi.single k 1) (by omega)
        refine ⟨α, β + Pi.single k 1, γ, h1, ?_, ?_⟩
        · funext k'
          have := congrFun h2 k'
          simp only [synQ, Pi.add_apply] at this ⊢
          rw [add_right_comm, this, add_assoc, ← two_mul,
            show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
        · have := ws_add_single_le β k
          rw [hp'] at h3 ⊢
          have : max 0 (ws (q + Pi.single k 1)) + 1 = max 0 (ws q) := by
            rw [← eq']; omega
          omega
      · push Not at hq
        have hq0 : q = 0 := funext hq
        refine ⟨0, 0, 0, ?_, ?_, ?_⟩
        · funext j; simp [synP, hp0]
        · funext k; simp [synQ, hq0]
        · simp [ws_zero]

/-- A nonzero triple with zero syndrome has weight at least `3`. -/
theorem three_le_of_syn_zero (α : Fin m → ZMod 2) (β : Fin L → ZMod 2)
    (γ : Fin m × Fin L → ZMod 2) (hP : synP α γ = 0) (hQ : synQ β γ = 0)
    (hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) : 3 ≤ ws α + ws β + ws γ := by
  -- two distinct nonzero entries of `γ` give `ws γ ≥ 2`
  have two : ∀ a b : Fin m × Fin L, a ≠ b → γ a ≠ 0 → γ b ≠ 0 → 2 ≤ ws γ := by
    intro a b hab ha hb
    unfold ws
    have h1 : nz (γ a) = 1 := by unfold nz; rw [if_neg ha]
    have h2 : nz (γ b) = 1 := by unfold nz; rw [if_neg hb]
    have : ∑ i ∈ ({a, b} : Finset _), nz (γ i) = 2 := by
      rw [Finset.sum_pair hab, h1, h2]
    rw [← this]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  -- a row/column with a nonzero entry has a second one or a nonzero `α`/`β`
  have row : ∀ j k, γ (j, k) ≠ 0 → α j ≠ 0 ∨ ∃ k', k' ≠ k ∧ γ (j, k') ≠ 0 := by
    intro j k hk
    by_contra hc; push Not at hc
    have := congrFun hP j
    simp only [synP, Pi.zero_apply, hc.1, zero_add] at this
    rw [Finset.sum_eq_single k (fun b _ hb => hc.2 b hb) (by simp)] at this
    exact hk this
  have col : ∀ j k, γ (j, k) ≠ 0 → β k ≠ 0 ∨ ∃ j', j' ≠ j ∧ γ (j', k) ≠ 0 := by
    intro j k hk
    by_contra hc; push Not at hc
    have := congrFun hQ k
    simp only [synQ, Pi.zero_apply, hc.1, zero_add] at this
    rw [Finset.sum_eq_single j (fun b _ hb => hc.2 b hb) (by simp)] at this
    exact hk this
  -- a nonzero `γ` entry
  have core : ∀ j k, γ (j, k) ≠ 0 → 3 ≤ ws α + ws β + ws γ := by
    intro j k hk
    have g1 := ws_pos (v := γ) hk
    rcases row j k hk with ha | ⟨k', hk', hg'⟩ <;> rcases col j k hk with hb | ⟨j', hj', hg''⟩
    · have := ws_pos ha; have := ws_pos hb; omega
    · have := ws_pos ha
      have := two (j, k) (j', k) (by simp [Ne.symm hj']) hk hg''; omega
    · have := ws_pos hb
      have := two (j, k) (j, k') (by simp [Ne.symm hk']) hk hg'; omega
    · have h3 := card_le_ws γ {(j, k), (j, k'), (j', k)} (by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption)
      have hc : ({(j, k), (j, k'), (j', k)} : Finset (Fin m × Fin L)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · simp [hj']; intro _; exact hk'
        · simp [Ne.symm hk', Ne.symm hj']
      omega
  rcases hne with ha | hb | hg
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    have := congrFun hP j
    simp only [synP, Pi.zero_apply] at this
    have hs : ∑ k, γ (j, k) ≠ 0 := by
      intro h0; rw [h0, add_zero] at this; exact hj this
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact core j k hk
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
    have := congrFun hQ k
    simp only [synQ, Pi.zero_apply] at this
    have hs : ∑ j, γ (j, k) ≠ 0 := by
      intro h0; rw [h0, add_zero] at this; exact hk this
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact core j k hj
  · obtain ⟨⟨j, k⟩, hjk⟩ := Function.ne_iff.1 hg
    exact core j k hjk

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
