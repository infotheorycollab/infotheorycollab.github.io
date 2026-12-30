/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SingleEditCompat
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.UniversalIdentity

/-!
# Deterministic Left-to-Right Sparse-Edit Parser and Window Compatibility Bound

This module provides the shared deterministic parser used in both:
- Theorem 2 (Appendix A, sparse-edit Poisson–Skellam scaling converse), and
- Theorem 3 (Appendix B, uniform low-noise capacity converse).

Given `(x, y, z)` where `z : Fin N → Option Edit` specifies revealed edits, any edit vector `e`
satisfying `IsGoodUnrevealed W x z e r` (all unrevealed edits are interior at distance `≥ 4W` from
the boundary and from all other edits, and avoid `badRun1` and `badPeriod2`) is parsed
deterministically from `(x, y, z)` alone, yielding:
1. Unique recovery of the list of `(mismatch_pos, edit_type)` pairs for all unrevealed edits.
2. Each unrevealed edit of any alternative good explanation `e'` lies in the local `(2W + 1)`-bit
   single-edit compatibility set around the corresponding unrevealed edit of `e`.
3. Support-cardinality bound `|{e' | good & consistent with (x, y, z)}| ≤ ∏_j M_loc(j)`.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Problems.InsertionDeletionChannel
open scoped BigOperators

/-! ## Cumulative output lengths and `idsOutList` slicing -/

/-- Cumulative output length produced by inputs `0, ..., k - 1`. -/
def cumLen {N : ℕ} (e : Fin N → Edit) (k : ℕ) : ℕ :=
  ∑ j : Fin N, if j.val < k then editLen (e j) else 0

lemma cumLen_zero {N : ℕ} (e : Fin N → Edit) : cumLen e 0 = 0 := by
  simp [cumLen]

lemma cumLen_succ {N : ℕ} (e : Fin N → Edit) (k : ℕ) (hk : k < N) :
    cumLen e (k + 1) = cumLen e k + editLen (e ⟨k, hk⟩) := by
  unfold cumLen
  have hsplit : ∀ j : Fin N, (if j.val < k + 1 then editLen (e j) else 0) =
      (if j.val < k then editLen (e j) else 0) + (if j = ⟨k, hk⟩ then editLen (e j) else 0) := by
    intro j
    by_cases h1 : j.val < k
    · have h2 : j.val < k + 1 := by omega
      have h3 : j ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2, h3]
    · by_cases h2 : j = ⟨k, hk⟩
      · subst h2; simp
      · have h3 : ¬ j.val < k + 1 := by
          intro hlt
          apply h2; exact Fin.ext (by dsimp; omega)
        simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma cumLen_self {N : ℕ} (e : Fin N → Edit) :
    cumLen e N = ∑ j : Fin N, editLen (e j) := by
  unfold cumLen
  refine Finset.sum_congr rfl (fun j _ => if_pos j.isLt)

lemma cumLen_mono {N : ℕ} (e : Fin N → Edit) {a b : ℕ} (hab : a ≤ b) :
    cumLen e a ≤ cumLen e b := by
  unfold cumLen
  refine Finset.sum_le_sum (fun j _ => ?_)
  split_ifs <;> omega

lemma cumLen_add_of_all_keep {N : ℕ} (e : Fin N → Edit) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N)
    (hkeep : ∀ j : Fin N, a ≤ j.val → j.val < b → e j = Edit.K) :
    cumLen e b = cumLen e a + (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega) (fun j h1 h2 => hkeep j h1 (by omega))
    have h2 := cumLen_succ e (a + d) (by omega)
    have hk : e ⟨a + d, by omega⟩ = Edit.K := hkeep ⟨a + d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rw [show a + (d + 1) = (a + d) + 1 by omega, h2, hk, h1]
    simp [editLen]; omega

lemma idsOutList_length_take {N : ℕ} (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (k : ℕ) (hk : k ≤ N) :
    (idsOutList ((List.ofFn x).take k) ((List.ofFn e).take k) ((List.ofFn r).take k)).length =
      cumLen e k := by
  induction k with
  | zero => simp [idsOutList, cumLen_zero]
  | succ k ih =>
    have hk' : k < N := by omega
    have htake : ∀ {α : Type} (f : Fin N → α),
        (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, hk'⟩] := by
      intro α f
      rw [List.take_succ_eq_append_getElem (by simp [hk'])]
      simp
    rw [htake x, htake e, htake r, idsOutList_append ((List.ofFn x).take k) _ ((List.ofFn e).take k) _ ((List.ofFn r).take k) _ (by simp) (by simp),
      List.length_append, ih (by omega), cumLen_succ e k hk']
    simp [idsOutList, editOut_length]

lemma idsOutList_split_at {N : ℕ} (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (k : ℕ) (hk : k ≤ N) :
    idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) =
      idsOutList ((List.ofFn x).take k) ((List.ofFn e).take k) ((List.ofFn r).take k) ++
      idsOutList ((List.ofFn x).drop k) ((List.ofFn e).drop k) ((List.ofFn r).drop k) := by
  have h := idsOutList_append ((List.ofFn x).take k) ((List.ofFn x).drop k)
    ((List.ofFn e).take k) ((List.ofFn e).drop k)
    ((List.ofFn r).take k) ((List.ofFn r).drop k) (by simp) (by simp)
  simpa only [List.take_append_drop] using h

lemma idsOutList_getElem?_of_keep {N : ℕ} (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (k : Fin N) (hk : e k = Edit.K) :
    (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r))[cumLen e k.val]? = some (x k) := by
  rw [idsOutList_split_at x e r k.val (le_of_lt k.isLt)]
  have hlen := idsOutList_length_take x e r k.val (le_of_lt k.isLt)
  rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  have hdrop : ∀ {α : Type} (f : Fin N → α),
      (List.ofFn f).drop k.val = f k :: (List.ofFn f).drop (k.val + 1) := by
    intro α f
    have hlt : k.val < (List.ofFn f).length := by simp [k.isLt]
    rw [List.drop_eq_getElem_cons hlt]; simp
  rw [hdrop x, hdrop e, hdrop r, idsOutList, hk]
  simp [editOut]

lemma idsOutList_getElem?_of_ins_fst {N : ℕ} (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (k : Fin N) (hk : e k = Edit.I) :
    (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r))[cumLen e k.val]? = some (r k).1 := by
  rw [idsOutList_split_at x e r k.val (le_of_lt k.isLt)]
  have hlen := idsOutList_length_take x e r k.val (le_of_lt k.isLt)
  rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  have hdrop : ∀ {α : Type} (f : Fin N → α),
      (List.ofFn f).drop k.val = f k :: (List.ofFn f).drop (k.val + 1) := by
    intro α f
    have hlt : k.val < (List.ofFn f).length := by simp [k.isLt]
    rw [List.drop_eq_getElem_cons hlt]; simp
  rw [hdrop x, hdrop e, hdrop r, idsOutList, hk]
  simp [editOut]

lemma idsOutList_getElem?_of_ins_snd {N : ℕ} (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (k : Fin N) (hk : e k = Edit.I) :
    (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r))[cumLen e k.val + 1]? = some (r k).2 := by
  rw [idsOutList_split_at x e r k.val (le_of_lt k.isLt)]
  have hlen := idsOutList_length_take x e r k.val (le_of_lt k.isLt)
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
  have hdrop : ∀ {α : Type} (f : Fin N → α),
      (List.ofFn f).drop k.val = f k :: (List.ofFn f).drop (k.val + 1) := by
    intro α f
    have hlt : k.val < (List.ofFn f).length := by simp [k.isLt]
    rw [List.drop_eq_getElem_cons hlt]; simp
  rw [hdrop x, hdrop e, hdrop r, idsOutList, hk]
  simp [editOut]

/-! ## Local degeneracy events and good unrevealed realizations -/

/-- Local degeneracy event `B_j^{(1)}` (no mismatch within `W` steps of edit `j`). -/
def badRun1 {N : ℕ} (W : ℕ) (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (j : Fin N) : Prop :=
  if hj : j.val + W < N ∧ 1 ≤ W then
    match e j with
    | Edit.D => ∀ t : Fin (W + 1), x ⟨j.val + t.val, by omega⟩ = x j
    | Edit.I => (r j).1 = x j ∧ (r j).2 = x ⟨j.val + 1, by omega⟩ ∧
                ∀ t : Fin (W - 1), x ⟨j.val + 1 + t.val, by omega⟩ = x ⟨j.val + 1, by omega⟩
    | Edit.K => False
  else True

/-- Local degeneracy event `B_j^{(2)}` (period-2 post-window on `[j + W + 2, j + 2W]`). -/
def badPeriod2 {N : ℕ} (W : ℕ) (x : Fin N → Bool) (j : Fin N) : Prop :=
  if hj : j.val + 2 * W < N then
    ∀ k : Fin N, j.val + W + 2 ≤ k.val → k.val ≤ j.val + 2 * W →
      x k = x ⟨k.val - 2, by omega⟩
  else True

instance {N : ℕ} (W : ℕ) (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool) (j : Fin N) :
    Decidable (badRun1 W x e r j) := by
  unfold badRun1; split_ifs
  · cases e j <;> infer_instance
  · infer_instance

instance {N : ℕ} (W : ℕ) (x : Fin N → Bool) (j : Fin N) :
    Decidable (badPeriod2 W x j) := by
  unfold badPeriod2; split_ifs <;> infer_instance

/-- Good unrevealed realization relative to revealed-edit vector `z : Fin N → Option Edit`. -/
structure IsGoodUnrevealed {N : ℕ} (W : ℕ) (x : Fin N → Bool) (z : Fin N → Option Edit)
    (e : Fin N → Edit) (r : Fin N → Bool × Bool) : Prop where
  revealed_eq : ∀ j : Fin N, ∀ T : Edit, z j = some T → e j = T ∧ T ≠ Edit.K
  unrevealed_interior : ∀ j : Fin N, e j ≠ Edit.K → z j = none →
    4 * W ≤ j.val ∧ j.val + 4 * W < N
  unrevealed_isolated : ∀ j : Fin N, e j ≠ Edit.K → z j = none →
    ∀ j' : Fin N, j' ≠ j → e j' ≠ Edit.K → 4 * W < Int.natAbs ((j'.val : ℤ) - (j.val : ℤ))
  unrevealed_not_bad1 : ∀ j : Fin N, e j ≠ Edit.K → z j = none → ¬ badRun1 W x e r j
  unrevealed_not_bad2 : ∀ j : Fin N, e j ≠ Edit.K → z j = none → ¬ badPeriod2 W x j

/-! ## Deterministic left-to-right parser -/

/-- Test whether shift-offset `posStart` matches `x[i+1 .. i+2W]` against `y[posStart .. posStart+2W-1]`. -/
def testShiftMatch {N : ℕ} (W : ℕ) (x : Fin N → Bool) (y : List Bool) (i posStart : ℕ) : Bool :=
  (List.range (2 * W)).all (fun t =>
    if h : i + 1 + t < N then y[posStart + t]? == some (x ⟨i + 1 + t, h⟩) else false)

/-- Recursive deterministic left-to-right parser scanning from `(i, pos)`. -/
def parseFrom {N : ℕ} (W : ℕ) (x : Fin N → Bool) (y : List Bool) (z : Fin N → Option Edit) :
    ℕ → ℕ → ℕ → List (ℕ × Edit)
  | 0, _, _ => []
  | fuel + 1, i, pos =>
    if hi : i < N then
      match z ⟨i, hi⟩ with
      | some T => parseFrom W x y z fuel (i + 1) (pos + editLen T)
      | none =>
        if y[pos]? == some (x ⟨i, hi⟩) then
          parseFrom W x y z fuel (i + 1) (pos + 1)
        else if testShiftMatch W x y i pos then
          (i, Edit.D) :: parseFrom W x y z fuel (i + 1) pos
        else
          (i, Edit.I) :: parseFrom W x y z fuel (i + 1) (pos + 2)
    else []

/-- Top-level deterministic parser on `(x, y, z)`. -/
def parseEdits {N : ℕ} (W : ℕ) (x : Fin N → Bool) (y : List Bool) (z : Fin N → Option Edit) :
    List (ℕ × Edit) :=
  parseFrom W x y z N 0 0

/-- Extract the sorted list of unrevealed edit positions of `e` with `i ≤ j.val`. -/
def unrevealedListFrom {N : ℕ} (z : Fin N → Option Edit) (e : Fin N → Edit) (i : ℕ) : List (Fin N) :=
  (List.finRange N).filter (fun j => i ≤ j.val && decide (e j ≠ Edit.K ∧ z j = none))

/-- Key parser correctness theorem: for any `IsGoodUnrevealed W x z e r` with `2 ≤ W`,
`parseFrom W x y z (N - i) i (cumLen e i)` returns a list of `(m_t, T_t)` in 1-to-1 correspondence
with `unrevealedListFrom z e i`, where `j_t.val ≤ m_t < j_t.val + W` and `T_t = e j_t`. -/
lemma parseFrom_correct {N : ℕ} (W : ℕ) (hW : 2 ≤ W)
    (x : Fin N → Bool) (z : Fin N → Option Edit) (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (hgood : IsGoodUnrevealed W x z e r) :
    ∀ (k : ℕ) (i : ℕ), i + k = N →
      List.Forall₂ (fun p j => j.val ≤ p.1 ∧ p.1 < j.val + W ∧ p.2 = e j)
        (parseFrom W x (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)) z k i (cumLen e i))
        (unrevealedListFrom z e i) := by
  set y := idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hik
    cases k with
    | zero =>
      have hiN : i = N := by omega
      rw [hiN]
      have hunrev : unrevealedListFrom z e N = [] := by
        unfold unrevealedListFrom
        rw [List.filter_eq_nil_iff]
        intro j _
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hle; omega
      simp [parseFrom, hunrev]
    | succ k' =>
      have hiN : i < N := by omega
      let idx : Fin N := ⟨i, hiN⟩
      -- Case 1: `z idx = some T` (revealed edit)
      cases hz : z idx with
      | some T =>
        have hT := hgood.revealed_eq idx T hz
        have hstep : parseFrom W x y z (k' + 1) i (cumLen e i) =
            parseFrom W x y z k' (i + 1) (cumLen e (i + 1)) := by
          conv_lhs => unfold parseFrom
          rw [dif_pos hiN]; change (match z idx with | some T => _ | none => _) = _
          rw [hz, cumLen_succ e i hiN, hT.1]
        have hunrev_eq : unrevealedListFrom z e i = unrevealedListFrom z e (i + 1) := by
          unfold unrevealedListFrom
          congr 1; ext j
          by_cases hj : j.val = i
          · have hjeq : j = idx := Fin.ext hj
            subst hjeq; simp [hz]
          · simp [show (i ≤ j.val) ↔ (i + 1 ≤ j.val) by omega]
        rw [hstep, hunrev_eq]
        exact ih k' (by omega) (i + 1) (by omega)
      | none =>
        -- Case 2: `e idx = Edit.K` (keep bit!)
        by_cases heK : e idx = Edit.K
        · have hmatch : y[cumLen e i]? = some (x idx) := idsOutList_getElem?_of_keep x e r idx heK
          have hstep : parseFrom W x y z (k' + 1) i (cumLen e i) =
              parseFrom W x y z k' (i + 1) (cumLen e (i + 1)) := by
            conv_lhs => unfold parseFrom
            rw [dif_pos hiN]; change (match z idx with | some T => _ | none => _) = _
            rw [hz, hmatch, beq_self_eq_true, if_pos rfl, cumLen_succ e i hiN, heK]
            simp [editLen]
          have hunrev_eq : unrevealedListFrom z e i = unrevealedListFrom z e (i + 1) := by
            unfold unrevealedListFrom
            congr 1; ext j
            by_cases hj : j.val = i
            · have hjeq : j = idx := Fin.ext hj
              subst hjeq; simp [heK]
            · simp [show (i ≤ j.val) ↔ (i + 1 ≤ j.val) by omega]
          rw [hstep, hunrev_eq]
          exact ih k' (by omega) (i + 1) (by omega)
        · -- Case 3: `idx` is an UNREVEALED EDIT (`e idx ≠ K ∧ z idx = none`)!
          have hint : 4 * W ≤ i ∧ i + 4 * W < N := hgood.unrevealed_interior idx heK hz
          have hisol := hgood.unrevealed_isolated idx heK hz
          have hnb1 := hgood.unrevealed_not_bad1 idx heK hz
          have hnb2 := hgood.unrevealed_not_bad2 idx heK hz
          -- All positions in `(i, i + 4W]` are kept AND unrevealed (`z = none`)!
          have hkeep_after : ∀ (t : ℕ) (_ht1 : 1 ≤ t) (ht2 : t ≤ 4 * W), e ⟨i + t, by omega⟩ = Edit.K := by
            intro t ht1 ht2
            by_contra hne
            have hne_fin : (⟨i + t, by omega⟩ : Fin N) ≠ idx := fun h => by
              have h1 := congrArg Fin.val h; change i + t = i at h1; omega
            have hdist := hisol ⟨i + t, by omega⟩ hne_fin hne
            change 4 * W < Int.natAbs (((i + t : ℕ) : ℤ) - (i : ℤ)) at hdist
            omega
          have hz_after : ∀ (t : ℕ) (_ht1 : 1 ≤ t) (ht2 : t ≤ 4 * W), z ⟨i + t, by omega⟩ = none := by
            intro t ht1 ht2
            cases hzt : z ⟨i + t, by omega⟩ with
            | none => rfl
            | some T =>
              have := (hgood.revealed_eq _ T hzt)
              exact absurd (hkeep_after t ht1 ht2) (by rw [this.1]; exact this.2)
          -- There exists a mismatch `t < W` where `y[cumLen e i + t]? ≠ some (x ⟨i + t, _⟩)`!
          have hex_mis : ∃ t : ℕ, ∃ ht : t < W, y[cumLen e i + t]? ≠ some (x ⟨i + t, by omega⟩) := by
            by_contra hall
            push_neg at hall
            apply hnb1
            unfold badRun1; rw [dif_pos ⟨by dsimp [idx]; omega, by omega⟩]
            cases heT : e idx with
            | K => exact absurd heT heK
            | D =>
              have hadj : ∀ (t : ℕ) (ht : t < W), x ⟨i + t + 1, by omega⟩ = x ⟨i + t, by omega⟩ := by
                intro t ht
                have h1 := hall t ht
                have hcum : cumLen e (i + t + 1) = cumLen e i + t := by
                  have hsucc := cumLen_succ e i hiN
                  rw [heT] at hsucc; simp [editLen] at hsucc
                  have hadd := cumLen_add_of_all_keep e (a := i + 1) (b := i + t + 1) (by omega) (by omega)
                    (fun j hj1 hj2 => by
                      have h := hkeep_after (j.val - i) (by omega) (by omega)
                      convert h using 2; exact Fin.ext (by dsimp; omega))
                  omega
                have hget := idsOutList_getElem?_of_keep x e r ⟨i + t + 1, by omega⟩
                  (hkeep_after (t + 1) (by omega) (by omega))
                rw [hcum] at hget
                rw [hget] at h1
                exact Option.some.inj h1
              intro ⟨t, ht⟩
              induction t with
              | zero => rfl
              | succ t ih_t =>
                have h1 := hadj t (by omega)
                have h2 := ih_t (by omega)
                simpa [Nat.add_assoc] using h1.trans h2
            | I =>
              have h0 : (r idx).1 = x idx := by
                have h1 := hall 0 (by omega)
                have hget := idsOutList_getElem?_of_ins_fst x e r idx heT
                simp only [add_zero] at h1
                rw [hget] at h1
                exact Option.some.inj h1
              have h1_eq : (r idx).2 = x ⟨i + 1, by omega⟩ := by
                have h1 := hall 1 (by omega)
                have hget := idsOutList_getElem?_of_ins_snd x e r idx heT
                rw [hget] at h1
                exact Option.some.inj h1
              refine ⟨h0, h1_eq, fun ⟨t, ht⟩ => ?_⟩
              have hadj : ∀ (u : ℕ) (_hu1 : 1 ≤ u) (hu2 : u < W - 1), x ⟨i + 1 + u, by omega⟩ = x ⟨i + u, by omega⟩ := by
                intro u hu1 hu2
                have hm := hall (u + 1) (by omega)
                have hcum : cumLen e (i + u) = cumLen e i + u + 1 := by
                  have hsucc := cumLen_succ e i hiN
                  rw [heT] at hsucc; simp [editLen] at hsucc
                  have hadd := cumLen_add_of_all_keep e (a := i + 1) (b := i + u) (by omega) (by omega)
                    (fun j hj1 hj2 => by
                      have h := hkeep_after (j.val - i) (by omega) (by omega)
                      convert h using 2; exact Fin.ext (by dsimp; omega))
                  omega
                have hget := idsOutList_getElem?_of_keep x e r ⟨i + u, by omega⟩
                  (hkeep_after u (by omega) (by omega))
                rw [hcum] at hget
                have hidx : cumLen e i + (u + 1) = cumLen e i + u + 1 := by omega
                rw [hidx, hget] at hm
                have hfin : (⟨i + 1 + u, by omega⟩ : Fin N) = ⟨i + (u + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hfin]
                exact (Option.some.inj hm).symm
              induction t with
              | zero => rfl
              | succ t ih_t =>
                have hstep := hadj (t + 1) (by omega) (by omega)
                have hprev : x ⟨i + 1 + t, by omega⟩ = x ⟨i + 1, by omega⟩ := ih_t (by omega) hadj
                have hfin2 : (⟨i + (t + 1), by omega⟩ : Fin N) = ⟨i + 1 + t, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hfin2] at hstep
                exact hstep.trans hprev
          -- Let `t0` be the LEAST `t < W` with a mismatch!
          classical
          let t0 := Nat.find hex_mis
          have ht0_spec := Nat.find_spec hex_mis
          have ht0_lt : t0 < W := ht0_spec.1
          have ht0_mis : y[cumLen e i + t0]? ≠ some (x ⟨i + t0, by omega⟩) := ht0_spec.2
          have ht0_min : ∀ (t : ℕ) (ht : t < t0), y[cumLen e i + t]? = some (x ⟨i + t, by omega⟩) := by
            intro t ht
            by_contra hne
            exact Nat.find_min hex_mis ht ⟨by omega, hne⟩
          -- Step `parseFrom` forward `t0` matching steps from `(i, cumLen e i)` to `(i + t0, cumLen e i + t0)`!
          have hwalk : ∀ s : ℕ, s ≤ t0 →
              parseFrom W x y z (k' + 1) i (cumLen e i) =
              parseFrom W x y z (k' + 1 - s) (i + s) (cumLen e i + s) := by
            intro s hs
            induction s with
            | zero => simp
            | succ s ih_s =>
              rw [ih_s (by omega)]
              have hrem : k' + 1 - s = (k' + 1 - (s + 1)) + 1 := by omega
              rw [hrem]
              conv_lhs => unfold parseFrom
              rw [dif_pos (by omega)]
              have hzs : z ⟨i + s, by omega⟩ = none := by
                by_cases hs0 : s = 0
                · subst hs0; simpa [idx] using hz
                · exact hz_after s (by omega) (by omega)
              rw [hzs, ht0_min s (by omega), beq_self_eq_true, if_pos rfl]
              simp only [Nat.add_assoc]
          rw [hwalk t0 le_rfl]
          -- At `m = i + t0`, `y[cumLen e i + t0]? ≠ some (x m)` and `z m = none`!
          set m := i + t0
          set pos := cumLen e i + t0
          have hzm : z ⟨m, by omega⟩ = none := by
            by_cases ht00 : t0 = 0
            · simp only [m, ht00, add_zero]; exact hz
            · exact hz_after t0 (by omega) (by omega)
          have hrem_m : k' + 1 - t0 = (k' - t0) + 1 := by omega
          rw [hrem_m]
          have hbeq_false : (y[pos]? == some (x ⟨m, by omega⟩)) = false := beq_false_of_ne ht0_mis
          -- Evaluate `testShiftMatch W x y m pos`: true iff `e idx = Edit.D`!
          have hcum_after : ∀ u : ℕ, 1 ≤ u → u ≤ 4 * W →
              cumLen e (i + u) = cumLen e i + editLen (e idx) + (u - 1) := by
            intro u hu1 hu2
            have hsucc := cumLen_succ e i hiN
            have hadd := cumLen_add_of_all_keep e (a := i + 1) (b := i + u) (by omega) (by omega)
              (fun j hj1 hj2 => by
                have h := hkeep_after (j.val - i) (by omega) (by omega)
                convert h using 2; exact Fin.ext (by dsimp; omega))
            change cumLen e (i + 1) = cumLen e i + editLen (e idx) at hsucc
            omega
          have htest_iff : testShiftMatch W x y m pos = decide (e idx = Edit.D) := by
            cases heT : e idx with
            | K => exact absurd heT heK
            | D =>
              simp only [decide_true]
              unfold testShiftMatch
              rw [List.all_eq_true]
              intro t ht
              have ht_lt : t < 2 * W := List.mem_range.mp ht
              rw [dif_pos (by omega)]
              have hcum := hcum_after (t0 + 1 + t) (by omega) (by omega)
              rw [heT] at hcum; simp [editLen] at hcum
              have hget := idsOutList_getElem?_of_keep x e r ⟨m + 1 + t, by omega⟩
                (by have := hkeep_after (t0 + 1 + t) (by omega) (by omega)
                    convert this using 2; exact Fin.ext (by dsimp [m]; omega))
              have hpos_eq : cumLen e (m + 1 + t) = pos + t := by
                have h1 : cumLen e (i + (t0 + 1 + t)) = cumLen e (m + 1 + t) := by congr 1; simp only [m]; omega
                rw [h1] at hcum; simp only [pos]; omega
              rw [hpos_eq] at hget
              rw [hget]; simp
            | I =>
              simp only [reduceCtorEq, decide_false]
              -- If `testShiftMatch` were true, we'd get period 2 on `[i + W + 2, i + 2W]`, contradicting `hnb2`!
              by_contra htrue
              have hmatchD : testShiftMatch W x y m pos = true := by
                cases h : testShiftMatch W x y m pos <;> simp_all
              unfold testShiftMatch at hmatchD
              rw [List.all_eq_true] at hmatchD
              apply hnb2
              unfold badPeriod2; rw [dif_pos (by dsimp only [idx]; omega)]
              intro u hu1 hu2
              dsimp only [idx] at hu1 hu2
              -- Since `m ≤ i + W - 1` and `u ≥ i + W + 2`, we have `t := u - m - 1 ∈ [2, 2W - 1]`!
              have h1 := hmatchD (u.val - m - 1) (List.mem_range.mpr (by omega))
              rw [dif_pos (by omega)] at h1
              have h1' : y[pos + (u.val - m - 1)]? = some (x u) := by
                have := eq_of_beq h1
                have hfin : (⟨m + 1 + (u.val - m - 1), by omega⟩ : Fin N) = u := Fin.ext (by dsimp; omega)
                rwa [hfin] at this
              -- Also `e idx = I` implies `y[pos + (u - m - 1)]? = some (x ⟨u - 2, _⟩)`!
              have hcum := hcum_after (u.val - 2 - i) (by omega) (by omega)
              rw [heT] at hcum; simp [editLen] at hcum
              have hget := idsOutList_getElem?_of_keep x e r ⟨u.val - 2, by omega⟩
                (by have := hkeep_after (u.val - 2 - i) (by omega) (by omega)
                    convert this using 2; exact Fin.ext (by dsimp; omega))
              have hpos_eq : cumLen e (u.val - 2) = pos + (u.val - m - 1) := by
                have : i + (u.val - 2 - i) = u.val - 2 := by omega
                rw [this] at hcum; simp only [m, pos]; omega
              rw [hpos_eq] at hget
              rw [hget] at h1'
              exact (Option.some.inj h1').symm
          -- Next output position after `m` is `cumLen e (m + 1)` in BOTH cases (`D` and `I`)!
          have hnext_pos : (if e idx = Edit.D then pos else pos + 2) = cumLen e (m + 1) := by
            have hcum := hcum_after (t0 + 1) (by omega) (by omega)
            have hm1 : cumLen e (i + (t0 + 1)) = cumLen e (m + 1) := by congr 1
            rw [hm1] at hcum
            cases heT : e idx with
            | K => exact absurd heT heK
            | D => rw [heT] at hcum; simp [editLen, pos] at hcum ⊢; omega
            | I => rw [heT] at hcum; simp [editLen, pos] at hcum ⊢; omega
          -- Unfold one step of `parseFrom` at `m`:
          have hparse_step : parseFrom W x y z ((k' - t0) + 1) m pos =
              (m, e idx) :: parseFrom W x y z (k' - t0) (m + 1) (cumLen e (m + 1)) := by
            conv_lhs => unfold parseFrom
            rw [dif_pos (by omega)]
            simp only [hzm, hbeq_false, Bool.false_eq_true, ↓reduceIte, htest_iff]
            cases heT : e idx with
            | K => exact absurd heT heK
            | D => simp only [decide_true, ↓reduceIte]; rw [← hnext_pos, if_pos heT]
            | I => simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [← hnext_pos, if_neg (by rw [heT]; decide)]
          rw [hparse_step]
          -- Also `unrevealedListFrom z e i = idx :: unrevealedListFrom z e (m + 1)`!
          have hunrev_cons : unrevealedListFrom z e i = idx :: unrevealedListFrom z e (m + 1) := by
            unfold unrevealedListFrom
            have hsplit_fin : List.finRange N =
                ((List.finRange N).take i) ++ idx :: ((List.finRange N).drop (i + 1)) := by
              have h1 := List.take_append_drop i (List.finRange N)
              have h2 : (List.finRange N).drop i = idx :: (List.finRange N).drop (i + 1) := by
                rw [← List.cons_getElem_drop_succ (h := by simp [hiN])]
                simp [idx]
              rw [← h2]; exact h1.symm
            rw [hsplit_fin, List.filter_append, List.filter_cons, List.filter_append, List.filter_cons]
            have hleft1 : ((List.finRange N).take i).filter (fun j => i ≤ j.val && decide (e j ≠ Edit.K ∧ z j = none)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro j hj
              have hlt : j.val < i := by
                rw [List.mem_iff_getElem] at hj
                obtain ⟨a, ha, rfl⟩ := hj
                have ha_lt : a < i := by simp [List.length_take] at ha; omega
                simp [List.getElem_take, List.getElem_finRange, ha_lt]
              simp [show ¬ (i ≤ j.val) by omega]
            have hleft2 : ((List.finRange N).take i).filter (fun j => m + 1 ≤ j.val && decide (e j ≠ Edit.K ∧ z j = none)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro j hj
              have hlt : j.val < i := by
                rw [List.mem_iff_getElem] at hj
                obtain ⟨a, ha, rfl⟩ := hj
                have ha_lt : a < i := by simp [List.length_take] at ha; omega
                simp [List.getElem_take, List.getElem_finRange, ha_lt]
              simp [show ¬ (m + 1 ≤ j.val) by omega]
            have hidx1 : (i ≤ idx.val && decide (e idx ≠ Edit.K ∧ z idx = none)) = true := by
              simp [idx, heK, hz]
            have hidx2 : (m + 1 ≤ idx.val && decide (e idx ≠ Edit.K ∧ z idx = none)) = false := by
              simp [idx, m]
            have hright : ((List.finRange N).drop (i + 1)).filter (fun j => i ≤ j.val && decide (e j ≠ Edit.K ∧ z j = none)) =
                ((List.finRange N).drop (i + 1)).filter (fun j => m + 1 ≤ j.val && decide (e j ≠ Edit.K ∧ z j = none)) := by
              refine List.filter_congr (fun j hj => ?_)
              by_cases hjm : m + 1 ≤ j.val
              · simp [hjm, show i ≤ j.val by omega]
              · have hji : i + 1 ≤ j.val := by
                  rw [List.mem_iff_getElem] at hj
                  obtain ⟨a, ha, rfl⟩ := hj
                  simp [List.getElem_drop, List.getElem_finRange]
                have hkj : e j = Edit.K := by
                  have h := hkeep_after (j.val - i) (by omega) (by omega)
                  convert h using 2; exact Fin.ext (by dsimp; omega)
                simp [hkj]
            rw [hleft1, hleft2, hidx1, hidx2, hright]; simp
          rw [hunrev_cons]
          refine List.Forall₂.cons ⟨by dsimp [idx, m]; omega, by dsimp [idx, m]; omega, rfl⟩ ?_
          exact ih (k' - t0) (by omega) (m + 1) (by omega)

/-- Top-level parser correctness theorem. -/
theorem parseEdits_correct {N : ℕ} (W : ℕ) (hW : 2 ≤ W)
    (x : Fin N → Bool) (z : Fin N → Option Edit) (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (hgood : IsGoodUnrevealed W x z e r) :
    List.Forall₂ (fun p j => j.val ≤ p.1 ∧ p.1 < j.val + W ∧ p.2 = e j)
      (parseEdits W x (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)) z)
      (unrevealedListFrom z e 0) := by
  have h := parseFrom_correct W hW x z e r hgood N 0 (by omega)
  simpa [parseEdits, cumLen_zero] using h

/-! ## Local `(2W + 1)`-bit window compatibility and support-cardinality bound -/

/-- Local `(2W + 1)`-bit window of `x` centered at `j`. -/
def localWindow {N : ℕ} (W : ℕ) (x : Fin N → Bool) (j : Fin N) (hj : W ≤ j.val ∧ j.val + W < N) :
    Fin (2 * W + 1) → Bool :=
  fun t => x ⟨j.val - W + t.val, by omega⟩

/-- Local single-edit compatibility count `M_loc(j)` on the `(2W + 1)`-bit window around `j`. -/
def localCompatCount {N : ℕ} (W : ℕ) (x : Fin N → Bool) (r : Fin N → Bool × Bool)
    (T : Edit) (j : Fin N) (hj : W ≤ j.val ∧ j.val + W < N) : ℕ :=
  match T with
  | Edit.D => M_D (2 * W + 1) (localWindow W x j hj) ⟨W, by omega⟩
  | Edit.I => M_I (2 * W + 1) (localWindow W x j hj) ⟨W, by omega⟩ (r j).1 (r j).2
  | Edit.K => 1

lemma localCompatCount_pos {N : ℕ} (W : ℕ) (x : Fin N → Bool) (r : Fin N → Bool × Bool)
    (T : Edit) (j : Fin N) (hj : W ≤ j.val ∧ j.val + W < N) :
    1 ≤ localCompatCount W x r T j hj := by
  unfold localCompatCount
  cases T
  · -- `M_D ≥ 1` since center `⟨W, _⟩ ∈ delCompat`
    unfold M_D
    exact Finset.card_pos.mpr ⟨⟨W, by omega⟩, by simp [delCompat]⟩
  · exact le_rfl
  · -- `M_I ≥ 1` since center `⟨W, _⟩ ∈ insCompat`
    unfold M_I
    exact Finset.card_pos.mpr ⟨⟨W, by omega⟩, by
      simp only [insCompat, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(r j).1, (r j).2, rfl⟩⟩

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
