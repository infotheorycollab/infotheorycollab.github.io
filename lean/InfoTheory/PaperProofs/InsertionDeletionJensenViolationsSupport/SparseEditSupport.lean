/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SparseEditParser
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SkellamEntropy

/-!
# Support-Cardinality Bound from `SparseEditParser` and Conditional-Entropy Helpers

This module connects `parseEdits_correct` (from `SparseEditParser.lean`) to:
1. `card_goodUnrevealed_le_prod_localCompat`: for fixed `(x, y, z)` and any good `(e, r)`,
   the number of good edit vectors `e'` consistent with `(x, y, z)` is at most
   `∏_{j unrevealed} localCompatCount W x r (e j) j`.
2. `condEntropy_le_expected_log2_card`: general finite-alphabet conditional entropy bound
   `H(A | B) ≤ E[f(A, B)]` whenever `log₂ |supp(A | B = b)| ≤ f(a, b)` on the support.
3. `localCompatCount_eq_del_or_ins` and `E_localCompat_uniform_le_c`: under `U_N`,
   `E[log₂ M_loc(j)] ≤ c_const` for both `T = D` and `T = I`.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Problems.InsertionDeletionChannel
open scoped BigOperators Classical

/-! ## General conditional-entropy support-size bound -/

/-- General finite-alphabet bound: if `log₂ |{a' | Q(a', b) > 0}| ≤ f a b` whenever `Q(a, b) > 0`,
then `condEntropy Q ≤ ∑ p, Q.pmf p * f p.1 p.2`. -/
theorem condEntropy_le_expected_of_support {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (Q : ProbDist (α × β)) (f : α → β → ℝ)
    (hf : ∀ a b, 0 < Q.pmf (a, b) →
      Real.logb 2 ((Finset.univ.filter (fun a' : α => 0 < Q.pmf (a', b))).card : ℝ) ≤ f a b) :
    condEntropy Q ≤ ∑ p : α × β, Q.pmf p * f p.1 p.2 := by
  classical
  -- Express `condEntropy Q` as `∑ b, ∑ a, Q(a, b) * log₂(Q.snd(b) / Q(a, b))` and apply `log x ≤ x - 1`
  -- to `1 / (|S_b| * P(a | b))`, where `S_b = {a' | 0 < Q(a', b)}`!
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcond_eq : condEntropy Q =
      ∑ b : β, ∑ a : α, if Q.pmf (a, b) ≤ 0 then 0
        else Q.pmf (a, b) * Real.logb 2 (Q.snd.pmf b / Q.pmf (a, b)) := by
    unfold condEntropy shannonEntropy
    rw [Fintype.sum_prod_type_right]
    have hsnd_eq : ∑ b : β, negPLogP (Q.snd.pmf b) =
        ∑ b : β, ∑ a : α, if Q.pmf (a, b) ≤ 0 then 0 else -Q.pmf (a, b) * Real.logb 2 (Q.snd.pmf b) := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hb : Q.snd.pmf b ≤ 0
      · have hb0 : Q.snd.pmf b = 0 := le_antisymm hb (Q.snd.nonneg b)
        unfold negPLogP; rw [if_pos hb]
        symm; refine Finset.sum_eq_zero (fun a _ => ?_)
        have ha0 : Q.pmf (a, b) ≤ 0 := by
          have h1 : Q.pmf (a, b) ≤ Q.snd.pmf b := by
            change Q.pmf (a, b) ≤ ∑ a' : α, Q.pmf (a', b)
            exact Finset.single_le_sum (fun a' _ => Q.nonneg (a', b)) (Finset.mem_univ a)
          linarith
        rw [if_pos ha0]
      · have hb_pos : 0 < Q.snd.pmf b := not_le.mp hb
        unfold negPLogP; rw [if_neg hb, log2_eq_logb']
        have hsum_pos : ∑ a : α, (if Q.pmf (a, b) ≤ 0 then 0 else Q.pmf (a, b)) = Q.snd.pmf b := by
          change ∑ a : α, _ = ∑ a : α, Q.pmf (a, b)
          refine Finset.sum_congr rfl (fun a _ => ?_)
          split_ifs with ha
          · exact (le_antisymm ha (Q.nonneg (a, b))).symm
          · rfl
        calc -Q.snd.pmf b * Real.logb 2 (Q.snd.pmf b)
            = -(∑ a : α, if Q.pmf (a, b) ≤ 0 then 0 else Q.pmf (a, b)) * Real.logb 2 (Q.snd.pmf b) := by
              rw [hsum_pos]
          _ = ∑ a : α, -(if Q.pmf (a, b) ≤ 0 then 0 else Q.pmf (a, b)) * Real.logb 2 (Q.snd.pmf b) := by
              rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun a _ => by ring)
          _ = ∑ a : α, if Q.pmf (a, b) ≤ 0 then 0 else -Q.pmf (a, b) * Real.logb 2 (Q.snd.pmf b) := by
              refine Finset.sum_congr rfl (fun a _ => by split_ifs <;> ring)
    rw [hsnd_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold negPLogP
    split_ifs with ha
    · ring
    · have ha_pos : 0 < Q.pmf (a, b) := not_le.mp ha
      have hb_pos : 0 < Q.snd.pmf b := by
        have h1 : Q.pmf (a, b) ≤ Q.snd.pmf b := by
          change Q.pmf (a, b) ≤ ∑ a' : α, Q.pmf (a', b)
          exact Finset.single_le_sum (fun a' _ => Q.nonneg (a', b)) (Finset.mem_univ a)
        linarith
      rw [log2_eq_logb', Real.logb_div (ne_of_gt hb_pos) (ne_of_gt ha_pos)]; ring
  rw [hcond_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum (fun b _ => ?_)
  set S_b := Finset.univ.filter (fun a' : α => 0 < Q.pmf (a', b))
  by_cases hSb : S_b.Nonempty
  · have hcard_pos : (0 : ℝ) < (S_b.card : ℝ) := by exact_mod_cast hSb.card_pos
    have hb_pos : 0 < Q.snd.pmf b := by
      obtain ⟨a₀, ha₀⟩ := hSb
      have hpos : 0 < Q.pmf (a₀, b) := (Finset.mem_filter.mp ha₀).2
      have hle : Q.pmf (a₀, b) ≤ Q.snd.pmf b := by
        change Q.pmf (a₀, b) ≤ ∑ a' : α, Q.pmf (a', b)
        exact Finset.single_le_sum (fun a' _ => Q.nonneg (a', b)) (Finset.mem_univ a₀)
      linarith
    -- Gibbs inequality: `∑_{a ∈ S_b} Q(a, b) log₂(Q.snd(b) / Q(a, b)) ≤ Q.snd(b) log₂ |S_b|`.
    have hgibbs : ∑ a : α, (if Q.pmf (a, b) ≤ 0 then 0 else Q.pmf (a, b) * Real.logb 2 (Q.snd.pmf b / Q.pmf (a, b))) ≤
        ∑ a : α, (if Q.pmf (a, b) ≤ 0 then 0 else Q.pmf (a, b) * Real.logb 2 (S_b.card : ℝ)) := by
      -- For each `a ∈ S_b`, `Q(a,b) * log(Q.snd(b) / (|S_b| * Q(a,b))) ≤ Q.snd(b) / |S_b| - Q(a,b)`!
      have hdiff_le : ∑ a ∈ S_b, Q.pmf (a, b) * Real.log (Q.snd.pmf b / ((S_b.card : ℝ) * Q.pmf (a, b))) ≤ 0 := by
        calc ∑ a ∈ S_b, Q.pmf (a, b) * Real.log (Q.snd.pmf b / ((S_b.card : ℝ) * Q.pmf (a, b)))
            ≤ ∑ a ∈ S_b, Q.pmf (a, b) * (Q.snd.pmf b / ((S_b.card : ℝ) * Q.pmf (a, b)) - 1) := by
              refine Finset.sum_le_sum (fun a ha => ?_)
              have ha_pos : 0 < Q.pmf (a, b) := (Finset.mem_filter.mp ha).2
              exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (le_of_lt ha_pos)
          _ = ∑ a ∈ S_b, (Q.snd.pmf b / (S_b.card : ℝ) - Q.pmf (a, b)) := by
              refine Finset.sum_congr rfl (fun a ha => ?_)
              have ha_pos : 0 < Q.pmf (a, b) := (Finset.mem_filter.mp ha).2
              field_simp [ne_of_gt ha_pos, ne_of_gt hcard_pos]
          _ = Q.snd.pmf b - ∑ a ∈ S_b, Q.pmf (a, b) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hcard_pos)]
          _ = 0 := by
              have hsum_Sb : ∑ a ∈ S_b, Q.pmf (a, b) = Q.snd.pmf b := by
                change ∑ a ∈ S_b, Q.pmf (a, b) = ∑ a : α, Q.pmf (a, b)
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl (fun a _ => ?_)
                split_ifs with ha
                · rfl
                · exact (le_antisymm (not_lt.mp ha) (Q.nonneg (a, b))).symm
              linarith
      -- Rewrite LHS and RHS as sums over `S_b` and divide `hdiff_le` by `Real.log 2`.
      have hL : ∑ a : α, (if Q.pmf (a, b) ≤ 0 then 0 else Q.pmf (a, b) * Real.logb 2 (Q.snd.pmf b / Q.pmf (a, b))) =
          ∑ a ∈ S_b, Q.pmf (a, b) * Real.logb 2 (Q.snd.pmf b / Q.pmf (a, b)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun a _ => by split_ifs <;> first | rfl | omega | linarith)
      have hR : ∑ a : α, (if Q.pmf (a, b) ≤ 0 then 0 else Q.pmf (a, b) * Real.logb 2 (S_b.card : ℝ)) =
          ∑ a ∈ S_b, Q.pmf (a, b) * Real.logb 2 (S_b.card : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun a _ => by split_ifs <;> first | rfl | omega | linarith)
      rw [hL, hR, ← sub_nonpos, ← Finset.sum_sub_distrib]
      have hrew : ∑ a ∈ S_b, (Q.pmf (a, b) * Real.logb 2 (Q.snd.pmf b / Q.pmf (a, b)) -
          Q.pmf (a, b) * Real.logb 2 (S_b.card : ℝ)) =
          (∑ a ∈ S_b, Q.pmf (a, b) * Real.log (Q.snd.pmf b / ((S_b.card : ℝ) * Q.pmf (a, b)))) / Real.log 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        have ha_pos : 0 < Q.pmf (a, b) := (Finset.mem_filter.mp ha).2
        rw [Real.logb, Real.logb, Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos),
            Real.log_div (ne_of_gt hb_pos) (by positivity), Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt ha_pos)]
        ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg hdiff_le (le_of_lt hlog2_pos)
    refine le_trans hgibbs (Finset.sum_le_sum (fun a _ => ?_))
    split_ifs with ha
    · have ha0 : Q.pmf (a, b) = 0 := le_antisymm ha (Q.nonneg (a, b))
      simp [ha0]
    · have ha_pos : 0 < Q.pmf (a, b) := not_le.mp ha
      exact mul_le_mul_of_nonneg_left (hf a b ha_pos) (le_of_lt ha_pos)
  · -- `S_b = ∅`: every `Q.pmf (a, b) = 0`.
    have hzero : ∀ a : α, Q.pmf (a, b) = 0 := by
      intro a
      by_contra hne
      have hpos : 0 < Q.pmf (a, b) := lt_of_le_of_ne (Q.nonneg (a, b)) (Ne.symm hne)
      exact hSb ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩⟩
    simp [hzero]

/-! ## Local window slice & support-cardinality bound for good unrevealed realizations -/

lemma idsOutList_slice {N : ℕ} (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    ((idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)).drop (cumLen e a)).take (cumLen e b - cumLen e a) =
      idsOutList (((List.ofFn x).drop a).take (b - a))
                 (((List.ofFn e).drop a).take (b - a))
                 (((List.ofFn r).drop a).take (b - a)) := by
  have h1 := idsOutList_split_at x e r a (le_trans hab hb)
  have hlen_a := idsOutList_length_take x e r a (le_trans hab hb)
  conv_lhs => arg 2; rw [h1, ← hlen_a, List.drop_left]
  -- Now split the suffix at `b - a`!
  have hsplit_drop : ∀ {α : Type} (l : List α), l.drop a = (l.drop a).take (b - a) ++ l.drop b := by
    intro α l
    have := List.take_append_drop (b - a) (l.drop a)
    rw [List.drop_drop, Nat.add_sub_of_le hab] at this
    exact this.symm
  have h2 : idsOutList ((List.ofFn x).drop a) ((List.ofFn e).drop a) ((List.ofFn r).drop a) =
      idsOutList (((List.ofFn x).drop a).take (b - a)) (((List.ofFn e).drop a).take (b - a)) (((List.ofFn r).drop a).take (b - a)) ++
      idsOutList ((List.ofFn x).drop b) ((List.ofFn e).drop b) ((List.ofFn r).drop b) := by
    conv_lhs => rw [hsplit_drop (List.ofFn x), hsplit_drop (List.ofFn e), hsplit_drop (List.ofFn r)]
    exact idsOutList_append _ _ _ _ _ _ (by simp) (by simp)
  have hlen_mid : (idsOutList (((List.ofFn x).drop a).take (b - a))
      (((List.ofFn e).drop a).take (b - a)) (((List.ofFn r).drop a).take (b - a))).length =
      cumLen e b - cumLen e a := by
    have htake_b := idsOutList_length_take x e r b hb
    have hsplit_b : (List.ofFn x).take b = (List.ofFn x).take a ++ ((List.ofFn x).drop a).take (b - a) := by
      have h0 : (List.ofFn x).take b = ((List.ofFn x).take b).take a ++ ((List.ofFn x).take b).drop a :=
        (List.take_append_drop a _).symm
      rw [h0, List.take_take, Nat.min_eq_left hab, List.drop_take]
    have hsplit_be : (List.ofFn e).take b = (List.ofFn e).take a ++ ((List.ofFn e).drop a).take (b - a) := by
      have h0 : (List.ofFn e).take b = ((List.ofFn e).take b).take a ++ ((List.ofFn e).take b).drop a :=
        (List.take_append_drop a _).symm
      rw [h0, List.take_take, Nat.min_eq_left hab, List.drop_take]
    have hsplit_br : (List.ofFn r).take b = (List.ofFn r).take a ++ ((List.ofFn r).drop a).take (b - a) := by
      have h0 : (List.ofFn r).take b = ((List.ofFn r).take b).take a ++ ((List.ofFn r).take b).drop a :=
        (List.take_append_drop a _).symm
      rw [h0, List.take_take, Nat.min_eq_left hab, List.drop_take]
    rw [hsplit_b, hsplit_be, hsplit_br, idsOutList_append _ _ _ _ _ _ (by simp) (by simp),
        List.length_append, hlen_a] at htake_b
    omega
  rw [h2, List.take_append_of_le_length (by omega), ← hlen_mid, List.take_length]

lemma list_ofFn_window_eq {N : ℕ} {α : Type} (f : Fin N → α) (a L : ℕ) (h : a + L ≤ N) :
    ((List.ofFn f).drop a).take L = List.ofFn (fun t : Fin L => f ⟨a + t.val, by omega⟩) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (show L ≤ N - a by omega)]
  · intro i hi1 hi2
    simp [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

/-- **Main Support-Cardinality Bound (Appendix A & B):**
For fixed `(W, x, y, z)` with `2 ≤ W` and any good `(e, r)` producing `y`,
the number of good edit vectors `e'` producing `y` is at most
`∏ j ∈ unrevealed(z, e), localCompatCount W x r (e j) j`. -/
theorem card_goodUnrevealed_le_prod_localCompat {N : ℕ} (W : ℕ) (hW : 2 ≤ W)
    (x : Fin N → Bool) (y : List Bool) (z : Fin N → Option Edit)
    (e : Fin N → Edit) (r : Fin N → Bool × Bool)
    (hy : idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = y)
    (hgood : IsGoodUnrevealed W x z e r) :
    ((Finset.univ : Finset (Fin N → Edit)).filter (fun e' =>
        ∃ r', idsOutList (List.ofFn x) (List.ofFn e') (List.ofFn r') = y ∧
              IsGoodUnrevealed W x z e' r')).card ≤
      ∏ t : Fin (unrevealedListFrom z e 0).length,
        let j := (unrevealedListFrom z e 0)[t]
        localCompatCount W x r (e j) j (by
          have hjmem := List.getElem_mem t.isLt
          unfold unrevealedListFrom at hjmem
          simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
            decide_eq_true_eq] at hjmem
          have hint := hgood.unrevealed_interior j hjmem.2.1 hjmem.2.2
          exact ⟨by omega, by omega⟩) := by
  classical
  set js := unrevealedListFrom z e 0
  set K := js.length
  have hparse_e := parseEdits_correct W hW x z e r hgood
  rw [hy] at hparse_e
  have hjs_props : ∀ t : Fin K,
      let j := js[t]
      e j ≠ Edit.K ∧ z j = none ∧ 4 * W ≤ j.val ∧ j.val + 4 * W < N := by
    intro t
    have hjmem := List.getElem_mem t.isLt
    unfold js unrevealedListFrom at hjmem
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hjmem
    have hint := hgood.unrevealed_interior js[t] hjmem.2.1 hjmem.2.2
    exact ⟨hjmem.2.1, hjmem.2.2, hint.1, hint.2⟩
  -- For each `t : Fin K`, define the local compatibility finset `C_t ⊆ Fin (2W + 1)` of size `localCompatCount`.
  let C : Fin K → Finset (Fin (2 * W + 1)) := fun t =>
    let j := js[t]
    have hj : W ≤ j.val ∧ j.val + W < N := by have := hjs_props t; omega
    match e j with
    | Edit.D => delCompat (localWindow W x j hj) ⟨W, by omega⟩
    | Edit.I => insCompat (localWindow W x j hj) ⟨W, by omega⟩ (r j).1 (r j).2
    | Edit.K => {⟨W, by omega⟩}
  have hC_card : ∀ t : Fin K, (C t).card =
      localCompatCount W x r (e js[t]) js[t] (by have := hjs_props t; omega) := by
    intro t
    have hne := (hjs_props t).1
    simp only [C, localCompatCount]
    cases he : e js[t] <;> simp [M_D, M_I]
  -- Define `S_good` as the finset of good `e'` consistent with `(x, y, z)`.
  set S_good := (Finset.univ : Finset (Fin N → Edit)).filter (fun e' =>
      ∃ r', idsOutList (List.ofFn x) (List.ofFn e') (List.ofFn r') = y ∧
            IsGoodUnrevealed W x z e' r')
  -- Construct an injection `Φ : S_good → (t : Fin K) → Fin (2W + 1)` landing in `Fintype.piFinset C`!
  -- For any `e' ∈ S_good`, `unrevealedListFrom z e' 0` has length `K`, and its `t`-th element `j'_t`
  -- satisfies `j_t - W ≤ j'_t ≤ j_t + W` and `⟨j'_t - (j_t - W), _⟩ ∈ C t`!
  have hkey : ∀ e' ∈ S_good,
      ∃ (hlen : (unrevealedListFrom z e' 0).length = K),
        ∀ t : Fin K,
          let j := js[t]
          let j' := (unrevealedListFrom z e' 0)[t.val]'(by have := t.isLt; omega)
          e' j' = e j ∧
          (W ≤ j.val ∧ j.val + W < N) ∧
          ∃ (_ : j.val - W ≤ j'.val ∧ j'.val ≤ j.val + W),
            (⟨j'.val - (j.val - W), by omega⟩ : Fin (2 * W + 1)) ∈ C t := by
    intro e' he'
    simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    obtain ⟨r', hy', hgood'⟩ := he'
    have hparse_e' := parseEdits_correct W hW x z e' r' hgood'
    rw [hy'] at hparse_e'
    have hlen1 : (parseEdits W x y z).length = K := hparse_e.length_eq
    have hlen2 : (parseEdits W x y z).length = (unrevealedListFrom z e' 0).length := hparse_e'.length_eq
    have hlen : (unrevealedListFrom z e' 0).length = K := by omega
    refine ⟨hlen, fun t => ?_⟩
    set j := js[t]
    have ht : t.val < K := t.isLt
    set j' := (unrevealedListFrom z e' 0)[t.val]'(by omega)
    have hpt_e := List.forall₂_iff_get.mp hparse_e |>.2 t.val (by omega) (by omega)
    have hpt_e' := List.forall₂_iff_get.mp hparse_e' |>.2 t.val (by omega) (by omega)
    have htype_eq : e' j' = e j := by
      have h1 : (parseEdits W x y z)[t.val].2 = e j := hpt_e.2.2
      have h2 : (parseEdits W x y z)[t.val].2 = e' j' := hpt_e'.2.2
      exact h2.symm.trans h1
    have hj_int : 4 * W ≤ j.val ∧ j.val + 4 * W < N := ⟨(hjs_props t).2.2.1, (hjs_props t).2.2.2⟩
    have hj'_near : j.val - W ≤ j'.val ∧ j'.val ≤ j.val + W := by
      have h1 := hpt_e.1; have h2 := hpt_e.2.1
      have h3 := hpt_e'.1; have h4 := hpt_e'.2.1
      change j.val ≤ (parseEdits W x y z)[t.val].1 at h1
      change (parseEdits W x y z)[t.val].1 < j.val + W at h2
      change j'.val ≤ (parseEdits W x y z)[t.val].1 at h3
      change (parseEdits W x y z)[t.val].1 < j'.val + W at h4
      omega
    refine ⟨htype_eq, ⟨by omega, by omega⟩, hj'_near, ?_⟩
    -- Prove `cumLen e (j.val - W) = cumLen e' (j.val - W)`!
    -- Both `e` and `e'` have identical revealed edits, and every unrevealed edit `< j.val - W`
    -- corresponds to some `u < t` with `e' j'_u = e j_u`!
    have hj'_mem : e' j' ≠ Edit.K ∧ z j' = none := by
      have hm := List.getElem_mem (show t.val < (unrevealedListFrom z e' 0).length by omega)
      unfold unrevealedListFrom at hm
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.2
    -- Every other edit of `e` lies outside `[j - W, j + W]`, and every other edit of `e'` lies outside `[j - W, j + W]`.
    have he_only : ∀ k : Fin N, j.val - W ≤ k.val → k.val ≤ j.val + W → k ≠ j → e k = Edit.K := by
      intro k hk1 hk2 hne
      by_contra hK
      have hdist := hgood.unrevealed_isolated j (hjs_props t).1 (hjs_props t).2.1 k hne hK
      omega
    have he'_only : ∀ k : Fin N, j.val - W ≤ k.val → k.val ≤ j.val + W → k ≠ j' → e' k = Edit.K := by
      intro k hk1 hk2 hne
      by_contra hK
      have hdist := hgood'.unrevealed_isolated j' hj'_mem.1 hj'_mem.2 k hne hK
      omega
    -- Cumulative length at `a := j.val - W` agrees for `e` and `e'`!
    set a := j.val - W
    set b := j.val + W + 1
    have hcum_a : cumLen e a = cumLen e' a := by
      -- Express `cumLen f a = a + ∑_{k < a, f k ≠ K} (editLen (f k) - 1)`? Easier:
      -- `cumLen f a = ∑_{k < a, z k ≠ none} editLen (f k) + ∑_{k < a, z k = none, f k ≠ K} editLen (f k) + #{k < a | f k = K}`
      -- Wait: even simpler! Count `editLen` by splitting `k < a` into:
      -- (i) `z k ≠ none` (where `e k = e' k`),
      -- (ii) `z k = none`: for each `k < a`, `editLen (f k) = 1` if `f k = K`, else `editLen (f k)`.
      -- And in `unrevealedListFrom z f 0`, the elements `< a` are EXACTLY indices `u < t`!
      -- Because `js` is strictly increasing (filter of `finRange`), and for `u < t`, `js[u] < j - 4W < a`,
      -- while for `u ≥ t`, `js[u] ≥ j > a`! Same for `js'`!
      have hjs_lt_iff : ∀ u : Fin K, js[u].val < a ↔ u.val < t.val := by
        intro u
        have hstrict : List.Pairwise (· < ·) js := by
          unfold js unrevealedListFrom
          exact List.Pairwise.filter _ (List.pairwise_lt_finRange N)
        constructor
        · intro hlt
          by_contra hge
          have hle : js[t].val ≤ js[u].val := by
            rcases Nat.eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
            · have : t = u := Fin.ext heq; subst this; exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hstrict t.val u.val t.isLt u.isLt hlt')
          omega
        · intro hlt
          have hlt_j : js[u].val < j.val := List.pairwise_iff_getElem.mp hstrict u.val t.val u.isLt t.isLt hlt
          have hne : js[u] ≠ j := fun h => by have := congrArg Fin.val h; omega
          have hdist := hgood.unrevealed_isolated j (hjs_props t).1 (hjs_props t).2.1 js[u] hne (hjs_props u).1
          omega
      have hjs'_lt_iff : ∀ u : Fin K, ((unrevealedListFrom z e' 0)[u.val]'(by have := u.isLt; omega)).val < a ↔ u.val < t.val := by
        intro u
        have hstrict : List.Pairwise (· < ·) (unrevealedListFrom z e' 0) := by
          unfold unrevealedListFrom
          exact List.Pairwise.filter _ (List.pairwise_lt_finRange N)
        set ju' := (unrevealedListFrom z e' 0)[u.val]'(by omega)
        constructor
        · intro hlt
          by_contra hge
          have hle : j'.val ≤ ju'.val := by
            rcases Nat.eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
            · have : ju' = j' := by simp only [ju', j', heq]
              rw [this]
            · exact le_of_lt (List.pairwise_iff_getElem.mp hstrict t.val u.val (by omega) (by omega) hlt')
          omega
        · intro hlt
          have hlt_j : ju'.val < j'.val := List.pairwise_iff_getElem.mp hstrict u.val t.val (by omega) (by omega) hlt
          have hne : ju' ≠ j' := fun h => by have := congrArg Fin.val h; omega
          have hju'_ne : e' ju' ≠ Edit.K := by
            have hm := List.getElem_mem (show u.val < (unrevealedListFrom z e' 0).length by omega)
            unfold unrevealedListFrom at hm
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hm
            exact hm.2.1
          have hdist := hgood'.unrevealed_isolated j' hj'_mem.1 hj'_mem.2 ju' hne hju'_ne
          omega
      -- Use integer formula: `(cumLen f a : ℤ) = a + ∑_{k < a, z k ≠ none} (editLen (f k) - 1) + ∑_{u < t} (editLen (f j_u) - 1)`!
      have hcum_Z : ∀ (f : Fin N → Edit) (hf_rev : ∀ k : Fin N, ∀ T, z k = some T → f k = T ∧ T ≠ Edit.K)
          (hfl : (unrevealedListFrom z f 0).length = K)
          (hflt : ∀ u : Fin K, ((unrevealedListFrom z f 0)[u.val]'(by omega)).val < a ↔ u.val < t.val),
          ((cumLen f a : ℕ) : ℤ) = (a : ℤ) +
            (∑ k : Fin N, if k.val < a ∧ z k ≠ none then ((editLen (f k) : ℤ) - 1) else 0) +
            (∑ u : Fin K, if u.val < t.val then ((editLen (f ((unrevealedListFrom z f 0)[u.val]'(by omega))) : ℤ) - 1) else 0) := by
        intro f hf_rev hfl hflt
        have ha_card : (Finset.univ.filter (fun k : Fin N => k.val < a)).card = a := by
          have : Finset.univ.filter (fun k : Fin N => k.val < a) =
              (Finset.range a).attach.image (fun m => ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · intro hk; exact ⟨k.val, Finset.mem_range.mpr hk, Fin.ext rfl⟩
            · rintro ⟨m, hm, rfl⟩; exact Finset.mem_range.mp hm
          rw [this, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
        have h1 : ((cumLen f a : ℕ) : ℤ) = (a : ℤ) + ∑ k : Fin N, if k.val < a then ((editLen (f k) : ℤ) - 1) else 0 := by
          unfold cumLen; push_cast
          have h2 : ∑ k : Fin N, (if k.val < a then (editLen (f k) : ℤ) else 0) =
              ∑ k : Fin N, ((if k.val < a then (1 : ℤ) else 0) + (if k.val < a then ((editLen (f k) : ℤ) - 1) else 0)) := by
            refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
          rw [h2, Finset.sum_add_distrib, Finset.sum_boole, ha_card]
        rw [h1, add_assoc]; congr 1
        -- Split `∑_{k < a}` into `z k ≠ none` and `z k = none ∧ f k ≠ K` (since `f k = K ⇒ editLen - 1 = 0`).
        have hsplit : ∑ k : Fin N, (if k.val < a then ((editLen (f k) : ℤ) - 1) else 0) =
            (∑ k : Fin N, if k.val < a ∧ z k ≠ none then ((editLen (f k) : ℤ) - 1) else 0) +
            (∑ k : Fin N, if k.val < a ∧ z k = none ∧ f k ≠ Edit.K then ((editLen (f k) : ℤ) - 1) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hk : k.val < a
          · by_cases hzk : z k = none
            · by_cases hfK : f k = Edit.K
              · simp [hk, hzk, hfK, editLen]
              · simp [hk, hzk, hfK]
            · simp [hk, hzk]
          · simp [hk]
        rw [hsplit]; congr 1
        -- Bijection between `{k | k < a ∧ z k = none ∧ f k ≠ K}` and `{u : Fin K | u < t}`!
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun u _ => (unrevealedListFrom z f 0)[u.val]'(by omega))
          (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have hm := List.getElem_mem (show u.val < (unrevealedListFrom z f 0).length by omega)
            unfold unrevealedListFrom at hm
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hm
            exact ⟨(hflt u).mpr hu, hm.2.2, hm.2.1⟩)
          (fun u₁ _ u₂ _ h => by
            have hnodup : (unrevealedListFrom z f 0).Nodup :=
              List.Nodup.filter _ (List.nodup_finRange N)
            have := (List.Nodup.getElem_inj_iff hnodup).mp h
            exact Fin.ext this)
          (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hm : k ∈ unrevealedListFrom z f 0 := by
              unfold unrevealedListFrom
              simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨Nat.zero_le _, hk.2.2, hk.2.1⟩
            obtain ⟨idx_u, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hm
            refine ⟨⟨idx_u, by omega⟩, ?_, hidx_eq⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hflt ⟨idx_u, by omega⟩).mp (by simpa [hidx_eq] using hk.1))
          (fun _ _ => rfl)
      have hZe := hcum_Z e hgood.revealed_eq rfl hjs_lt_iff
      have hZe' := hcum_Z e' hgood'.revealed_eq hlen hjs'_lt_iff
      have hrev_eq : ∑ k : Fin N, (if k.val < a ∧ z k ≠ none then ((editLen (e k) : ℤ) - 1) else 0) =
          ∑ k : Fin N, (if k.val < a ∧ z k ≠ none then ((editLen (e' k) : ℤ) - 1) else 0) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs with h
        · cases hzk : z k with
          | none => exact absurd hzk h.2
          | some T => rw [(hgood.revealed_eq k T hzk).1, (hgood'.revealed_eq k T hzk).1]
        · rfl
      have hunrev_eq : ∑ u : Fin K, (if u.val < t.val then ((editLen (e js[u]) : ℤ) - 1) else 0) =
          ∑ u : Fin K, (if u.val < t.val then ((editLen (e' ((unrevealedListFrom z e' 0)[u.val]'(by omega))) : ℤ) - 1) else 0) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        split_ifs
        · have hu : u.val < K := u.isLt
          have hu_e := List.forall₂_iff_get.mp hparse_e |>.2 u.val (by omega) (by omega)
          have hu_e' := List.forall₂_iff_get.mp hparse_e' |>.2 u.val (by omega) (by omega)
          have htu : e js[u] = e' ((unrevealedListFrom z e' 0)[u.val]'(by omega)) :=
            hu_e.2.2.symm.trans hu_e'.2.2
          rw [htu]
        · rfl
      have hZ_eq : ((cumLen e a : ℕ) : ℤ) = ((cumLen e' a : ℕ) : ℤ) := by
        rw [hZe, hZe', hrev_eq]
        exact congrArg _ hunrev_eq
      exact_mod_cast hZ_eq
    -- Now compare the slice of `y` on `[a, b)` (length `2W + 1`)!
    have hcum_b_e : cumLen e b - cumLen e a = 2 * W + editLen (e j) := by
      have h1 := cumLen_add_of_all_keep e (a := a) (b := j.val) (by omega) (by omega)
        (fun k hk1 hk2 => he_only k (by omega) (by omega) (fun h => by have := congrArg Fin.val h; omega))
      have h2 := cumLen_succ e j.val j.isLt
      have h3 := cumLen_add_of_all_keep e (a := j.val + 1) (b := b) (by omega) (by omega)
        (fun k hk1 hk2 => he_only k (by omega) (by omega) (fun h => by have := congrArg Fin.val h; omega))
      rw [h3, h2, h1]
      dsimp only [a, b]
      simp only [Fin.eta]
      omega
    have hcum_b_e' : cumLen e' b - cumLen e' a = 2 * W + editLen (e' j') := by
      have h1 := cumLen_add_of_all_keep e' (a := a) (b := j'.val) (by omega) (by omega)
        (fun k hk1 hk2 => he'_only k (by omega) (by omega) (fun h => by have := congrArg Fin.val h; omega))
      have h2 := cumLen_succ e' j'.val j'.isLt
      have h3 := cumLen_add_of_all_keep e' (a := j'.val + 1) (b := b) (by omega) (by omega)
        (fun k hk1 hk2 => he'_only k (by omega) (by omega) (fun h => by have := congrArg Fin.val h; omega))
      rw [h3, h2, h1]
      dsimp only [a, b]
      simp only [Fin.eta]
      omega
    have hslice_eq :
        idsOutList (((List.ofFn x).drop a).take (b - a)) (((List.ofFn e).drop a).take (b - a)) (((List.ofFn r).drop a).take (b - a)) =
        idsOutList (((List.ofFn x).drop a).take (b - a)) (((List.ofFn e').drop a).take (b - a)) (((List.ofFn r').drop a).take (b - a)) := by
      rw [← idsOutList_slice x e r a b (by omega) (by omega),
          ← idsOutList_slice x e' r' a b (by omega) (by omega),
          hy, hy', hcum_b_e, hcum_b_e', hcum_a, htype_eq]
    have hba : b - a = 2 * W + 1 := by omega
    rw [hba, list_ofFn_window_eq x a (2 * W + 1) (by omega),
        list_ofFn_window_eq e a (2 * W + 1) (by omega),
        list_ofFn_window_eq r a (2 * W + 1) (by omega),
        list_ofFn_window_eq e' a (2 * W + 1) (by omega),
        list_ofFn_window_eq r' a (2 * W + 1) (by omega)] at hslice_eq
    -- Identify the two slices with `delOutList` or `insOutList` on `localWindow W x j _`!
    have hwin_x : (fun s : Fin (2 * W + 1) => x ⟨a + s.val, by omega⟩) = localWindow W x j ⟨by omega, by omega⟩ := rfl
    rw [hwin_x] at hslice_eq
    have he_win : (fun s : Fin (2 * W + 1) => e ⟨a + s.val, by omega⟩) =
        Function.update (fun _ => Edit.K) ⟨W, by omega⟩ (e j) := by
      funext s
      by_cases hs : s = ⟨W, by omega⟩
      · subst hs; simp only [Function.update_self]; congr 1; exact Fin.ext (by dsimp [a]; omega)
      · rw [Function.update_of_ne hs]
        exact he_only ⟨a + s.val, by omega⟩ (by dsimp [a]; omega) (by dsimp [a]; omega)
          (fun h => hs (Fin.ext (by have := congrArg Fin.val h; dsimp only [a] at this ⊢; omega)))
    have he'_win : (fun s : Fin (2 * W + 1) => e' ⟨a + s.val, by omega⟩) =
        Function.update (fun _ => Edit.K) ⟨j'.val - a, by omega⟩ (e j) := by
      funext s
      by_cases hs : s = ⟨j'.val - a, by omega⟩
      · subst hs; simp only [Function.update_self, ← htype_eq]; congr 1; exact Fin.ext (by dsimp [a]; omega)
      · rw [Function.update_of_ne hs]
        exact he'_only ⟨a + s.val, by omega⟩ (by dsimp [a]; omega) (by dsimp [a]; omega)
          (fun h => hs (Fin.ext (by have := congrArg Fin.val h; dsimp only [a] at this ⊢; omega)))
    rw [he_win, he'_win] at hslice_eq
    -- Helper: `idsOutList` only depends on `r` at positions where `e = Edit.I`.
    have hids_r_indep : ∀ {m : ℕ} (xw : Fin m → Bool) (ew : Fin m → Edit) (r1 r2 : Fin m → Bool × Bool),
        (∀ s : Fin m, ew s = Edit.I → r1 s = r2 s) →
        idsOutList (List.ofFn xw) (List.ofFn ew) (List.ofFn r1) =
        idsOutList (List.ofFn xw) (List.ofFn ew) (List.ofFn r2) := by
      intro m xw ew r1 r2 hr_eq
      induction m with
      | zero => simp [idsOutList]
      | succ m ih =>
        simp only [List.ofFn_succ, idsOutList]
        congr 1
        · cases he0 : ew 0 with
          | D => rfl
          | K => rfl
          | I => rw [hr_eq 0 he0]
        · exact ih (fun s => xw s.succ) (fun s => ew s.succ) (fun s => r1 s.succ) (fun s => r2 s.succ)
            (fun s hs => hr_eq s.succ hs)
    simp only [C]
    cases heT : e j with
    | K => exact absurd heT (hjs_props t).1
    | D =>
      rw [heT] at hslice_eq
      simp only [delCompat, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold delOutList
      rw [← hids_r_indep (localWindow W x j _) (Function.update (fun _ => Edit.K) ⟨j'.val - a, by omega⟩ Edit.D)
            (fun s => r' ⟨a + s.val, by omega⟩) (fun _ => (false, false))
            (fun s hs => by
              by_cases h1 : s = ⟨j'.val - a, by omega⟩
              · subst h1; simp at hs
              · rw [Function.update_of_ne h1] at hs; exact absurd hs (by decide)),
          ← hids_r_indep (localWindow W x j _) (Function.update (fun _ => Edit.K) ⟨W, by omega⟩ Edit.D)
            (fun s => r ⟨a + s.val, by omega⟩) (fun _ => (false, false))
            (fun s hs => by
              by_cases h1 : s = ⟨W, by omega⟩
              · subst h1; simp at hs
              · rw [Function.update_of_ne h1] at hs; exact absurd hs (by decide))]
      exact hslice_eq.symm
    | I =>
      rw [heT] at hslice_eq
      simp only [insCompat, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(r' j').1, (r' j').2, ?_⟩
      unfold insOutList
      rw [← hids_r_indep (localWindow W x j _) (Function.update (fun _ => Edit.K) ⟨j'.val - a, by omega⟩ Edit.I)
            (fun s => r' ⟨a + s.val, by omega⟩) (fun _ => ((r' j').1, (r' j').2))
            (fun s hs => by
              by_cases h1 : s = ⟨j'.val - a, by omega⟩
              · subst h1; simp only [Prod.mk.eta]; congr 1; exact Fin.ext (by dsimp [a]; omega)
              · rw [Function.update_of_ne h1] at hs; exact absurd hs (by decide)),
          ← hids_r_indep (localWindow W x j _) (Function.update (fun _ => Edit.K) ⟨W, by omega⟩ Edit.I)
            (fun s => r ⟨a + s.val, by omega⟩) (fun _ => ((r j).1, (r j).2))
            (fun s hs => by
              by_cases h1 : s = ⟨W, by omega⟩
              · subst h1; simp only [Prod.mk.eta]; congr 1; exact Fin.ext (by dsimp [a]; omega)
              · rw [Function.update_of_ne h1] at hs; exact absurd hs (by decide))]
      exact hslice_eq.symm
  -- Now inject `S_good` into `Fintype.piFinset C`!
  have hpi_card : (Fintype.piFinset C).card = ∏ t : Fin K, (C t).card := Fintype.card_piFinset C
  have hprod_eq : (∏ t : Fin K, (C t).card) =
      ∏ t : Fin (unrevealedListFrom z e 0).length,
        localCompatCount W x r (e (unrevealedListFrom z e 0)[t]) (unrevealedListFrom z e 0)[t]
          (by
            have hjmem := List.getElem_mem t.isLt
            unfold unrevealedListFrom at hjmem
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
              decide_eq_true_eq] at hjmem
            have hint := hgood.unrevealed_interior (unrevealedListFrom z e 0)[t] hjmem.2.1 hjmem.2.2
            exact ⟨by omega, by omega⟩) :=
    Finset.prod_congr rfl (fun t _ => hC_card t)
  rw [← hprod_eq, ← hpi_card]
  refine Finset.card_le_card_of_injOn
    (fun e' => if he' : e' ∈ S_good then
      fun t : Fin K => ⟨((unrevealedListFrom z e' 0)[t.val]'(by
          have := (hkey e' he').1; have := t.isLt; omega)).val - (js[t].val - W), by
        have := ((hkey e' he').2 t).2.1; have := ((hkey e' he').2 t).2.2.choose; omega⟩
      else fun _ => ⟨W, by omega⟩)
    (fun e' he' => by
      rw [Finset.mem_coe] at he' ⊢
      simp only [dif_pos he', Fintype.mem_piFinset]
      intro t
      exact ((hkey e' he').2 t).2.2.choose_spec)
    (fun e₁ he₁ e₂ he₂ h => by
      rw [Finset.mem_coe] at he₁ he₂
      simp only [dif_pos he₁, dif_pos he₂] at h
      -- From `h`, `unrevealedListFrom z e₁ 0 = unrevealedListFrom z e₂ 0`!
      have hlen1 := (hkey e₁ he₁).1
      have hlen2 := (hkey e₂ he₂).1
      have hlist_eq : unrevealedListFrom z e₁ 0 = unrevealedListFrom z e₂ 0 := by
        apply List.ext_getElem (by omega)
        intro t ht1 ht2
        have hval := congrArg Fin.val (congrFun h ⟨t, by omega⟩)
        dsimp at hval
        have h1 := ((hkey e₁ he₁).2 ⟨t, by omega⟩).2.2.choose
        have h2 := ((hkey e₂ he₂).2 ⟨t, by omega⟩).2.2.choose
        dsimp at h1 h2
        exact Fin.ext (by omega)
      -- Recover `e₁ = e₂` at every coordinate `k : Fin N`!
      have hgood1 : IsGoodUnrevealed W x z e₁ (Classical.choose (Finset.mem_filter.mp he₁).2) :=
        (Classical.choose_spec (Finset.mem_filter.mp he₁).2).2
      have hgood2 : IsGoodUnrevealed W x z e₂ (Classical.choose (Finset.mem_filter.mp he₂).2) :=
        (Classical.choose_spec (Finset.mem_filter.mp he₂).2).2
      funext k
      cases hzk : z k with
      | some T =>
        rw [(hgood1.revealed_eq k T hzk).1, (hgood2.revealed_eq k T hzk).1]
      | none =>
        by_cases hk1 : e₁ k = Edit.K
        · by_cases hk2 : e₂ k = Edit.K
          · rw [hk1, hk2]
          · exfalso
            have hm2 : k ∈ unrevealedListFrom z e₂ 0 := by
              unfold unrevealedListFrom
              simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨Nat.zero_le _, hk2, hzk⟩
            rw [← hlist_eq] at hm2
            unfold unrevealedListFrom at hm2
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hm2
            exact hm2.2.1 hk1
        · have hm1 : k ∈ unrevealedListFrom z e₁ 0 := by
            unfold unrevealedListFrom
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Nat.zero_le _, hk1, hzk⟩
          obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hm1
          have ht1 : e₁ ((unrevealedListFrom z e₁ 0)[t]'ht_lt) = e (js[t]'(by omega)) :=
            ((hkey e₁ he₁).2 ⟨t, by omega⟩).1
          have ht2 : e₂ ((unrevealedListFrom z e₂ 0)[t]'(by omega)) = e (js[t]'(by omega)) :=
            ((hkey e₂ he₂).2 ⟨t, by omega⟩).1
          have hget_eq : (unrevealedListFrom z e₁ 0)[t]'ht_lt = (unrevealedListFrom z e₂ 0)[t]'(by omega) := by
            simp only [hlist_eq]
          have hk_eq1 : k = (unrevealedListFrom z e₁ 0)[t]'ht_lt := ht_eq.symm
          rw [hk_eq1, ht1, hget_eq, ht2])

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
