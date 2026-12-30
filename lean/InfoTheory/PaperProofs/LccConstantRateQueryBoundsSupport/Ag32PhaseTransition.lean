import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.IdealPortBarrier
import Mathlib.Tactic

/-!
# Sharpness of Structural Barriers: The `AG(3,2)` Branchwidth-3 Phase Transition (Theorem 5)

Formalizes Section 5 (`thm:ag32`) and Appendix C.2 of `paper/lcc-constant-rate-query-bounds/main.tex`:
- **Part 1 (`ag32_min_recovery_eq_three`, `ag32_wStar_eq_seven_thirds`, `ag32_any_two_blockers_intersect`):**
  Exact invariants of `L₇ = AG(3,2) \ {e}`: `d = 3`, `w*(L₇, e) = 7/3`, `τ(L₇) = 1`.
- **Part 2 (`ag32_bec_poly_eq`, `ag32_bec_identities`, `ag32_bec_iter_decay`, `ag32_bec_reaches_threshold`):**
  Exact `BEC(p)` failure polynomial `g(p) = 7p³ - 21p⁵ + 21p⁶ - 6p⁷`, polynomial identities,
  iterated `2`-sum decay `g^[j](p₀) ≤ (1 / √7) 2^{-(3^j)}`, and `g^[k₀](p) ≤ 1 / (2 √7)` for every `p ∈ (0, 1/2)`.
- **Part 3 (`bms_bhatt_step`, `ag32_coset_W1_weights`, `ag32_bsc_iter_decay`):**
  Exact BMS Bhattacharyya tree recursion `Z_out ≤ ∑_{v ∈ W₁} ∏_{a : v_a = 1} Z^{(a)}`,
  `L₇` coset weight enumerator `(7 @ wt 3, 1 @ wt 7)`, and `Z_k ≤ 8^{-1/2} (√8 Z₀)^{3^k}` for `Z₀ < 1/√8`.
- **Part 4 (`general_base_code_iter_decay`, `primal_dual_gv_existence`):**
  General `[n₀+1, k₀]` base code decay `2^{n₀} Z^{d₀}` and primal–dual GV existence with `η₀ = 1/10`
  achieving arbitrarily small exponent `ln(n₀ / d₀^⊥) / ln d₀ < γ` for every `γ > 0`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

/-! ### Part 1: Exact Invariants of `L₇ = AG(3,2) \ {e}` -/

/-- The 7 unmarked columns of `L₇ = AG(3,2) \ {e}` in `𝔽₂⁴` (last coordinate `1`, distinct from `1111`). -/
def ag32Cols : Fin 7 → (Fin 4 → ZMod 2)
  | ⟨0, _⟩ => ![0, 0, 0, 1]
  | ⟨1, _⟩ => ![0, 0, 1, 1]
  | ⟨2, _⟩ => ![0, 1, 0, 1]
  | ⟨3, _⟩ => ![0, 1, 1, 1]
  | ⟨4, _⟩ => ![1, 0, 0, 1]
  | ⟨5, _⟩ => ![1, 0, 1, 1]
  | ⟨6, _⟩ => ![1, 1, 0, 1]

/-- Marked target column `e = (1, 1, 1, 1)` of `AG(3,2)`. -/
def ag32Target : Fin 4 → ZMod 2 := ![1, 1, 1, 1]

/-- The 7 Fano lines in `L₇` (simultaneously the 7 minimal recoveries and 7 minimal blockers). -/
def ag32Lines : Fin 7 → Finset (Fin 7)
  | ⟨0, _⟩ => {1, 2, 4}
  | ⟨1, _⟩ => {0, 3, 4}
  | ⟨2, _⟩ => {0, 2, 5}
  | ⟨3, _⟩ => {0, 1, 6}
  | ⟨4, _⟩ => {1, 3, 5}
  | ⟨5, _⟩ => {2, 3, 6}
  | ⟨6, _⟩ => {4, 5, 6}

lemma ag32Lines_rec (r : Fin 7) : ∑ j ∈ ag32Lines r, ag32Cols j = ag32Target := by
  fin_cases r <;> decide

lemma ag32Lines_card (r : Fin 7) : (ag32Lines r).card = 3 := by
  fin_cases r <;> decide

lemma ag32Lines_blk (r : Fin 7) :
    ag32Target ∉ Submodule.span (ZMod 2) (ag32Cols '' ((Finset.univ \ ag32Lines r : Finset (Fin 7)) : Set (Fin 7))) := by
  have haux : ∀ (B : Finset (Fin 7)) (v : Fin 4 → ZMod 2),
      (∀ j : Fin 7, j ∉ B → dot2 v (ag32Cols j) = 0) → dot2 v ag32Target = 1 →
      ag32Target ∉ Submodule.span (ZMod 2) (ag32Cols '' ((Finset.univ \ B : Finset (Fin 7)) : Set (Fin 7))) := by
    intro B v hv hvt
    rw [show ag32Target ∈ _ ↔ InColumnSpan ag32Cols ag32Target (Finset.univ \ B) from Iff.rfl,
        inColumnSpan_iff_forall_ortho]
    intro h
    have := h v (fun j hj => hv j (Finset.mem_sdiff.mp hj).2)
    change dot2 v ag32Target = 0 at this
    rw [hvt] at this; exact one_ne_zero this
  fin_cases r
  · exact haux (ag32Lines 0) ![1, 1, 1, 0] (by decide) (by decide)
  · exact haux (ag32Lines 1) ![0, 1, 1, 1] (by decide) (by decide)
  · exact haux (ag32Lines 2) ![1, 0, 1, 1] (by decide) (by decide)
  · exact haux (ag32Lines 3) ![1, 1, 0, 1] (by decide) (by decide)
  · exact haux (ag32Lines 4) ![0, 0, 1, 0] (by decide) (by decide)
  · exact haux (ag32Lines 5) ![0, 1, 0, 0] (by decide) (by decide)
  · exact haux (ag32Lines 6) ![1, 0, 0, 0] (by decide) (by decide)

/-- Every two distinct points of `Fin 7` lie on a unique Fano line `ag32Lines r`,
and any 3 non-collinear points hit at most 6 lines (so miss at least one line). -/
lemma ag32_disjoint_line_of_card_le_three (S : Finset (Fin 7)) (hcard : S.card ≤ 3)
    (hno : ∀ r : Fin 7, ¬ ag32Lines r ⊆ S) :
    ∃ r : Fin 7, Disjoint S (ag32Lines r) := by
  -- Every j ∈ Fin 7 belongs to exactly 3 lines, and every pair {i, j} (i ≠ j) belongs to exactly 1 line.
  have hdeg1 : ∀ j : Fin 7, (Finset.univ.filter (fun r : Fin 7 => j ∈ ag32Lines r)).card = 3 := by
    intro j; fin_cases j <;> decide
  have hdeg2 : ∀ i j : Fin 7, i ≠ j →
      (Finset.univ.filter (fun r : Fin 7 => i ∈ ag32Lines r ∧ j ∈ ag32Lines r)).card = 1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> decide
  have hhit_lt : (Finset.univ.filter (fun r : Fin 7 => (S ∩ ag32Lines r).Nonempty)).card < 7 := by
    rcases Nat.lt_or_eq_of_le hcard with hlt | heq3
    · -- |S| ≤ 2: union bound gives ≤ 3 * |S| ≤ 6 < 7
      have hle : (Finset.univ.filter (fun r : Fin 7 => (S ∩ ag32Lines r).Nonempty)).card ≤
          ∑ j ∈ S, (Finset.univ.filter (fun r : Fin 7 => j ∈ ag32Lines r)).card := by
        calc (Finset.univ.filter (fun r : Fin 7 => (S ∩ ag32Lines r).Nonempty)).card
            ≤ (S.biUnion (fun j => Finset.univ.filter (fun r : Fin 7 => j ∈ ag32Lines r))).card := by
              refine Finset.card_le_card fun r hr => ?_
              rcases (Finset.mem_filter.mp hr).2 with ⟨j, hj⟩
              rw [Finset.mem_inter] at hj
              exact Finset.mem_biUnion.mpr ⟨j, hj.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩⟩
          _ ≤ ∑ j ∈ S, (Finset.univ.filter (fun r : Fin 7 => j ∈ ag32Lines r)).card :=
              Finset.card_biUnion_le
      simp_rw [hdeg1, Finset.sum_const, smul_eq_mul] at hle; omega
    · -- |S| = 3: write S = {a, b, c}; inclusion-exclusion gives |A ∪ B ∪ C| ≤ 3+3+3 - 1 - 1 - 1 + 0 = 6!
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp heq3
      let L (j : Fin 7) : Finset (Fin 7) := Finset.univ.filter (fun r : Fin 7 => j ∈ ag32Lines r)
      have hsub : Finset.univ.filter (fun r : Fin 7 => (({a, b, c} : Finset (Fin 7)) ∩ ag32Lines r).Nonempty) ⊆
          L a ∪ (L b ∪ L c) := by
        intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨j, hj⟩
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj.1 with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩))
      have hinter_ab : (L a ∩ L b).card = 1 := by
        have : L a ∩ L b = Finset.univ.filter (fun r : Fin 7 => a ∈ ag32Lines r ∧ b ∈ ag32Lines r) := by
          ext r; simp [L]
        rw [this, hdeg2 a b hab]
      have hinter_ac : (L a ∩ L c).card = 1 := by
        have : L a ∩ L c = Finset.univ.filter (fun r : Fin 7 => a ∈ ag32Lines r ∧ c ∈ ag32Lines r) := by
          ext r; simp [L]
        rw [this, hdeg2 a c hac]
      have hinter_bc : (L b ∩ L c).card = 1 := by
        have : L b ∩ L c = Finset.univ.filter (fun r : Fin 7 => b ∈ ag32Lines r ∧ c ∈ ag32Lines r) := by
          ext r; simp [L]
        rw [this, hdeg2 b c hbc]
      have htriple : L a ∩ (L b ∩ L c) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        rw [Finset.mem_inter, Finset.mem_inter] at hr
        have ha : a ∈ ag32Lines r := (Finset.mem_filter.mp hr.1).2
        have hb : b ∈ ag32Lines r := (Finset.mem_filter.mp hr.2.1).2
        have hc : c ∈ ag32Lines r := (Finset.mem_filter.mp hr.2.2).2
        have hsub3 : ({a, b, c} : Finset (Fin 7)) ⊆ ag32Lines r := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have heq_line : ({a, b, c} : Finset (Fin 7)) = ag32Lines r :=
          Finset.eq_of_subset_of_card_le hsub3 (by
            rw [ag32Lines_card r, Finset.card_insert_of_notMem (by simp [hab, hac]),
                Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton])
        exact hno r (heq_line ▸ Finset.Subset.refl _)
      have hbc_card : (L b ∪ L c).card = 5 := by
        have := Finset.card_union_add_card_inter (L b) (L c)
        rw [hdeg1 b, hdeg1 c, hinter_bc] at this; omega
      have ha_inter_bc : (L a ∩ (L b ∪ L c)).card = 2 := by
        rw [Finset.inter_union_distrib_left]
        have := Finset.card_union_add_card_inter (L a ∩ L b) (L a ∩ L c)
        have htr : (L a ∩ L b) ∩ (L a ∩ L c) = ∅ := by
          rw [show (L a ∩ L b) ∩ (L a ∩ L c) = L a ∩ (L b ∩ L c) by ext x; simp; tauto, htriple]
        rw [htr, Finset.card_empty, hinter_ab, hinter_ac] at this; omega
      have htot : (L a ∪ (L b ∪ L c)).card = 6 := by
        have := Finset.card_union_add_card_inter (L a) (L b ∪ L c)
        rw [hdeg1 a, hbc_card, ha_inter_bc] at this; omega
      calc (Finset.univ.filter (fun r : Fin 7 => (({a, b, c} : Finset (Fin 7)) ∩ ag32Lines r).Nonempty)).card
          ≤ (L a ∪ (L b ∪ L c)).card := Finset.card_le_card hsub
        _ = 6 := htot
        _ < 7 := by omega
  have hne : (Finset.univ \ Finset.univ.filter (fun r : Fin 7 => (S ∩ ag32Lines r).Nonempty)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hcard_eq : (Finset.univ.filter (fun r : Fin 7 => (S ∩ ag32Lines r).Nonempty)).card = 7 := by
      have hsub : Finset.univ ⊆ Finset.univ.filter (fun r : Fin 7 => (S ∩ ag32Lines r).Nonempty) :=
        Finset.sdiff_eq_empty_iff_subset.mp hempty
      have heq := Finset.Subset.antisymm (Finset.filter_subset _ _) hsub
      rw [heq, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨r, hr⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_filter] at hr
  refine ⟨r, Finset.disjoint_iff_inter_eq_empty.mpr ?_⟩
  rw [← Finset.not_nonempty_iff_eq_empty]
  exact fun h => hr.2 ⟨Finset.mem_univ r, h⟩

/-- Characterization of blockers of `L₇`: `E` is a blocker iff `E` contains one of the 7 Fano lines. -/
lemma ag32_blocker_iff_contains_line (E : Finset (Fin 7)) :
    (¬ ∃ R ⊆ Finset.univ \ E, ∑ j ∈ R, ag32Cols j = ag32Target) ↔
      (∃ r : Fin 7, ag32Lines r ⊆ E) := by
  constructor
  · intro hblk
    have hno_compl : ∀ r : Fin 7, ¬ ag32Lines r ⊆ Finset.univ \ E := fun r hr =>
      hblk ⟨ag32Lines r, hr, ag32Lines_rec r⟩
    by_cases hle : (Finset.univ \ E).card ≤ 3
    · obtain ⟨r, hdisj⟩ := ag32_disjoint_line_of_card_le_three (Finset.univ \ E) hle hno_compl
      refine ⟨r, fun j hj => ?_⟩
      by_contra hjE
      exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjE⟩) hj
    · -- |univ \ E| ≥ 4, so |E| ≤ 3! If E contains no line, E is disjoint from some line r, contradicting hno_compl!
      have hE_le : E.card ≤ 3 := by
        have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
        rw [Finset.card_univ, Fintype.card_fin] at htot; omega
      by_contra hnoE; push Not at hnoE
      obtain ⟨r, hdisj⟩ := ag32_disjoint_line_of_card_le_three E hE_le hnoE
      exact hno_compl r (fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.disjoint_right.mp hdisj hj⟩)
  · rintro ⟨r, hr⟩ ⟨R, hRsub, hRrec⟩
    have hRsub' : R ⊆ Finset.univ \ ag32Lines r :=
      hRsub.trans (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hr)
    exact ag32Lines_blk r ((inColumnSpan_iff_exists_recovery ag32Cols ag32Target (Finset.univ \ ag32Lines r)).mpr
      ⟨R, hRsub', hRrec⟩)

/-- **Theorem 5, Part 1a:** Minimum recovery length of `L₇` is `3`. -/
theorem ag32_min_recovery_eq_three :
    minRecoveryLen ag32Cols ag32Target Finset.univ = 3 := by
  have hspan : InColumnSpan ag32Cols ag32Target Finset.univ :=
    (inColumnSpan_iff_exists_recovery ag32Cols ag32Target Finset.univ).mpr
      ⟨ag32Lines 0, Finset.subset_univ _, ag32Lines_rec 0⟩
  apply le_antisymm
  · rw [← ag32Lines_card 0]
    exact minRecoveryLen_le_of_recovery ag32Cols ag32Target (Finset.subset_univ _) (ag32Lines_rec 0)
  · obtain ⟨R, _, hRrec, hRcard⟩ := exists_recovery_of_inColumnSpan ag32Cols ag32Target hspan
    rw [← hRcard]
    by_contra hlt
    unfold IsRecovery at hRrec
    have hlt3 : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
    rcases hlt3 with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hRrec
      exact (by decide : (0 : Fin 4 → ZMod 2) ≠ ag32Target) hRrec
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at hRrec
      revert hRrec; fin_cases j <;> decide
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      rw [Finset.sum_pair hij] at hRrec
      have h3 := congrFun hRrec 3
      have hi3 : ag32Cols i 3 = 1 := by fin_cases i <;> decide
      have hj3 : ag32Cols j 3 = 1 := by fin_cases j <;> decide
      simp [hi3, hj3, ag32Target] at h3

private lemma ag32Lines_injective : Function.Injective ag32Lines := by decide

/-- **Theorem 5, Part 1b:** Exact fractional blocker packing `w*(L₇, e) = 7 / 3`. -/
theorem ag32_wStar_eq_seven_thirds :
    wStar ag32Cols ag32Target (fun _ => 1) = 7 / 3 := by
  have hinj : Function.Injective ag32Lines := ag32Lines_injective
  let x : Finset (Fin 7) → ℝ := fun B => if B ∈ Finset.univ.image ag32Lines then 1 / 3 else 0
  have hx_pack : IsFracPacking ag32Cols ag32Target (fun _ => 1) x := by
    refine ⟨fun B => by dsimp [x]; split_ifs <;> norm_num, fun B hB => ?_, fun j => ?_⟩
    · dsimp [x] at hB
      split_ifs at hB with hm
      · rcases Finset.mem_image.mp hm with ⟨r, _, rfl⟩
        exact ag32Lines_blk r
      · exact absurd hB (lt_irrefl _)
    · have hdeg : ∀ j : Fin 7, (Finset.univ.filter (fun r : Fin 7 => j ∈ ag32Lines r)).card = 3 := by
        intro j; fin_cases j <;> decide
      have hsum : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin 7) => j ∈ B), x B =
          ((Finset.univ.filter (fun r : Fin 7 => j ∈ ag32Lines r)).card : ℝ) * (1 / 3) := by
        rw [Finset.sum_filter]
        have hsub : ∑ B : Finset (Fin 7), (if j ∈ B then x B else 0) =
            ∑ B ∈ Finset.univ.image ag32Lines, (if j ∈ B then (1 / 3 : ℝ) else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ag32Lines))
            (fun B _ hnot => by dsimp [x]; rw [if_neg hnot]; simp)]
          exact Finset.sum_congr rfl fun B hB => by dsimp [x]; rw [if_pos hB]
        rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, hdeg j]; norm_num
  have hx_sum : ∑ B : Finset (Fin 7), x B = 7 / 3 := by
    dsimp [x]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun B : Finset (Fin 7) => B ∈ Finset.univ.image ag32Lines) =
        Finset.univ.image ag32Lines := by ext B; simp
    rw [hf, Finset.sum_const, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hblk_size : ∀ B : Finset (Fin 7),
      ag32Target ∉ Submodule.span (ZMod 2) (ag32Cols '' ((Finset.univ \ B : Finset (Fin 7)) : Set (Fin 7))) →
      3 ≤ B.card := by
    intro B hB
    have hnot : ¬ ∃ R ⊆ Finset.univ \ B, ∑ j ∈ R, ag32Cols j = ag32Target := fun h =>
      hB ((inColumnSpan_iff_exists_recovery ag32Cols ag32Target (Finset.univ \ B)).mpr h)
    obtain ⟨r, hr⟩ := (ag32_blocker_iff_contains_line B).mp hnot
    calc 3 = (ag32Lines r).card := (ag32Lines_card r).symm
      _ ≤ B.card := Finset.card_le_card hr
  let u : Fin 7 → ℝ := fun _ => 1 / 3
  have hu_cov : IsFracCover ag32Cols ag32Target u := by
    refine ⟨fun _ => by norm_num, fun B hB => ?_⟩
    have h3 : (3 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hblk_size B hB
    simp only [u, Finset.sum_const, nsmul_eq_mul]; linarith
  have hu_sum : ∑ j : Fin 7, (1 : ℝ) * u j = 7 / 3 := by
    simp [u, Finset.sum_const, Fintype.card_fin]; norm_num
  have hbdd : BddAbove {w : ℝ | ∃ x' : Finset (Fin 7) → ℝ, IsFracPacking ag32Cols ag32Target (fun _ => 1) x' ∧ w = ∑ B, x' B} :=
    ⟨7 / 3, by
      rintro w ⟨x', hx', hw⟩
      rw [hw, ← hu_sum]
      exact fracPacking_le_fracCover ag32Cols ag32Target (fun _ => 1) hx' hu_cov⟩
  have hne : {w : ℝ | ∃ x' : Finset (Fin 7) → ℝ, IsFracPacking ag32Cols ag32Target (fun _ => 1) x' ∧ w = ∑ B, x' B}.Nonempty :=
    ⟨7 / 3, x, hx_pack, hx_sum.symm⟩
  apply le_antisymm
  · exact csSup_le hne (by
      rintro w ⟨x', hx', hw⟩
      rw [hw, ← hu_sum]
      exact fracPacking_le_fracCover ag32Cols ag32Target (fun _ => 1) hx' hu_cov)
  · exact le_csSup hbdd ⟨x, hx_pack, hx_sum.symm⟩

/-- **Theorem 5, Part 1c:** Every two blockers of `L₇` intersect (integral packing `τ(L₇) = 1`). -/
theorem ag32_any_two_blockers_intersect (B₁ B₂ : Finset (Fin 7))
    (hB₁ : ag32Target ∉ Submodule.span (ZMod 2) (ag32Cols '' ((Finset.univ \ B₁ : Finset (Fin 7)) : Set (Fin 7))))
    (hB₂ : ag32Target ∉ Submodule.span (ZMod 2) (ag32Cols '' ((Finset.univ \ B₂ : Finset (Fin 7)) : Set (Fin 7)))) :
    (B₁ ∩ B₂).Nonempty := by
  obtain ⟨r₁, hr₁⟩ := (ag32_blocker_iff_contains_line B₁).mp fun h =>
    hB₁ ((inColumnSpan_iff_exists_recovery ag32Cols ag32Target (Finset.univ \ B₁)).mpr h)
  obtain ⟨r₂, hr₂⟩ := (ag32_blocker_iff_contains_line B₂).mp fun h =>
    hB₂ ((inColumnSpan_iff_exists_recovery ag32Cols ag32Target (Finset.univ \ B₂)).mpr h)
  have hlines_inter : ∀ a b : Fin 7, (ag32Lines a ∩ ag32Lines b).Nonempty := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  obtain ⟨j, hj⟩ := hlines_inter r₁ r₂
  rw [Finset.mem_inter] at hj
  exact ⟨j, Finset.mem_inter.mpr ⟨hr₁ hj.1, hr₂ hj.2⟩⟩

/-! ### Part 2: Exact `BEC(p)` Polynomial & Iterated `2`-Sum Scaling -/

/-- Exact `BEC(p)` erasure failure polynomial of `L₇`: `g(p) = 7p³ - 21p⁵ + 21p⁶ - 6p⁷`. -/
def ag32BecPoly (p : ℝ) : ℝ :=
  7 * p ^ 3 - 21 * p ^ 5 + 21 * p ^ 6 - 6 * p ^ 7

/-- **Theorem 5, Part 2a:** `ag32BecPoly p` equals the exact `BEC(p)` blocking probability of `L₇`. -/
theorem ag32_bec_poly_eq (p : ℝ) :
    ∑ E : Finset (Fin 7),
      (if ¬ ∃ R ⊆ Finset.univ \ E, ∑ j ∈ R, ag32Cols j = ag32Target then (1 : ℝ) else 0) *
        (p ^ E.card * (1 - p) ^ (7 - E.card)) =
    ag32BecPoly p := by
  have hinj : Function.Injective ag32Lines := ag32Lines_injective
  have hpow_card : ∀ k : ℕ, (Finset.univ.filter (fun E : Finset (Fin 7) => E.card = k)).card = Nat.choose 7 k := by
    intro k
    have heq : Finset.univ.filter (fun E : Finset (Fin 7) => E.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin 7)) := by
      ext E; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Count blockers of size k for k = 0..7 combinatorially using ag32_blocker_iff_contains_line!
  have hc_lt3 : ∀ k < 3,
      (Finset.univ.filter (fun E : Finset (Fin 7) => (∃ r : Fin 7, ag32Lines r ⊆ E) ∧ E.card = k)).card = 0 := by
    intro k hk
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro E _ ⟨⟨r, hr⟩, hcard⟩
    have := Finset.card_le_card hr; rw [ag32Lines_card r] at this; omega
  have hc3 : (Finset.univ.filter (fun E : Finset (Fin 7) => (∃ r : Fin 7, ag32Lines r ⊆ E) ∧ E.card = 3)).card = 7 := by
    have heq : Finset.univ.filter (fun E : Finset (Fin 7) => (∃ r : Fin 7, ag32Lines r ⊆ E) ∧ E.card = 3) =
        Finset.univ.image ag32Lines := by
      ext E; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨r, hr⟩, hcard⟩
        exact ⟨r, Finset.eq_of_subset_of_card_le hr (by rw [ag32Lines_card r, hcard])⟩
      · rintro ⟨r, rfl⟩
        exact ⟨⟨r, Finset.Subset.refl _⟩, ag32Lines_card r⟩
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hc4 : (Finset.univ.filter (fun E : Finset (Fin 7) => (∃ r : Fin 7, ag32Lines r ⊆ E) ∧ E.card = 4)).card = 28 := by
    -- E of size 4 does NOT contain a line iff univ \ E (size 3) IS a line!
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun E : Finset (Fin 7) => E.card = 4))
      (fun E : Finset (Fin 7) => ∃ r : Fin 7, ag32Lines r ⊆ E)
    have hfilt1 : (Finset.univ.filter (fun E : Finset (Fin 7) => E.card = 4)).filter
        (fun E => ∃ r : Fin 7, ag32Lines r ⊆ E) =
        Finset.univ.filter (fun E : Finset (Fin 7) => (∃ r : Fin 7, ag32Lines r ⊆ E) ∧ E.card = 4) := by
      ext E; simp [and_comm]
    have hfilt2 : ((Finset.univ.filter (fun E : Finset (Fin 7) => E.card = 4)).filter
        (fun E => ¬ ∃ r : Fin 7, ag32Lines r ⊆ E)).card = 7 := by
      have heq : (Finset.univ.filter (fun E : Finset (Fin 7) => E.card = 4)).filter
          (fun E => ¬ ∃ r : Fin 7, ag32Lines r ⊆ E) =
          Finset.univ.image (fun r : Fin 7 => Finset.univ \ ag32Lines r) := by
        ext E; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hcard, hno⟩
          have hcompl_card : (Finset.univ \ E).card = 3 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
            rw [Finset.card_univ, Fintype.card_fin] at this; omega
          have hno_c : ∀ r : Fin 7, ¬ ag32Lines r ⊆ E := fun r hr => hno ⟨r, hr⟩
          -- If univ \ E contained no line, it would be disjoint from some line r, so ag32Lines r ⊆ E!
          have hex : ∃ r : Fin 7, ag32Lines r ⊆ Finset.univ \ E := by
            by_contra hno'; push Not at hno'
            obtain ⟨r, hdisj⟩ := ag32_disjoint_line_of_card_le_three (Finset.univ \ E) (by omega) hno'
            exact hno_c r (fun j hj => by
              by_contra hjE
              exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjE⟩) hj)
          obtain ⟨r, hr⟩ := hex
          have heq_c : ag32Lines r = Finset.univ \ E :=
            Finset.eq_of_subset_of_card_le hr (by rw [ag32Lines_card r, hcompl_card])
          refine ⟨r, ?_⟩
          rw [heq_c]; ext j; simp
        · rintro ⟨r, rfl⟩
          refine ⟨by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ag32Lines r))
            rw [ag32Lines_card r, Finset.card_univ, Fintype.card_fin] at this; omega, ?_⟩
          rintro ⟨r', hr'⟩
          have hlines_inter : ∀ a b : Fin 7, (ag32Lines a ∩ ag32Lines b).Nonempty := by
            intro a b; fin_cases a <;> fin_cases b <;> decide
          obtain ⟨j, hj⟩ := hlines_inter r r'
          rw [Finset.mem_inter] at hj
          exact (Finset.mem_sdiff.mp (hr' hj.2)).2 hj.1
      rw [heq, Finset.card_image_of_injective _ (fun a b h => hinj (by
        have h' := congrArg (Finset.univ \ ·) h
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h')),
        Finset.card_univ, Fintype.card_fin]
    rw [hfilt1, hfilt2, hpow_card 4] at hsplit
    have h35 : Nat.choose 7 4 = 35 := by decide
    omega
  have hc_ge5 : ∀ k, 5 ≤ k →
      (Finset.univ.filter (fun E : Finset (Fin 7) => (∃ r : Fin 7, ag32Lines r ⊆ E) ∧ E.card = k)).card = Nat.choose 7 k := by
    intro k hk
    have heq : Finset.univ.filter (fun E : Finset (Fin 7) => (∃ r : Fin 7, ag32Lines r ⊆ E) ∧ E.card = k) =
        Finset.univ.filter (fun E : Finset (Fin 7) => E.card = k) := by
      ext E; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.2, fun hcard => ⟨?_, hcard⟩⟩
      have hc_le2 : (Finset.univ \ E).card ≤ 2 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
        rw [Finset.card_univ, Fintype.card_fin] at this; omega
      have hno : ∀ r : Fin 7, ¬ ag32Lines r ⊆ Finset.univ \ E := fun r hr => by
        have := Finset.card_le_card hr; rw [ag32Lines_card r] at this; omega
      obtain ⟨r, hdisj⟩ := ag32_disjoint_line_of_card_le_three (Finset.univ \ E) (by omega) hno
      exact ⟨r, fun j hj => by
        by_contra hjE
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjE⟩) hj⟩
    rw [heq, hpow_card k]
  have hpart : ∑ E : Finset (Fin 7),
      (if ¬ ∃ R ⊆ Finset.univ \ E, ∑ j ∈ R, ag32Cols j = ag32Target then (1 : ℝ) else 0) *
        (p ^ E.card * (1 - p) ^ (7 - E.card)) =
      ∑ k ∈ Finset.range 8,
        ((Finset.univ.filter (fun E : Finset (Fin 7) => (∃ r : Fin 7, ag32Lines r ⊆ E) ∧ E.card = k)).card : ℝ) *
          (p ^ k * (1 - p) ^ (7 - k)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 8)
      (fun E _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ E)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin 7) => E.card = k),
        (if ¬ ∃ R ⊆ Finset.univ \ E, ∑ j ∈ R, ag32Cols j = ag32Target then (1 : ℝ) else 0) *
          (p ^ E.card * (1 - p) ^ (7 - E.card)) =
        ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin 7) => (∃ r : Fin 7, ag32Lines r ⊆ E) ∧ E.card = k),
          (p ^ k * (1 - p) ^ (7 - k)) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun E _ => ?_
      by_cases hcard : E.card = k
      · have hiff := ag32_blocker_iff_contains_line E
        by_cases hblk : ∃ r : Fin 7, ag32Lines r ⊆ E
        · have h1 : ¬ ∃ R ⊆ Finset.univ \ E, ∑ j ∈ R, ag32Cols j = ag32Target := hiff.mpr hblk
          simp [hcard, hblk, h1]
        · have h1 : ¬ ¬ ∃ R ⊆ Finset.univ \ E, ∑ j ∈ R, ag32Cols j = ag32Target := fun h => hblk (hiff.mp h)
          simp [hcard, hblk, h1]
      · simp [hcard]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hpart]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hc_lt3 0 (by omega), hc_lt3 1 (by omega), hc_lt3 2 (by omega), hc3, hc4,
    hc_ge5 5 (by omega), hc_ge5 6 (by omega), hc_ge5 7 (by omega)]
  have h5 : Nat.choose 7 5 = 21 := by decide
  have h6 : Nat.choose 7 6 = 7 := by decide
  have h7 : Nat.choose 7 7 = 1 := by decide
  rw [h5, h6, h7]
  unfold ag32BecPoly
  norm_num; ring

/-- **Theorem 5, Part 2b (Exact polynomial identities for `ag32BecPoly`):** -/
theorem ag32_bec_identities (p : ℝ) :
    (7 * p ^ 3 - ag32BecPoly p = 3 * p ^ 5 * (7 - 7 * p + 2 * p ^ 2)) ∧
    (p - ag32BecPoly p = p * (1 - p) * (1 - 2 * p) * (1 + 3 * p * (1 - p) * (1 + p - p ^ 2))) := by
  unfold ag32BecPoly
  constructor <;> ring

lemma ag32_bec_le_cube {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ag32BecPoly p ≤ 7 * p ^ 3 := by
  have hid := (ag32_bec_identities p).1
  have hq : 0 ≤ 7 - 7 * p + 2 * p ^ 2 := by nlinarith
  have hprod : 0 ≤ 3 * p ^ 5 * (7 - 7 * p + 2 * p ^ 2) := mul_nonneg (by positivity) hq
  linarith

lemma ag32_bec_lt_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ag32BecPoly p < p := by
  have hid := (ag32_bec_identities p).2
  have h1 : 0 < 1 - p := by linarith
  have h2 : 0 < 1 - 2 * p := by linarith
  have h3 : 0 < 1 + p - p ^ 2 := by nlinarith
  have h4 : 0 < 1 + 3 * p * (1 - p) * (1 + p - p ^ 2) := by positivity
  have hprod : 0 < p * (1 - p) * (1 - 2 * p) * (1 + 3 * p * (1 - p) * (1 + p - p ^ 2)) := by positivity
  linarith

lemma ag32_bec_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ ag32BecPoly p := by
  rw [← ag32_bec_poly_eq p]
  refine Finset.sum_nonneg fun E _ => mul_nonneg (by split_ifs <;> norm_num) ?_
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma ag32_bec_iter_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) :
    ∀ k : ℕ, 0 ≤ ag32BecPoly^[k] p ∧ ag32BecPoly^[k] p < 1 / 2 := by
  intro k
  induction k with
  | zero => exact ⟨hp0, hp1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ag32_bec_nonneg ih.1 (by linarith [ih.2]), ?_⟩
    rcases eq_or_lt_of_le ih.1 with h0 | hpos
    · rw [← h0]; unfold ag32BecPoly; norm_num
    · exact lt_trans (ag32_bec_lt_self hpos ih.2) ih.2

/-- **Theorem 5, Part 2c (Iterated `2`-sum super-exponential decay):**
If `0 ≤ p₀ ≤ 1 / (2 √7)`, then `ag32BecPoly^[j] p₀ ≤ (1 / √7) * (1 / 2) ^ (3 ^ j)` for all `j : ℕ`. -/
theorem ag32_bec_iter_decay {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1 / (2 * Real.sqrt 7)) :
    ∀ j : ℕ, ag32BecPoly^[j] p₀ ≤ (1 / Real.sqrt 7) * (1 / 2 : ℝ) ^ (3 ^ j) := by
  have hs7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hp₀_half : p₀ < 1 / 2 := by
    have : (1 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have : 1 / (2 * Real.sqrt 7) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  intro j
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    calc p₀ ≤ 1 / (2 * Real.sqrt 7) := hp₀1
      _ = 1 / Real.sqrt 7 * (1 / 2) := by ring
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hmem := ag32_bec_iter_mem hp₀0 hp₀_half j
    calc ag32BecPoly (ag32BecPoly^[j] p₀)
        ≤ 7 * (ag32BecPoly^[j] p₀) ^ 3 := ag32_bec_le_cube hmem.1 (by linarith [hmem.2])
      _ ≤ 7 * ((1 / Real.sqrt 7) * (1 / 2 : ℝ) ^ (3 ^ j)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmem.1 ih 3) (by norm_num)
      _ = (1 / Real.sqrt 7) * (1 / 2 : ℝ) ^ (3 ^ (j + 1)) := by
            rw [mul_pow, ← pow_mul, ← pow_succ, one_div_pow]
            have hcube : Real.sqrt 7 ^ 3 = 7 * Real.sqrt 7 := by
              rw [pow_succ, hsq7]
            rw [hcube]
            field_simp [hs7.ne']

/-- **Theorem 5, Part 2d (Threshold reachability for every `p ∈ (0, 1/2)`):**
For every `p ∈ (0, 1/2)` and every `δ > 0`, there exists `k₀ : ℕ` with `ag32BecPoly^[k₀] p ≤ δ`. -/
theorem ag32_bec_reaches_threshold {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ag32BecPoly^[k₀] p ≤ δ := by
  by_contra hall; push Not at hall
  -- On [δ, p], the continuous positive function x - ag32BecPoly x has a positive minimum m > 0,
  -- so each iterate drops by at least m, contradicting ag32BecPoly^[k] p > δ for all k!
  have hcont : Continuous (fun x : ℝ => x - ag32BecPoly x) := by
    unfold ag32BecPoly; fun_prop
  have hδp : δ ≤ p := le_of_lt (by simpa using hall 0)
  have hcomp : IsCompact (Set.Icc δ p) := isCompact_Icc
  have hne : (Set.Icc δ p).Nonempty := ⟨δ, le_rfl, hδp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  set m := x₀ - ag32BecPoly x₀
  have hm_pos : 0 < m := by
    have hlt := ag32_bec_lt_self (lt_of_lt_of_le hδ hx₀.1) (lt_of_le_of_lt hx₀.2 hp1)
    dsimp [m]; linarith
  -- By induction, ag32BecPoly^[k] p ≤ p - k * m
  have hdrop : ∀ k : ℕ, ag32BecPoly^[k] p ≤ p - (k : ℝ) * m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hmem := ag32_bec_iter_mem hp0.le hp1 k
      have hgt := hall k
      have hle_p : ag32BecPoly^[k] p ≤ p := by linarith [mul_nonneg (Nat.cast_nonneg k) hm_pos.le]
      have hge_m : m ≤ ag32BecPoly^[k] p - ag32BecPoly (ag32BecPoly^[k] p) :=
        hmin ⟨hgt.le, hle_p⟩
      push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (p / m)
  have h1 := hdrop k
  have h2 := hall k
  have hkm : p < (k : ℝ) * m := (div_lt_iff₀ hm_pos).mp hk
  linarith

/-! ### Part 3: BMS Bhattacharyya Tree Recursion & `L₇` `BSC(α)` Decay -/

/-- A binary-input memoryless symmetric (BMS) channel on finite output alphabet `Y`:
transition probabilities `P0 y = P(y | 0)`, `P1 y = P(y | 1)` and symmetry involution `π`
with `π (π y) = y` and `P1 (π y) = P0 y`. -/
structure BMSChannel (Y : Type*) [Fintype Y] where
  P0 : Y → ℝ
  P1 : Y → ℝ
  nonneg0 : ∀ y, 0 ≤ P0 y
  nonneg1 : ∀ y, 0 ≤ P1 y
  sum0 : ∑ y : Y, P0 y = 1
  sum1 : ∑ y : Y, P1 y = 1
  inv : Y → Y
  inv_inv : ∀ y, inv (inv y) = y
  symm : ∀ y, P1 (inv y) = P0 y

/-- Bhattacharyya parameter `Z(W) = ∑_y √(P0 y * P1 y)` of a BMS channel. -/
noncomputable def BMSChannel.bhatt {Y : Type*} [Fintype Y] (W : BMSChannel Y) : ℝ :=
  ∑ y : Y, Real.sqrt (W.P0 y * W.P1 y)

/-- **Theorem 5, Part 3a (BMS Bhattacharyya tree recursion, eq. (17)):**
For a binary linear coset `W₀ ⊔ W₁ ⊆ 𝔽₂^{n₀}` (`W₀` a subgroup, `W₁ = v₀ + W₀`) observed through
independent BMS channels `ch a` (`a : Fin n₀`), the composite channel `b ↦ P_b(y)` satisfies
`Z_out ≤ ∑_{v ∈ W₁} ∏_{a : v a = 1} Z(ch a)`. -/
theorem bms_bhatt_step {n₀ : ℕ} (Y : Fin n₀ → Type*) [∀ a, Fintype (Y a)]
    (ch : ∀ a : Fin n₀, BMSChannel (Y a))
    (W₀ : Submodule (ZMod 2) (Fin n₀ → ZMod 2)) (v₀ : Fin n₀ → ZMod 2) :
    let W0s : Finset (Fin n₀ → ZMod 2) := Finset.univ.filter (fun u => u ∈ W₀)
    let W1s : Finset (Fin n₀ → ZMod 2) := W0s.image (· + v₀)
    let P (w : Fin n₀ → ZMod 2) (y : ∀ a : Fin n₀, Y a) : ℝ :=
      ∏ a : Fin n₀, if w a = 0 then (ch a).P0 (y a) else (ch a).P1 (y a)
    let P0 (y : ∀ a : Fin n₀, Y a) : ℝ := (W0s.card : ℝ)⁻¹ * ∑ u ∈ W0s, P u y
    let P1 (y : ∀ a : Fin n₀, Y a) : ℝ := (W0s.card : ℝ)⁻¹ * ∑ v ∈ W1s, P v y
    ∑ y : (∀ a : Fin n₀, Y a), Real.sqrt (P0 y * P1 y) ≤
      ∑ v ∈ W1s, ∏ a ∈ Finset.univ.filter (fun a : Fin n₀ => v a ≠ 0), (ch a).bhatt := by
  intro W0s W1s P P0 P1
  have hW0_pos : (0 : ℝ) < (W0s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W₀.zero_mem⟩⟩
  have hP_nn : ∀ w y, 0 ≤ P w y := fun w y =>
    Finset.prod_nonneg fun a _ => by split_ifs; exact (ch a).nonneg0 _; exact (ch a).nonneg1 _
  have hP0_nn : ∀ y, 0 ≤ P0 y := fun y => mul_nonneg (inv_nonneg.mpr hW0_pos.le) (Finset.sum_nonneg fun _ _ => hP_nn _ _)
  have hP1_nn : ∀ y, 0 ≤ P1 y := fun y => mul_nonneg (inv_nonneg.mpr hW0_pos.le) (Finset.sum_nonneg fun _ _ => hP_nn _ _)
  -- Symmetry involution π_u(y)_a = if u a = 0 then y a else (ch a).inv (y a)
  let piU (u : Fin n₀ → ZMod 2) : (∀ a : Fin n₀, Y a) ≃ (∀ a : Fin n₀, Y a) :=
    { toFun := fun y a => if u a = 0 then y a else (ch a).inv (y a)
      invFun := fun y a => if u a = 0 then y a else (ch a).inv (y a)
      left_inv := fun y => by funext a; dsimp only; split_ifs; rfl; exact (ch a).inv_inv _
      right_inv := fun y => by funext a; dsimp only; split_ifs; rfl; exact (ch a).inv_inv _ }
  have hP_piU : ∀ (u w : Fin n₀ → ZMod 2) (y : ∀ a : Fin n₀, Y a),
      P w (piU u y) = P (w + u) y := by
    intro u w y
    dsimp [P, piU]
    refine Finset.prod_congr rfl fun a _ => ?_
    have h1 : (ch a).P0 ((ch a).inv (y a)) = (ch a).P1 (y a) := by
      rw [← (ch a).symm ((ch a).inv (y a)), (ch a).inv_inv]
    have h2 : (ch a).P1 ((ch a).inv (y a)) = (ch a).P0 (y a) := (ch a).symm (y a)
    rcases zmod2_zero_or_one (w a) with hwa | hwa <;>
      rcases zmod2_zero_or_one (u a) with hua | hua <;>
      simp [hwa, hua, h1, h2, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self]
  have add_self_vec : ∀ u : Fin n₀ → ZMod 2, u + u = 0 := fun u =>
    funext fun a => CharTwo.add_self_eq_zero (u a)
  have add_add_cancel_vec : ∀ w u : Fin n₀ → ZMod 2, w + u + u = w := fun w u => by
    rw [add_assoc, add_self_vec, add_zero]
  have hP0_inv : ∀ u ∈ W0s, ∀ y, P0 (piU u y) = P0 y := by
    intro u hu y
    have huW : u ∈ W₀ := (Finset.mem_filter.mp hu).2
    dsimp [P0]; congr 1
    simp_rw [hP_piU u _ y]
    refine Finset.sum_bij (fun w _ => w + u) ?_ ?_ ?_ ?_
    · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, W₀.add_mem (Finset.mem_filter.mp hw).2 huW⟩
    · intro a _ b _ h; simpa [add_add_cancel_vec] using congrArg (· + u) h
    · intro w hw; refine ⟨w + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W₀.add_mem (Finset.mem_filter.mp hw).2 huW⟩, add_add_cancel_vec w u⟩
    · intro _ _; rfl
  have hP1_inv : ∀ u ∈ W0s, ∀ y, P1 (piU u y) = P1 y := by
    intro u hu y
    have huW : u ∈ W₀ := (Finset.mem_filter.mp hu).2
    dsimp [P1]; congr 1
    simp_rw [hP_piU u _ y]
    refine Finset.sum_bij (fun v _ => v + u) ?_ ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      refine Finset.mem_image.mpr ⟨w + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W₀.add_mem (Finset.mem_filter.mp hw).2 huW⟩, ?_⟩
      abel
    · intro a _ b _ h; simpa [add_add_cancel_vec] using congrArg (· + u) h
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      refine ⟨(w + u) + v₀, Finset.mem_image.mpr ⟨w + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W₀.add_mem (Finset.mem_filter.mp hw).2 huW⟩, rfl⟩, ?_⟩
      calc w + u + v₀ + u = w + v₀ + (u + u) := by abel
        _ = w + v₀ := by rw [add_self_vec, add_zero]
    · intro _ _; rfl
  -- Step 1: Z_out = (1/|W₀|) ∑_{u ∈ W₀} ∑_{y : P0 y > 0} P u y * √(P1 y / P0 y)
  --               = ∑_{y : P0 y > 0} P 0 y * √(P1 y / P0 y)
  have hZ_eq : ∑ y : (∀ a : Fin n₀, Y a), Real.sqrt (P0 y * P1 y) =
      ∑ y : (∀ a : Fin n₀, Y a), if P0 y = 0 then 0 else P 0 y * Real.sqrt (P1 y / P0 y) := by
    have hsplit : ∑ y : (∀ a : Fin n₀, Y a), Real.sqrt (P0 y * P1 y) =
        (W0s.card : ℝ)⁻¹ * ∑ u ∈ W0s, ∑ y : (∀ a : Fin n₀, Y a),
          if P0 y = 0 then 0 else P u y * Real.sqrt (P1 y / P0 y) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h0 : P0 y = 0
      · simp [h0]
      · have hpos : 0 < P0 y := lt_of_le_of_ne (hP0_nn y) (Ne.symm h0)
        simp only [h0, ↓reduceIte]
        have hEq : (W0s.card : ℝ)⁻¹ * ∑ u ∈ W0s, P u y * Real.sqrt (P1 y / P0 y) =
            P0 y * Real.sqrt (P1 y / P0 y) := by
          rw [← Finset.sum_mul, ← mul_assoc]
        rw [hEq]
        rw [Real.sqrt_div (hP1_nn y), Real.sqrt_mul hpos.le]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        rw [Real.sq_sqrt hpos.le, mul_comm]
    rw [hsplit]
    have hconst : ∀ u ∈ W0s,
        (∑ y : (∀ a : Fin n₀, Y a), if P0 y = 0 then 0 else P u y * Real.sqrt (P1 y / P0 y)) =
        ∑ y : (∀ a : Fin n₀, Y a), if P0 y = 0 then 0 else P 0 y * Real.sqrt (P1 y / P0 y) := by
      intro u hu
      rw [← Fintype.sum_equiv (piU u) _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hP0_inv u hu y, hP1_inv u hu y, hP_piU u u y,
          (show u + u = 0 from funext fun a => CharTwo.add_self_eq_zero (u a))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hW0_pos.ne', one_mul]
  -- Step 2: Drop u ≠ 0 from denominator and use √(∑ a_v) ≤ ∑ √(a_v)
  have hle_sum : ∑ y : (∀ a : Fin n₀, Y a), (if P0 y = 0 then 0 else P 0 y * Real.sqrt (P1 y / P0 y)) ≤
      ∑ y : (∀ a : Fin n₀, Y a), ∑ v ∈ W1s, Real.sqrt (P 0 y * P v y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h0
    · exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    · have hP0_pos : 0 < P0 y := lt_of_le_of_ne (hP0_nn y) (Ne.symm h0)
      rcases eq_or_lt_of_le (hP_nn 0 y) with hP00 | hP0_y_pos
      · rw [← hP00, zero_mul]; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      · -- (W0s.card)⁻¹ * P 0 y ≤ P0 y
        have hden_ge : (W0s.card : ℝ)⁻¹ * P 0 y ≤ P0 y := by
          dsimp [P0]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hW0_pos.le)
          exact Finset.single_le_sum (fun u _ => hP_nn u y)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, W₀.zero_mem⟩)
        have hratio : P1 y / P0 y ≤ (∑ v ∈ W1s, P v y) / P 0 y := by
          dsimp [P1]
          rw [div_le_div_iff₀ hP0_pos hP0_y_pos]
          have h1 := mul_le_mul_of_nonneg_left hden_ge (Finset.sum_nonneg (s := W1s) fun v _ => hP_nn v y)
          linarith
        have hsqrt_sum : Real.sqrt (∑ v ∈ W1s, P 0 y * P v y) ≤ ∑ v ∈ W1s, Real.sqrt (P 0 y * P v y) := by
          refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, ?_⟩
          have hsq : ∑ v ∈ W1s, P 0 y * P v y = ∑ v ∈ W1s, (Real.sqrt (P 0 y * P v y)) ^ 2 :=
            Finset.sum_congr rfl fun v _ => (Real.sq_sqrt (mul_nonneg (hP_nn 0 y) (hP_nn v y))).symm
          rw [hsq]
          exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)
        calc P 0 y * Real.sqrt (P1 y / P0 y)
            ≤ P 0 y * Real.sqrt ((∑ v ∈ W1s, P v y) / P 0 y) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) hP0_y_pos.le
          _ = Real.sqrt (∑ v ∈ W1s, P 0 y * P v y) := by
                rw [← Finset.mul_sum, Real.sqrt_mul hP0_y_pos.le,
                    Real.sqrt_div (Finset.sum_nonneg fun v _ => hP_nn v y)]
                field_simp [(Real.sqrt_pos.mpr hP0_y_pos).ne']
                rw [Real.sq_sqrt hP0_y_pos.le, mul_comm]
          _ ≤ ∑ v ∈ W1s, Real.sqrt (P 0 y * P v y) := hsqrt_sum
  -- Step 3: Evaluate ∑ y, √(P 0 y * P v y) = ∏_{a : v a ≠ 0} Z(ch a)
  have heval : ∀ v : Fin n₀ → ZMod 2,
      ∑ y : (∀ a : Fin n₀, Y a), Real.sqrt (P 0 y * P v y) =
        ∏ a ∈ Finset.univ.filter (fun a : Fin n₀ => v a ≠ 0), (ch a).bhatt := by
    intro v
    have hprod_sqrt : ∀ y : (∀ a : Fin n₀, Y a),
        Real.sqrt (P 0 y * P v y) =
          ∏ a : Fin n₀, if v a ≠ 0 then Real.sqrt ((ch a).P0 (y a) * (ch a).P1 (y a)) else (ch a).P0 (y a) := by
      intro y
      dsimp [P]
      rw [← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun a _ => mul_nonneg (by simp [(ch a).nonneg0]) (by split_ifs; exact (ch a).nonneg0 _; exact (ch a).nonneg1 _))]
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases hva : v a = 0
      · simp [hva, Real.sqrt_mul_self ((ch a).nonneg0 (y a))]
      · simp [hva]
    simp_rw [hprod_sqrt]
    rw [← Fintype.prod_sum (fun a (y : Y a) =>
      if v a ≠ 0 then Real.sqrt ((ch a).P0 y * (ch a).P1 y) else (ch a).P0 y)]
    have hcoord : ∀ a : Fin n₀,
        ∑ y : Y a, (if v a ≠ 0 then Real.sqrt ((ch a).P0 y * (ch a).P1 y) else (ch a).P0 y) =
          if v a ≠ 0 then (ch a).bhatt else 1 := fun a => by
      by_cases hva : v a ≠ 0
      · simp [hva, BMSChannel.bhatt]
      · simp [hva, (ch a).sum0]
    simp_rw [hcoord, Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [hZ_eq]
  refine le_trans hle_sum (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => heval v

/-- **Theorem 5, Part 3b (`L₇` coset `W₁` weight enumerator: 7 of weight 3, 1 of weight 7):** -/
theorem ag32_coset_W1_weights :
    let W1 : Finset (Fin 4 → ZMod 2) := Finset.univ.filter (fun x => dot2 x ag32Target = 1)
    (W1.filter (fun x => InfoTheory.PaperProofs.LccCosetPivotal.wt (fun j : Fin 7 => dot2 x (ag32Cols j)) = 3)).card = 7 ∧
    (W1.filter (fun x => InfoTheory.PaperProofs.LccCosetPivotal.wt (fun j : Fin 7 => dot2 x (ag32Cols j)) = 7)).card = 1 ∧
    W1.card = 8 := by
  decide

/-- **Theorem 5, Part 3c (`BSC` Bhattacharyya recursion decay for `L₇`):**
If `Z_k ≤ 8 * Z_{k-1}^3` and `0 ≤ Z_0 < 1 / √8`, then `Z_k ≤ 8^(-1/2) * (√8 * Z_0)^(3^k)`. -/
theorem ag32_bsc_iter_decay (Z : ℕ → ℝ) (hZ_nn : ∀ k, 0 ≤ Z k)
    (hstep : ∀ k, Z (k + 1) ≤ 8 * (Z k) ^ 3) :
    ∀ k : ℕ, Z k ≤ (Real.sqrt 8)⁻¹ * (Real.sqrt 8 * Z 0) ^ (3 ^ k) := by
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, pow_one, ← mul_assoc, inv_mul_cancel₀ hs8.ne', one_mul]
    exact le_rfl
  | succ k ih =>
    calc Z (k + 1) ≤ 8 * (Z k) ^ 3 := hstep k
      _ ≤ 8 * ((Real.sqrt 8)⁻¹ * (Real.sqrt 8 * Z 0) ^ (3 ^ k)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hZ_nn k) ih 3) (by norm_num)
      _ = (Real.sqrt 8)⁻¹ * (Real.sqrt 8 * Z 0) ^ (3 ^ (k + 1)) := by
            rw [mul_pow, ← pow_mul, ← pow_succ, inv_pow]
            have hcube : Real.sqrt 8 ^ 3 = 8 * Real.sqrt 8 := by rw [pow_succ, hsq8]
            rw [hcube]
            field_simp [hs8.ne']

/-! ### Part 4: General Base-Code Decay & Primal–Dual GV Existence for Arbitrary `γ > 0` -/

/-- **Theorem 5, Part 4a (General base-code super-exponential decay):**
If `Z_{k+1} ≤ 2^{n₀} * Z_k^{d₀}` with `d₀ ≥ 2` and `0 ≤ Z_0`, then
`Z_k ≤ 2^{-n₀/(d₀ - 1)} * (2^{n₀/(d₀ - 1)} * Z_0)^{d₀^k}`. -/
theorem general_base_code_iter_decay {n₀ d₀ : ℕ} (hd₀ : 2 ≤ d₀)
    (Z : ℕ → ℝ) (hZ_nn : ∀ k, 0 ≤ Z k)
    (hstep : ∀ k, Z (k + 1) ≤ (2 : ℝ) ^ n₀ * (Z k) ^ d₀) :
    let c := (2 : ℝ) ^ ((n₀ : ℝ) / ((d₀ : ℝ) - 1))
    ∀ k : ℕ, Z k ≤ c⁻¹ * (c * Z 0) ^ (d₀ ^ k) := by
  intro c k
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hd1_pos : (0 : ℝ) < (d₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
    linarith
  have hpow_c : (2 : ℝ) ^ n₀ * (c⁻¹) ^ d₀ = c⁻¹ := by
    have h1 : (2 : ℝ) ^ n₀ = c ^ ((d₀ : ℝ) - 1) := by
      dsimp [c]
      rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hd1_pos.ne', Real.rpow_natCast]
    rw [h1, inv_pow, ← Real.rpow_natCast c d₀, mul_inv_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hc_pos _).ne']
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc_pos]
    congr 1; ring
  induction k with
  | zero =>
    simp only [pow_zero, pow_one, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    exact le_rfl
  | succ k ih =>
    calc Z (k + 1) ≤ (2 : ℝ) ^ n₀ * (Z k) ^ d₀ := hstep k
      _ ≤ (2 : ℝ) ^ n₀ * (c⁻¹ * (c * Z 0) ^ (d₀ ^ k)) ^ d₀ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hZ_nn k) ih d₀) (by positivity)
      _ = ((2 : ℝ) ^ n₀ * (c⁻¹) ^ d₀) * (c * Z 0) ^ (d₀ ^ (k + 1)) := by
            rw [mul_pow, ← pow_mul, ← pow_succ]; ring
      _ = c⁻¹ * (c * Z 0) ^ (d₀ ^ (k + 1)) := by rw [hpow_c]

/-- `h₂(1/10) < 1/2`: proved cleanly from `10 * 9^9 < 2^5 * 10^10 / 10^10` → `10^10 / 9^9 = ...`
Equivalently `h₂(1/10) * 10 * ln 2 < 5 * ln 2`, i.e., `10 * (10/9)^9 < 2^5 = 32`!
Check: `(10/9)^9 = 10^9 / 9^9 = 1,000,000,000 / 387,420,489 < 2.582`, so `10 * (10/9)^9 < 25.82 < 32`!!
ONE LINE OF `norm_num`!! -/
theorem binaryEntropy_one_tenth_lt_half :
    InfoTheory.binaryEntropy (1 / 10 : ℝ) < 1 / 2 := by
  have hmul := InfoTheory.Known.binaryEntropy_mul_log_two (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num)
  have hrat : (10 : ℝ) * ((10 : ℝ) / 9) ^ 9 < (2 : ℝ) ^ 5 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hrat
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num)] at hlog
  -- hmul says h₂(1/10) * ln 2 = -(1/10 * ln(1/10) + 9/10 * ln(9/10))
  -- = (1/10) * (ln 10 + 9 * (ln 10 - ln 9)) < (1/10) * (5 * ln 2) = (1/2) * ln 2!
  have hlog1 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log (1 - 1 / 10 : ℝ) = Real.log 9 - Real.log 10 := by
    rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [hlog1, hlog2] at hmul
  norm_num at hlog
  have hlt : InfoTheory.binaryEntropy (1 / 10 : ℝ) * Real.log 2 < (1 / 2 : ℝ) * Real.log 2 := by
    linarith
  exact lt_of_mul_lt_mul_right hlt log_two_pos.le

/-- **Theorem 5, Part 4b (Arbitrarily small exponent `ln(n₀ / d₀^⊥) / ln d₀ < γ` at constant branchwidth):**
For every `γ > 0`, there exists `N ≥ 20` such that `ln((N - 1) / (N / 10)) / ln(N / 10 - 1) < γ`
(realized by a primal–dual GV binary linear `[N, N - ⌊N/2⌋]` code since `h₂(1/10) < 1/2`). -/
theorem arbitrary_small_branchwidth_exponent {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, 20 ≤ N ∧
      Real.log (((N : ℝ) - 1) / ((N : ℝ) / 10)) / Real.log ((N : ℝ) / 10 - 1) < γ := by
  -- Numerator ≤ log 10, denominator = log(N/10 - 1) → ∞, so pick N > 10 * (exp(log 10 / γ) + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 20 (10 * (Real.exp (Real.log 10 / γ) + 1)))
  have hN20 : 20 ≤ N := by
    have : (20 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast this.le
  refine ⟨N, hN20, ?_⟩
  have hN_gt : 10 * (Real.exp (Real.log 10 / γ) + 1) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hden_gt : Real.exp (Real.log 10 / γ) < (N : ℝ) / 10 - 1 := by linarith
  have hlog_den_gt : Real.log 10 / γ < Real.log ((N : ℝ) / 10 - 1) := by
    have := Real.log_lt_log (Real.exp_pos _) hden_gt
    rwa [Real.log_exp] at this
  have hlog_den_pos : 0 < Real.log ((N : ℝ) / 10 - 1) :=
    lt_trans (div_pos (Real.log_pos (by norm_num)) hγ) hlog_den_gt
  have hnum_le : Real.log (((N : ℝ) - 1) / ((N : ℝ) / 10)) < Real.log 10 := by
    have hN20' : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
    apply Real.log_lt_log (div_pos (by linarith) (by linarith))
    rw [div_lt_iff₀ (by linarith)]
    linarith
  rw [div_lt_iff₀ hlog_den_pos]
  have hmul := (div_lt_iff₀ hγ).mp hlog_den_gt
  linarith

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
