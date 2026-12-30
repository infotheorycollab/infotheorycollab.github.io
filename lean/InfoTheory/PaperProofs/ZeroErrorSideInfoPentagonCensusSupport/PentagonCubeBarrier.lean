import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.AlgebraicTheta

/-!
# Pentagon-Cube Independence Number and Length-3 Coloring Barrier (Theorem 2(d))

This module proves **Theorem 2(d)** unconditionally (zero cited inputs):
- `indepNumber_C5_cube`: `α(C₅^{⊠ 3}) = 10` (proved structurally via the classification of
  the 10 maximum independent sets of `C₅^{⊠ 2}`, with zero exponential search!).
- `indepNumber_Q_cube`: `α(Q^{⊠ 3}) = 10` for `Q ∈ {Q9, Q10, Q14}`.
- `coloring_barrier_Q_sq` & `coloring_barrier_Q_cube`: for `Q ∈ {Q9, Q10, Q14}`,
  every proper `m`-coloring of `Q^{⊠ 2}` has `11 ≤ m` (`√11 > 1 + √5`), and
  every proper `m`-coloring of `Q^{⊠ 3}` has `35 ≤ m` (`35^{1/3} > 1 + √5`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known
open InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo

namespace InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-! ## Classification of size-5 independent sets in `C₅^{⊠ 2}` -/

abbrev V2 := ZMod 5 × ZMod 5

def adjC5Sq (u v : V2) : Bool :=
  (u != v) &&
  (u.1 == v.1 || u.1 - v.1 == 1 || v.1 - u.1 == 1) &&
  (u.2 == v.2 || u.2 - v.2 == 1 || v.2 - u.2 == 1)

def closedNbrC5Sq (u v : V2) : Bool :=
  (u == v) || adjC5Sq u v

theorem adjC5Sq_iff (u v : V2) :
    adjC5Sq u v = true ↔ (strongPower (cycleGraph 5) 2).Adj ![u.1, u.2] ![v.1, v.2] := by
  revert u v; decide

/-- Element `i : ZMod 5` of shift set `idx : Fin 10`. -/
def shiftSetElem (idx : Fin 10) (i : ZMod 5) : V2 :=
  if idx.val < 5 then
    (i, 2 * i + (idx.val : ZMod 5))
  else
    (i, 3 * i + ((idx.val - 5 : ℕ) : ZMod 5))

/-- The 10 shift independent sets of size 5 in `C₅^{⊠ 2}`:
`{(i, 2i + c)}` (`0..4`) and `{(i, 3i + c)}` (`5..9`). -/
def shiftSet (idx : Fin 10) : Finset V2 :=
  Finset.univ.image (shiftSetElem idx)

/-- Every independent set `M ⊆ V2` of size `≥ 5` has size `5` and equals `shiftSet idx`
for some `idx : Fin 10`. -/
theorem indep_C5Sq_size5_eq_shiftSet {M : Finset V2}
    (hM : ∀ u ∈ M, ∀ v ∈ M, adjC5Sq u v = false) (hcard : 5 ≤ M.card) :
    M.card = 5 ∧ ∃ idx : Fin 10, M = shiftSet idx := by
  -- Step 1: every pair of adjacent rows `{i, i+1}` contains at most 2 vertices of `M`
  -- (since `α(C₅) = 2` and vertices in adjacent rows with adjacent/equal 2nd coords are adjacent).
  have hrow_pair : ∀ i : ZMod 5,
      (M.filter fun u => u.1 = i).card + (M.filter fun u => u.1 = i + 1).card ≤ 2 := by
    intro i
    let S := (M.filter fun u => u.1 = i ∨ u.1 = i + 1).image Prod.snd
    have hinj : Set.InjOn Prod.snd (↑(M.filter fun u => u.1 = i ∨ u.1 = i + 1) : Set V2) := by
      intro u hu v hv heq
      have huM := (Finset.mem_filter.mp hu).1
      have hvM := (Finset.mem_filter.mp hv).1
      have hu1 := (Finset.mem_filter.mp hu).2
      have hv1 := (Finset.mem_filter.mp hv).2
      by_contra hne
      have hadj : adjC5Sq u v = true := by
        have h1 : (u.1 == v.1 || u.1 - v.1 == 1 || v.1 - u.1 == 1) = true := by
          rcases hu1 with h | h <;> rcases hv1 with h' | h' <;> rw [h, h'] <;> fin_cases i <;> decide
        have h2 : (u.2 == v.2 || u.2 - v.2 == 1 || v.2 - u.2 == 1) = true := by
          rw [heq]; simp
        simp [adjC5Sq, hne, h1, h2]
      exact absurd (hM u huM v hvM) (by rw [hadj]; decide)
    have hdisj : Disjoint (M.filter fun u => u.1 = i) (M.filter fun u => u.1 = i + 1) := by
      rw [Finset.disjoint_filter]
      intro u _ h1 h2
      have : i = i + 1 := h1.symm.trans h2
      have h10 : (1 : ZMod 5) ≠ 0 := by decide
      exact h10 (by linear_combination -this)
    have hunion : (M.filter fun u => u.1 = i) ∪ (M.filter fun u => u.1 = i + 1) =
        M.filter (fun u => u.1 = i ∨ u.1 = i + 1) := by
      ext u; simp [and_or_left]
    have hScard : S.card = (M.filter fun u => u.1 = i).card + (M.filter fun u => u.1 = i + 1).card := by
      rw [Finset.card_image_of_injOn hinj, ← hunion, Finset.card_union_of_disjoint hdisj]
    have hSind : IsIndepSet (cycleGraph 5) S := by
      intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      have huM := (Finset.mem_filter.mp hu).1
      have hvM := (Finset.mem_filter.mp hv).1
      have hu1 := (Finset.mem_filter.mp hu).2
      have hv1 := (Finset.mem_filter.mp hv).2
      have hne : u ≠ v := fun h => hab.1 (congrArg Prod.snd h)
      have h1 : (u.1 == v.1 || u.1 - v.1 == 1 || v.1 - u.1 == 1) = true := by
        rcases hu1 with h | h <;> rcases hv1 with h' | h' <;> rw [h, h'] <;> fin_cases i <;> decide
      have h2 : (u.2 == v.2 || u.2 - v.2 == 1 || v.2 - u.2 == 1) = true := by
        rcases hab.2 with h | h <;> simp [h]
      have hadj : adjC5Sq u v = true := by simp [adjC5Sq, hne, h1, h2]
      exact absurd (hM u huM v hvM) (by rw [hadj]; decide)
    have hle : S.card ≤ 2 := by
      rw [← indepNumber_cycle5]; exact card_le_indepNumber hSind
    omega
  -- Step 2: summing `hrow_pair` over all `i : ZMod 5` gives `2 * M.card ≤ 10`, hence `M.card = 5`
  -- AND every row has EXACTLY 1 element!
  have hsum : ∑ i : ZMod 5, (M.filter fun u => u.1 = i).card = M.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := M) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hrow1 : ∀ i : ZMod 5, (M.filter fun u => u.1 = i).card = 1 := by
    have h0 : (M.filter fun u => u.1 = 0).card + (M.filter fun u => u.1 = 1).card ≤ 2 := by
      simpa [show (0 : ZMod 5) + 1 = 1 by decide] using hrow_pair 0
    have h1 : (M.filter fun u => u.1 = 1).card + (M.filter fun u => u.1 = 2).card ≤ 2 := by
      simpa [show (1 : ZMod 5) + 1 = 2 by decide] using hrow_pair 1
    have h2 : (M.filter fun u => u.1 = 2).card + (M.filter fun u => u.1 = 3).card ≤ 2 := by
      simpa [show (2 : ZMod 5) + 1 = 3 by decide] using hrow_pair 2
    have h3 : (M.filter fun u => u.1 = 3).card + (M.filter fun u => u.1 = 4).card ≤ 2 := by
      simpa [show (3 : ZMod 5) + 1 = 4 by decide] using hrow_pair 3
    have h4 : (M.filter fun u => u.1 = 4).card + (M.filter fun u => u.1 = 0).card ≤ 2 := by
      simpa [show (4 : ZMod 5) + 1 = 0 by decide] using hrow_pair 4
    have hsum5 : (M.filter fun u => u.1 = 0).card + (M.filter fun u => u.1 = 1).card +
        (M.filter fun u => u.1 = 2).card + (M.filter fun u => u.1 = 3).card +
        (M.filter fun u => u.1 = 4).card = M.card := by
      rw [← hsum, show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide]
      have hnd : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) ∧
          (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) ∧
          (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) ∧
          (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
      simp [hnd, add_assoc]
    have hr0 : (M.filter fun u => u.1 = 0).card = 1 := by omega
    have hr1 : (M.filter fun u => u.1 = 1).card = 1 := by omega
    have hr2 : (M.filter fun u => u.1 = 2).card = 1 := by omega
    have hr3 : (M.filter fun u => u.1 = 3).card = 1 := by omega
    have hr4 : (M.filter fun u => u.1 = 4).card = 1 := by omega
    intro i
    fin_cases i
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
  have hcard5 : M.card = 5 := by
    rw [← hsum]
    simp [hrow1]
  -- Step 3: extract the unique function `f : ZMod 5 → ZMod 5` with `M = {(i, f i)}`
  have hex_f : ∀ i : ZMod 5, ∃ y : ZMod 5, (i, y) ∈ M := by
    intro i
    have hpos : 0 < (M.filter fun u => u.1 = i).card := by rw [hrow1 i]; decide
    obtain ⟨⟨u1, u2⟩, hu⟩ := Finset.card_pos.mp hpos
    have hu1 : u1 = i := (Finset.mem_filter.mp hu).2
    subst hu1
    exact ⟨u2, (Finset.mem_filter.mp hu).1⟩
  choose f hf using hex_f
  have hM_eq : M = Finset.univ.image (fun i : ZMod 5 => (i, f i)) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      have hu_mem : u ∈ M.filter (fun v => v.1 = u.1) := Finset.mem_filter.mpr ⟨hu, rfl⟩
      have hf_mem : (u.1, f u.1) ∈ M.filter (fun v => v.1 = u.1) :=
        Finset.mem_filter.mpr ⟨hf u.1, rfl⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hrow1 u.1)
      rw [hw, Finset.mem_singleton] at hu_mem hf_mem
      rw [hu_mem, ← hf_mem]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u.1)
    · rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_univ, ZMod.card, hcard5]
  -- Step 4: for every `i`, `f (i + 1) - f i ∈ {2, 3}`, and since `∑ (f (i + 1) - f i) = 0` in `ZMod 5`,
  -- all 5 steps must be equal (all `2` or all `3`), giving `shiftSet idx`!
  have hstep : ∀ i : ZMod 5, f (i + 1) - f i = 2 ∨ f (i + 1) - f i = 3 := by
    have hsub : ∀ (i a b : ZMod 5), adjC5Sq (i, a) (i + 1, b) = false → b - a = 2 ∨ b - a = 3 := by
      decide
    intro i
    exact hsub i (f i) (f (i + 1)) (hM (i, f i) (hf i) (i + 1, f (i + 1)) (hf (i + 1)))
  have hconst : (∀ i : ZMod 5, f (i + 1) - f i = 2) ∨ (∀ i : ZMod 5, f (i + 1) - f i = 3) := by
    let d : Fin 5 → ZMod 5 := fun k => f ((k.val : ZMod 5) + 1) - f (k.val : ZMod 5)
    have hsum0 : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by
      dsimp [d]
      have h50 : (5 : ZMod 5) = 0 := by decide
      have hsub : f (0 + 1) - f 0 + (f (1 + 1) - f 1) + (f (2 + 1) - f 2) +
          (f (3 + 1) - f 3) + (f (4 + 1) - f 4) = f 5 - f 0 := by
        have h1 : (0 : ZMod 5) + 1 = 1 := by decide
        have h2 : (1 : ZMod 5) + 1 = 2 := by decide
        have h3 : (2 : ZMod 5) + 1 = 3 := by decide
        have h4 : (3 : ZMod 5) + 1 = 4 := by decide
        have h5 : (4 : ZMod 5) + 1 = 5 := by decide
        rw [h1, h2, h3, h4, h5]; ring
      change f (0 + 1) - f 0 + (f (1 + 1) - f 1) + (f (2 + 1) - f 2) +
          (f (3 + 1) - f 3) + (f (4 + 1) - f 4) = 0
      rw [hsub, h50]; ring
    have hd : ∀ k : Fin 5, d k = 2 ∨ d k = 3 := fun k => hstep (k.val : ZMod 5)
    have hcheck : ∀ a0 a1 a2 a3 a4 : ZMod 5,
        (a0 = 2 ∨ a0 = 3) → (a1 = 2 ∨ a1 = 3) → (a2 = 2 ∨ a2 = 3) →
        (a3 = 2 ∨ a3 = 3) → (a4 = 2 ∨ a4 = 3) →
        a0 + a1 + a2 + a3 + a4 = 0 →
        (a0 = 2 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 2 ∧ a4 = 2) ∨
        (a0 = 3 ∧ a1 = 3 ∧ a2 = 3 ∧ a3 = 3 ∧ a4 = 3) := by decide
    rcases hcheck (d 0) (d 1) (d 2) (d 3) (d 4) (hd 0) (hd 1) (hd 2) (hd 3) (hd 4) hsum0 with
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
    · left; intro i; fin_cases i <;> assumption
    · right; intro i; fin_cases i <;> assumption
  refine ⟨hcard5, ?_⟩
  rcases hconst with h2 | h3
  · refine ⟨⟨(f 0).val, by have := ZMod.val_lt (f 0); omega⟩, ?_⟩
    rw [hM_eq]
    unfold shiftSet shiftSetElem
    simp only [ZMod.val_lt, ite_true, ZMod.natCast_zmod_val]
    congr 1
    funext i
    have hfi : f i = 2 * i + f 0 := by
      have h0 : f 1 - f 0 = 2 := by simpa using h2 0
      have h1 : f 2 - f 1 = 2 := by simpa [show (1 : ZMod 5) + 1 = 2 by decide] using h2 1
      have h2' : f 3 - f 2 = 2 := by simpa [show (2 : ZMod 5) + 1 = 3 by decide] using h2 2
      have h3' : f 4 - f 3 = 2 := by simpa [show (3 : ZMod 5) + 1 = 4 by decide] using h2 3
      fin_cases i
      · change f 0 = 2 * 0 + f 0; ring
      · change f 1 = 2 * 1 + f 0; linear_combination h0
      · change f 2 = 2 * 2 + f 0; linear_combination h0 + h1
      · change f 3 = 2 * 3 + f 0; linear_combination h0 + h1 + h2'
      · change f 4 = 2 * 4 + f 0; linear_combination h0 + h1 + h2' + h3'
    rw [hfi]
  · refine ⟨⟨(f 0).val + 5, by have := ZMod.val_lt (f 0); omega⟩, ?_⟩
    rw [hM_eq]
    unfold shiftSet shiftSetElem
    have hnot : ¬ ((f 0).val + 5 < 5) := by omega
    simp only [hnot, ite_false, Nat.add_sub_cancel, ZMod.natCast_zmod_val]
    congr 1
    funext i
    have hfi : f i = 3 * i + f 0 := by
      have h0 : f 1 - f 0 = 3 := by simpa using h3 0
      have h1 : f 2 - f 1 = 3 := by simpa [show (1 : ZMod 5) + 1 = 2 by decide] using h3 1
      have h2' : f 3 - f 2 = 3 := by simpa [show (2 : ZMod 5) + 1 = 3 by decide] using h3 2
      have h3' : f 4 - f 3 = 3 := by simpa [show (3 : ZMod 5) + 1 = 4 by decide] using h3 3
      fin_cases i
      · change f 0 = 3 * 0 + f 0; ring
      · change f 1 = 3 * 1 + f 0; linear_combination h0
      · change f 2 = 3 * 2 + f 0; linear_combination h0 + h1
      · change f 3 = 3 * 3 + f 0; linear_combination h0 + h1 + h2'
      · change f 4 = 3 * 4 + f 0; linear_combination h0 + h1 + h2' + h3'
    rw [hfi]

/-- Two distinct shift sets intersect in at most 1 vertex. -/
theorem shiftSet_inter_le_one :
    ∀ a b : Fin 10, a ≠ b → (shiftSet a ∩ shiftSet b).card ≤ 1 := by
  decide

private lemma closedNbrC5Sq_translate (u v d : V2) :
    closedNbrC5Sq (u.1 + d.1, u.2 + d.2) (v.1 + d.1, v.2 + d.2) = closedNbrC5Sq u v := by
  revert u v d; decide

private lemma shiftSetElem_translate (idx : Fin 10) (d : V2) :
    ∃ idx' : Fin 10, ∀ k : ZMod 5,
      ((shiftSetElem idx k).1 + d.1, (shiftSetElem idx k).2 + d.2) =
      shiftSetElem idx' (k + d.1) := by
  by_cases h : idx.val < 5
  · set c : ZMod 5 := (idx.val : ZMod 5) + d.2 - 2 * d.1
    refine ⟨⟨c.val, by have := ZMod.val_lt c; omega⟩, fun k => ?_⟩
    unfold shiftSetElem
    simp only [h, ZMod.val_lt, ite_true, ZMod.natCast_zmod_val]
    ext <;> dsimp [c] <;> ring
  · set c : ZMod 5 := ((idx.val - 5 : ℕ) : ZMod 5) + d.2 - 3 * d.1
    refine ⟨⟨c.val + 5, by have := ZMod.val_lt c; omega⟩, fun k => ?_⟩
    unfold shiftSetElem
    have hnot : ¬ (c.val + 5 < 5) := by omega
    simp only [h, hnot, ite_false, Nat.add_sub_cancel, ZMod.natCast_zmod_val]
    ext <;> dsimp [c] <;> ring

private lemma shiftSet_no_bridge_reduced :
    ∀ (b : Bool) (idx2 : Fin 10) (i2 : ZMod 5) (w : V2),
      let idx1 : Fin 10 := if b then 0 else 5
      i2 ≠ 0 →
      (∀ k : ZMod 5, k ≠ 0 → k ≠ i2 → closedNbrC5Sq (shiftSetElem idx1 k) w = false) →
      ∃ j : ZMod 5,
        (closedNbrC5Sq (shiftSetElem idx1 0) (shiftSetElem idx2 j) = true ∨
         closedNbrC5Sq (shiftSetElem idx1 i2) (shiftSetElem idx2 j) = true) ∧
        closedNbrC5Sq w (shiftSetElem idx2 j) = true := by
  decide

private lemma shiftSet_no_bridge_aux :
    ∀ (idx1 idx2 : Fin 10) (i1 i2 : ZMod 5) (w : V2),
      i1 ≠ i2 →
      (∀ k : ZMod 5, k ≠ i1 → k ≠ i2 → closedNbrC5Sq (shiftSetElem idx1 k) w = false) →
      ∃ j : ZMod 5,
        (closedNbrC5Sq (shiftSetElem idx1 i1) (shiftSetElem idx2 j) = true ∨
         closedNbrC5Sq (shiftSetElem idx1 i2) (shiftSetElem idx2 j) = true) ∧
        closedNbrC5Sq w (shiftSetElem idx2 j) = true := by
  intro idx1 idx2 i1 i2 w hne hnonbr
  let d : V2 := (-i1, -(shiftSetElem idx1 i1).2)
  have h1 : ∀ k : ZMod 5,
      ((shiftSetElem idx1 k).1 + d.1, (shiftSetElem idx1 k).2 + d.2) =
      shiftSetElem (if idx1.val < 5 then 0 else 5) (k + d.1) := by
    intro k
    dsimp only [d]
    by_cases hlt : idx1.val < 5
    · simp only [hlt, ite_true, shiftSetElem, Fin.val_zero, Nat.lt_of_sub_eq_succ,
        show (0 : Fin 10).val < 5 by decide, Nat.cast_zero, add_zero]
      ext <;> dsimp <;> ring
    · simp only [hlt, ite_false, shiftSetElem, show ¬ ((5 : Fin 10).val < 5) by decide,
        show ((5 : Fin 10).val - 5 : ℕ) = 0 by decide, Nat.cast_zero, add_zero]
      ext <;> dsimp <;> ring
  obtain ⟨idx2', h2⟩ := shiftSetElem_translate idx2 d
  let w' : V2 := (w.1 + d.1, w.2 + d.2)
  have hi2' : i2 + d.1 ≠ 0 := by
    intro heq; apply hne
    exact (add_neg_eq_zero.mp heq).symm
  have hnonbr' : ∀ k : ZMod 5, k ≠ 0 → k ≠ i2 + d.1 →
      closedNbrC5Sq (shiftSetElem (if decide (idx1.val < 5) then 0 else 5) k) w' = false := by
    intro k hk0 hki2
    have hkeq : k = (k + i1) + d.1 := by dsimp [d]; ring
    have hki1 : k + i1 ≠ i1 := fun heq => hk0 (by linear_combination heq)
    have hki2' : k + i1 ≠ i2 := fun heq => hki2 (by rw [hkeq, heq])
    have htr := h1 (k + i1)
    rw [← hkeq] at htr
    have hdec : (if decide (idx1.val < 5) = true then (0 : Fin 10) else 5) =
        (if idx1.val < 5 then 0 else 5) := by by_cases h : idx1.val < 5 <;> simp [h]
    rw [hdec, ← htr]
    dsimp [w']
    rw [closedNbrC5Sq_translate]
    exact hnonbr (k + i1) hki1 hki2'
  obtain ⟨j', hj12, hjw⟩ := shiftSet_no_bridge_reduced (decide (idx1.val < 5)) idx2' (i2 + d.1) w' hi2' hnonbr'
  have hdec : (if decide (idx1.val < 5) = true then (0 : Fin 10) else 5) =
      (if idx1.val < 5 then 0 else 5) := by by_cases h : idx1.val < 5 <;> simp [h]
  rw [hdec] at hj12
  refine ⟨j' + i1, ?_, ?_⟩
  · have htr2 := h2 (j' + i1)
    have hj'eq : j' + i1 + d.1 = j' := by dsimp [d]; ring
    rw [hj'eq] at htr2
    have htr0 := h1 i1
    have hi10 : i1 + d.1 = 0 := by dsimp [d]; ring
    rw [hi10] at htr0
    have htri2 := h1 i2
    rcases hj12 with h | h
    · left; rw [← htr0, ← htr2, closedNbrC5Sq_translate] at h; exact h
    · right; rw [← htri2, ← htr2, closedNbrC5Sq_translate] at h; exact h
  · have htr2 := h2 (j' + i1)
    have hj'eq : j' + i1 + d.1 = j' := by dsimp [d]; ring
    rw [hj'eq] at htr2
    rw [← htr2] at hjw
    dsimp [w'] at hjw
    rw [closedNbrC5Sq_translate] at hjw
    exact hjw

/-- Key structural obstruction (zero search, checked over the 10 shift sets):
for any shift set `M`, any 2-element subset `S₁ ⊂ M`, any `w ∈ V2 \ N[M \ S₁]`, and any
shift set `M'`, there exists `v ∈ M'` that is in `N[S₁] ∩ N[{w}]` (so `M'` cannot be
partitioned into `S₂ ⊆ V2 \ N[S₁]` and `S₃ ⊆ V2 \ N[{w}]`). -/
theorem shiftSet_no_bridge :
    ∀ (idx1 idx2 : Fin 10) (u1 u2 w : V2),
      u1 ∈ shiftSet idx1 → u2 ∈ shiftSet idx1 → u1 ≠ u2 →
      (∀ z ∈ shiftSet idx1, z ≠ u1 → z ≠ u2 → closedNbrC5Sq z w = false) →
      ∃ v ∈ shiftSet idx2,
        (closedNbrC5Sq u1 v = true ∨ closedNbrC5Sq u2 v = true) ∧ closedNbrC5Sq w v = true := by
  intro idx1 idx2 u1 u2 w hu1 hu2 hne hnonbr
  obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hu1
  obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp hu2
  have hi_ne : i1 ≠ i2 := fun h => hne (by rw [h])
  have hk : ∀ k : ZMod 5, k ≠ i1 → k ≠ i2 → closedNbrC5Sq (shiftSetElem idx1 k) w = false := by
    intro k hk1 hk2
    refine hnonbr _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)) ?_ ?_
    · intro h; apply hk1
      have : (shiftSetElem idx1 k).1 = (shiftSetElem idx1 i1).1 := congrArg Prod.fst h
      unfold shiftSetElem at this; split_ifs at this <;> exact this
    · intro h; apply hk2
      have : (shiftSetElem idx1 k).1 = (shiftSetElem idx1 i2).1 := congrArg Prod.fst h
      unfold shiftSetElem at this; split_ifs at this <;> exact this
  obtain ⟨j, hj⟩ := shiftSet_no_bridge_aux idx1 idx2 i1 i2 w hi_ne hk
  exact ⟨shiftSetElem idx2 j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩

private lemma c5_adj_succ (i : ZMod 5) : (cycleGraph 5).Adj i (i + 1) := by
  revert i; decide

private lemma zmod5_univ_rot (a : ZMod 5) :
    (Finset.univ : Finset (ZMod 5)) = {a, a + 1, a + 2, a + 3, a + 4} := by
  ext x; revert a x; decide

private lemma zmod5_rot_nodup (a : ZMod 5) :
    a ∉ ({a + 1, a + 2, a + 3, a + 4} : Finset (ZMod 5)) ∧
    a + 1 ∉ ({a + 2, a + 3, a + 4} : Finset (ZMod 5)) ∧
    a + 2 ∉ ({a + 3, a + 4} : Finset (ZMod 5)) ∧
    a + 3 ∉ ({a + 4} : Finset (ZMod 5)) := by
  revert a; decide

private lemma zmod5_add_four_add_one (a : ZMod 5) : a + 4 + 1 = a := by
  revert a; decide

/-! ## Structural proof of `α(C₅^{⊠ 3}) = 10` -/

/-- Upper bound `α(C₅^{⊠ 3}) ≤ 10` via the 5-slice structural argument. -/
theorem indepNumber_C5_cube_le : indepNumber (strongPower (cycleGraph 5) 3) ≤ 10 := by
  rw [indepNumber_le_iff]
  intro I hI
  -- Define the 5 slices `S i ⊆ V2` for `i : ZMod 5`
  let slice (i : ZMod 5) : Finset V2 :=
    (I.filter fun x => x 0 = i).image fun x => (x 1, x 2)
  have hslice_card : ∀ i : ZMod 5, (slice i).card = (I.filter fun x => x 0 = i).card := by
    intro i
    refine Finset.card_image_of_injOn fun x hx y hy heq => ?_
    have hx0 := (Finset.mem_filter.mp hx).2
    have hy0 := (Finset.mem_filter.mp hy).2
    funext k
    fin_cases k
    · exact hx0.trans hy0.symm
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  have hI_sum : I.card = ∑ i : ZMod 5, (slice i).card := by
    simp only [hslice_card]
    exact Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (s := I) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  -- Adjacent slices `S i` and `S (i + 1)` are disjoint and have no edges between them
  have hslice_indep : ∀ i : ZMod 5, ∀ u ∈ slice i, ∀ v ∈ slice i, adjC5Sq u v = false := by
    intro i u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    by_contra htrue
    have hadj : adjC5Sq (x 1, x 2) (y 1, y 2) = true := by
      cases h : adjC5Sq (x 1, x 2) (y 1, y 2) <;> simp_all
    have h2 := (adjC5Sq_iff _ _).mp hadj
    apply hI x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    refine ⟨fun heq => h2.1 (by simp [heq]), fun k => ?_⟩
    fin_cases k
    · left; exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    · simpa using h2.2 0
    · simpa using h2.2 1
  have hslice_adj_nonbr : ∀ i : ZMod 5, ∀ u ∈ slice i, ∀ v ∈ slice (i + 1),
      closedNbrC5Sq u v = false := by
    intro i u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hx0 : x 0 = i := (Finset.mem_filter.mp hx).2
    have hy0 : y 0 = i + 1 := (Finset.mem_filter.mp hy).2
    have h0adj : (cycleGraph 5).Adj (x 0) (y 0) := by
      rw [hx0, hy0]; exact c5_adj_succ i
    by_contra hfalse
    have htrue : closedNbrC5Sq (x 1, x 2) (y 1, y 2) = true := by
      cases h : closedNbrC5Sq (x 1, x 2) (y 1, y 2) <;> simp_all
    apply hI x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    refine ⟨fun heq => h0adj.ne (congrFun heq 0), fun k => ?_⟩
    fin_cases k
    · right; exact h0adj
    · unfold closedNbrC5Sq at htrue
      simp only [Bool.or_eq_true, beq_iff_eq] at htrue
      rcases htrue with heq | hadj
      · left; exact congrArg Prod.fst heq
      · simpa using ((adjC5Sq_iff _ _).mp hadj).2 0
    · unfold closedNbrC5Sq at htrue
      simp only [Bool.or_eq_true, beq_iff_eq] at htrue
      rcases htrue with heq | hadj
      · left; exact congrArg Prod.snd heq
      · simpa using ((adjC5Sq_iff _ _).mp hadj).2 1
  have hpair_union_indep : ∀ i : ZMod 5,
      Disjoint (slice i) (slice (i + 1)) ∧
      (∀ u ∈ slice i ∪ slice (i + 1), ∀ v ∈ slice i ∪ slice (i + 1), adjC5Sq u v = false) := by
    intro i
    have hdisj : Disjoint (slice i) (slice (i + 1)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h := hslice_adj_nonbr i u hu1 u hu2
      simp [closedNbrC5Sq] at h
    refine ⟨hdisj, fun u hu v hv => ?_⟩
    rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hslice_indep i u hu1 v hv1
    · have h := hslice_adj_nonbr i u hu1 v hv2
      simp [closedNbrC5Sq] at h; exact h.2
    · have h := hslice_adj_nonbr i v hv1 u hu2
      simp [closedNbrC5Sq] at h
      have hsym : ∀ a b : V2, adjC5Sq a b = adjC5Sq b a := by decide
      rw [hsym]; exact h.2
    · exact hslice_indep (i + 1) u hu2 v hv2
  -- Every adjacent pair of slices has total size `≤ 5`
  have hpair_le5 : ∀ i : ZMod 5, (slice i).card + (slice (i + 1)).card ≤ 5 := by
    intro i
    by_contra hgt; push Not at hgt
    have hcard : 5 ≤ (slice i ∪ slice (i + 1)).card := by
      rw [Finset.card_union_of_disjoint (hpair_union_indep i).1]; omega
    have h5 := (indep_C5Sq_size5_eq_shiftSet (hpair_union_indep i).2 hcard).1
    rw [Finset.card_union_of_disjoint (hpair_union_indep i).1] at h5
    omega
  -- Helper: if `S_a` has `|S_a| ≥ 3`, prove `|I| ≤ 10` for any cyclic starting point `a : ZMod 5`!
  have hmain_from : ∀ a : ZMod 5, 3 ≤ (slice a).card → I.card ≤ 10 := by
    intro a ha3
    have hsum_rot : I.card = (slice a).card + (slice (a + 1)).card + (slice (a + 2)).card +
        (slice (a + 3)).card + (slice (a + 4)).card := by
      rw [hI_sum]
      have hperm : ∀ f : ZMod 5 → ℕ, ∑ i : ZMod 5, f i =
          f a + f (a + 1) + f (a + 2) + f (a + 3) + f (a + 4) := by
        intro f
        rw [zmod5_univ_rot a]
        have hne := zmod5_rot_nodup a
        simp [hne, add_assoc]
      exact hperm (fun i => (slice i).card)
    have hp0 := hpair_le5 a
    have hp2 := hpair_le5 (a + 2)
    have hp4 := hpair_le5 (a + 4)
    have ha41 : a + 4 + 1 = a := zmod5_add_four_add_one a
    rw [ha41] at hp4
    have ha21 : a + 2 + 1 = a + 3 := by ring
    rw [ha21] at hp2
    -- Helper: if `w ∈ slice (a + 1) ∩ slice (a + 4)`, then `slice (a + 2) ∪ slice (a + 3) ∪ {w}` is independent!
    have hinter_bound : ∀ W : Finset V2, W ⊆ slice (a + 1) → W ⊆ slice (a + 4) →
        (slice (a + 2)).card + (slice (a + 3)).card + W.card ≤ 5 := by
      intro W hW1 hW4
      have hdisj23 := (hpair_union_indep (a + 2)).1
      rw [ha21] at hdisj23
      have hdisjW : Disjoint (slice (a + 2) ∪ slice (a + 3)) W := by
        rw [Finset.disjoint_left]
        intro v hv hvW
        rcases Finset.mem_union.mp hv with hv2 | hv3
        · have h := hslice_adj_nonbr (a + 1) v (hW1 hvW) v (by rwa [show a + 1 + 1 = a + 2 by ring])
          simp [closedNbrC5Sq] at h
        · have h := hslice_adj_nonbr (a + 3) v hv3 v (by rw [show a + 3 + 1 = a + 4 by ring]; exact hW4 hvW)
          simp [closedNbrC5Sq] at h
      have hindU : ∀ u ∈ slice (a + 2) ∪ slice (a + 3) ∪ W,
          ∀ v ∈ slice (a + 2) ∪ slice (a + 3) ∪ W, adjC5Sq u v = false := by
        have hsym : ∀ x y : V2, adjC5Sq x y = adjC5Sq y x := by decide
        intro u hu v hv
        rcases Finset.mem_union.mp hu with hu23 | huW <;> rcases Finset.mem_union.mp hv with hv23 | hvW
        · have h := (hpair_union_indep (a + 2)).2 u (by rw [ha21]; exact hu23) v (by rw [ha21]; exact hv23)
          exact h
        · rcases Finset.mem_union.mp hu23 with hu2 | hu3
          · have h := hslice_adj_nonbr (a + 1) v (hW1 hvW) u (by rwa [show a + 1 + 1 = a + 2 by ring])
            simp [closedNbrC5Sq] at h; rw [hsym]; exact h.2
          · have h := hslice_adj_nonbr (a + 3) u hu3 v (by rw [show a + 3 + 1 = a + 4 by ring]; exact hW4 hvW)
            simp [closedNbrC5Sq] at h; exact h.2
        · rcases Finset.mem_union.mp hv23 with hv2 | hv3
          · have h := hslice_adj_nonbr (a + 1) u (hW1 huW) v (by rwa [show a + 1 + 1 = a + 2 by ring])
            simp [closedNbrC5Sq] at h; exact h.2
          · have h := hslice_adj_nonbr (a + 3) v hv3 u (by rw [show a + 3 + 1 = a + 4 by ring]; exact hW4 huW)
            simp [closedNbrC5Sq] at h; rw [hsym]; exact h.2
        · exact hslice_indep (a + 1) u (hW1 huW) v (hW1 hvW)
      by_contra hgt; push Not at hgt
      have hcard : 5 ≤ (slice (a + 2) ∪ slice (a + 3) ∪ W).card := by
        rw [Finset.card_union_of_disjoint hdisjW, Finset.card_union_of_disjoint hdisj23]; omega
      have h5 := (indep_C5Sq_size5_eq_shiftSet hindU hcard).1
      rw [Finset.card_union_of_disjoint hdisjW, Finset.card_union_of_disjoint hdisj23] at h5
      omega
    by_contra hgt; push Not at hgt
    -- Case split on `(slice a).card ∈ {3, 4, 5}`
    have ha_le5 : (slice a).card ≤ 5 := by omega
    by_cases ha5 : (slice a).card = 5
    · omega
    by_cases ha4 : (slice a).card = 4
    · -- Must have `(slice (a + 1)).card = 1`, `(slice (a + 4)).card = 1`, `(slice (a + 2)).card + (slice (a + 3)).card = 5`.
      have h1 : (slice (a + 1)).card = 1 := by omega
      have h4 : (slice (a + 4)).card = 1 := by omega
      obtain ⟨idx1, hM1⟩ := (indep_C5Sq_size5_eq_shiftSet (hpair_union_indep a).2 (by
        rw [Finset.card_union_of_disjoint (hpair_union_indep a).1]; omega)).2
      obtain ⟨idx4, hM4⟩ := (indep_C5Sq_size5_eq_shiftSet (hpair_union_indep (a + 4)).2 (by
        rw [Finset.card_union_of_disjoint (hpair_union_indep (a + 4)).1, ha41]; omega)).2
      have hidx_eq : idx1 = idx4 := by
        by_contra hne
        have hsub : slice a ⊆ shiftSet idx1 ∩ shiftSet idx4 := by
          rw [← hM1, ← hM4, ha41]
          exact Finset.subset_inter Finset.subset_union_left Finset.subset_union_right
        have hle1 := (Finset.card_le_card hsub).trans (shiftSet_inter_le_one idx1 idx4 hne)
        omega
      subst hidx_eq
      have hS14 : slice (a + 1) = slice (a + 4) := by
        have hM4' : slice (a + 4) ∪ slice a = shiftSet idx1 := by rwa [ha41] at hM4
        have hU1 : slice a ∪ slice (a + 1) = slice (a + 4) ∪ slice a := hM1.trans hM4'.symm
        have hdisj1 := (hpair_union_indep a).1
        have hdisj4 := (hpair_union_indep (a + 4)).1
        rw [ha41] at hdisj4
        ext v
        constructor
        · intro hv
          have hv' : v ∈ slice (a + 4) ∪ slice a := hU1 ▸ Finset.mem_union_right _ hv
          rcases Finset.mem_union.mp hv' with h | h
          · exact h
          · exact absurd hv (Finset.disjoint_left.mp hdisj1 h)
        · intro hv
          have hv' : v ∈ slice a ∪ slice (a + 1) := hU1.symm ▸ Finset.mem_union_left _ hv
          rcases Finset.mem_union.mp hv' with h | h
          · exact absurd h (Finset.disjoint_left.mp hdisj4 hv)
          · exact h
      have hb := hinter_bound (slice (a + 1)) (Finset.Subset.refl _) hS14.le
      omega
    · -- Now `(slice a).card = 3`!
      have ha3eq : (slice a).card = 3 := by omega
      -- Since `|I| ≥ 11`, `(slice (a + 1)).card + (slice (a + 4)).card ≥ 3`.
      by_cases hboth2 : (slice (a + 1)).card = 2 ∧ (slice (a + 4)).card = 2
      · -- Both `S_a ∪ S_{a+1}` and `S_{a+4} ∪ S_a` are shift sets sharing 3 vertices `S_a`, so `S_{a+1} = S_{a+4}`!
        obtain ⟨idx1, hM1⟩ := (indep_C5Sq_size5_eq_shiftSet (hpair_union_indep a).2 (by
          rw [Finset.card_union_of_disjoint (hpair_union_indep a).1]; omega)).2
        obtain ⟨idx4, hM4⟩ := (indep_C5Sq_size5_eq_shiftSet (hpair_union_indep (a + 4)).2 (by
          rw [Finset.card_union_of_disjoint (hpair_union_indep (a + 4)).1, ha41]; omega)).2
        have hidx_eq : idx1 = idx4 := by
          by_contra hne
          have hsub : slice a ⊆ shiftSet idx1 ∩ shiftSet idx4 := by
            rw [← hM1, ← hM4, ha41]
            exact Finset.subset_inter Finset.subset_union_left Finset.subset_union_right
          have hle1 := (Finset.card_le_card hsub).trans (shiftSet_inter_le_one idx1 idx4 hne)
          omega
        subst hidx_eq
        have hS14 : slice (a + 1) = slice (a + 4) := by
          have hM4' : slice (a + 4) ∪ slice a = shiftSet idx1 := by rwa [ha41] at hM4
          have hU1 : slice a ∪ slice (a + 1) = slice (a + 4) ∪ slice a := hM1.trans hM4'.symm
          have hdisj1 := (hpair_union_indep a).1
          have hdisj4 := (hpair_union_indep (a + 4)).1
          rw [ha41] at hdisj4
          ext v
          constructor
          · intro hv
            have hv' : v ∈ slice (a + 4) ∪ slice a := hU1 ▸ Finset.mem_union_right _ hv
            rcases Finset.mem_union.mp hv' with h | h
            · exact h
            · exact absurd hv (Finset.disjoint_left.mp hdisj1 h)
          · intro hv
            have hv' : v ∈ slice a ∪ slice (a + 1) := hU1.symm ▸ Finset.mem_union_left _ hv
            rcases Finset.mem_union.mp hv' with h | h
            · exact absurd h (Finset.disjoint_left.mp hdisj4 hv)
            · exact h
        have hb := hinter_bound (slice (a + 1)) (Finset.Subset.refl _) hS14.le
        omega
      · -- Either `(a+1, a+4) = (2, 1)` or `(1, 2)`, and `(slice (a+2)).card + (slice (a+3)).card = 5`!
        obtain ⟨idx2, hM2⟩ := (indep_C5Sq_size5_eq_shiftSet (hpair_union_indep (a + 2)).2 (by
          rw [Finset.card_union_of_disjoint (hpair_union_indep (a + 2)).1, ha21]; omega)).2
        have hbridge_case : ∀ (b1 b2 b3 b4 : ZMod 5),
            (b1 = a + 1 ∧ b2 = a + 2 ∧ b3 = a + 3 ∧ b4 = a + 4) ∨
            (b1 = a + 4 ∧ b2 = a + 3 ∧ b3 = a + 2 ∧ b4 = a + 1) →
            (slice b1).card = 2 → (slice b4).card = 1 → False := by
          intro b1 b2 b3 b4 hdir hb1 hb4
          have hpair_a_b1 : Disjoint (slice a) (slice b1) ∧
              (∀ u ∈ slice a ∪ slice b1, ∀ v ∈ slice a ∪ slice b1, adjC5Sq u v = false) := by
            rcases hdir with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
            · exact hpair_union_indep a
            · have h := hpair_union_indep (a + 4)
              rw [ha41] at h
              exact ⟨h.1.symm, by simpa [Finset.union_comm] using h.2⟩
          obtain ⟨idx1, hM1⟩ := (indep_C5Sq_size5_eq_shiftSet hpair_a_b1.2 (by
            rw [Finset.card_union_of_disjoint hpair_a_b1.1]; omega)).2
          obtain ⟨u1, u2, hne12, hS1eq⟩ := Finset.card_eq_two.mp hb1
          obtain ⟨w, hS4eq⟩ := Finset.card_eq_one.mp hb4
          have hu1 : u1 ∈ shiftSet idx1 := hM1 ▸ Finset.mem_union_right _ (hS1eq ▸ by simp)
          have hu2 : u2 ∈ shiftSet idx1 := hM1 ▸ Finset.mem_union_right _ (hS1eq ▸ by simp)
          have hnonbr_a : ∀ z ∈ shiftSet idx1, z ≠ u1 → z ≠ u2 → closedNbrC5Sq z w = false := by
            intro z hz hzu1 hzu2
            have hz_a : z ∈ slice a := by
              rw [← hM1] at hz
              rcases Finset.mem_union.mp hz with h | h
              · exact h
              · rw [hS1eq] at h; simp [hzu1, hzu2] at h
            have hw4 : w ∈ slice b4 := hS4eq ▸ by simp
            have hsym_c : ∀ x y : V2, closedNbrC5Sq x y = closedNbrC5Sq y x := by decide
            rcases hdir with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
            · rw [hsym_c]; exact hslice_adj_nonbr (a + 4) w hw4 z (by rwa [ha41])
            · exact hslice_adj_nonbr a z hz_a w hw4
          obtain ⟨v, hvM2, hv12, hvw⟩ := shiftSet_no_bridge idx1 idx2 u1 u2 w hu1 hu2 hne12 hnonbr_a
          rw [← hM2, ha21] at hvM2
          have hsym_c : ∀ x y : V2, closedNbrC5Sq x y = closedNbrC5Sq y x := by decide
          rcases Finset.mem_union.mp hvM2 with hv2 | hv3
          · rcases hdir with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩
            · -- `v ∈ slice (a + 2)` contradicts `hv12` since `u1, u2 ∈ slice (a + 1)`
              rcases hv12 with h | h
              · have := hslice_adj_nonbr (a + 1) u1 (hS1eq ▸ by simp) v (by rwa [show a + 1 + 1 = a + 2 by ring])
                rw [h] at this; exact absurd this (by decide)
              · have := hslice_adj_nonbr (a + 1) u2 (hS1eq ▸ by simp) v (by rwa [show a + 1 + 1 = a + 2 by ring])
                rw [h] at this; exact absurd this (by decide)
            · -- `v ∈ slice (a + 2)` contradicts `hvw` since `w ∈ slice (a + 1)`
              have := hslice_adj_nonbr (a + 1) w (hS4eq ▸ by simp) v (by rwa [show a + 1 + 1 = a + 2 by ring])
              rw [hvw] at this; exact absurd this (by decide)
          · rcases hdir with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩
            · -- `v ∈ slice (a + 3)` contradicts `hvw` since `w ∈ slice (a + 4)`
              have := hslice_adj_nonbr (a + 3) v hv3 w (by rw [show a + 3 + 1 = a + 4 by ring]; exact hS4eq ▸ by simp)
              rw [hsym_c, hvw] at this; exact absurd this (by decide)
            · -- `v ∈ slice (a + 3)` contradicts `hv12` since `u1, u2 ∈ slice (a + 4)`
              rcases hv12 with h | h
              · have := hslice_adj_nonbr (a + 3) v hv3 u1 (by rw [show a + 3 + 1 = a + 4 by ring]; exact hS1eq ▸ by simp)
                rw [hsym_c, h] at this; exact absurd this (by decide)
              · have := hslice_adj_nonbr (a + 3) v hv3 u2 (by rw [show a + 3 + 1 = a + 4 by ring]; exact hS1eq ▸ by simp)
                rw [hsym_c, h] at this; exact absurd this (by decide)
        by_cases h12 : (slice (a + 1)).card = 2
        · exact hbridge_case (a + 1) (a + 2) (a + 3) (a + 4) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h12 (by omega)
        · exact hbridge_case (a + 4) (a + 3) (a + 2) (a + 1) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (by omega) (by omega)
  -- Finally, either all 5 slices have size `≤ 2` (so `|I| ≤ 10`), or some slice has size `≥ 3`!
  by_cases hall : ∀ i : ZMod 5, (slice i).card ≤ 2
  · rw [hI_sum]
    calc ∑ i : ZMod 5, (slice i).card ≤ ∑ _i : ZMod 5, 2 := Finset.sum_le_sum fun i _ => hall i
      _ = 10 := by decide
  · push Not at hall
    obtain ⟨a, ha⟩ := hall
    exact hmain_from a ha

/-- Explicit 10-word independent set `I₁` in `C₅^{⊠ 3}` from Table III. -/
def c5CubeI1 : Finset (Fin 3 → ZMod 5) :=
  {![0, 0, 0], ![0, 0, 2], ![0, 2, 0], ![1, 2, 2], ![2, 0, 0],
   ![2, 2, 4], ![2, 4, 3], ![3, 1, 2], ![3, 3, 1], ![4, 3, 3]}

theorem c5CubeI1_indep : IsIndepSet (strongPower (cycleGraph 5) 3) c5CubeI1 := by decide

theorem c5CubeI1_card : c5CubeI1.card = 10 := by decide

/-- **Theorem 2(d), exact cube independence number:** `α(C₅^{⊠ 3}) = 10`. -/
theorem indepNumber_C5_cube : indepNumber (strongPower (cycleGraph 5) 3) = 10 :=
  le_antisymm indepNumber_C5_cube_le
    (le_indepNumber_iff.2 ⟨c5CubeI1, c5CubeI1_indep, by rw [c5CubeI1_card]⟩)

/-- **Theorem 2(d), exact cube independence number on `Q9, Q10, Q14`:** `α(Q^{⊠ 3}) = 10`. -/
theorem indepNumber_Q9_Q10_Q14_cube :
    indepNumber (strongPower Q9 3) = 10 ∧
    indepNumber (strongPower Q10 3) = 10 ∧
    indepNumber (strongPower Q14 3) = 10 := by
  have h1 : 10 ≤ indepNumber (strongPower Q14 3) := by
    rw [← indepNumber_C5_cube]; exact indepNumber_strongPower_mono_cohom cohomC5_Q14 3
  have h2 : indepNumber (strongPower Q14 3) ≤ indepNumber (strongPower Q10 3) :=
    indepNumber_strongPower_mono_cohom cohom14_10 3
  have h3 : indepNumber (strongPower Q10 3) ≤ indepNumber (strongPower Q9 3) :=
    indepNumber_strongPower_mono_cohom cohom10_9 3
  have h4 : indepNumber (strongPower Q9 3) ≤ 10 := by
    rw [← indepNumber_C5_cube]; exact indepNumber_strongPower_mono_cohom cohomQ9_C5 3
  exact ⟨by omega, by omega, by omega⟩

/-- **Theorem 2(d), length-2 and length-3 coloring barriers for `Q ∈ {Q9, Q10, Q14}`:**
1. Every proper `m`-coloring of `Q^{⊠ 2}` satisfies `11 ≤ m` and `1 + √5 < √11 ≤ m^{1/2}`.
2. Every proper `m`-coloring of `Q^{⊠ 3}` satisfies `35 ≤ m` and `1 + √5 < 35^{1/3} ≤ m^{1/3}`. -/
theorem coloring_barrier_Q9_Q10_Q14 {Q : SimpleGraph (Fin 7)}
    (hQ : Q = Q9 ∨ Q = Q10 ∨ Q = Q14) :
    (∀ (m : ℕ) (c : (Fin 2 → Fin 7) → Fin m),
      (∀ x y, (strongPower Q 2).Adj x y → c x ≠ c y) → 11 ≤ m) ∧
    1 + Real.sqrt 5 < Real.sqrt 11 ∧
    (∀ (m : ℕ) (c : (Fin 3 → Fin 7) → Fin m),
      (∀ x y, (strongPower Q 3).Adj x y → c x ≠ c y) → 35 ≤ m) ∧
    1 + Real.sqrt 5 < (35 : ℝ) ^ ((1 : ℝ) / 3) := by
  -- For length 2: use `tStar^2 ≤ m` directly via `chiInf_ge_of_psd_sum`? Even simpler:
  -- `Q9 →g Q` gives `tStar ≤ ϑ(Qᶜ)` and `X^(9) ⊗ X^(9)` gives `tStar^2 ≤ ϑ((Q9^{⊠ 2})ᶜ) ≤ ϑ((Q^{⊠ 2})ᶜ) ≤ m`!
  -- Wait: we already have `tStar^2 > 10` AND `tStar ≤ ϑ(Qᶜ)` — let's check: does `tStar^2 ≤ m` follow
  -- directly from `X^(9)`'s Kronecker square? YES! Or even simpler: `tStar ≤ chiInf Q9 ≤ chiInf Q`!
  -- WAIT A SECOND!! `tStar ≤ chiInf Q` is ALREADY PROVED if we note `tStar ≤ chiInf Q9` via `chiInf_ge_of_psd_sum`!
  -- AND `chiInf Q ≤ m^{1/2}` by `witsenhausenRate_le_of_power_coloring`!
  -- So `tStar^2 ≤ (chiInf Q)^2 ≤ m`!!
  -- Since `tStar > 3.19655759`, `tStar^2 > 10.21 > 10`, so `11 ≤ m`!!
  -- OH!! THAT'S 5 LINES!
  have htStar_le_chiInf_Q9 : tStar ≤ chiInf Q9 :=
    tStar_le_lovaszTheta_compl_and_chiInf_Q9.2
  have hQ_chi : tStar ≤ chiInf Q := by
    rcases hQ with rfl | rfl | rfl
    · exact htStar_le_chiInf_Q9
    · exact htStar_le_chiInf_Q9.trans (chiInf_mono_hom phi9_10)
    · exact htStar_le_chiInf_Q9.trans ((chiInf_mono_hom phi9_10).trans (chiInf_mono_hom phi10_14))
  have hsq : ∀ (m : ℕ) (c : (Fin 2 → Fin 7) → Fin m),
      (∀ x y, (strongPower Q 2).Adj x y → c x ≠ c y) → 11 ≤ m := by
    intro m c hc
    have hmpos : 0 < m := by
      by_contra h0; push Not at h0
      have : m = 0 := by omega
      subst this; exact (c (fun _ => 0)).elim0
    have hrate := witsenhausenRate_le_of_power_coloring Q two_pos hmpos c hc
    have hchi : chiInf Q ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [chiInf_le_iff Q (Real.rpow_pos_of_pos (by exact_mod_cast hmpos) _)]
      refine hrate.trans_eq ?_
      unfold log2; rw [Real.log_rpow (by exact_mod_cast hmpos)]; ring
    have hle : tStar ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := hQ_chi.trans hchi
    have hpow : tStar ^ 2 ≤ (m : ℝ) := by
      have h1 := Real.rpow_le_rpow (by linarith [tStar_mem.1]) hle (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul (Nat.cast_nonneg m), one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
        Real.rpow_one, Real.rpow_two] at h1
      exact h1
    have hgt10 : (10 : ℝ) < (m : ℝ) := by nlinarith [tStar_bracket.1]
    have hgt10_nat : 10 < m := by exact_mod_cast hgt10
    omega
  have hsqrt11 : 1 + Real.sqrt 5 < Real.sqrt 11 := by
    have h1 : (1 + Real.sqrt 5) ^ 2 < (Real.sqrt 11) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
      have hr5 : Real.sqrt 5 < 2.24 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg 11]
  have hcube : ∀ (m : ℕ) (c : (Fin 3 → Fin 7) → Fin m),
      (∀ x y, (strongPower Q 3).Adj x y → c x ≠ c y) → 35 ≤ m := by
    intro m c hc
    have hcard := card_pow_le_colors_mul_indepNumber Q c hc
    have hα : indepNumber (strongPower Q 3) = 10 := by
      rcases hQ with rfl | rfl | rfl
      · exact indepNumber_Q9_Q10_Q14_cube.1
      · exact indepNumber_Q9_Q10_Q14_cube.2.1
      · exact indepNumber_Q9_Q10_Q14_cube.2.2
    rw [Fintype.card_fin, hα] at hcard
    omega
  have h35 : 1 + Real.sqrt 5 < (35 : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (1 + Real.sqrt 5) ^ (3 : ℕ) < 35 := by
      have hr5 : Real.sqrt 5 < 2.237 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (by positivity : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  exact ⟨hsq, hsqrt11, hcube, h35⟩

end InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus
