import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseProp

/-!
# Proof of Proposition 1 (`prop:twophase`)

Completes the proof of Proposition 1 of
*The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast
Erasure Channels With Feedback and Four or More Receivers*:
by conditioning on a typical Phase-1 erasure prefix `h ∈ 𝒯`, applying `phase2_converse_ineq`
to the residual Phase-2 feedback code, averaging over `𝒯`, and letting `n → ∞` and `η → 0`,
we obtain `Ψ(R) ≤ 1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

section PrefixDecomposition

/-- Predicate characterizing a valid Phase-1 erasure prefix `h : Fin n1 → Finset (Fin 4)`
that releases `M` packets and ends on the exact slot releasing the `M`-th packet. -/
def isPhase1Prefix (M : ℕ) {n1 : ℕ} (h : Fin n1 → Finset (Fin 4)) : Prop :=
  (nonemptySlots h).length = M ∧
  (M = 0 → n1 = 0) ∧
  (0 < M → ∃ hn1 : 0 < n1, (h ⟨n1 - 1, by omega⟩).Nonempty)

instance (M : ℕ) {n1 : ℕ} : DecidablePred (isPhase1Prefix M (n1 := n1)) := fun h => by
  unfold isPhase1Prefix; infer_instance

/-- Concatenate a Phase-1 prefix `h : Fin n1 → Finset (Fin 4)` and a Phase-2 suffix
`E2 : Fin (n - n1) → Finset (Fin 4)` into a length-`n` erasure sequence. -/
def concatE {n n1 : ℕ} (hn1 : n1 ≤ n) (h : Fin n1 → Finset (Fin 4))
    (E2 : Fin (n - n1) → Finset (Fin 4)) : Fin n → Finset (Fin 4) :=
  fun t => if ht : t.1 < n1 then h ⟨t.1, ht⟩ else E2 ⟨t.1 - n1, by omega⟩

/-- Product factorization of `iidDist P n` on `concatE hn1 h E2`. -/
lemma iidDist_concatE (P : ReceptionLaw 4) {n n1 : ℕ} (hn1 : n1 ≤ n)
    (h : Fin n1 → Finset (Fin 4)) (E2 : Fin (n - n1) → Finset (Fin 4)) :
    (iidDist P n).pmf (concatE hn1 h E2) =
      (iidDist P n1).pmf h * (iidDist P (n - n1)).pmf E2 := by
  unfold iidDist; dsimp only
  let e : Fin n1 ⊕ Fin (n - n1) ≃ Fin n :=
    { toFun := fun s => match s with
        | Sum.inl i => ⟨i.1, lt_of_lt_of_le i.2 hn1⟩
        | Sum.inr j => ⟨n1 + j.1, by omega⟩
      invFun := fun t => if ht : t.1 < n1 then Sum.inl ⟨t.1, ht⟩ else Sum.inr ⟨t.1 - n1, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl i => simp [i.2]
        | inr j =>
          have hnot : ¬ (n1 + j.1 < n1) := by omega
          simp [hnot]
      right_inv := fun t => by
        by_cases ht : t.1 < n1
        · simp [ht]
        · simp [ht]; ext; dsimp; omega }
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => by simp [e, concatE, i.2]
  · refine Finset.prod_congr rfl fun j _ => by
      have hnot : ¬ (n1 + j.1 < n1) := by omega
      simp [e, concatE, hnot]

lemma prefixNonempty_concatE_lt {n n1 : ℕ} (hn1 : n1 ≤ n) (h : Fin n1 → Finset (Fin 4))
    (E2 : Fin (n - n1) → Finset (Fin 4)) (t : Fin n1) :
    prefixNonempty (concatE hn1 h E2) ⟨t.1, lt_of_lt_of_le t.2 hn1⟩ = prefixNonempty h t := by
  unfold prefixNonempty
  refine Finset.card_bij (fun s hs => ⟨s.1, by
    rw [Finset.mem_filter] at hs; exact lt_trans hs.2.1 t.2⟩) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    have hs1 : s.1 < n1 := lt_trans hs.2.1 t.2
    refine ⟨Finset.mem_univ _, hs.2.1, ?_⟩
    simpa [concatE, hs1] using hs.2.2
  · intro s₁ _ s₂ _ hEq
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  · intro s hs
    rw [Finset.mem_filter] at hs
    refine ⟨⟨s.1, lt_of_lt_of_le s.2 hn1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.1, ?_⟩, rfl⟩
    simpa [concatE, s.2] using hs.2.2

lemma prefixNonempty_lt_of_isPhase1Prefix {M n1 : ℕ} {h : Fin n1 → Finset (Fin 4)}
    (hh : isPhase1Prefix M h) (t : Fin n1) :
    prefixNonempty h t < M := by
  rcases hh with ⟨hlen, h0, hpos⟩
  by_cases hM : M = 0
  · have hn1 : n1 = 0 := h0 hM; subst hn1; exact Fin.elim0 t
  · have hMp : 0 < M := Nat.pos_of_ne_zero hM
    obtain ⟨hn1p, hlast⟩ := hpos hMp
    rw [nonemptySlots_length] at hlen
    have hsub : Finset.univ.filter (fun s : Fin n1 => s.1 < t.1 ∧ (h s).Nonempty) ⊂
        Finset.univ.filter (fun s : Fin n1 => (h s).Nonempty) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun s hs => ?_, fun hEq => ?_⟩
      · rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hs.2.2⟩
      · have hmem : (⟨n1 - 1, by omega⟩ : Fin n1) ∈
            Finset.univ.filter (fun s : Fin n1 => (h s).Nonempty) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
        rw [← hEq, Finset.mem_filter] at hmem
        dsimp at hmem; omega
    have hlt := Finset.card_lt_card hsub
    unfold countPred at hlen; unfold prefixNonempty
    rw [← hlen]; exact hlt

lemma prefixNonempty_concatE_ge {M n n1 : ℕ} (hn1 : n1 ≤ n) {h : Fin n1 → Finset (Fin 4)}
    (hh : isPhase1Prefix M h) (E2 : Fin (n - n1) → Finset (Fin 4))
    (t : Fin n) (ht : n1 ≤ t.1) :
    M ≤ prefixNonempty (concatE hn1 h E2) t := by
  have hlen := hh.1
  rw [nonemptySlots_length] at hlen
  rw [← hlen]
  unfold countPred prefixNonempty
  refine Finset.card_le_card_of_injOn (fun s : Fin n1 => (⟨s.1, lt_of_lt_of_le s.2 hn1⟩ : Fin n)) ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
    refine ⟨Finset.mem_univ _, lt_of_lt_of_le s.2 ht, ?_⟩
    simpa [concatE, s.2] using hs.2
  · intro s₁ _ s₂ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)

lemma nonemptySlots_concatE {n n1 : ℕ} (hn1 : n1 ≤ n) (h : Fin n1 → Finset (Fin 4))
    (E2 : Fin (n - n1) → Finset (Fin 4)) :
    nonemptySlots (concatE hn1 h E2) =
      (nonemptySlots h).map (fun i => ⟨i.1, lt_of_lt_of_le i.2 hn1⟩) ++
      (nonemptySlots E2).map (fun j => ⟨n1 + j.1, by omega⟩) := by
  unfold nonemptySlots
  -- Split `List.finRange n` into first `n1` and last `n - n1` elements.
  have hsplit : List.finRange n =
      (List.finRange n1).map (fun i => ⟨i.1, lt_of_lt_of_le i.2 hn1⟩) ++
      (List.finRange (n - n1)).map (fun j => ⟨n1 + j.1, by omega⟩) := by
    refine List.ext_getElem ?_ ?_
    · simp; omega
    · intro k hk1 hk2
      rw [List.getElem_finRange]
      by_cases hk : k < n1
      · rw [List.getElem_append_left (by simp; exact hk), List.getElem_map, List.getElem_finRange]
        ext; simp
      · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
        ext; simp; omega
  rw [hsplit, List.filter_append, List.filter_map, List.filter_map]
  congr 1
  · congr 1; exact List.filter_congr fun i _ => by simp [concatE, i.2]
  · congr 1; exact List.filter_congr fun j _ => by
      have hnot : ¬ (n1 + j.1 < n1) := by omega
      simp [concatE, hnot]

lemma phase1Done_concatE {M n n1 : ℕ} (hn1 : n1 ≤ n) {h : Fin n1 → Finset (Fin 4)}
    (hh : isPhase1Prefix M h) (E2 : Fin (n - n1) → Finset (Fin 4)) :
    phase1Done M (concatE hn1 h E2) := by
  unfold phase1Done
  rw [nonemptySlots_concatE, List.length_append, List.length_map, hh.1]
  omega

lemma phase1Len_concatE {M n n1 : ℕ} (hn1 : n1 ≤ n) {h : Fin n1 → Finset (Fin 4)}
    (hh : isPhase1Prefix M h) (E2 : Fin (n - n1) → Finset (Fin 4)) :
    phase1Len M (concatE hn1 h E2) = n1 := by
  unfold phase1Len
  by_cases hM : M = 0
  · simp [hM, hh.2.1 hM]
  · have hMp : 0 < M := Nat.pos_of_ne_zero hM
    have hd : phase1Done M (concatE hn1 h E2) := phase1Done_concatE hn1 hh E2
    have hcond : 0 < M ∧ M ≤ (nonemptySlots (concatE hn1 h E2)).length := ⟨hMp, hd⟩
    rw [dif_pos hcond]
    obtain ⟨hn1p, hlast⟩ := hh.2.2 hMp
    -- The `(M - 1)`-th element of `nonemptySlots (concatE hn1 h E2)` is the last element of
    -- `nonemptySlots h`, which is `⟨n1 - 1, _⟩` because `h ⟨n1 - 1, _⟩` is nonempty!
    have hget : ((nonemptySlots (concatE hn1 h E2))[M - 1]'(by omega)).1 =
        ((nonemptySlots h)[M - 1]'(by rw [hh.1]; omega)).1 := by
      have hl : M - 1 < ((nonemptySlots h).map (fun i : Fin n1 => (⟨i.1, lt_of_lt_of_le i.2 hn1⟩ : Fin n))).length := by
        rw [List.length_map, hh.1]; omega
      simp only [nonemptySlots_concatE, List.getElem_append_left hl, List.getElem_map]
    rw [hget]
    -- Show `(nonemptySlots h)[M - 1] = ⟨n1 - 1, _⟩`.
    have hmem : (⟨n1 - 1, by omega⟩ : Fin n1) ∈ nonemptySlots h := by
      unfold nonemptySlots; rw [List.mem_filter]; exact ⟨List.mem_finRange _, decide_eq_true hlast⟩
    have hsorted : (nonemptySlots h).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n1).filter _
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
    have hidx_last : idx = M - 1 := by
      by_contra hne
      have hlt_idx : idx < M - 1 := by rw [hh.1] at hidx_lt; omega
      have hlt_val := List.pairwise_iff_getElem.mp hsorted idx (M - 1) hidx_lt (by rw [hh.1]; omega) hlt_idx
      rw [hidx_eq] at hlt_val
      have : ((nonemptySlots h)[M - 1]'(by rw [hh.1]; omega)).1 < n1 :=
        ((nonemptySlots h)[M - 1]'(by rw [hh.1]; omega)).2
      exact absurd hlt_val (by simp [Fin.lt_def]; omega)
    subst hidx_last
    rw [hidx_eq]; dsimp only; omega

lemma firstRecVec_concatE {M n n1 : ℕ} (hn1 : n1 ≤ n) {h : Fin n1 → Finset (Fin 4)}
    (hh : isPhase1Prefix M h) (E2 : Fin (n - n1) → Finset (Fin 4)) :
    firstRecVec M (concatE hn1 h E2) (phase1Done_concatE hn1 hh E2) =
      firstRecVec M h (le_of_eq hh.1.symm) := by
  funext j
  unfold firstRecVec
  have hget : (nonemptySlots (concatE hn1 h E2))[j.1]'(lt_of_lt_of_le j.2 (phase1Done_concatE hn1 hh E2)) =
      ⟨((nonemptySlots h)[j.1]'(by rw [hh.1]; exact j.2)).1,
        lt_of_lt_of_le ((nonemptySlots h)[j.1]'(by rw [hh.1]; exact j.2)).2 hn1⟩ := by
    have hl : j.1 < ((nonemptySlots h).map (fun i : Fin n1 => (⟨i.1, lt_of_lt_of_le i.2 hn1⟩ : Fin n))).length := by
      rw [List.length_map, hh.1]; exact j.2
    simp only [nonemptySlots_concatE, List.getElem_append_left hl, List.getElem_map]
  rw [hget]
  simp [concatE, ((nonemptySlots h)[j.1]'(by rw [hh.1]; exact j.2)).2]

/-- If `h t` is nonempty in a Phase-1 prefix `h`, then `t` is the `(prefixNonempty h t)`-th
element of `nonemptySlots h`, so `firstRecVec M h _ ⟨prefixNonempty h t, _⟩ = h t`. -/
lemma firstRecVec_at_slot {M n1 : ℕ} {h : Fin n1 → Finset (Fin 4)}
    (hh : isPhase1Prefix M h) (t : Fin n1) (ht : (h t).Nonempty) :
    firstRecVec M h (le_of_eq hh.1.symm) ⟨prefixNonempty h t, prefixNonempty_lt_of_isPhase1Prefix hh t⟩ = h t := by
  unfold firstRecVec
  suffices hslot : (nonemptySlots h)[prefixNonempty h t]'(by rw [hh.1]; exact prefixNonempty_lt_of_isPhase1Prefix hh t) = t by
    rw [hslot]
  have hmem : t ∈ nonemptySlots h := by
    unfold nonemptySlots; rw [List.mem_filter]; exact ⟨List.mem_finRange t, decide_eq_true ht⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  have hsorted : (nonemptySlots h).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n1).filter _
  -- Count elements of `nonemptySlots h` strictly less than `t`: equals `idx` AND equals `prefixNonempty h t`!
  have hidx_card : idx = prefixNonempty h t := by
    unfold prefixNonempty
    have hbij : (Finset.univ.filter (fun s : Fin n1 => s.1 < t.1 ∧ (h s).Nonempty)).card = idx := by
      symm
      rw [← Fintype.card_fin idx, ← Finset.card_univ]
      refine Finset.card_bij (fun (i : Fin idx) _ => (nonemptySlots h)[i.1]'(lt_trans i.2 hidx_lt)) ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_filter]
        have hlt := List.pairwise_iff_getElem.mp hsorted i.1 idx (lt_trans i.2 hidx_lt) hidx_lt i.2
        rw [hidx_eq] at hlt
        have hmem_i : (nonemptySlots h)[i.1]'(lt_trans i.2 hidx_lt) ∈ nonemptySlots h := List.getElem_mem _
        unfold nonemptySlots at hmem_i; rw [List.mem_filter] at hmem_i
        exact ⟨Finset.mem_univ _, hlt, of_decide_eq_true hmem_i.2⟩
      · intro i₁ _ i₂ _ hEq
        have hnd : (nonemptySlots h).Nodup := (List.nodup_finRange n1).filter _
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
      · intro s hs
        rw [Finset.mem_filter] at hs
        have hmem_s : s ∈ nonemptySlots h := by
          unfold nonemptySlots; rw [List.mem_filter]; exact ⟨List.mem_finRange s, decide_eq_true hs.2.2⟩
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem_s
        have hj_lt_idx : j < idx := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt_ji
          · rw [hidx_eq] at hj_eq; exact lt_irrefl _ (hj_eq ▸ hs.2.1)
          · have := List.pairwise_iff_getElem.mp hsorted idx j hidx_lt hj_lt hlt_ji
            rw [hidx_eq, hj_eq] at this
            exact absurd hs.2.1 (not_lt.mpr (le_of_lt this))
        exact ⟨⟨j, hj_lt_idx⟩, Finset.mem_univ _, hj_eq⟩
    rw [hbij]
  subst hidx_card
  exact hidx_eq

end PrefixDecomposition

/-! ### Partition Equivalences and Per-Prefix Phase-2 Converse -/

section PrefixPhase2Reduction

/-- Partition a vector `Fin L → Fq` into two pieces indexed by a decidable predicate `p` and `¬ p`. -/
noncomputable def finPartition2Equiv {Fq : Type*} {L : ℕ} (p : Fin L → Prop) [DecidablePred p] :
    (Fin L → Fq) ≃
      (Fin (Finset.univ.filter p).card → Fq) ×
      (Fin (Finset.univ.filter (fun j => ¬ p j)).card → Fq) := by
  let e1 : { j : Fin L // j ∈ Finset.univ.filter p } ≃ Fin (Finset.univ.filter p).card :=
    (Finset.univ.filter p).equivFin
  let e2 : { j : Fin L // j ∈ Finset.univ.filter (fun j => ¬ p j) } ≃
      Fin (Finset.univ.filter (fun j => ¬ p j)).card :=
    (Finset.univ.filter (fun j => ¬ p j)).equivFin
  let eIdx : Fin L ≃
      Fin (Finset.univ.filter p).card ⊕ Fin (Finset.univ.filter (fun j => ¬ p j)).card :=
    { toFun := fun j =>
        if hj : p j then Sum.inl (e1 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
        else Sum.inr (e2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      invFun := fun s => match s with
        | Sum.inl a => (e1.symm a).1
        | Sum.inr b => (e2.symm b).1
      left_inv := fun j => by
        by_cases hj : p j
        · simp [hj]
        · simp [hj]
      right_inv := fun s => by
        cases s with
        | inl a =>
          have hmem := (e1.symm a).2
          rw [Finset.mem_filter] at hmem
          simp [hmem.2]
        | inr b =>
          have hmem := (e2.symm b).2
          rw [Finset.mem_filter] at hmem
          simp [hmem.2] }
  exact (Equiv.arrowCongr eIdx (Equiv.refl Fq)).trans (Equiv.sumArrowEquivProdArrow _ _ Fq)

/-- Partition a vector `Fin L → Fq` into four pieces indexed by three pairwise-disjoint decidable
predicates `p1, p2, p3` and their complement `¬ (p1 ∨ p2 ∨ p3)`. -/
noncomputable def finPartition4Equiv {Fq : Type*} {L : ℕ}
    (p1 p2 p3 : Fin L → Prop) [DecidablePred p1] [DecidablePred p2] [DecidablePred p3]
    (h12 : ∀ j, ¬ (p1 j ∧ p2 j)) (h13 : ∀ j, ¬ (p1 j ∧ p3 j)) (h23 : ∀ j, ¬ (p2 j ∧ p3 j)) :
    (Fin L → Fq) ≃
      (((Fin (Finset.univ.filter p1).card → Fq) ×
        (Fin (Finset.univ.filter p2).card → Fq)) ×
       (Fin (Finset.univ.filter p3).card → Fq)) ×
      (Fin (Finset.univ.filter (fun j => ¬ p1 j ∧ ¬ p2 j ∧ ¬ p3 j)).card → Fq) := by
  let e1 := (Finset.univ.filter p1).equivFin
  let e2 := (Finset.univ.filter p2).equivFin
  let e3 := (Finset.univ.filter p3).equivFin
  let eg := (Finset.univ.filter (fun j => ¬ p1 j ∧ ¬ p2 j ∧ ¬ p3 j)).equivFin
  let eIdx : Fin L ≃
      ((Fin (Finset.univ.filter p1).card ⊕ Fin (Finset.univ.filter p2).card) ⊕
       Fin (Finset.univ.filter p3).card) ⊕
      Fin (Finset.univ.filter (fun j => ¬ p1 j ∧ ¬ p2 j ∧ ¬ p3 j)).card :=
    { toFun := fun j =>
        if h1 : p1 j then Sum.inl (Sum.inl (Sum.inl (e1 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩)))
        else if h2 : p2 j then Sum.inl (Sum.inl (Sum.inr (e2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩⟩)))
        else if h3 : p3 j then Sum.inl (Sum.inr (e3 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h3⟩⟩))
        else Sum.inr (eg ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨h1, h2, h3⟩⟩⟩)
      invFun := fun s => match s with
        | Sum.inl (Sum.inl (Sum.inl a)) => (e1.symm a).1
        | Sum.inl (Sum.inl (Sum.inr b)) => (e2.symm b).1
        | Sum.inl (Sum.inr c) => (e3.symm c).1
        | Sum.inr d => (eg.symm d).1
      left_inv := fun j => by
        by_cases h1 : p1 j
        · simp [h1]
        · by_cases h2 : p2 j
          · simp [h1, h2]
          · by_cases h3 : p3 j
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
      right_inv := fun s => by
        rcases s with ((a | b) | c) | d
        · have hm := (Finset.mem_filter.mp (e1.symm a).2).2; simp [hm]
        · have hm := (Finset.mem_filter.mp (e2.symm b).2).2
          have h1 : ¬ p1 (e2.symm b).1 := fun h => h12 _ ⟨h, hm⟩
          simp [h1, hm]
        · have hm := (Finset.mem_filter.mp (e3.symm c).2).2
          have h1 : ¬ p1 (e3.symm c).1 := fun h => h13 _ ⟨h, hm⟩
          have h2 : ¬ p2 (e3.symm c).1 := fun h => h23 _ ⟨h, hm⟩
          simp [h1, h2, hm]
        · have hm := (Finset.mem_filter.mp (eg.symm d).2).2
          simp [hm.1, hm.2.1, hm.2.2] }
  exact (Equiv.arrowCongr eIdx (Equiv.refl Fq)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Fq).trans
      (Equiv.prodCongr
        ((Equiv.sumArrowEquivProdArrow _ _ Fq).trans
          (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ Fq) (Equiv.refl _)))
        (Equiv.refl _)))

/-- First reception set of session-`i` packet `j` given Phase-1 prefix `h`. -/
def recOfPrefix {m : Fin 4 → ℕ} {n1 : ℕ} (h : Fin n1 → Finset (Fin 4))
    (hh : isPhase1Prefix (Mtot m) h) (i : Fin 4) (j : Fin (m i)) : Finset (Fin 4) :=
  firstRecVec (Mtot m) h (le_of_eq hh.1.symm) (globalIdx m i j)

/-- Number of session-`i` packets with first reception set `S` under Phase-1 prefix `h`. -/
def countQPrefix {m : Fin 4 → ℕ} {n1 : ℕ} (h : Fin n1 → Finset (Fin 4))
    (hh : isPhase1Prefix (Mtot m) h) (i : Fin 4) (S : Finset (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun j : Fin (m i) => recOfPrefix h hh i j = S)).card

/-- Conditional error probability of `code` for receiver `k` given Phase-1 prefix `h`
(averaged over uniform messages `M : Msg4 Fq m` and i.i.d. Phase-2 erasures `E2`). -/
noncomputable def condErrGivenPrefix {Fq : Type*} [Fintype Fq] [Nonempty Fq]
    {n n1 : ℕ} (hn1 : n1 ≤ n) {m : Fin 4 → ℕ} (P : ReceptionLaw 4)
    (code : TwoPhaseCode Fq n m) (h : Fin n1 → Finset (Fin 4)) (k : Fin 4) : ℝ :=
  let Q2 : ProbDist (Msg4 Fq m × (Fin (n - n1) → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P (n - n1))
  match k with
  | ⟨0, _⟩ => estErrorProb
      (Q2.map fun p => (p.1.1, (twoPhaseObs code 0 p.1 (concatE hn1 h p.2), concatE hn1 h p.2)))
      (fun o => code.dec0 o.1 o.2)
  | ⟨1, _⟩ => estErrorProb
      (Q2.map fun p => (p.1.2.1, (twoPhaseObs code 1 p.1 (concatE hn1 h p.2), concatE hn1 h p.2)))
      (fun o => code.dec1 o.1 o.2)
  | ⟨2, _⟩ => estErrorProb
      (Q2.map fun p => (p.1.2.2.1, (twoPhaseObs code 2 p.1 (concatE hn1 h p.2), concatE hn1 h p.2)))
      (fun o => code.dec2 o.1 o.2)
  | ⟨3, _⟩ => estErrorProb
      (Q2.map fun p => (p.1.2.2.2, (twoPhaseObs code 3 p.1 (concatE hn1 h p.2), concatE hn1 h p.2)))
      (fun o => code.dec3 o.1 o.2)

lemma finPartition2Equiv_symm_eq_of_eq {Fq : Type*} {L : ℕ} (p : Fin L → Prop) [DecidablePred p]
    (a a' : Fin (Finset.univ.filter p).card → Fq)
    (b : Fin (Finset.univ.filter (fun j => ¬ p j)).card → Fq) (j : Fin L)
    (h : p j → a = a') :
    (finPartition2Equiv p).symm (a, b) j = (finPartition2Equiv p).symm (a', b) j := by
  by_cases hj : p j
  · rw [h hj]
  · simp [finPartition2Equiv, hj]

lemma finPartition4Equiv_symm_eq_of_eq {Fq : Type*} {L : ℕ}
    (p1 p2 p3 : Fin L → Prop) [DecidablePred p1] [DecidablePred p2] [DecidablePred p3]
    (h12 : ∀ j, ¬ (p1 j ∧ p2 j)) (h13 : ∀ j, ¬ (p1 j ∧ p3 j)) (h23 : ∀ j, ¬ (p2 j ∧ p3 j))
    (a1 a1' : Fin (Finset.univ.filter p1).card → Fq)
    (a2 a2' : Fin (Finset.univ.filter p2).card → Fq)
    (a3 a3' : Fin (Finset.univ.filter p3).card → Fq)
    (g : Fin (Finset.univ.filter (fun j => ¬ p1 j ∧ ¬ p2 j ∧ ¬ p3 j)).card → Fq) (j : Fin L)
    (hp1 : p1 j → a1 = a1') (hp2 : p2 j → a2 = a2') (hp3 : p3 j → a3 = a3') :
    (finPartition4Equiv p1 p2 p3 h12 h13 h23).symm (((a1, a2), a3), g) j =
      (finPartition4Equiv p1 p2 p3 h12 h13 h23).symm (((a1', a2'), a3'), g) j := by
  by_cases h1 : p1 j
  · simp [finPartition4Equiv, h1, hp1 h1]
  · by_cases h2 : p2 j
    · simp [finPartition4Equiv, h1, h2, hp2 h2]
    · by_cases h3 : p3 j
      · simp [finPartition4Equiv, h1, h2, h3, hp3 h3]
      · simp [finPartition4Equiv, h1, h2, h3]

open Classical in
private lemma estErrorProb_map_eq {α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    (μ : ProbDist α') (f : α' → β' × γ') (d : γ' → β') :
    estErrorProb (μ.map f) d = ∑ a : α', if d (f a).2 ≠ (f a).1 then μ.pmf a else 0 := by
  classical
  unfold estErrorProb ProbDist.map; dsimp only
  have hcalc : (∑ xy : β' × γ', if d xy.2 ≠ xy.1 then ∑ a : α', if f a = xy then μ.pmf a else 0 else 0) =
      ∑ a : α', if d (f a).2 ≠ (f a).1 then μ.pmf a else 0 := by
    calc ∑ xy : β' × γ', (if d xy.2 ≠ xy.1 then ∑ a : α', if f a = xy then μ.pmf a else 0 else 0)
        = ∑ xy : β' × γ', ∑ a : α', if d xy.2 ≠ xy.1 then (if f a = xy then μ.pmf a else 0) else 0 :=
          Finset.sum_congr rfl fun xy _ => by split_ifs <;> simp
      _ = ∑ a : α', ∑ xy : β' × γ', if d xy.2 ≠ xy.1 then (if f a = xy then μ.pmf a else 0) else 0 :=
          Finset.sum_comm
      _ = ∑ a : α', if d (f a).2 ≠ (f a).1 then μ.pmf a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (f a)]
          · simp
          · intro xy _ hne; simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
  refine Eq.trans (Finset.sum_congr rfl fun xy _ => ?_) hcalc
  by_cases hneq : d xy.2 ≠ xy.1
  · rw [if_pos hneq, if_pos hneq]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases heq : f a = xy
      · rw [if_pos heq, if_pos heq]
      · rw [if_neg heq, if_neg heq]
  · rw [if_neg hneq, if_neg hneq]

set_option maxHeartbeats 600000 in
/-- **Per-prefix Phase-2 converse**: for any valid Phase-1 prefix `h : Fin n1 → Finset (Fin 4)`
(`n1 ≤ n`), averaging `phase2_converse_ineq` over the genie packets gives the exact finite-blocklength
bound of Appendix C in terms of the prefix's residual block sizes and conditional error probabilities
`condErrGivenPrefix`. -/
theorem phase2_converse_given_prefix.{u} {Fq : Type u} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw 4) (hp : ∀ k : Fin 4, 0 < pRec P {k})
    {n n1 : ℕ} (hn1 : n1 ≤ n) {m : Fin 4 → ℕ}
    (code : TwoPhaseCode Fq n m)
    (h : Fin n1 → Finset (Fin 4)) (hh : isPhase1Prefix (Mtot m) h) :
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    let a12 := countQPrefix h hh 0 {1}
    let a13 := countQPrefix h hh 0 {2}
    let a14 := countQPrefix h hh 0 {3}
    let b21 := countQPrefix h hh 1 {0}
    let b23 := (Finset.univ.filter (fun j : Fin (m 1) =>
      recOfPrefix h hh 1 j = {2} ∨ recOfPrefix h hh 1 j = {0, 2})).card
    let b24 := (Finset.univ.filter (fun j : Fin (m 1) =>
      recOfPrefix h hh 1 j = {3} ∨ recOfPrefix h hh 1 j = {0, 3})).card
    let c3 := (Finset.univ.filter (fun j : Fin (m 2) => (2 : Fin 4) ∉ recOfPrefix h hh 2 j)).card
    let c4 := (Finset.univ.filter (fun j : Fin (m 3) => (3 : Fin 4) ∉ recOfPrefix h hh 3 j)).card
    let e0 := condErrGivenPrefix hn1 P code h 0
    let e1 := condErrGivenPrefix hn1 P code h 1
    let e2 := condErrGivenPrefix hn1 P code h 2
    let e3 := condErrGivenPrefix hn1 P code h 3
    ((n - n1 : ℕ) : ℝ) - (pRec P {1, 2} / (D4 P * pRec P {2})) * (c3 : ℝ)
                       - (pRec P {1, 3} / (D4 P * pRec P {3})) * (c4 : ℝ) ≥
      (1 / D4 P) * ((b21 + b23 + b24 : ℝ) +
        max ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
             (pRec P {1} / pRec P {0, 1, 3}) * (a13 : ℝ) +
             (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ)) * (a14 : ℝ))
            ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
             (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ)) * (a13 : ℝ) +
             (pRec P {1} / pRec P {0, 1, 2}) * (a14 : ℝ))) -
      phase2FanoSlack P a12 a13 a14 b21 b23 b24 c3 c4 e0 e1 e2 e3 := by
  classical
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  dsimp only
  -- Define the four session partitions.
  let p0_1 : Fin (m 0) → Prop := fun j => recOfPrefix h hh 0 j = {1}
  let p0_2 : Fin (m 0) → Prop := fun j => recOfPrefix h hh 0 j = {2}
  let p0_3 : Fin (m 0) → Prop := fun j => recOfPrefix h hh 0 j = {3}
  let p1_1 : Fin (m 1) → Prop := fun j => recOfPrefix h hh 1 j = {0}
  let p1_2 : Fin (m 1) → Prop := fun j => recOfPrefix h hh 1 j = {2} ∨ recOfPrefix h hh 1 j = {0, 2}
  let p1_3 : Fin (m 1) → Prop := fun j => recOfPrefix h hh 1 j = {3} ∨ recOfPrefix h hh 1 j = {0, 3}
  let p2_1 : Fin (m 2) → Prop := fun j => (2 : Fin 4) ∉ recOfPrefix h hh 2 j
  let p3_1 : Fin (m 3) → Prop := fun j => (3 : Fin 4) ∉ recOfPrefix h hh 3 j
  have h0_12 : ∀ j, ¬ (p0_1 j ∧ p0_2 j) := fun j ⟨h1, h2⟩ => by
    dsimp [p0_1, p0_2] at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  have h0_13 : ∀ j, ¬ (p0_1 j ∧ p0_3 j) := fun j ⟨h1, h3⟩ => by
    dsimp [p0_1, p0_3] at h1 h3; rw [h1] at h3; exact absurd h3 (by decide)
  have h0_23 : ∀ j, ¬ (p0_2 j ∧ p0_3 j) := fun j ⟨h2, h3⟩ => by
    dsimp [p0_2, p0_3] at h2 h3; rw [h2] at h3; exact absurd h3 (by decide)
  have h1_12 : ∀ j, ¬ (p1_1 j ∧ p1_2 j) := fun j ⟨h1, h2⟩ => by
    dsimp [p1_1, p1_2] at h1 h2; rcases h2 with h2 | h2 <;> (rw [h1] at h2; exact absurd h2 (by decide))
  have h1_13 : ∀ j, ¬ (p1_1 j ∧ p1_3 j) := fun j ⟨h1, h3⟩ => by
    dsimp [p1_1, p1_3] at h1 h3; rcases h3 with h3 | h3 <;> (rw [h1] at h3; exact absurd h3 (by decide))
  have h1_23 : ∀ j, ¬ (p1_2 j ∧ p1_3 j) := fun j ⟨h2, h3⟩ => by
    dsimp [p1_2, p1_3] at h2 h3
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> (rw [h2] at h3; exact absurd h3 (by decide))
  let eq0 := finPartition4Equiv (Fq := Fq) p0_1 p0_2 p0_3 h0_12 h0_13 h0_23
  let eq1 := finPartition4Equiv (Fq := Fq) p1_1 p1_2 p1_3 h1_12 h1_13 h1_23
  let eq2 := finPartition2Equiv (Fq := Fq) p2_1
  let eq3 := finPartition2Equiv (Fq := Fq) p3_1
  let a12 := (Finset.univ.filter p0_1).card
  let a13 := (Finset.univ.filter p0_2).card
  let a14 := (Finset.univ.filter p0_3).card
  let b21 := (Finset.univ.filter p1_1).card
  let b23 := (Finset.univ.filter p1_2).card
  let b24 := (Finset.univ.filter p1_3).card
  let c3 := (Finset.univ.filter p2_1).card
  let c4 := (Finset.univ.filter p3_1).card
  let g0 := (Finset.univ.filter (fun j => ¬ p0_1 j ∧ ¬ p0_2 j ∧ ¬ p0_3 j)).card
  let g1 := (Finset.univ.filter (fun j => ¬ p1_1 j ∧ ¬ p1_2 j ∧ ¬ p1_3 j)).card
  let g2 := (Finset.univ.filter (fun j => ¬ p2_1 j)).card
  let g3 := (Finset.univ.filter (fun j => ¬ p3_1 j)).card
  let Res := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4
  let Gen := (Fin g0 → Fq) × (Fin g1 → Fq) × (Fin g2 → Fq) × (Fin g3 → Fq)
  let msgEquiv : Msg4 Fq m ≃ Res × Gen :=
    { toFun := fun M =>
        ((((eq0 M.1).1, (eq1 M.2.1).1), ((eq2 M.2.2.1).1, (eq3 M.2.2.2).1)),
         ((eq0 M.1).2, (eq1 M.2.1).2, (eq2 M.2.2.1).2, (eq3 M.2.2.2).2))
      invFun := fun ⟨r, g⟩ =>
        (eq0.symm (r.1.1, g.1), eq1.symm (r.1.2, g.2.1),
         eq2.symm (r.2.1, g.2.2.1), eq3.symm (r.2.2, g.2.2.2))
      left_inv := fun ⟨M0, M1, M2, M3⟩ => by
        simp [Equiv.symm_apply_apply]
      right_inv := fun ⟨⟨⟨r0, r1⟩, ⟨r2, r3⟩⟩, ⟨gv0, gv1, gv2, gv3⟩⟩ => by
        simp [Equiv.apply_symm_apply] }
  let c₀ : Fq := Classical.arbitrary Fq
  let dA12 : Fin a12 → Fq := fun _ => c₀
  let dA13 : Fin a13 → Fq := fun _ => c₀
  let dA14 : Fin a14 → Fq := fun _ => c₀
  let dB21 : Fin b21 → Fq := fun _ => c₀
  let dB23 : Fin b23 → Fq := fun _ => c₀
  let dB24 : Fin b24 → Fq := fun _ => c₀
  let dC3 : Fin c3 → Fq := fun _ => c₀
  let dC4 : Fin c4 → Fq := fun _ => c₀
  -- Helper: reconstruct full length-`n` observation from proxy Phase-1 message `Mproxy` and Phase-2 output `y2`.
  let mkObs (k : Fin 4) (Mproxy : Msg4 Fq m) (y2 : Fin (n - n1) → Option Fq) : Fin n → Option Fq :=
    fun t =>
      if ht : t.1 < n1 then
        if k ∈ h ⟨t.1, ht⟩ then
          some (pktVal m Mproxy ⟨prefixNonempty h ⟨t.1, ht⟩, prefixNonempty_lt_of_isPhase1Prefix hh ⟨t.1, ht⟩⟩)
        else none
      else y2 ⟨t.1 - n1, by omega⟩
  -- For each genie value `gv : Gen`, define the Phase-2 code and genie-aided decoders,
  -- and apply `phase2_converse_ineq`!
  let n2 := n - n1
  let encG (gv : Gen) : ∀ t : Fin n2, Res → (Fin t.1 → Finset (Fin 4)) → Fq :=
    fun t r E2pre => code.enc2 n1 h t (msgEquiv.symm (r, gv)) E2pre
  let dec1G (gv : Gen) :
      (Fin n2 → Option Fq) →
      ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) ×
      (Fin n2 → Finset (Fin 4)) →
      (((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) :=
    fun y2 ⟨⟨rB, rC⟩, E2⟩ =>
      let Mproxy := msgEquiv.symm (((((dA12, dA13), dA14), rB), rC), gv)
      (eq0 (code.dec0 (mkObs 0 Mproxy y2) (concatE hn1 h E2))).1
  let dec2G (gv : Gen) :
      (Fin n2 → Option Fq) →
      ((Fin a12 → Fq) × ((Fin c3 → Fq) × (Fin c4 → Fq))) × (Fin n2 → Finset (Fin 4)) →
      (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) :=
    fun y2 ⟨⟨rA12, rC⟩, E2⟩ =>
      let Mproxy := msgEquiv.symm (((((rA12, dA13), dA14), ((dB21, dB23), dB24)), rC), gv)
      (eq1 (code.dec1 (mkObs 1 Mproxy y2) (concatE hn1 h E2))).1
  let dec3G (gv : Gen) :
      (Fin n2 → Option Fq) →
      (((Fin a13 → Fq) × (Fin b23 → Fq)) × (Fin c4 → Fq)) × (Fin n2 → Finset (Fin 4)) →
      (Fin c3 → Fq) :=
    fun y2 ⟨⟨⟨rA13, rB23⟩, rC4⟩, E2⟩ =>
      let Mproxy := msgEquiv.symm (((((dA12, rA13), dA14), ((dB21, rB23), dB24)), (dC3, rC4)), gv)
      (eq2 (code.dec2 (mkObs 2 Mproxy y2) (concatE hn1 h E2))).1
  let dec4G (gv : Gen) :
      (Fin n2 → Option Fq) →
      (((Fin a14 → Fq) × (Fin b24 → Fq)) × (Fin c3 → Fq)) × (Fin n2 → Finset (Fin 4)) →
      (Fin c4 → Fq) :=
    fun y2 ⟨⟨⟨rA14, rB24⟩, rC3⟩, E2⟩ =>
      let Mproxy := msgEquiv.symm (((((dA12, dA13), rA14), ((dB21, dB23), rB24)), (rC3, dC4)), gv)
      (eq3 (code.dec3 (mkObs 3 Mproxy y2) (concatE hn1 h E2))).1
  -- Key observation-matching lemma: on `M = msgEquiv.symm (r, gv)` and `E = concatE hn1 h E2`,
  -- each proxy observation equals `twoPhaseObs code k M E`!
  have hobs_match : ∀ (k : Fin 4) (r : Res) (gv : Gen) (E2 : Fin n2 → Finset (Fin 4))
      (Mproxy : Msg4 Fq m)
      (hP1 : ∀ t : Fin n1, k ∈ h t →
        pktVal m Mproxy ⟨prefixNonempty h t, prefixNonempty_lt_of_isPhase1Prefix hh t⟩ =
        pktVal m (msgEquiv.symm (r, gv)) ⟨prefixNonempty h t, prefixNonempty_lt_of_isPhase1Prefix hh t⟩),
      mkObs k Mproxy (obsSubset (fun t m' _ => encG gv t m') {k} (r, ()) E2) =
        twoPhaseObs code k (msgEquiv.symm (r, gv)) (concatE hn1 h E2) := by
    intro k r gv E2 Mproxy hP1
    funext t
    dsimp only [mkObs, twoPhaseObs]
    by_cases ht : t.1 < n1
    · simp only [ht, dite_true, concatE]
      split_ifs with hk
      · congr 1
        have hpc := prefixNonempty_concatE_lt hn1 h E2 ⟨t.1, ht⟩
        have hlt : prefixNonempty (concatE hn1 h E2) t < Mtot m := by
          rw [show t = ⟨t.1, lt_of_lt_of_le ht hn1⟩ from Fin.ext rfl, hpc]
          exact prefixNonempty_lt_of_isPhase1Prefix hh ⟨t.1, ht⟩
        unfold twoPhaseTx
        simp only [hlt, dite_true]
        have hidx : (⟨prefixNonempty (concatE hn1 h E2) t, hlt⟩ : Fin (Mtot m)) =
            ⟨prefixNonempty h ⟨t.1, ht⟩, prefixNonempty_lt_of_isPhase1Prefix hh ⟨t.1, ht⟩⟩ := by
          ext; simpa using hpc
        rw [hidx]
        exact hP1 ⟨t.1, ht⟩ hk
      · rfl
    · simp only [ht, dite_false, concatE]
      have hge : n1 ≤ t.1 := Nat.le_of_not_lt ht
      have hnotlt : ¬ prefixNonempty (concatE hn1 h E2) t < Mtot m :=
        not_lt.mpr (prefixNonempty_concatE_ge hn1 hh E2 t hge)
      have hlen_eq : phase1Len (Mtot m) (concatE hn1 h E2) = n1 := phase1Len_concatE hn1 hh E2
      have hne_iff : (E2 ⟨t.1 - n1, by omega⟩ ∩ {k}).Nonempty ↔ k ∈ E2 ⟨t.1 - n1, by omega⟩ := by
        simp [Finset.Nonempty]
      unfold obsSubset; simp only [hne_iff]
      split_ifs with hk
      · congr 1
        unfold twoPhaseTx
        simp only [hnotlt, dite_false]
        -- Align `phase1Len (Mtot m) (concatE hn1 h E2)` with `n1` using `hlen_eq`.
        have htx :
            (let n1' := phase1Len (Mtot m) (concatE hn1 h E2)
             if ht' : n1' ≤ t.1 then
               code.enc2 n1' (fun i => concatE hn1 h E2 ⟨i.1, lt_of_lt_of_le i.2 (phase1Len_le (Mtot m) (concatE hn1 h E2))⟩)
                 ⟨t.1 - n1', by omega⟩ (msgEquiv.symm (r, gv))
                 (fun j => concatE hn1 h E2 ⟨n1' + j.1, by omega⟩)
             else code.enc2 0 Fin.elim0 ⟨t.1, by simp⟩ (msgEquiv.symm (r, gv)) (fun j => concatE hn1 h E2 ⟨j.1, lt_trans j.2 t.2⟩)) =
            code.enc2 n1 h ⟨t.1 - n1, by omega⟩ (msgEquiv.symm (r, gv))
              (fun j => E2 ⟨j.1, by omega⟩) := by
          dsimp only
          generalize_proofs pf1 pf2 pf3 pf4
          revert pf1 pf2 pf3 pf4
          rw [hlen_eq]
          intro pf1 pf2 pf3 pf4
          rw [dif_pos hge]
          congr 1
          · funext i; simp [concatE, i.2]
          · funext j
            have hnj : ¬ (n1 + j.1 < n1) := by omega
            simp [concatE, hnj]
        exact htx.symm
      · rfl
  -- Now apply `phase2_converse_ineq` for each `gv : Gen` and average over `gv : Gen`!
  let Qres : ProbDist (Res × (Fin n2 → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Res)).prod (iidDist P n2)
  let e1G (gv : Gen) : ℝ :=
    estErrorProb (Qres.map fun ω => (ω.1.1.1,
      (obsSubset (fun t m' _ => encG gv t m') {0} (ω.1, ()) ω.2, ((ω.1.1.2, ω.1.2), ω.2))))
      (fun p => dec1G gv p.1 p.2)
  let e2G (gv : Gen) : ℝ :=
    estErrorProb (Qres.map fun ω => (ω.1.1.2,
      (obsSubset (fun t m' _ => encG gv t m') {1} (ω.1, ()) ω.2, ((ω.1.1.1.1.1, ω.1.2), ω.2))))
      (fun p => dec2G gv p.1 p.2)
  let e3G (gv : Gen) : ℝ :=
    estErrorProb (Qres.map fun ω => (ω.1.2.1,
      (obsSubset (fun t m' _ => encG gv t m') {2} (ω.1, ()) ω.2, (((ω.1.1.1.1.2, ω.1.1.2.1.2), ω.1.2.2), ω.2))))
      (fun p => dec3G gv p.1 p.2)
  let e4G (gv : Gen) : ℝ :=
    estErrorProb (Qres.map fun ω => (ω.1.2.2,
      (obsSubset (fun t m' _ => encG gv t m') {3} (ω.1, ()) ω.2, (((ω.1.1.1.2, ω.1.1.2.2), ω.1.2.1), ω.2))))
      (fun p => dec4G gv p.1 p.2)
  -- Each `phase2_converse_ineq` gives the bound for fixed `gv`:
  have hgv : ∀ gv : Gen,
      (n2 : ℝ) - (pRec P {1, 2} / (D4 P * pRec P {2})) * (c3 : ℝ)
               - (pRec P {1, 3} / (D4 P * pRec P {3})) * (c4 : ℝ) ≥
        (1 / D4 P) * ((b21 + b23 + b24 : ℝ) +
          max ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
               (pRec P {1} / pRec P {0, 1, 3}) * (a13 : ℝ) +
               (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ)) * (a14 : ℝ))
              ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
               (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ)) * (a13 : ℝ) +
               (pRec P {1} / pRec P {0, 1, 2}) * (a14 : ℝ))) -
        phase2FanoSlack P a12 a13 a14 b21 b23 b24 c3 c4 (e1G gv) (e2G gv) (e3G gv) (e4G gv) :=
    fun gv => phase2_converse_ineq hq P hp n2 a12 a13 a14 b21 b23 b24 c3 c4
      (encG gv) (dec1G gv) (dec2G gv) (dec3G gv) (dec4G gv)
  -- Show the average of `e_{k+1}G gv` over `gv : Gen` is `≤ condErrGivenPrefix hn1 P code h k`!
  have hcardG_pos : (0 : ℝ) < (Fintype.card Gen : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardR_pos : (0 : ℝ) < (Fintype.card Res : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardM_eq : (Fintype.card (Msg4 Fq m) : ℝ) = (Fintype.card Res : ℝ) * (Fintype.card Gen : ℝ) := by
    rw [Fintype.card_congr msgEquiv, Fintype.card_prod, Nat.cast_mul]
  -- Reusable helper: averaging `estErrorProb` over `gv : Gen` is `≤ condErrGivenPrefix`.
  have havg_err : ∀ {X Y Z : Type u} [Fintype X] [Fintype Y] [Fintype Z]
      (projX : Res → X) (projM : Msg4 Fq m → Y) (projY : Y → X)
      (hproj : ∀ r gv, projY (projM (msgEquiv.symm (r, gv))) = projX r)
      (obsG : Gen → Res → (Fin n2 → Finset (Fin 4)) → Z)
      (decG' : Gen → Z → X)
      (obsM : Msg4 Fq m → (Fin n2 → Finset (Fin 4)) → (Fin n → Option Fq))
      (decM : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → Y)
      (hmatch : ∀ r gv E2, decG' gv (obsG gv r E2) = projY (decM (obsM (msgEquiv.symm (r, gv)) E2) (concatE hn1 h E2))),
      (∑ gv : Gen, estErrorProb (Qres.map fun ω => (projX ω.1, obsG gv ω.1 ω.2)) (decG' gv)) /
        (Fintype.card Gen : ℝ) ≤
      estErrorProb (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n2)).map
        fun p => (projM p.1, (obsM p.1 p.2, concatE hn1 h p.2))) (fun o => decM o.1 o.2) := by
    intro X Y Z _ _ _ projX projM projY hproj obsG decG' obsM decM hmatch
    simp_rw [estErrorProb_map_eq]
    rw [div_le_iff₀ hcardG_pos]
    -- Rewrite RHS by reindexing `Msg4 Fq m` via `msgEquiv.symm`.
    have hRHS : (∑ p : Msg4 Fq m × (Fin n2 → Finset (Fin 4)),
        if decM (obsM p.1 p.2) (concatE hn1 h p.2) ≠ projM p.1 then
          ((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n2)).pmf p else 0) * (Fintype.card Gen : ℝ) =
        ∑ gv : Gen, ∑ ω : Res × (Fin n2 → Finset (Fin 4)),
          if decM (obsM (msgEquiv.symm (ω.1, gv)) ω.2) (concatE hn1 h ω.2) ≠ projM (msgEquiv.symm (ω.1, gv)) then
            Qres.pmf ω else 0 := by
      conv_lhs =>
        rw [Fintype.sum_prod_type]
        arg 1
        rw [← Equiv.sum_comp msgEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun gv _ => ?_
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun E2 _ => ?_
      split_ifs
      · unfold Qres ProbDist.prod ProbDist.uniform; dsimp only
        rw [hcardM_eq]
        field_simp [ne_of_gt hcardR_pos, ne_of_gt hcardG_pos]
      · ring
    rw [hRHS]
    refine Finset.sum_le_sum fun gv _ => Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h1
      rw [hmatch ω.1 gv ω.2, ← hproj ω.1 gv]
      exact congrArg projY (not_not.mp h2)
    · exact Qres.nonneg ω
    · exact le_rfl
  -- Verify `havg_err` for each of the 4 receivers!
  have havg0 : (∑ gv : Gen, e1G gv) / (Fintype.card Gen : ℝ) ≤ condErrGivenPrefix hn1 P code h 0 := by
    refine havg_err (fun r => r.1.1) (fun M => M.1) (fun M0 => (eq0 M0).1) (fun r gv => by
      dsimp only [msgEquiv]; simp)
      (fun gv r E2 => (obsSubset (fun t m' _ => encG gv t m') {0} (r, ()) E2, ((r.1.2, r.2), E2)))
      (fun gv p => dec1G gv p.1 p.2)
      (fun M E2 => twoPhaseObs code 0 M (concatE hn1 h E2)) code.dec0 ?_
    intro r gv E2
    dsimp only [dec1G]
    congr 2
    refine congrArg (fun o => code.dec0 o (concatE hn1 h E2)) ?_
    refine hobs_match 0 r gv E2 _ ?_
    intro t ht
    let idx : Fin (Mtot m) := ⟨prefixNonempty h t, prefixNonempty_lt_of_isPhase1Prefix hh t⟩
    have hidx_val : idx.1 = prefixNonempty h t := rfl
    have hrec_t : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = h t := firstRecVec_at_slot hh t ⟨0, ht⟩
    unfold pktVal; dsimp only [msgEquiv]
    split_ifs with h0
    · refine finPartition4Equiv_symm_eq_of_eq p0_1 p0_2 p0_3 h0_12 h0_13 h0_23 _ _ _ _ _ _ _ _ ?_ ?_ ?_
      · intro hp1; dsimp [p0_1, recOfPrefix, globalIdx] at hp1
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {1} := by
          convert hp1 using 2
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
      · intro hp2; dsimp [p0_2, recOfPrefix, globalIdx] at hp2
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {2} := by
          convert hp2 using 2
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
      · intro hp3; dsimp [p0_3, recOfPrefix, globalIdx] at hp3
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {3} := by
          convert hp3 using 2
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
    · rfl
    · rfl
    · rfl
  have havg1 : (∑ gv : Gen, e2G gv) / (Fintype.card Gen : ℝ) ≤ condErrGivenPrefix hn1 P code h 1 := by
    refine havg_err (fun r => r.1.2) (fun M => M.2.1) (fun M1 => (eq1 M1).1) (fun r gv => by
      dsimp only [msgEquiv]; simp)
      (fun gv r E2 => (obsSubset (fun t m' _ => encG gv t m') {1} (r, ()) E2, ((r.1.1.1.1, r.2), E2)))
      (fun gv p => dec2G gv p.1 p.2)
      (fun M E2 => twoPhaseObs code 1 M (concatE hn1 h E2)) code.dec1 ?_
    intro r gv E2
    dsimp only [dec2G]
    congr 2
    refine congrArg (fun o => code.dec1 o (concatE hn1 h E2)) ?_
    refine hobs_match 1 r gv E2 _ ?_
    intro t ht
    let idx : Fin (Mtot m) := ⟨prefixNonempty h t, prefixNonempty_lt_of_isPhase1Prefix hh t⟩
    have hidx_val : idx.1 = prefixNonempty h t := rfl
    have hrec_t : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = h t := firstRecVec_at_slot hh t ⟨1, ht⟩
    unfold pktVal; dsimp only [msgEquiv]
    split_ifs with h0 h1
    · refine finPartition4Equiv_symm_eq_of_eq p0_1 p0_2 p0_3 h0_12 h0_13 h0_23 _ _ _ _ _ _ _ _ (fun _ => rfl) ?_ ?_
      · intro hp2; dsimp [p0_2, recOfPrefix, globalIdx] at hp2
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {2} := by convert hp2 using 2
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
      · intro hp3; dsimp [p0_3, recOfPrefix, globalIdx] at hp3
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {3} := by convert hp3 using 2
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
    · refine finPartition4Equiv_symm_eq_of_eq p1_1 p1_2 p1_3 h1_12 h1_13 h1_23 _ _ _ _ _ _ _ _ ?_ ?_ ?_
      · intro hp1; dsimp [p1_1, recOfPrefix, globalIdx] at hp1
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {0} := by
          convert hp1 using 2; ext; dsimp [idx]; omega
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
      · intro hp2; dsimp only [p1_2] at hp2
        have hEq : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx =
            recOfPrefix h hh 1 ⟨idx.1 - m 0, by omega⟩ := by
          unfold recOfPrefix globalIdx; congr 1; ext; dsimp [idx]; omega
        rw [hrec_t] at hEq
        dsimp only [idx] at hEq
        rcases hp2 with h2 | h2 <;> (rw [← hEq] at h2; rw [h2] at ht; exact absurd ht (by decide))
      · intro hp3; dsimp only [p1_3] at hp3
        have hEq : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx =
            recOfPrefix h hh 1 ⟨idx.1 - m 0, by omega⟩ := by
          unfold recOfPrefix globalIdx; congr 1; ext; dsimp [idx]; omega
        rw [hrec_t] at hEq
        dsimp only [idx] at hEq
        rcases hp3 with h3 | h3 <;> (rw [← hEq] at h3; rw [h3] at ht; exact absurd ht (by decide))
    · rfl
    · rfl
  have havg2 : (∑ gv : Gen, e3G gv) / (Fintype.card Gen : ℝ) ≤ condErrGivenPrefix hn1 P code h 2 := by
    refine havg_err (fun r => r.2.1) (fun M => M.2.2.1) (fun M2 => (eq2 M2).1) (fun r gv => by
      dsimp only [msgEquiv]; simp)
      (fun gv r E2 => (obsSubset (fun t m' _ => encG gv t m') {2} (r, ()) E2, (((r.1.1.1.2, r.1.2.1.2), r.2.2), E2)))
      (fun gv p => dec3G gv p.1 p.2)
      (fun M E2 => twoPhaseObs code 2 M (concatE hn1 h E2)) code.dec2 ?_
    intro r gv E2
    dsimp only [dec3G]
    congr 2
    refine congrArg (fun o => code.dec2 o (concatE hn1 h E2)) ?_
    refine hobs_match 2 r gv E2 _ ?_
    intro t ht
    let idx : Fin (Mtot m) := ⟨prefixNonempty h t, prefixNonempty_lt_of_isPhase1Prefix hh t⟩
    have hidx_val : idx.1 = prefixNonempty h t := rfl
    have hrec_t : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = h t := firstRecVec_at_slot hh t ⟨2, ht⟩
    unfold pktVal; dsimp only [msgEquiv]
    split_ifs with h0 h1 h2
    · refine finPartition4Equiv_symm_eq_of_eq p0_1 p0_2 p0_3 h0_12 h0_13 h0_23 _ _ _ _ _ _ _ _ ?_ (fun _ => rfl) ?_
      · intro hp1; dsimp [p0_1, recOfPrefix, globalIdx] at hp1
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {1} := by convert hp1 using 2
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
      · intro hp3; dsimp [p0_3, recOfPrefix, globalIdx] at hp3
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {3} := by convert hp3 using 2
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
    · refine finPartition4Equiv_symm_eq_of_eq p1_1 p1_2 p1_3 h1_12 h1_13 h1_23 _ _ _ _ _ _ _ _ ?_ (fun _ => rfl) ?_
      · intro hp1; dsimp [p1_1, recOfPrefix, globalIdx] at hp1
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {0} := by
          convert hp1 using 2; ext; dsimp [idx]; omega
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
      · intro hp3; dsimp only [p1_3] at hp3
        have hEq : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx =
            recOfPrefix h hh 1 ⟨idx.1 - m 0, by omega⟩ := by
          unfold recOfPrefix globalIdx; congr 1; ext; dsimp [idx]; omega
        rw [hrec_t] at hEq
        dsimp only [idx] at hEq
        rcases hp3 with h3 | h3 <;> (rw [← hEq] at h3; rw [h3] at ht; exact absurd ht (by decide))
    · refine finPartition2Equiv_symm_eq_of_eq p2_1 _ _ _ _ ?_
      intro hp2; dsimp [p2_1] at hp2
      have hEq : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx =
          recOfPrefix h hh 2 ⟨idx.1 - (m 0 + m 1), by omega⟩ := by
        unfold recOfPrefix globalIdx; congr 1; ext; dsimp [idx]; omega
      rw [hrec_t] at hEq
      exact absurd (hEq ▸ ht) hp2
    · rfl
  have havg3 : (∑ gv : Gen, e4G gv) / (Fintype.card Gen : ℝ) ≤ condErrGivenPrefix hn1 P code h 3 := by
    refine havg_err (fun r => r.2.2) (fun M => M.2.2.2) (fun M3 => (eq3 M3).1) (fun r gv => by
      dsimp only [msgEquiv]; simp)
      (fun gv r E2 => (obsSubset (fun t m' _ => encG gv t m') {3} (r, ()) E2, (((r.1.1.2, r.1.2.2), r.2.1), E2)))
      (fun gv p => dec4G gv p.1 p.2)
      (fun M E2 => twoPhaseObs code 3 M (concatE hn1 h E2)) code.dec3 ?_
    intro r gv E2
    dsimp only [dec4G]
    congr 2
    refine congrArg (fun o => code.dec3 o (concatE hn1 h E2)) ?_
    refine hobs_match 3 r gv E2 _ ?_
    intro t ht
    let idx : Fin (Mtot m) := ⟨prefixNonempty h t, prefixNonempty_lt_of_isPhase1Prefix hh t⟩
    have hidx_val : idx.1 = prefixNonempty h t := rfl
    have hrec_t : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = h t := firstRecVec_at_slot hh t ⟨3, ht⟩
    unfold pktVal; dsimp only [msgEquiv]
    split_ifs with h0 h1 h2
    · refine finPartition4Equiv_symm_eq_of_eq p0_1 p0_2 p0_3 h0_12 h0_13 h0_23 _ _ _ _ _ _ _ _ ?_ ?_ (fun _ => rfl)
      · intro hp1; dsimp [p0_1, recOfPrefix, globalIdx] at hp1
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {1} := by convert hp1 using 2
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
      · intro hp2; dsimp [p0_2, recOfPrefix, globalIdx] at hp2
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {2} := by convert hp2 using 2
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
    · refine finPartition4Equiv_symm_eq_of_eq p1_1 p1_2 p1_3 h1_12 h1_13 h1_23 _ _ _ _ _ _ _ _ ?_ ?_ (fun _ => rfl)
      · intro hp1; dsimp [p1_1, recOfPrefix, globalIdx] at hp1
        have : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx = {0} := by
          convert hp1 using 2; ext; dsimp [idx]; omega
        rw [hrec_t] at this; rw [this] at ht; exact absurd ht (by decide)
      · intro hp2; dsimp only [p1_2] at hp2
        have hEq : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx =
            recOfPrefix h hh 1 ⟨idx.1 - m 0, by omega⟩ := by
          unfold recOfPrefix globalIdx; congr 1; ext; dsimp [idx]; omega
        rw [hrec_t] at hEq
        dsimp only [idx] at hEq
        rcases hp2 with h2 | h2 <;> (rw [← hEq] at h2; rw [h2] at ht; exact absurd ht (by decide))
    · rfl
    · refine finPartition2Equiv_symm_eq_of_eq p3_1 _ _ _ _ ?_
      intro hp3; dsimp [p3_1] at hp3
      have hEq : firstRecVec (Mtot m) h (le_of_eq hh.1.symm) idx =
          recOfPrefix h hh 3 ⟨idx.1 - (m 0 + m 1 + m 2), by have hidx_lt := idx.2; unfold Mtot at hidx_lt; omega⟩ := by
        unfold recOfPrefix globalIdx; congr 1; ext; dsimp [idx]; omega
      rw [hrec_t] at hEq
      exact absurd (hEq ▸ ht) hp3
  -- Finally, average `hgv gv` over `gv : Gen` and use monotonicity of `phase2FanoSlack` in `e0..e3`!
  have hsum_gv := Finset.sum_le_sum (s := (Finset.univ : Finset Gen)) fun gv _ => hgv gv
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_gv
  have hdiv := div_le_div_of_nonneg_right hsum_gv (le_of_lt hcardG_pos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt hcardG_pos), sub_div,
    mul_div_cancel_left₀ _ (ne_of_gt hcardG_pos)] at hdiv
  -- Show `(∑ gv, phase2FanoSlack ... (e1G gv) ...) / |Gen| ≤ phase2FanoSlack ... e0 e1 e2 e3`.
  have hslack_avg :
      (∑ gv : Gen, phase2FanoSlack P a12 a13 a14 b21 b23 b24 c3 c4 (e1G gv) (e2G gv) (e3G gv) (e4G gv)) /
        (Fintype.card Gen : ℝ) ≤
      phase2FanoSlack P a12 a13 a14 b21 b23 b24 c3 c4
        (condErrGivenPrefix hn1 P code h 0) (condErrGivenPrefix hn1 P code h 1)
        (condErrGivenPrefix hn1 P code h 2) (condErrGivenPrefix hn1 P code h 3) := by
    have hD : 0 < D4 P := D4_pos P (hp 2) (hp 3)
    have hp1 : 0 < pRec P {1} := hp 1
    have hp2 : 0 < pRec P {2} := hp 2
    have hp3 : 0 < pRec P {3} := hp 3
    have hp12 : 0 < pRec P {1, 2} := lt_of_lt_of_le hp2 (pRec_mono P (by decide))
    have hp13 : 0 < pRec P {1, 3} := lt_of_lt_of_le hp3 (pRec_mono P (by decide))
    unfold phase2FanoSlack
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, add_div, mul_div_assoc]
    have hle1 : (1 + (∑ gv : Gen, e1G gv) / (Fintype.card Gen : ℝ) * (a12 + a13 + a14 : ℝ)) ≤
        1 + condErrGivenPrefix hn1 P code h 0 * (a12 + a13 + a14 : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right havg0
        (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    have hle2 : (1 + (∑ gv : Gen, e2G gv) / (Fintype.card Gen : ℝ) * (b21 + b23 + b24 : ℝ)) ≤
        1 + condErrGivenPrefix hn1 P code h 1 * (b21 + b23 + b24 : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right havg1
        (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    have hle3 : (1 + (∑ gv : Gen, e3G gv) / (Fintype.card Gen : ℝ) * (c3 : ℝ)) ≤
        1 + condErrGivenPrefix hn1 P code h 2 * (c3 : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right havg2 (Nat.cast_nonneg _))
    have hle4 : (1 + (∑ gv : Gen, e4G gv) / (Fintype.card Gen : ℝ) * (c4 : ℝ)) ≤
        1 + condErrGivenPrefix hn1 P code h 3 * (c4 : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right havg3 (Nat.cast_nonneg _))
    have hc1 : 0 ≤ (1 / D4 P) * (1 + pRec P {1} / pRec P {1, 2} + pRec P {1} / pRec P {1, 3}) :=
      mul_nonneg (div_nonneg zero_le_one (le_of_lt hD))
        (add_nonneg (add_nonneg zero_le_one (div_nonneg (le_of_lt hp1) (le_of_lt hp12)))
          (div_nonneg (le_of_lt hp1) (le_of_lt hp13)))
    have hc2 : 0 ≤ 1 / D4 P := div_nonneg zero_le_one (le_of_lt hD)
    have hc3 : 0 ≤ pRec P {1, 2} / (D4 P * pRec P {2}) :=
      div_nonneg (le_of_lt hp12) (mul_nonneg (le_of_lt hD) (le_of_lt hp2))
    have hc4 : 0 ≤ pRec P {1, 3} / (D4 P * pRec P {3}) :=
      div_nonneg (le_of_lt hp13) (mul_nonneg (le_of_lt hD) (le_of_lt hp3))
    have h1' := mul_le_mul_of_nonneg_left hle1 hc1
    have h2' := mul_le_mul_of_nonneg_left hle2 hc2
    have h3' := mul_le_mul_of_nonneg_left hle3 hc3
    have h4' := mul_le_mul_of_nonneg_left hle4 hc4
    have hlhs :
        pRec P {1, 2} / (D4 P * pRec P {2}) *
            ((Fintype.card Gen : ℝ) * (1 / (Fintype.card Gen : ℝ)) + (∑ x : Gen, e3G x * (c3 : ℝ)) / (Fintype.card Gen : ℝ)) +
          pRec P {1, 3} / (D4 P * pRec P {3}) *
            ((Fintype.card Gen : ℝ) * (1 / (Fintype.card Gen : ℝ)) + (∑ x : Gen, e4G x * (c4 : ℝ)) / (Fintype.card Gen : ℝ)) +
        1 / D4 P *
          ((Fintype.card Gen : ℝ) * (1 / (Fintype.card Gen : ℝ)) + (∑ x : Gen, e2G x * (b21 + b23 + b24 : ℝ)) / (Fintype.card Gen : ℝ) +
            (1 + pRec P {1} / pRec P {1, 2} + pRec P {1} / pRec P {1, 3}) *
              ((Fintype.card Gen : ℝ) * (1 / (Fintype.card Gen : ℝ)) +
                (∑ x : Gen, e1G x * (a12 + a13 + a14 : ℝ)) / (Fintype.card Gen : ℝ))) =
        1 / D4 P * (1 + pRec P {1} / pRec P {1, 2} + pRec P {1} / pRec P {1, 3}) *
            (1 + (∑ gv : Gen, e1G gv) / (Fintype.card Gen : ℝ) * (a12 + a13 + a14 : ℝ)) +
          1 / D4 P * (1 + (∑ gv : Gen, e2G gv) / (Fintype.card Gen : ℝ) * (b21 + b23 + b24 : ℝ)) +
        pRec P {1, 2} / (D4 P * pRec P {2}) * (1 + (∑ gv : Gen, e3G gv) / (Fintype.card Gen : ℝ) * (c3 : ℝ)) +
        pRec P {1, 3} / (D4 P * pRec P {3}) * (1 + (∑ gv : Gen, e4G gv) / (Fintype.card Gen : ℝ) * (c4 : ℝ)) := by
      simp_rw [← Finset.sum_mul]
      field_simp [ne_of_gt hcardG_pos]; ring
    have hrhs :
        pRec P {1, 2} / (D4 P * pRec P {2}) * (1 + condErrGivenPrefix hn1 P code h 2 * (c3 : ℝ)) +
          pRec P {1, 3} / (D4 P * pRec P {3}) * (1 + condErrGivenPrefix hn1 P code h 3 * (c4 : ℝ)) +
        1 / D4 P *
          (1 + condErrGivenPrefix hn1 P code h 1 * (b21 + b23 + b24 : ℝ) +
            (1 + pRec P {1} / pRec P {1, 2} + pRec P {1} / pRec P {1, 3}) *
              (1 + condErrGivenPrefix hn1 P code h 0 * (a12 + a13 + a14 : ℝ))) =
        1 / D4 P * (1 + pRec P {1} / pRec P {1, 2} + pRec P {1} / pRec P {1, 3}) *
            (1 + condErrGivenPrefix hn1 P code h 0 * (a12 + a13 + a14 : ℝ)) +
          1 / D4 P * (1 + condErrGivenPrefix hn1 P code h 1 * (b21 + b23 + b24 : ℝ)) +
        pRec P {1, 2} / (D4 P * pRec P {2}) * (1 + condErrGivenPrefix hn1 P code h 2 * (c3 : ℝ)) +
        pRec P {1, 3} / (D4 P * pRec P {3}) * (1 + condErrGivenPrefix hn1 P code h 3 * (c4 : ℝ)) := by ring
    linarith only [hlhs, hrhs, h1', h2', h3', h4']
  change (n2 : ℝ) - (pRec P {1, 2} / (D4 P * pRec P {2})) * (c3 : ℝ) -
      (pRec P {1, 3} / (D4 P * pRec P {3})) * (c4 : ℝ) ≥
      (1 / D4 P) * ((b21 + b23 + b24 : ℝ) +
        max ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
             (pRec P {1} / pRec P {0, 1, 3}) * (a13 : ℝ) +
             (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ)) * (a14 : ℝ))
            ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
             (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ)) * (a13 : ℝ) +
             (pRec P {1} / pRec P {0, 1, 2}) * (a14 : ℝ))) -
      phase2FanoSlack P a12 a13 a14 b21 b23 b24 c3 c4
        (condErrGivenPrefix hn1 P code h 0) (condErrGivenPrefix hn1 P code h 1)
        (condErrGivenPrefix hn1 P code h 2) (condErrGivenPrefix hn1 P code h 3)
  linarith only [hdiv, hslack_avg]

end PrefixPhase2Reduction

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
