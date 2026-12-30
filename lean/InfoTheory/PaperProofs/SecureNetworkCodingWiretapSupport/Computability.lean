import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Model
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.CitedInputs
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.GridCover
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.InteriorShadow
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.PenalizedFormulaConverse
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.PenalizedFormulaAchievability
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidDAG
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidDAGExec
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidSandwich
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableDovetailComplete

/-!
# Theorem 3 (Unconditional Computability Equivalence) and Corollary 1 (Conditional Undecidability)

Formalizes Section V of the manuscript with fully computable (`Computable`) oracle interfaces
and computable uniform reductions:
- Loop deletion preserving almost-entropicity, total rank, and canonical `encodeMatroid` codes.
- **Theorem 3 (`thm:computability`)**: Explicit computable uniform reductions showing the
  equivalence of:
  1. `(WSNC-Approx)` Uniform computable rational approximation of `C_s^w(G, T, Z)`.
  2. `(WSNC-2Tap)` Uniform computable rational approximation of `C_s^w(G, T, Z)` on simple DAGs
     with two disjoint equal-size source-edge wiretap sets.
  3. `(HC)` Uniform computable Hausdorff approximation of the compact slices `K_m(b)`.
  4. `(KT-10.2)` Computable co-r.e. membership for almost-entropic finite matroids.
  Plus `Perfect-Approx ⇒ (1)-(4)`, using Matúš (2007, Thm. 4) (`MatusFreeExpansion`),
  Theorem 1, Theorem 2, Lemma 1, Lemma 3, and computable dovetailing (`kt102_dovetailCode`).
- **Corollary 1 (`cor:undecidable`)**: Conditional on `YashfeRank3Undecidability`, deciding
  `C_s(G) = 4` under promise `C_s(G) ≤ 4` on simple DAGs with two disjoint size-4 source taps
  is undecidable via canonical `encodeDAG` (and on finite families via `encodeFamily`) for both
  `C_s = C_s^w` and `C_s = C_s^p`.
-/

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Known InfoTheory.Bridge Finset BigOperators CitedInputs
open scoped Topology

/-! ## 1. Loop Deletion for Finite Matroids and Canonical `encodeMatroid` Agreement -/

/-- The non-loop elements of a finite matroid `M` on `Fin a`. -/
def FiniteMatroid.nonLoops {a : ℕ} (M : FiniteMatroid a) : Finset (Fin a) :=
  Finset.univ.filter (fun i => M.rank {i} ≠ 0)

/-- The canonical order-preserving embedding `Fin M.nonLoops.card ↪o Fin a` onto non-loops. -/
def FiniteMatroid.nonLoopEmb {a : ℕ} (M : FiniteMatroid a) : Fin M.nonLoops.card ↪o Fin a :=
  M.nonLoops.orderEmbOfFin rfl

lemma FiniteMatroid.nonLoopEmb_mem {a : ℕ} (M : FiniteMatroid a) (j : Fin M.nonLoops.card) :
    M.nonLoopEmb j ∈ M.nonLoops :=
  Finset.orderEmbOfFin_mem M.nonLoops rfl j

lemma FiniteMatroid.rank_eq_zero_of_not_nonLoop {a : ℕ} (M : FiniteMatroid a)
    {i : Fin a} (hi : i ∉ M.nonLoops) : M.rank {i} = 0 := by
  simp only [FiniteMatroid.nonLoops, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  exact hi

/-- Deleting all loops from a finite matroid `M` produces a loopless matroid on `Fin M.nonLoops.card`. -/
def FiniteMatroid.deleteLoops {a : ℕ} (M : FiniteMatroid a) : FiniteMatroid M.nonLoops.card where
  rank S := M.rank (S.image M.nonLoopEmb)
  rank_empty := by simp [M.rank_empty]
  rank_mono h := M.rank_mono (Finset.image_subset_image h)
  rank_submod S T := by
    have hu : (S ∪ T).image M.nonLoopEmb = S.image M.nonLoopEmb ∪ T.image M.nonLoopEmb :=
      Finset.image_union _ _
    have hi : (S ∩ T).image M.nonLoopEmb = S.image M.nonLoopEmb ∩ T.image M.nonLoopEmb :=
      Finset.image_inter _ _ M.nonLoopEmb.injective
    rw [hu, hi]
    exact M.rank_submod _ _
  rank_singleton_le j := by
    rw [Finset.image_singleton]
    exact M.rank_singleton_le _

lemma FiniteMatroid.deleteLoops_isLoopless {a : ℕ} (M : FiniteMatroid a) :
    M.deleteLoops.IsLoopless := by
  intro j
  simp only [FiniteMatroid.deleteLoops, Finset.image_singleton]
  have hmem := M.nonLoopEmb_mem j
  simp only [FiniteMatroid.nonLoops, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hle := M.rank_singleton_le (M.nonLoopEmb j)
  omega

lemma FiniteMatroid.rank_union_loop {a : ℕ} (M : FiniteMatroid a)
    (S : Finset (Fin a)) {i : Fin a} (hi : M.rank {i} = 0) :
    M.rank (insert i S) = M.rank S := by
  apply le_antisymm
  · have hsub := M.rank_submod S {i}
    have hu : S ∪ {i} = insert i S := by ext x; simp [or_comm]
    rw [hu, hi, add_zero] at hsub
    omega
  · exact M.rank_mono (Finset.subset_insert i S)

lemma FiniteMatroid.rank_inter_nonLoops {a : ℕ} (M : FiniteMatroid a) (S : Finset (Fin a)) :
    M.rank S = M.rank (S ∩ M.nonLoops) := by
  have hdiff : ∀ (L : Finset (Fin a)), (∀ i ∈ L, M.rank {i} = 0) →
      ∀ T : Finset (Fin a), M.rank (L ∪ T) = M.rank T := by
    intro L hL T
    induction L using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.insert_union, M.rank_union_loop _ (hL x (Finset.mem_insert_self x s))]
      exact ih (fun y hy => hL y (Finset.mem_insert_of_mem hy))
  have hsplit : S = (S \ M.nonLoops) ∪ (S ∩ M.nonLoops) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  conv_lhs => rw [hsplit]
  exact hdiff (S \ M.nonLoops) (fun x hx => M.rank_eq_zero_of_not_nonLoop (Finset.mem_sdiff.mp hx).2) _

lemma FiniteMatroid.image_nonLoopEmb_univ {a : ℕ} (M : FiniteMatroid a) :
    (Finset.univ : Finset (Fin M.nonLoops.card)).image M.nonLoopEmb = M.nonLoops := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact M.nonLoopEmb_mem j
  · intro hx
    have hrange := Finset.range_orderEmbOfFin M.nonLoops (rfl : M.nonLoops.card = M.nonLoops.card)
    have hx' : x ∈ Set.range (M.nonLoops.orderEmbOfFin rfl) := by rw [hrange]; exact hx
    exact hx'

lemma FiniteMatroid.deleteLoops_totalRank {a : ℕ} (M : FiniteMatroid a) :
    M.deleteLoops.totalRank = M.totalRank := by
  unfold FiniteMatroid.totalRank FiniteMatroid.deleteLoops
  dsimp only
  rw [M.image_nonLoopEmb_univ, M.rank_inter_nonLoops Finset.univ, Finset.univ_inter]

/-- Deleting loops preserves almost-entropicity. -/
theorem FiniteMatroid.deleteLoops_almostEntropic_iff {a : ℕ} (M : FiniteMatroid a) :
    M.deleteLoops.IsAlmostEntropic ↔ M.IsAlmostEntropic := by
  constructor
  · intro hM' ε hε
    obtain ⟨h', hh', hdist⟩ := hM' ε hε
    obtain ⟨k, P, hP⟩ := hh'
    let preImg : Fin a → Option (Fin M.nonLoops.card) := fun i =>
      if hi : i ∈ M.nonLoops then
        some (Classical.choose (show ∃ j, M.nonLoopEmb j = i from by
          have := M.image_nonLoopEmb_univ
          have hi' : i ∈ (Finset.univ : Finset (Fin M.nonLoops.card)).image M.nonLoopEmb := by
            rw [this]; exact hi
          rcases Finset.mem_image.mp hi' with ⟨j, _, hj⟩
          exact ⟨j, hj⟩))
      else none
    have hpreImg_some : ∀ j : Fin M.nonLoops.card, preImg (M.nonLoopEmb j) = some j := by
      intro j
      have hmem := M.nonLoopEmb_mem j
      simp only [preImg, hmem, ↓reduceDIte]
      congr 1
      exact M.nonLoopEmb.injective (Classical.choose_spec (show ∃ j', M.nonLoopEmb j' = M.nonLoopEmb j from ⟨j, rfl⟩))
    have hpreImg_none : ∀ i : Fin a, i ∉ M.nonLoops → preImg i = none := by
      intro i hi; simp [preImg, hi]
    by_cases hk0 : k = 0
    · subst hk0
      have hcard0 : M.nonLoops.card = 0 := by
        by_contra hne
        have hpos : 0 < M.nonLoops.card := Nat.pos_of_ne_zero hne
        have hEmpty : IsEmpty (Fin M.nonLoops.card → Fin 0) :=
          ⟨fun f => Fin.elim0 (f ⟨0, hpos⟩)⟩
        have hsum := P.sum_one
        rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
        norm_num at hsum
      refine ⟨fun _ => 0, zero_isEntropic a, fun S => ?_⟩
      have hrank0 : M.rankReal S = 0 := by
        unfold FiniteMatroid.rankReal
        rw [M.rank_inter_nonLoops S]
        have hempty : M.nonLoops = ∅ := Finset.card_eq_zero.mp hcard0
        rw [hempty, Finset.inter_empty, M.rank_empty]; simp
      rw [hrank0, sub_self, abs_zero]; exact hε
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let lift : (Fin M.nonLoops.card → Fin k) → (Fin a → Fin k) := fun x i =>
        match preImg i with
        | some j => x j
        | none => ⟨0, hkpos⟩
      let Q : ProbDist (Fin a → Fin k) := P.map lift
      refine ⟨subsetEntropyVec Q, ⟨k, Q, fun _ => rfl⟩, fun S => ?_⟩
      let T : Finset (Fin M.nonLoops.card) := Finset.univ.filter (fun j => M.nonLoopEmb j ∈ S)
      have hTim : T.image M.nonLoopEmb = S ∩ M.nonLoops := by
        ext i
        simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hj, M.nonLoopEmb_mem j⟩
        · rintro ⟨hiS, hiNL⟩
          have hi' : i ∈ (Finset.univ : Finset (Fin M.nonLoops.card)).image M.nonLoopEmb := by
            rw [M.image_nonLoopEmb_univ]; exact hiNL
          rcases Finset.mem_image.mp hi' with ⟨j, _, rfl⟩
          exact ⟨j, hiS, rfl⟩
      have hQ_eq : subsetEntropyVec Q S = h' T := by
        rw [hP T]
        unfold subsetEntropyVec
        let fST : ({ j : Fin M.nonLoops.card // j ∈ T } → Fin k) → ({ i : Fin a // i ∈ S } → Fin k) :=
          fun u ⟨i, hi⟩ =>
            match h : preImg i with
            | some j => u ⟨j, by
                have hmem : i ∈ M.nonLoops := by
                  by_contra hnot; rw [hpreImg_none i hnot] at h; cases h
                simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
                have hj : M.nonLoopEmb j = i := by
                  simp only [preImg, hmem, ↓reduceDIte] at h
                  have hjeq := Option.some.inj h
                  rw [← hjeq]
                  exact Classical.choose_spec (show ∃ j', M.nonLoopEmb j' = i from by
                    have hi' : i ∈ (Finset.univ : Finset (Fin M.nonLoops.card)).image M.nonLoopEmb := by
                      rw [M.image_nonLoopEmb_univ]; exact hmem
                    rcases Finset.mem_image.mp hi' with ⟨j', _, hj'⟩; exact ⟨j', hj'⟩)
                rwa [hj]⟩
            | none => ⟨0, hkpos⟩
        have hfST_inj : Function.Injective fST := by
          intro u₁ u₂ hEq
          funext ⟨j, hj⟩
          have hjS : M.nonLoopEmb j ∈ S := (Finset.mem_filter.mp hj).2
          have hval := congr_fun hEq ⟨M.nonLoopEmb j, hjS⟩
          simp only [fST] at hval
          have hsome := hpreImg_some j
          split at hval
          · rename_i j₁ heq
            rw [hsome] at heq
            have hj1 : j = j₁ := Option.some.inj heq
            subst hj1; exact hval
          · rename_i heq; rw [hsome] at heq; cases heq
        have hcomp : Q.map (fun y (i : S) => y i.1) = (P.map (fun x (j : T) => x j.1)).map fST := by
          have hmap_comp : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
              [DecidableEq β] [DecidableEq γ] (R : ProbDist α) (g : α → β) (f : β → γ),
              (R.map g).map f = R.map (f ∘ g) := by
            intro α β γ _ _ _ _ _ R g f
            apply probDist_ext; intro z; simp only [ProbDist.map, Function.comp_def]
            trans (∑ b : β, ∑ a : α, if f b = z ∧ g a = b then R.pmf a else 0)
            · refine Finset.sum_congr rfl fun b _ => by
                by_cases hb : f b = z
                · simp only [hb, true_and, ↓reduceIte]
                  refine Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
                · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single (g a)]
              · simp only [and_true]; split_ifs <;> rfl
              · intro b _ hb; rw [if_neg (fun h => hb h.2.symm)]
              · intro h; exact absurd (Finset.mem_univ _) h
          have hlift_eq : ∀ x : Fin M.nonLoops.card → Fin k,
              (fun i : S => lift x i.1) = fST (fun j : T => x j.1) := by
            intro x; funext ⟨i, hi⟩
            simp only [lift, fST]
            cases h : preImg i <;> rfl
          dsimp only [Q]
          exact (hmap_comp P lift (fun (y : Fin a → Fin k) (i : S) => y i.1)).trans
            ((congr_arg (fun g => P.map g) (funext hlift_eq)).trans
              (hmap_comp P (fun (x : Fin M.nonLoops.card → Fin k) (j : T) => x j.1) fST).symm)
        rw [hcomp, shannonEntropy_map_injective _ hfST_inj]
      rw [hQ_eq]
      have hrank_eq : M.rankReal S = M.deleteLoops.rankReal T := by
        unfold FiniteMatroid.rankReal FiniteMatroid.deleteLoops
        dsimp only
        rw [hTim, M.rank_inter_nonLoops S]
      rw [hrank_eq]
      exact hdist T
  · intro hM
    exact almostEntropic_comp_inj (h := M.rankReal) hM M.nonLoopEmb M.nonLoopEmb.injective

/-- Exact encoding agreement for computable loop deletion:
`deleteLoopsCode (encodeMatroid ⟨a, M⟩) = encodeMatroid ⟨M.nonLoops.card, M.deleteLoops⟩`. -/
theorem deleteLoopsCode_encodeMatroid {a : ℕ} (M : FiniteMatroid a) :
    deleteLoopsCode (encodeMatroid ⟨a, M⟩) = encodeMatroid ⟨M.nonLoops.card, M.deleteLoops⟩ := by
  unfold deleteLoopsCode encodeMatroid
  rw [Encodable.encodek]
  apply congrArg Encodable.encode
  unfold deleteLoopsRaw
  set nonLoopsRaw := (List.range a).filter (fun i => !(decide ((matroidRankList M).getD (2 ^ i) 0 = 0)))
  have hmem_raw : ∀ i : ℕ, i ∈ nonLoopsRaw ↔ ∃ hi : i < a, (⟨i, hi⟩ : Fin a) ∈ M.nonLoops := by
    intro i
    simp only [nonLoopsRaw, List.mem_filter, List.mem_range, Bool.not_eq_true',
      decide_eq_false_iff_not, FiniteMatroid.nonLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hne⟩
      refine ⟨hi, ?_⟩
      have hlt : 2 ^ i < 2 ^ a := Nat.pow_lt_pow_right (by omega) hi
      rw [matroidRankList_getD M hlt] at hne
      have hsing : bitmaskToFinset a (2 ^ i) = {⟨i, hi⟩} := by
        have h1 : finsetToBitmask ({⟨i, hi⟩} : Finset (Fin a)) = 2 ^ i := by simp [finsetToBitmask]
        rw [← h1, bitmaskToFinset_finsetToBitmask]
      rwa [hsing] at hne
    · rintro ⟨hi, hne⟩
      refine ⟨hi, ?_⟩
      have hlt : 2 ^ i < 2 ^ a := Nat.pow_lt_pow_right (by omega) hi
      rw [matroidRankList_getD M hlt]
      have hsing : bitmaskToFinset a (2 ^ i) = {⟨i, hi⟩} := by
        have h1 : finsetToBitmask ({⟨i, hi⟩} : Finset (Fin a)) = 2 ^ i := by simp [finsetToBitmask]
        rw [← h1, bitmaskToFinset_finsetToBitmask]
      rwa [hsing]
  have hnd : nonLoopsRaw.Nodup := List.nodup_range.filter _
  have hlen : nonLoopsRaw.length = M.nonLoops.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun i hi => ⟨i, ((hmem_raw i).mp (List.mem_toFinset.mp hi)).1⟩) ?_ ?_ ?_
    · intro i hi; exact ((hmem_raw i).mp (List.mem_toFinset.mp hi)).2
    · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
    · intro x hx
      exact ⟨x.1, List.mem_toFinset.mpr ((hmem_raw x.1).mpr ⟨x.2, hx⟩), rfl⟩
  have hget : ∀ j : Fin M.nonLoops.card, nonLoopsRaw.getD j.1 0 = (M.nonLoopEmb j).1 := by
    -- Build the strict order embedding Fin M.nonLoops.card ↪o Fin a from nonLoopsRaw
    have hsort : nonLoopsRaw.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    let emb : Fin M.nonLoops.card ↪o Fin a :=
      OrderEmbedding.ofStrictMono
        (fun j => ⟨nonLoopsRaw[j.1]'(hlen.symm ▸ j.2), ((hmem_raw _).mp (List.getElem_mem _)).1⟩)
        (fun j₁ j₂ hj => List.pairwise_iff_getElem.mp hsort j₁.1 j₂.1 (hlen.symm ▸ j₁.2) (hlen.symm ▸ j₂.2) hj)
    have hrange : Set.range emb = (M.nonLoops : Set (Fin a)) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨j, rfl⟩
        exact ((hmem_raw _).mp (List.getElem_mem _)).2
      · intro hx
        have hxmem : x.1 ∈ nonLoopsRaw := (hmem_raw x.1).mpr ⟨x.2, hx⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hxmem
        refine ⟨⟨idx, hlen ▸ hidx_lt⟩, Fin.ext hidx_eq⟩
    have hemb_eq : ⇑emb = ⇑M.nonLoopEmb :=
      Finset.orderEmbOfFin_unique rfl (fun j => by
        have : emb j ∈ Set.range emb := ⟨j, rfl⟩
        rwa [hrange] at this) emb.strictMono
    intro j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ j.2)]
    exact congrArg (fun f : Fin M.nonLoops.card → Fin a => (f j).1) hemb_eq
  dsimp only
  refine Prod.ext hlen ?_
  rw [hlen]
  change (List.range (2 ^ M.nonLoops.card)).map (fun m' => (matroidRankList M).getD (liftMaskRaw nonLoopsRaw m') 0) =
    (List.range (2 ^ M.nonLoops.card)).map (fun mask => M.deleteLoops.rank (bitmaskToFinset M.nonLoops.card mask))
  refine List.map_congr_left fun m' hm' => ?_
  have hm'_lt : m' < 2 ^ M.nonLoops.card := List.mem_range.mp hm'
  -- Show liftMaskRaw nonLoopsRaw m' = finsetToBitmask ((bitmaskToFinset M.nonLoops.card m').image M.nonLoopEmb)
  have hlift : liftMaskRaw nonLoopsRaw m' =
      finsetToBitmask ((bitmaskToFinset M.nonLoops.card m').image M.nonLoopEmb) := by
    unfold liftMaskRaw finsetToBitmask
    have hfold : ∀ (L : List ℕ) (init : ℕ),
        L.foldl (fun acc j => if testBitNat m' j then acc + 2 ^ (nonLoopsRaw.getD j 0) else acc) init =
          init + ((L.filter (fun j => testBitNat m' j)).map (fun j => 2 ^ (nonLoopsRaw.getD j 0))).sum := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons hd tl ih =>
        intro init
        simp only [List.foldl_cons, List.filter_cons]
        cases htb : testBitNat m' hd
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
        · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih, add_assoc]
    rw [hlen, hfold, zero_add]
    have hnd_f : ((List.range M.nonLoops.card).filter (fun j => testBitNat m' j)).Nodup :=
      List.nodup_range.filter _
    rw [← List.sum_toFinset _ hnd_f]
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => M.nonLoopEmb.injective h)]
    refine Finset.sum_bij (fun j hj => ⟨j, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1⟩)
      ?_ ?_ ?_ ?_
    · intro j hj
      have hm := List.mem_filter.mp (List.mem_toFinset.mp hj)
      simp only [bitmaskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [testBitNat_eq] using hm.2
    · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
    · intro j hj
      simp only [bitmaskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr j.2, by simpa [testBitNat_eq] using hj⟩), rfl⟩
    · intro j hj
      have hlt : j < M.nonLoops.card := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
      rw [hget ⟨j, hlt⟩]
  rw [hlift, matroidRankList_getD M (finsetToBitmask_lt _), bitmaskToFinset_finsetToBitmask]
  rfl

/-- Exact encoding agreement for the full computable map `matroidToDAGCode`:
`matroidToDAGCode (encodeMatroid ⟨a, M⟩) = encodeDAG (matroidDAGExec M.deleteLoops)`. -/
theorem matroidToDAGCode_encodeMatroid {a : ℕ} (M : FiniteMatroid a) :
    matroidToDAGCode (encodeMatroid ⟨a, M⟩) = encodeDAG (matroidDAGExec M.deleteLoops) := by
  unfold matroidToDAGCode
  rw [deleteLoopsCode_encodeMatroid, encodeDAG_matroidDAGExec]

/-! ## 2. Computable Oracle and Semidecider Interfaces for Theorem 3 -/

/-- Property of having two disjoint equal-size source-edge wiretap sets. -/
def WiretapDAG.HasTwoEqualDisjointSourceTaps (G : WiretapDAG) : Prop :=
  ∃ Z₁ Z₂ : Finset (Fin G.numE),
    G.wiretaps = {Z₁, Z₂} ∧
    Z₁ ⊆ G.outEdges G.source ∧
    Z₂ ⊆ G.outEdges G.source ∧
    Disjoint Z₁ Z₂ ∧
    Z₁.card = Z₂.card

lemma WiretapDAG.Iso.hasTwoEqualDisjointSourceTaps_iff {G₁ G₂ : WiretapDAG}
    (iso : WiretapDAG.Iso G₁ G₂) :
    G₁.HasTwoEqualDisjointSourceTaps ↔ G₂.HasTwoEqualDisjointSourceTaps := by
  have hdir : ∀ {A B : WiretapDAG} (i : WiretapDAG.Iso A B),
      A.HasTwoEqualDisjointSourceTaps → B.HasTwoEqualDisjointSourceTaps := by
    intro A B i ⟨Z₁, Z₂, hwt, hsub1, hsub2, hdisj, hcard⟩
    refine ⟨Z₁.map i.eEquiv.toEmbedding, Z₂.map i.eEquiv.toEmbedding, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← i.map_wiretaps, hwt, Finset.image_insert, Finset.image_singleton]
    · intro e he
      rcases Finset.mem_map.mp he with ⟨e₁, he₁, rfl⟩
      have hsrc : A.tail e₁ = A.source := (Finset.mem_filter.mp (hsub1 he₁)).2
      simp only [WiretapDAG.outEdges, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      rw [← i.map_tail, hsrc, i.map_source]
    · intro e he
      rcases Finset.mem_map.mp he with ⟨e₁, he₁, rfl⟩
      have hsrc : A.tail e₁ = A.source := (Finset.mem_filter.mp (hsub2 he₁)).2
      simp only [WiretapDAG.outEdges, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      rw [← i.map_tail, hsrc, i.map_source]
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_map.mp he1 with ⟨e₁, h1, rfl⟩
      rcases Finset.mem_map.mp he2 with ⟨e₂, h2, heq⟩
      have : e₁ = e₂ := i.eEquiv.injective heq.symm
      subst this; exact Finset.disjoint_left.mp hdisj h1 h2
    · rw [Finset.card_map, Finset.card_map, hcard]
  exact ⟨hdir iso, hdir iso.symm⟩

/-- Uniform computable rational approximation oracle for `C_s^w(G)` on all unit-capacity wiretap DAGs. -/
structure WSNCApproxOracle where
  code : ℕ → QRep → QRep
  code_computable : Computable₂ code
  sound : ∀ (G : WiretapDAG) (εQ : QRep), 0 < ratOfQRep εQ →
    |(ratOfQRep (code (encodeDAG G) εQ) : ℝ) - weakSecrecyCap G| < (ratOfQRep εQ : ℝ)

/-- Uniform computable rational approximation oracle for `C_s^w(G)` restricted to simple DAGs with
two disjoint equal-size source-edge wiretap sets. -/
structure WSNC2TapOracle where
  code : ℕ → QRep → QRep
  code_computable : Computable₂ code
  sound : ∀ (G : WiretapDAG), G.IsSimple → G.HasTwoEqualDisjointSourceTaps →
    ∀ (εQ : QRep), 0 < ratOfQRep εQ →
      |(ratOfQRep (code (encodeDAG G) εQ) : ℝ) - weakSecrecyCap G| < (ratOfQRep εQ : ℝ)

/-- Uniform computable rational approximation oracle for `C_s^p(G)` restricted to simple DAGs with
two disjoint equal-size source-edge wiretap sets. -/
structure Perfect2TapOracle where
  code : ℕ → QRep → QRep
  code_computable : Computable₂ code
  sound : ∀ (G : WiretapDAG), G.IsSimple → G.HasTwoEqualDisjointSourceTaps →
    ∀ (εQ : QRep), 0 < ratOfQRep εQ →
      |(ratOfQRep (code (encodeDAG G) εQ) : ℝ) - perfectSecrecyCap G| < (ratOfQRep εQ : ℝ)

/-- Uniform computable Hausdorff approximation oracle for the compact slices `K_m(b)`. -/
structure HausdorffKmOracle where
  code : ℕ × QRep × QRep → List (List QRep)
  code_computable : Computable code
  nonempty : ∀ (m : ℕ), 1 ≤ m → ∀ (bQ εQ : QRep), 0 < ratOfQRep bQ → 0 < ratOfQRep εQ →
    code (m, bQ, εQ) ≠ []
  sound : ∀ (m : ℕ), 1 ≤ m → ∀ (bQ εQ : QRep), 0 < ratOfQRep bQ → 0 < ratOfQRep εQ →
    hausdorffDist (↑(((code (m, bQ, εQ)).map (decodeRatVec m)).toFinset.image (fun q A => (q A : ℝ))))
      (KmSlice m (ratOfQRep bQ : ℝ)) < (ratOfQRep εQ : ℝ)

/-- Computable step-indexed co-r.e. semidecider for almost-entropic finite matroids `(KT-10.2)`. -/
structure MatroidCoRESemidecider where
  code : ℕ → ℕ → Bool
  code_computable : Computable₂ code
  iff_not_almostEntropic : ∀ (a : ℕ) (M : FiniteMatroid a),
    (∃ j : ℕ, code (encodeMatroid ⟨a, M⟩) j = true) ↔ ¬ M.IsAlmostEntropic

/-! ## 3. Direction (1) ⇒ (2): Immediate Restriction -/

/-- Computable reduction `(WSNC-Approx) ⇒ (WSNC-2Tap)`. -/
def wsncApprox_to_2Tap (O : WSNCApproxOracle) : WSNC2TapOracle where
  code := O.code
  code_computable := O.code_computable
  sound G _ _ εQ hε := O.sound G εQ hε

/-! ## 4. Directions (2) ⇒ (4) and Perfect-Approx ⇒ (4) -/

/-- Helper: `matroidDAG M` satisfies `HasTwoEqualDisjointSourceTaps`. -/
lemma matroidDAG_hasTwoEqualDisjointSourceTaps {a : ℕ} (M : FiniteMatroid a) :
    (matroidDAG M).HasTwoEqualDisjointSourceTaps := by
  have h := matroidDAG_two_source_taps M
  exact ⟨matroidTap M false, matroidTap M true, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1.trans h.2.2.2.2.2.symm⟩

/-- Shared computable reduction code turning any two-tap capacity approximation oracle
`evalCode : ℕ → QRep → QRep` into a `(KT-10.2)` co-r.e. semidecider on `encodeMatroid`. -/
def twoTapToKT102Code (evalCode : ℕ → QRep → QRep) (mCode j : ℕ) : Bool :=
  let dlCode := deleteLoopsCode mCode
  Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := ℕ × List ℕ) dlCode) false fun p =>
    if p.1 = 0 then false
    else
      let r := p.2.getD (2 ^ p.1 - 1) 0
      let L : QRep := qrepOfNat (r + 1)
      let eps : QRep := (1, 0, 2 ^ (j + 1))
      qrepLt (evalCode (matroidToDAGRawCode dlCode) eps) (qrepSub L eps)

lemma computable_twoTapToKT102Code {evalCode : ℕ → QRep → QRep} (heval : Computable₂ evalCode) :
    Computable₂ (twoTapToKT102Code evalCode) := by
  unfold twoTapToKT102Code
  have hdl : Computable (fun q : ℕ × ℕ => deleteLoopsCode q.1) :=
    computable_deleteLoopsCode.comp Computable.fst
  have hdec : Computable (fun q : ℕ × ℕ => Encodable.decode (α := ℕ × List ℕ) (deleteLoopsCode q.1)) :=
    Computable.decode.comp hdl
  have hgetD0 : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := (Primrec.list_getD 0).to_comp
  have hzero : Computable (fun s : (ℕ × ℕ) × (ℕ × List ℕ) => decide (s.2.1 = 0)) :=
    computable_nat_eq.comp (Computable.fst.comp Computable.snd) (Computable.const 0)
  have hL : Computable (fun s : (ℕ × ℕ) × (ℕ × List ℕ) => qrepOfNat (s.2.2.getD (2 ^ s.2.1 - 1) 0 + 1)) :=
    Computable.pair
      (Primrec.succ.to_comp.comp
        (hgetD0.comp (Computable.snd.comp Computable.snd)
          (Primrec.nat_sub.to_comp.comp (computable_nat_pow2.comp (Computable.fst.comp Computable.snd))
            (Computable.const 1))))
      (Computable.pair (Computable.const 0) (Computable.const 1))
  have heps : Computable (fun s : (ℕ × ℕ) × (ℕ × List ℕ) => ((1, 0, 2 ^ (s.1.2 + 1)) : QRep)) :=
    Computable.pair (Computable.const 1)
      (Computable.pair (Computable.const 0)
        (computable_nat_pow2.comp (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst))))
  have hcmp : Computable (fun s : (ℕ × ℕ) × (ℕ × List ℕ) =>
      qrepLt (evalCode (matroidToDAGRawCode (deleteLoopsCode s.1.1)) (1, 0, 2 ^ (s.1.2 + 1)))
        (qrepSub (qrepOfNat (s.2.2.getD (2 ^ s.2.1 - 1) 0 + 1)) (1, 0, 2 ^ (s.1.2 + 1)))) :=
    computable_qrepLt.comp
      (heval.comp (computable_matroidToDAGRawCode.comp (hdl.comp Computable.fst)) heps)
      (computable_qrepSub.comp hL heps)
  have hsome : Computable (fun s : (ℕ × ℕ) × (ℕ × List ℕ) =>
      if s.2.1 = 0 then false
      else qrepLt (evalCode (matroidToDAGRawCode (deleteLoopsCode s.1.1)) (1, 0, 2 ^ (s.1.2 + 1)))
        (qrepSub (qrepOfNat (s.2.2.getD (2 ^ s.2.1 - 1) 0 + 1)) (1, 0, 2 ^ (s.1.2 + 1)))) :=
    (Computable.cond hzero (Computable.const false) hcmp).of_eq fun s => by
      by_cases h : s.2.1 = 0 <;> simp [h]
  exact Computable.option_casesOn hdec (Computable.const false) hsome.to₂

/-- Computable reduction `(WSNC-2Tap) ⇒ (KT-10.2)` via Theorem 2 and `matroidDAGExec`. -/
def wsnc2Tap_to_kt102 (O : WSNC2TapOracle) : MatroidCoRESemidecider where
  code := twoTapToKT102Code O.code
  code_computable := computable_twoTapToKT102Code O.code_computable
  iff_not_almostEntropic a M := by
    let M' := M.deleteLoops
    have hLoopless : M'.IsLoopless := M.deleteLoops_isLoopless
    rw [← M.deleteLoops_almostEntropic_iff]
    have hdl : deleteLoopsCode (encodeMatroid ⟨a, M⟩) = encodeMatroid ⟨M.nonLoops.card, M'⟩ :=
      deleteLoopsCode_encodeMatroid M
    have hstep_eq : ∀ j : ℕ, twoTapToKT102Code O.code (encodeMatroid ⟨a, M⟩) j =
        if M.nonLoops.card = 0 then false
        else qrepLt (O.code (encodeDAG (matroidDAGExec M')) (1, 0, 2 ^ (j + 1)))
          (qrepSub (qrepOfNat (M'.totalRank + 1)) (1, 0, 2 ^ (j + 1))) := fun j => by
      unfold twoTapToKT102Code
      rw [hdl]
      dsimp only
      have hraw : matroidToDAGRawCode (encodeMatroid ⟨M.nonLoops.card, M'⟩) = encodeDAG (matroidDAGExec M') :=
        (encodeDAG_matroidDAGExec M').symm
      rw [hraw]
      unfold encodeMatroid
      rw [Encodable.encodek]
      dsimp only
      rw [matroidRankList_totalRank M']
    simp_rw [hstep_eq]
    by_cases h0 : M.nonLoops.card = 0
    · have hAE : M'.IsAlmostEntropic := by
        intro ε hε
        refine ⟨fun _ => 0, zero_isEntropic _, fun S => ?_⟩
        have hSe : S = ∅ := by ext i; exact Fin.elim0 (h0 ▸ i)
        subst hSe; simp [FiniteMatroid.rankReal, M'.rank_empty, hε]
      simp only [h0, ↓reduceIte, Bool.false_eq_true, exists_const, false_iff, not_not]
      exact hAE
    · have ha'_pos : 0 < M.nonLoops.card := Nat.pos_of_ne_zero h0
      have hr_pos : 1 ≤ M'.totalRank := by
        have h1 : M'.rank {⟨0, ha'_pos⟩} = 1 := hLoopless ⟨0, ha'_pos⟩
        have hle : M'.rank {⟨0, ha'_pos⟩} ≤ M'.totalRank := M'.rank_mono (Finset.subset_univ _)
        omega
      have hiso := matroidDAGExec_iso M'
      have hSimple : (matroidDAGExec M').IsSimple := hiso.isSimple_iff.mpr (matroidDAG_isSimple M')
      have h2Tap : (matroidDAGExec M').HasTwoEqualDisjointSourceTaps :=
        hiso.hasTwoEqualDisjointSourceTaps_iff.mpr (matroidDAG_hasTwoEqualDisjointSourceTaps M')
      have hcap_iso : weakSecrecyCap (matroidDAGExec M') = weakSecrecyCap (matroidDAG M') :=
        hiso.weakSecrecyCap_eq
      have hsand := theorem2_matroid_sandwich M' hLoopless hr_pos
      dsimp only at hsand
      have heps_val : ∀ j : ℕ, (ratOfQRep (1, 0, 2 ^ (j + 1)) : ℝ) = (1 : ℝ) / ((2 : ℝ) ^ (j + 1)) := fun j => by
        unfold ratOfQRep qrepDen
        rw [Nat.max_eq_right (Nat.one_le_two_pow)]; push_cast; ring
      have heps_pos : ∀ j : ℕ, 0 < ratOfQRep (1, 0, 2 ^ (j + 1)) := fun j => by
        have : (0 : ℝ) < (ratOfQRep (1, 0, 2 ^ (j + 1)) : ℝ) := by rw [heps_val j]; positivity
        exact_mod_cast this
      simp only [h0, ↓reduceIte, qrepLt_iff, ratOfQRep_sub, ratOfQRep_ofNat]
      constructor
      · rintro ⟨j, hj⟩ hAE
        have hcap : weakSecrecyCap (matroidDAGExec M') = (M'.totalRank : ℝ) + 1 :=
          hcap_iso.trans (hsand.2.1.mpr hAE)
        have hsound := O.sound (matroidDAGExec M') hSimple h2Tap (1, 0, 2 ^ (j + 1)) (heps_pos j)
        rw [hcap, heps_val j] at hsound
        have hjR : (ratOfQRep (O.code (encodeDAG (matroidDAGExec M')) (1, 0, 2 ^ (j + 1))) : ℝ) <
            ((M'.totalRank : ℝ) + 1) - (1 : ℝ) / ((2 : ℝ) ^ (j + 1)) := by
          have := (Rat.cast_lt (K := ℝ)).mpr hj
          push_cast at this; rw [heps_val j] at this; exact this
        linarith [(abs_lt.mp hsound).1]
      · intro hnotAE
        have hd_pos : 0 < M'.distToKm := by
          have hnn := M'.exists_nearest_in_Km.1
          rcases hnn.eq_or_lt with h0d | hpos
          · exfalso; exact hnotAE (M'.distToKm_eq_zero_iff.mp h0d.symm)
          · exact hpos
        have htarget : 0 < M'.distToKm / (28 * (M.nonLoops.card : ℝ)) := by positivity
        obtain ⟨j, hj⟩ : ∃ j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (j + 1) < M'.distToKm / (28 * (M.nonLoops.card : ℝ)) := by
          have hlim : Filter.Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1)) Filter.atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (Filter.tendsto_add_atTop_nat 1)
          obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds htarget)).exists
          exact ⟨j, by simpa [one_div, inv_pow] using hj⟩
        refine ⟨j, ?_⟩
        have hsound := O.sound (matroidDAGExec M') hSimple h2Tap (1, 0, 2 ^ (j + 1)) (heps_pos j)
        rw [hcap_iso, heps_val j] at hsound
        have hcap_le : weakSecrecyCap (matroidDAG M') ≤
            ((M'.totalRank : ℝ) + 1) - M'.distToKm / (14 * (M.nonLoops.card : ℝ)) := by
          linarith [hsand.1.1]
        have hq_lt : (ratOfQRep (O.code (encodeDAG (matroidDAGExec M')) (1, 0, 2 ^ (j + 1))) : ℝ) <
            ((M'.totalRank : ℝ) + 1) - (1 : ℝ) / ((2 : ℝ) ^ (j + 1)) := by
          have h28 : M'.distToKm / (14 * (M.nonLoops.card : ℝ)) =
              2 * (M'.distToKm / (28 * (M.nonLoops.card : ℝ))) := by ring
          linarith [(abs_lt.mp hsound).2, hcap_le, h28]
        exact (Rat.cast_lt (K := ℝ)).mp (by push_cast; rw [heps_val j]; exact hq_lt)

/-- Computable reduction `(Perfect-Approx on 2-tap simple DAGs) ⇒ (KT-10.2)` via Theorem 2. -/
def perfect2Tap_to_kt102 (O : Perfect2TapOracle) : MatroidCoRESemidecider where
  code := twoTapToKT102Code O.code
  code_computable := computable_twoTapToKT102Code O.code_computable
  iff_not_almostEntropic a M := by
    let M' := M.deleteLoops
    have hLoopless : M'.IsLoopless := M.deleteLoops_isLoopless
    rw [← M.deleteLoops_almostEntropic_iff]
    have hdl : deleteLoopsCode (encodeMatroid ⟨a, M⟩) = encodeMatroid ⟨M.nonLoops.card, M'⟩ :=
      deleteLoopsCode_encodeMatroid M
    have hstep_eq : ∀ j : ℕ, twoTapToKT102Code O.code (encodeMatroid ⟨a, M⟩) j =
        if M.nonLoops.card = 0 then false
        else qrepLt (O.code (encodeDAG (matroidDAGExec M')) (1, 0, 2 ^ (j + 1)))
          (qrepSub (qrepOfNat (M'.totalRank + 1)) (1, 0, 2 ^ (j + 1))) := fun j => by
      unfold twoTapToKT102Code
      rw [hdl]
      dsimp only
      have hraw : matroidToDAGRawCode (encodeMatroid ⟨M.nonLoops.card, M'⟩) = encodeDAG (matroidDAGExec M') :=
        (encodeDAG_matroidDAGExec M').symm
      rw [hraw]
      unfold encodeMatroid
      rw [Encodable.encodek]
      dsimp only
      rw [matroidRankList_totalRank M']
    simp_rw [hstep_eq]
    by_cases h0 : M.nonLoops.card = 0
    · have hAE : M'.IsAlmostEntropic := by
        intro ε hε
        refine ⟨fun _ => 0, zero_isEntropic _, fun S => ?_⟩
        have hSe : S = ∅ := by ext i; exact Fin.elim0 (h0 ▸ i)
        subst hSe; simp [FiniteMatroid.rankReal, M'.rank_empty, hε]
      simp only [h0, ↓reduceIte, Bool.false_eq_true, exists_const, false_iff, not_not]
      exact hAE
    · have ha'_pos : 0 < M.nonLoops.card := Nat.pos_of_ne_zero h0
      have hr_pos : 1 ≤ M'.totalRank := by
        have h1 : M'.rank {⟨0, ha'_pos⟩} = 1 := hLoopless ⟨0, ha'_pos⟩
        have hle : M'.rank {⟨0, ha'_pos⟩} ≤ M'.totalRank := M'.rank_mono (Finset.subset_univ _)
        omega
      have hiso := matroidDAGExec_iso M'
      have hSimple : (matroidDAGExec M').IsSimple := hiso.isSimple_iff.mpr (matroidDAG_isSimple M')
      have h2Tap : (matroidDAGExec M').HasTwoEqualDisjointSourceTaps :=
        hiso.hasTwoEqualDisjointSourceTaps_iff.mpr (matroidDAG_hasTwoEqualDisjointSourceTaps M')
      have hcap_iso : perfectSecrecyCap (matroidDAGExec M') = perfectSecrecyCap (matroidDAG M') :=
        hiso.perfectSecrecyCap_eq
      have hsand := theorem2_matroid_sandwich M' hLoopless hr_pos
      dsimp only at hsand
      have heps_val : ∀ j : ℕ, (ratOfQRep (1, 0, 2 ^ (j + 1)) : ℝ) = (1 : ℝ) / ((2 : ℝ) ^ (j + 1)) := fun j => by
        unfold ratOfQRep qrepDen
        rw [Nat.max_eq_right (Nat.one_le_two_pow)]; push_cast; ring
      have heps_pos : ∀ j : ℕ, 0 < ratOfQRep (1, 0, 2 ^ (j + 1)) := fun j => by
        have : (0 : ℝ) < (ratOfQRep (1, 0, 2 ^ (j + 1)) : ℝ) := by rw [heps_val j]; positivity
        exact_mod_cast this
      simp only [h0, ↓reduceIte, qrepLt_iff, ratOfQRep_sub, ratOfQRep_ofNat]
      constructor
      · rintro ⟨j, hj⟩ hAE
        have hcap : perfectSecrecyCap (matroidDAGExec M') = (M'.totalRank : ℝ) + 1 :=
          hcap_iso.trans (hsand.2.2.mpr hAE)
        have hsound := O.sound (matroidDAGExec M') hSimple h2Tap (1, 0, 2 ^ (j + 1)) (heps_pos j)
        rw [hcap, heps_val j] at hsound
        have hjR : (ratOfQRep (O.code (encodeDAG (matroidDAGExec M')) (1, 0, 2 ^ (j + 1))) : ℝ) <
            ((M'.totalRank : ℝ) + 1) - (1 : ℝ) / ((2 : ℝ) ^ (j + 1)) := by
          have := (Rat.cast_lt (K := ℝ)).mpr hj
          push_cast at this; rw [heps_val j] at this; exact this
        linarith [(abs_lt.mp hsound).1]
      · intro hnotAE
        have hd_pos : 0 < M'.distToKm := by
          have hnn := M'.exists_nearest_in_Km.1
          rcases hnn.eq_or_lt with h0d | hpos
          · exfalso; exact hnotAE (M'.distToKm_eq_zero_iff.mp h0d.symm)
          · exact hpos
        have htarget : 0 < M'.distToKm / (28 * (M.nonLoops.card : ℝ)) := by positivity
        obtain ⟨j, hj⟩ : ∃ j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (j + 1) < M'.distToKm / (28 * (M.nonLoops.card : ℝ)) := by
          have hlim : Filter.Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1)) Filter.atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (Filter.tendsto_add_atTop_nat 1)
          obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds htarget)).exists
          exact ⟨j, by simpa [one_div, inv_pow] using hj⟩
        refine ⟨j, ?_⟩
        have hsound := O.sound (matroidDAGExec M') hSimple h2Tap (1, 0, 2 ^ (j + 1)) (heps_pos j)
        rw [hcap_iso, heps_val j] at hsound
        have hcap_le : perfectSecrecyCap (matroidDAG M') ≤
            ((M'.totalRank : ℝ) + 1) - M'.distToKm / (14 * (M.nonLoops.card : ℝ)) := by
          linarith [hsand.1.1, hsand.1.2.1]
        have hq_lt : (ratOfQRep (O.code (encodeDAG (matroidDAGExec M')) (1, 0, 2 ^ (j + 1))) : ℝ) <
            ((M'.totalRank : ℝ) + 1) - (1 : ℝ) / ((2 : ℝ) ^ (j + 1)) := by
          have h28 : M'.distToKm / (14 * (M.nonLoops.card : ℝ)) =
              2 * (M'.distToKm / (28 * (M.nonLoops.card : ℝ))) := by ring
          linarith [(abs_lt.mp hsound).2, hcap_le, h28]
        exact (Rat.cast_lt (K := ℝ)).mp (by push_cast; rw [heps_val j]; exact hq_lt)

/-! ## 5. Direction (4) ⇒ (3): Computable Dovetailing Search Calling `O.code` & `gridCoverTestQRep` -/

/-- **Direction `(4) ⇒ (3)`**: Computable Hausdorff oracle built from `(KT-10.2)` and
`MatusFreeExpansion` via the computable dovetailing search `kt102_dovetailCode` calling
`ratNonMemCode O.code` and `gridCoverTestQRep` (`lemma3_grid_cover`). -/
noncomputable def kt102_to_hc (O : MatroidCoRESemidecider) (hMatus : MatusFreeExpansion) :
    HausdorffKmOracle where
  code := kt102_dovetailCode O.code O.iff_not_almostEntropic hMatus
  code_computable := computable_kt102_dovetailCode O.code_computable O.iff_not_almostEntropic hMatus
  nonempty m hm bQ εQ hb hε :=
    (kt102_dovetailCode_spec O.iff_not_almostEntropic hMatus m hm bQ εQ hb hε).1
  sound m hm bQ εQ hb hε :=
    (kt102_dovetailCode_spec O.iff_not_almostEntropic hMatus m hm bQ εQ hb hε).2.2

/-! ## 6. Direction (3) ⇒ (1): Computable Rational Evaluation of `Φ` on Hausdorff Net -/

/-- Exact rational evaluation of `penalizedPhi` on a rational vector `h : Finset (Fin (G.numE + 1)) → ℚ`. -/
def penalizedPhiQ (G : WiretapDAG) (h : Finset (Fin (G.numE + 1)) → ℚ) : ℚ :=
  let condQ : Finset (Fin (G.numE + 1)) → Finset (Fin (G.numE + 1)) → ℚ :=
    fun A B => h (A ∪ B) - h B
  let minTap : ℚ :=
    G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condQ {0} (edgeImg Z))
  let penD : ℚ :=
    (∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
        condQ {e.succ} (edgeImg (G.inEdges (G.tail e)))) +
      (∑ t ∈ G.sinks, condQ {0} (edgeImg (G.inEdges t)))
  let den : ℚ :=
    if hE : (Finset.univ : Finset (Fin G.numE)).Nonempty then
      max 1 (Finset.univ.sup' hE (fun e => h {e.succ}))
    else 1
  (minTap - penD) / den

lemma penalizedPhiQ_cast (G : WiretapDAG) (h : Finset (Fin (G.numE + 1)) → ℚ) :
    (penalizedPhiQ G h : ℝ) = penalizedPhi G (fun A => (h A : ℝ)) := by
  unfold penalizedPhiQ penalizedPhi penalizedNum penalizedDen penaltyD condSetFn
  push_cast
  have hinf : ((G.wiretaps.inf' G.wiretaps_nonempty (fun Z => h ({0} ∪ edgeImg Z) - h (edgeImg Z)) : ℚ) : ℝ) =
      G.wiretaps.inf' G.wiretaps_nonempty (fun Z => (h ({0} ∪ edgeImg Z) : ℝ) - (h (edgeImg Z) : ℝ)) := by
    have hmono : ∀ a b : ℚ, ((a ⊓ b : ℚ) : ℝ) = (a : ℝ) ⊓ (b : ℝ) := fun a b => Rat.cast_min a b
    exact (Finset.apply_inf'_eq_inf'_comp G.wiretaps_nonempty (f := fun Z => h ({0} ∪ edgeImg Z) - h (edgeImg Z))
      (g := fun q : ℚ => (q : ℝ)) hmono).trans (by simp [Function.comp_def])
  have hsup : ∀ hE : (Finset.univ : Finset (Fin G.numE)).Nonempty,
      ((Finset.univ.sup' hE (fun e => h {e.succ}) : ℚ) : ℝ) =
      Finset.univ.sup' hE (fun e => (h {e.succ} : ℝ)) := by
    intro hE
    have hmono : ∀ a b : ℚ, ((a ⊔ b : ℚ) : ℝ) = (a : ℝ) ⊔ (b : ℝ) := fun a b => Rat.cast_max a b
    exact Finset.apply_sup'_eq_sup'_comp hE (f := fun e => h {e.succ})
      (g := fun q : ℚ => (q : ℝ)) hmono
  rw [hinf]
  split_ifs with hE
  · rw [Rat.cast_max, Rat.cast_one, hsup hE]
  · simp

/-- Bitmask of incoming edges `G.inEdges v` computed from `(numE, heads, v)`. -/
def inEdgesMaskRaw (numE : ℕ) (heads : List ℕ) (v : ℕ) : ℕ :=
  ((List.range numE).filter (fun e => decide (heads.getD e 0 = v))).foldl (fun acc e => acc + 2 ^ e) 0

private lemma computable_inEdgesMaskRaw :
    Computable (fun p : ℕ × List ℕ × ℕ => inEdgesMaskRaw p.1 p.2.1 p.2.2) := by
  unfold inEdgesMaskRaw
  have hgetD0 : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := (Primrec.list_getD 0).to_comp
  have hfilt : Computable (fun p : ℕ × List ℕ × ℕ =>
      (List.range p.1).filter (fun e => decide (p.2.1.getD e 0 = p.2.2))) :=
    comp_list_filter (Primrec.list_range.to_comp.comp Computable.fst)
      (computable_nat_eq.comp
        (hgetD0.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
  exact comp_list_foldl hfilt (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (computable_nat_pow2.comp (Computable.snd.comp Computable.snd))).to₂

/-- Computable `QRep`-level evaluation of `penalizedPhiQ G.withEmptyTap` from decoded `encodeDAG G`. -/
def penalizedPhiQRepRaw (dagTuple : ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) (hL : List QRep) : QRep :=
  let numV := dagTuple.1
  let numE := dagTuple.2.1
  let source := dagTuple.2.2.1
  let sinksMask := dagTuple.2.2.2.1
  let tails := dagTuple.2.2.2.2.1
  let heads := dagTuple.2.2.2.2.2.1
  let wtMasks := dagTuple.2.2.2.2.2.2
  let minTap := wtMasks.foldl
    (fun acc mZ => qrepMin acc (qrepSub (hL.getD (1 + 2 * mZ) qrepZero) (hL.getD (2 * mZ) qrepZero)))
    (qrepSub (hL.getD 1 qrepZero) (hL.getD 0 qrepZero))
  let penRelay := ((List.range numE).filter (fun e => !(decide (tails.getD e 0 = source)))).foldl
    (fun acc e =>
      let B := 2 * inEdgesMaskRaw numE heads (tails.getD e 0)
      qrepAdd acc (qrepSub (hL.getD (maskUnion (numE + 1) (2 ^ (e + 1)) B) qrepZero) (hL.getD B qrepZero)))
    qrepZero
  let penSink := ((List.range numV).filter (fun t => testBitNat sinksMask t)).foldl
    (fun acc t =>
      let B := 2 * inEdgesMaskRaw numE heads t
      qrepAdd acc (qrepSub (hL.getD (1 + B) qrepZero) (hL.getD B qrepZero)))
    qrepZero
  let den := (List.range numE).foldl
    (fun acc e => qrepMax acc (hL.getD (2 ^ (e + 1)) qrepZero))
    (qrepOfNat 1)
  qrepDivPos (qrepSub minTap (qrepAdd penRelay penSink)) den

private abbrev DAGTuple := ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ

private def phiMinTap2 (wtMasks : List ℕ) (hL : List QRep) : QRep :=
  wtMasks.foldl
    (fun acc mZ => qrepMin acc (qrepSub (hL.getD (1 + 2 * mZ) qrepZero) (hL.getD (2 * mZ) qrepZero)))
    (qrepSub (hL.getD 1 qrepZero) (hL.getD 0 qrepZero))

private def phiDen2 (numE : ℕ) (hL : List QRep) : QRep :=
  (List.range numE).foldl
    (fun acc e => qrepMax acc (hL.getD (2 ^ (e + 1)) qrepZero))
    (qrepOfNat 1)

private lemma computable_phiMinTap2_gen (qMin qSub : QRep → QRep → QRep)
    (hqMin : Computable₂ qMin) (hqSub : Computable₂ qSub) :
    Computable₂ (fun (wtMasks : List ℕ) (hL : List QRep) =>
      wtMasks.foldl
        (fun acc mZ => qMin acc (qSub (hL.getD (1 + 2 * mZ) qrepZero) (hL.getD (2 * mZ) qrepZero)))
        (qSub (hL.getD 1 qrepZero) (hL.getD 0 qrepZero))) := by
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) := (Primrec.list_getD qrepZero).to_comp
  have hinit : Computable (fun p : List ℕ × List QRep => qSub (p.2.getD 1 qrepZero) (p.2.getD 0 qrepZero)) :=
    hqSub.comp (hgetD.comp Computable.snd (Computable.const 1)) (hgetD.comp Computable.snd (Computable.const 0))
  have hterm : Computable (fun q : (List ℕ × List QRep) × (QRep × ℕ) =>
      qSub (q.1.2.getD (1 + 2 * q.2.2) qrepZero) (q.1.2.getD (2 * q.2.2) qrepZero)) :=
    hqSub.comp
      (hgetD.comp (Computable.snd.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp (Computable.const 1)
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd))))
      (hgetD.comp (Computable.snd.comp Computable.fst)
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd)))
  exact comp_list_foldl Computable.fst hinit
    (hqMin.comp (Computable.fst.comp Computable.snd) hterm).to₂

private lemma computable_phiMinTap2 : Computable₂ phiMinTap2 :=
  computable_phiMinTap2_gen qrepMin qrepSub computable_qrepMin computable_qrepSub

private lemma computable_phiDen2_gen (qMax : QRep → QRep → QRep) (pow2 : ℕ → ℕ)
    (hqMax : Computable₂ qMax) (hpow2 : Computable pow2) :
    Computable₂ (fun (numE : ℕ) (hL : List QRep) =>
      (List.range numE).foldl (fun acc e => qMax acc (hL.getD (pow2 (e + 1)) qrepZero)) (qrepOfNat 1)) := by
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) := (Primrec.list_getD qrepZero).to_comp
  have hterm : Computable (fun q : (ℕ × List QRep) × (QRep × ℕ) => q.1.2.getD (pow2 (q.2.2 + 1)) qrepZero) :=
    hgetD.comp (Computable.snd.comp Computable.fst)
      (hpow2.comp (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd)))
  exact comp_list_foldl (Primrec.list_range.to_comp.comp Computable.fst) (Computable.const (qrepOfNat 1))
    (hqMax.comp (Computable.fst.comp Computable.snd) hterm).to₂

private lemma computable_phiDen2 : Computable₂ phiDen2 :=
  computable_phiDen2_gen qrepMax (fun k => 2 ^ k) computable_qrepMax computable_nat_pow2

private def phiRelayPairs (numE source : ℕ) (tails heads : List ℕ) : List (ℕ × ℕ) :=
  ((List.range numE).filter (fun e => !(decide (tails.getD e 0 = source)))).map fun e =>
    let B := 2 * inEdgesMaskRaw numE heads (tails.getD e 0)
    (maskUnion (numE + 1) (2 ^ (e + 1)) B, B)

private def phiSinkPairs (numV numE sinksMask : ℕ) (heads : List ℕ) : List (ℕ × ℕ) :=
  ((List.range numV).filter (fun t => testBitNat sinksMask t)).map fun t =>
    let B := 2 * inEdgesMaskRaw numE heads t
    (1 + B, B)

private def sumQRepDiffs (pairs : List (ℕ × ℕ)) (hL : List QRep) : QRep :=
  pairs.foldl (fun acc pr => qrepAdd acc (qrepSub (hL.getD pr.1 qrepZero) (hL.getD pr.2 qrepZero))) qrepZero

private lemma computable_sumQRepDiffs_gen (qAdd qSub : QRep → QRep → QRep)
    (hqAdd : Computable₂ qAdd) (hqSub : Computable₂ qSub) :
    Computable₂ (fun (pairs : List (ℕ × ℕ)) (hL : List QRep) =>
      pairs.foldl (fun acc pr => qAdd acc (qSub (hL.getD pr.1 qrepZero) (hL.getD pr.2 qrepZero))) qrepZero) := by
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) := (Primrec.list_getD qrepZero).to_comp
  have hterm : Computable (fun q : (List (ℕ × ℕ) × List QRep) × (QRep × (ℕ × ℕ)) =>
      qSub (q.1.2.getD q.2.2.1 qrepZero) (q.1.2.getD q.2.2.2 qrepZero)) :=
    hqSub.comp
      (hgetD.comp (Computable.snd.comp Computable.fst) (Computable.fst.comp (Computable.snd.comp Computable.snd)))
      (hgetD.comp (Computable.snd.comp Computable.fst) (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact comp_list_foldl Computable.fst (Computable.const qrepZero)
    (hqAdd.comp (Computable.fst.comp Computable.snd) hterm).to₂

private lemma computable_sumQRepDiffs : Computable₂ sumQRepDiffs :=
  computable_sumQRepDiffs_gen qrepAdd qrepSub computable_qrepAdd computable_qrepSub

private def phiRelayPairs2 (s : ℕ) (th : List ℕ × List ℕ) : List (ℕ × ℕ) :=
  phiRelayPairs (Nat.unpair s).1 (Nat.unpair s).2 th.1 th.2

private lemma computable_phiRelayPairs2_gen
    (inE : ℕ × List ℕ × ℕ → ℕ) (mU : ℕ × ℕ × ℕ → ℕ) (pow2 : ℕ → ℕ)
    (hinE : Computable inE) (hmU : Computable mU) (hpow2 : Computable pow2) :
    Computable₂ (fun (s : ℕ) (th : List ℕ × List ℕ) =>
      ((List.range (Nat.unpair s).1).filter (fun e => !(decide (th.1.getD e 0 = (Nat.unpair s).2)))).map fun e =>
        let B := 2 * inE ((Nat.unpair s).1, th.2, th.1.getD e 0)
        (mU ((Nat.unpair s).1 + 1, pow2 (e + 1), B), B)) := by
  have hgetD0 : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := (Primrec.list_getD 0).to_comp
  have hnot : Computable (fun b : Bool => !b) :=
    (Computable.cond Computable.id (Computable.const false) (Computable.const true)).of_eq fun b => by cases b <;> rfl
  have hnumE : Computable (fun p : ℕ × (List ℕ × List ℕ) => (Nat.unpair p.1).1) :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.fst)
  have hsrc : Computable (fun p : ℕ × (List ℕ × List ℕ) => (Nat.unpair p.1).2) :=
    Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.fst)
  have hrel : Computable (fun p : ℕ × (List ℕ × List ℕ) =>
      (List.range (Nat.unpair p.1).1).filter (fun e => !(decide (p.2.1.getD e 0 = (Nat.unpair p.1).2)))) :=
    comp_list_filter (Primrec.list_range.to_comp.comp hnumE)
      (hnot.comp (computable_nat_eq.comp
        (hgetD0.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        (hsrc.comp Computable.fst))).to₂
  have hB : Computable (fun q : (ℕ × (List ℕ × List ℕ)) × ℕ =>
      2 * inE ((Nat.unpair q.1.1).1, q.1.2.2, q.1.2.1.getD q.2 0)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hinE.comp
        (Computable.pair (hnumE.comp Computable.fst)
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
            (hgetD0.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd))))
  exact comp_list_map hrel
    (Computable.pair
      (hmU.comp
        (Computable.pair (Primrec.succ.to_comp.comp (hnumE.comp Computable.fst))
          (Computable.pair (hpow2.comp (Primrec.succ.to_comp.comp Computable.snd)) hB)))
      hB).to₂

private lemma computable_phiRelayPairs2 : Computable₂ phiRelayPairs2 :=
  computable_phiRelayPairs2_gen
    (fun p => inEdgesMaskRaw p.1 p.2.1 p.2.2)
    (fun p => maskUnion p.1 p.2.1 p.2.2)
    (fun k => 2 ^ k)
    computable_inEdgesMaskRaw computable_maskUnion computable_nat_pow2

private def phiSinkPairs2 (s : ℕ) (heads : List ℕ) : List (ℕ × ℕ) :=
  phiSinkPairs (Nat.unpair s).1 (Nat.unpair (Nat.unpair s).2).1 (Nat.unpair (Nat.unpair s).2).2 heads

private lemma computable_phiSinkPairs2_gen
    (inE : ℕ × List ℕ × ℕ → ℕ) (tb : ℕ → ℕ → Bool)
    (hinE : Computable inE) (htb : Computable₂ tb) :
    Computable₂ (fun (s : ℕ) (heads : List ℕ) =>
      ((List.range (Nat.unpair s).1).filter (fun t => tb (Nat.unpair (Nat.unpair s).2).2 t)).map fun t =>
        let B := 2 * inE ((Nat.unpair (Nat.unpair s).2).1, heads, t)
        (1 + B, B)) := by
  have hnumV : Computable (fun p : ℕ × List ℕ => (Nat.unpair p.1).1) :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.fst)
  have hs1 : Computable (fun p : ℕ × List ℕ => (Nat.unpair p.1).2) :=
    Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.fst)
  have hnumE : Computable (fun p : ℕ × List ℕ => (Nat.unpair (Nat.unpair p.1).2).1) :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp hs1)
  have hsm : Computable (fun p : ℕ × List ℕ => (Nat.unpair (Nat.unpair p.1).2).2) :=
    Computable.snd.comp (Primrec.unpair.to_comp.comp hs1)
  have hsk : Computable (fun p : ℕ × List ℕ =>
      (List.range (Nat.unpair p.1).1).filter (fun t => tb (Nat.unpair (Nat.unpair p.1).2).2 t)) :=
    comp_list_filter (Primrec.list_range.to_comp.comp hnumV)
      (htb.comp (hsm.comp Computable.fst) Computable.snd).to₂
  have hB : Computable (fun q : (ℕ × List ℕ) × ℕ =>
      2 * inE ((Nat.unpair (Nat.unpair q.1.1).2).1, q.1.2, q.2)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hinE.comp
        (Computable.pair (hnumE.comp Computable.fst)
          (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)))
  exact comp_list_map hsk (Computable.pair (Primrec.nat_add.to_comp.comp (Computable.const 1) hB) hB).to₂

private lemma computable_phiSinkPairs2 : Computable₂ phiSinkPairs2 :=
  computable_phiSinkPairs2_gen
    (fun p => inEdgesMaskRaw p.1 p.2.1 p.2.2)
    testBitNat
    computable_inEdgesMaskRaw computable_testBitNat

lemma computable_penalizedPhiQRepRaw : Computable₂ penalizedPhiQRepRaw := by
  have hmin : Computable (fun p : DAGTuple × List QRep => phiMinTap2 p.1.2.2.2.2.2.2 p.2) :=
    computable_phiMinTap2.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))))
      Computable.snd
  have hden : Computable (fun p : DAGTuple × List QRep => phiDen2 p.1.2.1 p.2) :=
    computable_phiDen2.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have hrel : Computable (fun p : DAGTuple × List QRep =>
      sumQRepDiffs (phiRelayPairs2 (Nat.pair p.1.2.1 p.1.2.2.1) (p.1.2.2.2.2.1, p.1.2.2.2.2.2.1)) p.2) :=
    computable_sumQRepDiffs.comp
      (computable_phiRelayPairs2.comp
        (Primrec₂.natPair.to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))
        (Computable.pair
          (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
          (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))))))
      Computable.snd
  have hsk : Computable (fun p : DAGTuple × List QRep =>
      sumQRepDiffs (phiSinkPairs2 (Nat.pair p.1.1 (Nat.pair p.1.2.1 p.1.2.2.2.1)) p.1.2.2.2.2.2.1) p.2) :=
    computable_sumQRepDiffs.comp
      (computable_phiSinkPairs2.comp
        (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
          (Primrec₂.natPair.to_comp.comp
            (Computable.fst.comp (Computable.snd.comp Computable.fst))
            (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))))
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))))))
      Computable.snd
  exact (computable_qrepDivPos.comp (computable_qrepSub.comp hmin (computable_qrepAdd.comp hrel hsk)) hden).of_eq fun p => by
    simp only [penalizedPhiQRepRaw, phiMinTap2, phiDen2, sumQRepDiffs, phiRelayPairs2, phiRelayPairs,
      phiSinkPairs2, phiSinkPairs, Nat.unpair_pair, List.foldl_map]

/-- Computable `(HC) ⇒ (WSNC-Approx)` reduction code. -/
def hcToWSNCApproxCode (hcCode : ℕ × QRep × QRep → List (List QRep)) (dagCode : ℕ) (εQ : QRep) : QRep :=
  Option.casesOn (motive := fun _ => QRep) (Encodable.decode (α := DAGTuple) dagCode) qrepZero fun d =>
    let numV := d.1
    let numE := d.2.1
    let sinksMask := d.2.2.2.1
    if numE = 0 then qrepZero
    else
      let m := numE + 1
      let bQ := qrepOfNat (2 * numE)
      let sinksCard := popcountMask numV sinksMask
      let MQ := qrepOfNat (2 * (1 + numE) * (1 + numE + sinksCard))
      let F := hcCode (m, bQ, qrepDivPos εQ MQ)
      match F with
      | [] => qrepZero
      | h0 :: hs => hs.foldl (fun acc hL => qrepMax acc (penalizedPhiQRepRaw d hL)) (penalizedPhiQRepRaw d h0)

private def hcMaxOverList (dCode : ℕ) (F : List (List QRep)) : QRep :=
  Option.casesOn (motive := fun _ => QRep) (Encodable.decode (α := DAGTuple) dCode) qrepZero fun d =>
    match F with
    | [] => qrepZero
    | h0 :: hs => hs.foldl (fun acc hL => qrepMax acc (penalizedPhiQRepRaw d hL)) (penalizedPhiQRepRaw d h0)

private lemma computable_maxQRepList_gen (qMax : QRep → QRep → QRep) (hqMax : Computable₂ qMax) :
    Computable (fun L : List QRep =>
      match L with
      | [] => qrepZero
      | x :: xs => xs.foldl qMax x) := by
  have hinit : Computable (fun L : List QRep => Option.casesOn (motive := fun _ => QRep) L.head? qrepZero id) :=
    Computable.option_casesOn Primrec.list_head?.to_comp (Computable.const qrepZero) Computable.snd.to₂
  have hfold : Computable (fun L : List QRep =>
      L.tail.foldl qMax (Option.casesOn (motive := fun _ => QRep) L.head? qrepZero id)) :=
    comp_list_foldl Primrec.list_tail.to_comp hinit
      (hqMax.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂
  exact hfold.of_eq fun L => by cases L <;> rfl

private lemma computable_hcMapPhi_gen (eval : ℕ → List QRep → QRep) (heval : Computable₂ eval) :
    Computable₂ (fun (dCode : ℕ) (F : List (List QRep)) => F.map (eval dCode)) :=
  comp_list_map Computable.snd (heval.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂

private lemma computable_hcMaxOverList : Computable₂ hcMaxOverList := by
  have heval : Computable₂ (fun (dCode : ℕ) (hL : List QRep) =>
      Option.casesOn (motive := fun _ => QRep) (Encodable.decode (α := DAGTuple) dCode) qrepZero
        (fun d => penalizedPhiQRepRaw d hL)) :=
    Computable.option_casesOn (Computable.decode.comp Computable.fst) (Computable.const qrepZero)
      (computable_penalizedPhiQRepRaw.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂
  have hmap := computable_hcMapPhi_gen _ heval
  exact ((computable_maxQRepList_gen qrepMax computable_qrepMax).comp hmap).of_eq fun p => by
    simp only [hcMaxOverList]
    cases hdec : Encodable.decode (α := DAGTuple) p.1 with
    | none =>
      cases hF : p.2 with
      | nil => rfl
      | cons h0 hs =>
        simp only [List.map_cons, List.foldl_map]
        have hfold0 : ∀ (L : List (List QRep)), L.foldl (fun acc _ => qrepMax acc qrepZero) qrepZero = qrepZero := by
          intro L
          induction L with
          | nil => rfl
          | cons _ tl ih =>
            simp only [List.foldl_cons]
            have hmax0 : qrepMax qrepZero qrepZero = qrepZero := by simp [qrepMax, qrepLe, qrepZero, qrepDen]
            rw [hmax0]; exact ih
        exact hfold0 hs
    | some d =>
      cases hF : p.2 with
      | nil => rfl
      | cons h0 hs =>
        simp only [List.map_cons, List.foldl_map]

lemma computable_hcToWSNCApproxCode {hcCode : ℕ × QRep × QRep → List (List QRep)}
    (hhc : Computable hcCode) : Computable₂ (hcToWSNCApproxCode hcCode) := by
  have hF : Computable (fun q : ℕ × QRep =>
      Option.casesOn (motive := fun _ => List (List QRep)) (Encodable.decode (α := DAGTuple) q.1) [] fun d =>
        if d.2.1 = 0 then []
        else
          let m := d.2.1 + 1
          let bQ := qrepOfNat (2 * d.2.1)
          let sinksCard := popcountMask d.1 d.2.2.2.1
          let MQ := qrepOfNat (2 * (1 + d.2.1) * (1 + d.2.1 + sinksCard))
          hcCode (m, bQ, qrepDivPos q.2 MQ)) := by
    have hzero : Computable (fun s : (ℕ × QRep) × DAGTuple => decide (s.2.2.1 = 0)) :=
      computable_nat_eq.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) (Computable.const 0)
    have hnumE : Computable (fun s : (ℕ × QRep) × DAGTuple => s.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hsc : Computable (fun s : (ℕ × QRep) × DAGTuple => popcountMask s.2.1 s.2.2.2.2.1) :=
      computable_popcountMask.comp (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    have hMQ : Computable (fun s : (ℕ × QRep) × DAGTuple =>
        qrepOfNat (2 * (1 + s.2.2.1) * (1 + s.2.2.1 + popcountMask s.2.1 s.2.2.2.2.1))) :=
      Computable.pair
        (Primrec.nat_mul.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Primrec.nat_add.to_comp.comp (Computable.const 1) hnumE))
          (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.const 1) hnumE) hsc))
        (Computable.pair (Computable.const 0) (Computable.const 1))
    have hcall : Computable (fun s : (ℕ × QRep) × DAGTuple =>
        hcCode (s.2.2.1 + 1, qrepOfNat (2 * s.2.2.1),
          qrepDivPos s.1.2 (qrepOfNat (2 * (1 + s.2.2.1) * (1 + s.2.2.1 + popcountMask s.2.1 s.2.2.2.2.1))))) :=
      hhc.comp
        (Computable.pair (Primrec.succ.to_comp.comp hnumE)
          (Computable.pair
            (Computable.pair (Primrec.nat_mul.to_comp.comp (Computable.const 2) hnumE)
              (Computable.pair (Computable.const 0) (Computable.const 1)))
            (computable_qrepDivPos.comp (Computable.snd.comp Computable.fst) hMQ)))
    have hsome : Computable (fun s : (ℕ × QRep) × DAGTuple =>
        if s.2.2.1 = 0 then []
        else hcCode (s.2.2.1 + 1, qrepOfNat (2 * s.2.2.1),
          qrepDivPos s.1.2 (qrepOfNat (2 * (1 + s.2.2.1) * (1 + s.2.2.1 + popcountMask s.2.1 s.2.2.2.2.1))))) :=
      (Computable.cond hzero (Computable.const ([] : List (List QRep))) hcall).of_eq fun s => by
        by_cases h : s.2.2.1 = 0 <;> simp [h]
    exact Computable.option_casesOn (Computable.decode.comp Computable.fst)
      (Computable.const ([] : List (List QRep))) hsome.to₂
  exact (computable_hcMaxOverList.comp Computable.fst hF).of_eq fun q => by
    unfold hcToWSNCApproxCode hcMaxOverList
    cases hdec : Encodable.decode (α := DAGTuple) q.1 with
    | none => simp
    | some d =>
      by_cases h0 : d.2.1 = 0 <;> simp [h0]

lemma penalizedPhiQRepRaw_eq (G : WiretapDAG) (hL : List QRep) :
    ratOfQRep (penalizedPhiQRepRaw
      (G.numV, G.numE, G.source.1, finsetToBitmask G.sinks,
       (List.finRange G.numE).map (fun e => (G.tail e).1),
       (List.finRange G.numE).map (fun e => (G.head e).1),
       (List.range (2 ^ G.numE)).filter (fun mask => decide (bitmaskToFinset G.numE mask ∈ G.wiretaps))) hL) =
      penalizedPhiQ G.withEmptyTap (decodeRatVec (G.numE + 1) hL) := by
  set G' := G.withEmptyTap
  set tails := (List.finRange G.numE).map (fun e => (G.tail e).1)
  set heads := (List.finRange G.numE).map (fun e => (G.head e).1)
  set wtMasks := (List.range (2 ^ G.numE)).filter (fun mask => decide (bitmaskToFinset G.numE mask ∈ G.wiretaps))
  have htail_get : ∀ e : Fin G.numE, tails.getD e.1 0 = (G.tail e).1 := fun e => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [tails])]; simp [tails]
  have hhead_get : ∀ e : Fin G.numE, heads.getD e.1 0 = (G.head e).1 := fun e => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [heads])]; simp [heads]
  have hinEdges_eq : ∀ v : Fin G.numV, inEdgesMaskRaw G.numE heads v.1 = finsetToBitmask (G.inEdges v) := by
    intro v
    unfold inEdgesMaskRaw finsetToBitmask WiretapDAG.inEdges
    have hfold : ∀ (L : List ℕ) (init : ℕ), L.foldl (fun acc e => acc + 2 ^ e) init = init + (L.map (fun e => 2 ^ e)).sum := by
      intro L; induction L with
      | nil => intro init; simp
      | cons a as ih => intro init; simp [ih, add_assoc]
    rw [hfold, zero_add]
    have hnd : ((List.range G.numE).filter (fun e => decide (heads.getD e 0 = v.1))).Nodup :=
      List.nodup_range.filter _
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_bij (fun e he => ⟨e, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp he)).1⟩) ?_ ?_ ?_ ?_
    · intro e he
      have hm := List.mem_filter.mp (List.mem_toFinset.mp he)
      have hlt := List.mem_range.mp hm.1
      have heq : heads.getD e 0 = v.1 := of_decide_eq_true hm.2
      rw [hhead_get ⟨e, hlt⟩] at heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext heq⟩
    · intro e₁ _ e₂ _ h; exact congrArg Fin.val h
    · intro e he
      have hhd : G.head e = v := (Finset.mem_filter.mp he).2
      refine ⟨e.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr e.2, ?_⟩), rfl⟩
      rw [hhead_get e, hhd]; simp
    · intro _ _; rfl
  have hedgeImg_mask : ∀ Z : Finset (Fin G.numE), finsetToBitmask (edgeImg Z) = 2 * finsetToBitmask Z := by
    intro Z
    unfold finsetToBitmask edgeImg
    rw [Finset.sum_image (fun _ _ _ _ h => Fin.succ_inj.mp h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by simp [pow_succ']
  have h0_union_edgeImg : ∀ Z : Finset (Fin G.numE),
      finsetToBitmask ({0} ∪ edgeImg Z) = 1 + 2 * finsetToBitmask Z := by
    intro Z
    have hdisj : Disjoint ({0} : Finset (Fin (G.numE + 1))) (edgeImg Z) := by
      rw [Finset.disjoint_singleton_left]
      simp [edgeImg]
    unfold finsetToBitmask
    rw [Finset.sum_union hdisj, Finset.sum_singleton]
    have h2 := hedgeImg_mask Z
    unfold finsetToBitmask at h2
    simp [h2]
  have hfold_min : ∀ (L : List ℕ) (f : ℕ → QRep) (init : QRep),
      ratOfQRep (L.foldl (fun acc x => qrepMin acc (f x)) init) =
        L.foldl (fun acc x => min acc (ratOfQRep (f x))) (ratOfQRep init) := by
    intro L f
    induction L with
    | nil => intro init; rfl
    | cons a as ih => intro init; simp only [List.foldl_cons, ih, ratOfQRep_min]
  have hfold_max : ∀ (L : List ℕ) (f : ℕ → QRep) (init : QRep),
      ratOfQRep (L.foldl (fun acc x => qrepMax acc (f x)) init) =
        L.foldl (fun acc x => max acc (ratOfQRep (f x))) (ratOfQRep init) := by
    intro L f
    induction L with
    | nil => intro init; rfl
    | cons a as ih => intro init; simp only [List.foldl_cons, ih, ratOfQRep_max]
  have hfold_add : ∀ (L : List ℕ) (f : ℕ → QRep) (init : QRep),
      ratOfQRep (L.foldl (fun acc x => qrepAdd acc (f x)) init) =
        ratOfQRep init + (L.map (fun x => ratOfQRep (f x))).sum := by
    intro L f
    induction L with
    | nil => intro init; simp
    | cons a as ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ratOfQRep_add]; ring
  -- 1. minTap
  have hminTap :
      ratOfQRep (wtMasks.foldl (fun acc mZ => qrepMin acc (qrepSub (hL.getD (1 + 2 * mZ) qrepZero) (hL.getD (2 * mZ) qrepZero)))
        (qrepSub (hL.getD 1 qrepZero) (hL.getD 0 qrepZero))) =
      (insert (∅ : Finset (Fin G.numE)) G.wiretaps).inf' (Finset.insert_nonempty _ _)
        (fun Z => decodeRatVec (G.numE + 1) hL ({0} ∪ edgeImg Z) - decodeRatVec (G.numE + 1) hL (edgeImg Z)) := by
    rw [hfold_min]
    set gQ : ℕ → ℚ := fun mZ => ratOfQRep (hL.getD (1 + 2 * mZ) qrepZero) - ratOfQRep (hL.getD (2 * mZ) qrepZero)
    have hg_eq : ∀ Z : Finset (Fin G.numE),
        gQ (finsetToBitmask Z) =
          decodeRatVec (G.numE + 1) hL ({0} ∪ edgeImg Z) - decodeRatVec (G.numE + 1) hL (edgeImg Z) := fun Z => by
      simp only [gQ, decodeRatVec, h0_union_edgeImg Z, hedgeImg_mask Z, qrepZero]
    have hfold_spec : ∀ (L : List ℕ) (init : ℚ),
        (∀ y ∈ L, L.foldl (fun acc x => min acc (gQ x)) init ≤ gQ y) ∧
        L.foldl (fun acc x => min acc (gQ x)) init ≤ init ∧
        (L.foldl (fun acc x => min acc (gQ x)) init = init ∨
          ∃ y ∈ L, L.foldl (fun acc x => min acc (gQ x)) init = gQ y) := by
      intro L; induction L with
      | nil => intro init; exact ⟨(fun _ h => nomatch h), le_rfl, Or.inl rfl⟩
      | cons a as ih =>
        intro init
        obtain ⟨h1, h2, h3⟩ := ih (min init (gQ a))
        simp only [List.foldl_cons]
        refine ⟨fun y hy => ?_, le_trans h2 (min_le_left _ _), ?_⟩
        · rcases List.mem_cons.mp hy with rfl | htl
          · exact le_trans h2 (min_le_right _ _)
          · exact h1 y htl
        · rcases h3 with heq | ⟨y, hy, heq⟩
          · rcases le_total init (gQ a) with hle | hle
            · left; rw [min_eq_left hle] at heq ⊢; exact heq
            · right; exact ⟨a, List.mem_cons_self .., by rw [min_eq_right hle] at heq ⊢; exact heq⟩
          · right; exact ⟨y, List.mem_cons_of_mem _ hy, heq⟩
    have hstep_congr : (fun acc mZ => min acc (ratOfQRep (qrepSub (hL.getD (1 + 2 * mZ) qrepZero) (hL.getD (2 * mZ) qrepZero)))) =
        (fun acc mZ => min acc (gQ mZ)) := by funext acc mZ; simp [gQ, ratOfQRep_sub]
    rw [hstep_congr, ratOfQRep_sub]
    have hinit0 : ratOfQRep (hL.getD 1 qrepZero) - ratOfQRep (hL.getD 0 qrepZero) = gQ 0 := by simp [gQ]
    rw [hinit0]
    obtain ⟨hle_all, hle0, hreach⟩ := hfold_spec wtMasks (gQ 0)
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun Z hZ => ?_
      rw [← hg_eq Z]
      rcases Finset.mem_insert.mp hZ with rfl | hZG
      · simpa [finsetToBitmask_empty] using hle0
      · exact hle_all (finsetToBitmask Z) (List.mem_filter.mpr ⟨List.mem_range.mpr (finsetToBitmask_lt Z),
          decide_eq_true (by rw [bitmaskToFinset_finsetToBitmask]; exact hZG)⟩)
    · rcases hreach with heq | ⟨mZ, hmZ, heq⟩
      · rw [heq]
        have h0_eq : gQ 0 = decodeRatVec (G.numE + 1) hL ({0} ∪ edgeImg (∅ : Finset (Fin G.numE))) -
            decodeRatVec (G.numE + 1) hL (edgeImg (∅ : Finset (Fin G.numE))) := by
          have := hg_eq ∅
          rwa [finsetToBitmask_empty] at this
        rw [h0_eq]
        exact Finset.inf'_le _ (Finset.mem_insert_self ∅ G.wiretaps)
      · have hspec := List.mem_filter.mp hmZ
        have hlt := List.mem_range.mp hspec.1
        have hmemG : bitmaskToFinset G.numE mZ ∈ G.wiretaps := of_decide_eq_true hspec.2
        rw [heq]
        have hm_eq : gQ mZ = decodeRatVec (G.numE + 1) hL ({0} ∪ edgeImg (bitmaskToFinset G.numE mZ)) -
            decodeRatVec (G.numE + 1) hL (edgeImg (bitmaskToFinset G.numE mZ)) := by
          have := hg_eq (bitmaskToFinset G.numE mZ)
          rwa [finsetToBitmask_bitmaskToFinset hlt] at this
        rw [hm_eq]
        exact Finset.inf'_le _ (Finset.mem_insert_of_mem hmemG)
  -- 2. penRelay
  have hpenRelay :
      ratOfQRep (((List.range G.numE).filter (fun e => !(decide (tails.getD e 0 = G.source.1)))).foldl
        (fun acc e =>
          let B := 2 * inEdgesMaskRaw G.numE heads (tails.getD e 0)
          qrepAdd acc (qrepSub (hL.getD (maskUnion (G.numE + 1) (2 ^ (e + 1)) B) qrepZero) (hL.getD B qrepZero)))
        qrepZero) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
        (decodeRatVec (G.numE + 1) hL ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) -
          decodeRatVec (G.numE + 1) hL (edgeImg (G.inEdges (G.tail e)))) := by
    rw [hfold_add]
    have hq0 : ratOfQRep qrepZero = 0 := by simp [ratOfQRep, qrepZero, qrepDen]
    rw [hq0, zero_add]
    have hnd : ((List.range G.numE).filter (fun e => !(decide (tails.getD e 0 = G.source.1)))).Nodup :=
      List.nodup_range.filter _
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_bij (fun e he => ⟨e, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp he)).1⟩) ?_ ?_ ?_ ?_
    · intro e he
      have hm := List.mem_filter.mp (List.mem_toFinset.mp he)
      have hlt := List.mem_range.mp hm.1
      have hne : tails.getD e 0 ≠ G.source.1 := by simpa using hm.2
      rw [htail_get ⟨e, hlt⟩] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Fin.val h)⟩
    · intro e₁ _ e₂ _ h; exact congrArg Fin.val h
    · intro e he
      have hne : G.tail e ≠ G.source := (Finset.mem_filter.mp he).2
      refine ⟨e.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr e.2, ?_⟩), rfl⟩
      rw [htail_get e]; simp [Fin.ext_iff.not.mp hne]
    · intro e he
      have hlt : e < G.numE := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp he)).1
      let ef : Fin G.numE := ⟨e, hlt⟩
      have htg : tails.getD e 0 = (G.tail ef).1 := htail_get ef
      rw [ratOfQRep_sub]
      conv_lhs => rw [htg]
      rw [hinEdges_eq (G.tail ef), ← hedgeImg_mask (G.inEdges (G.tail ef))]
      have hmu : maskUnion (G.numE + 1) (2 ^ (e + 1)) (finsetToBitmask (edgeImg (G.inEdges (G.tail ef)))) =
          finsetToBitmask ({ef.succ} ∪ edgeImg (G.inEdges (G.tail ef))) := by
        have hsing : 2 ^ (e + 1) = finsetToBitmask ({ef.succ} : Finset (Fin (G.numE + 1))) := by
          simp [finsetToBitmask, ef]
        rw [hsing, maskUnion_eq, bitmaskToFinset_finsetToBitmask, bitmaskToFinset_finsetToBitmask]
      rw [hmu]; simp [decodeRatVec, qrepZero, ef]
  -- 3. penSink
  have hpenSink :
      ratOfQRep (((List.range G.numV).filter (fun t => testBitNat (finsetToBitmask G.sinks) t)).foldl
        (fun acc t =>
          let B := 2 * inEdgesMaskRaw G.numE heads t
          qrepAdd acc (qrepSub (hL.getD (1 + B) qrepZero) (hL.getD B qrepZero)))
        qrepZero) =
      ∑ t ∈ G.sinks,
        (decodeRatVec (G.numE + 1) hL ({0} ∪ edgeImg (G.inEdges t)) -
          decodeRatVec (G.numE + 1) hL (edgeImg (G.inEdges t))) := by
    rw [hfold_add]
    have hq0 : ratOfQRep qrepZero = 0 := by simp [ratOfQRep, qrepZero, qrepDen]
    rw [hq0, zero_add]
    have hnd : ((List.range G.numV).filter (fun t => testBitNat (finsetToBitmask G.sinks) t)).Nodup :=
      List.nodup_range.filter _
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_bij (fun t ht => ⟨t, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ht)).1⟩) ?_ ?_ ?_ ?_
    · intro t ht
      have hm := List.mem_filter.mp (List.mem_toFinset.mp ht)
      have hlt := List.mem_range.mp hm.1
      have hbit : (finsetToBitmask G.sinks).testBit t = true := by simpa [testBitNat_eq] using hm.2
      have := finsetToBitmask_testBit G.sinks ⟨t, hlt⟩
      rw [hbit] at this; exact of_decide_eq_true this.symm
    · intro t₁ _ t₂ _ h; exact congrArg Fin.val h
    · intro t ht
      refine ⟨t.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr t.2, ?_⟩), rfl⟩
      rw [testBitNat_eq, finsetToBitmask_testBit]; simp [ht]
    · intro t ht
      have hlt : t < G.numV := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
      let tf : Fin G.numV := ⟨t, hlt⟩
      rw [ratOfQRep_sub, hinEdges_eq tf, ← h0_union_edgeImg (G.inEdges tf), ← hedgeImg_mask (G.inEdges tf)]
      simp [decodeRatVec, qrepZero, tf]
  -- 4. den
  have hden :
      ratOfQRep ((List.range G.numE).foldl (fun acc e => qrepMax acc (hL.getD (2 ^ (e + 1)) qrepZero)) (qrepOfNat 1)) =
      if hE : (Finset.univ : Finset (Fin G.numE)).Nonempty then
        max 1 (Finset.univ.sup' hE (fun e => decodeRatVec (G.numE + 1) hL {e.succ}))
      else 1 := by
    rw [hfold_max, ratOfQRep_ofNat, Nat.cast_one]
    have hfold_spec : ∀ (L : List ℕ) (f : ℕ → ℚ) (init : ℚ),
        (∀ y ∈ L, f y ≤ L.foldl (fun acc x => max acc (f x)) init) ∧
        init ≤ L.foldl (fun acc x => max acc (f x)) init ∧
        (L.foldl (fun acc x => max acc (f x)) init = init ∨
          ∃ y ∈ L, L.foldl (fun acc x => max acc (f x)) init = f y) := by
      intro L f; induction L with
      | nil => intro init; exact ⟨(fun _ h => nomatch h), le_rfl, Or.inl rfl⟩
      | cons a as ih =>
        intro init
        obtain ⟨h1, h2, h3⟩ := ih (max init (f a))
        simp only [List.foldl_cons]
        refine ⟨fun y hy => ?_, le_trans (le_max_left _ _) h2, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | htl
          · exact le_trans (le_max_right _ _) h2
          · exact h1 y htl
        · rcases h3 with heq | ⟨y, hy, heq⟩
          · rcases le_total init (f a) with hle | hle
            · right; exact ⟨a, List.mem_cons_self .., by rw [max_eq_right hle] at heq ⊢; exact heq⟩
            · left; rw [max_eq_left hle] at heq ⊢; exact heq
          · right; exact ⟨y, List.mem_cons_of_mem _ hy, heq⟩
    split_ifs with hE
    · obtain ⟨hle_all, h1le, hreach⟩ := hfold_spec (List.range G.numE) (fun e => ratOfQRep (hL.getD (2 ^ (e + 1)) qrepZero)) 1
      apply le_antisymm
      · rcases hreach with heq | ⟨e, he, heq⟩
        · rw [heq]; exact le_max_left _ _
        · rw [heq]
          have hlt := List.mem_range.mp he
          let ef : Fin G.numE := ⟨e, hlt⟩
          have hmask : finsetToBitmask ({ef.succ} : Finset (Fin (G.numE + 1))) = 2 ^ (e + 1) := by
            simp only [finsetToBitmask, Finset.sum_singleton, Fin.val_succ, ef]
          have hval : ratOfQRep (hL.getD (2 ^ (e + 1)) qrepZero) = decodeRatVec (G.numE + 1) hL {ef.succ} := by
            unfold decodeRatVec; rw [hmask]; rfl
          rw [hval]
          exact le_trans (Finset.le_sup' (s := (Finset.univ : Finset (Fin G.numE)))
            (f := fun e : Fin G.numE => decodeRatVec (G.numE + 1) hL {e.succ}) (Finset.mem_univ ef))
            (le_max_right _ _)
      · refine max_le h1le (Finset.sup'_le _ _ fun ef _ => ?_)
        have hmask : finsetToBitmask ({ef.succ} : Finset (Fin (G.numE + 1))) = 2 ^ (ef.1 + 1) := by
          simp only [finsetToBitmask, Finset.sum_singleton, Fin.val_succ]
        have hval : decodeRatVec (G.numE + 1) hL {ef.succ} = ratOfQRep (hL.getD (2 ^ (ef.1 + 1)) qrepZero) := by
          unfold decodeRatVec; rw [hmask]; rfl
        rw [hval]
        exact hle_all ef.1 (List.mem_range.mpr ef.2)
    · have hE0 : G.numE = 0 := by
        by_contra hne
        exact hE ⟨⟨0, Nat.pos_of_ne_zero hne⟩, Finset.mem_univ _⟩
      simp only [hE0, List.range_zero, List.foldl_nil]
  have hden_pos : 0 < ratOfQRep ((List.range G.numE).foldl (fun acc e => qrepMax acc (hL.getD (2 ^ (e + 1)) qrepZero)) (qrepOfNat 1)) := by
    rw [hden]; split_ifs
    · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · exact zero_lt_one
  unfold penalizedPhiQRepRaw penalizedPhiQ
  dsimp only
  rw [ratOfQRep_divPos _ _ hden_pos, ratOfQRep_sub, ratOfQRep_add, hminTap, hpenRelay, hpenSink, hden]
  rfl

private lemma hausdorffDist_lt_left {m : ℕ} {X Y : Set (Finset (Fin m) → ℝ)} {r : ℝ}
    (h : hausdorffDist X Y < r) : sSup { d : ℝ | ∃ x ∈ X, d = distInf x Y } < r :=
  lt_of_le_of_lt (le_max_left _ _) h

private lemma hausdorffDist_lt_right {m : ℕ} {X Y : Set (Finset (Fin m) → ℝ)} {r : ℝ}
    (h : hausdorffDist X Y < r) : sSup { d : ℝ | ∃ y ∈ Y, d = distInf y X } < r :=
  lt_of_le_of_lt (le_max_right _ _) h

private lemma hausdorffDist_exists_near_left {m : ℕ} (F : Finset (Finset (Fin m) → ℚ))
    (_hF_ne : F.Nonempty) (Y : Set (Finset (Fin m) → ℝ)) (hY_ne : Y.Nonempty)
    {r : ℝ} (hH : hausdorffDist (↑(F.image (fun q A => (q A : ℝ)))) Y < r)
    {q : Finset (Fin m) → ℚ} (hq : q ∈ F) :
    ∃ h ∈ Y, supDist (fun A => (q A : ℝ)) h < r := by
  have hle : distInf (fun A => (q A : ℝ)) Y ≤
      sSup { d : ℝ | ∃ y ∈ (↑(F.image (fun q A => (q A : ℝ))) : Set (Finset (Fin m) → ℝ)),
        d = distInf y Y } := by
    refine le_csSup ?_ ⟨fun A => (q A : ℝ), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hq, rfl⟩), rfl⟩
    refine Set.Finite.bddAbove ((F.finite_toSet.image (fun q' => distInf (fun A => (q' A : ℝ)) Y)).subset ?_)
    rintro _ ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨q', hq', rfl⟩
    exact ⟨q', hq', rfl⟩
  have hlt : distInf (fun A => (q A : ℝ)) Y < r := lt_of_le_of_lt hle (hausdorffDist_lt_left hH)
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hne_s : ({ d : ℝ | ∃ z ∈ Y, d = supDist (fun A => (q A : ℝ)) z }).Nonempty := ⟨_, y₀, hy₀, rfl⟩
  obtain ⟨d, ⟨h, hh, rfl⟩, hd_lt⟩ := exists_lt_of_csInf_lt hne_s hlt
  exact ⟨h, hh, hd_lt⟩

set_option maxHeartbeats 600000 in
/-- Computable reduction `(HC) ⇒ (WSNC-Approx)` via Theorem 1 and the off-cone Lipschitz bound. -/
def hc_to_wsncApprox (O : HausdorffKmOracle) : WSNCApproxOracle where
  code := hcToWSNCApproxCode O.code
  code_computable := computable_hcToWSNCApproxCode O.code_computable
  sound G εQ hε := by
    classical
    set G' := G.withEmptyTap
    have hw_eq : weakSecrecyCap G' = weakSecrecyCap G := weakSecrecyCap_withEmptyTap G
    rw [← hw_eq]
    unfold hcToWSNCApproxCode encodeDAG
    rw [Encodable.encodek]
    dsimp only
    by_cases hE : G.numE = 0
    · simp only [hE, ↓reduceIte]
      have hle : weakSecrecyCap G' ≤ 0 := by
        refine csSup_le ⟨0, zero_weaklyAchievable G'⟩ fun R hR => ?_
        have := weaklyAchievable_le_numE G' hR
        change R ≤ (G.numE : ℝ) at this
        rw [hE] at this; simpa using this
      have hge : 0 ≤ weakSecrecyCap G' := zero_le_weakSecrecyCap G'
      have h0 : weakSecrecyCap G' = 0 := le_antisymm hle hge
      have hq0 : (ratOfQRep qrepZero : ℝ) = 0 := by simp [ratOfQRep, qrepZero, qrepDen]
      rw [h0, hq0, sub_zero, abs_zero]
      exact_mod_cast hε
    · simp only [hE, ↓reduceIte]
      have hEpos : 0 < G.numE := Nat.pos_of_ne_zero hE
      have hm : 1 ≤ G.numE + 1 := by omega
      have hsc_eq : popcountMask G.numV (finsetToBitmask G.sinks) = G.sinks.card := by
        rw [popcountMask_eq_card, bitmaskToFinset_finsetToBitmask]
      set bQ : QRep := qrepOfNat (2 * G.numE)
      have hbQ : 0 < ratOfQRep bQ := by rw [ratOfQRep_ofNat]; positivity
      set MQ : QRep := qrepOfNat (2 * (1 + G.numE) * (1 + G.numE + popcountMask G.numV (finsetToBitmask G.sinks)))
      have hMQ_pos : 0 < ratOfQRep MQ := by rw [ratOfQRep_ofNat]; positivity
      have hdiv_pos : 0 < ratOfQRep (qrepDivPos εQ MQ) := by
        rw [ratOfQRep_divPos _ _ hMQ_pos]; exact div_pos hε hMQ_pos
      set FList := O.code (G'.numE + 1, bQ, qrepDivPos εQ MQ)
      have hFList_ne : FList ≠ [] := O.nonempty (G'.numE + 1) hm bQ (qrepDivPos εQ MQ) hbQ hdiv_pos
      obtain ⟨h0, hs, hFList_eq⟩ := List.exists_cons_of_ne_nil hFList_ne
      have hFList_eq' : O.code (G.numE + 1, bQ, qrepDivPos εQ MQ) = h0 :: hs := hFList_eq
      rw [hFList_eq']
      set F : Finset (Finset (Fin (G'.numE + 1)) → ℚ) := (FList.map (decodeRatVec (G'.numE + 1))).toFinset
      have hF_ne : F.Nonempty := ⟨decodeRatVec (G'.numE + 1) h0,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨h0, hFList_eq ▸ List.mem_cons_self .., rfl⟩)⟩
      -- Show the foldl qrepMax over h0 :: hs equals F.sup' hF_ne (penalizedPhiQ G')
      set dTuple := (G.numV, G.numE, G.source.1, finsetToBitmask G.sinks,
        (List.finRange G.numE).map (fun e => (G.tail e).1),
        (List.finRange G.numE).map (fun e => (G.head e).1),
        (List.range (2 ^ G.numE)).filter (fun mask => decide (bitmaskToFinset G.numE mask ∈ G.wiretaps)))
      have hphi_eq : ∀ hL : List QRep,
          ratOfQRep (penalizedPhiQRepRaw dTuple hL) = penalizedPhiQ G' (decodeRatVec (G'.numE + 1) hL) :=
        fun hL => penalizedPhiQRepRaw_eq G hL
      have hfold_maxQ : ∀ (L : List (List QRep)) (init : QRep),
          ratOfQRep (L.foldl (fun acc hL => qrepMax acc (penalizedPhiQRepRaw dTuple hL)) init) =
            L.foldl (fun acc hL => max acc (penalizedPhiQ G' (decodeRatVec (G'.numE + 1) hL))) (ratOfQRep init) := by
        intro L; induction L with
        | nil => intro init; rfl
        | cons a as ih =>
          intro init
          simp only [List.foldl_cons, ih, ratOfQRep_max, hphi_eq]
      have hvalQ : ratOfQRep (hs.foldl (fun acc hL => qrepMax acc (penalizedPhiQRepRaw dTuple hL))
          (penalizedPhiQRepRaw dTuple h0)) = F.sup' hF_ne (penalizedPhiQ G') := by
        rw [hfold_maxQ, hphi_eq]
        have hfold_spec : ∀ (L : List (List QRep)) (init : ℚ),
            (∀ hL ∈ L, penalizedPhiQ G' (decodeRatVec (G'.numE + 1) hL) ≤
              L.foldl (fun acc hL => max acc (penalizedPhiQ G' (decodeRatVec (G'.numE + 1) hL))) init) ∧
            init ≤ L.foldl (fun acc hL => max acc (penalizedPhiQ G' (decodeRatVec (G'.numE + 1) hL))) init ∧
            (L.foldl (fun acc hL => max acc (penalizedPhiQ G' (decodeRatVec (G'.numE + 1) hL))) init = init ∨
              ∃ hL ∈ L, L.foldl (fun acc hL => max acc (penalizedPhiQ G' (decodeRatVec (G'.numE + 1) hL))) init =
                penalizedPhiQ G' (decodeRatVec (G'.numE + 1) hL)) := by
          intro L; induction L with
          | nil => intro init; exact ⟨(fun _ h => nomatch h), le_rfl, Or.inl rfl⟩
          | cons a as ih =>
            intro init
            obtain ⟨h1, h2, h3⟩ := ih (max init (penalizedPhiQ G' (decodeRatVec (G'.numE + 1) a)))
            simp only [List.foldl_cons]
            refine ⟨fun y hy => ?_, le_trans (le_max_left _ _) h2, ?_⟩
            · rcases List.mem_cons.mp hy with rfl | htl
              · exact le_trans (le_max_right _ _) h2
              · exact h1 y htl
            · rcases h3 with heq | ⟨y, hy, heq⟩
              · rcases le_total init (penalizedPhiQ G' (decodeRatVec (G'.numE + 1) a)) with hle | hle
                · right; exact ⟨a, List.mem_cons_self .., by rw [max_eq_right hle] at heq ⊢; exact heq⟩
                · left; rw [max_eq_left hle] at heq ⊢; exact heq
              · right; exact ⟨y, List.mem_cons_of_mem _ hy, heq⟩
        obtain ⟨hle_all, h0le, hreach⟩ := hfold_spec hs (penalizedPhiQ G' (decodeRatVec (G'.numE + 1) h0))
        apply le_antisymm
        · rcases hreach with heq | ⟨hL, hhL, heq⟩
          · rw [heq]
            exact Finset.le_sup' (f := penalizedPhiQ G')
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨h0, hFList_eq ▸ List.mem_cons_self .., rfl⟩))
          · rw [heq]
            exact Finset.le_sup' (f := penalizedPhiQ G')
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨hL, hFList_eq ▸ List.mem_cons_of_mem _ hhL, rfl⟩))
        · refine Finset.sup'_le _ _ fun q hq => ?_
          rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨hL, hhL, rfl⟩
          rw [hFList_eq, List.mem_cons] at hhL
          rcases hhL with rfl | htl
          · exact h0le
          · exact hle_all hL htl
      rw [hvalQ]
      have hH := O.sound (G'.numE + 1) hm bQ (qrepDivPos εQ MQ) hbQ hdiv_pos
      have hEmpty : ∅ ∈ G'.wiretaps := Finset.mem_insert_self _ _
      have hthm1 := (theorem1_penalized_formula G' hEmpty).1.1
      rw [hthm1]
      obtain ⟨hStar, hhStar_mem, hhStar_max⟩ := penalizedPhi_attains_max G'
      have hbR : (ratOfQRep bQ : ℝ) = 2 * (G'.numE : ℝ) := by
        rw [ratOfQRep_ofNat]; push_cast; rfl
      have hMR : (ratOfQRep MQ : ℝ) = 2 * (1 + (G'.numE : ℝ)) * (1 + (G'.numE : ℝ) + (G'.sinks.card : ℝ)) := by
        rw [ratOfQRep_ofNat, hsc_eq]; push_cast; rfl
      have hMR_pos : (0 : ℝ) < (ratOfQRep MQ : ℝ) := by exact_mod_cast hMQ_pos
      have hdivR : (ratOfQRep (qrepDivPos εQ MQ) : ℝ) = (ratOfQRep εQ : ℝ) / (ratOfQRep MQ : ℝ) := by
        rw [ratOfQRep_divPos _ _ hMQ_pos]; push_cast; rfl
      change hausdorffDist (↑(F.image (fun q A => (q A : ℝ)))) (KmSlice (G'.numE + 1) (ratOfQRep bQ : ℝ)) <
          (ratOfQRep (qrepDivPos εQ MQ) : ℝ) at hH
      rw [hbR, hdivR] at hH
      have hH1 : ∀ h ∈ KmSlice (G'.numE + 1) (2 * (G'.numE : ℝ)),
          ∃ q ∈ F, supDist h (fun A => (q A : ℝ)) < (ratOfQRep εQ : ℝ) / (ratOfQRep MQ : ℝ) := by
        intro h hh
        have hlt : distInf h (↑(F.image (fun q A => (q A : ℝ))) : Set (Finset (Fin (G'.numE + 1)) → ℝ)) <
            (ratOfQRep εQ : ℝ) / (ratOfQRep MQ : ℝ) := by
          have hle : distInf h (↑(F.image (fun q A => (q A : ℝ))) : Set (Finset (Fin (G'.numE + 1)) → ℝ)) ≤
              sSup { d : ℝ | ∃ z ∈ KmSlice (G'.numE + 1) (2 * (G'.numE : ℝ)),
                d = distInf z (↑(F.image (fun q A => (q A : ℝ))) : Set (Finset (Fin (G'.numE + 1)) → ℝ)) } := by
            refine le_csSup ?_ ⟨h, hh, rfl⟩
            obtain ⟨q₀, hq₀⟩ := hF_ne
            refine ⟨2 * (G'.numE : ℝ) + supDist (fun _ => 0) (fun A => (q₀ A : ℝ)), ?_⟩
            rintro _ ⟨z, hz, rfl⟩
            have hle0 : distInf z (↑(F.image (fun q A => (q A : ℝ))) : Set (Finset (Fin (G'.numE + 1)) → ℝ)) ≤
                supDist z (fun A => (q₀ A : ℝ)) :=
              csInf_le ⟨0, fun _ ⟨_, _, heq⟩ => heq ▸ supDist_nonneg _ _⟩
                ⟨fun A => (q₀ A : ℝ), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩), rfl⟩
            have htri := supDist_triangle z (fun _ => 0) (fun A => (q₀ A : ℝ))
            have hz_bd : supDist z (fun _ => 0) ≤ 2 * (G'.numE : ℝ) := by
              rw [supDist_le_iff]; intro A
              have hp := almostEntropic_isPolymatroid hz.1
              have hnn : 0 ≤ z A := hp.1 ▸ hp.2.1 ∅ A (Finset.empty_subset A)
              have hle2 : z A ≤ 2 * (G'.numE : ℝ) := le_trans (hp.2.1 A Finset.univ (Finset.subset_univ A)) hz.2
              rw [sub_zero, abs_of_nonneg hnn]; exact hle2
            linarith
          exact lt_of_le_of_lt hle (hausdorffDist_lt_right hH)
        have hne_s : ({ d : ℝ | ∃ y ∈ (↑(F.image (fun q A => (q A : ℝ))) : Set (Finset (Fin (G'.numE + 1)) → ℝ)),
            d = supDist h y }).Nonempty := by
          obtain ⟨q₀, hq₀⟩ := hF_ne
          exact ⟨_, fun A => (q₀ A : ℝ), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩), rfl⟩
        obtain ⟨d, ⟨y, hy, rfl⟩, hd_lt⟩ := exists_lt_of_csInf_lt hne_s hlt
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, hqF, rfl⟩
        exact ⟨q, hqF, hd_lt⟩
      have hH2 : ∀ q ∈ F, ∃ h ∈ KmSlice (G'.numE + 1) (2 * (G'.numE : ℝ)),
          supDist (fun A => (q A : ℝ)) h < (ratOfQRep εQ : ℝ) / (ratOfQRep MQ : ℝ) := fun q hq =>
        hausdorffDist_exists_near_left F hF_ne (KmSlice (G'.numE + 1) (2 * (G'.numE : ℝ))) ⟨hStar, hhStar_mem⟩ hH hq
      have hsup_cast : ((F.sup' hF_ne (penalizedPhiQ G') : ℚ) : ℝ) =
          F.sup' hF_ne (fun q => penalizedPhi G' (fun A => (q A : ℝ))) := by
        have hmono : ∀ a b : ℚ, ((a ⊔ b : ℚ) : ℝ) = (a : ℝ) ⊔ (b : ℝ) := fun a b => Rat.cast_max a b
        rw [Finset.apply_sup'_eq_sup'_comp hF_ne (f := penalizedPhiQ G') (g := fun q : ℚ => (q : ℝ)) hmono]
        refine Finset.sup'_congr hF_ne rfl fun q _ => penalizedPhiQ_cast G' q
      rw [hsup_cast]
      have hmax_eq : penalizedMax G' = penalizedPhi G' hStar := by
        apply le_antisymm
        · refine csSup_le ⟨penalizedPhi G' hStar, hStar, hhStar_mem, rfl⟩ ?_
          rintro _ ⟨h, hh, rfl⟩; exact hhStar_max h hh
        · exact le_csSup ⟨penalizedPhi G' hStar, fun _ ⟨h, hh, heq⟩ => heq ▸ hhStar_max h hh⟩
            ⟨hStar, hhStar_mem, rfl⟩
      rw [hmax_eq, abs_lt]
      constructor
      · obtain ⟨q, hqF, hdist⟩ := hH1 hStar hhStar_mem
        have hlip := penalizedPhi_lipschitz_off_cone G' hhStar_mem (fun A => (q A : ℝ))
        unfold penalizedLipschitzConst at hlip
        rw [← hMR] at hlip
        have hmul : (ratOfQRep MQ : ℝ) * supDist hStar (fun A => (q A : ℝ)) < (ratOfQRep εQ : ℝ) :=
          (lt_div_iff₀' hMR_pos).mp hdist
        have hle_sup := Finset.le_sup' (f := fun q => penalizedPhi G' (fun A => (q A : ℝ))) hqF
        linarith [(abs_le.mp hlip).2]
      · rw [sub_lt_iff_lt_add, Finset.sup'_lt_iff]
        intro q hqF
        obtain ⟨h, hh, hdist⟩ := hH2 q hqF
        have hlip := penalizedPhi_lipschitz_off_cone G' hh (fun A => (q A : ℝ))
        unfold penalizedLipschitzConst at hlip
        rw [← hMR] at hlip
        rw [supDist_comm] at hdist
        have hmul : (ratOfQRep MQ : ℝ) * supDist h (fun A => (q A : ℝ)) < (ratOfQRep εQ : ℝ) :=
          (lt_div_iff₀' hMR_pos).mp hdist
        have hle_max := hhStar_max h hh
        linarith [(abs_le.mp hlip).1]

/-! ## 7. Assembled Theorem 3 (`thm:computability`) -/

/-- **Theorem 3 (`thm:computability`, Unconditional Uniform Computability Equivalence):**
Assuming Matúš's free-expansion theorem (`MatusFreeExpansion`), the four uniform computability
assertions `(WSNC-Approx)`, `(WSNC-2Tap)`, `(HC)`, and `(KT-10.2)` — each formalized with
`Computable` oracle/semidecider codes on canonical `ℕ`-encodings — are mutually equivalent via
explicit computable uniform reductions, and `Perfect-Approx` on two-source-tap simple DAGs
implies all four. -/
theorem theorem3_computability_equivalence (hMatus : MatusFreeExpansion) :
    (Nonempty WSNCApproxOracle → Nonempty WSNC2TapOracle) ∧
    (Nonempty WSNC2TapOracle → Nonempty MatroidCoRESemidecider) ∧
    (Nonempty MatroidCoRESemidecider → Nonempty HausdorffKmOracle) ∧
    (Nonempty HausdorffKmOracle → Nonempty WSNCApproxOracle) ∧
    (Nonempty Perfect2TapOracle → Nonempty MatroidCoRESemidecider) :=
  ⟨fun ⟨O⟩ => ⟨wsncApprox_to_2Tap O⟩,
   fun ⟨O⟩ => ⟨wsnc2Tap_to_kt102 O⟩,
   fun ⟨O⟩ => ⟨kt102_to_hc O hMatus⟩,
   fun ⟨O⟩ => ⟨hc_to_wsncApprox O⟩,
   fun ⟨O⟩ => ⟨perfect2Tap_to_kt102 O⟩⟩

/-! ## 8. Corollary 1 (`cor:undecidable`): Conditional Exact Undecidability at Threshold Four -/

/-- **Corollary 1 (`cor:undecidable`, Conditional Exact Undecidability at Threshold Four):**
Conditional on Yashfe's rank-3 matroid undecidability construction (`YashfeRank3Undecidability`):
1. For every instance `w` and every matroid `p ∈ hYashfe.family w`, the canonical executable
   simple DAG `G = matroidDAGExec p.2.deleteLoops` has two disjoint source-edge wiretap sets of
   fixed size `4`, satisfies the promise `C_s^p(G) ≤ C_s^w(G) ≤ 4`, satisfies
   `encodeDAG G = matroidToDAGCode (encodeMatroid p)`, and satisfies
   `C_s^w(G) = 4 ↔ C_s^p(G) = 4 ↔ p.2.IsAlmostEntropic`.
2. For both `C_s = C_s^w` and `C_s = C_s^p`, there is no single-DAG computable decider
   `dec : ℕ → Bool` acting on `encodeDAG G` that decides `C_s(G) = 4` on promise-4 two-tap
   simple DAGs (and likewise no computable decider on finite families via `hYashfe.encodeFamily`). -/
theorem corollary1_conditional_undecidable (hYashfe : YashfeRank3Undecidability) :
    (∀ w, ∀ p ∈ hYashfe.family w,
      let G := matroidDAGExec p.2.deleteLoops
      G.IsSimple ∧
      (∃ Z₁ Z₂, G.wiretaps = {Z₁, Z₂} ∧
        Z₁ ⊆ G.outEdges G.source ∧ Z₂ ⊆ G.outEdges G.source ∧
        Disjoint Z₁ Z₂ ∧ Z₁.card = 4 ∧ Z₂.card = 4) ∧
      perfectSecrecyCap G ≤ weakSecrecyCap G ∧
      weakSecrecyCap G ≤ 4 ∧
      encodeDAG G = matroidToDAGCode (encodeMatroid p) ∧
      (weakSecrecyCap G = 4 ↔ p.2.IsAlmostEntropic) ∧
      (perfectSecrecyCap G = 4 ↔ p.2.IsAlmostEntropic)) ∧
    (¬ ∃ dec : ℕ → Bool, Computable dec ∧
      ∀ G : WiretapDAG, G.IsSimple →
        (∃ Z₁ Z₂, G.wiretaps = {Z₁, Z₂} ∧
          Z₁ ⊆ G.outEdges G.source ∧ Z₂ ⊆ G.outEdges G.source ∧
          Disjoint Z₁ Z₂ ∧ Z₁.card = 4 ∧ Z₂.card = 4) →
        weakSecrecyCap G ≤ 4 →
        (weakSecrecyCap G = 4 ↔ dec (encodeDAG G) = true)) ∧
    (¬ ∃ dec : ℕ → Bool, Computable dec ∧
      ∀ G : WiretapDAG, G.IsSimple →
        (∃ Z₁ Z₂, G.wiretaps = {Z₁, Z₂} ∧
          Z₁ ⊆ G.outEdges G.source ∧ Z₂ ⊆ G.outEdges G.source ∧
          Disjoint Z₁ Z₂ ∧ Z₁.card = 4 ∧ Z₂.card = 4) →
        perfectSecrecyCap G ≤ 4 →
        (perfectSecrecyCap G = 4 ↔ dec (encodeDAG G) = true)) ∧
    (¬ ∃ code : ℕ → Bool, Computable code ∧
      ∀ w, (∃ p ∈ hYashfe.family w, weakSecrecyCap (matroidDAGExec p.2.deleteLoops) = 4) ↔
        code (hYashfe.encodeFamily w) = true) ∧
    (¬ ∃ code : ℕ → Bool, Computable code ∧
      ∀ w, (∃ p ∈ hYashfe.family w, perfectSecrecyCap (matroidDAGExec p.2.deleteLoops) = 4) ↔
        code (hYashfe.encodeFamily w) = true) := by
  have hpart1 : ∀ w, ∀ p ∈ hYashfe.family w,
      let G := matroidDAGExec p.2.deleteLoops
      G.IsSimple ∧
      (∃ Z₁ Z₂, G.wiretaps = {Z₁, Z₂} ∧
        Z₁ ⊆ G.outEdges G.source ∧ Z₂ ⊆ G.outEdges G.source ∧
        Disjoint Z₁ Z₂ ∧ Z₁.card = 4 ∧ Z₂.card = 4) ∧
      perfectSecrecyCap G ≤ weakSecrecyCap G ∧
      weakSecrecyCap G ≤ 4 ∧
      encodeDAG G = matroidToDAGCode (encodeMatroid p) ∧
      (weakSecrecyCap G = 4 ↔ p.2.IsAlmostEntropic) ∧
      (perfectSecrecyCap G = 4 ↔ p.2.IsAlmostEntropic) := by
    intro w p hp
    have hr3 : p.2.totalRank = 3 := hYashfe.family_rank3 w p hp
    have hr3' : p.2.deleteLoops.totalRank = 3 := by
      rw [FiniteMatroid.deleteLoops_totalRank, hr3]
    have hLoopless : p.2.deleteLoops.IsLoopless := p.2.deleteLoops_isLoopless
    have hr_pos : 1 ≤ p.2.deleteLoops.totalRank := by omega
    have hsand := theorem2_matroid_sandwich p.2.deleteLoops hLoopless hr_pos
    dsimp only at hsand
    have hL4 : ((p.2.deleteLoops.totalRank : ℝ) + 1) = 4 := by rw [hr3']; norm_num
    rw [hL4] at hsand
    have hiso := matroidDAGExec_iso p.2.deleteLoops
    have hw_iso : weakSecrecyCap (matroidDAGExec p.2.deleteLoops) = weakSecrecyCap (matroidDAG p.2.deleteLoops) :=
      hiso.weakSecrecyCap_eq
    have hp_iso : perfectSecrecyCap (matroidDAGExec p.2.deleteLoops) = perfectSecrecyCap (matroidDAG p.2.deleteLoops) :=
      hiso.perfectSecrecyCap_eq
    have h2tap := matroidDAG_two_source_taps p.2.deleteLoops
    dsimp only at h2tap
    have h2tap_exec : ∃ Z₁ Z₂, (matroidDAGExec p.2.deleteLoops).wiretaps = {Z₁, Z₂} ∧
        Z₁ ⊆ (matroidDAGExec p.2.deleteLoops).outEdges (matroidDAGExec p.2.deleteLoops).source ∧
        Z₂ ⊆ (matroidDAGExec p.2.deleteLoops).outEdges (matroidDAGExec p.2.deleteLoops).source ∧
        Disjoint Z₁ Z₂ ∧ Z₁.card = 4 ∧ Z₂.card = 4 := by
      let i := hiso.symm
      let Z₁ : Finset (Fin (matroidDAG p.2.deleteLoops).numE) := matroidTap p.2.deleteLoops false
      let Z₂ : Finset (Fin (matroidDAG p.2.deleteLoops).numE) := matroidTap p.2.deleteLoops true
      have hwt : (matroidDAG p.2.deleteLoops).wiretaps = {Z₁, Z₂} := h2tap.1
      have hsub1 : Z₁ ⊆ (matroidDAG p.2.deleteLoops).outEdges (matroidDAG p.2.deleteLoops).source := h2tap.2.1
      have hsub2 : Z₂ ⊆ (matroidDAG p.2.deleteLoops).outEdges (matroidDAG p.2.deleteLoops).source := h2tap.2.2.1
      have hdisj : Disjoint Z₁ Z₂ := h2tap.2.2.2.1
      have hc1 : Z₁.card = 4 := h2tap.2.2.2.2.1.trans (by rw [hr3'])
      have hc2 : Z₂.card = 4 := h2tap.2.2.2.2.2.trans (by rw [hr3'])
      refine ⟨Z₁.map i.eEquiv.toEmbedding, Z₂.map i.eEquiv.toEmbedding, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← i.map_wiretaps, hwt, Finset.image_insert, Finset.image_singleton]
      · intro e he
        rcases Finset.mem_map.mp he with ⟨e₁, he₁, rfl⟩
        have hsrc : (matroidDAG p.2.deleteLoops).tail e₁ = (matroidDAG p.2.deleteLoops).source := by
          have := hsub1 he₁; unfold WiretapDAG.outEdges at this; exact (Finset.mem_filter.mp this).2
        simp only [WiretapDAG.outEdges, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
        rw [← i.map_tail, hsrc, i.map_source]
      · intro e he
        rcases Finset.mem_map.mp he with ⟨e₁, he₁, rfl⟩
        have hsrc : (matroidDAG p.2.deleteLoops).tail e₁ = (matroidDAG p.2.deleteLoops).source := by
          have := hsub2 he₁; unfold WiretapDAG.outEdges at this; exact (Finset.mem_filter.mp this).2
        simp only [WiretapDAG.outEdges, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
        rw [← i.map_tail, hsrc, i.map_source]
      · rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_map.mp he1 with ⟨e₁, h1, rfl⟩
        rcases Finset.mem_map.mp he2 with ⟨e₂, h2, heq⟩
        have : e₁ = e₂ := i.eEquiv.injective heq.symm
        subst this; exact Finset.disjoint_left.mp hdisj h1 h2
      · rw [Finset.card_map, hc1]
      · rw [Finset.card_map, hc2]
    have hd_nn : 0 ≤ p.2.deleteLoops.distToKm := p.2.deleteLoops.exists_nearest_in_Km.1
    have hw_le4 : weakSecrecyCap (matroidDAGExec p.2.deleteLoops) ≤ 4 := by
      rw [hw_iso]
      have : 0 ≤ p.2.deleteLoops.distToKm / (14 * (p.2.nonLoops.card : ℝ)) := by positivity
      linarith [hsand.1.1]
    refine ⟨hiso.isSimple_iff.mpr (matroidDAG_isSimple _), h2tap_exec,
      by rw [hp_iso, hw_iso]; linarith [hsand.1.2.1], hw_le4,
      (matroidToDAGCode_encodeMatroid p.2).symm,
      (by rw [hw_iso]; exact hsand.2.1.trans p.2.deleteLoops_almostEntropic_iff),
      (by rw [hp_iso]; exact hsand.2.2.trans p.2.deleteLoops_almostEntropic_iff)⟩
  refine ⟨hpart1, ?_, ?_, ?_, ?_⟩
  · -- Single-DAG computable decider impossibility for weakSecrecyCap via encodeDAG pullback
    rintro ⟨dec, hdec_comp, hdec_spec⟩
    have hprob : IsDecidablePred hYashfe.prob := by
      have hpull := hYashfe.pullback_from_element (fun p => p.2.IsAlmostEntropic)
        (fun mCode => dec (matroidToDAGCode mCode))
        (hdec_comp.comp computable_matroidToDAGCode) fun w p hp => by
          obtain ⟨hS, h2, _, hw4, henc, hwiff, _⟩ := hpart1 w p hp
          rw [← hwiff, hdec_spec _ hS h2 hw4, henc]
      obtain ⟨f, hf, hiff⟩ := hpull
      exact ⟨f, hf, fun w => (hYashfe.family_iff w).trans (hiff w)⟩
    exact hYashfe.prob_undecidable hprob
  · -- Single-DAG computable decider impossibility for perfectSecrecyCap via encodeDAG pullback
    rintro ⟨dec, hdec_comp, hdec_spec⟩
    have hprob : IsDecidablePred hYashfe.prob := by
      have hpull := hYashfe.pullback_from_element (fun p => p.2.IsAlmostEntropic)
        (fun mCode => dec (matroidToDAGCode mCode))
        (hdec_comp.comp computable_matroidToDAGCode) fun w p hp => by
          obtain ⟨hS, h2, hpw, hw4, henc, _, hpiff⟩ := hpart1 w p hp
          rw [← hpiff, hdec_spec _ hS h2 (le_trans hpw hw4), henc]
      obtain ⟨f, hf, hiff⟩ := hpull
      exact ⟨f, hf, fun w => (hYashfe.family_iff w).trans (hiff w)⟩
    exact hYashfe.prob_undecidable hprob
  · -- Family-level decider impossibility for weakSecrecyCap
    intro hdec
    have hprob : IsDecidablePred hYashfe.prob := by
      have h1 := hYashfe.pullback_computable
        (fun p => weakSecrecyCap (matroidDAGExec p.2.deleteLoops) = 4) hdec
      obtain ⟨f, hf, hiff⟩ := h1
      refine ⟨f, hf, fun w => ?_⟩
      rw [hYashfe.family_iff w, ← hiff w]
      constructor
      · rintro ⟨p, hp, hAE⟩
        exact ⟨p, hp, (hpart1 w p hp).2.2.2.2.2.1.mpr hAE⟩
      · rintro ⟨p, hp, h4⟩
        exact ⟨p, hp, (hpart1 w p hp).2.2.2.2.2.1.mp h4⟩
    exact hYashfe.prob_undecidable hprob
  · -- Family-level decider impossibility for perfectSecrecyCap
    intro hdec
    have hprob : IsDecidablePred hYashfe.prob := by
      have h1 := hYashfe.pullback_computable
        (fun p => perfectSecrecyCap (matroidDAGExec p.2.deleteLoops) = 4) hdec
      obtain ⟨f, hf, hiff⟩ := h1
      refine ⟨f, hf, fun w => ?_⟩
      rw [hYashfe.family_iff w, ← hiff w]
      constructor
      · rintro ⟨p, hp, hAE⟩
        exact ⟨p, hp, (hpart1 w p hp).2.2.2.2.2.2.mpr hAE⟩
      · rintro ⟨p, hp, h4⟩
        exact ⟨p, hp, (hpart1 w p hp).2.2.2.2.2.2.mp h4⟩
    exact hYashfe.prob_undecidable hprob

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
