import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseMain

/-!
# Asymptotic Limit for Proposition 1 (`prop:twophase`)

Combines `phase2_converse_given_prefix`, Chebyshev concentration (`chebyshev_countPred`),
the Phase-1 factorization (`prob_phase1_firstRec_le`), and the incomplete-Phase-1 error bound
(`prob_not_phase1Done_le`) to prove Proposition 1 (`prop_two_phase_converse`):
if a sequence of two-phase codes achieves rates `R ≥ 0` with vanishing error probability,
then `Ψ(R) ≤ 1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

section TypicalPrefixAveraging

/-- Dependent pair `(n1, h)` representing a candidate Phase-1 erasure prefix of length `n1 ≤ n`. -/
abbrev PrefixPair (n : ℕ) := Σ n1 : Fin (n + 1), (Fin n1.1 → Finset (Fin 4))

/-- Extract the Phase-1 prefix `PrefixPair n` from an erasure sequence `E` with `phase1Done M E`. -/
def extractPrefix (M : ℕ) {n : ℕ} (E : Fin n → Finset (Fin 4)) : PrefixPair n :=
  ⟨⟨phase1Len M E, Nat.lt_succ_of_le (phase1Len_le M E)⟩,
   fun i => E ⟨i.1, lt_of_lt_of_le i.2 (phase1Len_le M E)⟩⟩

/-- Extract the Phase-2 suffix from `E` after `phase1Len M E`. -/
def extractSuffix (M : ℕ) {n : ℕ} (E : Fin n → Finset (Fin 4)) :
    Fin (n - phase1Len M E) → Finset (Fin 4) :=
  fun j => E ⟨phase1Len M E + j.1, by have := phase1Len_le M E; omega⟩

lemma extractPrefix_isPhase1Prefix (M : ℕ) {n : ℕ} (E : Fin n → Finset (Fin 4))
    (hdone : phase1Done M E) :
    isPhase1Prefix M (extractPrefix M E).2 := by
  unfold isPhase1Prefix extractPrefix
  dsimp only
  by_cases hM : M = 0
  · subst hM
    have hlen0 : phase1Len 0 E = 0 := by simp [phase1Len]
    refine ⟨?_, fun _ => hlen0, fun h => absurd h (lt_irrefl 0)⟩
    unfold nonemptySlots
    simp [hlen0]
  · have hMp : 0 < M := Nat.pos_of_ne_zero hM
    have hcond : 0 < M ∧ M ≤ (nonemptySlots E).length := ⟨hMp, hdone⟩
    let n1 := phase1Len M E
    have hn1_eq : n1 = ((nonemptySlots E)[M - 1]'(by omega)).1 + 1 := by
      dsimp only [n1]; unfold phase1Len; rw [dif_pos hcond]
    have hn1_pos : 0 < n1 := by omega
    have hlast_slot : ((nonemptySlots E)[M - 1]'(by omega)).1 = n1 - 1 := by omega
    have hlast_ne : (E ⟨n1 - 1, lt_of_lt_of_le (by omega) (phase1Len_le M E)⟩).Nonempty := by
      have hmem : (nonemptySlots E)[M - 1]'(by omega) ∈ nonemptySlots E := List.getElem_mem _
      unfold nonemptySlots at hmem; rw [List.mem_filter] at hmem
      have hEq : (⟨n1 - 1, lt_of_lt_of_le (by omega) (phase1Len_le M E)⟩ : Fin n) =
          (nonemptySlots E)[M - 1]'(by omega) := Fin.ext hlast_slot.symm
      rw [hEq]; exact of_decide_eq_true hmem.2
    refine ⟨?_, fun h => absurd h hM, fun _ => ⟨hn1_pos, hlast_ne⟩⟩
    -- Count nonempty slots in `0..n1-1`: equals `M`!
    rw [nonemptySlots_length]
    unfold countPred
    have hsorted : (nonemptySlots E).Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
    have hnd : (nonemptySlots E).Nodup := (List.nodup_finRange n).filter _
    symm
    conv_lhs => rw [← Fintype.card_fin M, ← Finset.card_univ]
    refine Finset.card_bij (fun (j : Fin M) _ =>
      (⟨((nonemptySlots E)[j.1]'(lt_of_lt_of_le j.2 hdone)).1, by
        by_cases hj : j.1 = M - 1
        · have hget : (nonemptySlots E)[j.1]'(lt_of_lt_of_le j.2 hdone) = (nonemptySlots E)[M - 1]'(by omega) := by
            congr 1
          rw [hget]; omega
        · have hlt := List.pairwise_iff_getElem.mp hsorted j.1 (M - 1)
            (lt_of_lt_of_le j.2 hdone) (by omega) (by omega)
          have : ((nonemptySlots E)[j.1]'(lt_of_lt_of_le j.2 hdone)).1 <
              ((nonemptySlots E)[M - 1]'(by omega)).1 := hlt
          omega⟩ : Fin n1)) ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_filter]
      have hmem : (nonemptySlots E)[j.1]'(lt_of_lt_of_le j.2 hdone) ∈ nonemptySlots E := List.getElem_mem _
      unfold nonemptySlots at hmem; rw [List.mem_filter] at hmem
      refine ⟨Finset.mem_univ _, ?_⟩
      exact of_decide_eq_true hmem.2
    · intro j₁ _ j₂ _ hEq
      have hval : ((nonemptySlots E)[j₁.1]'(lt_of_lt_of_le j₁.2 hdone)).1 =
          ((nonemptySlots E)[j₂.1]'(lt_of_lt_of_le j₂.2 hdone)).1 := by simpa using congrArg Fin.val hEq
      have hfin : (nonemptySlots E)[j₁.1]'(lt_of_lt_of_le j₁.2 hdone) =
          (nonemptySlots E)[j₂.1]'(lt_of_lt_of_le j₂.2 hdone) := Fin.ext hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hfin)
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hmem : (⟨i.1, lt_of_lt_of_le i.2 (phase1Len_le M E)⟩ : Fin n) ∈ nonemptySlots E := by
        unfold nonemptySlots; rw [List.mem_filter]; exact ⟨List.mem_finRange _, decide_eq_true hi.2⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
      have hidx_le : idx < M := by
        by_contra hge
        have hlt_idx : M - 1 < idx := by omega
        have hlt_val := List.pairwise_iff_getElem.mp hsorted (M - 1) idx (by omega) hidx_lt hlt_idx
        rw [hidx_eq] at hlt_val
        have : n1 - 1 < i.1 := by
          have h1 : ((nonemptySlots E)[M - 1]'(by omega)).1 < i.1 := hlt_val
          omega
        omega
      refine ⟨⟨idx, hidx_le⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simpa using congrArg Fin.val hidx_eq

lemma concatE_extract {M n : ℕ} (E : Fin n → Finset (Fin 4)) :
    concatE (phase1Len_le M E) (extractPrefix M E).2 (extractSuffix M E) = E := by
  funext t
  unfold concatE extractPrefix extractSuffix
  dsimp only
  split_ifs with ht
  · rfl
  · congr 1; ext; dsimp; omega

/-- Sum over all `E` with `phase1Done M E` equals the double sum over valid prefixes `p`
and Phase-2 suffixes `E2`. -/
lemma sum_phase1Done_eq_prefix_suffix (M n : ℕ) (f : (Fin n → Finset (Fin 4)) → ℝ) :
    (∑ E : Fin n → Finset (Fin 4), if phase1Done M E then f E else 0) =
    ∑ p ∈ Finset.univ.filter (fun p : PrefixPair n => isPhase1Prefix M p.2),
      ∑ E2 : Fin (n - p.1.1) → Finset (Fin 4), f (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2) := by
  classical
  let validP := Finset.univ.filter (fun p : PrefixPair n => isPhase1Prefix M p.2)
  let validE := Finset.univ.filter (fun E : Fin n → Finset (Fin 4) => phase1Done M E)
  have hfilt : (∑ E : Fin n → Finset (Fin 4), if phase1Done M E then f E else 0) =
      ∑ E ∈ validE, f E := by
    dsimp only [validE]; rw [Finset.sum_filter]
  rw [hfilt]
  rw [← Finset.sum_fiberwise_of_maps_to (g := extractPrefix M) (t := validP) (fun E hE => by
    rw [Finset.mem_filter] at hE ⊢
    exact ⟨Finset.mem_univ _, extractPrefix_isPhase1Prefix M E hE.2⟩)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : isPhase1Prefix M p.2 := (Finset.mem_filter.mp hp).2
  symm
  refine Finset.sum_bij (fun E2 _ => concatE (Nat.le_of_lt_succ p.1.2) p.2 E2) ?_ ?_ ?_ ?_
  · intro E2 _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, phase1Done_concatE (Nat.le_of_lt_succ p.1.2) hpp E2⟩, ?_⟩
    have hlen := phase1Len_concatE (Nat.le_of_lt_succ p.1.2) hpp E2
    cases p with
    | mk n1 h =>
      unfold extractPrefix
      refine Sigma.ext (Fin.ext hlen) ?_
      dsimp only
      refine Function.hfunext (by rw [hlen]) fun i₁ i₂ hi => ?_
      have hval : i₁.1 = i₂.1 := (Fin.heq_ext_iff hlen).mp hi
      have hlt : i₁.1 < n1.1 := by rw [hval]; exact i₂.2
      simp [concatE, hlt, hval]
  · intro E2a _ E2b _ hEq
    funext j
    have h1 := congrFun hEq ⟨p.1.1 + j.1, by have := Nat.le_of_lt_succ p.1.2; omega⟩
    have hnot : ¬ (p.1.1 + j.1 < p.1.1) := by omega
    simpa [concatE, hnot] using h1
  · intro E hE
    rw [Finset.mem_filter] at hE
    have hEqP : extractPrefix M E = p := hE.2
    have hlen : phase1Len M E = p.1.1 := by
      have := congrArg (fun q : PrefixPair n => q.1.1) hEqP
      simpa [extractPrefix] using this
    refine ⟨fun j => E ⟨p.1.1 + j.1, by have := Nat.le_of_lt_succ p.1.2; omega⟩, Finset.mem_univ _, ?_⟩
    funext t
    unfold concatE
    split_ifs with ht
    · have : p.2 ⟨t.1, ht⟩ = E t := by
        cases p with
        | mk n1 h =>
          have h1 : (extractPrefix M E).1 = n1 := congrArg Sigma.fst hEqP
          have hheq : HEq (extractPrefix M E).2 h := by rw [hEqP]
          cases h1
          have h2 : (extractPrefix M E).2 = h := eq_of_heq hheq
          rw [← h2]; rfl
      exact this
    · exact congrArg E (Fin.ext (by dsimp only; have ht' : p.1.1 ≤ t.1 := Nat.le_of_not_lt ht; omega))
  · intro E2 _; rfl

open Classical in
private lemma estErrorProb_map_eq' {α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    (μ : ProbDist α') (f : α' → β' × γ') (d : γ' → β') :
    estErrorProb (μ.map f) d = ∑ a : α', if d (f a).2 ≠ (f a).1 then μ.pmf a else 0 := by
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

/-- Summing `(iidDist P p.1.1).pmf p.2 * condErrGivenPrefix ... p.2 k` over any subset `T` of
valid prefixes is bounded by `twoPhaseRecvErr P code k`. -/
lemma sum_prefix_condErr_le.{u} {Fq : Type u} [Fintype Fq] [Nonempty Fq]
    {n : ℕ} {m : Fin 4 → ℕ} (P : ReceptionLaw 4) (code : TwoPhaseCode Fq n m)
    (T : Finset (PrefixPair n))
    (hT : ∀ p ∈ T, isPhase1Prefix (Mtot m) p.2) (k : Fin 4) :
    (∑ p ∈ T, (iidDist P p.1.1).pmf p.2 *
      condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 k) ≤
      twoPhaseRecvErr P code k := by
  classical
  -- Prove for a generic `(Mproj, dec)` pair.
  have hgen : ∀ {Y : Type u} [Fintype Y]
      (Mproj : Msg4 Fq m → Y)
      (dec : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → Y),
      (∑ p ∈ T, (iidDist P p.1.1).pmf p.2 *
        estErrorProb (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P (n - p.1.1))).map
          fun q => (Mproj q.1, (twoPhaseObs code k q.1 (concatE (Nat.le_of_lt_succ p.1.2) p.2 q.2),
            concatE (Nat.le_of_lt_succ p.1.2) p.2 q.2)))
          (fun o => dec o.1 o.2)) ≤
      estErrorProb (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).map
        fun q => (Mproj q.1, (twoPhaseObs code k q.1 q.2, q.2)))
        (fun o => dec o.1 o.2) := by
    intro Y _ Mproj dec
    simp_rw [estErrorProb_map_eq']
    -- Rewrite each term as a sum over `E2` of `(iidDist P n).pmf (concatE ... p.2 E2) * err(concatE ...)`.
    let errE (E : Fin n → Finset (Fin 4)) : ℝ :=
      ∑ M : Msg4 Fq m, if dec (twoPhaseObs code k M E) E ≠ Mproj M then
        (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0
    have hRHS : (∑ q : Msg4 Fq m × (Fin n → Finset (Fin 4)),
        if dec (twoPhaseObs code k q.1 q.2) q.2 ≠ Mproj q.1 then
          ((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).pmf q else 0) =
        ∑ E : Fin n → Finset (Fin 4), (iidDist P n).pmf E * errE E := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun E _ => ?_
      dsimp only [errE]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by unfold ProbDist.prod; dsimp only; split_ifs <;> ring
    have hLHS : ∀ p ∈ T,
        (iidDist P p.1.1).pmf p.2 *
          (∑ q : Msg4 Fq m × (Fin (n - p.1.1) → Finset (Fin 4)),
            if dec (twoPhaseObs code k q.1 (concatE (Nat.le_of_lt_succ p.1.2) p.2 q.2))
                (concatE (Nat.le_of_lt_succ p.1.2) p.2 q.2) ≠ Mproj q.1 then
              ((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P (n - p.1.1))).pmf q else 0) =
        ∑ E2 : Fin (n - p.1.1) → Finset (Fin 4),
          (iidDist P n).pmf (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2) *
            errE (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2) := by
      intro p _
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun E2 _ => ?_
      rw [iidDist_concatE P (Nat.le_of_lt_succ p.1.2) p.2 E2]
      dsimp only [errE]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by unfold ProbDist.prod; dsimp only; split_ifs <;> ring
    rw [hRHS, Finset.sum_congr rfl hLHS]
    have hsub : T ⊆ Finset.univ.filter (fun p : PrefixPair n => isPhase1Prefix (Mtot m) p.2) :=
      fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT p hp⟩
    have hnn : ∀ E : Fin n → Finset (Fin 4), 0 ≤ (iidDist P n).pmf E * errE E := fun E =>
      mul_nonneg ((iidDist P n).nonneg E) (Finset.sum_nonneg fun M _ => by
        split_ifs
        · exact (ProbDist.uniform (α := Msg4 Fq m)).nonneg M
        · exact le_rfl)
    calc ∑ p ∈ T, ∑ E2 : Fin (n - p.1.1) → Finset (Fin 4),
            (iidDist P n).pmf (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2) *
              errE (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2)
        ≤ ∑ p ∈ Finset.univ.filter (fun p : PrefixPair n => isPhase1Prefix (Mtot m) p.2),
            ∑ E2 : Fin (n - p.1.1) → Finset (Fin 4),
              (iidDist P n).pmf (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2) *
                errE (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
            Finset.sum_nonneg fun E2 _ => hnn _
      _ = ∑ E : Fin n → Finset (Fin 4),
            if phase1Done (Mtot m) E then (iidDist P n).pmf E * errE E else 0 :=
          (sum_phase1Done_eq_prefix_suffix (Mtot m) n (fun E => (iidDist P n).pmf E * errE E)).symm
      _ ≤ ∑ E : Fin n → Finset (Fin 4), (iidDist P n).pmf E * errE E :=
          Finset.sum_le_sum fun E _ => by split_ifs <;> [exact le_rfl; exact hnn E]
  fin_cases k
  · exact hgen (fun M => M.1) code.dec0
  · exact hgen (fun M => M.2.1) code.dec1
  · exact hgen (fun M => M.2.2.1) code.dec2
  · exact hgen (fun M => M.2.2.2) code.dec3

/-- Algebraic identity: sum of `qRate P R i S` over nonempty `S` not containing `i` equals `c3Term` / `c4Term`. -/
lemma sum_qRate_not_mem (P : ReceptionLaw 4) (hpU : 0 < pRec P Finset.univ)
    (R : Fin 4 → ℝ) (i : Fin 4) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∉ S), qRate P R i S) =
      (1 - pRec P {i} / pRec P Finset.univ) * R i := by
  unfold qRate
  have hsum : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∉ S), P.pmf S) =
      pRec P Finset.univ - pRec P {i} := by
    have h1 : pRec P Finset.univ =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty), P.pmf S := by
      unfold pRec
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp [Finset.inter_univ]
    have h2 : pRec P {i} =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∈ S), P.pmf S := by
      unfold pRec
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨x, hx⟩; rw [Finset.mem_inter, Finset.mem_singleton] at hx
        exact ⟨⟨x, hx.1⟩, hx.2 ▸ hx.1⟩
      · intro ⟨_, hi⟩; exact ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_singleton_self i⟩⟩
    rw [h1, h2]
    have hunion : Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty) =
        Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∉ S) ∪
        Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∈ S) := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint
        (Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∉ S))
        (Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∈ S)) := by
      rw [Finset.disjoint_filter]; intro S _ h1 h2; exact h1.2 h2.2
    rw [hunion, Finset.sum_union hdisj]; ring
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∉ S), P.pmf S * R i / pRec P Finset.univ
      = (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∉ S), P.pmf S) * R i /
          pRec P Finset.univ := by
        rw [Finset.sum_mul, Finset.sum_div]
    _ = (pRec P Finset.univ - pRec P {i}) * R i / pRec P Finset.univ := by rw [hsum]
    _ = (1 - pRec P {i} / pRec P Finset.univ) * R i := by field_simp [ne_of_gt hpU]

set_option maxHeartbeats 4000000 in
/-- **Proposition 1 (`prop:twophase`)**: If a sequence of two-phase codes over `Fq` (`2 ≤ |Fq|`)
for a four-receiver erasure broadcast channel `P` with `p(k) > 0` for all `k` achieves rates
`R ≥ 0` with vanishing error probability, then `Ψ(R) ≤ 1`. -/
theorem prop_two_phase_converse {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw 4) (hp : ∀ k : Fin 4, 0 < pRec P {k})
    (R : Fin 4 → ℝ) (hR : ∀ k : Fin 4, 0 ≤ R k)
    (nSeq : ℕ → ℕ) (mSeq : ℕ → Fin 4 → ℕ)
    (codeSeq : ∀ j, TwoPhaseCode Fq (nSeq j) (mSeq j))
    (hn_top : ∀ N : ℕ, ∃ J, ∀ j ≥ J, N ≤ nSeq j)
    (hrate : ∀ ε > 0, ∃ J, ∀ j ≥ J, ∀ k : Fin 4, |(mSeq j k : ℝ) / (nSeq j : ℝ) - R k| ≤ ε)
    (herr : ∀ ε > 0, ∃ J, ∀ j ≥ J,
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      twoPhaseErrorProb P (codeSeq j) ≤ ε) :
    Psi P R ≤ 1 := by
  classical
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  have hp0 : 0 < pRec P {0} := hp 0
  have hp1 : 0 < pRec P {1} := hp 1
  have hp2 : 0 < pRec P {2} := hp 2
  have hp3 : 0 < pRec P {3} := hp 3
  have hp12 : 0 < pRec P {1, 2} := lt_of_lt_of_le hp2 (pRec_mono P (by decide))
  have hp13 : 0 < pRec P {1, 3} := lt_of_lt_of_le hp3 (pRec_mono P (by decide))
  have hp123 : 0 < pRec P {1, 2, 3} := lt_of_lt_of_le hp2 (pRec_mono P (by decide))
  have hp012 : 0 < pRec P {0, 1, 2} := lt_of_lt_of_le hp2 (pRec_mono P (by decide))
  have hp013 : 0 < pRec P {0, 1, 3} := lt_of_lt_of_le hp3 (pRec_mono P (by decide))
  have hpU : 0 < pRec P Finset.univ := lt_of_lt_of_le hp2 (pRec_mono P (Finset.subset_univ _))
  have hD : 0 < D4 P := D4_pos P hp2 hp3
  -- Trivial case: `R = 0`.
  by_cases hRsum : R 0 + R 1 + R 2 + R 3 = 0
  · have hRz : ∀ k : Fin 4, R k = 0 := fun k => by
      fin_cases k <;> dsimp <;> linarith [hR 0, hR 1, hR 2, hR 3]
    have hPsi0 : Psi P R = 0 := by
      unfold Psi c3Term c4Term bTerm Phi1 Phi2 qRate
      simp [hRz 0, hRz 1, hRz 2, hRz 3]
    linarith
  have hRsum_pos : 0 < R 0 + R 1 + R 2 + R 3 :=
    lt_of_le_of_ne (by linarith [hR 0, hR 1, hR 2, hR 3]) (Ne.symm hRsum)
  -- It suffices to show `Psi P R ≤ 1 + C * η` for every `η > 0`, where `C > 0` depends only on `P`.
  let Cη : ℝ := 2 + 7 * (pRec P {1, 2} / (D4 P * pRec P {2})) +
    7 * (pRec P {1, 3} / (D4 P * pRec P {3})) + 8 / D4 P
  have hCη_pos : 0 < Cη := by dsimp only [Cη]; positivity
  suffices hη : ∀ η : ℝ, 0 < η → Psi P R ≤ 1 + Cη * η by
    by_contra hgt
    push_neg at hgt
    have hpos : 0 < (Psi P R - 1) / (2 * Cη) := by positivity
    have hle := hη ((Psi P R - 1) / (2 * Cη)) hpos
    have hmul : Cη * ((Psi P R - 1) / (2 * Cη)) = (Psi P R - 1) / 2 := by
      field_simp [ne_of_gt hCη_pos]
    linarith
  intro η hη_pos
  -- Choose `j` large enough so that:
  -- (1) `nSeq j` is large, (2) rates are within `δ_r`, (3) error probability is tiny,
  -- (4) `Pr[Tset j] ≥ 1/2`, and (5) averaged Fano slack / `(Pr[Tset j] * nSeq j) ≤ η`.
  let Cslack : ℝ :=
    (1 / D4 P) * (1 + pRec P {1} / pRec P {1, 2} + pRec P {1} / pRec P {1, 3}) +
    (1 / D4 P) + pRec P {1, 2} / (D4 P * pRec P {2}) + pRec P {1, 3} / (D4 P * pRec P {3})
  have hCslack_pos : 0 < Cslack := by dsimp only [Cslack]; positivity
  let Rsum := R 0 + R 1 + R 2 + R 3
  -- Rate tolerance `δr`: small enough for both Phase-1 length and `Q_{i|S}` concentration.
  let δr : ℝ := min (min (η * pRec P Finset.univ / 16) (η / 8)) (min (Rsum / 8) 1)
  have hδr_pos : 0 < δr := by
    dsimp only [δr]; exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) zero_lt_one)
  -- Error tolerance `δε`:
  let δε : ℝ := min (1 / 12) (η / (16 * Cslack * (Rsum + 4)))
  have hδε_pos : 0 < δε := lt_min (by norm_num) (by positivity)
  -- Blocklength threshold `N0`:
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (max (24 / (η * pRec P Finset.univ / 4) ^ 2)
    (1440 * (Rsum + 4) / (η / 2) ^ 2))
    (max (4 * Cslack / η) (max (16 / (η * pRec P Finset.univ)) 1)))
  obtain ⟨J1, hJ1⟩ := hn_top N0
  obtain ⟨J2, hJ2⟩ := hrate δr hδr_pos
  obtain ⟨J3, hJ3⟩ := herr δε hδε_pos
  let j := max J1 (max J2 J3)
  have hj1 : J1 ≤ j := le_max_left _ _
  have hj2 : J2 ≤ j := le_trans (le_max_left _ _) (le_max_right _ _)
  have hj3 : J3 ≤ j := le_trans (le_max_right _ _) (le_max_right _ _)
  let n := nSeq j
  let m := mSeq j
  let code := codeSeq j
  have hn_ge : N0 ≤ n := hJ1 j hj1
  have hn_pos : 0 < n := by
    have h1 : (1 : ℝ) < (N0 : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN0
    have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have : (1 : ℝ) < (n : ℝ) := lt_of_lt_of_le h1 h2
    exact_mod_cast (lt_trans zero_lt_one this)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hrate_j : ∀ k : Fin 4, |(m k : ℝ) / (n : ℝ) - R k| ≤ δr := hJ2 j hj2
  have herr_j : twoPhaseErrorProb P code ≤ δε := hJ3 j hj3
  -- Bound `m k` in terms of `n * R k ± δr * n`:
  have hm_lo : ∀ k : Fin 4, (n : ℝ) * (R k - δr) ≤ (m k : ℝ) := fun k => by
    have h := (abs_le.mp (hrate_j k)).1
    have := mul_le_mul_of_nonneg_left h (le_of_lt hnR_pos)
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hnR_pos)] at this; linarith
  have hm_hi : ∀ k : Fin 4, (m k : ℝ) ≤ (n : ℝ) * (R k + δr) := fun k => by
    have h := (abs_le.mp (hrate_j k)).2
    have := mul_le_mul_of_nonneg_left h (le_of_lt hnR_pos)
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hnR_pos)] at this; linarith
  have hMtot_pos : 0 < Mtot m := by
    have hsum : (n : ℝ) * (Rsum - 4 * δr) ≤ (Mtot m : ℝ) := by
      unfold Mtot; push_cast; dsimp only [Rsum]
      linarith [hm_lo 0, hm_lo 1, hm_lo 2, hm_lo 3]
    have hδr_R : δr ≤ Rsum / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hpos : (0 : ℝ) < (Mtot m : ℝ) := by nlinarith only [hsum, hδr_R, hRsum_pos, hnR_pos]
    exact_mod_cast hpos
  -- Define the typical prefix set `Tset`!
  let validP := Finset.univ.filter (fun p : PrefixPair n => isPhase1Prefix (Mtot m) p.2)
  let Tset := validP.filter (fun p =>
    (n : ℝ) * (Rsum / pRec P Finset.univ - η) ≤ (p.1.1 : ℝ) ∧
    ∀ (i : Fin 4) (S : Finset (Fin 4)), S.Nonempty →
      (if h : isPhase1Prefix (Mtot m) p.2 then (countQPrefix p.2 h i S : ℝ) else 0) ≥
        (n : ℝ) * (qRate P R i S - η))
  -- Step 1: Show `Pr[Tset] ≥ 1/2`!
  let W : ℝ := ∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2
  have hW_ge_half : (1 / 2 : ℝ) ≤ W := by
    -- Express `1 - W` as the probability of the complement event on `E : Fin n → Finset (Fin 4)`!
    let GoodE (E : Fin n → Finset (Fin 4)) : Prop :=
      ∃ h : phase1Done (Mtot m) E,
        (n : ℝ) * (Rsum / pRec P Finset.univ - η) ≤ (phase1Len (Mtot m) E : ℝ) ∧
        ∀ (i : Fin 4) (S : Finset (Fin 4)), S.Nonempty →
          (n : ℝ) * (qRate P R i S - η) ≤
            ((Finset.univ.filter (fun idx : Fin (m i) =>
              firstRecVec (Mtot m) E h (globalIdx m i idx) = S)).card : ℝ)
    -- Show `W = ∑ E, if GoodE E then (iidDist P n).pmf E else 0`.
    have hW_eq : W = ∑ E : Fin n → Finset (Fin 4), if GoodE E then (iidDist P n).pmf E else 0 := by
      have h1 : (∑ E : Fin n → Finset (Fin 4), if GoodE E then (iidDist P n).pmf E else 0) =
          ∑ E : Fin n → Finset (Fin 4),
            if phase1Done (Mtot m) E then (if GoodE E then (iidDist P n).pmf E else 0) else 0 :=
        Finset.sum_congr rfl fun E _ => by
          by_cases hd : phase1Done (Mtot m) E
          · simp [hd]
          · have hng : ¬ GoodE E := fun ⟨h, _⟩ => hd h
            simp [hd, hng]
      rw [h1, sum_phase1Done_eq_prefix_suffix]
      -- On `concatE hn1 p.2 E2`, `GoodE` depends ONLY on `p` (iff `p ∈ Tset`)!
      have hTsub : Tset ⊆ validP := Finset.filter_subset _ _
      have hinner : ∀ p ∈ validP,
          (∑ E2 : Fin (n - p.1.1) → Finset (Fin 4),
            if GoodE (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2)
            then (iidDist P n).pmf (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2) else 0) =
          if p ∈ Tset then (iidDist P p.1.1).pmf p.2 else 0 := by
        intro p hp
        have hpp : isPhase1Prefix (Mtot m) p.2 := (Finset.mem_filter.mp hp).2
        have hiff : ∀ E2 : Fin (n - p.1.1) → Finset (Fin 4),
            GoodE (concatE (Nat.le_of_lt_succ p.1.2) p.2 E2) ↔ p ∈ Tset := by
          intro E2
          have hd := phase1Done_concatE (Nat.le_of_lt_succ p.1.2) hpp E2
          have hlen := phase1Len_concatE (Nat.le_of_lt_succ p.1.2) hpp E2
          have hfr := firstRecVec_concatE (Nat.le_of_lt_succ p.1.2) hpp E2
          dsimp only [GoodE, Tset]
          rw [Finset.mem_filter]
          simp only [hp, true_and, hpp, dite_true, hlen, hfr, countQPrefix, recOfPrefix]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨hd, h1, h2⟩
        simp_rw [hiff]
        split_ifs with hpT
        · simp_rw [iidDist_concatE P (Nat.le_of_lt_succ p.1.2) p.2]
          rw [← Finset.mul_sum, (iidDist P (n - p.1.1)).sum_one, mul_one]
        · simp
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      dsimp only [W]; congr 1; ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hTsub h, h⟩, fun h => h.2⟩
    -- Therefore `1 - W = Pr[¬ GoodE E] ≤ Pr[¬ phase1Done] + Pr[phase1Done ∧ n1 < cut] + ∑_{i,S} Pr[phase1Done ∧ countQ < cut]`.
    have hcompl : 1 - W = ∑ E : Fin n → Finset (Fin 4), if ¬ GoodE E then (iidDist P n).pmf E else 0 := by
      rw [hW_eq, ← (iidDist P n).sum_one, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun E _ => by split_ifs <;> ring
    -- Bound 1: `Pr[¬ phase1Done (Mtot m) E] ≤ 1/6`.
    have hb1 : (∑ E : Fin n → Finset (Fin 4),
        if ¬ phase1Done (Mtot m) E then (iidDist P n).pmf E else 0) ≤ 1 / 6 := by
      have h1 := prob_not_phase1Done_le hq hMtot_pos P code
      have hδε1 : δε ≤ 1 / 12 := min_le_left _ _
      linarith
    -- Bound 2: `Pr[phase1Done (Mtot m) E ∧ (phase1Len (Mtot m) E : ℝ) < n * (Rsum / p(C) - η)] ≤ 1/6`.
    have hb2 : (∑ E : Fin n → Finset (Fin 4),
        if phase1Done (Mtot m) E ∧ (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)
        then (iidDist P n).pmf E else 0) ≤ 1 / 6 := by
      by_cases hcut : Rsum / pRec P Finset.univ - η ≤ 0
      · have h0 : ∀ E : Fin n → Finset (Fin 4),
            ¬ ((phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)) := fun E => by
          have : (n : ℝ) * (Rsum / pRec P Finset.univ - η) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hnR_pos) hcut
          linarith [Nat.cast_nonneg (α := ℝ) (phase1Len (Mtot m) E)]
        have : (∑ E : Fin n → Finset (Fin 4),
            if phase1Done (Mtot m) E ∧ (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)
            then (iidDist P n).pmf E else 0) = 0 :=
          Finset.sum_eq_zero fun E _ => by simp [h0 E]
        linarith
      · push_neg at hcut
        let mcut : ℕ := Nat.floor ((n : ℝ) * (Rsum / pRec P Finset.univ - η))
        by_cases hmcut_gt : n ≤ mcut
        · -- Then `mcut ≥ n`, so `n * (Rsum/p(C) - η) ≥ n`, impossible if `phase1Len ≤ n`? Wait:
          -- if `mcut ≥ n` and `phase1Done`, `phase1Len ≤ n ≤ mcut` could still hold, so just clamp `k := min mcut n`!
          -- Wait: if `n ≤ mcut`, then `Rsum / p(C) - η ≥ 1`, so `Mtot m ≥ n * (Rsum - 4 δr) > n * p(C) + ...`,
          -- which means `countPred Nonempty E ≥ Mtot m` ALREADY deviates from `n * p(C)` by `Ω(η n)`!
          let δc : ℝ := (n : ℝ) * (η * pRec P Finset.univ / 4)
          have hδc_pos : 0 < δc := by positivity
          have hprob_ne : probPred P (fun S : Finset (Fin 4) => S.Nonempty) = pRec P Finset.univ := by
            unfold probPred pRec
            refine Finset.sum_congr rfl fun S _ => by simp [Finset.inter_univ]
          have hsub_ev : ∀ E : Fin n → Finset (Fin 4),
              phase1Done (Mtot m) E →
              δc ≤ |(countPred (fun S : Finset (Fin 4) => S.Nonempty) E : ℝ) -
                (n : ℝ) * probPred P (fun S : Finset (Fin 4) => S.Nonempty)| := by
            intro E hdone
            rw [hprob_ne]
            have hcnt : (Mtot m : ℝ) ≤ (countPred (fun S : Finset (Fin 4) => S.Nonempty) E : ℝ) := by
              rw [← nonemptySlots_length]; exact_mod_cast hdone
            have hmcut_le : (mcut : ℝ) ≤ (n : ℝ) * (Rsum / pRec P Finset.univ - η) :=
              Nat.floor_le (by positivity)
            have hn_le_mcut : (n : ℝ) ≤ (mcut : ℝ) := by exact_mod_cast hmcut_gt
            have hR_ge : (n : ℝ) * pRec P Finset.univ + (n : ℝ) * (η * pRec P Finset.univ) ≤ (n : ℝ) * Rsum := by
              have h1 : (n : ℝ) ≤ (n : ℝ) * (Rsum / pRec P Finset.univ - η) := le_trans hn_le_mcut hmcut_le
              have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpU)
              have h3 : (n : ℝ) * (Rsum / pRec P Finset.univ - η) * pRec P Finset.univ =
                  (n : ℝ) * Rsum - (n : ℝ) * (η * pRec P Finset.univ) := by
                field_simp [ne_of_gt hpU]
              linarith
            have hMtot_lo : (n : ℝ) * (Rsum - 4 * δr) ≤ (Mtot m : ℝ) := by
              unfold Mtot; push_cast; dsimp only [Rsum]
              linarith [hm_lo 0, hm_lo 1, hm_lo 2, hm_lo 3]
            have hδr_le : δr ≤ η * pRec P Finset.univ / 16 := le_trans (min_le_left _ _) (min_le_left _ _)
            have hdiff : δc ≤ (countPred (fun S : Finset (Fin 4) => S.Nonempty) E : ℝ) -
                (n : ℝ) * pRec P Finset.univ := by
              have h4δ := mul_le_mul_of_nonneg_left hδr_le (le_of_lt hnR_pos)
              have hMtot_lo' : (n : ℝ) * Rsum - 4 * ((n : ℝ) * δr) ≤ (Mtot m : ℝ) := by
                have : (n : ℝ) * (Rsum - 4 * δr) = (n : ℝ) * Rsum - 4 * ((n : ℝ) * δr) := by ring
                linarith only [hMtot_lo, this]
              have h16 : (n : ℝ) * (η * pRec P Finset.univ / 16) = (n : ℝ) * (η * pRec P Finset.univ) / 16 := by ring
              have h4 : (n : ℝ) * (η * pRec P Finset.univ / 4) = (n : ℝ) * (η * pRec P Finset.univ) / 4 := by ring
              have hnηp : 0 ≤ (n : ℝ) * (η * pRec P Finset.univ) :=
                mul_nonneg (le_of_lt hnR_pos) (mul_nonneg (le_of_lt hη_pos) (le_of_lt hpU))
              dsimp only [δc]; linarith only [hcnt, hR_ge, hMtot_lo', h4δ, h16, h4, hnηp]
            exact le_trans hdiff (le_abs_self _)
          have hcheb := chebyshev_countPred P (fun S : Finset (Fin 4) => S.Nonempty) n hδc_pos
          have hle_cheb : (∑ E : Fin n → Finset (Fin 4),
              if phase1Done (Mtot m) E ∧ (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)
              then (iidDist P n).pmf E else 0) ≤ (n : ℝ) / δc ^ 2 := by
            calc _ ≤ ∑ E : Fin n → Finset (Fin 4),
                    if δc ≤ |(countPred (fun S : Finset (Fin 4) => S.Nonempty) E : ℝ) -
                      (n : ℝ) * probPred P (fun S : Finset (Fin 4) => S.Nonempty)|
                    then (iidDist P n).pmf E else 0 :=
                  Finset.sum_le_sum fun E _ => by
                    split_ifs with h1 h2
                    · exact le_rfl
                    · exact absurd (hsub_ev E h1.1) h2
                    · exact (iidDist P n).nonneg E
                    · exact le_rfl
              _ ≤ (n : ℝ) / δc ^ 2 := hcheb
          have hN_big : 24 / (η * pRec P Finset.univ / 4) ^ 2 < (n : ℝ) := by
            have h1 : 24 / (η * pRec P Finset.univ / 4) ^ 2 < (N0 : ℝ) :=
              lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
            have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
            linarith
          have hbound : (n : ℝ) / δc ^ 2 ≤ 1 / 6 := by
            have hsq : 0 < (η * pRec P Finset.univ / 4) ^ 2 := by positivity
            have hEq : (n : ℝ) / δc ^ 2 = 1 / ((n : ℝ) * (η * pRec P Finset.univ / 4) ^ 2) := by
              dsimp only [δc]; field_simp [ne_of_gt hnR_pos, ne_of_gt hsq]
            rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
            have hmul := (div_lt_iff₀ hsq).mp hN_big
            linarith only [hmul]
          linarith
        · -- Main case: `mcut < n`! If `phase1Len < n*(Rsum/p(C) - η)`, then `phase1Len ≤ mcut`,
          -- so the prefix `E|_{< mcut}` has at least `Mtot m` nonempty slots!
          have hmcut_le_n : mcut ≤ n := le_of_lt (Nat.lt_of_not_ge hmcut_gt)
          let δc : ℝ := (n : ℝ) * (η * pRec P Finset.univ / 4)
          have hδc_pos : 0 < δc := by positivity
          have hprob_ne : probPred P (fun S : Finset (Fin 4) => S.Nonempty) = pRec P Finset.univ := by
            unfold probPred pRec
            refine Finset.sum_congr rfl fun S _ => by simp [Finset.inter_univ]
          -- Project `E : Fin n → Finset (Fin 4)` to its length-`mcut` prefix `Epre`.
          have hprefix_cheb :
              (∑ E : Fin n → Finset (Fin 4),
                if δc ≤ |(countPred (fun S : Finset (Fin 4) => S.Nonempty)
                    (fun t : Fin mcut => E ⟨t.1, lt_of_lt_of_le t.2 hmcut_le_n⟩) : ℝ) -
                    (mcut : ℝ) * probPred P (fun S : Finset (Fin 4) => S.Nonempty)|
                then (iidDist P n).pmf E else 0) =
              ∑ Epre : Fin mcut → Finset (Fin 4),
                if δc ≤ |(countPred (fun S : Finset (Fin 4) => S.Nonempty) Epre : ℝ) -
                    (mcut : ℝ) * probPred P (fun S : Finset (Fin 4) => S.Nonempty)|
                then (iidDist P mcut).pmf Epre else 0 := by
            -- Split `Fin n → Finset (Fin 4)` into `(Fin mcut → ...) × (Fin (n - mcut) → ...)` via `concatE`!
            let e : (Fin mcut → Finset (Fin 4)) × (Fin (n - mcut) → Finset (Fin 4)) ≃
                (Fin n → Finset (Fin 4)) :=
              { toFun := fun p => concatE hmcut_le_n p.1 p.2
                invFun := fun E => (fun i => E ⟨i.1, lt_of_lt_of_le i.2 hmcut_le_n⟩,
                  fun j => E ⟨mcut + j.1, by omega⟩)
                left_inv := fun ⟨E1, E2⟩ => by
                  ext i
                  · simp [concatE, i.2]
                  · have hnot : ¬ (mcut + i.1 < mcut) := by omega
                    simp [concatE, hnot]
                right_inv := fun E => by
                  funext t; dsimp only; unfold concatE; split_ifs with ht
                  · rfl
                  · exact congrArg E (Fin.ext (by dsimp only; have ht' : mcut ≤ t.1 := Nat.le_of_not_lt ht; omega)) }
            rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun E1 _ => ?_
            have h1 : ∀ E2 : Fin (n - mcut) → Finset (Fin 4),
                (fun t : Fin mcut => e (E1, E2) ⟨t.1, lt_of_lt_of_le t.2 hmcut_le_n⟩) = E1 := by
              intro E2; funext t; simp [e, concatE, t.2]
            simp_rw [h1, show ∀ E2, (iidDist P n).pmf (e (E1, E2)) = (iidDist P mcut).pmf E1 * (iidDist P (n - mcut)).pmf E2 from
              fun E2 => iidDist_concatE P hmcut_le_n E1 E2]
            split_ifs
            · rw [← Finset.mul_sum, (iidDist P (n - mcut)).sum_one, mul_one]
            · simp
          have hsub_ev : ∀ E : Fin n → Finset (Fin 4),
              phase1Done (Mtot m) E →
              (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η) →
              δc ≤ |(countPred (fun S : Finset (Fin 4) => S.Nonempty)
                (fun t : Fin mcut => E ⟨t.1, lt_of_lt_of_le t.2 hmcut_le_n⟩) : ℝ) -
                (mcut : ℝ) * probPred P (fun S : Finset (Fin 4) => S.Nonempty)| := by
            intro E hdone hlt
            rw [hprob_ne]
            have hlen_le : phase1Len (Mtot m) E ≤ mcut := by
              have hfloor : phase1Len (Mtot m) E ≤ Nat.floor ((n : ℝ) * (Rsum / pRec P Finset.univ - η)) :=
                Nat.le_floor (le_of_lt hlt)
              exact hfloor
            -- Since `phase1Len (Mtot m) E ≤ mcut`, all `Mtot m` nonempty slots of `extractPrefix` lie in `0..mcut-1`!
            have hcnt_ge : Mtot m ≤ countPred (fun S : Finset (Fin 4) => S.Nonempty)
                (fun t : Fin mcut => E ⟨t.1, lt_of_lt_of_le t.2 hmcut_le_n⟩) := by
              have hpre := (extractPrefix_isPhase1Prefix (Mtot m) E hdone).1
              rw [nonemptySlots_length] at hpre
              rw [← hpre]
              unfold countPred extractPrefix; dsimp only
              refine Finset.card_le_card_of_injOn (fun i : Fin (phase1Len (Mtot m) E) =>
                (⟨i.1, lt_of_lt_of_le i.2 hlen_le⟩ : Fin mcut)) ?_ ?_
              · intro i hi; rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
                exact ⟨Finset.mem_univ _, hi.2⟩
              · intro i₁ _ i₂ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
            have hcntR : (Mtot m : ℝ) ≤ (countPred (fun S : Finset (Fin 4) => S.Nonempty)
                (fun t : Fin mcut => E ⟨t.1, lt_of_lt_of_le t.2 hmcut_le_n⟩) : ℝ) := by
              exact_mod_cast hcnt_ge
            have hmcut_le : (mcut : ℝ) ≤ (n : ℝ) * (Rsum / pRec P Finset.univ - η) :=
              Nat.floor_le (by positivity)
            have hMtot_lo : (n : ℝ) * (Rsum - 4 * δr) ≤ (Mtot m : ℝ) := by
              unfold Mtot; push_cast; dsimp only [Rsum]
              linarith [hm_lo 0, hm_lo 1, hm_lo 2, hm_lo 3]
            have hδr_le : δr ≤ η * pRec P Finset.univ / 16 := le_trans (min_le_left _ _) (min_le_left _ _)
            have hprod : (mcut : ℝ) * pRec P Finset.univ ≤ (n : ℝ) * Rsum - (n : ℝ) * (η * pRec P Finset.univ) := by
              have h1 := mul_le_mul_of_nonneg_right hmcut_le (le_of_lt hpU)
              have h2 : (n : ℝ) * (Rsum / pRec P Finset.univ - η) * pRec P Finset.univ =
                  (n : ℝ) * Rsum - (n : ℝ) * (η * pRec P Finset.univ) := by
                field_simp [ne_of_gt hpU]
              linarith
            have hdiff : δc ≤ (countPred (fun S : Finset (Fin 4) => S.Nonempty)
                (fun t : Fin mcut => E ⟨t.1, lt_of_lt_of_le t.2 hmcut_le_n⟩) : ℝ) -
                (mcut : ℝ) * pRec P Finset.univ := by
              have h4δ := mul_le_mul_of_nonneg_left hδr_le (le_of_lt hnR_pos)
              have hMtot_lo' : (n : ℝ) * Rsum - 4 * ((n : ℝ) * δr) ≤ (Mtot m : ℝ) := by
                have : (n : ℝ) * (Rsum - 4 * δr) = (n : ℝ) * Rsum - 4 * ((n : ℝ) * δr) := by ring
                linarith only [hMtot_lo, this]
              have h16 : (n : ℝ) * (η * pRec P Finset.univ / 16) = (n : ℝ) * (η * pRec P Finset.univ) / 16 := by ring
              have h4 : (n : ℝ) * (η * pRec P Finset.univ / 4) = (n : ℝ) * (η * pRec P Finset.univ) / 4 := by ring
              have hnηp : 0 ≤ (n : ℝ) * (η * pRec P Finset.univ) :=
                mul_nonneg (le_of_lt hnR_pos) (mul_nonneg (le_of_lt hη_pos) (le_of_lt hpU))
              dsimp only [δc]; linarith only [hcntR, hMtot_lo', h4δ, hprod, h16, h4, hnηp]
            exact le_trans hdiff (le_abs_self _)
          have hcheb := chebyshev_countPred P (fun S : Finset (Fin 4) => S.Nonempty) mcut hδc_pos
          have hmcutR_le_n : (mcut : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmcut_le_n
          have hN_big : 24 / (η * pRec P Finset.univ / 4) ^ 2 < (n : ℝ) := by
            have h1 : 24 / (η * pRec P Finset.univ / 4) ^ 2 < (N0 : ℝ) :=
              lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
            have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
            linarith
          have hbound : (mcut : ℝ) / δc ^ 2 ≤ 1 / 6 := by
            have h1 : (mcut : ℝ) / δc ^ 2 ≤ (n : ℝ) / δc ^ 2 :=
              div_le_div_of_nonneg_right hmcutR_le_n (sq_nonneg δc)
            have hsq : 0 < (η * pRec P Finset.univ / 4) ^ 2 := by positivity
            have hEq : (n : ℝ) / δc ^ 2 = 1 / ((n : ℝ) * (η * pRec P Finset.univ / 4) ^ 2) := by
              dsimp only [δc]; field_simp [ne_of_gt hnR_pos, ne_of_gt hsq]
            have hmul := (div_lt_iff₀ hsq).mp hN_big
            calc (mcut : ℝ) / δc ^ 2 ≤ (n : ℝ) / δc ^ 2 := h1
              _ = 1 / ((n : ℝ) * (η * pRec P Finset.univ / 4) ^ 2) := hEq
              _ ≤ 1 / 6 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
                linarith only [hmul]
          calc (∑ E : Fin n → Finset (Fin 4),
                if phase1Done (Mtot m) E ∧ (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)
                then (iidDist P n).pmf E else 0)
              ≤ ∑ E : Fin n → Finset (Fin 4),
                  if δc ≤ |(countPred (fun S : Finset (Fin 4) => S.Nonempty)
                      (fun t : Fin mcut => E ⟨t.1, lt_of_lt_of_le t.2 hmcut_le_n⟩) : ℝ) -
                      (mcut : ℝ) * probPred P (fun S : Finset (Fin 4) => S.Nonempty)|
                  then (iidDist P n).pmf E else 0 :=
                Finset.sum_le_sum fun E _ => by
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact absurd (hsub_ev E h1.1 h1.2) h2
                  · exact (iidDist P n).nonneg E
                  · exact le_rfl
            _ = ∑ E1 : Fin mcut → Finset (Fin 4),
                  if δc ≤ |(countPred (fun S : Finset (Fin 4) => S.Nonempty) E1 : ℝ) -
                      (mcut : ℝ) * probPred P (fun S : Finset (Fin 4) => S.Nonempty)|
                  then (iidDist P mcut).pmf E1 else 0 := hprefix_cheb
            _ ≤ (mcut : ℝ) / δc ^ 2 := hcheb
            _ ≤ 1 / 6 := hbound
    -- Bound 3: For each `(i, S)` with `S.Nonempty`, `Pr[phase1Done ∧ countQ i S < n*(qRate - η)] ≤ 1 / 360`.
    have hb3 : ∀ (i : Fin 4) (S : Finset (Fin 4)), S.Nonempty →
        (∑ E : Fin n → Finset (Fin 4),
          if h : phase1Done (Mtot m) E then
            if ((Finset.univ.filter (fun idx : Fin (m i) =>
                firstRecVec (Mtot m) E h (globalIdx m i idx) = S)).card : ℝ) <
                (n : ℝ) * (qRate P R i S - η)
            then (iidDist P n).pmf E else 0
          else 0) ≤ 1 / 360 := by
      intro i S hS
      let B : (Fin (Mtot m) → Finset (Fin 4)) → Prop := fun v =>
        ((Finset.univ.filter (fun idx : Fin (m i) => v (globalIdx m i idx) = S)).card : ℝ) <
          (n : ℝ) * (qRate P R i S - η)
      have hfac := prob_phase1_firstRec_le P hpU n (Mtot m) B
      -- Marginalize `iidDist (condNonemptyLaw P hpU) (Mtot m)` onto the `m i` coordinates `globalIdx m i`!
      let Qne := condNonemptyLaw P hpU
      have hmarg : (∑ v : Fin (Mtot m) → Finset (Fin 4), if B v then (iidDist Qne (Mtot m)).pmf v else 0) =
          ∑ u : Fin (m i) → Finset (Fin 4),
            if (countPred (fun T : Finset (Fin 4) => T = S) u : ℝ) < (n : ℝ) * (qRate P R i S - η)
            then (iidDist Qne (m i)).pmf u else 0 := by
        -- Partition `Fin (Mtot m)` into the image of `globalIdx m i` and its complement!
        let imgI := Finset.univ.image (globalIdx m i)
        have hinj : Function.Injective (globalIdx m i) := by
          intro a b hEq; fin_cases i <;> (simp [globalIdx, Fin.ext_iff] at hEq; exact Fin.ext (by omega))
        let rest := (Finset.univ \ imgI).equivFin
        let e : (Fin (m i) → Finset (Fin 4)) × (Fin (Finset.univ \ imgI).card → Finset (Fin 4)) ≃
            (Fin (Mtot m) → Finset (Fin 4)) :=
          { toFun := fun ⟨u, w⟩ k =>
              if hk : ∃ idx : Fin (m i), globalIdx m i idx = k then u (Classical.choose hk)
              else w (rest ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, by
                simpa [imgI] using hk⟩⟩)
            invFun := fun v =>
              (fun idx => v (globalIdx m i idx), fun j => v (rest.symm j).1)
            left_inv := fun ⟨u, w⟩ => by
              ext idx
              · have hex : ∃ idx', globalIdx m i idx' = globalIdx m i idx := ⟨idx, rfl⟩
                simp only [hex, dite_true]
                rw [hinj (Classical.choose_spec hex)]
              · have hmem := (rest.symm idx).2
                have hnex : ¬ ∃ idx' : Fin (m i), globalIdx m i idx' = (rest.symm idx).1 := by
                  have hns : (rest.symm idx).1 ∉ imgI := (Finset.mem_sdiff.mp hmem).2
                  simpa [imgI] using hns
                simp [hnex]
            right_inv := fun v => by
              funext k; dsimp only
              split_ifs with hk
              · rw [Classical.choose_spec hk]
              · simp }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hB_eq : ∀ w, B (e (u, w)) ↔
            (countPred (fun T : Finset (Fin 4) => T = S) u : ℝ) < (n : ℝ) * (qRate P R i S - η) := by
          intro w
          have hslice : ∀ idx : Fin (m i), e (u, w) (globalIdx m i idx) = u idx := by
            intro idx; dsimp only [e, Equiv.coe_fn_mk]
            have hex : ∃ idx', globalIdx m i idx' = globalIdx m i idx := ⟨idx, rfl⟩
            rw [dif_pos hex, hinj (Classical.choose_spec hex)]
          simp only [B, countPred, hslice]
        simp_rw [hB_eq]
        split_ifs
        · have hprod : ∀ w : Fin (Finset.univ \ imgI).card → Finset (Fin 4),
              (iidDist Qne (Mtot m)).pmf (e (u, w)) =
                (iidDist Qne (m i)).pmf u * (iidDist Qne (Finset.univ \ imgI).card).pmf w := by
            intro w
            unfold iidDist; dsimp only
            have hsplit : (∏ k : Fin (Mtot m), Qne.pmf (e (u, w) k)) =
                (∏ k ∈ Finset.univ \ imgI, Qne.pmf (e (u, w) k)) * (∏ k ∈ imgI, Qne.pmf (e (u, w) k)) := by
              rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ imgI)]
            rw [hsplit, mul_comm]
            congr 1
            · rw [Finset.prod_image (fun a _ b _ h => hinj h)]
              refine Finset.prod_congr rfl fun idx _ => ?_
              have hex : ∃ idx', globalIdx m i idx' = globalIdx m i idx := ⟨idx, rfl⟩
              dsimp only [e, Equiv.coe_fn_mk]; rw [dif_pos hex, hinj (Classical.choose_spec hex)]
            · refine Finset.prod_bij (fun k hk => rest ⟨k, hk⟩) ?_ ?_ ?_ ?_
              · intro k _; exact Finset.mem_univ _
              · intro k₁ hk₁ k₂ hk₂ hEq
                have := rest.injective hEq
                exact congrArg Subtype.val this
              · intro j _; exact ⟨(rest.symm j).1, (rest.symm j).2, by simp⟩
              · intro k hk
                have hnex : ¬ ∃ idx' : Fin (m i), globalIdx m i idx' = k := by
                  have hns : k ∉ imgI := (Finset.mem_sdiff.mp hk).2
                  simpa [imgI] using hns
                dsimp only [e, Equiv.coe_fn_mk]; rw [dif_neg hnex]
          simp_rw [hprod, ← Finset.mul_sum, (iidDist Qne _).sum_one, mul_one]
        · simp
      -- Now apply `chebyshev_countPred` on `iidDist Qne (m i)` with `δ = n * η / 2`!
      let δq : ℝ := (n : ℝ) * (η / 2)
      have hδq_pos : 0 < δq := by positivity
      have hprobS : probPred Qne (fun T : Finset (Fin 4) => T = S) = P.pmf S / pRec P Finset.univ := by
        unfold probPred
        rw [Finset.sum_eq_single S]
        · simp [Qne, condNonemptyLaw, hS]
        · intro T _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ S) hm
      have hprobS_le1 : P.pmf S / pRec P Finset.univ ≤ 1 := by
        rw [div_le_one hpU]
        unfold pRec
        have hle := Finset.single_le_sum (f := fun T : Finset (Fin 4) => if (T ∩ Finset.univ).Nonempty then P.pmf T else 0)
          (fun T _ => by split_ifs <;> [exact P.nonneg T; exact le_rfl]) (Finset.mem_univ S)
        simpa [Finset.inter_univ, hS] using hle
      have hdev : ∀ u : Fin (m i) → Finset (Fin 4),
          (countPred (fun T : Finset (Fin 4) => T = S) u : ℝ) < (n : ℝ) * (qRate P R i S - η) →
          δq ≤ |(countPred (fun T : Finset (Fin 4) => T = S) u : ℝ) -
            (m i : ℝ) * probPred Qne (fun T : Finset (Fin 4) => T = S)| := by
        intro u hlt
        rw [hprobS]
        have hmi_lo := hm_lo i
        have hδr_η : δr ≤ η / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hmean : (n : ℝ) * qRate P R i S - (n : ℝ) * δr ≤ (m i : ℝ) * (P.pmf S / pRec P Finset.univ) := by
          have h1 := mul_le_mul_of_nonneg_right hmi_lo (div_nonneg (P.nonneg S) (le_of_lt hpU))
          have h2 : (n : ℝ) * (R i - δr) * (P.pmf S / pRec P Finset.univ) =
              (n : ℝ) * qRate P R i S - (n : ℝ) * δr * (P.pmf S / pRec P Finset.univ) := by
            unfold qRate; ring
          have h3 : (n : ℝ) * δr * (P.pmf S / pRec P Finset.univ) ≤ (n : ℝ) * δr := by
            have hfrac : P.pmf S / pRec P Finset.univ ≤ 1 := by
              rw [div_le_one hpU]; unfold pRec
              calc P.pmf S = ∑ T ∈ ({S} : Finset (Finset (Fin 4))), P.pmf T := by simp
                _ ≤ ∑ T : Finset (Fin 4), if (T ∩ Finset.univ).Nonempty then P.pmf T else 0 := by
                    rw [Finset.sum_singleton]
                    have hmem : S ∈ Finset.univ := Finset.mem_univ S
                    have hle := Finset.single_le_sum (f := fun T : Finset (Fin 4) => if (T ∩ Finset.univ).Nonempty then P.pmf T else 0)
                      (fun T _ => by split_ifs <;> [exact P.nonneg T; exact le_rfl]) hmem
                    simpa [hS] using hle
            have hnn : 0 ≤ (n : ℝ) * δr := mul_nonneg (le_of_lt hnR_pos) (le_of_lt hδr_pos)
            nlinarith only [hfrac, hnn]
          linarith only [h1, h2, h3]
        have hneg : δq ≤ (m i : ℝ) * (P.pmf S / pRec P Finset.univ) -
            (countPred (fun T : Finset (Fin 4) => T = S) u : ℝ) := by
          have h8 := mul_le_mul_of_nonneg_left hδr_η (le_of_lt hnR_pos)
          have hq_exp : (n : ℝ) * (qRate P R i S - η) = (n : ℝ) * qRate P R i S - (n : ℝ) * η := by ring
          have h8' : (n : ℝ) * (η / 8) = (n : ℝ) * η / 8 := by ring
          have h2' : (n : ℝ) * (η / 2) = (n : ℝ) * η / 2 := by ring
          have hnη : 0 ≤ (n : ℝ) * η := mul_nonneg (le_of_lt hnR_pos) (le_of_lt hη_pos)
          dsimp only [δq]; linarith only [hmean, hlt, h8, hq_exp, h8', h2', hnη]
        exact le_trans hneg (by rw [abs_sub_comm]; exact le_abs_self _)
      have hcheb := chebyshev_countPred Qne (fun T : Finset (Fin 4) => T = S) (m i) hδq_pos
      have hmi_hi : (m i : ℝ) ≤ (n : ℝ) * (Rsum + 4) := by
        have h1 := hm_hi i
        have hRi : R i ≤ Rsum := by fin_cases i <;> (dsimp only [Rsum]; dsimp; linarith [hR 0, hR 1, hR 2, hR 3])
        have hδr1 : δr ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
        nlinarith only [h1, hRi, hδr1, hnR_pos]
      have hN_big : 1440 * (Rsum + 4) / (η / 2) ^ 2 < (n : ℝ) := by
        have h1 : 1440 * (Rsum + 4) / (η / 2) ^ 2 < (N0 : ℝ) :=
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN0
        have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        linarith
      have hbound : (m i : ℝ) / δq ^ 2 ≤ 1 / 360 := by
        have hsq : 0 < (η / 2) ^ 2 := by positivity
        have h1 : (m i : ℝ) / δq ^ 2 ≤ ((n : ℝ) * (Rsum + 4)) / δq ^ 2 :=
          div_le_div_of_nonneg_right hmi_hi (sq_nonneg δq)
        have hEq : ((n : ℝ) * (Rsum + 4)) / δq ^ 2 = (Rsum + 4) / ((n : ℝ) * (η / 2) ^ 2) := by
          dsimp only [δq]; field_simp [ne_of_gt hnR_pos, ne_of_gt hsq]
        have hmul := (div_lt_iff₀ hsq).mp hN_big
        calc (m i : ℝ) / δq ^ 2 ≤ (Rsum + 4) / ((n : ℝ) * (η / 2) ^ 2) := hEq ▸ h1
          _ ≤ 1 / 360 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 360)]
            linarith only [hmul, hRsum_pos]
      calc _ ≤ ∑ v : Fin (Mtot m) → Finset (Fin 4), if B v then (iidDist Qne (Mtot m)).pmf v else 0 := hfac
        _ = ∑ u : Fin (m i) → Finset (Fin 4),
              if (countPred (fun T : Finset (Fin 4) => T = S) u : ℝ) < (n : ℝ) * (qRate P R i S - η)
              then (iidDist Qne (m i)).pmf u else 0 := hmarg
        _ ≤ ∑ u : Fin (m i) → Finset (Fin 4),
              if δq ≤ |(countPred (fun T : Finset (Fin 4) => T = S) u : ℝ) -
                (m i : ℝ) * probPred Qne (fun T : Finset (Fin 4) => T = S)|
              then (iidDist Qne (m i)).pmf u else 0 :=
            Finset.sum_le_sum fun u _ => by
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (hdev u h1) h2
              · exact (iidDist Qne (m i)).nonneg u
              · exact le_rfl
        _ ≤ (m i : ℝ) / δq ^ 2 := hcheb
        _ ≤ 1 / 360 := hbound
    -- Combine Bounds 1, 2, 3 via union bound!
    have hunion :
        (∑ E : Fin n → Finset (Fin 4), if ¬ GoodE E then (iidDist P n).pmf E else 0) ≤
        (∑ E : Fin n → Finset (Fin 4), if ¬ phase1Done (Mtot m) E then (iidDist P n).pmf E else 0) +
        (∑ E : Fin n → Finset (Fin 4),
          if phase1Done (Mtot m) E ∧ (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)
          then (iidDist P n).pmf E else 0) +
        ∑ i : Fin 4, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty),
          ∑ E : Fin n → Finset (Fin 4),
            if h : phase1Done (Mtot m) E then
              if ((Finset.univ.filter (fun idx : Fin (m i) =>
                  firstRecVec (Mtot m) E h (globalIdx m i idx) = S)).card : ℝ) <
                  (n : ℝ) * (qRate P R i S - η)
              then (iidDist P n).pmf E else 0
            else 0 := by
      have hswap :
          (∑ i : Fin 4, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty),
            ∑ E : Fin n → Finset (Fin 4),
              if h : phase1Done (Mtot m) E then
                if ((Finset.univ.filter (fun idx : Fin (m i) =>
                    firstRecVec (Mtot m) E h (globalIdx m i idx) = S)).card : ℝ) <
                    (n : ℝ) * (qRate P R i S - η)
                then (iidDist P n).pmf E else 0
              else 0) =
          ∑ E : Fin n → Finset (Fin 4),
            ∑ i : Fin 4, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty),
              if h : phase1Done (Mtot m) E then
                if ((Finset.univ.filter (fun idx : Fin (m i) =>
                    firstRecVec (Mtot m) E h (globalIdx m i idx) = S)).card : ℝ) <
                    (n : ℝ) * (qRate P R i S - η)
                then (iidDist P n).pmf E else 0
              else 0 := by
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun E _ => ?_
      have hnnE := (iidDist P n).nonneg E
      have hSnn : 0 ≤ ∑ i : Fin 4, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty),
          if h : phase1Done (Mtot m) E then
            if ((Finset.univ.filter (fun idx : Fin (m i) =>
                firstRecVec (Mtot m) E h (globalIdx m i idx) = S)).card : ℝ) <
                (n : ℝ) * (qRate P R i S - η)
            then (iidDist P n).pmf E else 0
          else 0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun S _ => by
          split_ifs <;> first | exact hnnE | exact le_rfl
      by_cases hG : GoodE E
      · simp only [hG, not_true_eq_false, ite_false]
        have h1nn : 0 ≤ if ¬ phase1Done (Mtot m) E then (iidDist P n).pmf E else 0 := by
          split_ifs <;> first | exact hnnE | exact le_rfl
        have h2nn : 0 ≤ if phase1Done (Mtot m) E ∧ (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)
            then (iidDist P n).pmf E else 0 := by
          split_ifs <;> first | exact hnnE | exact le_rfl
        linarith
      · simp only [hG, not_false_eq_true, ite_true]
        by_cases hd : phase1Done (Mtot m) E
        · by_cases hlen : (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)
          · rw [if_neg (not_not.mpr hd), if_pos ⟨hd, hlen⟩]; linarith only [hSnn]
          · push_neg at hlen
            -- Then some `(i, S)` with `S.Nonempty` violates the count bound!
            have hex : ∃ (i : Fin 4) (S : Finset (Fin 4)), S.Nonempty ∧
                ((Finset.univ.filter (fun idx : Fin (m i) =>
                  firstRecVec (Mtot m) E hd (globalIdx m i idx) = S)).card : ℝ) <
                  (n : ℝ) * (qRate P R i S - η) := by
              by_contra hall
              push_neg at hall
              exact hG ⟨hd, hlen, hall⟩
            rcases hex with ⟨i₀, S₀, hS₀, hlt₀⟩
            have hsingle : (iidDist P n).pmf E ≤
                ∑ i : Fin 4, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty),
                  if h : phase1Done (Mtot m) E then
                    if ((Finset.univ.filter (fun idx : Fin (m i) =>
                        firstRecVec (Mtot m) E h (globalIdx m i idx) = S)).card : ℝ) <
                        (n : ℝ) * (qRate P R i S - η)
                    then (iidDist P n).pmf E else 0
                  else 0 := by
              have h1 := Finset.single_le_sum (f := fun i : Fin 4 =>
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty),
                  if h : phase1Done (Mtot m) E then
                    if ((Finset.univ.filter (fun idx : Fin (m i) =>
                        firstRecVec (Mtot m) E h (globalIdx m i idx) = S)).card : ℝ) <
                        (n : ℝ) * (qRate P R i S - η)
                    then (iidDist P n).pmf E else 0
                  else 0) (fun i _ => Finset.sum_nonneg fun S _ => by
                    split_ifs <;> first | exact hnnE | exact le_rfl) (Finset.mem_univ i₀)
              have h2 := Finset.single_le_sum (f := fun S : Finset (Fin 4) =>
                if h : phase1Done (Mtot m) E then
                  if ((Finset.univ.filter (fun idx : Fin (m i₀) =>
                      firstRecVec (Mtot m) E h (globalIdx m i₀ idx) = S)).card : ℝ) <
                      (n : ℝ) * (qRate P R i₀ S - η)
                  then (iidDist P n).pmf E else 0
                else 0) (fun S _ => by split_ifs <;> first | exact hnnE | exact le_rfl)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀⟩)
              have h2_lhs : (if h : phase1Done (Mtot m) E then
                  if ((Finset.univ.filter (fun idx : Fin (m i₀) =>
                      firstRecVec (Mtot m) E h (globalIdx m i₀ idx) = S₀)).card : ℝ) <
                      (n : ℝ) * (qRate P R i₀ S₀ - η)
                  then (iidDist P n).pmf E else 0
                else 0) = (iidDist P n).pmf E := by simp only [hd, dite_true, hlt₀, ite_true]
              rw [h2_lhs] at h2
              exact le_trans h2 h1
            have h1nn : 0 ≤ if ¬ phase1Done (Mtot m) E then (iidDist P n).pmf E else 0 := by
              split_ifs <;> first | exact hnnE | exact le_rfl
            have h2nn : 0 ≤ if phase1Done (Mtot m) E ∧ (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)
                then (iidDist P n).pmf E else 0 := by
              split_ifs <;> first | exact hnnE | exact le_rfl
            linarith
        · have h2nn : 0 ≤ if phase1Done (Mtot m) E ∧ (phase1Len (Mtot m) E : ℝ) < (n : ℝ) * (Rsum / pRec P Finset.univ - η)
              then (iidDist P n).pmf E else 0 := by
            split_ifs <;> first | exact hnnE | exact le_rfl
          rw [if_pos hd]; linarith only [h2nn, hSnn]
    have hsum3 : (∑ i : Fin 4, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty),
        ∑ E : Fin n → Finset (Fin 4),
          if h : phase1Done (Mtot m) E then
            if ((Finset.univ.filter (fun idx : Fin (m i) =>
                firstRecVec (Mtot m) E h (globalIdx m i idx) = S)).card : ℝ) <
                (n : ℝ) * (qRate P R i S - η)
            then (iidDist P n).pmf E else 0
          else 0) ≤ 1 / 6 := by
      have hcardS : (Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty)).card = 15 := by decide
      calc _ ≤ ∑ _i : Fin 4, ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty), (1 / 360 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S hS =>
              hb3 i S (Finset.mem_filter.mp hS).2
        _ = 4 * (15 * (1 / 360 : ℝ)) := by
            simp only [Finset.sum_const, hcardS, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
        _ = 1 / 6 := by norm_num
    linarith
  have hW_pos : 0 < W := by linarith
  -- Step 2: For every `p ∈ Tset`, apply `phase2_converse_given_prefix` and lower-bound by `Psi P R`!
  have hT_pointwise : ∀ p ∈ Tset,
      (n : ℝ) * (Psi P R - 1 - (Cη - 1) * η) ≤
        Cslack * (1 + (n : ℝ) * (Rsum + 4) *
          (condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0 +
           condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1 +
           condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2 +
           condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3)) := by
    intro p hpT
    have hpV : p ∈ validP := (Finset.mem_filter.mp hpT).1
    have hpp : isPhase1Prefix (Mtot m) p.2 := (Finset.mem_filter.mp hpV).2
    have hTcond := (Finset.mem_filter.mp hpT).2
    have hn1_ge : (n : ℝ) * (Rsum / pRec P Finset.univ - η) ≤ (p.1.1 : ℝ) := hTcond.1
    have hQ_ge : ∀ (i : Fin 4) (S : Finset (Fin 4)), S.Nonempty →
        (n : ℝ) * (qRate P R i S - η) ≤ (countQPrefix p.2 hpp i S : ℝ) := fun i S hS => by
      have := hTcond.2 i S hS; simpa [hpp] using this
    have hconv := phase2_converse_given_prefix hq P hp (Nat.le_of_lt_succ p.1.2) code p.2 hpp
    dsimp only at hconv
    -- Bound `n - p.1.1`:
    have hn2_le : ((n - p.1.1 : ℕ) : ℝ) ≤ (n : ℝ) * (1 - Rsum / pRec P Finset.univ + η) := by
      rw [Nat.cast_sub (Nat.le_of_lt_succ p.1.2)]; linarith
    -- Bound `a12, a13, a14, b21, b23, b24, c3, c4`:
    have ha12 : (n : ℝ) * (qRate P R 0 {1} - η) ≤ (countQPrefix p.2 hpp 0 {1} : ℝ) :=
      hQ_ge 0 {1} (by decide)
    have ha13 : (n : ℝ) * (qRate P R 0 {2} - η) ≤ (countQPrefix p.2 hpp 0 {2} : ℝ) :=
      hQ_ge 0 {2} (by decide)
    have ha14 : (n : ℝ) * (qRate P R 0 {3} - η) ≤ (countQPrefix p.2 hpp 0 {3} : ℝ) :=
      hQ_ge 0 {3} (by decide)
    have hb21 : (n : ℝ) * (qRate P R 1 {0} - η) ≤ (countQPrefix p.2 hpp 1 {0} : ℝ) :=
      hQ_ge 1 {0} (by decide)
    have hb23_eq : ((Finset.univ.filter (fun j : Fin (m 1) =>
        recOfPrefix p.2 hpp 1 j = {2} ∨ recOfPrefix p.2 hpp 1 j = {0, 2})).card : ℝ) =
        (countQPrefix p.2 hpp 1 {2} : ℝ) + (countQPrefix p.2 hpp 1 {0, 2} : ℝ) := by
      unfold countQPrefix
      rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
      · congr 2; ext j; simp [Finset.mem_union, Finset.mem_filter]
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
    have hb24_eq : ((Finset.univ.filter (fun j : Fin (m 1) =>
        recOfPrefix p.2 hpp 1 j = {3} ∨ recOfPrefix p.2 hpp 1 j = {0, 3})).card : ℝ) =
        (countQPrefix p.2 hpp 1 {3} : ℝ) + (countQPrefix p.2 hpp 1 {0, 3} : ℝ) := by
      unfold countQPrefix
      rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
      · congr 2; ext j; simp [Finset.mem_union, Finset.mem_filter]
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
    have hb_ge : (n : ℝ) * (bTerm P R - 5 * η) ≤
        (countQPrefix p.2 hpp 1 {0} : ℝ) +
        ((Finset.univ.filter (fun j : Fin (m 1) =>
          recOfPrefix p.2 hpp 1 j = {2} ∨ recOfPrefix p.2 hpp 1 j = {0, 2})).card : ℝ) +
        ((Finset.univ.filter (fun j : Fin (m 1) =>
          recOfPrefix p.2 hpp 1 j = {3} ∨ recOfPrefix p.2 hpp 1 j = {0, 3})).card : ℝ) := by
      rw [hb23_eq, hb24_eq]; unfold bTerm
      linarith [hb21, hQ_ge 1 {2} (by decide), hQ_ge 1 {0, 2} (by decide),
        hQ_ge 1 {3} (by decide), hQ_ge 1 {0, 3} (by decide)]
    -- Helper for `c3` and `c4`:
    have hc_ge : ∀ (i : Fin 4),
        (n : ℝ) * ((1 - pRec P {i} / pRec P Finset.univ) * R i - 7 * η) ≤
        ((Finset.univ.filter (fun j : Fin (m i) => i ∉ recOfPrefix p.2 hpp i j)).card : ℝ) := by
      intro i
      let Sset := Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ i ∉ S)
      have hcard7 : Sset.card = 7 := by fin_cases i <;> decide
      have hrec_ne : ∀ j : Fin (m i), (recOfPrefix p.2 hpp i j).Nonempty := by
        intro j
        unfold recOfPrefix firstRecVec
        have hmem : (nonemptySlots p.2)[(globalIdx m i j).1]'(lt_of_lt_of_le (globalIdx m i j).2 (le_of_eq hpp.1.symm)) ∈
            nonemptySlots p.2 := List.getElem_mem _
        unfold nonemptySlots at hmem; rw [List.mem_filter] at hmem
        exact of_decide_eq_true hmem.2
      have hcard_eq : (Finset.univ.filter (fun j : Fin (m i) => i ∉ recOfPrefix p.2 hpp i j)).card =
          ∑ S ∈ Sset, countQPrefix p.2 hpp i S := by
        rw [Finset.card_eq_sum_card_fiberwise (f := recOfPrefix p.2 hpp i) (t := Sset) (fun j hj => by
          rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hrec_ne j, hj.2⟩)]
        refine Finset.sum_congr rfl fun S hS => ?_
        unfold countQPrefix; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hEq; rw [hEq]; exact (Finset.mem_filter.mp hS).2.2
      rw [hcard_eq, Nat.cast_sum, ← sum_qRate_not_mem P hpU R i]
      calc (n : ℝ) * ((∑ S ∈ Sset, qRate P R i S) - 7 * η)
          = ∑ S ∈ Sset, (n : ℝ) * (qRate P R i S - η) := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, hcard7, nsmul_eq_mul, Finset.mul_sum]
            ring
        _ ≤ ∑ S ∈ Sset, (countQPrefix p.2 hpp i S : ℝ) :=
            Finset.sum_le_sum fun S hS => hQ_ge i S (Finset.mem_filter.mp hS).2.1
    have hc3_ge : (n : ℝ) * (c3Term P R - 7 * η) ≤
        ((Finset.univ.filter (fun j : Fin (m 2) => (2 : Fin 4) ∉ recOfPrefix p.2 hpp 2 j)).card : ℝ) :=
      hc_ge 2
    have hc4_ge : (n : ℝ) * (c4Term P R - 7 * η) ≤
        ((Finset.univ.filter (fun j : Fin (m 3) => (3 : Fin 4) ∉ recOfPrefix p.2 hpp 3 j)).card : ℝ) :=
      hc_ge 3
    -- Coefficients in `Phi1, Phi2` are in `(0, 1]`:
    have hc_123_U : pRec P {1, 2, 3} / pRec P Finset.univ ≤ 1 :=
      (div_le_one hpU).mpr (pRec_mono P (Finset.subset_univ _))
    have hc_1_013 : pRec P {1} / pRec P {0, 1, 3} ≤ 1 :=
      (div_le_one hp013).mpr (pRec_mono P (by decide))
    have hc_1_012 : pRec P {1} / pRec P {0, 1, 2} ≤ 1 :=
      (div_le_one hp012).mpr (pRec_mono P (by decide))
    have hc_1_13 : pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ) ≤ 1 := by
      rw [div_le_one (mul_pos hp13 hpU)]
      exact mul_le_mul (pRec_mono P (by decide)) (pRec_mono P (Finset.subset_univ _))
        (le_of_lt hp123) (le_of_lt hp13)
    have hc_1_12 : pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ) ≤ 1 := by
      rw [div_le_one (mul_pos hp12 hpU)]
      exact mul_le_mul (pRec_mono P (by decide)) (pRec_mono P (Finset.subset_univ _))
        (le_of_lt hp123) (le_of_lt hp12)
    have hPhi1_ge : (n : ℝ) * (Phi1 P R - 3 * η) ≤
        (pRec P {1, 2, 3} / pRec P Finset.univ) * (countQPrefix p.2 hpp 0 {1} : ℝ) +
        (pRec P {1} / pRec P {0, 1, 3}) * (countQPrefix p.2 hpp 0 {2} : ℝ) +
        (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ)) *
          (countQPrefix p.2 hpp 0 {3} : ℝ) := by
      unfold Phi1
      have h1 := mul_le_mul_of_nonneg_left ha12 (div_nonneg (le_of_lt hp123) (le_of_lt hpU))
      have h2 := mul_le_mul_of_nonneg_left ha13 (div_nonneg (le_of_lt hp1) (le_of_lt hp013))
      have h3 := mul_le_mul_of_nonneg_left ha14 (div_nonneg (mul_nonneg (le_of_lt hp1) (le_of_lt hp123))
        (mul_nonneg (le_of_lt hp13) (le_of_lt hpU)))
      have hc1 : pRec P {1, 2, 3} / pRec P Finset.univ ≤ 1 := (div_le_one hpU).mpr (pRec_mono P (Finset.subset_univ _))
      have hc2 : pRec P {1} / pRec P {0, 1, 3} ≤ 1 := (div_le_one hp013).mpr (pRec_mono P (by decide))
      have hc3 : pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ) ≤ 1 := by
        rw [div_le_one (mul_pos hp13 hpU)]
        exact mul_le_mul (pRec_mono P (by decide)) (pRec_mono P (Finset.subset_univ _)) (le_of_lt hp123) (le_of_lt hp13)
      have hnη : 0 ≤ (n : ℝ) * η := mul_nonneg (le_of_lt hnR_pos) (le_of_lt hη_pos)
      have hm1 := mul_le_mul_of_nonneg_right hc1 hnη
      have hm2 := mul_le_mul_of_nonneg_right hc2 hnη
      have hm3 := mul_le_mul_of_nonneg_right hc3 hnη
      linarith only [h1, h2, h3, hm1, hm2, hm3]
    have hPhi2_ge : (n : ℝ) * (Phi2 P R - 3 * η) ≤
        (pRec P {1, 2, 3} / pRec P Finset.univ) * (countQPrefix p.2 hpp 0 {1} : ℝ) +
        (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ)) *
          (countQPrefix p.2 hpp 0 {2} : ℝ) +
        (pRec P {1} / pRec P {0, 1, 2}) * (countQPrefix p.2 hpp 0 {3} : ℝ) := by
      unfold Phi2
      have h1 := mul_le_mul_of_nonneg_left ha12 (div_nonneg (le_of_lt hp123) (le_of_lt hpU))
      have h2 := mul_le_mul_of_nonneg_left ha13 (div_nonneg (mul_nonneg (le_of_lt hp1) (le_of_lt hp123))
        (mul_nonneg (le_of_lt hp12) (le_of_lt hpU)))
      have h3 := mul_le_mul_of_nonneg_left ha14 (div_nonneg (le_of_lt hp1) (le_of_lt hp012))
      have hc1 : pRec P {1, 2, 3} / pRec P Finset.univ ≤ 1 := (div_le_one hpU).mpr (pRec_mono P (Finset.subset_univ _))
      have hc2 : pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ) ≤ 1 := by
        rw [div_le_one (mul_pos hp12 hpU)]
        exact mul_le_mul (pRec_mono P (by decide)) (pRec_mono P (Finset.subset_univ _)) (le_of_lt hp123) (le_of_lt hp12)
      have hc3 : pRec P {1} / pRec P {0, 1, 2} ≤ 1 := (div_le_one hp012).mpr (pRec_mono P (by decide))
      have hnη : 0 ≤ (n : ℝ) * η := mul_nonneg (le_of_lt hnR_pos) (le_of_lt hη_pos)
      have hm1 := mul_le_mul_of_nonneg_right hc1 hnη
      have hm2 := mul_le_mul_of_nonneg_right hc2 hnη
      have hm3 := mul_le_mul_of_nonneg_right hc3 hnη
      linarith only [h1, h2, h3, hm1, hm2, hm3]
    have hmax_ge : (n : ℝ) * (max (Phi1 P R) (Phi2 P R) - 3 * η) ≤
        max ((pRec P {1, 2, 3} / pRec P Finset.univ) * (countQPrefix p.2 hpp 0 {1} : ℝ) +
             (pRec P {1} / pRec P {0, 1, 3}) * (countQPrefix p.2 hpp 0 {2} : ℝ) +
             (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ)) *
               (countQPrefix p.2 hpp 0 {3} : ℝ))
            ((pRec P {1, 2, 3} / pRec P Finset.univ) * (countQPrefix p.2 hpp 0 {1} : ℝ) +
             (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ)) *
               (countQPrefix p.2 hpp 0 {2} : ℝ) +
             (pRec P {1} / pRec P {0, 1, 2}) * (countQPrefix p.2 hpp 0 {3} : ℝ)) := by
      have hsm : max (Phi1 P R) (Phi2 P R) - 3 * η = max (Phi1 P R - 3 * η) (Phi2 P R - 3 * η) := by
        rcases le_total (Phi1 P R) (Phi2 P R) with hle | hle <;>
          simp [max_eq_right, max_eq_left, hle, sub_le_sub_right]
      rw [hsm, mul_max_of_nonneg _ _ (le_of_lt hnR_pos)]
      exact max_le_max hPhi1_ge hPhi2_ge
    -- Bound `phase2FanoSlack` on `p`:
    have hslack_le :
        phase2FanoSlack P (countQPrefix p.2 hpp 0 {1}) (countQPrefix p.2 hpp 0 {2}) (countQPrefix p.2 hpp 0 {3})
          (countQPrefix p.2 hpp 1 {0})
          (Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {2} ∨ recOfPrefix p.2 hpp 1 j = {0, 2})).card
          (Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {3} ∨ recOfPrefix p.2 hpp 1 j = {0, 3})).card
          (Finset.univ.filter (fun j : Fin (m 2) => (2 : Fin 4) ∉ recOfPrefix p.2 hpp 2 j)).card
          (Finset.univ.filter (fun j : Fin (m 3) => (3 : Fin 4) ∉ recOfPrefix p.2 hpp 3 j)).card
          (condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0)
          (condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1)
          (condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2)
          (condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3) ≤
        Cslack * (1 + (n : ℝ) * (Rsum + 4) *
          (condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0 +
           condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1 +
           condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2 +
           condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3)) := by
      have ha_le : (countQPrefix p.2 hpp 0 {1} : ℝ) + (countQPrefix p.2 hpp 0 {2} : ℝ) +
          (countQPrefix p.2 hpp 0 {3} : ℝ) ≤ (n : ℝ) * (Rsum + 4) := by
        have hdisj12 : Disjoint (Finset.univ.filter (fun j : Fin (m 0) => recOfPrefix p.2 hpp 0 j = {1}))
            (Finset.univ.filter (fun j : Fin (m 0) => recOfPrefix p.2 hpp 0 j = {2})) := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
        have hdisj123 : Disjoint
            (Finset.univ.filter (fun j : Fin (m 0) => recOfPrefix p.2 hpp 0 j = {1}) ∪
             Finset.univ.filter (fun j : Fin (m 0) => recOfPrefix p.2 hpp 0 j = {2}))
            (Finset.univ.filter (fun j : Fin (m 0) => recOfPrefix p.2 hpp 0 j = {3})) := by
          rw [Finset.disjoint_left]; intro j hj h3
          rw [Finset.mem_filter] at h3
          rcases Finset.mem_union.mp hj with h1 | h2
          · rw [Finset.mem_filter] at h1; rw [h1.2] at h3; exact absurd h3.2 (by decide)
          · rw [Finset.mem_filter] at h2; rw [h2.2] at h3; exact absurd h3.2 (by decide)
        have hleN : countQPrefix p.2 hpp 0 {1} + countQPrefix p.2 hpp 0 {2} + countQPrefix p.2 hpp 0 {3} ≤ m 0 := by
          unfold countQPrefix
          rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123]
          exact le_trans (Finset.card_le_univ _) (by simp)
        have hleR : (m 0 : ℝ) ≤ (n : ℝ) * (Rsum + 4) := by
          have h1 := hm_hi 0
          have hδr1 : δr ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
          dsimp only [Rsum]; nlinarith only [h1, hδr1, hnR_pos, hR 1, hR 2, hR 3]
        have : (countQPrefix p.2 hpp 0 {1} : ℝ) + (countQPrefix p.2 hpp 0 {2} : ℝ) +
            (countQPrefix p.2 hpp 0 {3} : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast hleN
        linarith
      have hb_le : (countQPrefix p.2 hpp 1 {0} : ℝ) +
          ((Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {2} ∨ recOfPrefix p.2 hpp 1 j = {0, 2})).card : ℝ) +
          ((Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {3} ∨ recOfPrefix p.2 hpp 1 j = {0, 3})).card : ℝ) ≤
          (n : ℝ) * (Rsum + 4) := by
        have hdisj12 : Disjoint (Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {0}))
            (Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {2} ∨ recOfPrefix p.2 hpp 1 j = {0, 2})) := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2
          rcases h2 with h2 | h2 <;> (rw [h1] at h2; exact absurd h2 (by decide))
        have hdisj123 : Disjoint
            (Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {0}) ∪
             Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {2} ∨ recOfPrefix p.2 hpp 1 j = {0, 2}))
            (Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {3} ∨ recOfPrefix p.2 hpp 1 j = {0, 3})) := by
          rw [Finset.disjoint_left]; intro j hj h3
          rw [Finset.mem_filter] at h3
          rcases Finset.mem_union.mp hj with h1 | h2
          · rw [Finset.mem_filter] at h1
            rcases h3.2 with h3 | h3 <;> (rw [h1.2] at h3; exact absurd h3 (by decide))
          · rw [Finset.mem_filter] at h2
            rcases h2.2 with h2 | h2 <;> rcases h3.2 with h3 | h3 <;> (rw [h2] at h3; exact absurd h3 (by decide))
        have hleN : countQPrefix p.2 hpp 1 {0} +
            (Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {2} ∨ recOfPrefix p.2 hpp 1 j = {0, 2})).card +
            (Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {3} ∨ recOfPrefix p.2 hpp 1 j = {0, 3})).card ≤ m 1 := by
          unfold countQPrefix
          rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123]
          exact le_trans (Finset.card_le_univ _) (by simp)
        have hleR : (m 1 : ℝ) ≤ (n : ℝ) * (Rsum + 4) := by
          have h1 := hm_hi 1
          have hδr1 : δr ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
          dsimp only [Rsum]; nlinarith only [h1, hδr1, hnR_pos, hR 0, hR 2, hR 3]
        have : (countQPrefix p.2 hpp 1 {0} : ℝ) +
            ((Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {2} ∨ recOfPrefix p.2 hpp 1 j = {0, 2})).card : ℝ) +
            ((Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {3} ∨ recOfPrefix p.2 hpp 1 j = {0, 3})).card : ℝ) ≤
            (m 1 : ℝ) := by exact_mod_cast hleN
        linarith
      have hc3_le : ((Finset.univ.filter (fun j : Fin (m 2) => (2 : Fin 4) ∉ recOfPrefix p.2 hpp 2 j)).card : ℝ) ≤
          (n : ℝ) * (Rsum + 4) := by
        have hleN : (Finset.univ.filter (fun j : Fin (m 2) => (2 : Fin 4) ∉ recOfPrefix p.2 hpp 2 j)).card ≤ m 2 :=
          le_trans (Finset.card_le_univ _) (by simp)
        have hleR : (m 2 : ℝ) ≤ (n : ℝ) * (Rsum + 4) := by
          have h1 := hm_hi 2; have hδr1 : δr ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
          dsimp only [Rsum]; nlinarith only [h1, hδr1, hnR_pos, hR 0, hR 1, hR 3]
        exact le_trans (by exact_mod_cast hleN) hleR
      have hc4_le : ((Finset.univ.filter (fun j : Fin (m 3) => (3 : Fin 4) ∉ recOfPrefix p.2 hpp 3 j)).card : ℝ) ≤
          (n : ℝ) * (Rsum + 4) := by
        have hleN : (Finset.univ.filter (fun j : Fin (m 3) => (3 : Fin 4) ∉ recOfPrefix p.2 hpp 3 j)).card ≤ m 3 :=
          le_trans (Finset.card_le_univ _) (by simp)
        have hleR : (m 3 : ℝ) ≤ (n : ℝ) * (Rsum + 4) := by
          have h1 := hm_hi 3; have hδr1 : δr ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
          dsimp only [Rsum]; nlinarith only [h1, hδr1, hnR_pos, hR 0, hR 1, hR 2]
        exact le_trans (by exact_mod_cast hleN) hleR
      have he0_nn : 0 ≤ condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0 := by unfold condErrGivenPrefix; exact estErrorProb_nonneg _ _
      have he1_nn : 0 ≤ condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1 := by unfold condErrGivenPrefix; exact estErrorProb_nonneg _ _
      have he2_nn : 0 ≤ condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2 := by unfold condErrGivenPrefix; exact estErrorProb_nonneg _ _
      have he3_nn : 0 ≤ condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3 := by unfold condErrGivenPrefix; exact estErrorProb_nonneg _ _
      let esum := condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0 +
          condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1 +
          condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2 +
          condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3
      have h1 : 1 + condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0 *
          ((countQPrefix p.2 hpp 0 {1} : ℝ) + (countQPrefix p.2 hpp 0 {2} : ℝ) + (countQPrefix p.2 hpp 0 {3} : ℝ)) ≤
          1 + (n : ℝ) * (Rsum + 4) * esum := by dsimp only [esum]; nlinarith only [ha_le, he0_nn, he1_nn, he2_nn, he3_nn, hnR_pos, hRsum_pos]
      have h2 : 1 + condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1 *
          ((countQPrefix p.2 hpp 1 {0} : ℝ) +
           ((Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {2} ∨ recOfPrefix p.2 hpp 1 j = {0, 2})).card : ℝ) +
           ((Finset.univ.filter (fun j : Fin (m 1) => recOfPrefix p.2 hpp 1 j = {3} ∨ recOfPrefix p.2 hpp 1 j = {0, 3})).card : ℝ)) ≤
          1 + (n : ℝ) * (Rsum + 4) * esum := by dsimp only [esum]; nlinarith only [hb_le, he0_nn, he1_nn, he2_nn, he3_nn, hnR_pos, hRsum_pos]
      have h3 : 1 + condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2 *
          ((Finset.univ.filter (fun j : Fin (m 2) => (2 : Fin 4) ∉ recOfPrefix p.2 hpp 2 j)).card : ℝ) ≤
          1 + (n : ℝ) * (Rsum + 4) * esum := by dsimp only [esum]; nlinarith only [hc3_le, he0_nn, he1_nn, he2_nn, he3_nn, hnR_pos, hRsum_pos]
      have h4 : 1 + condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3 *
          ((Finset.univ.filter (fun j : Fin (m 3) => (3 : Fin 4) ∉ recOfPrefix p.2 hpp 3 j)).card : ℝ) ≤
          1 + (n : ℝ) * (Rsum + 4) * esum := by dsimp only [esum]; nlinarith only [hc4_le, he0_nn, he1_nn, he2_nn, he3_nn, hnR_pos, hRsum_pos]
      unfold phase2FanoSlack
      have hc1_nn : 0 ≤ (1 / D4 P) * (1 + pRec P {1} / pRec P {1, 2} + pRec P {1} / pRec P {1, 3}) := by positivity
      have hc2_nn : 0 ≤ 1 / D4 P := by positivity
      have hc3_nn : 0 ≤ pRec P {1, 2} / (D4 P * pRec P {2}) := by positivity
      have hc4_nn : 0 ≤ pRec P {1, 3} / (D4 P * pRec P {3}) := by positivity
      dsimp only [Cslack]
      have h1' := mul_le_mul_of_nonneg_left h1 hc1_nn
      have h2' := mul_le_mul_of_nonneg_left h2 hc2_nn
      have h3' := mul_le_mul_of_nonneg_left h3 hc3_nn
      have h4' := mul_le_mul_of_nonneg_left h4 hc4_nn
      linarith only [h1', h2', h3', h4']
    -- Put `hn2_le`, `hc3_ge`, `hc4_ge`, `hb_ge`, `hmax_ge`, and `hslack_le` into `hconv`!
    have hcoeff3 : 0 ≤ pRec P {1, 2} / (D4 P * pRec P {2}) := by positivity
    have hcoeff4 : 0 ≤ pRec P {1, 3} / (D4 P * pRec P {3}) := by positivity
    have hcoeffD : 0 ≤ 1 / D4 P := by positivity
    unfold Psi
    dsimp only [Cη, Rsum] at hn2_le hslack_le ⊢
    have hmul3 := mul_le_mul_of_nonneg_left hc3_ge hcoeff3
    have hmul4 := mul_le_mul_of_nonneg_left hc4_ge hcoeff4
    have hmulD := mul_le_mul_of_nonneg_left (add_le_add hb_ge hmax_ge) hcoeffD
    have hring : (n : ℝ) * ((R 0 + R 1 + R 2 + R 3) / pRec P Finset.univ +
        pRec P {1, 2} / (D4 P * pRec P {2}) * c3Term P R +
        pRec P {1, 3} / (D4 P * pRec P {3}) * c4Term P R +
        (bTerm P R + max (Phi1 P R) (Phi2 P R)) / D4 P - 1 -
        (2 + 7 * (pRec P {1, 2} / (D4 P * pRec P {2})) +
          7 * (pRec P {1, 3} / (D4 P * pRec P {3})) + 8 / D4 P - 1) * η) =
        (1 / D4 P) * ((n : ℝ) * (bTerm P R - 5 * η) + (n : ℝ) * (max (Phi1 P R) (Phi2 P R) - 3 * η)) +
        pRec P {1, 2} / (D4 P * pRec P {2}) * ((n : ℝ) * (c3Term P R - 7 * η)) +
        pRec P {1, 3} / (D4 P * pRec P {3}) * ((n : ℝ) * (c4Term P R - 7 * η)) -
        ((n : ℝ) - (n : ℝ) * ((R 0 + R 1 + R 2 + R 3) / pRec P Finset.univ - η)) := by ring
    linarith only [hconv, hn2_le, hslack_le, hmul3, hmul4, hmulD, hring]
  -- Step 3: Average `hT_pointwise` over `p ∈ Tset` with weights `(iidDist P p.1.1).pmf p.2`!
  have havg := Finset.sum_le_sum (s := Tset) fun p hpT =>
    mul_le_mul_of_nonneg_left (hT_pointwise p hpT) ((iidDist P p.1.1).nonneg p.2)
  rw [← Finset.sum_mul] at havg
  -- Bound the RHS using `sum_prefix_condErr_le`!
  have hT_valid : ∀ p ∈ Tset, isPhase1Prefix (Mtot m) p.2 := fun p hpT =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hpT).1).2
  have herr_sum : ∀ k : Fin 4,
      (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 *
        condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 k) ≤ δε := fun k =>
    le_trans (sum_prefix_condErr_le P code Tset hT_valid k)
      (le_trans (twoPhaseRecvErr_le P code k) herr_j)
  have hRHS_le :
      (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 *
        (Cslack * (1 + (n : ℝ) * (Rsum + 4) *
          (condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0 +
           condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1 +
           condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2 +
           condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3)))) ≤
      W * Cslack + Cslack * (n : ℝ) * (Rsum + 4) * (4 * δε) := by
    have hrewrite :
        (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 *
          (Cslack * (1 + (n : ℝ) * (Rsum + 4) *
            (condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0 +
             condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1 +
             condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2 +
             condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3)))) =
        W * Cslack + Cslack * (n : ℝ) * (Rsum + 4) *
          ((∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 * condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0) +
           (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 * condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1) +
           (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 * condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2) +
           (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 * condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3)) := by
      dsimp only [W]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrewrite]
    have hcoeff : 0 ≤ Cslack * (n : ℝ) * (Rsum + 4) :=
      mul_nonneg (mul_nonneg (le_of_lt hCslack_pos) (le_of_lt hnR_pos)) (by linarith only [hRsum_pos])
    have hsum4 : (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 * condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 0) +
        (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 * condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 1) +
        (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 * condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 2) +
        (∑ p ∈ Tset, (iidDist P p.1.1).pmf p.2 * condErrGivenPrefix (Nat.le_of_lt_succ p.1.2) P code p.2 3) ≤ 4 * δε :=
      by linarith only [herr_sum 0, herr_sum 1, herr_sum 2, herr_sum 3]
    have hm := mul_le_mul_of_nonneg_left hsum4 hcoeff
    linarith only [hm]
  -- Divide by `W * n > 0`!
  have h1 : W * ((n : ℝ) * (Psi P R - 1 - (Cη - 1) * η)) ≤
      W * Cslack + Cslack * (n : ℝ) * (Rsum + 4) * (4 * δε) := le_trans havg hRHS_le
  -- Check `Cslack / n ≤ η / 2` and `4 * Cslack * (Rsum + 4) * δε / W ≤ η / 2`:
  have hN_slack : 4 * Cslack / η < (n : ℝ) := by
    have h1a : max (4 * Cslack / η) (max (16 / (η * pRec P Finset.univ)) 1) < (N0 : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN0
    have h1' : 4 * Cslack / η < (N0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) h1a
    have h2' : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    exact lt_of_lt_of_le h1' h2'
  have hterm1 : W * Cslack ≤ W * ((n : ℝ) * (η / 2)) := by
    have h2 : Cslack ≤ (n : ℝ) * (η / 2) := by
      have hlt := (div_lt_iff₀ hη_pos).mp hN_slack
      have hhalf : (n : ℝ) * (η / 2) = (n : ℝ) * η / 2 := by ring
      linarith only [hlt, hhalf, hCslack_pos]
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt hW_pos)
  have hterm2 : Cslack * (n : ℝ) * (Rsum + 4) * (4 * δε) ≤ W * ((n : ℝ) * (η / 2)) := by
    have hδε2 : δε ≤ η / (16 * Cslack * (Rsum + 4)) := min_le_right (1 / 12 : ℝ) _
    have h16_pos : (0 : ℝ) < 16 := by norm_num
    have hR4_pos : (0 : ℝ) < Rsum + 4 := add_pos hRsum_pos (by norm_num)
    have hden_pos : 0 < 16 * Cslack * (Rsum + 4) := mul_pos (mul_pos h16_pos hCslack_pos) hR4_pos
    have h2 : 16 * Cslack * (Rsum + 4) * δε ≤ η := by
      have := (le_div_iff₀ hden_pos).mp hδε2
      linarith only [this]
    have h3 : Cslack * (Rsum + 4) * (4 * δε) ≤ (1 / 2 : ℝ) * (η / 2) := by
      have hmul4 : 16 * Cslack * (Rsum + 4) * δε = 4 * (Cslack * (Rsum + 4) * (4 * δε)) := by ring
      linarith only [h2, hmul4]
    have h4 : Cslack * (Rsum + 4) * (4 * δε) ≤ W * (η / 2) :=
      le_trans h3 (mul_le_mul_of_nonneg_right hW_ge_half (by linarith only [hη_pos]))
    have h5 := mul_le_mul_of_nonneg_right h4 (le_of_lt hnR_pos)
    have h5a : Cslack * (n : ℝ) * (Rsum + 4) * (4 * δε) = Cslack * (Rsum + 4) * (4 * δε) * (n : ℝ) := by ring
    have h5b : W * ((n : ℝ) * (η / 2)) = W * (η / 2) * (n : ℝ) := by ring
    linarith only [h5, h5a, h5b]
  have hfinal : W * (n : ℝ) * (Psi P R - 1 - (Cη - 1) * η) ≤ W * (n : ℝ) * η := by
    have ha : W * ((n : ℝ) * (Psi P R - 1 - (Cη - 1) * η)) = W * (n : ℝ) * (Psi P R - 1 - (Cη - 1) * η) := by ring
    have hb : W * ((n : ℝ) * (η / 2)) + W * ((n : ℝ) * (η / 2)) = W * (n : ℝ) * η := by ring
    linarith only [h1, hterm1, hterm2, ha, hb]
  have hWn_pos : 0 < W * (n : ℝ) := mul_pos hW_pos hnR_pos
  have hle : Psi P R - 1 - (Cη - 1) * η ≤ η := le_of_mul_le_mul_left hfinal hWn_pos
  linarith only [hle]

end TypicalPrefixAveraging

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
