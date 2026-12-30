import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseStep

/-!
# Two-Phase Converse (Proposition 1)

Formalizes Definition 1 (two-phase codes) and Proposition 1 (`prop:twophase`) of
*The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast
Erasure Channels With Feedback and Four or More Receivers*:

If a sequence of two-phase codes over `Fq` (`2 ≤ |Fq|`) for a four-receiver erasure broadcast
channel `P` (with `p(k) > 0` for all `k`) achieves rate vector `R ≥ 0` with vanishing error
probability, then `Ψ(R) ≤ 1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

/-! ### Finite Chebyshev Concentration on `iidDist` -/

section ChebyshevIID

variable {α : Type*} [Fintype α]

/-- Number of coordinates in `x : Fin N → α` satisfying a decidable predicate `A`. -/
def countPred (A : α → Prop) [DecidablePred A] {N : ℕ} (x : Fin N → α) : ℕ :=
  (Finset.univ.filter (fun t : Fin N => A (x t))).card

/-- Probability of a decidable predicate `A` under `Q : ProbDist α`. -/
def probPred (Q : ProbDist α) (A : α → Prop) [DecidablePred A] : ℝ :=
  ∑ a : α, if A a then Q.pmf a else 0

lemma probPred_nonneg (Q : ProbDist α) (A : α → Prop) [DecidablePred A] :
    0 ≤ probPred Q A :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> [exact Q.nonneg a; exact le_rfl]

lemma probPred_le_one (Q : ProbDist α) (A : α → Prop) [DecidablePred A] :
    probPred Q A ≤ 1 := by
  calc probPred Q A
      ≤ ∑ a : α, Q.pmf a := Finset.sum_le_sum fun a _ => by
        split_ifs <;> [exact le_rfl; exact Q.nonneg a]
    _ = 1 := Q.sum_one

/-- First moment of `countPred A` under `iidDist Q N` is `N * probPred Q A`. -/
lemma expected_countPred (Q : ProbDist α) (A : α → Prop) [DecidablePred A] (N : ℕ) :
    ∑ x : Fin N → α, (iidDist Q N).pmf x * (countPred A x : ℝ) =
      (N : ℝ) * probPred Q A := by
  have hcast : ∀ x : Fin N → α,
      (countPred A x : ℝ) = ∑ t : Fin N, if A (x t) then (1 : ℝ) else 0 := by
    intro x
    unfold countPred
    rw [Finset.sum_boole]
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ t : Fin N,
      (∑ x : Fin N → α, (iidDist Q N).pmf x * if A (x t) then (1 : ℝ) else 0) =
        probPred Q A := by
    intro t
    have h := iidDist_sum_coord Q (fun a => if A a then (1 : ℝ) else 0) t
    rw [h]
    unfold probPred
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Variance bound for `countPred A` under `iidDist Q N`:
`E[(countPred A - N p)^2] = N p (1 - p) ≤ N`. -/
lemma variance_countPred_le (Q : ProbDist α) (A : α → Prop) [DecidablePred A] (N : ℕ) :
    ∑ x : Fin N → α, (iidDist Q N).pmf x * ((countPred A x : ℝ) - (N : ℝ) * probPred Q A) ^ 2 ≤
      (N : ℝ) := by
  let p := probPred Q A
  let f : α → ℝ := fun a => (if A a then (1 : ℝ) else 0) - p
  have hf_mean : ∑ a : α, Q.pmf a * f a = 0 := by
    have h1 : ∑ a : α, Q.pmf a * (if A a then (1 : ℝ) else 0) = p := by
      unfold p probPred
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    have h2 : ∑ a : α, Q.pmf a * f a =
        (∑ a : α, Q.pmf a * (if A a then (1 : ℝ) else 0)) - p * (∑ a : α, Q.pmf a) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by dsimp only [f]; ring
    rw [h2, h1, Q.sum_one]; ring
  have hf_sq : ∑ a : α, Q.pmf a * (f a) ^ 2 ≤ 1 := by
    have hp0 : 0 ≤ p := probPred_nonneg Q A
    have hp1 : p ≤ 1 := probPred_le_one Q A
    calc ∑ a : α, Q.pmf a * (f a) ^ 2
        ≤ ∑ a : α, Q.pmf a * 1 := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Q.nonneg a)
          dsimp only [f]
          split_ifs <;> nlinarith
      _ = 1 := by simp [Q.sum_one]
  have hdiff : ∀ x : Fin N → α,
      (countPred A x : ℝ) - (N : ℝ) * p = ∑ t : Fin N, f (x t) := by
    intro x
    have hc : (countPred A x : ℝ) = ∑ t : Fin N, if A (x t) then (1 : ℝ) else 0 := by
      unfold countPred; rw [Finset.sum_boole]
    rw [hc]
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  dsimp only [p] at hdiff
  simp_rw [hdiff]
  have hsq : ∀ x : Fin N → α,
      (∑ t : Fin N, f (x t)) ^ 2 = ∑ t : Fin N, ∑ s : Fin N, f (x t) * f (x s) := by
    intro x; rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ t : Fin N,
      (∑ x : Fin N → α, ∑ s : Fin N, (iidDist Q N).pmf x * (f (x t) * f (x s))) =
        ∑ a : α, Q.pmf a * (f a) ^ 2 := by
    intro t
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single t]
    · have h := iidDist_sum_coord Q (fun a => (f a) ^ 2) t
      simp_rw [← sq]; exact h
    · intro s _ hst
      have h := iidDist_sum_two_coords Q f f hst.symm
      rw [h, hf_mean, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ t) hm
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (N : ℝ) * (∑ a : α, Q.pmf a * (f a) ^ 2)
      ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hf_sq (Nat.cast_nonneg N)
    _ = (N : ℝ) := mul_one _

/-- Chebyshev inequality for `countPred A` under `iidDist Q N`:
`Pr[|countPred A - N p| ≥ δ] ≤ N / δ^2` for any `δ > 0`. -/
lemma chebyshev_countPred (Q : ProbDist α) (A : α → Prop) [DecidablePred A] (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ x : Fin N → α,
      if δ ≤ |(countPred A x : ℝ) - (N : ℝ) * probPred Q A| then (iidDist Q N).pmf x else 0) ≤
      (N : ℝ) / δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [le_div_iff₀ hδ2, Finset.sum_mul]
  calc ∑ x : Fin N → α,
        (if δ ≤ |(countPred A x : ℝ) - (N : ℝ) * probPred Q A| then (iidDist Q N).pmf x else 0) * δ ^ 2
      ≤ ∑ x : Fin N → α,
        (iidDist Q N).pmf x * ((countPred A x : ℝ) - (N : ℝ) * probPred Q A) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h
        · refine mul_le_mul_of_nonneg_left ?_ ((iidDist Q N).nonneg x)
          have hsq : δ ^ 2 ≤ (|(countPred A x : ℝ) - (N : ℝ) * probPred Q A|) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg ((countPred A x : ℝ) - (N : ℝ) * probPred Q A)]) h
          rwa [sq_abs] at hsq
        · rw [zero_mul]
          exact mul_nonneg ((iidDist Q N).nonneg x) (sq_nonneg _)
    _ ≤ (N : ℝ) := variance_countPred_le Q A N

end ChebyshevIID

/-! ### Phase-1 Stopping Time and Exact Factorization -/

section Phase1Factorization

/-- List of time indices `t : Fin n` at which `E t` is nonempty, in increasing order. -/
def nonemptySlots {n : ℕ} (E : Fin n → Finset (Fin 4)) : List (Fin n) :=
  (List.finRange n).filter (fun t => decide (E t).Nonempty)

lemma nonemptySlots_length {n : ℕ} (E : Fin n → Finset (Fin 4)) :
    (nonemptySlots E).length = countPred (fun S : Finset (Fin 4) => S.Nonempty) E := by
  classical
  unfold nonemptySlots countPred
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hcard : ((List.finRange n).filter (fun t => decide (E t).Nonempty)).length =
      (((List.finRange n).filter (fun t => decide (E t).Nonempty)).toFinset).card :=
    (List.toFinset_card_of_nodup (hnodup.filter _)).symm
  rw [hcard]
  congr 1; ext t
  simp [List.mem_filter, List.mem_finRange]

/-- Whether Phase 1 completes within `n` channel uses when `Mtot` packets must be released. -/
def phase1Done (Mtot : ℕ) {n : ℕ} (E : Fin n → Finset (Fin 4)) : Prop :=
  Mtot ≤ (nonemptySlots E).length

instance (Mtot : ℕ) {n : ℕ} : DecidablePred (phase1Done Mtot (n := n)) :=
  fun E => inferInstanceAs (Decidable (Mtot ≤ (nonemptySlots E).length))

/-- The `Mtot` first-reception sets produced by Phase 1 when `phase1Done Mtot E` holds. -/
def firstRecVec (Mtot : ℕ) {n : ℕ} (E : Fin n → Finset (Fin 4))
    (h : phase1Done Mtot E) : Fin Mtot → Finset (Fin 4) :=
  fun j => E ((nonemptySlots E)[j.1]'(lt_of_lt_of_le j.2 h))

/-- Phase-1 length `n1 ≤ n` (number of slots used in Phase 1; `0` if `Mtot = 0` or not done). -/
def phase1Len (Mtot : ℕ) {n : ℕ} (E : Fin n → Finset (Fin 4)) : ℕ :=
  if h : 0 < Mtot ∧ Mtot ≤ (nonemptySlots E).length then
    ((nonemptySlots E)[Mtot - 1]'(by omega)).1 + 1
  else 0

lemma phase1Len_le (Mtot : ℕ) {n : ℕ} (E : Fin n → Finset (Fin 4)) :
    phase1Len Mtot E ≤ n := by
  unfold phase1Len
  split_ifs with h
  · exact Nat.succ_le_of_lt ((nonemptySlots E)[Mtot - 1]'(by omega)).2
  · exact Nat.zero_le n

/-- Conditional reception law given `S.Nonempty`: `P_ne(S) = P(S) / p(C)` for `S ≠ ∅`, `0` for `∅`. -/
noncomputable def condNonemptyLaw (P : ReceptionLaw 4)
    (hpU : 0 < pRec P Finset.univ) : ProbDist (Finset (Fin 4)) where
  pmf S := if S.Nonempty then P.pmf S / pRec P Finset.univ else 0
  nonneg S := by
    split_ifs
    · exact div_nonneg (P.nonneg S) (le_of_lt hpU)
    · exact le_rfl
  sum_one := by
    have hsum : (∑ S : Finset (Fin 4), if S.Nonempty then P.pmf S else 0) =
        pRec P Finset.univ := by
      unfold pRec
      refine Finset.sum_congr rfl fun S _ => by simp [Finset.inter_univ]
    calc ∑ S : Finset (Fin 4), (if S.Nonempty then P.pmf S / pRec P Finset.univ else 0)
        = (∑ S : Finset (Fin 4), if S.Nonempty then P.pmf S else 0) / pRec P Finset.univ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
      _ = pRec P Finset.univ / pRec P Finset.univ := by rw [hsum]
      _ = 1 := div_self (ne_of_gt hpU)

lemma condNonemptyLaw_pmf_nonempty (P : ReceptionLaw 4) (hpU : 0 < pRec P Finset.univ)
    {S : Finset (Fin 4)} (hS : S.Nonempty) :
    (condNonemptyLaw P hpU).pmf S = P.pmf S / pRec P Finset.univ := by
  simp [condNonemptyLaw, hS]

/-- Exact Phase-1 factorization: for any `Mtot` and any predicate `B` on the `Mtot`
first-reception sets, the probability under `iidDist P n` that Phase 1 completes and
`B (firstRecVec Mtot E h)` holds is bounded above by the probability of `B` under
`iidDist (condNonemptyLaw P hpU) Mtot`. -/
lemma prob_phase1_firstRec_le (P : ReceptionLaw 4) (hpU : 0 < pRec P Finset.univ)
    (n Mtot : ℕ) (B : (Fin Mtot → Finset (Fin 4)) → Prop) [DecidablePred B] :
    (∑ E : Fin n → Finset (Fin 4),
      if h : phase1Done Mtot E then
        if B (firstRecVec Mtot E h) then (iidDist P n).pmf E else 0
      else 0) ≤
    ∑ v : Fin Mtot → Finset (Fin 4),
      if B v then (iidDist (condNonemptyLaw P hpU) Mtot).pmf v else 0 := by
  classical
  -- Map each `E` with `phase1Done Mtot E` to `(posList E, rest E, firstRecVec Mtot E h)`:
  -- more simply, group by `I = (nonemptySlots E).take Mtot` (a list of `Mtot` distinct indices in `Fin n`)
  -- and `E_after` (the values of `E` outside `I`!).
  -- Given `E` with `phase1Done Mtot E`, let `mask E : Fin n → Option (Fin Mtot)` record
  -- which `j : Fin Mtot` (if any) has `(nonemptySlots E)[j] = t`, and let `bg E : Fin n → Finset (Fin 4)`
  -- replace those `Mtot` slots by `∅` (keeping all other slots identical).
  let posOf (E : Fin n → Finset (Fin 4)) (h : phase1Done Mtot E) : Fin Mtot → Fin n :=
    fun j => (nonemptySlots E)[j.1]'(lt_of_lt_of_le j.2 h)
  have hpos_inj : ∀ E (h : phase1Done Mtot E), Function.Injective (posOf E h) := by
    intro E h j₁ j₂ hEq
    have hnd : (nonemptySlots E).Nodup := (List.nodup_finRange n).filter _
    have hidx : j₁.1 = j₂.1 :=
      (List.Nodup.getElem_inj_iff hnd).mp hEq
    exact Fin.ext hidx
  have hpos_ne : ∀ E (h : phase1Done Mtot E) (j : Fin Mtot), (E (posOf E h j)).Nonempty := by
    intro E h j
    have hmem : posOf E h j ∈ nonemptySlots E := List.getElem_mem _
    unfold nonemptySlots at hmem
    rw [List.mem_filter] at hmem
    exact of_decide_eq_true hmem.2
  -- For any fixed `E` with `phase1Done Mtot E`, `E` is completely determined by
  -- `(posOf E h, bg E h, firstRecVec Mtot E h)`, where `bg E h t = if t ∈ range (posOf E h) then ∅ else E t`.
  -- Moreover, swapping `firstRecVec Mtot E h` to ANY `v : Fin Mtot → Finset (Fin 4)` with all
  -- `v j` nonempty produces a valid `E'` with the EXACT SAME `posOf` and `bg`!
  let bgOf (E : Fin n → Finset (Fin 4)) (h : phase1Done Mtot E) : Fin n → Finset (Fin 4) :=
    fun t => if t ∈ Finset.univ.image (posOf E h) then ∅ else E t
  let rebuild (pos : Fin Mtot → Fin n) (bg : Fin n → Finset (Fin 4))
      (v : Fin Mtot → Finset (Fin 4)) : Fin n → Finset (Fin 4) :=
    fun t => if ht : ∃ j : Fin Mtot, pos j = t then v (Classical.choose ht) else bg t
  -- Weight of a `(pos, bg)` pair: product of `P.pmf (bg t)` for `t ∉ image pos`, times `p(C)^Mtot`.
  let W (pos : Fin Mtot → Fin n) (bg : Fin n → Finset (Fin 4)) : ℝ :=
    (∏ t ∈ Finset.univ \ Finset.univ.image pos, P.pmf (bg t)) * (pRec P Finset.univ) ^ Mtot
  have hpmf_eq : ∀ E (h : phase1Done Mtot E),
      (iidDist P n).pmf E =
        W (posOf E h) (bgOf E h) *
          (iidDist (condNonemptyLaw P hpU) Mtot).pmf (firstRecVec Mtot E h) := by
    intro E h
    unfold iidDist W
    dsimp only
    let S := Finset.univ.image (posOf E h)
    have hsplit : (∏ t : Fin n, P.pmf (E t)) =
        (∏ t ∈ Finset.univ \ S, P.pmf (E t)) * (∏ t ∈ S, P.pmf (E t)) := by
      rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ S)]
    rw [hsplit]
    have hbg_eq : (∏ t ∈ Finset.univ \ S, P.pmf (E t)) =
        ∏ t ∈ Finset.univ \ S, P.pmf (bgOf E h t) := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have ht' : t ∉ S := (Finset.mem_sdiff.mp ht).2
      simp only [bgOf, S, ht', ite_false]
    have hS_eq : (∏ t ∈ S, P.pmf (E t)) =
        (pRec P Finset.univ) ^ Mtot *
          ∏ j : Fin Mtot, (condNonemptyLaw P hpU).pmf (firstRecVec Mtot E h j) := by
      rw [Finset.prod_image (fun a _ b _ hab => hpos_inj E h hab)]
      have hterm : ∀ j : Fin Mtot,
          P.pmf (E (posOf E h j)) =
            pRec P Finset.univ * (condNonemptyLaw P hpU).pmf (firstRecVec Mtot E h j) := by
        intro j
        unfold firstRecVec
        rw [condNonemptyLaw_pmf_nonempty P hpU (hpos_ne E h j)]
        dsimp only [posOf]
        field_simp [ne_of_gt hpU]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hbg_eq, hS_eq]; ring
  let validE := Finset.univ.filter (fun E : Fin n → Finset (Fin 4) => phase1Done Mtot E)
  by_cases hM0 : Mtot = 0
  · subst hM0
    have hsub : ∀ E : Fin n → Finset (Fin 4),
        (if h : phase1Done 0 E then if B (firstRecVec 0 E h) then (iidDist P n).pmf E else 0 else 0) =
        (if B Fin.elim0 then (iidDist P n).pmf E else 0) := by
      intro E
      have hd : phase1Done 0 E := Nat.zero_le _
      have hv : firstRecVec 0 E hd = Fin.elim0 := funext fun j => Fin.elim0 j
      simp [hd, hv]
    simp_rw [hsub]
    by_cases hB : B Fin.elim0
    · simp only [hB, ite_true, (iidDist P n).sum_one]
      have h1 : (∑ v : Fin 0 → Finset (Fin 4),
          if B v then (iidDist (condNonemptyLaw P hpU) 0).pmf v else 0) =
          (iidDist (condNonemptyLaw P hpU) 0).pmf Fin.elim0 := by
        rw [Finset.sum_eq_single Fin.elim0]
        · simp [hB]
        · intro v _ hne; exact absurd (funext fun j => Fin.elim0 j) hne
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h1]
      simp [iidDist]
    · simp only [hB, ite_false, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact (iidDist (condNonemptyLaw P hpU) 0).nonneg v
        · exact le_rfl
  · -- Now `0 < Mtot`. If `n = 0`, `phase1Done Mtot E` is false for all `E`.
    by_cases hn0 : n = 0
    · subst hn0
      have hfalse : ∀ E : Fin 0 → Finset (Fin 4), ¬ phase1Done Mtot E := by
        intro E; unfold phase1Done nonemptySlots; simp; omega
      simp only [hfalse, dite_false, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact (iidDist (condNonemptyLaw P hpU) Mtot).nonneg v
        · exact le_rfl
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      -- Define `key E` cleanly using `⟨0, hn_pos⟩` as default.
      let key (E : Fin n → Finset (Fin 4)) : (Fin Mtot → Fin n) × (Fin n → Finset (Fin 4)) :=
        if h : phase1Done Mtot E then (posOf E h, bgOf E h) else (fun _ => ⟨0, hn_pos⟩, fun _ => ∅)
      let allKeys := validE.image key
      -- Key fact: for any `pb ∈ allKeys` and any `v` with all `v j` nonempty, `rebuild pb.1 pb.2 v`
      -- satisfies `phase1Done Mtot`, `key = pb`, and `firstRecVec = v`!
      have hrebuild_props : ∀ pb ∈ allKeys, ∀ v : Fin Mtot → Finset (Fin 4),
          (∀ j, (v j).Nonempty) →
          ∃ h : phase1Done Mtot (rebuild pb.1 pb.2 v),
            posOf (rebuild pb.1 pb.2 v) h = pb.1 ∧
            bgOf (rebuild pb.1 pb.2 v) h = pb.2 ∧
            firstRecVec Mtot (rebuild pb.1 pb.2 v) h = v := by
        intro pb hpb v hv
        rcases Finset.mem_image.mp hpb with ⟨E₀, hE₀, rfl⟩
        have hdone₀ : phase1Done Mtot E₀ := (Finset.mem_filter.mp hE₀).2
        dsimp only [key]
        rw [dif_pos hdone₀]
        dsimp only
        let pos := posOf E₀ hdone₀
        let bg := bgOf E₀ hdone₀
        let E' := rebuild pos bg v
        -- Show `E' t` is nonempty iff `E₀ t` is nonempty for all `t : Fin n`!
        have hne_iff : ∀ t : Fin n, (E' t).Nonempty ↔ (E₀ t).Nonempty := by
          intro t
          dsimp only [E', rebuild]
          split_ifs with ht
          · rcases ht with ⟨j, rfl⟩
            have hj : pos (Classical.choose (⟨j, rfl⟩ : ∃ j', pos j' = pos j)) = pos j :=
              Classical.choose_spec (⟨j, rfl⟩ : ∃ j', pos j' = pos j)
            exact ⟨fun _ => hpos_ne E₀ hdone₀ j, fun _ => hv _⟩
          · push_neg at ht
            have htS : t ∉ Finset.univ.image pos := by
              simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              exact ht
            simp only [bg, bgOf, pos, htS, ite_false]
        have hslots : nonemptySlots E' = nonemptySlots E₀ := by
          unfold nonemptySlots
          refine List.filter_congr fun t _ => by simp [hne_iff t]
        have hdone' : phase1Done Mtot E' := by
          unfold phase1Done; rw [hslots]; exact hdone₀
        have hpos' : posOf E' hdone' = pos := by
          funext j; dsimp only [posOf, pos]; simp [hslots]
        have hbg' : bgOf E' hdone' = bg := by
          funext t; dsimp only [bgOf, bg]; rw [hpos']
          by_cases htS : t ∈ Finset.univ.image pos
          · simp only [pos, htS, ite_true]
          · simp only [htS, ite_false]
            have hnex : ¬ ∃ j : Fin Mtot, pos j = t := fun ⟨j, hj⟩ =>
              htS (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
            dsimp only [E', rebuild]; rw [dif_neg hnex]
        have hfirst' : firstRecVec Mtot E' hdone' = v := by
          funext j
          dsimp only [firstRecVec]
          have hget : (nonemptySlots E')[j.1]'(lt_of_lt_of_le j.2 hdone') = pos j := by
            dsimp only [pos, posOf]; simp [hslots]
          rw [hget]
          dsimp only [E', rebuild]
          have hex : ∃ j' : Fin Mtot, pos j' = pos j := ⟨j, rfl⟩
          rw [dif_pos hex]
          have hch : Classical.choose hex = j := hpos_inj E₀ hdone₀ (Classical.choose_spec hex)
          rw [hch]
        exact ⟨hdone', hpos', hbg', hfirst'⟩
      -- Sum of `W pb.1 pb.2` over `pb ∈ allKeys` is `≤ 1` (it equals `Pr[phase1Done Mtot E] ≤ 1`)!
      have hsumW_le_one : ∑ pb ∈ allKeys, W pb.1 pb.2 ≤ 1 := by
        have hW_eq : ∀ pb ∈ allKeys,
            W pb.1 pb.2 =
              ∑ E ∈ validE.filter (fun E => key E = pb), (iidDist P n).pmf E := by
          intro pb hpb
          have hsum_v : ∑ v : Fin Mtot → Finset (Fin 4),
              (iidDist (condNonemptyLaw P hpU) Mtot).pmf v = 1 :=
            (iidDist (condNonemptyLaw P hpU) Mtot).sum_one
          have hne_v : ∀ v : Fin Mtot → Finset (Fin 4),
              (¬ ∀ j, (v j).Nonempty) →
              (iidDist (condNonemptyLaw P hpU) Mtot).pmf v = 0 := by
            intro v hnot
            push_neg at hnot
            rcases hnot with ⟨j, hj⟩
            unfold iidDist; dsimp only
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [condNonemptyLaw, hj])
          let neV := Finset.univ.filter (fun v : Fin Mtot → Finset (Fin 4) => ∀ j, (v j).Nonempty)
          have hsum_neV : ∑ v ∈ neV, (iidDist (condNonemptyLaw P hpU) Mtot).pmf v = 1 := by
            rw [← hsum_v]
            refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
            exact hne_v v (by simpa [neV] using hv)
          rw [← mul_one (W pb.1 pb.2), ← hsum_neV, Finset.mul_sum]
          refine Finset.sum_bij (fun v _ => rebuild pb.1 pb.2 v) ?_ ?_ ?_ ?_
          · intro v hv
            have hv' : ∀ j, (v j).Nonempty := (Finset.mem_filter.mp hv).2
            obtain ⟨hdone', hpos', hbg', _⟩ := hrebuild_props pb hpb v hv'
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdone'⟩, ?_⟩
            simp [key, hdone', hpos', hbg']
          · intro v₁ hv₁ v₂ hv₂ hEq
            have hv₁' := (Finset.mem_filter.mp hv₁).2
            have hv₂' := (Finset.mem_filter.mp hv₂).2
            obtain ⟨h1, _, _, hf1⟩ := hrebuild_props pb hpb v₁ hv₁'
            obtain ⟨h2, _, _, hf2⟩ := hrebuild_props pb hpb v₂ hv₂'
            rw [← hf1, ← hf2]
            congr 1
          · intro E hE
            rw [Finset.mem_filter] at hE
            have hdone : phase1Done Mtot E := (Finset.mem_filter.mp hE.1).2
            have hkey : (posOf E hdone, bgOf E hdone) = pb := by
              simpa [key, hdone] using hE.2
            refine ⟨firstRecVec Mtot E hdone,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_ne E hdone⟩, ?_⟩
            funext t
            rw [← hkey]
            dsimp only [rebuild]
            split_ifs with ht
            · have hj := Classical.choose_spec ht
              unfold firstRecVec; exact congrArg E hj
            · have htS : t ∉ Finset.univ.image (posOf E hdone) := by
                simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact ht
              simp only [bgOf, htS, ite_false]
          · intro v hv
            have hv' := (Finset.mem_filter.mp hv).2
            obtain ⟨hdone', hpos', hbg', hf'⟩ := hrebuild_props pb hpb v hv'
            rw [hpmf_eq _ hdone', hpos', hbg', hf']
        calc ∑ pb ∈ allKeys, W pb.1 pb.2
            = ∑ pb ∈ allKeys, ∑ E ∈ validE.filter (fun E => key E = pb), (iidDist P n).pmf E :=
              Finset.sum_congr rfl fun pb hpb => hW_eq pb hpb
          _ = ∑ E ∈ validE, (iidDist P n).pmf E := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := allKeys)
                (fun E hE => Finset.mem_image_of_mem key hE)]
          _ ≤ ∑ E : Fin n → Finset (Fin 4), (iidDist P n).pmf E :=
              Finset.sum_le_univ_sum_of_nonneg fun E => (iidDist P n).nonneg E
          _ = 1 := (iidDist P n).sum_one
      -- Now evaluate the LHS by fiberwise sum over `pb ∈ allKeys`!
      have hLHS_eq :
          (∑ E : Fin n → Finset (Fin 4),
            if h : phase1Done Mtot E then
              if B (firstRecVec Mtot E h) then (iidDist P n).pmf E else 0
            else 0) =
          (∑ pb ∈ allKeys, W pb.1 pb.2) *
            (∑ v : Fin Mtot → Finset (Fin 4),
              if B v then (iidDist (condNonemptyLaw P hpU) Mtot).pmf v else 0) := by
        have hfilt :
            (∑ E : Fin n → Finset (Fin 4),
              if h : phase1Done Mtot E then
                if B (firstRecVec Mtot E h) then (iidDist P n).pmf E else 0
              else 0) =
            ∑ E ∈ validE,
              if h : phase1Done Mtot E then
                if B (firstRecVec Mtot E h) then (iidDist P n).pmf E else 0
              else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun E _ hE => ?_
          have hnot : ¬ phase1Done Mtot E := by simpa [validE] using hE
          simp [hnot]
        rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := key) (t := allKeys)
          (fun E hE => Finset.mem_image_of_mem key hE), Finset.sum_mul]
        refine Finset.sum_congr rfl fun pb hpb => ?_
        let neV := Finset.univ.filter (fun v : Fin Mtot → Finset (Fin 4) => ∀ j, (v j).Nonempty)
        have hsum_neV :
            (∑ v : Fin Mtot → Finset (Fin 4),
              if B v then (iidDist (condNonemptyLaw P hpU) Mtot).pmf v else 0) =
            ∑ v ∈ neV, if B v then (iidDist (condNonemptyLaw P hpU) Mtot).pmf v else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
          have hnot : ¬ ∀ j, (v j).Nonempty := by simpa [neV] using hv
          push_neg at hnot
          rcases hnot with ⟨j, hj⟩
          have h0 : (iidDist (condNonemptyLaw P hpU) Mtot).pmf v = 0 := by
            unfold iidDist; dsimp only
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [condNonemptyLaw, hj])
          simp [h0]
        rw [hsum_neV, Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun v _ => rebuild pb.1 pb.2 v) ?_ ?_ ?_ ?_
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          obtain ⟨hdone', hpos', hbg', _⟩ := hrebuild_props pb hpb v hv'
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdone'⟩, ?_⟩
          simp [key, hdone', hpos', hbg']
        · intro v₁ hv₁ v₂ hv₂ hEq
          have hv₁' := (Finset.mem_filter.mp hv₁).2
          have hv₂' := (Finset.mem_filter.mp hv₂).2
          obtain ⟨h1, _, _, hf1⟩ := hrebuild_props pb hpb v₁ hv₁'
          obtain ⟨h2, _, _, hf2⟩ := hrebuild_props pb hpb v₂ hv₂'
          rw [← hf1, ← hf2]; congr 1
        · intro E hE
          rw [Finset.mem_filter] at hE
          have hdone : phase1Done Mtot E := (Finset.mem_filter.mp hE.1).2
          have hkey : (posOf E hdone, bgOf E hdone) = pb := by
            simpa [key, hdone] using hE.2
          refine ⟨firstRecVec Mtot E hdone,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_ne E hdone⟩, ?_⟩
          funext t
          rw [← hkey]; dsimp only [rebuild]
          split_ifs with ht
          · have hj := Classical.choose_spec ht
            unfold firstRecVec; exact congrArg E hj
          · have htS : t ∉ Finset.univ.image (posOf E hdone) := by
              simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact ht
            simp only [bgOf, htS, ite_false]
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          obtain ⟨hdone', hpos', hbg', hf'⟩ := hrebuild_props pb hpb v hv'
          simp only [hdone', dite_true, hf']
          split_ifs
          · rw [hpmf_eq _ hdone', hpos', hbg', hf']
          · ring
      rw [hLHS_eq]
      have hBnn : 0 ≤ ∑ v : Fin Mtot → Finset (Fin 4),
          if B v then (iidDist (condNonemptyLaw P hpU) Mtot).pmf v else 0 :=
        Finset.sum_nonneg fun v _ => by
          split_ifs
          · exact (iidDist (condNonemptyLaw P hpU) Mtot).nonneg v
          · exact le_rfl
      calc (∑ pb ∈ allKeys, W pb.1 pb.2) * _
          ≤ 1 * _ := mul_le_mul_of_nonneg_right hsumW_le_one hBnn
        _ = _ := one_mul _

end Phase1Factorization

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
