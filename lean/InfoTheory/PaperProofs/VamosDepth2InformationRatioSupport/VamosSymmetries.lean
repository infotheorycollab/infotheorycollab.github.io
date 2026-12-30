import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.CopyAction
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.TwoPure
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.TwoCoupled
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.ThreeThree
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.ThreeFour

/-! Symmetrized coupled depth-1 and depth-2 extensions (Lemma 2) and full
operational lower bounds on every two-triple and three-triple Vámos port
(Theorems 1 and 2). -/

open InfoTheory
open InfoTheory.Bridge
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

/-! ### Part 1: Finite-group verification of `pairPermutations` and `stabilizer` -/

def compPermList (p q : List ℕ) : List ℕ :=
  q.map fun i => p[i]!

private def permPreservesRank (p : List ℕ) : Bool :=
  isPermList 8 p && (List.range 256).all fun m => rankMask (permute p m) == rankMask m

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem pairPermutations_valid :
    pairPermutations.all permPreservesRank = true := by decide

def stabIsGroup (e : ℕ) : Bool :=
  let S := stabilizer e
  S.length == 16 && S.Nodup &&
  S.all (fun p => isPermList 8 p && p[e]! == e &&
    S.all (fun q => S.contains (compPermList p q)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem stabilizer_group_valid :
    stabIsGroup 0 = true ∧ stabIsGroup 4 = true := by decide

private theorem mem_stabilizer_preservesRank {e : ℕ} {p : List ℕ}
    (hp : p ∈ stabilizer e) : permPreservesRank p = true := by
  have hmem : p ∈ pairPermutations := (List.mem_filter.mp hp).1
  exact List.all_eq_true.mp pairPermutations_valid p hmem

theorem mem_pairPermutations_isPerm {p : List ℕ} (hp : p ∈ pairPermutations) :
    isPermList 8 p = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pairPermutations_valid p hp)).1

private theorem mem_pairPermutations_rank {p : List ℕ} (hp : p ∈ pairPermutations)
    {m : ℕ} (hm : m < 256) : rankMask (permute p m) = rankMask m := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pairPermutations_valid p hp)).2
  simpa using List.all_eq_true.mp h m (List.mem_range.mpr hm)

theorem permute_lt_two_pow {n : ℕ} {p : List ℕ} (hp : isPermList n p = true) (m : ℕ) :
    permute p m < 2 ^ n := by
  have hlen : p.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp).1
  unfold permute selected
  suffices ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ n →
      (∀ i ∈ l, i < n) →
      l.foldl (fun s i => s ||| (p.map (fun x => 2 ^ x))[i]!) acc < 2 ^ n by
    apply this _ 0 (by positivity)
    intro i hi
    have := List.mem_range.mp (List.mem_filter.mp hi).1
    simpa [hlen] using this
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons a t ih =>
    intro acc hacc hall
    simp only [List.foldl_cons]
    apply ih
    · apply Nat.or_lt_two_pow hacc
      have ha : a < n := hall a (List.mem_cons_self ..)
      have hlen' : a < (p.map (fun x => 2 ^ x)).length := by simp [hlen, ha]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen']
      simp only [Option.getD_some, List.getElem_map]
      exact Nat.pow_lt_pow_right (by omega) (isPermList_lt hp ha)
    · intro i hi; exact hall i (List.mem_cons_of_mem a hi)

/-- Relabeling by any Vámos automorphism `p ∈ pairPermutations` transports `PerfectPort`. -/
theorem perfectPort_relabel {k : ℕ} {e e' : Fin 8} {p : List ℕ}
    (hp : p ∈ pairPermutations) (he : p[e.val]! = e'.val)
    {P : ProbDist (Fin 8 → Fin k)} (hP : PerfectPort e' P) :
    PerfectPort e (relabelDist (listToPerm p (mem_pairPermutations_isPerm hp)) P) := by
  have hperm := mem_pairPermutations_isPerm hp
  have hlen : p.length = 8 := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hperm).1
  have hpe : permute p (2 ^ e.val) = 2 ^ e'.val := by
    apply Nat.eq_of_testBit_eq; intro j
    cases htb : (2 ^ e'.val).testBit j
    · rw [Bool.eq_false_iff]; intro htrue
      rw [permute_testBit] at htrue
      obtain ⟨i, hi, hbit, rfl⟩ := htrue
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
      subst hbit
      have hje : p[e.val] = e'.val := by
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show e.val < p.length by omega)] using he
      rw [hje, Nat.testBit_two_pow] at htb; simp at htb
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at htb
      rw [permute_testBit]
      refine ⟨e.val, by omega, by simp [Nat.testBit_two_pow], ?_⟩
      rw [← htb]
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show e.val < p.length by omega)] using he
  have hor (m : ℕ) : permute p (m ||| 2 ^ e.val) = permute p m ||| 2 ^ e'.val := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, ← hpe]
    cases hb : ((permute p m).testBit j || (permute p (2 ^ e.val)).testBit j)
    · rw [Bool.eq_false_iff]; intro htrue
      rw [permute_testBit] at htrue
      obtain ⟨i, hi, hm, rfl⟩ := htrue
      rw [Nat.testBit_or, Bool.or_eq_true] at hm
      rcases hm with h1 | h2
      · have : (permute p m).testBit p[i] = true := by rw [permute_testBit]; exact ⟨i, hi, h1, rfl⟩
        simp [this] at hb
      · have : (permute p (2 ^ e.val)).testBit p[i] = true := by rw [permute_testBit]; exact ⟨i, hi, h2, rfl⟩
        simp [this] at hb
    · rw [Bool.or_eq_true] at hb
      rw [permute_testBit]
      rcases hb with h1 | h2
      · rw [permute_testBit] at h1; obtain ⟨i, hi, hm, rfl⟩ := h1
        exact ⟨i, hi, by rw [Nat.testBit_or, hm]; rfl, rfl⟩
      · rw [permute_testBit] at h2; obtain ⟨i, hi, hm, rfl⟩ := h2
        exact ⟨i, hi, by rw [Nat.testBit_or, hm]; simp, rfl⟩
  have hand (m : ℕ) (hm0 : m &&& 2 ^ e.val = 0) : permute p m &&& 2 ^ e'.val = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.zero_testBit, Nat.testBit_and, Bool.and_eq_false_iff]
    by_cases hj : (2 ^ e'.val).testBit j = true
    · left; rw [Bool.eq_false_iff]; intro htrue
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
      rw [permute_testBit] at htrue
      obtain ⟨i, hi, hmi, hpi⟩ := htrue
      have hpe_val : p[e.val]'(by omega) = e'.val := by
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show e.val < p.length by omega)] using he
      have hi_eq : (⟨i, by omega⟩ : Fin 8) = e :=
        (listToPerm p hperm).injective (Fin.ext (by simp [listToPerm_apply, hpi, hj, hpe_val]))
      have hie : i = e.val := congrArg Fin.val hi_eq
      have : (m &&& 2 ^ e.val).testBit e.val = true := by
        rw [Nat.testBit_and, Nat.testBit_two_pow]; simp [← hie, hmi]
      rw [hm0] at this; simp at this
    · right; simpa using hj
  have hqual (m : ℕ) (hm : m < 256) :
      qualified e.val m ↔ qualified e'.val (permute p m) := by
    have hlt1 : permute p m < 256 := permute_lt_two_pow hperm m
    have hlt2 : m ||| 2 ^ e.val < 256 := Nat.or_lt_two_pow hm (Nat.pow_lt_pow_right (by omega) e.isLt)
    have hlt3 : permute p m ||| 2 ^ e'.val < 256 := Nat.or_lt_two_pow hlt1 (Nat.pow_lt_pow_right (by omega) e'.isLt)
    rw [rankQualification e.val m hm hlt2, rankQualification e'.val (permute p m) hlt1 hlt3,
      ← hor m, mem_pairPermutations_rank hp hm, mem_pairPermutations_rank hp hlt2]
  constructor
  · change 0 < maskEnt (relabelDist (listToPerm p hperm) P) (2 ^ e.val)
    rw [maskEnt_relabelDist hperm P, hpe]; exact hP.secretPos
  · intro m hm hbit hq
    change maskEnt (relabelDist (listToPerm p hperm) P) (m ||| 2 ^ e.val) -
        maskEnt (relabelDist (listToPerm p hperm) P) m = 0
    rw [maskEnt_relabelDist hperm P, maskEnt_relabelDist hperm P, hor m]
    exact hP.recover (permute p m) (permute_lt_two_pow hperm m) (hand m hbit) ((hqual m hm).mp hq)
  · intro m hm hbit hnq
    change maskEnt (relabelDist (listToPerm p hperm) P) (m ||| 2 ^ e.val) -
        maskEnt (relabelDist (listToPerm p hperm) P) m =
        maskEnt (relabelDist (listToPerm p hperm) P) (2 ^ e.val)
    rw [maskEnt_relabelDist hperm P, maskEnt_relabelDist hperm P, maskEnt_relabelDist hperm P, hor m, hpe]
    exact hP.privateShare (permute p m) (permute_lt_two_pow hperm m) (hand m hbit)
      (fun h => hnq ((hqual m hm).mpr h))

theorem relabelDist_cap {k : ℕ} {e e' : Fin 8} {p : List ℕ}
    (hp : p ∈ pairPermutations) (he : p[e.val]! = e'.val)
    {P : ProbDist (Fin 8 → Fin k)} {M : ℝ}
    (hcap : ∀ i : Fin 8, i ≠ e' → normalizedEntropy e' P (2 ^ i.val) ≤ M) :
    ∀ i : Fin 8, i ≠ e →
      normalizedEntropy e (relabelDist (listToPerm p (mem_pairPermutations_isPerm hp)) P) (2 ^ i.val) ≤ M := by
  have hperm := mem_pairPermutations_isPerm hp
  have hlen : p.length = 8 := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hperm).1
  have hbit (j : Fin 8) : permute p (2 ^ j.val) = 2 ^ (listToPerm p hperm j).val := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_two_pow]
    cases hb : decide ((listToPerm p hperm j).val = b)
    · rw [Bool.eq_false_iff]; intro htrue
      rw [permute_testBit] at htrue
      obtain ⟨r, hr, hrb, rfl⟩ := htrue
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hrb; subst hrb
      simp [listToPerm_apply] at hb
    · rw [decide_eq_true_eq] at hb
      rw [permute_testBit]
      exact ⟨j.val, by omega, by simp [Nat.testBit_two_pow], by simpa [listToPerm_apply] using hb⟩
  have hpe_val : listToPerm p hperm e = e' := Fin.ext (by
    rw [listToPerm_apply]
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show e.val < p.length by omega)] using he)
  intro i hi
  unfold normalizedEntropy
  change maskEnt (relabelDist (listToPerm p hperm) P) (2 ^ i.val) /
      maskEnt (relabelDist (listToPerm p hperm) P) (2 ^ e.val) ≤ M
  rw [maskEnt_relabelDist hperm P, maskEnt_relabelDist hperm P, hbit i, hbit e, hpe_val]
  exact hcap (listToPerm p hperm i) (fun h => hi ((listToPerm p hperm).injective (h.trans hpe_val.symm)))

/-- Orbit transitivity: every two-triple dealer `e ≥ 4` has an automorphism mapping `4 ↦ e`,
and every three-triple dealer `e < 4` has an automorphism mapping `0 ↦ e`. -/
private def hasOrbitMap (src tgt : ℕ) : Bool :=
  pairPermutations.any fun p => p[src]! == tgt

private theorem orbit_transitivity_valid :
    ([4, 5, 6, 7].all (hasOrbitMap 4) && [0, 1, 2, 3].all (hasOrbitMap 0)) = true := by decide

theorem exists_orbit_perm_twoTriple (e : Fin 8) (he : 4 ≤ e.val) :
    ∃ p ∈ pairPermutations, p[4]! = e.val := by
  have h1 := (Bool.and_eq_true_iff.mp orbit_transitivity_valid).1
  have hmem : e.val ∈ [4, 5, 6, 7] := by have := e.isLt; simp; omega
  have hany := List.all_eq_true.mp h1 e.val hmem
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hany
  exact ⟨p, hp, by simpa using hpe⟩

theorem exists_orbit_perm_threeTriple (e : Fin 8) (he : e.val < 4) :
    ∃ p ∈ pairPermutations, p[0]! = e.val := by
  have h1 := (Bool.and_eq_true_iff.mp orbit_transitivity_valid).2
  have hmem : e.val ∈ [0, 1, 2, 3] := by have := e.isLt; simp; omega
  have hany := List.all_eq_true.mp h1 e.val hmem
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hany
  exact ⟨p, hp, by simpa using hpe⟩

/-! ### Part 2: Mask-level symmetry actions and equivariance of `flatCopyDistPerm` -/

/-- Apply a spine permutation `s`, global page permutation `t`, per-page permutations `qs`,
and page-order permutation `σ` to a mask `m < 2^l.width`. -/
def maskPagePerm (l : CopyLayout) (σ : Equiv.Perm (Fin l.copies)) (m : ℕ) : ℕ :=
  l.spineMask m |||
    ((List.range l.copies).foldl (fun acc j =>
      if hj : j < l.copies then
        let pg := (l.pageMasks m)[(σ ⟨j, hj⟩).val]'(by simp [CopyLayout.pageMasks, (σ ⟨j, hj⟩).isLt])
        acc ||| (pg <<< (l.spine.length + l.page.length * j))
      else acc) 0)

/-- Applying `σ : Equiv.Perm (Fin l.copies)` to the pages of `flatCopyDistPerm l ps P`
equals `flatCopyDistPerm l (ps ∘ σ) P`. -/
theorem flatCopyDistPerm_pagePerm_eq (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α]
    (ps : Fin l.copies → Equiv.Perm (Fin l.page.length))
    (σ : Equiv.Perm (Fin l.copies)) (P : ProbDist (Fin N → α)) (m₁ m₂ : ℕ)
    (hm₁ : m₁ < 2 ^ l.width) (hm₂ : m₂ < 2 ^ l.width)
    (hsp : l.spineMask m₂ = l.spineMask m₁)
    (hpg : ∀ j : Fin l.copies,
      (l.pageMasks m₂)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) =
      (l.pageMasks m₁)[(σ j).val]'(by simp [CopyLayout.pageMasks, (σ j).isLt])) :
    maskEnt (flatCopyDistPerm l ps P) m₂ =
      maskEnt (flatCopyDistPerm l (ps ∘ σ.symm) P) m₁ := by
  rw [maskEnt_eq_subTuple, maskEnt_eq_subTuple]
  unfold flatCopyDistPerm
  rw [map_comp_eq, map_comp_eq]
  -- Use `multiPageCopy_exchangeable` with `σ`!
  have hexch := multiPageCopy_exchangeable (splitDist l P) σ
  conv_lhs => rw [← hexch]
  rw [map_comp_eq]
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  constructor
  · intro h
    funext idx
    simp only [Function.comp_apply, subTuple]
    by_cases hm : m₁.testBit idx.val
    · simp only [hm, ↓reduceIte, flattenCopy]
      by_cases hlt : idx.val < l.spine.length
      · simp only [hlt, ↓reduceDIte]
        have hm2 : m₂.testBit idx.val = true := by
          rw [← spineMask_testBit l m₂ hlt, hsp, spineMask_testBit l m₁ hlt]; exact hm
        have h' := congrFun h idx
        simp only [Function.comp_apply, subTuple, hm2, ↓reduceIte, flattenCopy, hlt, ↓reduceDIte] at h'
        exact h'
      · simp only [hlt, ↓reduceDIte]
        have hp : 0 < l.page.length := by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
          by_contra h0; have hp0 : l.page.length = 0 := by omega
          simp [hp0] at hw; omega
        set rem := idx.val - l.spine.length
        set j := rem / l.page.length
        set r := rem % l.page.length
        have hj : j < l.copies := Nat.div_lt_of_lt_mul (by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt; omega)
        have hr : r < l.page.length := Nat.mod_lt rem hp
        have hidx_eq : idx.val = l.spine.length + l.page.length * j + r := by
          have hdm : l.page.length * j + r = rem := Nat.div_add_mod rem l.page.length; omega
        set j' : Fin l.copies := σ.symm ⟨j, hj⟩
        have hidx2_lt : l.spine.length + l.page.length * j'.val + r < l.width := by
          unfold CopyLayout.width
          have h1 : l.page.length * j'.val + r < l.page.length * (j'.val + 1) := by nlinarith
          have h2 : l.page.length * (j'.val + 1) ≤ l.page.length * l.copies :=
            Nat.mul_le_mul_left _ j'.isLt
          omega
        have hm2 : m₂.testBit (l.spine.length + l.page.length * j'.val + r) = true := by
          rw [← pageMask_testBit l m₂ j'.isLt hr, hpg j']
          have hsig : (σ j').val = j := congrArg Fin.val (Equiv.apply_symm_apply σ ⟨j, hj⟩)
          simp only [hsig, pageMask_testBit l m₁ hj hr, ← hidx_eq]; exact hm
        have h' := congrFun h ⟨l.spine.length + l.page.length * j'.val + r, hidx2_lt⟩
        have hnot : ¬ (l.spine.length + l.page.length * j'.val + r < l.spine.length) := by omega
        have hrem2 : l.spine.length + l.page.length * j'.val + r - l.spine.length =
            l.page.length * j'.val + r := by omega
        have hdiv2 : (l.page.length * j'.val + r) / l.page.length = j'.val := by
          rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
        have hmod2 : (l.page.length * j'.val + r) % l.page.length = r := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp only [Function.comp_apply, subTuple, hm2, ↓reduceIte, flattenCopy, hnot, ↓reduceDIte] at h'
        have hfin1 : (⟨(l.spine.length + l.page.length * j'.val + r - l.spine.length) / l.page.length,
            by rw [hrem2, hdiv2]; exact j'.isLt⟩ : Fin l.copies) = j' := Fin.ext (by dsimp only; rw [hrem2, hdiv2])
        have hfin2 : (⟨(l.spine.length + l.page.length * j'.val + r - l.spine.length) % l.page.length,
            by rw [hrem2, hmod2]; exact hr⟩ : Fin l.page.length) = ⟨r, hr⟩ := Fin.ext (by dsimp only; rw [hrem2, hmod2])
        have hsig_j : σ j' = ⟨j, hj⟩ := Equiv.apply_symm_apply σ ⟨j, hj⟩
        simpa [hfin1, hfin2, hsig_j, j'] using h'
    · simp [hm]
  · intro h
    funext idx
    simp only [Function.comp_apply, subTuple]
    by_cases hm : m₂.testBit idx.val
    · simp only [hm, ↓reduceIte, flattenCopy]
      by_cases hlt : idx.val < l.spine.length
      · simp only [hlt, ↓reduceDIte]
        have hm1 : m₁.testBit idx.val = true := by
          rw [← spineMask_testBit l m₁ hlt, ← hsp, spineMask_testBit l m₂ hlt]; exact hm
        have h' := congrFun h idx
        simp only [Function.comp_apply, subTuple, hm1, ↓reduceIte, flattenCopy, hlt, ↓reduceDIte] at h'
        exact h'
      · simp only [hlt, ↓reduceDIte]
        have hp : 0 < l.page.length := by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
          by_contra h0; have hp0 : l.page.length = 0 := by omega
          simp [hp0] at hw; omega
        set rem := idx.val - l.spine.length
        set j := rem / l.page.length
        set r := rem % l.page.length
        have hj : j < l.copies := Nat.div_lt_of_lt_mul (by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt; omega)
        have hr : r < l.page.length := Nat.mod_lt rem hp
        have hidx_eq : idx.val = l.spine.length + l.page.length * j + r := by
          have hdm : l.page.length * j + r = rem := Nat.div_add_mod rem l.page.length; omega
        set j' : Fin l.copies := σ ⟨j, hj⟩
        have hidx1_lt : l.spine.length + l.page.length * j'.val + r < l.width := by
          unfold CopyLayout.width
          have h1 : l.page.length * j'.val + r < l.page.length * (j'.val + 1) := by nlinarith
          have h2 : l.page.length * (j'.val + 1) ≤ l.page.length * l.copies :=
            Nat.mul_le_mul_left _ j'.isLt
          omega
        have hm1 : m₁.testBit (l.spine.length + l.page.length * j'.val + r) = true := by
          rw [← pageMask_testBit l m₁ j'.isLt hr, ← hpg ⟨j, hj⟩, pageMask_testBit l m₂ hj hr, ← hidx_eq]
          exact hm
        have h' := congrFun h ⟨l.spine.length + l.page.length * j'.val + r, hidx1_lt⟩
        have hnot : ¬ (l.spine.length + l.page.length * j'.val + r < l.spine.length) := by omega
        have hrem1 : l.spine.length + l.page.length * j'.val + r - l.spine.length =
            l.page.length * j'.val + r := by omega
        have hdiv1 : (l.page.length * j'.val + r) / l.page.length = j'.val := by
          rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
        have hmod1 : (l.page.length * j'.val + r) % l.page.length = r := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp only [Function.comp_apply, subTuple, hm1, ↓reduceIte, flattenCopy, hnot, ↓reduceDIte] at h'
        have hfin1 : (⟨(l.spine.length + l.page.length * j'.val + r - l.spine.length) / l.page.length,
            by rw [hrem1, hdiv1]; exact j'.isLt⟩ : Fin l.copies) = j' := Fin.ext (by dsimp only; rw [hrem1, hdiv1])
        have hfin2 : (⟨(l.spine.length + l.page.length * j'.val + r - l.spine.length) % l.page.length,
            by rw [hrem1, hmod1]; exact hr⟩ : Fin l.page.length) = ⟨r, hr⟩ := Fin.ext (by dsimp only; rw [hrem1, hmod1])
        have hsig_j : σ.symm j' = ⟨j, hj⟩ := Equiv.symm_apply_apply σ ⟨j, hj⟩
        simpa [hfin1, hfin2, hsig_j, j'] using h'
    · simp [hm]

/-- Applying per-page permutations `qs` to the page masks of `m` shifts `ps` to `fun j => qs j * ps j`. -/
theorem flatCopyDistPerm_perPage_eq (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α]
    (ps qs : Fin l.copies → Equiv.Perm (Fin l.page.length))
    (P : ProbDist (Fin N → α)) (m₁ m₂ : ℕ)
    (hsp : l.spineMask m₂ = l.spineMask m₁)
    (hpg : ∀ j : Fin l.copies,
      (l.pageMasks m₂)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) =
      permMask (qs j) ((l.pageMasks m₁)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]))) :
    maskEnt (flatCopyDistPerm l ps P) m₂ =
      maskEnt (flatCopyDistPerm l (fun j => (qs j).trans (ps j)) P) m₁ := by
  rw [maskEnt_eq_subTuple, maskEnt_eq_subTuple]
  unfold flatCopyDistPerm
  rw [map_comp_eq, map_comp_eq]
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  constructor
  · intro h
    funext idx
    simp only [Function.comp_apply, subTuple]
    by_cases hm : m₁.testBit idx.val
    · simp only [hm, ↓reduceIte, flattenCopy]
      by_cases hlt : idx.val < l.spine.length
      · simp only [hlt, ↓reduceDIte]
        have hm2 : m₂.testBit idx.val = true := by
          rw [← spineMask_testBit l m₂ hlt, hsp, spineMask_testBit l m₁ hlt]; exact hm
        have h' := congrFun h idx
        simp only [Function.comp_apply, subTuple, hm2, ↓reduceIte, flattenCopy, hlt, ↓reduceDIte] at h'
        exact h'
      · simp only [hlt, ↓reduceDIte]
        have hp : 0 < l.page.length := by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
          by_contra h0; have hp0 : l.page.length = 0 := by omega
          simp [hp0] at hw; omega
        set rem := idx.val - l.spine.length
        set j := rem / l.page.length
        set r := rem % l.page.length
        have hj : j < l.copies := Nat.div_lt_of_lt_mul (by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt; omega)
        have hr : r < l.page.length := Nat.mod_lt rem hp
        have hidx_eq : idx.val = l.spine.length + l.page.length * j + r := by
          have hdm : l.page.length * j + r = rem := Nat.div_add_mod rem l.page.length; omega
        set r' : Fin l.page.length := qs ⟨j, hj⟩ ⟨r, hr⟩
        have hidx2_lt : l.spine.length + l.page.length * j + r'.val < l.width := by
          unfold CopyLayout.width
          have h1 : l.page.length * j + r'.val < l.page.length * (j + 1) := by
            have := r'.isLt; nlinarith
          have h2 : l.page.length * (j + 1) ≤ l.page.length * l.copies :=
            Nat.mul_le_mul_left _ hj
          omega
        have hm2 : m₂.testBit (l.spine.length + l.page.length * j + r'.val) = true := by
          rw [← pageMask_testBit l m₂ hj r'.isLt, hpg ⟨j, hj⟩]
          simpa [r', pageMask_testBit l m₁ hj hr, ← hidx_eq, hm] using
            permMask_testBit (qs ⟨j, hj⟩) ((l.pageMasks m₁)[j]'(by simp [CopyLayout.pageMasks, hj])) ⟨r, hr⟩
        have h' := congrFun h ⟨l.spine.length + l.page.length * j + r'.val, hidx2_lt⟩
        have hnot : ¬ (l.spine.length + l.page.length * j + r'.val < l.spine.length) := by omega
        have hrem2 : l.spine.length + l.page.length * j + r'.val - l.spine.length =
            l.page.length * j + r'.val := by omega
        have hdiv2 : (l.page.length * j + r'.val) / l.page.length = j := by
          rw [Nat.mul_add_div hp, Nat.div_eq_of_lt r'.isLt, add_zero]
        have hmod2 : (l.page.length * j + r'.val) % l.page.length = r'.val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r'.isLt]
        simp only [Function.comp_apply, subTuple, hm2, ↓reduceIte, flattenCopy, hnot, ↓reduceDIte] at h'
        have hfin1 : (⟨(l.spine.length + l.page.length * j + r'.val - l.spine.length) / l.page.length,
            by rw [hrem2, hdiv2]; exact hj⟩ : Fin l.copies) = ⟨j, hj⟩ := Fin.ext (by dsimp only; rw [hrem2, hdiv2])
        have hfin2 : (⟨(l.spine.length + l.page.length * j + r'.val - l.spine.length) % l.page.length,
            by rw [hrem2, hmod2]; exact r'.isLt⟩ : Fin l.page.length) = r' := Fin.ext (by dsimp only; rw [hrem2, hmod2])
        simpa [hfin1, hfin2, r', Equiv.trans_apply] using h'
    · simp [hm]
  · intro h
    funext idx
    simp only [Function.comp_apply, subTuple]
    by_cases hm : m₂.testBit idx.val
    · simp only [hm, ↓reduceIte, flattenCopy]
      by_cases hlt : idx.val < l.spine.length
      · simp only [hlt, ↓reduceDIte]
        have hm1 : m₁.testBit idx.val = true := by
          rw [← spineMask_testBit l m₁ hlt, ← hsp, spineMask_testBit l m₂ hlt]; exact hm
        have h' := congrFun h idx
        simp only [Function.comp_apply, subTuple, hm1, ↓reduceIte, flattenCopy, hlt, ↓reduceDIte] at h'
        exact h'
      · simp only [hlt, ↓reduceDIte]
        have hp : 0 < l.page.length := by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
          by_contra h0; have hp0 : l.page.length = 0 := by omega
          simp [hp0] at hw; omega
        set rem := idx.val - l.spine.length
        set j := rem / l.page.length
        set r := rem % l.page.length
        have hj : j < l.copies := Nat.div_lt_of_lt_mul (by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt; omega)
        have hr : r < l.page.length := Nat.mod_lt rem hp
        have hidx_eq : idx.val = l.spine.length + l.page.length * j + r := by
          have hdm : l.page.length * j + r = rem := Nat.div_add_mod rem l.page.length; omega
        set r' : Fin l.page.length := (qs ⟨j, hj⟩).symm ⟨r, hr⟩
        have hidx1_lt : l.spine.length + l.page.length * j + r'.val < l.width := by
          unfold CopyLayout.width
          have h1 : l.page.length * j + r'.val < l.page.length * (j + 1) := by
            have := r'.isLt; nlinarith
          have h2 : l.page.length * (j + 1) ≤ l.page.length * l.copies :=
            Nat.mul_le_mul_left _ hj
          omega
        have hm1 : m₁.testBit (l.spine.length + l.page.length * j + r'.val) = true := by
          have h2 : ((l.pageMasks m₂)[j]'(by simp [CopyLayout.pageMasks, hj])).testBit r = true := by
            rw [pageMask_testBit l m₂ hj hr, ← hidx_eq]; exact hm
          rw [hpg ⟨j, hj⟩] at h2
          have hbit := permMask_testBit (qs ⟨j, hj⟩) ((l.pageMasks m₁)[j]'(by simp [CopyLayout.pageMasks, hj])) r'
          rw [Equiv.apply_symm_apply] at hbit
          rw [← pageMask_testBit l m₁ hj r'.isLt, ← hbit]; exact h2
        have h' := congrFun h ⟨l.spine.length + l.page.length * j + r'.val, hidx1_lt⟩
        have hnot : ¬ (l.spine.length + l.page.length * j + r'.val < l.spine.length) := by omega
        have hrem1 : l.spine.length + l.page.length * j + r'.val - l.spine.length =
            l.page.length * j + r'.val := by omega
        have hdiv1 : (l.page.length * j + r'.val) / l.page.length = j := by
          rw [Nat.mul_add_div hp, Nat.div_eq_of_lt r'.isLt, add_zero]
        have hmod1 : (l.page.length * j + r'.val) % l.page.length = r'.val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r'.isLt]
        simp only [Function.comp_apply, subTuple, hm1, ↓reduceIte, flattenCopy, hnot, ↓reduceDIte] at h'
        have hfin1 : (⟨(l.spine.length + l.page.length * j + r'.val - l.spine.length) / l.page.length,
            by rw [hrem1, hdiv1]; exact hj⟩ : Fin l.copies) = ⟨j, hj⟩ := Fin.ext (by dsimp only; rw [hrem1, hdiv1])
        have hfin2 : (⟨(l.spine.length + l.page.length * j + r'.val - l.spine.length) % l.page.length,
            by rw [hrem1, hmod1]; exact r'.isLt⟩ : Fin l.page.length) = r' := Fin.ext (by dsimp only; rw [hrem1, hmod1])
        simpa [hfin1, hfin2, r', Equiv.trans_apply, Equiv.apply_symm_apply] using h'
    · simp [hm]

/-- Global equivariance: if `p` is a permutation of parent atoms inducing `s` on `l.spine` and
`t` on `l.page`, then `flatCopyDistPerm l ps (relabelDist π_p P)` at `m₁` has the same entropy
as `flatCopyDistPerm l (fun j => π_t.symm * ps j * π_t) P` at `m₂` where `m₂` is `(s, t)` applied to `m₁`. -/
theorem flatCopyDistPerm_global_equiv (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α]
    {p s t : List ℕ} (hp : isPermList N p = true)
    (hs : isPermList l.spine.length s = true) (ht : isPermList l.page.length t = true)
    (hsp_ind : ∀ i : Fin l.spine.length,
      l.spine[(listToPerm s hs i).val]'(by exact (listToPerm s hs i).isLt) = permute p l.spine[i.val])
    (hpg_ind : ∀ r : Fin l.page.length,
      l.page[(listToPerm t ht r).val]'(by exact (listToPerm t ht r).isLt) = permute p l.page[r.val])
    (ps : Fin l.copies → Equiv.Perm (Fin l.page.length))
    (P : ProbDist (Fin N → α)) (m₁ m₂ : ℕ)
    (hsp_m : l.spineMask m₂ = permute s (l.spineMask m₁))
    (hpg_m : ∀ j : Fin l.copies,
      (l.pageMasks m₂)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) =
      permute t ((l.pageMasks m₁)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]))) :
    maskEnt (flatCopyDistPerm l ps (relabelDist (listToPerm p hp) P)) m₁ =
      maskEnt (flatCopyDistPerm l (fun j => ((listToPerm t ht).symm.trans (ps j)).trans (listToPerm t ht)) P) m₂ := by
  let πp := listToPerm p hp
  let πs := listToPerm s hs
  let πt := listToPerm t ht
  -- Coordinate-level bijection on composite atoms `Fin N → Option α`:
  let φ : (Fin N → Option α) ≃ (Fin N → Option α) :=
    { toFun := fun u i => u (πp.symm i)
      invFun := fun u i => u (πp i)
      left_inv := fun u => by funext i; simp
      right_inv := fun u => by funext i; simp }
  have hsub_rel (mask : ℕ) (x : Fin N → α) :
      subTuple mask (fun i => x (πp i)) = φ.symm (subTuple (permute p mask) x) := by
    funext i
    simp only [φ, Equiv.coe_fn_symm_mk, subTuple]
    have hbit : (permute p mask).testBit (πp i).val = mask.testBit i.val := by
      have hm := maskSubset_permute hp mask
      cases hmi : mask.testBit i.val
      · rw [Bool.eq_false_iff]; intro htrue
        have hmem : πp i ∈ maskSubset N (permute p mask) := by simp [maskSubset, htrue]
        rw [hm] at hmem
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
        have hij : j = i := πp.injective hjeq
        subst hij; simp [maskSubset, hmi] at hj
      · have hmem : πp i ∈ maskSubset N (permute p mask) := by
          rw [hm]; exact Finset.mem_image_of_mem _ (by simp [maskSubset, hmi])
        simpa [maskSubset] using hmem
    simp [hbit]
  -- Bijection on `(spine, page)` relating `splitDist l (relabelDist πp P)` to `splitDist l P`:
  let eSP : ((Fin l.spine.length → Fin N → Option α) × (Fin l.page.length → Fin N → Option α)) ≃
            ((Fin l.spine.length → Fin N → Option α) × (Fin l.page.length → Fin N → Option α)) :=
    { toFun := fun z => (fun i => φ.symm (z.1 (πs i)), fun r => φ.symm (z.2 (πt r)))
      invFun := fun z => (fun i => φ (z.1 (πs.symm i)), fun r => φ (z.2 (πt.symm r)))
      left_inv := fun z => by ext i <;> simp
      right_inv := fun z => by ext i <;> simp }
  have hsplit : splitDist l (relabelDist πp P) = (splitDist l P).map eSP := by
    unfold splitDist relabelDist
    rw [map_comp_eq, map_comp_eq]
    congr 1; funext x
    apply Prod.ext
    · funext i; simp only [Function.comp_apply, splitTuple, eSP, Equiv.coe_fn_mk]
      rw [hsub_rel, hsp_ind i]
    · funext r; simp only [Function.comp_apply, splitTuple, eSP, Equiv.coe_fn_mk]
      rw [hsub_rel, hpg_ind r]
  -- Pushing `multiPageCopy` through the product bijection `eSP`:
  let eCopy : ((Fin l.spine.length → Fin N → Option α) × (Fin l.copies → Fin l.page.length → Fin N → Option α)) ≃
              ((Fin l.spine.length → Fin N → Option α) × (Fin l.copies → Fin l.page.length → Fin N → Option α)) :=
    { toFun := fun z => (fun i => φ.symm (z.1 (πs i)), fun j r => φ.symm (z.2 j (πt r)))
      invFun := fun z => (fun i => φ (z.1 (πs.symm i)), fun j r => φ (z.2 j (πt.symm r)))
      left_inv := fun z => by ext i <;> simp
      right_inv := fun z => by ext i <;> simp }
  have hcopy : multiPageCopy (splitDist l (relabelDist πp P)) l.copies =
      (multiPageCopy (splitDist l P) l.copies).map eCopy := by
    rw [hsplit]
    -- `multiPageCopy (Q.map (f × g)) k = (multiPageCopy Q k).map (f × (fun y j => g (y j)))` for bijections `f, g`!
    let fS : (Fin l.spine.length → Fin N → Option α) ≃ (Fin l.spine.length → Fin N → Option α) :=
      { toFun := fun u i => φ.symm (u (πs i))
        invFun := fun u i => φ (u (πs.symm i))
        left_inv := fun u => by ext i; simp
        right_inv := fun u => by ext i; simp }
    let gP : (Fin l.page.length → Fin N → Option α) ≃ (Fin l.page.length → Fin N → Option α) :=
      { toFun := fun u r => φ.symm (u (πt r))
        invFun := fun u r => φ (u (πt.symm r))
        left_inv := fun u => by ext r; simp
        right_inv := fun u => by ext r; simp }
    -- Compare pmfs directly!
    have hpmf : ∀ z, (multiPageCopy ((splitDist l P).map eSP) l.copies).pmf z =
        ((multiPageCopy (splitDist l P) l.copies).map eCopy).pmf z := by
      classical
      intro ⟨a, y⟩
      rw [multiPageCopy_pmf]
      have hrhs_map : ((multiPageCopy (splitDist l P) l.copies).map eCopy).pmf (a, y) =
          (multiPageCopy (splitDist l P) l.copies).pmf (eCopy.symm (a, y)) := by
        dsimp only [ProbDist.map]
        rw [Finset.sum_eq_single (eCopy.symm (a, y))]
        · rw [ite_eq_left (eCopy.apply_symm_apply _)]
        · intro z _ hz
          rw [ite_eq_right (fun h => hz (by rw [← h, eCopy.symm_apply_apply]))]
        · simp
      rw [hrhs_map, multiPageCopy_pmf]
      have hfst : (((splitDist l P).map eSP).fst).pmf a = (splitDist l P).fst.pmf (fS.symm a) := by
        dsimp only [ProbDist.fst, ProbDist.map]
        have h1 (b : Fin l.page.length → Fin N → Option α) :
            (∑ z, if eSP z = (a, b) then (splitDist l P).pmf z else 0) =
            (splitDist l P).pmf (fS.symm a, gP.symm b) := by
          rw [Finset.sum_eq_single (fS.symm a, gP.symm b)]
          · rw [ite_eq_left (by ext i <;> simp [eSP, fS, gP])]
          · intro z _ hz; rw [ite_eq_right]; intro h; apply hz
            have := congrArg eSP.symm h
            simpa [eSP, fS, gP] using this
          · simp
        trans ∑ b, (splitDist l P).pmf (fS.symm a, gP.symm b)
        · exact Finset.sum_congr rfl fun b _ => by convert h1 b
        · exact Equiv.sum_comp gP.symm (fun b' => (splitDist l P).pmf (fS.symm a, b'))
      have hcond (b : Fin l.page.length → Fin N → Option α) :
          (conditionalPage ((splitDist l P).map eSP) a).pmf b =
            (conditionalPage (splitDist l P) (fS.symm a)).pmf (gP.symm b) := by
        unfold conditionalPage
        by_cases ha0 : (splitDist l P).fst.pmf (fS.symm a) = 0
        · have ha0' : ((splitDist l P).map eSP).fst.pmf a = 0 := by rw [hfst, ha0]
          simp only [dite_eq_left ha0', dite_eq_left ha0]
          dsimp only [ProbDist.snd, ProbDist.map]
          have h1 (a' : Fin l.spine.length → Fin N → Option α) :
              (∑ z, if eSP z = (a', b) then (splitDist l P).pmf z else 0) =
              (splitDist l P).pmf (fS.symm a', gP.symm b) := by
            rw [Finset.sum_eq_single (fS.symm a', gP.symm b)]
            · rw [ite_eq_left (by ext i <;> simp [eSP, fS, gP])]
            · intro z _ hz; rw [ite_eq_right]; intro h; apply hz
              have := congrArg eSP.symm h; simpa [eSP, fS, gP] using this
            · simp
          trans ∑ a', (splitDist l P).pmf (fS.symm a', gP.symm b)
          · exact Finset.sum_congr rfl fun a' _ => by convert h1 a'
          · exact Equiv.sum_comp fS.symm (fun a' => (splitDist l P).pmf (a', gP.symm b))
        · have ha0' : ((splitDist l P).map eSP).fst.pmf a ≠ 0 := by rw [hfst]; exact ha0
          simp only [dite_eq_right ha0', dite_eq_right ha0, hfst]
          congr 1
          dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single (fS.symm a, gP.symm b)]
          · rw [ite_eq_left (by ext i <;> simp [eSP, fS, gP])]
          · intro z _ hz; rw [ite_eq_right]; intro h; apply hz
            have := congrArg eSP.symm h; simpa [eSP, fS, gP] using this
          · simp
      rw [hfst]
      simp_rw [hcond]
      rfl
    cases hA : multiPageCopy ((splitDist l P).map eSP) l.copies
    cases hB : (multiPageCopy (splitDist l P) l.copies).map eCopy
    congr 1; funext z
    simpa [hA, hB] using hpmf z
  -- Now compare entropies via fiber equivalence!
  rw [maskEnt_eq_subTuple, maskEnt_eq_subTuple]
  unfold flatCopyDistPerm
  rw [hcopy, map_comp_eq, map_comp_eq, map_comp_eq]
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  have hbit_perm (n : ℕ) (q : List ℕ) (hq : isPermList n q = true) (u : ℕ) (i : Fin n) :
      (permute q u).testBit (listToPerm q hq i).val = u.testBit i.val := by
    cases hu : u.testBit i.val
    · rw [Bool.eq_false_iff]; intro htrue
      have hmem : listToPerm q hq i ∈ maskSubset n (permute q u) := by simp [maskSubset, htrue]
      rw [maskSubset_permute hq] at hmem
      obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
      have hij : j = i := (listToPerm q hq).injective hjeq
      subst hij; simp [maskSubset, hu] at hj
    · have hmem : listToPerm q hq i ∈ maskSubset n (permute q u) := by
        rw [maskSubset_permute hq]; exact Finset.mem_image_of_mem _ (by simp [maskSubset, hu])
      simpa [maskSubset] using hmem
  constructor
  · intro h
    funext idx
    simp only [Function.comp_apply, subTuple]
    by_cases hm : m₂.testBit idx.val
    · simp only [hm, ↓reduceIte, flattenCopy]
      by_cases hlt : idx.val < l.spine.length
      · simp only [hlt, ↓reduceDIte]
        set i' : Fin l.spine.length := πs.symm ⟨idx.val, hlt⟩
        have hm1 : m₁.testBit i'.val = true := by
          have h1 := hbit_perm l.spine.length s hs (l.spineMask m₁) i'
          rw [Equiv.apply_symm_apply, ← hsp_m, spineMask_testBit l m₂ hlt, hm] at h1
          rw [← spineMask_testBit l m₁ i'.isLt]; exact h1.symm
        have h' := congrFun h ⟨i'.val, by have := i'.isLt; unfold CopyLayout.width; omega⟩
        simp only [Function.comp_apply, subTuple, hm1, ↓reduceIte, flattenCopy, i'.isLt, ↓reduceDIte,
          eCopy, Equiv.coe_fn_mk, i', Fin.eta, Equiv.apply_symm_apply] at h'
        exact congrArg some (φ.symm.injective (Option.some.inj h'))
      · simp only [hlt, ↓reduceDIte]
        have hp_pos : 0 < l.page.length := by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
          by_contra h0; have hp0 : l.page.length = 0 := by omega
          simp [hp0] at hw; omega
        set rem := idx.val - l.spine.length
        set j := rem / l.page.length
        set r := rem % l.page.length
        have hj : j < l.copies := Nat.div_lt_of_lt_mul (by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt; omega)
        have hr : r < l.page.length := Nat.mod_lt rem hp_pos
        have hidx_eq : idx.val = l.spine.length + l.page.length * j + r := by
          have hdm : l.page.length * j + r = rem := Nat.div_add_mod rem l.page.length; omega
        set r' : Fin l.page.length := πt.symm ⟨r, hr⟩
        have hidx1_lt : l.spine.length + l.page.length * j + r'.val < l.width := by
          unfold CopyLayout.width
          have h1 : l.page.length * j + r'.val < l.page.length * (j + 1) := by
            have := r'.isLt; nlinarith
          have h2 : l.page.length * (j + 1) ≤ l.page.length * l.copies :=
            Nat.mul_le_mul_left _ hj
          omega
        have hm1 : m₁.testBit (l.spine.length + l.page.length * j + r'.val) = true := by
          have h1 := hbit_perm l.page.length t ht ((l.pageMasks m₁)[j]'(by simp [CopyLayout.pageMasks, hj])) r'
          rw [Equiv.apply_symm_apply, ← hpg_m ⟨j, hj⟩, pageMask_testBit l m₂ hj hr, ← hidx_eq, hm] at h1
          rw [← pageMask_testBit l m₁ hj r'.isLt]; exact h1.symm
        have h' := congrFun h ⟨l.spine.length + l.page.length * j + r'.val, hidx1_lt⟩
        have hnot : ¬ (l.spine.length + l.page.length * j + r'.val < l.spine.length) := by omega
        have hrem1 : l.spine.length + l.page.length * j + r'.val - l.spine.length =
            l.page.length * j + r'.val := by omega
        have hdiv1 : (l.page.length * j + r'.val) / l.page.length = j := by
          rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt r'.isLt, add_zero]
        have hmod1 : (l.page.length * j + r'.val) % l.page.length = r'.val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r'.isLt]
        simp only [Function.comp_apply, subTuple, hm1, ↓reduceIte, flattenCopy, hnot, ↓reduceDIte,
          eCopy, Equiv.coe_fn_mk] at h'
        have hfin1 : (⟨(l.spine.length + l.page.length * j + r'.val - l.spine.length) / l.page.length,
            by rw [hrem1, hdiv1]; exact hj⟩ : Fin l.copies) = ⟨j, hj⟩ := Fin.ext (by dsimp only; rw [hrem1, hdiv1])
        have hfin2 : (⟨(l.spine.length + l.page.length * j + r'.val - l.spine.length) % l.page.length,
            by rw [hrem1, hmod1]; exact r'.isLt⟩ : Fin l.page.length) = r' := Fin.ext (by dsimp only; rw [hrem1, hmod1])
        simp only [hfin1, hfin2] at h'
        have heq := φ.symm.injective (Option.some.inj h')
        simpa [r', Equiv.trans_apply] using congrArg some heq
    · simp [hm]
  · intro h
    funext idx
    simp only [Function.comp_apply, subTuple]
    by_cases hm : m₁.testBit idx.val
    · simp only [hm, ↓reduceIte, flattenCopy]
      by_cases hlt : idx.val < l.spine.length
      · simp only [hlt, ↓reduceDIte, eCopy, Equiv.coe_fn_mk]
        set i' : Fin l.spine.length := πs ⟨idx.val, hlt⟩
        have hm2 : m₂.testBit i'.val = true := by
          rw [← spineMask_testBit l m₂ i'.isLt, hsp_m,
            hbit_perm l.spine.length s hs (l.spineMask m₁) ⟨idx.val, hlt⟩,
            spineMask_testBit l m₁ hlt]; exact hm
        have h' := congrFun h ⟨i'.val, by have := i'.isLt; unfold CopyLayout.width; omega⟩
        simp only [Function.comp_apply, subTuple, hm2, ↓reduceIte, flattenCopy, i'.isLt, ↓reduceDIte] at h'
        exact congrArg (fun u => some (φ.symm u)) (Option.some.inj h')
      · simp only [hlt, ↓reduceDIte, eCopy, Equiv.coe_fn_mk]
        have hp_pos : 0 < l.page.length := by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
          by_contra h0; have hp0 : l.page.length = 0 := by omega
          simp [hp0] at hw; omega
        set rem := idx.val - l.spine.length
        set j := rem / l.page.length
        set r := rem % l.page.length
        have hj : j < l.copies := Nat.div_lt_of_lt_mul (by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt; omega)
        have hr : r < l.page.length := Nat.mod_lt rem hp_pos
        have hidx_eq : idx.val = l.spine.length + l.page.length * j + r := by
          have hdm : l.page.length * j + r = rem := Nat.div_add_mod rem l.page.length; omega
        set r' : Fin l.page.length := πt ⟨r, hr⟩
        have hidx2_lt : l.spine.length + l.page.length * j + r'.val < l.width := by
          unfold CopyLayout.width
          have h1 : l.page.length * j + r'.val < l.page.length * (j + 1) := by
            have := r'.isLt; nlinarith
          have h2 : l.page.length * (j + 1) ≤ l.page.length * l.copies :=
            Nat.mul_le_mul_left _ hj
          omega
        have hm2 : m₂.testBit (l.spine.length + l.page.length * j + r'.val) = true := by
          rw [← pageMask_testBit l m₂ hj r'.isLt, hpg_m ⟨j, hj⟩,
            hbit_perm l.page.length t ht ((l.pageMasks m₁)[j]'(by simp [CopyLayout.pageMasks, hj])) ⟨r, hr⟩,
            pageMask_testBit l m₁ hj hr, ← hidx_eq]; exact hm
        have h' := congrFun h ⟨l.spine.length + l.page.length * j + r'.val, hidx2_lt⟩
        have hnot : ¬ (l.spine.length + l.page.length * j + r'.val < l.spine.length) := by omega
        have hrem2 : l.spine.length + l.page.length * j + r'.val - l.spine.length =
            l.page.length * j + r'.val := by omega
        have hdiv2 : (l.page.length * j + r'.val) / l.page.length = j := by
          rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt r'.isLt, add_zero]
        have hmod2 : (l.page.length * j + r'.val) % l.page.length = r'.val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r'.isLt]
        simp only [Function.comp_apply, subTuple, hm2, ↓reduceIte, flattenCopy, hnot, ↓reduceDIte] at h'
        have hfin1 : (⟨(l.spine.length + l.page.length * j + r'.val - l.spine.length) / l.page.length,
            by rw [hrem2, hdiv2]; exact hj⟩ : Fin l.copies) = ⟨j, hj⟩ := Fin.ext (by dsimp only; rw [hrem2, hdiv2])
        have hfin2 : (⟨(l.spine.length + l.page.length * j + r'.val - l.spine.length) % l.page.length,
            by rw [hrem2, hmod2]; exact r'.isLt⟩ : Fin l.page.length) = r' := Fin.ext (by dsimp only; rw [hrem2, hmod2])
        simp only [hfin1, hfin2, r', πt, Equiv.trans_apply, Equiv.symm_apply_apply] at h'
        exact congrArg (fun u => some (φ.symm u)) (Option.some.inj h')
    · simp [hm]

/-! ### Part 3: Concrete symmetries of the four Vámos cases & `canonicalCopy` invariance -/

/-- Check that `stabilizer e` preserves `baseCanon` and every element of `depthOneSymmetries c`
is valid. -/
def checkDepthOneSyms (c : Case) : Bool :=
  let l := c.layout .depthOne
  let S := stabilizer c.dealer
  let perPage := ((depthOneSymmetries c).filter fun s => s.1 == List.range l.spine.length).map Prod.snd
  (depthOneSymmetries c).all (fun st =>
    isPermList l.spine.length st.1 && isPermList l.page.length st.2 &&
    S.any (fun p => induced p l.spine == some st.1 && induced p l.page == some st.2)) &&
  perPage.all (fun q =>
    isPermList l.page.length q &&
    S.any (fun p => induced p l.spine == some (List.range l.spine.length) && induced p l.page == some q))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem depthOneSyms_valid :
    checkDepthOneSyms .twoCoupled = true ∧
    checkDepthOneSyms .threeThree = true ∧
    checkDepthOneSyms .threeFour = true := by decide

/-- For `c.dealer = 0`, the per-page symmetry `[0,2,1]` commutes with every page symmetry
in `depthOneSymmetries c`! -/
theorem depthOne_perPage_comm :
    ∀ c : Case, c.dealer = 0 →
      (depthOneSymmetries c).all (fun st =>
        compPermList [0, 2, 1] st.2 == compPermList st.2 [0, 2, 1]) = true := by
  intro c hc
  cases c <;> simp [Case.dealer] at hc <;> decide

/-- For `c.dealer = 4`, the ONLY per-page symmetry in `depthOneSymmetries c` is `[0,1,2]`. -/
theorem depthOne_perPage_dealer4 :
    ∀ c : Case, c.dealer = 4 →
      (((depthOneSymmetries c).filter fun s => s.1 == List.range (c.layout .depthOne).spine.length).map Prod.snd).all
        (fun q => q == [0, 1, 2]) = true := by
  intro c hc
  cases c <;> simp [Case.dealer] at hc <;> decide

/-- For `c.dealer = 0`, every per-page symmetry in `depthOneSymmetries c` is `[0,1,2]` or `[0,2,1]`. -/
theorem depthOne_perPage_dealer0 :
    ∀ c : Case, c.dealer = 0 →
      (((depthOneSymmetries c).filter fun s => s.1 == List.range (c.layout .depthOne).spine.length).map Prod.snd).all
        (fun q => q == [0, 1, 2] || q == [0, 2, 1]) = true := by
  intro c hc
  cases c <;> simp [Case.dealer] at hc <;> decide

/-- Explicit stage-1 permutations realizing `secondSymmetries` on `.second`:
- `swapPages10 = [0,1,2,3,7,8,9,4,5,6]` (swapping the two 3-atom pages of `.first`),
- `swapFirstTwo10 = [1,0,2,3,4,5,6,7,8,9]` (induced by `0 ↔ 1 ∈ stabilizer 4` or `2 ↔ 3 ∈ stabilizer 0`). -/
def swapPages10 : List ℕ := [0, 1, 2, 3, 7, 8, 9, 4, 5, 6]
def swapFirstTwo10 : List ℕ := [1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
def swapBoth10 : List ℕ := [1, 0, 2, 3, 7, 8, 9, 4, 5, 6]

def checkSecondSyms : Bool :=
  let l2 := Case.twoPure.layout .second
  isPermList 10 swapPages10 && isPermList 10 swapFirstTwo10 && isPermList 10 swapBoth10 &&
  induced swapPages10 l2.spine == some [0, 1, 4, 5, 2, 3] &&
  induced swapPages10 l2.page == some [0, 2, 1] &&
  induced swapFirstTwo10 l2.spine == some [1, 0, 2, 3, 4, 5] &&
  induced swapFirstTwo10 l2.page == some [0, 1, 2] &&
  induced swapBoth10 l2.spine == some [1, 0, 4, 5, 2, 3] &&
  induced swapBoth10 l2.page == some [0, 2, 1]

theorem secondSyms_valid : checkSecondSyms = true := by decide

def baseSwap4 : List ℕ := [1, 0, 2, 3, 4, 5, 6, 7]
def baseSwap0 : List ℕ := [0, 1, 3, 2, 4, 5, 6, 7]

theorem baseSwap_valid :
    (baseSwap4 ∈ stabilizer 4 &&
     induced baseSwap4 (Case.twoPure.layout .first).spine == some [1, 0, 2, 3] &&
     induced baseSwap4 (Case.twoPure.layout .first).page == some [0, 1, 2] &&
     baseSwap0 ∈ stabilizer 0 &&
     induced baseSwap0 (Case.threeThree.layout .first).spine == some [1, 0, 2, 3] &&
     induced baseSwap0 (Case.threeThree.layout .first).page == some [0, 1, 2]) = true := by decide

/-- Helper: `induced p atoms = some s` implies `atoms[s[i]] = permute p atoms[i]`. -/
theorem induced_spec {p atoms s : List ℕ} (h : induced p atoms = some s) :
    ∃ hlen : s.length = atoms.length,
    ∀ i (hi : i < atoms.length),
      ∃ hsi : s[i]'(hlen.symm ▸ hi) < atoms.length,
        atoms[s[i]'(hlen.symm ▸ hi)]'hsi = permute p atoms[i] := by
  unfold induced at h
  suffices ∀ (L : List ℕ) (s : List ℕ),
      (L.map fun m => atoms.idxOf (permute p m)).foldr
        (fun k rest => if k < atoms.length then (List.cons k <$> rest) else none) (some []) = some s →
      ∃ hlen : s.length = L.length,
      ∀ i (hi : i < L.length),
        ∃ hsi : s[i]'(hlen.symm ▸ hi) < atoms.length,
          atoms[s[i]'(hlen.symm ▸ hi)]'hsi = permute p L[i] by
    exact this atoms s h
  intro L
  induction L with
  | nil =>
    intro s hs; simp at hs; subst hs; exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons a t ih =>
    intro s hs
    simp only [List.map_cons, List.foldr_cons] at hs
    split at hs
    · rename_i hlt
      cases hrest : (t.map fun m => atoms.idxOf (permute p m)).foldr
          (fun k rest => if k < atoms.length then (List.cons k <$> rest) else none) (some []) with
      | none => rw [hrest] at hs; simp at hs
      | some s' =>
        rw [hrest] at hs
        simp at hs
        subst hs
        obtain ⟨hlen', hspec'⟩ := ih s' hrest
        refine ⟨by simp [hlen'], fun i hi => ?_⟩
        cases i with
        | zero =>
          refine ⟨hlt, ?_⟩
          exact List.getElem_idxOf hlt
        | succ j =>
          simpa using hspec' j (by simpa using hi)
    · cases hs

/-- Helper: extracting the minimizing element from `List.foldl (fun z x => min z (f x)) a L`. -/
theorem foldl_min_mem {α : Type*} (f : α → ℕ) (L : List α) (a : ℕ) :
    L.foldl (fun z x => min z (f x)) a = a ∨
    ∃ x ∈ L, L.foldl (fun z x => min z (f x)) a = f x := by
  induction L generalizing a with
  | nil => left; rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (min a (f y)) with h | ⟨x, hx, h⟩
    · rw [h]
      rcases min_choice a (f y) with hm | hm
      · left; exact hm
      · right; exact ⟨y, List.mem_cons_self .., hm⟩
    · right; exact ⟨x, List.mem_cons_of_mem y hx, h⟩

/-- Helper: `foldl min` is bounded above by the initial accumulator. -/
theorem foldl_min_le_init {α : Type*} (f : α → ℕ) (L : List α) (a : ℕ) :
    L.foldl (fun z x => min z (f x)) a ≤ a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min a (f y))) (min_le_left _ _)

/-- Helper: `key sp pages` upper bound when `sp < 2^S` and `∀ x ∈ pages, x < 8`. -/
theorem key_lt_bound (sp : ℕ) (pages : List ℕ) (B : ℕ) (hsp : sp < B)
    (hpages : ∀ x ∈ pages, x < 8) :
    key sp pages < B * 8 ^ pages.length := by
  unfold key
  have hperm := foldr_insertPage_perm pages
  rw [← hperm.length_eq]
  have hpb : ∀ x ∈ pages.foldr insertPage [], x < 8 := fun x hx => hpages x (hperm.subset hx)
  suffices ∀ (L : List ℕ) (acc B : ℕ), acc < B → (∀ x ∈ L, x < 8) →
      L.foldl (fun u x => 8 * u + x) acc < B * 8 ^ L.length by
    exact this _ sp B hsp hpb
  intro L
  induction L with
  | nil => intro acc B h _; simpa using h
  | cons a t ih =>
    intro acc B hacc hall
    simp only [List.foldl_cons, List.length_cons, pow_succ']
    have ha : a < 8 := hall a (List.mem_cons_self ..)
    have hstep : 8 * acc + a < (B * 8) := by omega
    have hres := ih (8 * acc + a) (B * 8) hstep (fun x hx => hall x (List.mem_cons_of_mem a hx))
    simpa [mul_assoc] using hres

/-- Disjointness bounds on `canonicalCopy` for each block. -/
private theorem foldl_min_pair_le_init {α β : Type*} (f : α → β → ℕ) (L : List (α × β)) (a : ℕ) :
    L.foldl (fun z (s, p) => min z (f s p)) a ≤ a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons y ys ih =>
    rcases y with ⟨s, p⟩
    simp only [List.foldl_cons]
    exact le_trans (ih (min a (f s p))) (min_le_left _ _)

private theorem canonicalCopy_le_start (c : Case) (b : Block) (m : ℕ) :
    let l := c.layout b
    let syms := if b = .second then secondSymmetries else if b = .depthOne then depthOneSymmetries c else []
    let perPage := if b = .depthOne then (syms.filter fun s => s.1 == List.range l.spine.length).map Prod.snd else []
    let pg := fun x => perPage.foldl (fun q p => min q (permute p x)) x
    canonicalCopy c b m ≤ key (l.spineMask m) ((l.pageMasks m).map pg) := by
  unfold canonicalCopy
  dsimp only
  exact foldl_min_le_init _ _ _

theorem canonicalCopy_lt_depthOne (c : Case) (m : ℕ) :
    canonicalCopy c .depthOne m < 65536 := by
  have hle := canonicalCopy_le_start c .depthOne m
  simp only [reduceCtorEq, ↓reduceIte] at hle
  refine lt_of_le_of_lt hle ?_
  have hsp : (c.layout .depthOne).spineMask m < 16 := by
    have h1 : (c.layout .depthOne).spine.length = 4 := by cases c <;> rfl
    unfold CopyLayout.spineMask
    rw [Nat.and_two_pow_sub_one_eq_mod, h1]
    exact Nat.mod_lt _ (by omega)
  have hpg_lt : ∀ x ∈ ((c.layout .depthOne).pageMasks m).map (fun x =>
      (((depthOneSymmetries c).filter fun s => s.1 == List.range (c.layout .depthOne).spine.length).map Prod.snd).foldl
        (fun q p => min q (permute p x)) x), x < 8 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine lt_of_le_of_lt (foldl_min_le_init (fun p => permute p y) _ y) ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    have hp : (c.layout .depthOne).page.length = 3 := by cases c <;> rfl
    rw [Nat.and_two_pow_sub_one_eq_mod, hp]
    exact Nat.mod_lt _ (by omega)
  have hlen : (((c.layout .depthOne).pageMasks m).map (fun x =>
      (((depthOneSymmetries c).filter fun s => s.1 == List.range (c.layout .depthOne).spine.length).map Prod.snd).foldl
        (fun q p => min q (permute p x)) x)).length ≤ 4 := by
    simp [CopyLayout.pageMasks]; cases c <;> decide
  have hk := key_lt_bound _ _ 16 hsp hpg_lt
  have hpow : 16 * 8 ^ (((c.layout .depthOne).pageMasks m).map (fun x =>
      (((depthOneSymmetries c).filter fun s => s.1 == List.range (c.layout .depthOne).spine.length).map Prod.snd).foldl
        (fun q p => min q (permute p x)) x)).length ≤ 16 * 8 ^ 4 :=
    Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) hlen)
  omega

theorem canonicalCopy_lt_first (c : Case) (m : ℕ) :
    canonicalCopy c .first m < 1024 := by
  unfold canonicalCopy
  simp only [reduceCtorEq, ↓reduceIte, List.foldl_nil, List.map_id']
  have hsp : (c.layout .first).spineMask m < 16 := by
    have h1 : (c.layout .first).spine.length = 4 := by cases c <;> rfl
    unfold CopyLayout.spineMask
    rw [Nat.and_two_pow_sub_one_eq_mod, h1]
    exact Nat.mod_lt _ (by omega)
  have hpg_lt : ∀ x ∈ (c.layout .first).pageMasks m, x < 8 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    have hp : (c.layout .first).page.length = 3 := by cases c <;> rfl
    rw [Nat.and_two_pow_sub_one_eq_mod, hp]
    exact Nat.mod_lt _ (by omega)
  have hlen : ((c.layout .first).pageMasks m).length = 2 := by
    simp [CopyLayout.pageMasks]; cases c <;> rfl
  have hk := key_lt_bound _ _ 16 hsp hpg_lt
  simp only [hlen] at hk
  exact hk

/-! ### Part 4: Building the symmetrized vector `x : ℕ → ℝ` and proving `Feasible c x` -/

/-- Averaging a real function over `stabilizer e` (16 elements). -/
def avgStab (e : ℕ) (f : List ℕ → ℝ) : ℝ :=
  ((stabilizer e).map f).sum / 16

/-- Group-shift invariance of `avgStab`: multiplying on the left by `q ∈ stabilizer e`
permutes `stabilizer e`, leaving the average unchanged. -/
theorem avgStab_comp_left {e : ℕ} (he : e = 0 ∨ e = 4) {q : List ℕ} (hq : q ∈ stabilizer e)
    (f : List ℕ → ℝ) :
    avgStab e (fun p => f (compPermList q p)) = avgStab e f := by
  have hg : stabIsGroup e = true := by rcases he with rfl | rfl; exact stabilizer_group_valid.1; exact stabilizer_group_valid.2
  have h1 := Bool.and_eq_true_iff.mp hg
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hnd : (stabilizer e).Nodup := by simpa using h2.2
  have hcl : ∀ p ∈ stabilizer e, compPermList q p ∈ stabilizer e := fun p hp => by
    have hq' := List.all_eq_true.mp h1.2 q hq
    have hcl' := (Bool.and_eq_true_iff.mp hq').2
    simpa [List.contains_iff_mem] using List.all_eq_true.mp hcl' p hp
  have hinj : ∀ p₁ ∈ stabilizer e, ∀ p₂ ∈ stabilizer e,
      compPermList q p₁ = compPermList q p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hq_perm : isPermList 8 q = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1.2 q hq)).1).1
    have hp1_perm : isPermList 8 p₁ = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1.2 p₁ hp₁)).1).1
    have hp2_perm : isPermList 8 p₂ = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1.2 p₂ hp₂)).1).1
    have hlen1 : p₁.length = 8 := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp1_perm).1
    have hlen2 : p₂.length = 8 := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp2_perm).1
    have hlenq : q.length = 8 := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hq_perm).1
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have hget := congrArg (fun L => L[i]!) heq
    have h1lt : p₁[i] < 8 := isPermList_lt hp1_perm (by omega)
    have h2lt : p₂[i] < 8 := isPermList_lt hp2_perm (by omega)
    simp only [compPermList, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (p₁.map _).length by simpa using hi1),
      List.getElem?_eq_getElem (show i < (p₂.map _).length by simpa using hi2),
      Option.getD_some, List.getElem_map,
      List.getElem?_eq_getElem (show p₁[i] < q.length by omega),
      List.getElem?_eq_getElem (show p₂[i] < q.length by omega)] at hget
    have hfin := (listToPerm q hq_perm).injective (Fin.ext (by
      simpa [listToPerm_apply] using hget) :
      listToPerm q hq_perm ⟨p₁[i], h1lt⟩ = listToPerm q hq_perm ⟨p₂[i], h2lt⟩)
    exact congrArg Fin.val hfin
  unfold avgStab
  congr 1
  have hnd_map : ((stabilizer e).map (compPermList q)).Nodup :=
    List.Nodup.map_on (fun a ha b hb hab => hinj a ha b hb hab) hnd
  have hsub : ((stabilizer e).map (compPermList q)).toFinset ⊆ (stabilizer e).toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (hcl p hp)
  have hfeq : ((stabilizer e).map (compPermList q)).toFinset = (stabilizer e).toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hnd_map, List.toFinset_card_of_nodup hnd, List.length_map])
  have hperm : ((stabilizer e).map (compPermList q)).Perm (stabilizer e) :=
    (List.perm_ext_iff_of_nodup hnd_map hnd).mpr fun x => by
      rw [← List.mem_toFinset, ← List.mem_toFinset, hfeq]
  have hmap := hperm.map f
  rw [List.map_map] at hmap
  exact hmap.sum_eq

/-- Right-multiplication invariance of `avgStab`. -/
theorem avgStab_comp_right {e : ℕ} (he : e = 0 ∨ e = 4) {q : List ℕ} (hq : q ∈ stabilizer e)
    (f : List ℕ → ℝ) :
    avgStab e (fun p => f (compPermList p q)) = avgStab e f := by
  have hg : stabIsGroup e = true := by rcases he with rfl | rfl; exact stabilizer_group_valid.1; exact stabilizer_group_valid.2
  have h1 := Bool.and_eq_true_iff.mp hg
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hnd : (stabilizer e).Nodup := by simpa using h2.2
  have hcl : ∀ p ∈ stabilizer e, compPermList p q ∈ stabilizer e := fun p hp => by
    have hp' := List.all_eq_true.mp h1.2 p hp
    have hcl' := (Bool.and_eq_true_iff.mp hp').2
    simpa [List.contains_iff_mem] using List.all_eq_true.mp hcl' q hq
  have hinj : ∀ p₁ ∈ stabilizer e, ∀ p₂ ∈ stabilizer e,
      compPermList p₁ q = compPermList p₂ q → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hq_perm : isPermList 8 q = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1.2 q hq)).1).1
    have hp1_perm : isPermList 8 p₁ = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1.2 p₁ hp₁)).1).1
    have hp2_perm : isPermList 8 p₂ = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1.2 p₂ hp₂)).1).1
    have hlen1 : p₁.length = 8 := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp1_perm).1
    have hlen2 : p₂.length = 8 := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp2_perm).1
    have hlenq : q.length = 8 := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hq_perm).1
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    obtain ⟨j, hj⟩ := (listToPerm q hq_perm).surjective ⟨i, by omega⟩
    have hqj : q[j.val]'(by omega) = i := by
      have := congrArg Fin.val hj; simpa [listToPerm_apply] using this
    have hget := congrArg (fun L => L[j.val]!) heq
    simp only [compPermList, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j.val < (q.map _).length by simpa [hlenq] using j.isLt),
      Option.getD_some, List.getElem_map, hqj,
      List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget
    exact hget
  unfold avgStab
  congr 1
  have hnd_map : ((stabilizer e).map (fun p => compPermList p q)).Nodup :=
    List.Nodup.map_on (fun a ha b hb hab => hinj a ha b hb hab) hnd
  have hsub : ((stabilizer e).map (fun p => compPermList p q)).toFinset ⊆ (stabilizer e).toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (hcl p hp)
  have hfeq : ((stabilizer e).map (fun p => compPermList p q)).toFinset = (stabilizer e).toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hnd_map, List.toFinset_card_of_nodup hnd, List.length_map])
  have hperm : ((stabilizer e).map (fun p => compPermList p q)).Perm (stabilizer e) :=
    (List.perm_ext_iff_of_nodup hnd_map hnd).mpr fun x => by
      rw [← List.mem_toFinset, ← List.mem_toFinset, hfeq]
  have hmap := hperm.map f
  rw [List.map_map] at hmap
  exact hmap.sum_eq

theorem permute_comp {n : ℕ} {p q : List ℕ} (hp : isPermList n p = true) (hq : isPermList n q = true)
    (m : ℕ) : permute p (permute q m) = permute (compPermList p q) m := by
  have hlenp : p.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp).1
  have hlenq : q.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hq).1
  apply Nat.eq_of_testBit_eq; intro k
  apply Bool.eq_iff_iff.mpr
  simp only [permute_testBit, compPermList, List.length_map, List.getElem_map]
  constructor
  · rintro ⟨j, hj, ⟨i, hi, hmi, rfl⟩, rfl⟩
    refine ⟨i, hi, hmi, ?_⟩
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · rintro ⟨i, hi, hmi, rfl⟩
    have hqlt : q[i] < n := isPermList_lt hq (by omega)
    refine ⟨q[i], by omega, ⟨i, hi, hmi, rfl⟩, ?_⟩
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem relabelDist_comp {n : ℕ} {α : Type*} [Fintype α] {p q : List ℕ}
    (hp : isPermList n p = true) (hq : isPermList n q = true)
    (hpq : isPermList n (compPermList p q) = true) (P : ProbDist (Fin n → α)) :
    relabelDist (listToPerm q hq) (relabelDist (listToPerm p hp) P) =
      relabelDist (listToPerm (compPermList p q) hpq) P := by
  have hlenp : p.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp).1
  have hlenq : q.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hq).1
  unfold relabelDist
  rw [map_comp_eq]
  congr 1; funext x; funext i
  simp only [Function.comp_apply]
  congr 1; apply Fin.ext
  simp only [listToPerm_apply, compPermList, List.getElem_map]
  have hqlt : q[i.val]'(by omega) < n := isPermList_lt hq i.isLt
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem avgStab_const {e : ℕ} (he : e = 0 ∨ e = 4) (c : ℝ) :
    avgStab e (fun _ => c) = c := by
  have hlen : (stabilizer e).length = 16 := by rcases he with rfl | rfl <;> decide
  unfold avgStab
  rw [List.map_const', List.sum_replicate, hlen, nsmul_eq_mul]; norm_num

theorem avgStab_add {e : ℕ} (f g : List ℕ → ℝ) :
    avgStab e (fun p => f p + g p) = avgStab e f + avgStab e g := by
  unfold avgStab; rw [← add_div]; congr 1
  induction (stabilizer e) with
  | nil => simp
  | cons a t ih => simp [ih]; ring

theorem avgStab_sub {e : ℕ} (f g : List ℕ → ℝ) :
    avgStab e (fun p => f p - g p) = avgStab e f - avgStab e g := by
  unfold avgStab; rw [← sub_div]; congr 1
  induction (stabilizer e) with
  | nil => simp
  | cons a t ih => simp [ih]; ring

theorem avgStab_le {e : ℕ} {f g : List ℕ → ℝ} (h : ∀ p ∈ stabilizer e, f p ≤ g p) :
    avgStab e f ≤ avgStab e g := by
  unfold avgStab
  apply div_le_div_of_nonneg_right _ (by norm_num)
  suffices ∀ (L : List (List ℕ)), (∀ p ∈ L, f p ≤ g p) → (L.map f).sum ≤ (L.map g).sum from this _ h
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
    intro hL
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hL a (List.mem_cons_self ..)) (ih fun p hp => hL p (List.mem_cons_of_mem a hp))

theorem avgStab_congr {e : ℕ} {f g : List ℕ → ℝ} (h : ∀ p ∈ stabilizer e, f p = g p) :
    avgStab e f = avgStab e g := by
  unfold avgStab; congr 1; congr 1; exact List.map_congr_left h

def relabelByList {k : ℕ} (p : List ℕ) (P : ProbDist (Fin 8 → Fin k)) : ProbDist (Fin 8 → Fin k) :=
  if hp : isPermList 8 p = true then relabelDist (listToPerm p hp) P else P

def ppSubgroup (c : Case) : Finset (Equiv.Perm (Fin (c.layout .depthOne).page.length)) :=
  if h : c.dealer = 0 then
    {1, Equiv.swap ⟨1, by cases c <;> simp [Case.dealer] at h <;> decide⟩
                   ⟨2, by cases c <;> simp [Case.dealer] at h <;> decide⟩}
  else {1}

def gBar {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ) : ℝ :=
  avgStab c.dealer (fun p => maskEnt (relabelByList p P) m / maskEnt P (2 ^ c.dealer))

def hd1Bar {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ) : ℝ :=
  let l := c.layout .depthOne
  let S := ppSubgroup c
  let allPs : Finset (Fin l.copies → Equiv.Perm (Fin l.page.length)) :=
    Fintype.piFinset (fun _ : Fin l.copies => S)
  (∑ ps ∈ allPs, avgStab c.dealer (fun p =>
    maskEnt (flatCopyDistPerm l ps (relabelByList p P)) m / maskEnt P (2 ^ c.dealer))) /
    (allPs.card : ℝ)

def h1Bar {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ) : ℝ :=
  avgStab c.dealer (fun p =>
    maskEnt (flatCopyDist (c.layout .first) (relabelByList p P)) m / maskEnt P (2 ^ c.dealer))

def h2Bar {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ) : ℝ :=
  avgStab c.dealer (fun p =>
    maskEnt (flatCopyDist (c.layout .second)
      (flatCopyDist (c.layout .first) (relabelByList p P))) m / maskEnt P (2 ^ c.dealer))

theorem gBar_permute {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k))
    {q : List ℕ} (hq : q ∈ stabilizer c.dealer) (m : ℕ) :
    gBar c P (permute q m) = gBar c P m := by
  have he : c.dealer = 0 ∨ c.dealer = 4 := by cases c <;> simp [Case.dealer]
  have hq_perm : isPermList 8 q = true := mem_pairPermutations_isPerm (List.mem_filter.mp hq).1
  unfold gBar
  symm
  rw [← avgStab_comp_right he hq]
  apply avgStab_congr
  intro p hp
  have hp_perm : isPermList 8 p = true := mem_pairPermutations_isPerm (List.mem_filter.mp hp).1
  have hcl : compPermList p q ∈ stabilizer c.dealer := by
    have hg : stabIsGroup c.dealer = true := by
      rcases he with h | h <;> rw [h]; exact stabilizer_group_valid.1; exact stabilizer_group_valid.2
    have h1 := (Bool.and_eq_true_iff.mp hg).2
    have hp' := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 p hp)).2
    simpa [List.contains_iff_mem] using List.all_eq_true.mp hp' q hq
  have hpq_perm : isPermList 8 (compPermList p q) = true :=
    mem_pairPermutations_isPerm (List.mem_filter.mp hcl).1
  simp only [relabelByList, dite_eq_left hp_perm, dite_eq_left hpq_perm]
  rw [maskEnt_relabelDist hp_perm, maskEnt_relabelDist hpq_perm, permute_comp hp_perm hq_perm]

theorem gBar_canon {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ) :
    gBar c P ((stabilizer c.dealer).foldl (fun z p => min z (permute p m)) m) = gBar c P m := by
  rcases foldl_min_mem (fun p => permute p m) (stabilizer c.dealer) m with h | ⟨p, hp, h⟩
  · rw [h]
  · rw [h]; exact gBar_permute c P hp m

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
