import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.MaskTools
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.CopyEquivariance

/-! The averaged first- and second-stage entropies depend only on the canonical key. -/

open InfoTheory
open InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

/-- Page permutations leave the entropies of an unpermuted copying stage unchanged. -/
theorem maskEnt_flatCopyDist_pagePerm (l : CopyLayout) {N : ℕ} {A : Type*} [Fintype A]
    (P : ProbDist (Fin N → A)) {m m' : ℕ} (hm : m < 2 ^ l.width) (hm' : m' < 2 ^ l.width)
    (hsp : l.spineMask m' = l.spineMask m) (hperm : (l.pageMasks m').Perm (l.pageMasks m)) :
    maskEnt (flatCopyDist l P) m = maskEnt (flatCopyDist l P) m' := by
  obtain ⟨σ, hσ⟩ := pages_perm_exists_equiv (pageMasks_length l m') (pageMasks_length l m) hperm
  exact (flatCopyDistPerm_pagePerm_eq l (fun _ => 1) σ P m m' hm hm' hsp hσ).symm

/-! ### First stage -/

theorem canonicalCopy_first (c : Case) (m : ℕ) : canonicalCopy c .first m =
    key ((c.layout .first).spineMask m) ((c.layout .first).pageMasks m) := by
  unfold canonicalCopy
  simp only [reduceCtorEq, ↓reduceIte, List.foldl_nil, List.map_id']

/-- The interchange of the two first-stage pages. -/
theorem h1Bar_pagePerm {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m m' : ℕ}
    (hm : m < 2 ^ (c.layout .first).width) (hm' : m' < 2 ^ (c.layout .first).width)
    (hsp : (c.layout .first).spineMask m' = (c.layout .first).spineMask m)
    (hperm : ((c.layout .first).pageMasks m').Perm ((c.layout .first).pageMasks m)) :
    h1Bar c P m = h1Bar c P m' :=
  avgStab_congr fun p _ => congrArg (· / maskEnt P (2 ^ c.dealer))
    (maskEnt_flatCopyDist_pagePerm _ (relabelByList p P) hm hm' hsp hperm)

theorem h1Bar_eq_of_canon {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < 2 ^ (c.layout .first).width) (hm₂ : m₂ < 2 ^ (c.layout .first).width)
    (hcan : canonicalCopy c .first m₁ = canonicalCopy c .first m₂) :
    h1Bar c P m₁ = h1Bar c P m₂ := by
  rw [canonicalCopy_first, canonicalCopy_first] at hcan
  obtain ⟨hsp, hperm⟩ := key_eq_iff_perm
    ((pageMasks_length _ m₁).trans (pageMasks_length _ m₂).symm)
    (pageMasks_lt_eight c (by decide) m₁) (pageMasks_lt_eight c (by decide) m₂) hcan
  exact h1Bar_pagePerm c P hm₁ hm₂ hsp.symm hperm.symm

/-! ### Two symmetries of the first-stage law -/

theorem swapPages_perm (c : Case) : isPermList (c.layout .first).width swapPages10 = true := by
  cases c <;> decide

theorem swapTwo_perm (c : Case) : isPermList (c.layout .first).width swapFirstTwo10 = true := by
  cases c <;> decide

/-- Reading one page atom of a flattened copy. -/
theorem flattenCopy_page (l : CopyLayout) {A : Type*}
    (z : (Fin l.spine.length → A) × (Fin l.copies → Fin l.page.length → A)) {i : ℕ}
    (hi : i < l.width) (j r : ℕ) (hj : j < l.copies) (hr : r < l.page.length)
    (h : i = l.spine.length + l.page.length * j + r) :
    flattenCopy l z ⟨i, hi⟩ = z.2 ⟨j, hj⟩ ⟨r, hr⟩ := by
  subst h
  have hs : l.spine.length + l.page.length * j + r - l.spine.length = l.page.length * j + r := by omega
  have h1 : (l.spine.length + l.page.length * j + r - l.spine.length) / l.page.length = j := by
    rw [hs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  have h2 : (l.spine.length + l.page.length * j + r - l.spine.length) % l.page.length = r := by
    rw [hs, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold flattenCopy
  rw [dite_eq_right (by dsimp only; omega)]
  simp only [h1, h2]

theorem flattenCopy_spine (l : CopyLayout) {A : Type*}
    (z : (Fin l.spine.length → A) × (Fin l.copies → Fin l.page.length → A)) {i : ℕ}
    (hi : i < l.width) (h : i < l.spine.length) :
    flattenCopy l z ⟨i, hi⟩ = z.1 ⟨i, h⟩ := by
  unfold flattenCopy
  exact dite_eq_left h

theorem first_dims (c : Case) : (c.layout .first).spine.length = 4 ∧
    (c.layout .first).page.length = 3 ∧ (c.layout .first).copies = 2 ∧
    (c.layout .first).width = 10 := by
  cases c <;> decide

/-- Interchanging the two first-stage pages preserves the whole joint law. -/
theorem first_swapPages {k : ℕ} (c : Case) (Q : ProbDist (Fin 8 → Fin k)) :
    relabelDist (listToPerm swapPages10 (swapPages_perm c)) (flatCopyDist (c.layout .first) Q) =
      flatCopyDist (c.layout .first) Q := by
  obtain ⟨hs, hp, hc, hw⟩ := first_dims c
  let σ : Equiv.Perm (Fin (c.layout .first).copies) :=
    { toFun := fun i => ⟨1 - i.val, by omega⟩
      invFun := fun i => ⟨1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega)
      right_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega) }
  have hexch := multiPageCopy_exchangeable (splitDist (c.layout .first) Q) σ
  unfold relabelDist flatCopyDist flatCopyDistPerm
  rw [map_comp_eq]
  conv_rhs => rw [← hexch, map_comp_eq]
  congr 1
  funext z
  funext ⟨i, hi⟩
  change flattenCopy (c.layout .first) (z.1, fun j r => z.2 j r)
      (listToPerm swapPages10 (swapPages_perm c) ⟨i, hi⟩) =
    flattenCopy (c.layout .first) (z.1, fun j r => z.2 (σ j) r) ⟨i, hi⟩
  have h10 : i < 10 := by omega
  interval_cases i
  · exact Eq.trans (flattenCopy_spine _ (z.1, fun j r => z.2 j r) (i := 0) (by omega) (by omega))
      (Eq.symm (flattenCopy_spine _ (z.1, fun j r => z.2 (σ j) r) (i := 0) hi (by omega)))
  · exact Eq.trans (flattenCopy_spine _ (z.1, fun j r => z.2 j r) (i := 1) (by omega) (by omega))
      (Eq.symm (flattenCopy_spine _ (z.1, fun j r => z.2 (σ j) r) (i := 1) hi (by omega)))
  · exact Eq.trans (flattenCopy_spine _ (z.1, fun j r => z.2 j r) (i := 2) (by omega) (by omega))
      (Eq.symm (flattenCopy_spine _ (z.1, fun j r => z.2 (σ j) r) (i := 2) hi (by omega)))
  · exact Eq.trans (flattenCopy_spine _ (z.1, fun j r => z.2 j r) (i := 3) (by omega) (by omega))
      (Eq.symm (flattenCopy_spine _ (z.1, fun j r => z.2 (σ j) r) (i := 3) hi (by omega)))
  · exact Eq.trans (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 7) (by omega) 1 0 (by omega) (by omega) (by rw [hs, hp]))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 (σ j) r) (i := 4) hi 0 0 (by omega) (by omega) (by rw [hs, hp])))
  · exact Eq.trans (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 8) (by omega) 1 1 (by omega) (by omega) (by rw [hs, hp]))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 (σ j) r) (i := 5) hi 0 1 (by omega) (by omega) (by rw [hs, hp])))
  · exact Eq.trans (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 9) (by omega) 1 2 (by omega) (by omega) (by rw [hs, hp]))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 (σ j) r) (i := 6) hi 0 2 (by omega) (by omega) (by rw [hs, hp])))
  · exact Eq.trans (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 4) (by omega) 0 0 (by omega) (by omega) (by rw [hs, hp]))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 (σ j) r) (i := 7) hi 1 0 (by omega) (by omega) (by rw [hs, hp])))
  · exact Eq.trans (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 5) (by omega) 0 1 (by omega) (by omega) (by rw [hs, hp]))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 (σ j) r) (i := 8) hi 1 1 (by omega) (by omega) (by rw [hs, hp])))
  · exact Eq.trans (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 6) (by omega) 0 2 (by omega) (by omega) (by rw [hs, hp]))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 (σ j) r) (i := 9) hi 1 2 (by omega) (by omega) (by rw [hs, hp])))

/-- A base element of the dealer stabilizer that interchanges the first two spine atoms. -/
def firstSwap (c : Case) : List ℕ := if c.dealer = 4 then baseSwap4 else baseSwap0

theorem firstSwap_mem (c : Case) : firstSwap c ∈ stabilizer c.dealer := by cases c <;> decide

theorem firstSwap_spine (c : Case) :
    induced (firstSwap c) (c.layout .first).spine = some [1, 0, 2, 3] := by cases c <;> decide

theorem firstSwap_page (c : Case) :
    induced (firstSwap c) (c.layout .first).page = some [0, 1, 2] := by cases c <;> decide

theorem permute_testBit_listToPerm {n : ℕ} {p : List ℕ} (hp : isPermList n p = true) (m : ℕ)
    (i : Fin n) : (permute p m).testBit (listToPerm p hp i).val = m.testBit i.val := by
  have hlen : p.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp).1
  apply Bool.eq_iff_iff.mpr
  rw [permute_testBit]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    have h : (⟨j, by omega⟩ : Fin n) = i := (listToPerm p hp).injective (Fin.ext h2)
    have hij : j = i.val := congrArg Fin.val h
    rwa [hij] at h1
  · intro h
    exact ⟨i.val, by omega, h, (listToPerm_apply hp i).symm⟩

/-- Recoding of one composite atom by a permutation of its positions. -/
def atomRelabel {n : ℕ} (A : Type*) (π : Equiv.Perm (Fin n)) :
    (Fin n → Option A) ≃ (Fin n → Option A) := Equiv.arrowCongr π.symm (Equiv.refl _)

theorem subTuple_relabel {n : ℕ} {A : Type*} {p : List ℕ} (hp : isPermList n p = true)
    (mask : ℕ) (x : Fin n → A) :
    subTuple mask (fun i => x (listToPerm p hp i)) =
      atomRelabel A (listToPerm p hp) (subTuple (permute p mask) x) := by
  funext i
  change (if mask.testBit i.val then some (x (listToPerm p hp i)) else none) =
    if (permute p mask).testBit (listToPerm p hp i).val then some (x (listToPerm p hp i)) else none
  rw [permute_testBit_listToPerm]

/-- Interchanging the first two spine elements in the base scheme permutes the first-stage
atoms, up to a fixed bijective recoding of each atom. -/
theorem first_swapTwo {k : ℕ} (c : Case) (Q : ProbDist (Fin 8 → Fin k))
    (hq : isPermList 8 (firstSwap c) = true) :
    flatCopyDist (c.layout .first) (relabelDist (listToPerm (firstSwap c) hq) Q) =
      (relabelDist (listToPerm swapFirstTwo10 (swapTwo_perm c))
        (flatCopyDist (c.layout .first) Q)).map
          fun x i => atomRelabel (Fin k) (listToPerm (firstSwap c) hq) (x i) := by
  have hs : isPermList (c.layout .first).spine.length [1, 0, 2, 3] = true := by cases c <;> decide
  have ht : isPermList (c.layout .first).page.length [0, 1, 2] = true := by cases c <;> decide
  have h := flatCopyDistPerm_map (c.layout .first) (fun _ => 1) Q
    (fun x i => x (listToPerm (firstSwap c) hq i))
    (Equiv.arrowCongr (listToPerm [1, 0, 2, 3] hs).symm
      (atomRelabel (Fin k) (listToPerm (firstSwap c) hq)))
    (Equiv.arrowCongr (listToPerm [0, 1, 2] ht).symm
      (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))) (fun x => by
        apply Prod.ext
        · funext i
          have hi := induced_perm (firstSwap_spine c) hs i
          change subTuple _ (fun i => x (listToPerm (firstSwap c) hq i)) =
            atomRelabel (Fin k) (listToPerm (firstSwap c) hq) (subTuple _ x)
          rw [subTuple_relabel, ← hi]
          rfl
        · funext r
          have hr := induced_perm (firstSwap_page c) ht r
          change subTuple _ (fun i => x (listToPerm (firstSwap c) hq i)) =
            atomRelabel (Fin k) (listToPerm (firstSwap c) hq) (subTuple _ x)
          rw [subTuple_relabel, ← hr]
          rfl)
  unfold flatCopyDist
  unfold relabelDist at h ⊢
  rw [h]
  unfold flatCopyDistPerm
  rw [map_comp_eq, map_comp_eq]
  congr 1
  funext z
  funext ⟨i, hi⟩
  obtain ⟨hs', hp', hc, hw⟩ := first_dims c
  change flattenCopy (c.layout .first)
      (fun i => atomRelabel (Fin k) (listToPerm (firstSwap c) hq) (z.1 (listToPerm [1, 0, 2, 3] hs i)),
        fun j r => atomRelabel (Fin k) (listToPerm (firstSwap c) hq)
          (z.2 j (listToPerm [0, 1, 2] ht r))) ⟨i, hi⟩ =
    atomRelabel (Fin k) (listToPerm (firstSwap c) hq)
      (flattenCopy (c.layout .first) (z.1, fun j r => z.2 j r)
        (listToPerm swapFirstTwo10 (swapTwo_perm c) ⟨i, hi⟩))
  have h10 : i < 10 := by omega
  interval_cases i
  · exact Eq.trans (flattenCopy_spine _ _ (i := 0) hi (by omega)) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_spine _ (z.1, fun j r => z.2 j r) (i := 1) (by omega) (by omega))))
  · exact Eq.trans (flattenCopy_spine _ _ (i := 1) hi (by omega)) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_spine _ (z.1, fun j r => z.2 j r) (i := 0) (by omega) (by omega))))
  · exact Eq.trans (flattenCopy_spine _ _ (i := 2) hi (by omega)) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_spine _ (z.1, fun j r => z.2 j r) (i := 2) (by omega) (by omega))))
  · exact Eq.trans (flattenCopy_spine _ _ (i := 3) hi (by omega)) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_spine _ (z.1, fun j r => z.2 j r) (i := 3) (by omega) (by omega))))
  · exact Eq.trans (flattenCopy_page _ _ (i := 4) hi 0 0 (by omega) (by omega) (by rw [hs', hp'])) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 4) (by omega) 0 0 (by omega) (by omega) (by rw [hs', hp']))))
  · exact Eq.trans (flattenCopy_page _ _ (i := 5) hi 0 1 (by omega) (by omega) (by rw [hs', hp'])) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 5) (by omega) 0 1 (by omega) (by omega) (by rw [hs', hp']))))
  · exact Eq.trans (flattenCopy_page _ _ (i := 6) hi 0 2 (by omega) (by omega) (by rw [hs', hp'])) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 6) (by omega) 0 2 (by omega) (by omega) (by rw [hs', hp']))))
  · exact Eq.trans (flattenCopy_page _ _ (i := 7) hi 1 0 (by omega) (by omega) (by rw [hs', hp'])) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 7) (by omega) 1 0 (by omega) (by omega) (by rw [hs', hp']))))
  · exact Eq.trans (flattenCopy_page _ _ (i := 8) hi 1 1 (by omega) (by omega) (by rw [hs', hp'])) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 8) (by omega) 1 1 (by omega) (by omega) (by rw [hs', hp']))))
  · exact Eq.trans (flattenCopy_page _ _ (i := 9) hi 1 2 (by omega) (by omega) (by rw [hs', hp'])) (congrArg (atomRelabel (Fin k) (listToPerm (firstSwap c) hq))
      (Eq.symm (flattenCopy_page _ (z.1, fun j r => z.2 j r) (i := 9) (by omega) 1 2 (by omega) (by omega) (by rw [hs', hp']))))

/-! ### Second stage -/

theorem canonicalCopy_second (c : Case) (m : ℕ) : canonicalCopy c .second m =
    secondSymmetries.foldl (fun z st => min z
      (key (permute st.1 ((c.layout .second).spineMask m))
        (((c.layout .second).pageMasks m).map (permute st.2))))
      (key ((c.layout .second).spineMask m) ((c.layout .second).pageMasks m)) := by
  unfold canonicalCopy
  simp only [↓reduceIte, reduceCtorEq, List.foldl_nil, List.map_id']

theorem h2Bar_pagePerm {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m m' : ℕ}
    (hm : m < 2 ^ (c.layout .second).width) (hm' : m' < 2 ^ (c.layout .second).width)
    (hsp : (c.layout .second).spineMask m' = (c.layout .second).spineMask m)
    (hperm : ((c.layout .second).pageMasks m').Perm ((c.layout .second).pageMasks m)) :
    h2Bar c P m = h2Bar c P m' :=
  avgStab_congr fun p _ => congrArg (· / maskEnt P (2 ^ c.dealer))
    (maskEnt_flatCopyDist_pagePerm _ (flatCopyDist (c.layout .first) (relabelByList p P))
      hm hm' hsp hperm)

theorem h2Bar_swapPages {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m m' : ℕ}
    (h : ActsOn (c.layout .second) [0, 1, 4, 5, 2, 3] [0, 2, 1] m m') :
    h2Bar c P m = h2Bar c P m' := by
  have hs : isPermList (c.layout .second).spine.length [0, 1, 4, 5, 2, 3] = true := by
    cases c <;> decide
  have ht : isPermList (c.layout .second).page.length [0, 2, 1] = true := by cases c <;> decide
  have h1 : induced swapPages10 (c.layout .second).spine = some [0, 1, 4, 5, 2, 3] := by
    cases c <;> decide
  have h2 : induced swapPages10 (c.layout .second).page = some [0, 2, 1] := by cases c <;> decide
  refine avgStab_congr fun p _ => congrArg (· / maskEnt P (2 ^ c.dealer)) ?_
  have hg := maskEnt_flatCopyDist_equiv (c.layout .second) (swapPages_perm c) hs ht
    (induced_perm h1 hs) (induced_perm h2 ht)
    (flatCopyDist (c.layout .first) (relabelByList p P)) m m' h.1 h.page
  rw [first_swapPages] at hg
  exact hg

theorem h2Bar_swapTwo {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m m' : ℕ}
    (h : ActsOn (c.layout .second) [1, 0, 2, 3, 4, 5] [0, 1, 2] m m') :
    h2Bar c P m = h2Bar c P m' := by
  have hq := stabilizer_perm (firstSwap_mem c)
  have hs : isPermList (c.layout .second).spine.length [1, 0, 2, 3, 4, 5] = true := by
    cases c <;> decide
  have ht : isPermList (c.layout .second).page.length [0, 1, 2] = true := by cases c <;> decide
  have h1 : induced swapFirstTwo10 (c.layout .second).spine = some [1, 0, 2, 3, 4, 5] := by
    cases c <;> decide
  have h2 : induced swapFirstTwo10 (c.layout .second).page = some [0, 1, 2] := by
    cases c <;> decide
  refine (avgStab_shift c P (firstSwap_mem c) hq fun Q =>
    maskEnt (flatCopyDist (c.layout .second) (flatCopyDist (c.layout .first) Q)) m /
      maskEnt P (2 ^ c.dealer)).symm.trans ?_
  refine avgStab_congr fun p _ => congrArg (· / maskEnt P (2 ^ c.dealer)) ?_
  rw [first_swapTwo, maskEnt_flatCopyDist_recode]
  exact maskEnt_flatCopyDist_equiv (c.layout .second) (swapTwo_perm c) hs ht
    (induced_perm h1 hs) (induced_perm h2 ht)
    (flatCopyDist (c.layout .first) (relabelByList p P)) m m' h.1 h.page

theorem secondSymmetries_perm {st : List ℕ × List ℕ} (hst : st ∈ secondSymmetries) :
    isPermList 6 st.1 = true ∧ isPermList 3 st.2 = true := by
  have h : (secondSymmetries.all fun st => isPermList 6 st.1 && isPermList 3 st.2) = true := by
    decide
  simpa using List.all_eq_true.mp h st hst

theorem map_permute_range {n : ℕ} {L : List ℕ} (h : ∀ x ∈ L, x < 2 ^ n) :
    L.map (permute (List.range n)) = L := by
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun x hx => permute_range (h x hx)

/-- The averaged second-stage profile is invariant under the four auxiliary symmetries. -/
theorem h2Bar_secondSymmetries {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k))
    {st : List ℕ × List ℕ} (hst : st ∈ secondSymmetries) {m m' : ℕ}
    (hm : m < 2 ^ (c.layout .second).width) (hm' : m' < 2 ^ (c.layout .second).width)
    (h : ActsOn (c.layout .second) st.1 st.2 m m') : h2Bar c P m = h2Bar c P m' := by
  simp only [secondSymmetries, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl
  · have h1 : (c.layout .second).spineMask m' = (c.layout .second).spineMask m :=
      h.1.trans (permute_range (n := 6) (spineMask_lt _ m))
    have h2 : (c.layout .second).pageMasks m' = (c.layout .second).pageMasks m :=
      h.2.trans (map_permute_range (n := 3) fun x hx => pageMasks_lt hx)
    exact h2Bar_pagePerm c P hm hm' h1 (by rw [h2])
  · exact h2Bar_swapPages c P h
  · exact h2Bar_swapTwo c P h
  · obtain ⟨u, _, hu⟩ := exists_actsOn (c.layout .second) (s := [0, 1, 4, 5, 2, 3])
      (t := [0, 2, 1]) (by cases c <;> decide) (by cases c <;> decide) m
    refine (h2Bar_swapPages c P hu).trans (h2Bar_swapTwo c P ⟨?_, ?_⟩)
    · rw [hu.1, h.1, permute_comp (n := 6) (by decide) (by decide)]
      rfl
    · rw [hu.2, h.2, List.map_map]
      apply List.map_congr_left
      intro x _
      rw [Function.comp_apply, permute_comp (n := 3) (by decide) (by decide)]
      rfl

theorem h2Bar_rep {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m : ℕ}
    (hm : m < 2 ^ (c.layout .second).width) : ∃ m' < 2 ^ (c.layout .second).width,
      key ((c.layout .second).spineMask m') ((c.layout .second).pageMasks m') =
        canonicalCopy c .second m ∧ h2Bar c P m = h2Bar c P m' := by
  rw [canonicalCopy_second]
  rcases foldl_min_mem (fun st : List ℕ × List ℕ =>
      key (permute st.1 ((c.layout .second).spineMask m))
        (((c.layout .second).pageMasks m).map (permute st.2))) secondSymmetries
      (key ((c.layout .second).spineMask m) ((c.layout .second).pageMasks m)) with h0 | ⟨st, hst, h⟩
  · exact ⟨m, hm, h0.symm, rfl⟩
  · obtain ⟨h1, h2⟩ := secondSymmetries_perm hst
    obtain ⟨m', hm', ha⟩ := exists_actsOn (c.layout .second) (s := st.1) (t := st.2) h1 h2 m
    exact ⟨m', hm', by rw [h, ha.1, ha.2], h2Bar_secondSymmetries c P hst hm hm' ha⟩

theorem h2Bar_eq_of_canon {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < 2 ^ (c.layout .second).width) (hm₂ : m₂ < 2 ^ (c.layout .second).width)
    (hcan : canonicalCopy c .second m₁ = canonicalCopy c .second m₂) :
    h2Bar c P m₁ = h2Bar c P m₂ := by
  obtain ⟨r₁, hr₁, hk₁, hb₁⟩ := h2Bar_rep c P hm₁
  obtain ⟨r₂, hr₂, hk₂, hb₂⟩ := h2Bar_rep c P hm₂
  obtain ⟨hsp, hperm⟩ := key_eq_iff_perm
    ((pageMasks_length _ r₁).trans (pageMasks_length _ r₂).symm)
    (pageMasks_lt_eight c (by decide) r₁) (pageMasks_lt_eight c (by decide) r₂)
    (hk₁.trans (hcan.trans hk₂.symm))
  rw [hb₁, hb₂]
  exact h2Bar_pagePerm c P hr₁ hr₂ hsp.symm hperm.symm

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
