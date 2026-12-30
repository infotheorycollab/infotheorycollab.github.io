import InfoTheory.PaperProofs.MrdAgreementProcessSupport.ExtraMatches
import InfoTheory.PaperProofs.MrdAgreementProcessSupport.ConvAlgebra

/-!
# Stopped Generating-Function Expansion, Theorem 1, and Corollary 1

This module proves:
- **Theorem 1** (`thm:law`, `theorem1_agreement_law`): for `R = ⌊n / (2t)⌋ ≥ 12` and
  `λ ≤ R / 8`, every MRD code satisfies `d_TV(X, Y) ≤ e^{-λ} η_R` with `η_R < 1`,
  `ρ(C) = n - k`, and `|e^λ p_C - 1| ≤ η_R`.
- **Corollary 1** (`cor:list`, `corollary1_list_size`): under the same hypotheses,
  `d_TV(L(A), J) ≤ e^{-λ} η_R + λ^2 / (2 Q^k)`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.MrdAgreementProcess

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma list_map_sum_le_map_sum {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Explicit recursive list of all sublists of `L`, avoiding definitional-equality friction. -/
private def mySublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: l => mySublists l ++ (mySublists l).map (List.cons a)

private lemma mem_mySublists {α : Type*} {L S : List α} : S ∈ mySublists L ↔ S.Sublist L := by
  induction L generalizing S with
  | nil => simp [mySublists]
  | cons a l ih =>
    simp only [mySublists, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨T, hT, rfl⟩)
      · exact List.Sublist.cons a h
      · exact List.Sublist.cons_cons a hT
    · intro h
      cases h with
      | cons _ h' => exact Or.inl h'
      | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩

private lemma mySublists_nodup {α : Type*} {L : List α} (hL : L.Nodup) : (mySublists L).Nodup := by
  induction L with
  | nil => simp [mySublists]
  | cons a l ih =>
    obtain ⟨hal, hln⟩ := List.nodup_cons.mp hL
    rw [mySublists, List.nodup_append]
    refine ⟨ih hln, (ih hln).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro S hS₁ T hT₂ heq
    obtain ⟨T', _, rfl⟩ := List.mem_map.mp hT₂
    subst heq
    exact hal ((mem_mySublists.mp hS₁).subset List.mem_cons_self)

section DirectList

/-- Span of a list of `t`-subspaces. -/
def listSpan {n t : ℕ} (P : List (Grassmannian F n t)) : Submodule F (Fin n → F) :=
  P.foldr (fun U S => U.1 ⊔ S) ⊥

/-- Recursive directness predicate for a list of `t`-subspaces. -/
def IsDirectList {n t : ℕ} : List (Grassmannian F n t) → Prop
  | [] => True
  | U :: P => IsDirectList P ∧ U.1 ⊓ listSpan P = ⊥

lemma listSpan_nil {n t : ℕ} : listSpan ([] : List (Grassmannian F n t)) = ⊥ := rfl

lemma listSpan_cons {n t : ℕ} (U : Grassmannian F n t) (P : List (Grassmannian F n t)) :
    listSpan (U :: P) = U.1 ⊔ listSpan P := rfl

lemma listSpan_append {n t : ℕ} (P Q : List (Grassmannian F n t)) :
    listSpan (P ++ Q) = listSpan P ⊔ listSpan Q := by
  induction P with
  | nil => simp [listSpan_nil]
  | cons U P ih =>
    rw [List.cons_append, listSpan_cons, ih, listSpan_cons, sup_assoc]

lemma listSpan_eq_iSup {n t : ℕ} (P : List (Grassmannian F n t)) :
    listSpan P = ⨆ i : Fin P.length, (P.get i).1 := by
  induction P with
  | nil =>
    simp [listSpan]
  | cons U P ih =>
    rw [listSpan_cons, ih]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · exact le_iSup (fun i : Fin (U :: P).length => ((U :: P).get i).1) ⟨0, Nat.succ_pos _⟩
      · refine iSup_le fun i => ?_
        exact le_iSup (fun j : Fin (U :: P).length => ((U :: P).get j).1) i.succ
    · refine iSup_le fun i => ?_
      refine Fin.cases ?_ ?_ i
      · exact le_sup_left
      · intro j
        exact le_trans (le_iSup (fun k : Fin P.length => (P.get k).1) j) le_sup_right

lemma mem_le_listSpan {n t : ℕ} {U : Grassmannian F n t} {P : List (Grassmannian F n t)}
    (hU : U ∈ P) : U.1 ≤ listSpan P := by
  induction P with
  | nil => cases hU
  | cons V P ih =>
    rcases List.mem_cons.mp hU with rfl | hmem
    · exact le_sup_left
    · exact le_trans (ih hmem) le_sup_right

/-- Elementary modular-lattice helper: if `A ⊓ B = ⊥` and `C ⊓ (A ⊔ B) = ⊥`, then `A ⊓ (C ⊔ B) = ⊥`. -/
private lemma inf_sup_eq_bot_of_disjoint {V : Type*} [AddCommGroup V] [Module F V]
    {A B C : Submodule F V} (hAB : A ⊓ B = ⊥) (hCAB : C ⊓ (A ⊔ B) = ⊥) :
    A ⊓ (C ⊔ B) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x ⟨hxA, hxCB⟩
  rcases Submodule.mem_sup.mp hxCB with ⟨c, hcC, b, hbB, rfl⟩
  have hcAB : c ∈ A ⊔ B := by
    have h1 : (c + b) - b ∈ A ⊔ B :=
      Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hbB)
    simpa using h1
  have hc0 : c = 0 := (Submodule.eq_bot_iff _).mp hCAB c ⟨hcC, hcAB⟩
  subst hc0
  simp only [zero_add] at hxA ⊢
  exact (Submodule.eq_bot_iff _).mp hAB b ⟨hxA, hbB⟩

lemma finrank_listSpan_le {n t : ℕ} (P : List (Grassmannian F n t)) :
    Module.finrank F (listSpan P) ≤ P.length * t := by
  induction P with
  | nil => rw [listSpan_nil, finrank_bot]; exact Nat.zero_le _
  | cons U P ih =>
    rw [listSpan_cons, List.length_cons, Nat.add_mul, one_mul]
    have h := Submodule.finrank_sup_add_finrank_inf_eq U.1 (listSpan P)
    rw [U.2] at h
    omega

lemma isDirectList_iff_finrank {n t : ℕ} (P : List (Grassmannian F n t)) :
    IsDirectList P ↔ Module.finrank F (listSpan P) = P.length * t := by
  induction P with
  | nil =>
    rw [IsDirectList, listSpan_nil, finrank_bot, List.length_nil, zero_mul]
    simp
  | cons U P ih =>
    rw [IsDirectList, listSpan_cons, List.length_cons, Nat.add_mul, one_mul, ih]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U.1 (listSpan P)
    have hle := finrank_listSpan_le P
    rw [U.2] at hadd
    constructor
    · rintro ⟨hP, hU⟩
      rw [hU, finrank_bot, add_zero] at hadd
      omega
    · intro hEq
      have hP : Module.finrank F (listSpan P) = P.length * t := by omega
      have hinf0 : Module.finrank F (U.1 ⊓ listSpan P : Submodule F (Fin n → F)) = 0 := by omega
      exact ⟨hP, Submodule.finrank_eq_zero.mp hinf0⟩

lemma isDirectList_iff_isDirectFamily {n t : ℕ} (P : List (Grassmannian F n t)) :
    IsDirectList P ↔ IsDirectFamily (fun i : Fin P.length => P.get i) := by
  rw [isDirectList_iff_finrank, IsDirectFamily, ← listSpan_eq_iSup]

lemma isDirectFamily_comp_equiv {n t s₁ s₂ : ℕ} (e : Fin s₁ ≃ Fin s₂)
    (U : Fin s₂ → Grassmannian F n t) (hU : IsDirectFamily U) :
    IsDirectFamily (U ∘ e) := by
  unfold IsDirectFamily at hU ⊢
  have hsup : (⨆ i : Fin s₁, ((U ∘ e) i).1) = ⨆ j : Fin s₂, (U j).1 :=
    Equiv.iSup_congr e (fun _ => rfl)
  have hcard : s₁ = s₂ := by simpa using Fintype.card_congr e
  rw [hsup, hcard]
  exact hU

lemma listSpan_perm {n t : ℕ} {P Q : List (Grassmannian F n t)} (h : P.Perm Q) :
    listSpan P = listSpan Q := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [listSpan_cons, ih]
  | swap a b l => simp [listSpan_cons, sup_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma isDirectList_perm {n t : ℕ} {P Q : List (Grassmannian F n t)} (h : P.Perm Q) :
    IsDirectList P ↔ IsDirectList Q := by
  rw [isDirectList_iff_finrank, isDirectList_iff_finrank, listSpan_perm h, h.length_eq]

lemma isDirectFamily_injective {n t s : ℕ} (ht : 1 ≤ t) {U : Fin s → Grassmannian F n t}
    (hU : IsDirectFamily U) : Function.Injective U := by
  intro i j hij
  by_contra hne
  -- Since `U i = U j` with `i ≠ j`, `⨆ k, (U k).1 = (Finset.univ.erase j).sup (fun k => (U k).1)`,
  -- which has finrank `≤ (s - 1) * t < s * t`!
  have hsup_eq : (⨆ k : Fin s, (U k).1) = (Finset.univ.erase j).sup (fun k => (U k).1) := by
    apply le_antisymm
    · refine iSup_le fun k => ?_
      by_cases hkj : k = j
      · subst hkj
        rw [← hij]
        exact Finset.le_sup (f := fun k => (U k).1) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
      · exact Finset.le_sup (f := fun k => (U k).1) (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    · exact Finset.sup_le fun k _ => le_iSup (fun k : Fin s => (U k).1) k
  have hfin_le : ∀ (S : Finset (Fin s)),
      Module.finrank F (S.sup (fun k => (U k).1) : Submodule F (Fin n → F)) ≤ S.card * t := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [finrank_bot]
    | @insert a S ha ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
      have h := Submodule.finrank_sup_add_finrank_inf_eq (U a).1 (S.sup (fun k => (U k).1))
      rw [(U a).2] at h
      omega
  have h1 := hfin_le (Finset.univ.erase j)
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at h1
  unfold IsDirectFamily at hU
  rw [hsup_eq] at hU
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (Fin.pos j).ne'
  have hlt : (s - 1) * t < s * t := by
    have : s - 1 < s := by omega
    exact Nat.mul_lt_mul_of_pos_right this ht
  omega

lemma isDirectList_nodup {n t : ℕ} (ht : 1 ≤ t) {P : List (Grassmannian F n t)}
    (hP : IsDirectList P) : P.Nodup := by
  have hinj := isDirectFamily_injective ht ((isDirectList_iff_isDirectFamily P).mp hP)
  rw [List.nodup_iff_injective_get]
  exact hinj

lemma isDirectList_of_append_left {n t : ℕ} {P Q : List (Grassmannian F n t)}
    (h : IsDirectList (P ++ Q)) : IsDirectList Q := by
  induction P with
  | nil => exact h
  | cons U P ih => exact ih h.1

lemma isDirectList_cons_append {n t : ℕ} {U : Grassmannian F n t}
    {P Q : List (Grassmannian F n t)} :
    IsDirectList ((U :: P) ++ Q) ↔ IsDirectList (P ++ (U :: Q)) :=
  isDirectList_perm (List.perm_middle.symm)

lemma convList_perm {I : Type*} [Fintype I] [DecidableEq I]
    {L₁ L₂ : List ((I → ℕ) → ℝ)} (h : L₁.Perm L₂) :
    convList L₁ = convList L₂ := by
  induction h with
  | nil => rfl
  | cons f _ ih => simp [convList, ih]
  | swap f g l =>
    simp only [convList]
    rw [← conv_assoc, conv_comm g f, conv_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end DirectList

section StoppedExpansion

open scoped Classical

variable {n m k : ℕ} {C : Finset (LinMap F n m)}

local notation "I" => PairIndex (k + 1) C

/-- Unstopped part of the generating-function expansion from direct prefix `pref` and
remaining active list `rem`, with truncation threshold `R`. -/
noncomputable def unstopped (R : ℕ) : List I → List I → (I → ℕ) → ℝ
  | pref, [] => convList (pref.map elemDiff)
  | pref, a :: rest =>
      fun x => unstopped R pref rest x +
        if a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥ ∧ pref.length + 1 < R
        then unstopped R (a :: pref) rest x
        else 0

/-- Branches stopped because they reached size `R` while remaining direct. -/
noncomputable def sizeRTerm (R : ℕ) : List I → List I → (I → ℕ) → ℝ
  | _, [] => 0
  | pref, a :: rest =>
      fun x => sizeRTerm R pref rest x +
        if a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥ then
          if pref.length + 1 < R then sizeRTerm R (a :: pref) rest x
          else if pref.length + 1 = R then
            conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor)) x
          else 0
        else 0

/-- Branches stopped at their first failure of directness. -/
noncomputable def failTerm (R : ℕ) : List I → List I → (I → ℕ) → ℝ
  | _, [] => 0
  | pref, a :: rest =>
      fun x => failTerm R pref rest x +
        if a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥ then
          if pref.length + 1 < R then failTerm R (a :: pref) rest x
          else 0
        else
          conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor)) x

/-- Exact algebraic decomposition of the stopped generating-function expansion. -/
lemma stopped_expansion_eq (R : ℕ) (pref rem : List I) (hlen : pref.length < R) :
    conv (convList (pref.map elemDiff)) (convList (rem.map elemFactor)) =
      fun x => unstopped R pref rem x + sizeRTerm R pref rem x + failTerm R pref rem x := by
  induction rem generalizing pref with
  | nil =>
    ext x
    simp [convList, conv_delta_zero_right, unstopped, sizeRTerm, failTerm]
  | cons a rest ih =>
    -- Split `elemFactor a = delta 0 + elemDiff a`.
    have hsplit : conv (convList (pref.map elemDiff)) (convList ((a :: rest).map elemFactor)) =
        fun x =>
          conv (convList (pref.map elemDiff)) (convList (rest.map elemFactor)) x +
          conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor)) x := by
      have hef : elemFactor a = fun y => delta (0 : I → ℕ) y + elemDiff a y := by
        ext y; simp [elemFactor, elemDiff, delta]
      have h1 : convList ((a :: rest).map elemFactor) =
          fun y => convList (rest.map elemFactor) y +
            conv (elemDiff a) (convList (rest.map elemFactor)) y := by
        simp only [List.map_cons, convList]
        rw [hef, conv_add_left, conv_delta_zero_left]
      have h2 : conv (convList (pref.map elemDiff)) (conv (elemDiff a) (convList (rest.map elemFactor))) =
          conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor)) := by
        simp only [List.map_cons, convList]
        rw [← conv_assoc, conv_comm (convList (pref.map elemDiff)) (elemDiff a)]
      rw [h1, conv_add_right, h2]
    rw [hsplit]
    ext x
    rw [congrFun (ih pref hlen) x]
    simp only [unstopped, sizeRTerm, failTerm]
    by_cases hdir : a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥
    · by_cases hlt : pref.length + 1 < R
      · have hlen' : (a :: pref).length < R := by simpa using hlt
        rw [congrFun (ih (a :: pref) hlen') x]
        simp only [hdir, hlt, and_self, ↓reduceIte]
        ring
      · have heq : pref.length + 1 = R := by omega
        rw [if_neg (fun h => hlt h.2), if_pos hdir, if_neg hlt, if_pos heq, if_pos hdir, if_neg hlt]
        ring
    · simp only [hdir, false_and, ↓reduceIte, add_zero]
      have hconv_eq : conv (convList (List.map elemDiff (a :: pref))) (convList (List.map elemFactor rest)) x =
          conv (convList (List.map elemDiff (a :: pref))) (convList (List.map elemFactor rest)) x := rfl
      linarith

/-- `unstopped R pref rem` equals the sum of `convList ((S ++ pref).map elemDiff)` over all
sublists `S` of `rem` such that `(S ++ pref).map Prod.fst` is direct and `S.length + pref.length < R`. -/
lemma unstopped_eq_sum_sublists (R : ℕ) (pref rem : List I)
    (hpref : IsDirectList (pref.map Prod.fst)) (hlen : pref.length < R) (x : I → ℕ) :
    unstopped R pref rem x =
      (((mySublists rem).filter (fun S =>
          decide (IsDirectList ((S ++ pref).map Prod.fst) ∧ S.length + pref.length < R))).map
        (fun S => convList ((S ++ pref).map elemDiff) x)).sum := by
  induction rem generalizing pref with
  | nil =>
    simp [unstopped, mySublists, hpref, hlen]
  | cons a rest ih =>
    dsimp only [unstopped]
    rw [mySublists, List.filter_append, List.map_append, List.sum_append]
    rw [ih pref hpref hlen]
    congr 1
    -- Second part: sublists of `a :: rest` that include `a`, i.e., `(mySublists rest).map (a :: ·)`.
    rw [List.filter_map, List.map_map]
    by_cases hcond : a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥ ∧ pref.length + 1 < R
    · rw [if_pos hcond]
      have hpref' : IsDirectList ((a :: pref).map Prod.fst) := ⟨hpref, hcond.1⟩
      have hlen' : (a :: pref).length < R := by simpa using hcond.2
      rw [ih (a :: pref) hpref' hlen']
      -- Compare the two filtered lists on `mySublists rest`.
      have hfilt : (List.filter
          (fun S => decide (IsDirectList ((S ++ a :: pref).map Prod.fst) ∧ S.length + (a :: pref).length < R))
          (mySublists rest)) =
          (List.filter
            ((fun S => decide (IsDirectList ((S ++ pref).map Prod.fst) ∧ S.length + pref.length < R)) ∘
              List.cons a)
            (mySublists rest)) := by
        refine List.filter_congr fun S _ => ?_
        simp only [Function.comp_apply, List.cons_append, List.length_cons, List.map_cons,
          List.map_append, decide_eq_decide]
        constructor
        · rintro ⟨hd, hl⟩
          exact ⟨isDirectList_cons_append.mpr hd, by omega⟩
        · rintro ⟨hd, hl⟩
          exact ⟨isDirectList_cons_append.mp hd, by omega⟩
      rw [hfilt]
      congr 1
      refine List.map_congr_left fun S _ => ?_
      simp only [Function.comp_apply]
      have hperm : ((a :: S) ++ pref).map elemDiff |>.Perm ((S ++ a :: pref).map elemDiff) :=
        List.Perm.map elemDiff List.perm_middle.symm
      exact congrFun (convList_perm hperm.symm) x
    · rw [if_neg hcond]
      -- No sublist `a :: S` can satisfy `IsDirectList ((a :: S ++ pref).map Prod.fst) ∧ (a :: S).length + pref.length < R`.
      have hempty : List.filter
          ((fun S => decide (IsDirectList ((S ++ pref).map Prod.fst) ∧ S.length + pref.length < R)) ∘
            List.cons a)
          (mySublists rest) = [] := by
        rw [List.filter_eq_nil_iff]
        intro S _
        simp only [Function.comp_apply, decide_eq_true_eq, not_and]
        intro hd hl
        apply hcond
        have hd' : IsDirectList (S.map Prod.fst ++ a.1 :: pref.map Prod.fst) := by
          rw [List.cons_append, List.map_cons, List.map_append] at hd
          exact isDirectList_cons_append.mp hd
        have hd'' : IsDirectList (a.1 :: pref.map Prod.fst) :=
          isDirectList_of_append_left hd'
        have hbot : a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥ := hd''.2
        exact ⟨hbot, by simp only [List.length_cons] at hl; omega⟩
      rw [hempty]
      simp

set_option maxHeartbeats 400000 in
/-- `sizeRTerm R pref rem` is `ℓ¹`-summable with `l1Norm` at most `2^R` times the number of
direct `R`-completions of `pref` from `rem`. -/
lemma l1Norm_sizeRTerm_le (R : ℕ) (pref rem : List I)
    (hpref : IsDirectList (pref.map Prod.fst)) (hlen : pref.length < R) :
    Summable (fun x : I → ℕ => |sizeRTerm R pref rem x|) ∧
      l1Norm (sizeRTerm R pref rem) ≤
        (2 : ℝ) ^ R *
          (((mySublists rem).filter (fun S =>
              decide (IsDirectList ((S ++ pref).map Prod.fst) ∧ S.length + pref.length = R))).length : ℝ) := by
  induction rem generalizing pref with
  | nil =>
    refine ⟨by simp [sizeRTerm, summable_zero], ?_⟩
    have h0 : l1Norm (sizeRTerm (C := C) R pref []) = 0 := by simp [l1Norm, sizeRTerm]
    rw [h0]
    positivity
  | cons a rest ih =>
    obtain ⟨hs1, hb1⟩ := ih pref hpref hlen
    simp only [sizeRTerm]
    -- Count identity for `sublists_cons`:
    have hlen_sub : ((mySublists (a :: rest)).filter (fun S =>
        decide (IsDirectList ((S ++ pref).map Prod.fst) ∧ S.length + pref.length = R))).length =
      ((mySublists rest).filter (fun S =>
        decide (IsDirectList ((S ++ pref).map Prod.fst) ∧ S.length + pref.length = R))).length +
      ((mySublists rest).filter (fun S =>
        decide (IsDirectList (((a :: S) ++ pref).map Prod.fst) ∧ (a :: S).length + pref.length = R))).length := by
      rw [mySublists, List.filter_append, List.length_append, List.filter_map, List.length_map]
      rfl
    by_cases hdir : a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥
    · by_cases hlt : pref.length + 1 < R
      · have hpref' : IsDirectList ((a :: pref).map Prod.fst) := ⟨hpref, hdir⟩
        have hlen' : (a :: pref).length < R := by simpa using hlt
        obtain ⟨hs2, hb2⟩ := ih (a :: pref) hpref' hlen'
        have hadd_s := summable_abs_add hs1 hs2
        have hadd := l1Norm_add_le hs1 hs2
        refine ⟨by simpa [hdir, hlt] using hadd_s, ?_⟩
        have hEqCount : ((mySublists rest).filter (fun S =>
            decide (IsDirectList ((S ++ a :: pref).map Prod.fst) ∧ S.length + (a :: pref).length = R))).length =
          ((mySublists rest).filter (fun S =>
            decide (IsDirectList (((a :: S) ++ pref).map Prod.fst) ∧ (a :: S).length + pref.length = R))).length := by
          congr 1
          refine List.filter_congr fun S _ => ?_
          simp only [List.cons_append, List.length_cons, List.map_cons, List.map_append, decide_eq_decide]
          constructor
          · rintro ⟨hd, hl⟩; exact ⟨isDirectList_cons_append.mpr hd, by omega⟩
          · rintro ⟨hd, hl⟩; exact ⟨isDirectList_cons_append.mp hd, by omega⟩
        simp only [hdir, hlt, ↓reduceIte]
        calc l1Norm (fun x => sizeRTerm R pref rest x + sizeRTerm R (a :: pref) rest x)
            ≤ l1Norm (sizeRTerm R pref rest) + l1Norm (sizeRTerm R (a :: pref) rest) := hadd
          _ ≤ (2 : ℝ) ^ R * _ + (2 : ℝ) ^ R * _ := add_le_add hb1 hb2
          _ = (2 : ℝ) ^ R * _ := by rw [hlen_sub, ← hEqCount]; push_cast; ring
      · have heq : pref.length + 1 = R := by omega
        have hterm_s : Summable (fun x : I → ℕ =>
            |conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor)) x|) ∧
          l1Norm (conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor))) ≤ (2 : ℝ) ^ R := by
          have hd_s := l1Norm_convList_elemDiff (a :: pref)
          have hf_s : Summable (fun x : I → ℕ => |convList (rest.map elemFactor) x|) ∧
              l1Norm (convList (rest.map elemFactor)) = 1 := by
            rw [convList_elemFactor]
            exact ⟨summable_abs_delta _, l1Norm_delta _⟩
          have hconv := l1Norm_conv_le hd_s.1 hf_s.1
          refine ⟨hconv.1, ?_⟩
          calc l1Norm (conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor)))
              ≤ l1Norm (convList ((a :: pref).map elemDiff)) * l1Norm (convList (rest.map elemFactor)) := hconv.2
            _ ≤ (2 : ℝ) ^ (a :: pref).length * 1 := by rw [hf_s.2]; exact mul_le_mul_of_nonneg_right hd_s.2 (by positivity)
            _ = (2 : ℝ) ^ R := by simp [heq]
        have hadd_s := summable_abs_add hs1 hterm_s.1
        have hadd := l1Norm_add_le hs1 hterm_s.1
        refine ⟨by simpa [hdir, hlt, heq] using hadd_s, ?_⟩
        -- The empty sublist `[] ∈ mySublists rest` satisfies the second filter!
        have hpos_count : 1 ≤ ((mySublists rest).filter (fun S =>
            decide (IsDirectList (((a :: S) ++ pref).map Prod.fst) ∧ (a :: S).length + pref.length = R))).length := by
          have hmem : ([] : List I) ∈ (mySublists rest).filter (fun S =>
              decide (IsDirectList (((a :: S) ++ pref).map Prod.fst) ∧ (a :: S).length + pref.length = R)) := by
            rw [List.mem_filter]
            refine ⟨mem_mySublists.mpr (List.nil_sublist _), ?_⟩
            simp only [decide_eq_true_eq, List.nil_append, List.map_cons, List.length_cons,
              List.length_nil, zero_add]
            exact ⟨⟨hpref, hdir⟩, by omega⟩
          exact List.length_pos_of_mem hmem
        simp_rw [if_pos hdir, if_neg hlt, if_pos heq]
        have h1 : (1 : ℝ) ≤ (((mySublists rest).filter (fun S =>
          decide (IsDirectList (((a :: S) ++ pref).map Prod.fst) ∧ (a :: S).length + pref.length = R))).length : ℝ) := by
          exact_mod_cast hpos_count
        have hlen_r : (((mySublists (a :: rest)).filter (fun S =>
            decide (IsDirectList ((S ++ pref).map Prod.fst) ∧ S.length + pref.length = R))).length : ℝ) =
          (((mySublists rest).filter (fun S =>
            decide (IsDirectList ((S ++ pref).map Prod.fst) ∧ S.length + pref.length = R))).length : ℝ) +
          (((mySublists rest).filter (fun S =>
            decide (IsDirectList (((a :: S) ++ pref).map Prod.fst) ∧ (a :: S).length + pref.length = R))).length : ℝ) := by
          exact_mod_cast hlen_sub
        rw [hlen_r]
        nlinarith [hadd, hb1, hterm_s.2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]
    · simp only [hdir, ↓reduceIte, add_zero]
      refine ⟨hs1, le_trans hb1 ?_⟩
      rw [hlen_sub]; push_cast
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R]

/-- Recursive upper-bound weight for `l1Norm (failTerm R pref rem)`. -/
noncomputable def failWeight (R : ℕ) : List I → List I → ℝ
  | _, [] => 0
  | pref, a :: rest =>
      failWeight R pref rest +
        if a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥ then
          if pref.length + 1 < R then failWeight R (a :: pref) rest
          else 0
        else
          (2 : ℝ) ^ (pref.length + 1)

lemma l1Norm_failTerm_le (R : ℕ) (pref rem : List I) :
    Summable (fun x : I → ℕ => |failTerm R pref rem x|) ∧
      l1Norm (failTerm R pref rem) ≤ failWeight R pref rem := by
  induction rem generalizing pref with
  | nil =>
    refine ⟨by simp [failTerm, summable_zero], ?_⟩
    simp [l1Norm, failTerm, failWeight]
  | cons a rest ih =>
    obtain ⟨hs1, hb1⟩ := ih pref
    simp only [failTerm, failWeight]
    by_cases hdir : a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥
    · by_cases hlt : pref.length + 1 < R
      · obtain ⟨hs2, hb2⟩ := ih (a :: pref)
        have hadd_s := summable_abs_add hs1 hs2
        have hadd := l1Norm_add_le hs1 hs2
        simp only [hdir, hlt, ↓reduceIte]
        exact ⟨hadd_s, le_trans hadd (add_le_add hb1 hb2)⟩
      · simp only [hdir, hlt, ↓reduceIte, add_zero]
        exact ⟨hs1, hb1⟩
    · have hterm_s : Summable (fun x : I → ℕ =>
          |conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor)) x|) ∧
        l1Norm (conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor))) ≤
          (2 : ℝ) ^ (pref.length + 1) := by
        have hd_s := l1Norm_convList_elemDiff (a :: pref)
        have hf_s : Summable (fun x : I → ℕ => |convList (rest.map elemFactor) x|) ∧
            l1Norm (convList (rest.map elemFactor)) = 1 := by
          rw [convList_elemFactor]
          exact ⟨summable_abs_delta _, l1Norm_delta _⟩
        have hconv := l1Norm_conv_le hd_s.1 hf_s.1
        refine ⟨hconv.1, ?_⟩
        calc l1Norm (conv (convList ((a :: pref).map elemDiff)) (convList (rest.map elemFactor)))
            ≤ l1Norm (convList ((a :: pref).map elemDiff)) * l1Norm (convList (rest.map elemFactor)) := hconv.2
          _ ≤ (2 : ℝ) ^ (a :: pref).length * 1 := by
              rw [hf_s.2]; exact mul_le_mul_of_nonneg_right hd_s.2 (by positivity)
          _ = (2 : ℝ) ^ (pref.length + 1) := by simp
      have hadd_s := summable_abs_add hs1 hterm_s.1
      have hadd := l1Norm_add_le hs1 hterm_s.1
      simp only [hdir, ↓reduceIte]
      exact ⟨hadd_s, le_trans hadd (add_le_add hb1 hterm_s.2)⟩

/-- Bounding `failWeight R pref rem` by summing over all direct prefixes `S ++ pref` of size
`1 ≤ s < R` paired with all elements of `rem` outside `S ++ pref` that meet their span. -/
lemma failWeight_le_sum_sublists (R : ℕ) (pref rem : List I)
    (hpref : IsDirectList (pref.map Prod.fst)) (hlen : pref.length < R)
    (hdisj : ∀ a ∈ rem, a ∉ pref) (hnodup : rem.Nodup) :
    failWeight R pref rem ≤
      (((mySublists rem).filter (fun S =>
          decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
            1 ≤ S.length + pref.length ∧ S.length + pref.length < R))).map
        (fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
          ((rem.filter (fun b =>
              decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ))).sum := by
  induction rem generalizing pref with
  | nil =>
    simp [failWeight]
  | cons a rest ih =>
    obtain ⟨ha_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have ha_not_pref : a ∉ pref := hdisj a List.mem_cons_self
    have hdisj_rest : ∀ b ∈ rest, b ∉ pref := fun b hb => hdisj b (List.mem_cons_of_mem a hb)
    have hih1 := ih pref hpref hlen hdisj_rest hrest_nodup
    rw [failWeight, mySublists, List.filter_append, List.map_append, List.sum_append]
    -- First, compare the `mySublists rest` sum with `rem = rest` vs `rem = a :: rest`.
    -- Every sublist `S` of `rest` has `rest.filter ...` ≤ `(a :: rest).filter ...`, with strict `+ 1`
    -- at `S = []` when `a` fails directness with `pref`!
    by_cases hdir : a.1.1 ⊓ listSpan (pref.map Prod.fst) = ⊥
    · -- `a` is direct with `pref`.
      have hpart1 :
          (((mySublists rest).filter (fun S =>
              decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
                1 ≤ S.length + pref.length ∧ S.length + pref.length < R))).map
            (fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
              ((rest.filter (fun b =>
                  decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ))).sum ≤
          (((mySublists rest).filter (fun S =>
              decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
                1 ≤ S.length + pref.length ∧ S.length + pref.length < R))).map
            (fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
              (((a :: rest).filter (fun b =>
                  decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ))).sum := by
        refine list_map_sum_le_map_sum _ _ _ fun S _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast List.Sublist.length_le (List.Sublist.filter _ (List.sublist_cons_self a rest))
      by_cases hlt : pref.length + 1 < R
      · simp only [hdir, hlt, ↓reduceIte]
        have hpref' : IsDirectList ((a :: pref).map Prod.fst) := ⟨hpref, hdir⟩
        have hlen' : (a :: pref).length < R := by simpa using hlt
        have hdisj' : ∀ b ∈ rest, b ∉ a :: pref := fun b hb hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact ha_not_rest hb
          · exact hdisj_rest b hb hmem'
        have hih2 := ih (a :: pref) hpref' hlen' hdisj' hrest_nodup
        -- Compare the `(mySublists rest).map (a :: ·)` sum with `hih2`.
        have hpart2 :
            (((mySublists rest).filter (fun S =>
                decide (IsDirectList ((S ++ a :: pref).map Prod.fst) ∧
                  1 ≤ S.length + (a :: pref).length ∧ S.length + (a :: pref).length < R))).map
              (fun S => (2 : ℝ) ^ (S.length + (a :: pref).length + 1) *
                ((rest.filter (fun b =>
                    decide (b ∉ S ∧ b ∉ a :: pref ∧ b.1.1 ⊓ listSpan ((S ++ a :: pref).map Prod.fst) ≠ ⊥))).length : ℝ))).sum ≤
            ((((mySublists rest).map (List.cons a)).filter (fun S =>
                decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
                  1 ≤ S.length + pref.length ∧ S.length + pref.length < R))).map
              (fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
                (((a :: rest).filter (fun b =>
                    decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ))).sum := by
          rw [List.filter_map, List.map_map]
          have hfilt_eq :
              (mySublists rest).filter (fun S =>
                decide (IsDirectList ((S ++ a :: pref).map Prod.fst) ∧
                  1 ≤ S.length + (a :: pref).length ∧ S.length + (a :: pref).length < R)) =
              (mySublists rest).filter ((fun S =>
                decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
                  1 ≤ S.length + pref.length ∧ S.length + pref.length < R)) ∘ List.cons a) := by
            refine List.filter_congr fun S _ => ?_
            simp only [Function.comp_apply, List.cons_append, List.length_cons, List.map_cons,
              List.map_append, decide_eq_decide]
            constructor
            · rintro ⟨hd, h1, h2⟩; exact ⟨isDirectList_cons_append.mpr hd, by omega, by omega⟩
            · rintro ⟨hd, h1, h2⟩; exact ⟨isDirectList_cons_append.mp hd, by omega, by omega⟩
          rw [hfilt_eq]
          refine le_of_eq ?_
          congr 1
          refine List.map_congr_left fun S _ => ?_
          simp only [Function.comp_apply, List.cons_append, List.length_cons]
          have hlen_eq : S.length + (pref.length + 1) + 1 = S.length + 1 + pref.length + 1 := by omega
          rw [hlen_eq]
          congr 1
          -- `a` is in `a :: S`, so `a` is excluded from `(a :: rest).filter (fun b => b ∉ a :: S ∧ ...)`.
          have hsp : listSpan ((S ++ a :: pref).map Prod.fst) = listSpan ((a :: S ++ pref).map Prod.fst) :=
            listSpan_perm (List.Perm.map Prod.fst List.perm_middle)
          rw [List.filter_cons, if_neg (by simp)]
          congr 1
          refine congrArg List.length (List.filter_congr fun b _ => ?_)
          rw [hsp]
          simp only [List.mem_cons, not_or, decide_eq_decide]
          tauto
        linarith
      · simp only [hdir, hlt, ↓reduceIte, add_zero]
        have hnn : 0 ≤ ((((mySublists rest).map (List.cons a)).filter (fun S =>
            decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
              1 ≤ S.length + pref.length ∧ S.length + pref.length < R))).map
          (fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
            (((a :: rest).filter (fun b =>
                decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ))).sum :=
          List.sum_nonneg fun x hx => by
            obtain ⟨S, _, rfl⟩ := List.mem_map.mp hx
            positivity
        linarith
    · -- `a` fails directness with `pref`! In particular `1 ≤ pref.length` (since `listSpan [] = ⊥`).
      have hpref_pos : 1 ≤ pref.length := by
        cases pref with
        | nil => simp [listSpan] at hdir
        | cons _ _ => simp
      simp only [hdir, ↓reduceIte]
      -- The `mySublists rest` sum with `a :: rest` exceeds the one with `rest` by at least `2^(pref.length + 1)`
      -- coming from the empty sublist `S = []`!
      have hnil_mem : ([] : List I) ∈ (mySublists rest).filter (fun S =>
          decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
            1 ≤ S.length + pref.length ∧ S.length + pref.length < R)) := by
        rw [List.mem_filter]
        exact ⟨mem_mySublists.mpr (List.nil_sublist _), by simp [hpref, hpref_pos, hlen]⟩
      have hgain :
          (((mySublists rest).filter (fun S =>
              decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
                1 ≤ S.length + pref.length ∧ S.length + pref.length < R))).map
            (fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
              ((rest.filter (fun b =>
                  decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ))).sum +
          (2 : ℝ) ^ (pref.length + 1) ≤
          (((mySublists rest).filter (fun S =>
              decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
                1 ≤ S.length + pref.length ∧ S.length + pref.length < R))).map
            (fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
              (((a :: rest).filter (fun b =>
                  decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ))).sum := by
        -- Compare term-by-term: for every `S`, `RHS S - LHS S ≥ 0`, and at `S = []` it equals `2^(pref.length + 1)`!
        let L := (mySublists rest).filter (fun S =>
          decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
            1 ≤ S.length + pref.length ∧ S.length + pref.length < R))
        let f : List I → ℝ := fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
          ((rest.filter (fun b =>
              decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ)
        let g : List I → ℝ := fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
          (((a :: rest).filter (fun b =>
              decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ)
        have hfg : ∀ S, 0 ≤ g S - f S := fun S => by
          dsimp only [f, g]
          rw [← mul_sub]
          refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
          exact_mod_cast List.Sublist.length_le (List.Sublist.filter _ (List.sublist_cons_self a rest))
        have hnil_diff : g [] - f [] = (2 : ℝ) ^ (pref.length + 1) := by
          dsimp only [f, g]
          rw [List.filter_cons]
          have ha_true : decide (a ∉ ([] : List I) ∧ a ∉ pref ∧
              a.1.1 ⊓ listSpan (([] ++ pref).map Prod.fst) ≠ ⊥) = true := by
            simp [ha_not_pref, hdir]
          rw [if_pos ha_true, List.length_cons, List.length_nil, zero_add]
          push_cast
          ring
        have hsum_sub : (L.map g).sum - (L.map f).sum = (L.map (fun S => g S - f S)).sum := by
          suffices ∀ M : List (List I), (M.map g).sum - (M.map f).sum = (M.map (fun S => g S - f S)).sum from this L
          intro M
          induction M with
          | nil => simp
          | cons S M' ihM => simp only [List.map_cons, List.sum_cons]; linarith [ihM]
        have hsingle : (2 : ℝ) ^ (pref.length + 1) ≤ (L.map (fun S => g S - f S)).sum := by
          rw [← hnil_diff]
          have hmem_map : g [] - f [] ∈ L.map (fun S => g S - f S) := List.mem_map.mpr ⟨[], hnil_mem, rfl⟩
          have hnn_map : ∀ x ∈ L.map (fun S => g S - f S), 0 ≤ x := fun x hx => by
            obtain ⟨S, _, rfl⟩ := List.mem_map.mp hx; exact hfg S
          generalize (L.map (fun S => g S - f S)) = M at hmem_map hnn_map
          induction M with
          | nil => cases hmem_map
          | cons y M ihM =>
            simp only [List.sum_cons]
            rcases List.mem_cons.mp hmem_map with rfl | hm
            · linarith [List.sum_nonneg (fun z hz => hnn_map z (List.mem_cons_of_mem _ hz))]
            · linarith [hnn_map y List.mem_cons_self, ihM hm (fun z hz => hnn_map z (List.mem_cons_of_mem _ hz))]
        linarith
      have hnn : 0 ≤ ((((mySublists rest).map (List.cons a)).filter (fun S =>
          decide (IsDirectList ((S ++ pref).map Prod.fst) ∧
            1 ≤ S.length + pref.length ∧ S.length + pref.length < R))).map
        (fun S => (2 : ℝ) ^ (S.length + pref.length + 1) *
          (((a :: rest).filter (fun b =>
              decide (b ∉ S ∧ b ∉ pref ∧ b.1.1 ⊓ listSpan ((S ++ pref).map Prod.fst) ≠ ⊥))).length : ℝ))).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨S, _, rfl⟩ := List.mem_map.mp hx
          positivity
      linarith

end StoppedExpansion

section TupleConversions

open scoped Classical

variable {n m k : ℕ} {C : Finset (LinMap F n m)}

local notation "I" => PairIndex (k + 1) C

/-- Two sublists of a nodup list with the same membership are equal. -/
private lemma sublist_eq_of_nodup_of_mem_iff {α : Type*} {L A B : List α}
    (hL : L.Nodup) (hAL : A.Sublist L) (hBL : B.Sublist L)
    (hiff : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction hAL generalizing B with
  | slnil =>
    cases B with
    | nil => rfl
    | cons b bs => exact absurd ((hiff b).mpr List.mem_cons_self) (by simp)
  | cons a hAL ih =>
    obtain ⟨haL, hL'⟩ := List.nodup_cons.mp hL
    cases hBL with
    | cons _ hBL' => exact ih hL' hBL' hiff
    | cons_cons _ hBL' =>
      exact absurd (hAL.subset ((hiff a).mpr List.mem_cons_self)) haL
  | cons_cons a hAL ih =>
    obtain ⟨haL, hL'⟩ := List.nodup_cons.mp hL
    cases hBL with
    | cons _ hBL' =>
      exact absurd (hBL'.subset ((hiff a).mp List.mem_cons_self)) haL
    | cons_cons _ hBL' =>
      congr 1
      refine ih hL' hBL' fun x => ?_
      by_cases hx : x = a
      · subst hx
        exact ⟨fun h => absurd (hAL.subset h) haL, fun h => absurd (hBL'.subset h) haL⟩
      · have h1 := hiff x
        simp only [List.mem_cons, hx, false_or] at h1
        exact h1

/-- Rewrite `∑' x : { x // P x }, f x.1` as `∑' x, if P x then f x else 0`. -/
private lemma tsum_subtype_eq_ite {α : Type*} (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑' x : { x : α // P x }, f x.1) = ∑' x : α, if P x then f x else 0 := by
  rw [show (∑' x : { x : α // P x }, f x.1) = ∑' x : ({ x : α | P x } : Set α), f x.1 from rfl]
  rw [tsum_subtype ({ x : α | P x } : Set α) f]
  congr 1
  funext x
  simp [Set.indicator]

/-- Helper: `rate` in `lawY` matches `1 / Q^t`. -/
private lemma rate_eq_inv_pow {q m t : ℕ} :
    (1 : ℝ) / (((q : ℝ) ^ m) ^ t) = (((q : ℝ) ^ m)⁻¹) ^ t := by
  rw [one_div, inv_pow]

/-- Expanding `convPow (fun x => ∑ i : I, rate * elemDiff i x) j` as a sum over all ordered
`j`-tuples `f : Fin j → I`. -/
lemma convPow_sum_elemDiff (rate : ℝ) (j : ℕ) :
    convPow (fun x : I → ℕ => ∑ i : I, rate * elemDiff i x) j =
      fun x => ∑ f : Fin j → I, rate ^ j * convList ((List.ofFn f).map elemDiff) x := by
  induction j with
  | zero =>
    ext x
    simp [convPow, convList]
  | succ j ih =>
    ext x
    simp only [convPow]
    rw [ih, conv_sum_left]
    have h1 : ∀ i : I,
        conv (fun y => rate * elemDiff i y)
          (fun y => ∑ f : Fin j → I, rate ^ j * convList ((List.ofFn f).map elemDiff) y) x =
        ∑ f : Fin j → I, rate ^ (j + 1) * convList ((List.ofFn (Fin.cons i f)).map elemDiff) x := by
      intro i
      rw [conv_smul_left, conv_sum_right]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hof : List.ofFn (Fin.cons i f) = i :: List.ofFn f := by
        rw [List.ofFn_succ]; rfl
      rw [conv_smul_right, hof, List.map_cons, convList, pow_succ']
      ring
    simp_rw [h1]
    -- Reindex `∑ i : I, ∑ f : Fin j → I` into `∑ g : Fin (j + 1) → I` via `Fin.consEquiv`.
    let e : (I × (Fin j → I)) ≃ (Fin (j + 1) → I) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨a, f⟩ => by ext <;> simp
        right_inv := fun g => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

set_option maxHeartbeats 600000 in
/-- For any nodup list `rem : List I` and `j : ℕ`, each direct sublist `S` of `rem` of length `j`
corresponds to exactly `j!` ordered direct `j`-tuples `f : Fin j → I` with all entries in `rem`. -/
lemma sum_sublists_direct_eq_div_factorial {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (rem : List I) (hrem : rem.Nodup) (j : ℕ)
    (Ffun : List I → α) (hperm : ∀ {S₁ S₂ : List I}, S₁.Perm S₂ → Ffun S₁ = Ffun S₂) :
    (((mySublists rem).filter (fun S =>
        decide (IsDirectList (S.map Prod.fst) ∧ S.length = j))).map Ffun).sum =
      ((1 : ℝ) / (Nat.factorial j : ℝ)) •
        ∑ f : Fin j → I,
          if (∀ i : Fin j, f i ∈ rem) ∧ IsDirectFamily (fun i : Fin j => (f i).1)
          then Ffun (List.ofFn f)
          else 0 := by
  -- Every `S ∈ mySublists rem` with `S.length = j` and `IsDirectList (S.map Prod.fst)` is nodup,
  -- and any `f : Fin j → I` with `∀ i, f i ∈ rem` and `IsDirectFamily` is injective and has a
  -- unique sublist `S ∈ mySublists rem` with `(List.ofFn f).Perm S` (namely `rem.filter (· ∈ range f)`).
  have hS_nodup : ∀ S ∈ mySublists rem, S.Nodup := fun S hS =>
    hrem.sublist (mem_mySublists.mp hS)
  -- Define the map `toSub f := rem.filter (fun a => decide (∃ i : Fin j, f i = a))`.
  let toSub : (Fin j → I) → List I := fun f =>
    rem.filter (fun a => decide (∃ i : Fin j, f i = a))
  have htoSub_mem : ∀ f : Fin j → I,
      (∀ i : Fin j, f i ∈ rem) → IsDirectFamily (fun i : Fin j => (f i).1) →
      (List.ofFn f).Perm (toSub f) := by
    intro f hmem hdir
    have hinj_U : Function.Injective (fun i : Fin j => (f i).1) :=
      isDirectFamily_injective (Nat.succ_pos k) hdir
    have hinj : Function.Injective f := fun i₁ i₂ h => hinj_U (congrArg Prod.fst h)
    have hnodup_f : (List.ofFn f).Nodup := by
      rw [List.nodup_ofFn]
      exact hinj
    have hnodup_t : (toSub f).Nodup := hrem.filter _
    rw [List.perm_ext_iff_of_nodup hnodup_f hnodup_t]
    intro a
    simp only [toSub, List.mem_ofFn, Set.mem_range, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨hmem i, i, rfl⟩
    · rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩
  -- For any `S` in the filtered sublists, the fiber `{ f | ∀ i, f i ∈ rem ∧ IsDirectFamily ∧ toSub f = S }`
  -- is in bijection with `Equiv.Perm (Fin j)` (cardinality `j!`)!
  let GoodSub := (mySublists rem).filter (fun S =>
    decide (IsDirectList (S.map Prod.fst) ∧ S.length = j))
  have hGoodSub_nodup : GoodSub.Nodup := (mySublists_nodup hrem).filter _
  -- Rewrite the LHS as a Finset sum over `GoodSub.toFinset`.
  have hLHS : (GoodSub.map Ffun).sum = ∑ S ∈ GoodSub.toFinset, Ffun S := by
    exact (List.sum_toFinset Ffun hGoodSub_nodup).symm
  rw [hLHS]
  -- Partition the RHS Finset of good tuples `f` by `toSub f ∈ GoodSub.toFinset`.
  let GoodTup : Finset (Fin j → I) :=
    Finset.univ.filter (fun f => (∀ i : Fin j, f i ∈ rem) ∧ IsDirectFamily (fun i : Fin j => (f i).1))
  have hRHS_filt :
      ∑ f : Fin j → I,
        (if (∀ i : Fin j, f i ∈ rem) ∧ IsDirectFamily (fun i : Fin j => (f i).1)
         then Ffun (List.ofFn f) else 0) =
      ∑ f ∈ GoodTup, Ffun (List.ofFn f) := by
    rw [Finset.sum_filter]
  rw [hRHS_filt]
  have hmaps : ∀ f ∈ GoodTup, toSub f ∈ GoodSub.toFinset := by
    intro f hf
    obtain ⟨hmem, hdir⟩ := (Finset.mem_filter.mp hf).2
    have hp := htoSub_mem f hmem hdir
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨mem_mySublists.mpr (List.filter_sublist), ?_⟩
    simp only [decide_eq_true_eq]
    refine ⟨?_, by rw [← hp.length_eq, List.length_ofFn]⟩
    have h1 : IsDirectList ((List.ofFn f).map Prod.fst) := by
      rw [isDirectList_iff_isDirectFamily]
      have hlen : ((List.ofFn f).map Prod.fst).length = j := by simp
      let e : Fin ((List.ofFn f).map Prod.fst).length ≃ Fin j := finCongr hlen
      have hcomp : (fun i : Fin ((List.ofFn f).map Prod.fst).length =>
          (((List.ofFn f).map Prod.fst).get i)) = (fun i : Fin j => (f i).1) ∘ e := by
        funext i
        simp only [Function.comp_apply, List.get_eq_getElem, List.getElem_map,
          List.getElem_ofFn, e, finCongr_apply]
        rfl
      rw [hcomp]
      exact isDirectFamily_comp_equiv e _ hdir
    exact (isDirectList_perm (hp.map Prod.fst)).mp h1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ S ∈ GoodSub.toFinset,
      ∑ f ∈ GoodTup.filter (fun f => toSub f = S), Ffun (List.ofFn f) =
        (Nat.factorial j : ℝ) • Ffun S := by
    intro S hS
    rw [List.mem_toFinset, List.mem_filter] at hS
    obtain ⟨hSsub, hScond⟩ := hS
    simp only [decide_eq_true_eq] at hScond
    obtain ⟨hSdir, hSlen⟩ := hScond
    have hconst : ∀ f ∈ GoodTup.filter (fun f => toSub f = S), Ffun (List.ofFn f) = Ffun S := by
      intro f hf
      obtain ⟨hfG, hfEq⟩ := Finset.mem_filter.mp hf
      obtain ⟨hmem, hdir⟩ := (Finset.mem_filter.mp hfG).2
      have hp := htoSub_mem f hmem hdir
      rw [hfEq] at hp
      exact hperm hp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    -- Show `(GoodTup.filter (fun f => toSub f = S)).card = j!`.
    have hcard : (GoodTup.filter (fun f => toSub f = S)).card = Nat.factorial j := by
      -- Biject with `Equiv.Perm (Fin j)` via `σ ↦ fun i => S.get (finCongr hSlen.symm (σ i))`.
      let eS : Fin j ≃ Fin S.length := finCongr hSlen.symm
      let φ : Equiv.Perm (Fin j) → (Fin j → I) := fun σ i => S.get (eS (σ i))
      have hφ_mem : ∀ σ : Equiv.Perm (Fin j), φ σ ∈ GoodTup.filter (fun f => toSub f = S) := by
        intro σ
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro i
          exact (mem_mySublists.mp hSsub).subset (List.get_mem S (eS (σ i)))
        · have hSfam : IsDirectFamily (fun i : Fin S.length => (S.get i).1) := by
            have h1 := (isDirectList_iff_isDirectFamily (S.map Prod.fst)).mp hSdir
            have hlenM : (S.map Prod.fst).length = S.length := List.length_map _
            let eM : Fin S.length ≃ Fin (S.map Prod.fst).length := finCongr hlenM.symm
            have hcomp : (fun i : Fin S.length => (S.get i).1) =
                (fun i : Fin (S.map Prod.fst).length => (S.map Prod.fst).get i) ∘ eM := by
              funext i
              simp only [Function.comp_apply, List.get_eq_getElem, List.getElem_map,
                eM, finCongr_apply]
              rfl
            rw [hcomp]
            exact isDirectFamily_comp_equiv eM _ h1
          exact isDirectFamily_comp_equiv (σ.trans eS) (fun i : Fin S.length => (S.get i).1) hSfam
        · have hsub1 : (toSub (φ σ)).Sublist rem := List.filter_sublist
          have hsub2 : S.Sublist rem := mem_mySublists.mp hSsub
          have heq_set : ∀ a, a ∈ toSub (φ σ) ↔ a ∈ S := by
            intro a
            simp only [toSub, List.mem_filter, decide_eq_true_eq]
            constructor
            · rintro ⟨_, i, rfl⟩; exact List.get_mem S _
            · intro ha
              refine ⟨hsub2.subset ha, ?_⟩
              obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp ha
              refine ⟨σ.symm (eS.symm idx), ?_⟩
              simp [φ]
          exact sublist_eq_of_nodup_of_mem_iff hrem hsub1 hsub2 heq_set
      have hφ_inj : Function.Injective φ := by
        intro σ₁ σ₂ h
        have hSnd : S.Nodup := hS_nodup S (mem_mySublists.mpr (mem_mySublists.mp hSsub))
        ext i
        have hi : S.get (eS (σ₁ i)) = S.get (eS (σ₂ i)) := congrFun h i
        have hidx : eS (σ₁ i) = eS (σ₂ i) := (List.nodup_iff_injective_get.mp hSnd) hi
        exact congrArg Fin.val (eS.injective hidx)
      have hφ_surj : ∀ f ∈ GoodTup.filter (fun f => toSub f = S), ∃ σ : Equiv.Perm (Fin j), φ σ = f := by
        intro f hf
        obtain ⟨hfG, hfEq⟩ := Finset.mem_filter.mp hf
        obtain ⟨hmem, hdir⟩ := (Finset.mem_filter.mp hfG).2
        have hinj_f : Function.Injective f := fun i₁ i₂ h =>
          isDirectFamily_injective (Nat.succ_pos k) hdir (congrArg Prod.fst h)
        have hmem_S : ∀ i : Fin j, f i ∈ S := fun i => by
          rw [← hfEq]
          simp [toSub, hmem i]
        have hSnd : S.Nodup := hS_nodup S (mem_mySublists.mpr (mem_mySublists.mp hSsub))
        -- Define `g : Fin j → Fin j` by `S.get (eS (g i)) = f i`.
        have hex : ∀ i : Fin j, ∃ r : Fin j, S.get (eS r) = f i := fun i => by
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (hmem_S i)
          exact ⟨eS.symm idx, by simpa using hidx⟩
        choose g hg using hex
        have hginj : Function.Injective g := fun i₁ i₂ h => by
          apply hinj_f
          rw [← hg i₁, ← hg i₂, h]
        let σ : Equiv.Perm (Fin j) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
        refine ⟨σ, ?_⟩
        funext i
        exact hg i
      have hbij : (GoodTup.filter (fun f => toSub f = S)).card = Fintype.card (Equiv.Perm (Fin j)) := by
        symm
        refine Finset.card_bij (fun σ _ => φ σ) (fun σ _ => hφ_mem σ)
          (fun σ₁ _ σ₂ _ h => hφ_inj h) (fun f hf => ?_)
        obtain ⟨σ, rfl⟩ := hφ_surj f hf
        exact ⟨σ, Finset.mem_univ σ, rfl⟩
      rw [hbij, Fintype.card_perm, Fintype.card_fin]
    rw [hcard, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [Finset.sum_congr rfl hfiber, ← Finset.smul_sum, smul_smul]
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [one_div_mul_cancel hfac, one_smul]

/-- Fraction of ordered `j`-tuples of `t`-subspaces failing `IsDirectFamily` is at most
`2 * j * q^{-n/2}` when `j < R = ⌊n / (2t)⌋` (in fact `j * t ≤ n / 2`). -/
lemma card_nonDirect_tuples_le {n t j : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hjt : j * t ≤ n / 2) :
    let q : ℕ := Fintype.card F
    let N : ℕ := Fintype.card (Grassmannian F n t)
    ((Finset.univ.filter (fun U : Fin j → Grassmannian F n t => ¬ IsDirectFamily U)).card : ℝ) ≤
      2 * (j : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ) ^ j := by
  intro q N
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast card_grassmannian_pos (F := F) htn
  -- Every non-direct `U : Fin j → Grassmannian F n t` has some index `r : Fin j` (`1 ≤ r.1`)
  -- where `(U r).1` meets `⨆ i < r, (U i).1` nontrivially!
  have hex_fail : ∀ U : Fin j → Grassmannian F n t, ¬ IsDirectFamily U →
      ∃ r : Fin j, (U r).1 ⊓ (⨆ (i : Fin j) (_ : i.1 < r.1), (U i).1) ≠ ⊥ := by
    intro U hU
    by_contra hall
    push Not at hall
    apply hU
    -- Show `IsDirectList ((List.ofFn U).reverse)` by induction on `r ≤ j`, then permute!
    have hind : ∀ r (hr : r ≤ j),
        IsDirectList ((List.ofFn (fun i : Fin r => U ⟨i.1, lt_of_lt_of_le i.2 hr⟩)).reverse) := by
      intro r
      induction r with
      | zero => intro _; simp [IsDirectList]
      | succ r ihr =>
        intro hr
        have hrev : (List.ofFn (fun i : Fin (r + 1) => U ⟨i.1, lt_of_lt_of_le i.2 hr⟩)).reverse =
            U ⟨r, hr⟩ :: (List.ofFn (fun i : Fin r => U ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩)).reverse := by
          rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
          rfl
        rw [hrev]
        refine ⟨ihr (Nat.le_of_succ_le hr), ?_⟩
        have hsp_le : listSpan ((List.ofFn (fun i : Fin r => U ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩)).reverse) ≤
            ⨆ (i : Fin j) (_ : i.1 < r), (U i).1 := by
          rw [listSpan_perm (List.reverse_perm _), listSpan_eq_iSup]
          refine iSup_le fun idx => ?_
          have hidx : idx.1 < r := by simpa using idx.2
          have hget : (List.ofFn (fun i : Fin r => U ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩)).get idx =
              U ⟨idx.1, lt_of_lt_of_le hidx (Nat.le_of_succ_le hr)⟩ := by simp
          rw [hget]
          exact le_iSup₂ (f := fun (i : Fin j) (_ : i.1 < r) => (U i).1)
            ⟨idx.1, lt_of_lt_of_le hidx (Nat.le_of_succ_le hr)⟩ hidx
        exact le_antisymm
          (le_trans (inf_le_inf_left (U ⟨r, hr⟩).1 hsp_le) (le_of_eq (hall ⟨r, hr⟩)))
          bot_le
    have hdl : IsDirectList (List.ofFn U) :=
      (isDirectList_perm (List.reverse_perm _)).mp (hind j le_rfl)
    have hfam := (isDirectList_iff_isDirectFamily (List.ofFn U)).mp hdl
    let e : Fin j ≃ Fin (List.ofFn U).length := finCongr (List.length_ofFn).symm
    have hcomp : U = (fun i : Fin (List.ofFn U).length => (List.ofFn U).get i) ∘ e := by
      funext i; simp [e]
    rw [hcomp]
    exact isDirectFamily_comp_equiv e _ hfam
  -- Union bound over `r : Fin j`:
  have hsub : Finset.univ.filter (fun U : Fin j → Grassmannian F n t => ¬ IsDirectFamily U) ⊆
      Finset.univ.biUnion (fun r : Fin j =>
        Finset.univ.filter (fun U : Fin j → Grassmannian F n t =>
          (U r).1 ⊓ (⨆ (i : Fin j) (_ : i.1 < r.1), (U i).1) ≠ ⊥)) := by
    intro U hU
    rw [Finset.mem_biUnion]
    obtain ⟨r, hr⟩ := hex_fail U (Finset.mem_filter.mp hU).2
    exact ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hr⟩⟩
  have hcard_le :
      ((Finset.univ.filter (fun U : Fin j → Grassmannian F n t => ¬ IsDirectFamily U)).card : ℝ) ≤
      ∑ r : Fin j,
        ((Finset.univ.filter (fun U : Fin j → Grassmannian F n t =>
          (U r).1 ⊓ (⨆ (i : Fin j) (_ : i.1 < r.1), (U i).1) ≠ ⊥)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  -- Bound each `r`-fiber by `2 * q^{-n/2} * N^j`!
  have hterm_r : ∀ r : Fin j,
      ((Finset.univ.filter (fun U : Fin j → Grassmannian F n t =>
        (U r).1 ⊓ (⨆ (i : Fin j) (_ : i.1 < r.1), (U i).1) ≠ ⊥)).card : ℝ) ≤
      2 * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ) ^ j := by
    intro r
    -- Split `U` into `(U_rest, U r)` where `U_rest : { i : Fin j // i ≠ r } → Grassmannian F n t`.
    let eSplit : (Fin j → Grassmannian F n t) ≃
        (({ i : Fin j // i ≠ r } → Grassmannian F n t) × Grassmannian F n t) :=
      { toFun := fun U => (fun i => U i.1, U r)
        invFun := fun p i => if h : i = r then p.2 else p.1 ⟨i, h⟩
        left_inv := fun U => by funext i; by_cases h : i = r <;> simp [h]
        right_inv := fun ⟨f, W⟩ => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
    have hcard_split :
        (Finset.univ.filter (fun U : Fin j → Grassmannian F n t =>
          (U r).1 ⊓ (⨆ (i : Fin j) (_ : i.1 < r.1), (U i).1) ≠ ⊥)).card =
        ∑ f : { i : Fin j // i ≠ r } → Grassmannian F n t,
          (Finset.univ.filter (fun W : Grassmannian F n t =>
            W.1 ⊓ (⨆ (i : { i : Fin j // i ≠ r }) (_ : i.1.1 < r.1), (f i).1) ≠ ⊥)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun U _ => ⟨fun i => U i.1, U r⟩) ?_ ?_ ?_
      · intro U hU
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have h1 := (Finset.mem_filter.mp hU).2
        have hsp : (⨆ (i : { i : Fin j // i ≠ r }) (_ : i.1.1 < r.1), (U i.1).1) =
            ⨆ (i : Fin j) (_ : i.1 < r.1), (U i).1 := by
          apply le_antisymm
          · exact iSup₂_le fun i hi => le_iSup₂ (f := fun (i : Fin j) (_ : i.1 < r.1) => (U i).1) i.1 hi
          · refine iSup₂_le fun i hi => ?_
            have hne : i ≠ r := fun h => by subst h; exact lt_irrefl _ hi
            exact le_iSup₂ (f := fun (i : { i : Fin j // i ≠ r }) (_ : i.1.1 < r.1) => (U i.1).1) ⟨i, hne⟩ hi
        rwa [hsp]
      · intro U₁ _ U₂ _ h
        apply eSplit.injective
        refine Prod.ext ?_ ?_
        · exact congrArg Sigma.fst h
        · have h2 : U₁ r = U₂ r := by simpa using congrArg Sigma.snd h
          exact h2
      · intro ⟨f, W⟩ hmem
        rw [Finset.mem_sigma, Finset.mem_filter] at hmem
        let U := eSplit.symm (f, W)
        refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hUr : U r = W := by simp [U, eSplit]
          have hsp : (⨆ (i : Fin j) (_ : i.1 < r.1), (U i).1) =
              ⨆ (i : { i : Fin j // i ≠ r }) (_ : i.1.1 < r.1), (f i).1 := by
            apply le_antisymm
            · refine iSup₂_le fun i hi => ?_
              have hne : i ≠ r := fun h => by subst h; exact lt_irrefl _ hi
              have hUi : U i = f ⟨i, hne⟩ := by simp [U, eSplit, hne]
              rw [hUi]
              exact le_iSup₂ (f := fun (i : { i : Fin j // i ≠ r }) (_ : i.1.1 < r.1) => (f i).1) ⟨i, hne⟩ hi
            · refine iSup₂_le fun i hi => ?_
              have hUi : U i.1 = f i := by simp [U, eSplit, i.2]
              rw [← hUi]
              exact le_iSup₂ (f := fun (i : Fin j) (_ : i.1 < r.1) => (U i).1) i.1 hi
          rw [hUr, hsp]
          exact hmem.2.2
        · apply Sigma.ext
          · funext i; simp [U, eSplit, i.2]
          · exact heq_of_eq (by simp [U, eSplit])
    rw [hcard_split, Nat.cast_sum]
    have hinner : ∀ f : { i : Fin j // i ≠ r } → Grassmannian F n t,
        ((Finset.univ.filter (fun W : Grassmannian F n t =>
          W.1 ⊓ (⨆ (i : { i : Fin j // i ≠ r }) (_ : i.1.1 < r.1), (f i).1) ≠ ⊥)).card : ℝ) ≤
        2 * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ) := by
      intro f
      let S : Submodule F (Fin n → F) :=
        ⨆ (i : { i : Fin j // i ≠ r }) (_ : i.1.1 < r.1), (f i).1
      have hS_dim : Module.finrank F S ≤ r.1 * t := by
        have hle_sup : S ≤ (Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1)).sup
            (fun i => (f i).1) := by
          refine iSup₂_le fun i hi => ?_
          exact Finset.le_sup (f := fun i => (f i).1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have h1 : Module.finrank F S ≤
            Module.finrank F (((Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1)).sup
              (fun i => (f i).1)) : Submodule F (Fin n → F)) := Submodule.finrank_mono hle_sup
        have h2 : Module.finrank F (((Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1)).sup
              (fun i => (f i).1)) : Submodule F (Fin n → F)) ≤
            ∑ i ∈ Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1),
              Module.finrank F (f i).1 := by
          clear h1 hle_sup S
          induction (Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1)) using Finset.induction_on with
          | empty => simp [finrank_bot]
          | @insert a s ha ihs =>
            rw [Finset.sup_insert, Finset.sum_insert ha]
            have hadd := Submodule.finrank_sup_add_finrank_inf_eq (f a).1 (s.sup (fun i => (f i).1))
            omega
        have hcard_lt : (Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1)).card ≤ r.1 := by
          have hinj : Function.Injective (fun i : { i : Fin j // i ≠ r } => i.1.1) :=
            fun _ _ h => Subtype.ext (Fin.ext h)
          calc (Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1)).card
              = ((Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1)).image
                  (fun i => i.1.1)).card := (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (Finset.range r.1).card := Finset.card_le_card fun x hx => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            _ = r.1 := Finset.card_range _
        have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1),
            Module.finrank F (f i).1 =
            (Finset.univ.filter (fun i : { i : Fin j // i ≠ r } => i.1.1 < r.1)).card * t := by
          rw [Finset.sum_congr rfl (fun i _ => (f i).2), Finset.sum_const, smul_eq_mul]
        exact le_trans h1 (le_trans h2 (by rw [hsum_eq]; exact Nat.mul_le_mul_right t hcard_lt))
      have hmeet := prob_meet_subspace_le (F := F) (n := n) (t := t) (a := Module.finrank F S) (le_trans ht htn) htn S rfl
      -- `hmeet` says `card / N ≤ 2 * q^(finrank S + t - n)`.
      have hdiv : ((Finset.univ.filter (fun W : Grassmannian F n t => W.1 ⊓ S ≠ ⊥)).card : ℝ) ≤
          2 * (q : ℝ) ^ ((Module.finrank F S : ℝ) + (t : ℝ) - (n : ℝ)) * (N : ℝ) := by
        have h1 := (div_le_iff₀ hN_pos).mp (le_trans hmeet.1 hmeet.2)
        have hz : (q : ℝ) ^ ((Module.finrank F S : ℤ) + (t : ℤ) - (n : ℤ)) =
            (q : ℝ) ^ ((Module.finrank F S : ℝ) + (t : ℝ) - (n : ℝ)) := by
          rw [← Real.rpow_intCast]; push_cast; rfl
        rw [← hz]
        exact h1
      refine le_trans hdiv ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hN_pos)
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) ?_
      have hr1 : (r.1 + 1) * t ≤ j * t := Nat.mul_le_mul_right t r.2
      have hle_half : (Module.finrank F S + t : ℕ) * 2 ≤ n := by
        have h1 : Module.finrank F S + t ≤ (r.1 + 1) * t := by nlinarith
        have h2 : (r.1 + 1) * t ≤ n / 2 := le_trans hr1 hjt
        omega
      have hle_real : ((Module.finrank F S : ℝ) + (t : ℝ)) * 2 ≤ (n : ℝ) := by
        exact_mod_cast hle_half
      linarith
    calc ∑ f : { i : Fin j // i ≠ r } → Grassmannian F n t,
          ((Finset.univ.filter (fun W : Grassmannian F n t =>
            W.1 ⊓ (⨆ (i : { i : Fin j // i ≠ r }) (_ : i.1.1 < r.1), (f i).1) ≠ ⊥)).card : ℝ)
        ≤ ∑ _f : { i : Fin j // i ≠ r } → Grassmannian F n t,
            2 * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ) := Finset.sum_le_sum fun f _ => hinner f
      _ = (Fintype.card ({ i : Fin j // i ≠ r } → Grassmannian F n t) : ℝ) *
            (2 * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ) ^ j := by
          have hcard_fn : Fintype.card ({ i : Fin j // i ≠ r } → Grassmannian F n t) = N ^ (j - 1) := by
            have hsub_c : Fintype.card { i : Fin j // i ≠ r } = j - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            rw [Fintype.card_fun, hsub_c]
          rw [hcard_fn, Nat.cast_pow]
          have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Fin.pos r).ne'
          have hpow : (N : ℝ) ^ (j - 1) * (N : ℝ) = (N : ℝ) ^ j := by
            rw [← pow_succ, Nat.sub_add_cancel hj1]
          calc (N : ℝ) ^ (j - 1) * (2 * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ))
              = 2 * (q : ℝ) ^ (-(n : ℝ) / 2) * ((N : ℝ) ^ (j - 1) * (N : ℝ)) := by ring
            _ = 2 * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ) ^ j := by rw [hpow]
  calc ((Finset.univ.filter (fun U : Fin j → Grassmannian F n t => ¬ IsDirectFamily U)).card : ℝ)
      ≤ ∑ r : Fin j, 2 * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ) ^ j :=
        le_trans hcard_le (Finset.sum_le_sum fun r _ => hterm_r r)
    _ = 2 * (j : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * (N : ℝ) ^ j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end TupleConversions

section Theorem1

open scoped Classical

/-- Helper: `|PairIndex (k + 1) C| / Q^{k + 1} = lambdaParam F n m (k + 1)`. -/
lemma card_pairIndex_div_Q_pow {n m k : ℕ} {C : Finset (LinMap F n m)} (hC : IsMRDCode k C) :
    (Fintype.card (PairIndex (k + 1) C) : ℝ) / (((Fintype.card F : ℝ) ^ m) ^ (k + 1)) =
      lambdaParam F n m (k + 1) := by
  unfold PairIndex lambdaParam
  rw [Fintype.card_prod, Fintype.card_coe, hC.1]
  push_cast
  have hQ_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ m := by
    have hq : 0 < Fintype.card F := Fintype.card_pos
    positivity
  rw [pow_succ]
  field_simp [ne_of_gt hQ_pos]

/-- Helper: `lawY C 0 = Real.exp (-lambdaParam F n m (k + 1))`. -/
lemma lawY_zero_eq_exp_neg_lambda {n m k : ℕ} {C : Finset (LinMap F n m)} (hC : IsMRDCode k C) :
    lawY (t := k + 1) C 0 = Real.exp (-lambdaParam F n m (k + 1)) := by
  unfold lawY
  rw [← rate_eq_inv_pow]
  unfold poissonProb
  simp only [Pi.zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    Finset.prod_const, Finset.card_univ]
  rw [← Real.exp_nat_mul]
  congr 1
  have h := card_pairIndex_div_Q_pow hC
  rw [one_div, mul_neg, ← div_eq_mul_inv, h]

/-- Helper: `lawX (k + 1) C 0 = deepHoleFrac k C (mrd_nonempty hC)`. -/
lemma lawX_zero_eq_deepHoleFrac {n m k : ℕ} {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (hk : k < n) :
    lawX (t := k + 1) C 0 = deepHoleFrac k C (mrd_nonempty hC) := by
  unfold lawX deepHoleFrac
  congr 1
  congr 1
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (dist_eq_iff_agreementProcess_eq_zero hC hk A).symm

/-- Tail bound for the exponential series: if `0 ≤ a ≤ R / 4`, then
`∑'_{m : ℕ} a^(R + m) / (R + m)! ≤ (4 / 3) * (a^R / R!)`. -/
lemma exp_tail_le_four_thirds {a : ℝ} {R : ℕ} (ha0 : 0 ≤ a) (haR : a ≤ (R : ℝ) / 4) (hR : 1 ≤ R) :
    ∑' m : ℕ, a ^ (R + m) / (Nat.factorial (R + m) : ℝ) ≤
      (4 / 3 : ℝ) * (a ^ R / (Nat.factorial R : ℝ)) := by
  have hterm : ∀ m : ℕ, a ^ (R + m) / (Nat.factorial (R + m) : ℝ) ≤
      (a ^ R / (Nat.factorial R : ℝ)) * (1 / 4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hfac : Nat.factorial (R + (m + 1)) = (R + m + 1) * Nat.factorial (R + m) := by
        rw [← Nat.add_assoc, Nat.factorial_succ]
      rw [hfac, Nat.cast_mul, ← Nat.add_assoc, pow_succ, pow_succ]
      have hpos : (0 : ℝ) < (R + m + 1 : ℕ) := by exact_mod_cast (by omega : 0 < R + m + 1)
      have hfrac : a / ((R + m + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
        have hle : (R : ℝ) ≤ ((R + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : R ≤ R + m + 1)
        linarith
      calc a ^ (R + m) * a / (((R + m + 1 : ℕ) : ℝ) * (Nat.factorial (R + m) : ℝ))
          = (a ^ (R + m) / (Nat.factorial (R + m) : ℝ)) * (a / ((R + m + 1 : ℕ) : ℝ)) := by ring
        _ ≤ ((a ^ R / (Nat.factorial R : ℝ)) * (1 / 4 : ℝ) ^ m) * (1 / 4) :=
            mul_le_mul ihm hfrac (by positivity) (by positivity)
        _ = (a ^ R / (Nat.factorial R : ℝ)) * ((1 / 4 : ℝ) ^ m * (1 / 4)) := by ring
  have hgeom : HasSum (fun m : ℕ => (a ^ R / (Nat.factorial R : ℝ)) * (1 / 4 : ℝ) ^ m)
      ((a ^ R / (Nat.factorial R : ℝ)) * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumL : Summable (fun m : ℕ => a ^ (R + m) / (Nat.factorial (R + m) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm hgeom.summable
  have hle := Summable.tsum_le_tsum hterm hsumL hgeom.summable
  rw [hgeom.tsum_eq] at hle
  linarith

set_option maxHeartbeats 400000 in
private lemma l1Norm_expTail_le {I : Type*} [Fintype I] [DecidableEq I]
    (Z : (I → ℕ) → ℝ) (lam : ℝ) (R : ℕ)
    (hZ_s : Summable (fun x : I → ℕ => |Z x|))
    (hZ_l1 : l1Norm Z ≤ 2 * lam)
    (hlam_nn : 0 ≤ lam) (hlam_R : 2 * lam ≤ (R : ℝ) / 4) (hR_pos : 1 ≤ R) :
    let E4 : (I → ℕ) → ℝ := fun x => ∑' m : ℕ, (1 / (Nat.factorial (R + m) : ℝ)) * convPow Z (R + m) x
    Summable (fun x => |E4 x|) ∧
      l1Norm E4 ≤ (4 / 3 : ℝ) * ((2 * lam) ^ R / (Nat.factorial R : ℝ)) := by
  intro E4
  have hpow_l1 : ∀ j : ℕ, Summable (fun x : I → ℕ => |convPow Z j x|) ∧
      l1Norm (convPow Z j) ≤ (2 * lam) ^ j := fun j => by
    obtain ⟨hs, hb⟩ := summable_abs_convPow hZ_s j
    exact ⟨hs, le_trans hb (pow_le_pow_left₀ (l1Norm_nonneg Z) hZ_l1 j)⟩
  let fmaj : ℕ × (I → ℕ) → ℝ := fun p =>
    |(1 / (Nat.factorial (R + p.1) : ℝ)) * convPow Z (R + p.1) p.2|
  have hmaj : Summable fmaj := by
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨?_, ?_⟩
    · intro m
      exact summable_abs_smul (f := convPow Z (R + m)) (1 / (Nat.factorial (R + m) : ℝ)) (hpow_l1 (R + m)).1
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun m => ?_)
        ((Real.summable_pow_div_factorial (2 * lam)).comp_injective (add_right_injective R))
      have h1 : ∑' x : I → ℕ, fmaj (m, x) =
          (1 / (Nat.factorial (R + m) : ℝ)) * l1Norm (convPow Z (R + m)) := by
        simpa [fmaj, l1Norm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.factorial (R + m) : ℝ))] using
          l1Norm_smul (1 / (Nat.factorial (R + m) : ℝ)) (convPow Z (R + m))
      rw [h1, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hpow_l1 (R + m)).2 (by positivity)
  have hE4_le_pt : ∀ x : I → ℕ, |E4 x| ≤ ∑' m : ℕ, fmaj (m, x) := fun x => by
    have hx_s : Summable (fun m : ℕ => ‖(1 / (Nat.factorial (R + m) : ℝ)) * convPow Z (R + m) x‖) := by
      have h : Summable (fmaj ∘ fun m : ℕ => (m, x)) :=
        hmaj.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
      simpa only [Function.comp_def, fmaj, Real.norm_eq_abs] using h
    simpa only [fmaj, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hx_s
  have hswap : Summable (fun x : I → ℕ => ∑' m : ℕ, fmaj (m, x)) ∧
      (∑' x : I → ℕ, ∑' m : ℕ, fmaj (m, x)) = ∑' m : ℕ, ∑' x : I → ℕ, fmaj (m, x) := by
    have hmaj_symm : Summable (fun p : (I → ℕ) × ℕ => fmaj (p.2, p.1)) :=
      hmaj.comp_injective (Equiv.prodComm (I → ℕ) ℕ).injective
    have h1 : HasSum (fun x : I → ℕ => ∑' m : ℕ, fmaj (m, x))
        (∑' p : (I → ℕ) × ℕ, fmaj (p.2, p.1)) :=
      hmaj_symm.hasSum.prod_fiberwise (fun x => (hmaj_symm.prod_factor x).hasSum)
    have h2 : HasSum (fun m : ℕ => ∑' x : I → ℕ, fmaj (m, x)) (∑' p : ℕ × (I → ℕ), fmaj p) :=
      hmaj.hasSum.prod_fiberwise (fun m => (hmaj.prod_factor m).hasSum)
    have hcomm : (∑' p : (I → ℕ) × ℕ, fmaj (p.2, p.1)) = ∑' p : ℕ × (I → ℕ), fmaj p :=
      Equiv.tsum_eq (Equiv.prodComm (I → ℕ) ℕ) fmaj
    exact ⟨h1.summable, h1.tsum_eq.trans (hcomm.trans h2.tsum_eq.symm)⟩
  have hE4_s : Summable (fun x : I → ℕ => |E4 x|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hE4_le_pt hswap.1
  refine ⟨hE4_s, ?_⟩
  calc l1Norm E4
      ≤ ∑' x : I → ℕ, ∑' m : ℕ, fmaj (m, x) :=
        Summable.tsum_le_tsum hE4_le_pt hE4_s hswap.1
    _ = ∑' m : ℕ, (1 / (Nat.factorial (R + m) : ℝ)) * l1Norm (convPow Z (R + m)) := by
        rw [hswap.2]
        congr 1; funext m
        simpa [fmaj, l1Norm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.factorial (R + m) : ℝ))] using
          l1Norm_smul (1 / (Nat.factorial (R + m) : ℝ)) (convPow Z (R + m))
    _ ≤ ∑' m : ℕ, (2 * lam) ^ (R + m) / (Nat.factorial (R + m) : ℝ) := by
        refine Summable.tsum_le_tsum (fun m => ?_) ?_
          ((Real.summable_pow_div_factorial (2 * lam)).comp_injective (add_right_injective R))
        · rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hpow_l1 (R + m)).2 (by positivity)
        · refine Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (l1Norm_nonneg _)) (fun m => ?_)
            ((Real.summable_pow_div_factorial (2 * lam)).comp_injective (add_right_injective R))
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hpow_l1 (R + m)).2 (by positivity)
    _ ≤ (4 / 3 : ℝ) * ((2 * lam) ^ R / (Nat.factorial R : ℝ)) :=
        exp_tail_le_four_thirds (by positivity) hlam_R hR_pos

set_option maxHeartbeats 1200000 in
/-- **Theorem 1** (`thm:law`): Let `R = ⌊n / (2t)⌋`. If `R ≥ 12` and `λ ≤ R / 8`, then every
MRD code `C` satisfies:
1. `d_TV(X, Y) ≤ e^{-λ} η_R` (in fact `2 e^λ d_TV(X, Y) ≤ η_R`),
2. `η_R < 1`,
3. `ρ(C) = n - k`, and
4. `|e^λ p_C - 1| ≤ η_R`. -/
theorem theorem1_agreement_law {n m k : ℕ} {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (hk1 : 1 ≤ k) (hk : k < n)
    (hR : 12 ≤ n / (2 * (k + 1)))
    (hlam : lambdaParam F n m (k + 1) ≤ (n / (2 * (k + 1)) : ℕ) / 8) :
    let t := k + 1
    let R := n / (2 * t)
    let lam := lambdaParam F n m t
    tvDist (lawX (t := t) C) (lawY (t := t) C) ≤ Real.exp (-lam) * etaR R ∧
    etaR R < 1 ∧
    coveringRadius C (mrd_nonempty hC) = n - k ∧
    |Real.exp lam * deepHoleFrac k C (mrd_nonempty hC) - 1| ≤ etaR R := by
  intro t R lam
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hQ_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hQt_pos : (0 : ℝ) < ((q : ℝ) ^ m) ^ t := by positivity
  have htn : t ≤ n := hk
  have ht2 : 2 ≤ t := by dsimp only [t]; omega
  have hR_pos : 1 ≤ R := by dsimp only [R, t]; omega
  have hRt_half : R * t ≤ n / 2 := by
    have h1 : 2 * t * R ≤ n := Nat.mul_div_le n (2 * t)
    have h2 : 2 * (R * t) ≤ n := by linarith
    omega
  have hn_ge_4R : 4 * R ≤ n := by
    have h1 : 2 * t * R ≤ n := Nat.mul_div_le n (2 * t)
    nlinarith
  have hlam_nonneg : 0 ≤ lam := by
    unfold lam lambdaParam; positivity
  let I := PairIndex t C
  let rate : ℝ := 1 / (((q : ℝ) ^ m) ^ t)
  have hrate_nonneg : 0 ≤ rate := by positivity
  have hI_rate : (Fintype.card I : ℝ) * rate = lam := by
    dsimp only [I, rate, lam]
    rw [mul_one_div]
    exact card_pairIndex_div_Q_pow hC
  let Z : (I → ℕ) → ℝ := fun x => ∑ i : I, rate * elemDiff i x
  -- Fix an ordering `L` of `I`.
  let L : List I := (Finset.univ : Finset I).toList
  have hL_nodup : L.Nodup := Finset.nodup_toList _
  have hL_mem : ∀ i : I, i ∈ L := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  -- For each `A`, let `matchList A := L.filter (fun p => agreementProcess C A p = 1)`.
  let matchList : LinMap F n m → List I := fun A =>
    L.filter (fun p => decide (agreementProcess C A p = 1))
  have hmatchList_nodup : ∀ A, (matchList A).Nodup := fun A => hL_nodup.filter _
  have hmatchList_mem : ∀ A p, p ∈ matchList A ↔ agreementProcess C A p = 1 := fun A p => by
    simp [matchList, hL_mem p]
  have hdelta_eq : ∀ A : LinMap F n m,
      delta (agreementProcess C A) = convList ((matchList A).map elemFactor) := by
    intro A
    rw [convList_elemFactor]
    congr 1
    funext p
    have hsum_pt : ∀ (l : List I), (l.map singleCfg).sum p = l.count p := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons]
        by_cases h : a = p
        · subst h; simp [singleCfg]; omega
        · have h' : (a == p) = false := beq_false_of_ne h
          simp [singleCfg, Pi.single_eq_of_ne (Ne.symm h), h', Ne.symm h]
    rw [hsum_pt (matchList A)]
    by_cases hp : agreementProcess C A p = 1
    · rw [hp, List.Nodup.count (hmatchList_nodup A), if_pos ((hmatchList_mem A p).mpr hp)]
    · have h0 : agreementProcess C A p = 0 := by
        dsimp only [agreementProcess] at hp ⊢
        by_cases h : A.domRestrict p.1.1 = p.2.1.domRestrict p.1.1
        · exfalso; apply hp; simp [h]
        · simp [h]
      rw [h0, List.Nodup.count (hmatchList_nodup A), if_neg (mt (hmatchList_mem A p).mp hp)]
  -- Step 1: Express `lawX (t := t) C x` as `(1 / |Hom|) * ∑ A, delta (agreementProcess C A) x`.
  have hlawX_eq : ∀ x : I → ℕ,
      lawX (t := t) C x = (1 / (Fintype.card (LinMap F n m) : ℝ)) *
        ∑ A : LinMap F n m, delta (agreementProcess C A) x := by
    intro x
    unfold lawX
    rw [one_div, inv_mul_eq_div, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : agreementProcess C A = x
    · simp [delta, h]
    · simp [delta, h, Ne.symm h]
  -- Step 2: Apply `stopped_expansion_eq` to every `A`!
  have hexp_A : ∀ (A : LinMap F n m) (x : I → ℕ),
      delta (agreementProcess C A) x =
        unstopped R [] (matchList A) x +
        sizeRTerm R [] (matchList A) x +
        failTerm R [] (matchList A) x := by
    intro A x
    rw [hdelta_eq A]
    have h1 := congrFun (stopped_expansion_eq R [] (matchList A) (Nat.lt_of_lt_of_le Nat.zero_lt_one hR_pos)) x
    simpa [convList, conv_delta_zero_left] using h1
  -- Step 3: Compute the expectation of `unstopped R [] (matchList A) x` and match it with
  -- the direct part of `∑_{j < R} (1 / j!) * convPow Z j x`!
  have hunstopped_avg : ∀ x : I → ℕ,
      (1 / (Fintype.card (LinMap F n m) : ℝ)) * ∑ A : LinMap F n m, unstopped R [] (matchList A) x =
      ∑ j ∈ Finset.range R, (1 / (Nat.factorial j : ℝ)) *
        ∑ f : Fin j → I,
          if IsDirectFamily (fun i : Fin j => (f i).1)
          then rate ^ j * convList ((List.ofFn f).map elemDiff) x
          else 0 := by
    intro x
    -- First rewrite `unstopped R [] (matchList A) x` using `unstopped_eq_sum_sublists` and
    -- group by length `j ∈ Finset.range R`.
    have hA_unstopped : ∀ A : LinMap F n m,
        unstopped R [] (matchList A) x =
        ∑ j ∈ Finset.range R, (1 / (Nat.factorial j : ℝ)) *
          ∑ f : Fin j → I,
            if (∀ i : Fin j, f i ∈ matchList A) ∧ IsDirectFamily (fun i : Fin j => (f i).1)
            then convList ((List.ofFn f).map elemDiff) x
            else 0 := by
      intro A
      rw [unstopped_eq_sum_sublists R [] (matchList A) trivial (Nat.lt_of_lt_of_le Nat.zero_lt_one hR_pos) x]
      simp only [List.append_nil, List.length_nil, add_zero]
      -- Split the list sum over `S.length < R` by `j ∈ Finset.range R`.
      have hsplit_len :
          (((mySublists (matchList A)).filter (fun S =>
              decide (IsDirectList (S.map Prod.fst) ∧ S.length < R))).map
            (fun S => convList (S.map elemDiff) x)).sum =
          ∑ j ∈ Finset.range R,
            (((mySublists (matchList A)).filter (fun S =>
                decide (IsDirectList (S.map Prod.fst) ∧ S.length = j))).map
              (fun S => convList (S.map elemDiff) x)).sum := by
        -- Prove for any list `Lsub` of lists:
        suffices hgen : ∀ (Lsub : List (List I)),
            ((Lsub.filter (fun S => decide (IsDirectList (S.map Prod.fst) ∧ S.length < R))).map
              (fun S => convList (S.map elemDiff) x)).sum =
            ∑ j ∈ Finset.range R,
              ((Lsub.filter (fun S => decide (IsDirectList (S.map Prod.fst) ∧ S.length = j))).map
                (fun S => convList (S.map elemDiff) x)).sum from hgen _
        intro Lsub
        induction Lsub with
        | nil => simp
        | cons S L' ih =>
          simp only [List.filter_cons]
          by_cases hd : IsDirectList (S.map Prod.fst)
          · by_cases hl : S.length < R
            · have h1 : decide (IsDirectList (S.map Prod.fst) ∧ S.length < R) = true := by simp [hd, hl]
              simp only [h1, ↓reduceIte, List.map_cons, List.sum_cons]
              rw [ih]
              have h2 : ∀ j ∈ Finset.range R,
                  (((if decide (IsDirectList (S.map Prod.fst) ∧ S.length = j) = true
                     then S :: L'.filter (fun S' => decide (IsDirectList (S'.map Prod.fst) ∧ S'.length = j))
                     else L'.filter (fun S' => decide (IsDirectList (S'.map Prod.fst) ∧ S'.length = j))).map
                    (fun S' => convList (S'.map elemDiff) x)).sum) =
                  (if S.length = j then convList (S.map elemDiff) x else 0) +
                  ((L'.filter (fun S' => decide (IsDirectList (S'.map Prod.fst) ∧ S'.length = j))).map
                    (fun S' => convList (S'.map elemDiff) x)).sum := by
                intro j _
                by_cases hEq : S.length = j <;> simp [hd, hEq]
              rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
              rw [Finset.sum_ite_eq (Finset.range R) S.length, if_pos (Finset.mem_range.mpr hl)]
            · have h1 : decide (IsDirectList (S.map Prod.fst) ∧ S.length < R) = false := by simp [hd, hl]
              rw [if_neg (by rw [h1]; decide), ih]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne : S.length ≠ j := by have := Finset.mem_range.mp hj; omega
              simp [hd, hne]
          · have h1 : decide (IsDirectList (S.map Prod.fst) ∧ S.length < R) = false := by simp [hd]
            rw [if_neg (by rw [h1]; decide), ih]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [hd]
      rw [hsplit_len]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := sum_sublists_direct_eq_div_factorial (matchList A) (hmatchList_nodup A) j
        (fun S => convList (S.map elemDiff) x)
        (fun hp => congrFun (convList_perm (hp.map elemDiff)) x)
      simpa [smul_eq_mul] using h
    simp_rw [hA_unstopped]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjR : j < R := Finset.mem_range.mp hj
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hdir : IsDirectFamily (fun i : Fin j => (f i).1)
    · simp only [hdir, and_true, ↓reduceIte]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      -- Count `{ A | ∀ i, f i ∈ matchList A }` using `card_agree_direct_tuple`!
      have hfilt_eq : Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin j, f i ∈ matchList A) =
          Finset.univ.filter (fun A : LinMap F n m =>
            ∀ i : Fin j, A.domRestrict (f i).1.1 = (f i).2.1.domRestrict (f i).1.1) := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmatchList_mem]
        refine forall_congr' fun i => ?_
        rcases hfi : f i with ⟨U, B⟩
        simp only [agreementProcess]
        split_ifs with h <;> simp [h]
      rw [hfilt_eq]
      have hcard : (Finset.univ.filter (fun A : LinMap F n m =>
          ∀ i : Fin j, A.domRestrict (f i).1.1 = (f i).2.1.domRestrict (f i).1.1)).card =
          (q ^ m) ^ (n - j * t) := by
        convert card_agree_direct_tuple (U := fun i => (f i).1) (B := fun i => (f i).2.1) hdir
      rw [hcard]
      have hcard_hom : Fintype.card (LinMap F n m) = (q ^ m) ^ n := by
        rw [card_linMap, ← pow_mul, mul_comm]
      rw [hcard_hom]
      have hjt : j * t ≤ n := le_trans (Nat.mul_le_mul_right t (le_of_lt hjR))
        (le_trans hRt_half (Nat.div_le_self n 2))
      have hpow_eq : ((q : ℝ) ^ m) ^ (n - j * t) / ((q : ℝ) ^ m) ^ n = rate ^ j := by
        dsimp only [rate]
        rw [one_div, inv_pow, div_eq_iff (ne_of_gt (pow_pos hQ_pos n)), inv_mul_eq_div,
          eq_div_iff (ne_of_gt (pow_pos hQt_pos j)), ← pow_mul ((q : ℝ) ^ m) t j, mul_comm t j,
          ← pow_add, Nat.sub_add_cancel hjt]
      push_cast
      calc (1 / ((q : ℝ) ^ m) ^ n) * (((q : ℝ) ^ m) ^ (n - j * t) * convList ((List.ofFn f).map elemDiff) x)
          = (((q : ℝ) ^ m) ^ (n - j * t) / ((q : ℝ) ^ m) ^ n) * convList ((List.ofFn f).map elemDiff) x := by ring
        _ = rate ^ j * convList ((List.ofFn f).map elemDiff) x := by rw [hpow_eq]
    · simp [hdir]
  -- Step 4: Write `lawX (t := t) C - lawY (t := t) C` as the sum of 4 error pieces and bound their `l1Norm`s!
  -- First, define the 4 functions of `x : I → ℕ`:
  let E1 : (I → ℕ) → ℝ := fun x =>
    (1 / (Fintype.card (LinMap F n m) : ℝ)) * ∑ A : LinMap F n m, sizeRTerm R [] (matchList A) x
  let E2 : (I → ℕ) → ℝ := fun x =>
    (1 / (Fintype.card (LinMap F n m) : ℝ)) * ∑ A : LinMap F n m, failTerm R [] (matchList A) x
  let E3 : (I → ℕ) → ℝ := fun x =>
    ∑ j ∈ Finset.range R, (1 / (Nat.factorial j : ℝ)) *
      ∑ f : Fin j → I,
        if ¬ IsDirectFamily (fun i : Fin j => (f i).1)
        then rate ^ j * convList ((List.ofFn f).map elemDiff) x
        else 0
  let E4 : (I → ℕ) → ℝ := fun x =>
    ∑' m : ℕ, (1 / (Nat.factorial (R + m) : ℝ)) * convPow Z (R + m) x
  -- Show `lawX (t := t) C x - lawY (t := t) C x = E1 x + E2 x - E3 x - E4 x` for all `x`!
  have hZ_l1 : Summable (fun x : I → ℕ => |Z x|) ∧ l1Norm Z ≤ 2 * lam := by
    have hsum := l1Norm_sum_le (Finset.univ : Finset I) (fun i x => rate * elemDiff i x)
      (fun i _ => summable_abs_smul rate (summable_abs_elemDiff i))
    refine ⟨hsum.1, le_trans hsum.2 ?_⟩
    have hterm : ∀ i : I, l1Norm (fun x => rate * elemDiff i x) = rate * 2 := fun i => by
      rw [l1Norm_smul rate (elemDiff i), abs_of_nonneg hrate_nonneg, l1Norm_elemDiff]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, hI_rate]; ring_nf; exact le_rfl
  have hdiff_eq : ∀ x : I → ℕ, lawX (t := t) C x - lawY (t := t) C x = E1 x + E2 x - E3 x - E4 x := by
    intro x
    have hY_hasSum : HasSum (fun j : ℕ => (1 / (Nat.factorial j : ℝ)) * convPow Z j x) (lawY (t := t) C x) := by
      have h := hasSum_convPow_eq_poissonProb rate hrate_nonneg x
      unfold lawY
      rw [← rate_eq_inv_pow (q := q) (m := m) (t := t)]
      exact h
    -- Split `HasSum` at `R`:
    have hY_split : lawY (t := t) C x =
        (∑ j ∈ Finset.range R, (1 / (Nat.factorial j : ℝ)) * convPow Z j x) + E4 x := by
      have hshift := (hasSum_nat_add_iff' R).mpr hY_hasSum
      have h1 := hshift.tsum_eq
      dsimp only [E4]
      have hadd_comm : ∀ m : ℕ, (1 / (Nat.factorial (m + R) : ℝ)) * convPow Z (m + R) x =
          (1 / (Nat.factorial (R + m) : ℝ)) * convPow Z (R + m) x := fun m => by rw [Nat.add_comm]
      simp_rw [← hadd_comm]
      linarith
    -- Split `convPow Z j x` into direct + non-direct tuples!
    have hY_head :
        ∑ j ∈ Finset.range R, (1 / (Nat.factorial j : ℝ)) * convPow Z j x =
        (1 / (Fintype.card (LinMap F n m) : ℝ)) * ∑ A : LinMap F n m, unstopped R [] (matchList A) x + E3 x := by
      rw [hunstopped_avg x]
      dsimp only [E3]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib, congrFun (convPow_sum_elemDiff rate j) x]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hd : IsDirectFamily (fun i : Fin j => (f i).1) <;> simp [hd]
    have hX_split : lawX (t := t) C x =
        (1 / (Fintype.card (LinMap F n m) : ℝ)) * ∑ A : LinMap F n m, unstopped R [] (matchList A) x +
        E1 x + E2 x := by
      rw [hlawX_eq x]
      simp_rw [hexp_A, Finset.sum_add_distrib, mul_add]
      rfl
    linarith
  -- Step 5: Bound `l1Norm` of each of `E1, E2, E3, E4`!
  -- 5.1: Bound `l1Norm E1 ≤ (2 * lam)^R / R!`.
  have hE1 : Summable (fun x => |E1 x|) ∧ l1Norm E1 ≤ (2 * lam) ^ R / (Nat.factorial R : ℝ) := by
    have hA_s : ∀ A : LinMap F n m, Summable (fun x => |sizeRTerm R [] (matchList A) x|) :=
      fun A => (l1Norm_sizeRTerm_le R [] (matchList A) trivial (Nat.lt_of_lt_of_le Nat.zero_lt_one hR_pos)).1
    have hsum_s := l1Norm_sum_le (Finset.univ : Finset (LinMap F n m))
      (fun A x => sizeRTerm R [] (matchList A) x) (fun A _ => hA_s A)
    have hsmul_s := summable_abs_smul (1 / (Fintype.card (LinMap F n m) : ℝ)) hsum_s.1
    refine ⟨hsmul_s, ?_⟩
    dsimp only [E1]
    rw [l1Norm_smul (1 / (Fintype.card (LinMap F n m) : ℝ)) _, abs_of_nonneg (by positivity)]
    have h1 : l1Norm (fun x => ∑ A : LinMap F n m, sizeRTerm R [] (matchList A) x) ≤
        ∑ A : LinMap F n m, (2 : ℝ) ^ R *
          (((mySublists (matchList A)).filter (fun S =>
              decide (IsDirectList (S.map Prod.fst) ∧ S.length = R))).length : ℝ) := by
      refine le_trans hsum_s.2 (Finset.sum_le_sum fun A _ => ?_)
      simpa using (l1Norm_sizeRTerm_le R [] (matchList A) trivial (Nat.lt_of_lt_of_le Nat.zero_lt_one hR_pos)).2
    have h2 : ∀ A : LinMap F n m,
        (((mySublists (matchList A)).filter (fun S =>
            decide (IsDirectList (S.map Prod.fst) ∧ S.length = R))).length : ℝ) =
        (1 / (Nat.factorial R : ℝ)) *
          ∑ f : Fin R → I,
            if (∀ i : Fin R, f i ∈ matchList A) ∧ IsDirectFamily (fun i : Fin R => (f i).1)
            then (1 : ℝ) else 0 := by
      intro A
      have h := sum_sublists_direct_eq_div_factorial (matchList A) (hmatchList_nodup A) R
        (fun _ => (1 : ℝ)) (fun _ => rfl)
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, smul_eq_mul] at h
      exact h
    calc (1 / (Fintype.card (LinMap F n m) : ℝ)) *
          l1Norm (fun x => ∑ A : LinMap F n m, sizeRTerm R [] (matchList A) x)
        ≤ (1 / (Fintype.card (LinMap F n m) : ℝ)) *
          ∑ A : LinMap F n m, (2 : ℝ) ^ R *
            ((1 / (Nat.factorial R : ℝ)) *
              ∑ f : Fin R → I,
                if (∀ i : Fin R, f i ∈ matchList A) ∧ IsDirectFamily (fun i : Fin R => (f i).1)
                then (1 : ℝ) else 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [h2] using h1
      _ = (2 : ℝ) ^ R / (Nat.factorial R : ℝ) *
          ∑ f : Fin R → I,
            if IsDirectFamily (fun i : Fin R => (f i).1) then rate ^ R else 0 := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hpull :
              (1 / (Fintype.card (LinMap F n m) : ℝ)) *
                ((2 : ℝ) ^ R * ((1 / (Nat.factorial R : ℝ)) *
                  ∑ f : Fin R → I, ∑ A : LinMap F n m,
                    if (∀ i : Fin R, f i ∈ matchList A) ∧ IsDirectFamily (fun i : Fin R => (f i).1)
                    then (1 : ℝ) else 0)) =
              (2 : ℝ) ^ R / (Nat.factorial R : ℝ) *
                ∑ f : Fin R → I, (1 / (Fintype.card (LinMap F n m) : ℝ)) *
                  ∑ A : LinMap F n m,
                    if (∀ i : Fin R, f i ∈ matchList A) ∧ IsDirectFamily (fun i : Fin R => (f i).1)
                    then (1 : ℝ) else 0 := by
            simp only [← Finset.mul_sum]; ring
          rw [hpull]
          congr 1
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hdir : IsDirectFamily (fun i : Fin R => (f i).1)
          · simp only [hdir, and_true, ↓reduceIte]
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
            have hfilt_eq : Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin R, f i ∈ matchList A) =
                Finset.univ.filter (fun A : LinMap F n m =>
                  ∀ i : Fin R, A.domRestrict (f i).1.1 = (f i).2.1.domRestrict (f i).1.1) := by
              ext A
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmatchList_mem]
              refine forall_congr' fun i => ?_
              rcases hfi : f i with ⟨U, B⟩
              simp only [agreementProcess]
              split_ifs with h <;> simp [h]
            have hcard : (Finset.univ.filter (fun A : LinMap F n m =>
                ∀ i : Fin R, A.domRestrict (f i).1.1 = (f i).2.1.domRestrict (f i).1.1)).card =
                (q ^ m) ^ (n - R * t) := by
              convert card_agree_direct_tuple (U := fun i => (f i).1) (B := fun i => (f i).2.1) hdir
            rw [hfilt_eq, hcard]
            have hcard_hom : Fintype.card (LinMap F n m) = (q ^ m) ^ n := by
              rw [card_linMap, ← pow_mul, mul_comm]
            rw [hcard_hom]
            have hRt : R * t ≤ n := le_trans hRt_half (Nat.div_le_self n 2)
            push_cast
            dsimp only [rate]
            rw [one_div, inv_mul_eq_div, one_div, inv_pow,
              div_eq_iff (ne_of_gt (pow_pos hQ_pos n)), inv_mul_eq_div,
              eq_div_iff (ne_of_gt (pow_pos hQt_pos R)), ← pow_mul ((q : ℝ) ^ m) t R,
              mul_comm t R, ← pow_add, Nat.sub_add_cancel hRt]
          · simp [hdir]
      _ ≤ (2 : ℝ) ^ R / (Nat.factorial R : ℝ) * ((Fintype.card I : ℝ) ^ R * rate ^ R) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ f : Fin R → I, (if IsDirectFamily (fun i : Fin R => (f i).1) then rate ^ R else 0)
              ≤ ∑ _f : Fin R → I, rate ^ R := Finset.sum_le_sum fun f _ => by
                split_ifs
                · exact le_rfl
                · exact pow_nonneg hrate_nonneg R
            _ = (Fintype.card (Fin R → I) : ℝ) * rate ^ R := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = (Fintype.card I : ℝ) ^ R * rate ^ R := by
                rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      _ = (2 * lam) ^ R / (Nat.factorial R : ℝ) := by
          rw [← mul_pow, hI_rate, mul_pow]; ring
  -- 5.2: Bound `l1Norm E2 ≤ 2 * deltaS F n m t R * Real.exp (2 * lam)` using Lemma 2!
  have hE2 : Summable (fun x => |E2 x|) ∧
      l1Norm E2 ≤ 2 * deltaS F n m t R * Real.exp (2 * lam) := by
    have hA_s : ∀ A : LinMap F n m, Summable (fun x => |failTerm R [] (matchList A) x|) :=
      fun A => (l1Norm_failTerm_le R [] (matchList A)).1
    have hsum_s := l1Norm_sum_le (Finset.univ : Finset (LinMap F n m))
      (fun A x => failTerm R [] (matchList A) x) (fun A _ => hA_s A)
    have hsmul_s := summable_abs_smul (1 / (Fintype.card (LinMap F n m) : ℝ)) hsum_s.1
    refine ⟨hsmul_s, ?_⟩
    dsimp only [E2]
    rw [l1Norm_smul (1 / (Fintype.card (LinMap F n m) : ℝ)) _, abs_of_nonneg (by positivity)]
    -- For each `A`, bound `l1Norm (failTerm R [] (matchList A))` via `failWeight_le_sum_sublists`
    -- and group by `s ∈ Finset.Ico 1 R`.
    have hA_bound : ∀ A : LinMap F n m,
        l1Norm (failTerm R [] (matchList A)) ≤
        ∑ s ∈ Finset.Ico 1 R, (2 : ℝ) ^ (s + 1) * (1 / (Nat.factorial s : ℝ)) *
          ∑ U : { U : Fin s → Grassmannian F n t // IsDirectFamily U },
            if (∀ i : Fin s, isMatched C A (U.1 i))
            then (extraMeetCount C U.1 A : ℝ) else 0 := by
      intro A
      have h1 := le_trans (l1Norm_failTerm_le R [] (matchList A)).2
        (failWeight_le_sum_sublists R [] (matchList A) trivial (Nat.lt_of_lt_of_le Nat.zero_lt_one hR_pos)
          (fun _ _ => List.not_mem_nil) (hmatchList_nodup A))
      simp only [List.append_nil, List.length_nil, add_zero, List.not_mem_nil, not_false_eq_true,
        true_and] at h1
      -- Bound each sublist's filter count by `extraMeetCount`!
      have hsub_extra : ∀ S ∈ mySublists (matchList A), IsDirectList (S.map Prod.fst) →
          (((matchList A).filter (fun b =>
              decide (b ∉ S ∧ b.1.1 ⊓ listSpan (S.map Prod.fst) ≠ ⊥))).length : ℝ) ≤
          (extraMeetCount C (fun i : Fin S.length => (S.get i).1) A : ℝ) := by
        intro S hS _
        exact_mod_cast (by
          -- Map `b ↦ b.1` injectively into the `extraMeetCount` Finset!
          have hnodup_f : ((matchList A).filter (fun b =>
              decide (b ∉ S ∧ b.1.1 ⊓ listSpan (S.map Prod.fst) ≠ ⊥))).Nodup :=
            (hmatchList_nodup A).filter _
          rw [← List.toFinset_card_of_nodup hnodup_f]
          unfold extraMeetCount
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro b hb
            rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hb
            obtain ⟨hb_m, hb_cond⟩ := hb
            simp only [decide_eq_true_eq] at hb_cond
            have hbm := (hmatchList_mem A b).mp hb_m
            have hagree : A.domRestrict b.1.1 = b.2.1.domRestrict b.1.1 := by
              rcases b with ⟨U, B⟩; simp only [agreementProcess] at hbm; split_ifs at hbm with h; exact h
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ⟨b.2.1, b.2.2, hagree⟩, ?_, ?_⟩
            · intro i heq
              have hgi_m : S.get i ∈ matchList A := (mem_mySublists.mp hS).subset (List.get_mem S i)
              have hgi_ag : A.domRestrict (S.get i).1.1 = (S.get i).2.1.domRestrict (S.get i).1.1 := by
                have h := (hmatchList_mem A (S.get i)).mp hgi_m
                rcases hgi : S.get i with ⟨U, B⟩; rw [hgi] at h; simp only [agreementProcess] at h; split_ifs at h with ha; exact ha
              dsimp only at heq
              rw [← heq] at hgi_ag
              have hBeq : b.2.1 = (S.get i).2.1 :=
                match_unique hC hk b.2.2 (S.get i).2.2 hagree hgi_ag
              have hpeq : b = S.get i := Prod.ext heq (Subtype.ext hBeq)
              exact hb_cond.1 (hpeq ▸ List.get_mem S i)
            · have hsp : listSpan (S.map Prod.fst) = ⨆ i : Fin S.length, (S.get i).1.1 := by
                rw [listSpan_eq_iSup]
                have hlenM : (S.map Prod.fst).length = S.length := List.length_map _
                let e : Fin (S.map Prod.fst).length ≃ Fin S.length := finCongr hlenM
                exact (Equiv.iSup_congr e (fun i => by simp [e]))
              rw [← hsp]; exact hb_cond.2
          · intro b₁ hb₁ b₂ hb₂ heq
            rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hb₁ hb₂
            have h1' := (hmatchList_mem A b₁).mp hb₁.1
            have h2' := (hmatchList_mem A b₂).mp hb₂.1
            have hag1 : A.domRestrict b₁.1.1 = b₁.2.1.domRestrict b₁.1.1 := by
              rcases b₁ with ⟨U, B⟩; simp only [agreementProcess] at h1'; split_ifs at h1' with h; exact h
            have hag2 : A.domRestrict b₂.1.1 = b₂.2.1.domRestrict b₂.1.1 := by
              rcases b₂ with ⟨U, B⟩; simp only [agreementProcess] at h2'; split_ifs at h2' with h; exact h
            rw [← heq] at hag2
            exact Prod.ext heq (Subtype.ext (match_unique hC hk b₁.2.2 b₂.2.2 hag1 hag2)) :
          ((matchList A).filter (fun b =>
              decide (b ∉ S ∧ b.1.1 ⊓ listSpan (S.map Prod.fst) ≠ ⊥))).length ≤
            extraMeetCount C (fun i : Fin S.length => (S.get i).1) A)
      -- Split the sublist sum by `s ∈ Finset.Ico 1 R` and convert via `sum_sublists_direct_eq_div_factorial`!
      have hsplit_s :
          (((mySublists (matchList A)).filter (fun S =>
              decide (IsDirectList (S.map Prod.fst) ∧ 1 ≤ S.length ∧ S.length < R))).map
            (fun S => (2 : ℝ) ^ (S.length + 1) *
              (((matchList A).filter (fun b =>
                  decide (b ∉ S ∧ b.1.1 ⊓ listSpan (S.map Prod.fst) ≠ ⊥))).length : ℝ))).sum ≤
          ∑ s ∈ Finset.Ico 1 R, (2 : ℝ) ^ (s + 1) *
            (((mySublists (matchList A)).filter (fun S =>
                decide (IsDirectList (S.map Prod.fst) ∧ S.length = s))).map
              (fun S => (extraMeetCount C (fun i : Fin S.length => (S.get i).1) A : ℝ))).sum := by
        -- First bound each term by `(2 : ℝ) ^ (S.length + 1) * extraMeetCount`, then split by `s`.
        have hstep1 :
            (((mySublists (matchList A)).filter (fun S =>
                decide (IsDirectList (S.map Prod.fst) ∧ 1 ≤ S.length ∧ S.length < R))).map
              (fun S => (2 : ℝ) ^ (S.length + 1) *
                (((matchList A).filter (fun b =>
                    decide (b ∉ S ∧ b.1.1 ⊓ listSpan (S.map Prod.fst) ≠ ⊥))).length : ℝ))).sum ≤
            (((mySublists (matchList A)).filter (fun S =>
                decide (IsDirectList (S.map Prod.fst) ∧ 1 ≤ S.length ∧ S.length < R))).map
              (fun S => (2 : ℝ) ^ (S.length + 1) *
                (extraMeetCount C (fun i : Fin S.length => (S.get i).1) A : ℝ))).sum := by
          refine list_map_sum_le_map_sum _ _ _ fun S hS => ?_
          rw [List.mem_filter] at hS
          simp only [decide_eq_true_eq] at hS
          exact mul_le_mul_of_nonneg_left (hsub_extra S hS.1 hS.2.1) (by positivity)
        refine le_trans hstep1 (le_of_eq ?_)
        -- Split by `s ∈ Finset.Ico 1 R`:
        suffices hgen : ∀ (Lsub : List (List I)),
            ((Lsub.filter (fun S => decide (IsDirectList (S.map Prod.fst) ∧ 1 ≤ S.length ∧ S.length < R))).map
              (fun S => (2 : ℝ) ^ (S.length + 1) *
                (extraMeetCount C (fun i : Fin S.length => (S.get i).1) A : ℝ))).sum =
            ∑ s ∈ Finset.Ico 1 R, (2 : ℝ) ^ (s + 1) *
              ((Lsub.filter (fun S => decide (IsDirectList (S.map Prod.fst) ∧ S.length = s))).map
                (fun S => (extraMeetCount C (fun i : Fin S.length => (S.get i).1) A : ℝ))).sum from hgen _
        intro Lsub
        induction Lsub with
        | nil => simp
        | cons S L' ih =>
          simp only [List.filter_cons]
          by_cases hd : IsDirectList (S.map Prod.fst)
          · by_cases hl : 1 ≤ S.length ∧ S.length < R
            · have h1 : decide (IsDirectList (S.map Prod.fst) ∧ 1 ≤ S.length ∧ S.length < R) = true := by
                simp [hd, hl]
              rw [if_pos h1, List.map_cons, List.sum_cons, ih]
              have h2 : ∀ s ∈ Finset.Ico 1 R,
                  (2 : ℝ) ^ (s + 1) *
                    (((if decide (IsDirectList (S.map Prod.fst) ∧ S.length = s) = true
                       then S :: L'.filter (fun S' => decide (IsDirectList (S'.map Prod.fst) ∧ S'.length = s))
                       else L'.filter (fun S' => decide (IsDirectList (S'.map Prod.fst) ∧ S'.length = s))).map
                      (fun S' => (extraMeetCount C (fun i : Fin S'.length => (S'.get i).1) A : ℝ))).sum) =
                  (if S.length = s then (2 : ℝ) ^ (S.length + 1) *
                      (extraMeetCount C (fun i : Fin S.length => (S.get i).1) A : ℝ) else 0) +
                  (2 : ℝ) ^ (s + 1) *
                    ((L'.filter (fun S' => decide (IsDirectList (S'.map Prod.fst) ∧ S'.length = s))).map
                      (fun S' => (extraMeetCount C (fun i : Fin S'.length => (S'.get i).1) A : ℝ))).sum := by
                intro s _
                by_cases hEq : S.length = s
                · subst hEq; simp [hd, mul_add]
                · simp [hd, hEq]
              rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
              rw [Finset.sum_ite_eq (Finset.Ico 1 R) S.length, if_pos (Finset.mem_Ico.mpr hl)]
            · have h1 : decide (IsDirectList (S.map Prod.fst) ∧ 1 ≤ S.length ∧ S.length < R) = false := by
                simp [hd, hl]
              rw [if_neg (by rw [h1]; decide), ih]
              refine Finset.sum_congr rfl fun s hs => ?_
              have hne : S.length ≠ s := by
                intro hEq; subst hEq; exact hl (Finset.mem_Ico.mp hs)
              simp [hd, hne]
          · have h1 : decide (IsDirectList (S.map Prod.fst) ∧ 1 ≤ S.length ∧ S.length < R) = false := by
              simp [hd]
            rw [if_neg (by rw [h1]; decide), ih]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp [hd]
      refine le_trans h1 (le_trans hsplit_s (le_of_eq ?_))
      refine Finset.sum_congr rfl fun s _ => ?_
      -- Convert the sublist sum of `extraMeetCount` to a sum over `U : DirFam s`!
      have hperm_extra : ∀ {S₁ S₂ : List I}, S₁.Perm S₂ →
          (extraMeetCount C (fun i : Fin S₁.length => (S₁.get i).1) A : ℝ) =
          (extraMeetCount C (fun i : Fin S₂.length => (S₂.get i).1) A : ℝ) := by
        intro S₁ S₂ hp
        congr 1
        unfold extraMeetCount
        congr 1
        ext W
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem_iff : (∀ i : Fin S₁.length, W ≠ (S₁.get i).1) ↔ (∀ i : Fin S₂.length, W ≠ (S₂.get i).1) := by
          constructor
          · intro h i heq
            have hmem2 : (S₂.get i) ∈ S₁ := hp.symm.subset (List.get_mem S₂ i)
            obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem2
            exact h j (by rw [hj]; exact heq)
          · intro h i heq
            have hmem1 : (S₁.get i) ∈ S₂ := hp.subset (List.get_mem S₁ i)
            obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem1
            exact h j (by rw [hj]; exact heq)
        have hsp_eq : (⨆ i : Fin S₁.length, (S₁.get i).1.1) = ⨆ i : Fin S₂.length, (S₂.get i).1.1 := by
          have h1 : listSpan (S₁.map Prod.fst) = ⨆ i : Fin S₁.length, (S₁.get i).1.1 := by
            rw [listSpan_eq_iSup]
            exact Equiv.iSup_congr (finCongr (List.length_map _)) (fun i => by simp)
          have h2 : listSpan (S₂.map Prod.fst) = ⨆ i : Fin S₂.length, (S₂.get i).1.1 := by
            rw [listSpan_eq_iSup]
            exact Equiv.iSup_congr (finCongr (List.length_map _)) (fun i => by simp)
          rw [← h1, ← h2]
          exact listSpan_perm (hp.map Prod.fst)
        rw [hmem_iff, hsp_eq]
      have hconv := sum_sublists_direct_eq_div_factorial (matchList A) (hmatchList_nodup A) s
        (fun S => (extraMeetCount C (fun i : Fin S.length => (S.get i).1) A : ℝ)) hperm_extra
      simp only [smul_eq_mul] at hconv
      rw [hconv, ← mul_assoc]
      congr 1
      -- Biject `{ f : Fin s → I | (∀ i, f i ∈ matchList A) ∧ IsDirectFamily (fun i => (f i).1) }`
      -- with `{ U : DirFam s | ∀ i, isMatched C A (U.1 i) }` using `match_unique`!
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun f hf => ⟨fun i => (f i).1, (Finset.mem_filter.mp hf).2.2⟩) ?_ ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        have h := (hmatchList_mem A (f i)).mp ((Finset.mem_filter.mp hf).2.1 i)
        have hag : A.domRestrict (f i).1.1 = (f i).2.1.domRestrict (f i).1.1 := by
          by_contra hne; simp [agreementProcess, hne] at h
        exact ⟨(f i).2.1, (f i).2.2, hag⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        funext i
        have hU : (f₁ i).1 = (f₂ i).1 := congrFun (congrArg Subtype.val heq) i
        have h1' := (hmatchList_mem A (f₁ i)).mp ((Finset.mem_filter.mp hf₁).2.1 i)
        have h2' := (hmatchList_mem A (f₂ i)).mp ((Finset.mem_filter.mp hf₂).2.1 i)
        have hag1 : A.domRestrict (f₁ i).1.1 = (f₁ i).2.1.domRestrict (f₁ i).1.1 := by
          rcases hfi : f₁ i with ⟨U, B⟩; rw [hfi] at h1'; simp only [agreementProcess] at h1'; split_ifs at h1' with h; exact h
        have hag2 : A.domRestrict (f₂ i).1.1 = (f₂ i).2.1.domRestrict (f₂ i).1.1 := by
          rcases hfi : f₂ i with ⟨U, B⟩; rw [hfi] at h2'; simp only [agreementProcess] at h2'; split_ifs at h2' with h; exact h
        rw [← hU] at hag2
        exact Prod.ext hU (Subtype.ext (match_unique hC hk (f₁ i).2.2 (f₂ i).2.2 hag1 hag2))
      · intro U hU
        have hm := (Finset.mem_filter.mp hU).2
        choose B hBC hBag using hm
        let f : Fin s → I := fun i => (U.1 i, ⟨B i, hBC i⟩)
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_, U.2⟩, rfl⟩
        rw [hmatchList_mem]
        simp [agreementProcess, f, hBag i]
      · intro f _
        congr 1
        unfold extraMeetCount
        congr 1
        ext W
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlenF : (List.ofFn f).length = s := List.length_ofFn
        let e : Fin (List.ofFn f).length ≃ Fin s := finCongr hlenF
        have hget : ∀ i : Fin (List.ofFn f).length, ((List.ofFn f).get i).1 = (f (e i)).1 := fun i => by
          simp only [List.get_eq_getElem, List.getElem_ofFn, e, finCongr_apply]; rfl
        have h1 : (∀ i : Fin (List.ofFn f).length, W ≠ ((List.ofFn f).get i).1) ↔
            (∀ i : Fin s, W ≠ (f i).1) :=
          ⟨fun h i => by have hi := h (e.symm i); rw [hget, e.apply_symm_apply] at hi; exact hi,
           fun h i => by rw [hget]; exact h (e i)⟩
        have h2 : (⨆ i : Fin (List.ofFn f).length, ((List.ofFn f).get i).1.1) =
            ⨆ i : Fin s, (f i).1.1 :=
          Equiv.iSup_congr e (fun i => by rw [hget])
        rw [h1, h2]
    -- Now sum `hA_bound` over `A : LinMap F n m` and apply `lemma2_extra_matches`!
    calc (1 / (Fintype.card (LinMap F n m) : ℝ)) *
          l1Norm (fun x => ∑ A : LinMap F n m, failTerm R [] (matchList A) x)
        ≤ (1 / (Fintype.card (LinMap F n m) : ℝ)) *
          ∑ A : LinMap F n m,
            ∑ s ∈ Finset.Ico 1 R, (2 : ℝ) ^ (s + 1) * (1 / (Nat.factorial s : ℝ)) *
              ∑ U : { U : Fin s → Grassmannian F n t // IsDirectFamily U },
                if (∀ i : Fin s, isMatched C A (U.1 i))
                then (extraMeetCount C U.1 A : ℝ) else 0 := by
          refine mul_le_mul_of_nonneg_left (le_trans hsum_s.2 (Finset.sum_le_sum fun A _ => hA_bound A))
            (by positivity)
      _ = ∑ s ∈ Finset.Ico 1 R, (2 : ℝ) ^ (s + 1) * (1 / (Nat.factorial s : ℝ)) *
            ((1 / (Fintype.card (LinMap F n m) : ℝ)) *
              ∑ U : { U : Fin s → Grassmannian F n t // IsDirectFamily U },
                ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
                  (extraMeetCount C U.1 A : ℝ)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hinner : ∀ U : { U : Fin s → Grassmannian F n t // IsDirectFamily U },
              ∑ A : LinMap F n m,
                (if (∀ i : Fin s, isMatched C A (U.1 i)) then (extraMeetCount C U.1 A : ℝ) else 0) =
              ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
                (extraMeetCount C U.1 A : ℝ) := fun _ => (Finset.sum_filter _ _).symm
          simp_rw [hinner]
          ring
      _ ≤ ∑ s ∈ Finset.Ico 1 R, (2 : ℝ) ^ (s + 1) * (1 / (Nat.factorial s : ℝ)) *
            (lam ^ s * deltaS F n m t s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          obtain ⟨hs1, hsR⟩ := Finset.mem_Ico.mp hs
          let DirFam := { U : Fin s → Grassmannian F n t // IsDirectFamily U }
          have hlem2 := lemma2_extra_matches hC hk1 hk hR hs1 hsR
          have hcard_dir_le : (Fintype.card DirFam : ℝ) ≤ (Fintype.card (Grassmannian F n t) : ℝ) ^ s := by
            have h1 : Fintype.card DirFam ≤ Fintype.card (Fin s → Grassmannian F n t) :=
              Fintype.card_subtype_le _
            rw [Fintype.card_fun, Fintype.card_fin] at h1
            exact_mod_cast h1
          have hdir_nonneg : (0 : ℝ) ≤ Fintype.card DirFam := Nat.cast_nonneg _
          have hQs_pos : (0 : ℝ) < ((q : ℝ) ^ m) ^ s := pow_pos hQ_pos s
          have hhom_pos : (0 : ℝ) < Fintype.card (LinMap F n m) := by exact_mod_cast Fintype.card_pos
          by_cases hdir0 : Fintype.card DirFam = 0
          · haveI : IsEmpty DirFam := Fintype.card_eq_zero_iff.mp hdir0
            simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
            have hdelta_nn : 0 ≤ deltaS F n m t s := by unfold deltaS lambdaParam; positivity
            exact mul_nonneg (pow_nonneg hlam_nonneg s) hdelta_nn
          · have hdir_pos : (0 : ℝ) < Fintype.card DirFam := by exact_mod_cast Nat.pos_of_ne_zero hdir0
            have hmul := mul_le_mul_of_nonneg_left hlem2
              (div_nonneg hdir_nonneg (le_of_lt hQs_pos))
            have hLHS_eq :
                (Fintype.card DirFam : ℝ) / ((q : ℝ) ^ m) ^ s *
                  (((q : ℝ) ^ m) ^ s / ((Fintype.card DirFam : ℝ) * (Fintype.card (LinMap F n m) : ℝ)) *
                    ∑ U : DirFam,
                      ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
                        (extraMeetCount C U.1 A : ℝ)) =
                (1 / (Fintype.card (LinMap F n m) : ℝ)) *
                  ∑ U : DirFam,
                    ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
                      (extraMeetCount C U.1 A : ℝ) := by
              field_simp [ne_of_gt hdir_pos, ne_of_gt hQs_pos, ne_of_gt hhom_pos]
            rw [hLHS_eq] at hmul
            refine le_trans hmul ?_
            have hdelta_nn : 0 ≤ deltaS F n m t s := by unfold deltaS lambdaParam; positivity
            refine mul_le_mul_of_nonneg_right ?_ hdelta_nn
            calc (Fintype.card DirFam : ℝ) / ((q : ℝ) ^ m) ^ s
                ≤ (Fintype.card (Grassmannian F n t) : ℝ) ^ s / ((q : ℝ) ^ m) ^ s :=
                  div_le_div_of_nonneg_right hcard_dir_le (le_of_lt hQs_pos)
              _ = lam ^ s := by rw [← div_pow]; rfl
      _ ≤ 2 * deltaS F n m t R * ∑ s ∈ Finset.range R, (2 * lam) ^ s / (Nat.factorial s : ℝ) := by
          rw [Finset.mul_sum]
          have hsub_sum :
              ∑ s ∈ Finset.Ico 1 R, (2 : ℝ) ^ (s + 1) * (1 / (Nat.factorial s : ℝ)) * (lam ^ s * deltaS F n m t s) ≤
              ∑ s ∈ Finset.Ico 1 R, 2 * deltaS F n m t R * ((2 * lam) ^ s / (Nat.factorial s : ℝ)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hsR : s ≤ R := le_of_lt (Finset.mem_Ico.mp hs).2
            have hdelta_le : deltaS F n m t s ≤ deltaS F n m t R := by
              unfold deltaS
              have hsq : (s : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
                have : (s : ℝ) ≤ (R : ℝ) := by exact_mod_cast hsR
                nlinarith
              nlinarith [Real.rpow_pos_of_pos hq_pos (4 - (n : ℝ) / 2)]
            have hEq : (2 : ℝ) ^ (s + 1) * (1 / (Nat.factorial s : ℝ)) * (lam ^ s * deltaS F n m t s) =
                2 * deltaS F n m t s * ((2 * lam) ^ s / (Nat.factorial s : ℝ)) := by
              rw [pow_succ, mul_pow]; ring
            rw [hEq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdelta_le (by norm_num)) (by positivity)
          refine le_trans hsub_sum ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2) ?_
          intro s _ _
          have hdelta_nn : 0 ≤ deltaS F n m t R := by unfold deltaS lambdaParam; positivity
          positivity
      _ ≤ 2 * deltaS F n m t R * Real.exp (2 * lam) := by
          have hdelta_nn : 0 ≤ deltaS F n m t R := by unfold deltaS lambdaParam; positivity
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hhas : HasSum (fun s : ℕ => (2 * lam) ^ s / (Nat.factorial s : ℝ)) (Real.exp (2 * lam)) := by
            rw [Real.exp_eq_exp_ℝ]
            exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * lam)
          exact sum_le_hasSum (Finset.range R) (fun _ _ => by positivity) hhas
  -- 5.3: Bound `l1Norm E3 ≤ 2 * R * q^{-n/2} * Real.exp (2 * lam)`.
  have hE3 : Summable (fun x => |E3 x|) ∧
      l1Norm E3 ≤ 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * Real.exp (2 * lam) := by
    have hterm_s : ∀ j ∈ Finset.range R,
        Summable (fun x : I → ℕ => |(1 / (Nat.factorial j : ℝ)) *
          ∑ f : Fin j → I,
            if ¬ IsDirectFamily (fun i : Fin j => (f i).1)
            then rate ^ j * convList ((List.ofFn f).map elemDiff) x else 0|) ∧
        l1Norm (fun x : I → ℕ => (1 / (Nat.factorial j : ℝ)) *
          ∑ f : Fin j → I,
            if ¬ IsDirectFamily (fun i : Fin j => (f i).1)
            then rate ^ j * convList ((List.ofFn f).map elemDiff) x else 0) ≤
        2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * ((2 * lam) ^ j / (Nat.factorial j : ℝ)) := by
      intro j hj
      have hjR : j < R := Finset.mem_range.mp hj
      have hf_s : ∀ f : Fin j → I,
          Summable (fun x : I → ℕ =>
            |if ¬ IsDirectFamily (fun i : Fin j => (f i).1)
             then rate ^ j * convList ((List.ofFn f).map elemDiff) x else 0|) := by
        intro f
        by_cases hd : ¬ IsDirectFamily (fun i : Fin j => (f i).1)
        · simp only [hd, ↓reduceIte]
          exact summable_abs_smul (rate ^ j) (l1Norm_convList_elemDiff (List.ofFn f)).1
        · simp [hd, summable_zero]
      have hsum_f := l1Norm_sum_le (Finset.univ : Finset (Fin j → I))
        (fun f x => if ¬ IsDirectFamily (fun i : Fin j => (f i).1)
          then rate ^ j * convList ((List.ofFn f).map elemDiff) x else 0)
        (fun f _ => hf_s f)
      have hsmul := summable_abs_smul (1 / (Nat.factorial j : ℝ)) hsum_f.1
      refine ⟨hsmul, ?_⟩
      rw [l1Norm_smul (1 / (Nat.factorial j : ℝ)) _, abs_of_nonneg (by positivity)]
      have hbound_f : ∑ f : Fin j → I,
          l1Norm (fun x => if ¬ IsDirectFamily (fun i : Fin j => (f i).1)
            then rate ^ j * convList ((List.ofFn f).map elemDiff) x else 0) ≤
          ((Finset.univ.filter (fun f : Fin j → I => ¬ IsDirectFamily (fun i : Fin j => (f i).1))).card : ℝ) *
            (rate ^ j * (2 : ℝ) ^ j) := by
        calc ∑ f : Fin j → I,
              l1Norm (fun x => if ¬ IsDirectFamily (fun i : Fin j => (f i).1)
                then rate ^ j * convList ((List.ofFn f).map elemDiff) x else 0)
            ≤ ∑ f : Fin j → I,
                if ¬ IsDirectFamily (fun i : Fin j => (f i).1) then rate ^ j * (2 : ℝ) ^ j else 0 := by
              refine Finset.sum_le_sum fun f _ => ?_
              by_cases hd : IsDirectFamily (fun i : Fin j => (f i).1)
              · simp [hd, l1Norm]
              · simp only [hd, not_false_eq_true, ↓reduceIte]
                have hcd := l1Norm_convList_elemDiff (List.ofFn f)
                rw [l1Norm_smul (rate ^ j) _, abs_of_nonneg (pow_nonneg hrate_nonneg j)]
                exact mul_le_mul_of_nonneg_left (by simpa using hcd.2) (pow_nonneg hrate_nonneg j)
          _ = ((Finset.univ.filter (fun f : Fin j → I => ¬ IsDirectFamily (fun i : Fin j => (f i).1))).card : ℝ) *
                (rate ^ j * (2 : ℝ) ^ j) := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      -- Factor `f : Fin j → I` into `(U, B)` to apply `card_nonDirect_tuples_le`!
      have hcard_f :
          (Finset.univ.filter (fun f : Fin j → I => ¬ IsDirectFamily (fun i : Fin j => (f i).1))).card =
          (Finset.univ.filter (fun U : Fin j → Grassmannian F n t => ¬ IsDirectFamily U)).card *
            C.card ^ j := by
        let e : (Fin j → I) ≃ ((Fin j → Grassmannian F n t) × (Fin j → { B : LinMap F n m // B ∈ C })) :=
          Equiv.arrowProdEquivProdArrow _ _ _
        have h1 : (Finset.univ.filter (fun f : Fin j → I => ¬ IsDirectFamily (fun i : Fin j => (f i).1))).card =
            ((Finset.univ.filter (fun U : Fin j → Grassmannian F n t => ¬ IsDirectFamily U)) ×ˢ
              (Finset.univ : Finset (Fin j → { B : LinMap F n m // B ∈ C }))).card := by
          refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
          · intro f hf
            rw [Finset.mem_product, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _⟩
          · intro _ _ _ _ h; exact e.injective h
          · intro p hp
            rw [Finset.mem_product, Finset.mem_filter] at hp
            exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2⟩, e.apply_symm_apply p⟩
        rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      have hjt_half : j * t ≤ n / 2 := le_trans (Nat.mul_le_mul_right t (le_of_lt hjR)) hRt_half
      have hnd := card_nonDirect_tuples_le (F := F) (Nat.succ_pos k) htn hjt_half
      have hcard_f_le :
          ((Finset.univ.filter (fun f : Fin j → I => ¬ IsDirectFamily (fun i : Fin j => (f i).1))).card : ℝ) ≤
          2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * (Fintype.card I : ℝ) ^ j := by
        rw [hcard_f, Nat.cast_mul, Nat.cast_pow]
        have hI_card : (Fintype.card I : ℝ) = (Fintype.card (Grassmannian F n t) : ℝ) * (C.card : ℝ) := by
          dsimp only [I]; unfold PairIndex
          rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
        rw [hI_card, mul_pow]
        have hjR_real : (j : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_of_lt hjR
        calc ((Finset.univ.filter (fun U : Fin j → Grassmannian F n t => ¬ IsDirectFamily U)).card : ℝ) * (C.card : ℝ) ^ j
            ≤ (2 * (j : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * (Fintype.card (Grassmannian F n t) : ℝ) ^ j) * (C.card : ℝ) ^ j :=
              mul_le_mul_of_nonneg_right hnd (by positivity)
          _ ≤ (2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * (Fintype.card (Grassmannian F n t) : ℝ) ^ j) * (C.card : ℝ) ^ j := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
          _ = 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * ((Fintype.card (Grassmannian F n t) : ℝ) ^ j * (C.card : ℝ) ^ j) := by
              ring
      calc (1 / (Nat.factorial j : ℝ)) *
            l1Norm (fun x => ∑ f : Fin j → I,
              if ¬ IsDirectFamily (fun i : Fin j => (f i).1)
              then rate ^ j * convList ((List.ofFn f).map elemDiff) x else 0)
          ≤ (1 / (Nat.factorial j : ℝ)) *
            ((2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * (Fintype.card I : ℝ) ^ j) * (rate ^ j * (2 : ℝ) ^ j)) := by
            refine mul_le_mul_of_nonneg_left (le_trans hsum_f.2 (le_trans hbound_f ?_)) (by positivity)
            exact mul_le_mul_of_nonneg_right hcard_f_le (by positivity)
        _ = 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * ((2 * lam) ^ j / (Nat.factorial j : ℝ)) := by
            have h1 : (Fintype.card I : ℝ) ^ j * (rate ^ j * (2 : ℝ) ^ j) = (2 * lam) ^ j := by
              rw [← mul_pow, ← mul_pow, mul_comm rate 2, ← mul_assoc, mul_comm (Fintype.card I : ℝ) 2,
                mul_assoc, hI_rate]
            rw [mul_assoc (2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2)), h1]; ring
    have hE3_sum := l1Norm_sum_le (Finset.range R)
      (fun j x => (1 / (Nat.factorial j : ℝ)) *
        ∑ f : Fin j → I,
          if ¬ IsDirectFamily (fun i : Fin j => (f i).1)
          then rate ^ j * convList ((List.ofFn f).map elemDiff) x else 0)
      (fun j hj => (hterm_s j hj).1)
    refine ⟨hE3_sum.1, ?_⟩
    calc l1Norm E3
        ≤ ∑ j ∈ Finset.range R,
            2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * ((2 * lam) ^ j / (Nat.factorial j : ℝ)) :=
          le_trans hE3_sum.2 (Finset.sum_le_sum fun j hj => (hterm_s j hj).2)
      _ = 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * ∑ j ∈ Finset.range R, (2 * lam) ^ j / (Nat.factorial j : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * Real.exp (2 * lam) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hhas : HasSum (fun j : ℕ => (2 * lam) ^ j / (Nat.factorial j : ℝ)) (Real.exp (2 * lam)) := by
            rw [Real.exp_eq_exp_ℝ]
            exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * lam)
          exact sum_le_hasSum (Finset.range R) (fun _ _ => by positivity) hhas
  -- 5.4: Bound `l1Norm E4 ≤ (4 / 3) * ((2 * lam)^R / R!)`.
  have hE4 : Summable (fun x => |E4 x|) ∧
      l1Norm E4 ≤ (4 / 3 : ℝ) * ((2 * lam) ^ R / (Nat.factorial R : ℝ)) :=
    l1Norm_expTail_le Z lam R hZ_l1.1 hZ_l1.2 hlam_nonneg (by linarith) hR_pos
  -- Step 6: Combine `E1, E2, E3, E4` to get `2 * tvDist (lawX (t := t) C) (lawY (t := t) C) ≤ ...` and `2 * e^lam * tvDist ≤ etaR R`!
  have h2tv : 2 * tvDist (lawX (t := t) C) (lawY (t := t) C) ≤
      (7 / 3 : ℝ) * ((2 * lam) ^ R / (Nat.factorial R : ℝ)) +
      (2 * deltaS F n m t R + 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2)) * Real.exp (2 * lam) := by
    have htv_eq : 2 * tvDist (lawX (t := t) C) (lawY (t := t) C) = l1Norm (fun x => lawX (t := t) C x - lawY (t := t) C x) := by
      unfold tvDist l1Norm; ring
    rw [htv_eq]
    have hfun_eq : (fun x => lawX (t := t) C x - lawY (t := t) C x) =
        fun x => ((E1 x + E2 x) + (-E3 x)) + (-E4 x) := by
      funext x; rw [hdiff_eq x]; ring
    rw [hfun_eq]
    have h12_s := summable_abs_add hE1.1 hE2.1
    have h12 := l1Norm_add_le hE1.1 hE2.1
    have hneg3 : Summable (fun x => |-E3 x|) := by simpa using hE3.1
    have hneg4 : Summable (fun x => |-E4 x|) := by simpa using hE4.1
    have h123_s := summable_abs_add h12_s hneg3
    have h123 := l1Norm_add_le h12_s hneg3
    have h1234 := l1Norm_add_le h123_s hneg4
    have hl3 : l1Norm (fun x => -E3 x) = l1Norm E3 := by simp [l1Norm]
    have hl4 : l1Norm (fun x => -E4 x) = l1Norm E4 := by simp [l1Norm]
    linarith [h1234, h123, h12, hE1.2, hE2.2, hE3.2, hE4.2, hl3, hl4]
  -- Step 7: Multiply by `Real.exp lam` and bound by `etaR R`!
  have h2elam_tv : 2 * Real.exp lam * tvDist (lawX (t := t) C) (lawY (t := t) C) ≤ etaR R := by
    have h1 := mul_le_mul_of_nonneg_left h2tv (le_of_lt (Real.exp_pos lam))
    -- Bound part 1: `e^lam * (7/3) * (2*lam)^R / R! ≤ 3 * (4/5)^R`.
    have hpart1 : Real.exp lam * ((7 / 3 : ℝ) * ((2 * lam) ^ R / (Nat.factorial R : ℝ))) ≤
        3 * (4 / 5 : ℝ) ^ R := by
      have hfac := factorial_ge_pow_div_exp R
      have hR_real_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      have hpow_fac : (2 * lam) ^ R / (Nat.factorial R : ℝ) ≤ ((Real.exp 1) / 4) ^ R := by
        have h2lam : 2 * lam ≤ (R : ℝ) / 4 := by linarith
        have hnum : (2 * lam) ^ R ≤ ((R : ℝ) / 4) ^ R := pow_le_pow_left₀ (by positivity) h2lam R
        have hden : ((R : ℝ) / Real.exp 1) ^ R ≤ (Nat.factorial R : ℝ) := hfac
        have hden_pos : (0 : ℝ) < ((R : ℝ) / Real.exp 1) ^ R := by positivity
        calc (2 * lam) ^ R / (Nat.factorial R : ℝ)
            ≤ ((R : ℝ) / 4) ^ R / ((R : ℝ) / Real.exp 1) ^ R :=
              div_le_div₀ (by positivity) hnum hden_pos hden
          _ = ((Real.exp 1) / 4) ^ R := by
              rw [← div_pow]
              congr 1
              field_simp [ne_of_gt hR_real_pos, ne_of_gt (Real.exp_pos 1)]
      have hexp_lam : Real.exp lam ≤ (Real.exp (1 / 8)) ^ R := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by linarith)
      have hprod : Real.exp lam * ((2 * lam) ^ R / (Nat.factorial R : ℝ)) ≤ (4 / 5 : ℝ) ^ R := by
        calc Real.exp lam * ((2 * lam) ^ R / (Nat.factorial R : ℝ))
            ≤ (Real.exp (1 / 8)) ^ R * ((Real.exp 1) / 4) ^ R :=
              mul_le_mul hexp_lam hpow_fac (by positivity) (by positivity)
          _ = (Real.exp (9 / 8) / 4) ^ R := by
              rw [← mul_pow]
              congr 1
              rw [mul_div_assoc', ← Real.exp_add]
              norm_num
          _ ≤ (4 / 5 : ℝ) ^ R := by
              refine pow_le_pow_left₀ (by positivity) ?_ R
              linarith [exp_nine_eighths_lt]
      have h73 : (7 / 3 : ℝ) ≤ 3 := by norm_num
      calc Real.exp lam * ((7 / 3 : ℝ) * ((2 * lam) ^ R / (Nat.factorial R : ℝ)))
          = (7 / 3 : ℝ) * (Real.exp lam * ((2 * lam) ^ R / (Nat.factorial R : ℝ))) := by ring
        _ ≤ 3 * (4 / 5 : ℝ) ^ R := mul_le_mul h73 hprod (by positivity) (by norm_num)
    -- Bound part 2: `e^lam * (2 * deltaS R + 2 * R * q^{-n/2}) * e^{2*lam} ≤ (3*R + 128*R^2) * (3/8)^R`.
    have hpart2 : Real.exp lam *
        ((2 * deltaS F n m t R + 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2)) * Real.exp (2 * lam)) ≤
        (3 * (R : ℝ) + 128 * (R : ℝ) ^ 2) * (3 / 8 : ℝ) ^ R := by
      have hexp3 : Real.exp lam * Real.exp (2 * lam) ≤ (3 / 2 : ℝ) ^ R := by
        rw [← Real.exp_add, show lam + 2 * lam = 3 * lam by ring]
        calc Real.exp (3 * lam)
            ≤ Real.exp ((R : ℝ) * (3 / 8)) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (3 / 8)) ^ R := by rw [Real.exp_nat_mul]
          _ ≤ (3 / 2 : ℝ) ^ R := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_lt exp_three_eighths_lt) R
      have hq_nhalf : (q : ℝ) ^ (-(n : ℝ) / 2) ≤ (1 / 4 : ℝ) ^ R := by
        have h1 : (q : ℝ) ^ (-(n : ℝ) / 2) ≤ (q : ℝ) ^ (-(2 * (R : ℝ))) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) ?_
          have h4R : (4 * R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_4R
          linarith
        have h2 : (q : ℝ) ^ (-(2 * (R : ℝ))) = ((1 : ℝ) / ((q : ℝ) ^ 2)) ^ R := by
          rw [Real.rpow_neg (le_of_lt hq_pos),
            Real.rpow_mul (le_of_lt hq_pos), Real.rpow_two, Real.rpow_natCast, one_div, inv_pow]
        have h3 : ((1 : ℝ) / ((q : ℝ) ^ 2)) ^ R ≤ (1 / 4 : ℝ) ^ R := by
          refine pow_le_pow_left₀ (by positivity) ?_ R
          have hq2_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        exact le_trans h1 (by rw [h2]; exact h3)
      have hq_4nhalf : (q : ℝ) ^ (4 - (n : ℝ) / 2) ≤ 16 * (1 / 4 : ℝ) ^ R := by
        have h1 : (q : ℝ) ^ (4 - (n : ℝ) / 2) ≤ (q : ℝ) ^ (4 - 2 * (R : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) ?_
          have h4R : (4 * R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_4R
          linarith
        have h2 : (q : ℝ) ^ (4 - 2 * (R : ℝ)) ≤ (2 : ℝ) ^ (4 - 2 * (R : ℝ)) := by
          have hexp_neg : 4 - 2 * (R : ℝ) ≤ 0 := by
            have hR12 : (12 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
            linarith
          have hinv : (q : ℝ) ^ (4 - 2 * (R : ℝ)) = ((q : ℝ) ^ (2 * (R : ℝ) - 4))⁻¹ := by
            rw [← Real.rpow_neg (le_of_lt hq_pos)]; congr 1; ring
          have hinv2 : (2 : ℝ) ^ (4 - 2 * (R : ℝ)) = ((2 : ℝ) ^ (2 * (R : ℝ) - 4))⁻¹ := by
            rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
          rw [hinv, hinv2]
          refine inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) ?_
          exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hq2) (by linarith)
        have h3 : (2 : ℝ) ^ (4 - 2 * (R : ℝ)) = 16 * (1 / 4 : ℝ) ^ R := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
          have h2R : (2 : ℝ) ^ (-(2 * (R : ℝ))) = (1 / 4 : ℝ) ^ R := by
            rw [Real.rpow_neg (by norm_num),
              Real.rpow_mul (by norm_num), Real.rpow_two, Real.rpow_natCast, ← inv_pow]
            norm_num
          rw [h24, h2R]
        exact le_trans h1 (le_trans h2 (le_of_eq h3))
      have hcoeff : 2 * deltaS F n m t R + 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) ≤
          (3 * (R : ℝ) + 128 * (R : ℝ) ^ 2) * (1 / 4 : ℝ) ^ R := by
        unfold deltaS
        have h4lam : 4 * lam + 2 * (R : ℝ) ≤ 3 * (R : ℝ) := by linarith
        have htermA : (4 * lam + 2 * (R : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2) ≤
            3 * (R : ℝ) * (1 / 4 : ℝ) ^ R :=
          mul_le_mul h4lam hq_nhalf (by positivity) (by positivity)
        have htermB : 8 * (R : ℝ) ^ 2 * (q : ℝ) ^ (4 - (n : ℝ) / 2) ≤
            128 * (R : ℝ) ^ 2 * (1 / 4 : ℝ) ^ R := by
          calc 8 * (R : ℝ) ^ 2 * (q : ℝ) ^ (4 - (n : ℝ) / 2)
              ≤ 8 * (R : ℝ) ^ 2 * (16 * (1 / 4 : ℝ) ^ R) :=
                mul_le_mul_of_nonneg_left hq_4nhalf (by positivity)
            _ = 128 * (R : ℝ) ^ 2 * (1 / 4 : ℝ) ^ R := by ring
        linarith
      calc Real.exp lam *
            ((2 * deltaS F n m t R + 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2)) * Real.exp (2 * lam))
          = (2 * deltaS F n m t R + 2 * (R : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2)) *
              (Real.exp lam * Real.exp (2 * lam)) := by ring
        _ ≤ ((3 * (R : ℝ) + 128 * (R : ℝ) ^ 2) * (1 / 4 : ℝ) ^ R) * (3 / 2 : ℝ) ^ R :=
            mul_le_mul hcoeff hexp3 (by positivity) (by positivity)
        _ = (3 * (R : ℝ) + 128 * (R : ℝ) ^ 2) * (3 / 8 : ℝ) ^ R := by
            rw [mul_assoc, ← mul_pow]; norm_num
    unfold etaR
    linarith
  -- Step 8: Deduce all four conclusions of Theorem 1!
  have heta_lt : etaR R < 1 := etaR_lt_one hR
  have heta_nonneg : 0 ≤ etaR R := by unfold etaR; positivity
  have htv_bound : tvDist (lawX (t := t) C) (lawY (t := t) C) ≤ Real.exp (-lam) * etaR R := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos lam)]
    have htv_nn : 0 ≤ tvDist (lawX (t := t) C) (lawY (t := t) C) := by
      unfold tvDist
      exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)
    linarith
  have hdeep_diff : |Real.exp lam * deepHoleFrac k C (mrd_nonempty hC) - 1| ≤ etaR R := by
    -- `|lawX 0 - lawY 0| ≤ 2 * tvDist (lawX) (lawY)`!
    have hsum_diff : Summable (fun x : I → ℕ => |lawX (t := t) C x - lawY (t := t) C x|) := by
      have hneg3 : Summable (fun x : I → ℕ => |-E3 x|) := by simpa using hE3.1
      have hneg4 : Summable (fun x : I → ℕ => |-E4 x|) := by simpa using hE4.1
      have h12 := summable_abs_add hE1.1 hE2.1
      have h123 := summable_abs_add h12 hneg3
      have h1234 := summable_abs_add h123 hneg4
      convert h1234 using 1; ext x; rw [hdiff_eq x]; congr 1
    have hpt : |lawX (t := t) C 0 - lawY (t := t) C 0| ≤ 2 * tvDist (lawX (t := t) C) (lawY (t := t) C) := by
      have h := Summable.le_tsum hsum_diff 0 (fun _ _ => abs_nonneg _)
      unfold tvDist; linarith
    rw [lawX_zero_eq_deepHoleFrac hC hk, lawY_zero_eq_exp_neg_lambda hC] at hpt
    have hpt2 : |deepHoleFrac k C (mrd_nonempty hC) - Real.exp (-lam)| ≤ etaR R / Real.exp lam := by
      refine le_trans hpt ?_
      rw [le_div_iff₀ (Real.exp_pos lam)]
      linarith [h2elam_tv]
    have hmul := mul_le_mul_of_nonneg_left hpt2 (le_of_lt (Real.exp_pos lam))
    have hLHS_eq : Real.exp lam * |deepHoleFrac k C (mrd_nonempty hC) - Real.exp (-lam)| =
        |Real.exp lam * deepHoleFrac k C (mrd_nonempty hC) - 1| := by
      calc Real.exp lam * |deepHoleFrac k C (mrd_nonempty hC) - Real.exp (-lam)|
          = |Real.exp lam| * |deepHoleFrac k C (mrd_nonempty hC) - Real.exp (-lam)| := by
              rw [abs_of_pos (Real.exp_pos lam)]
        _ = |Real.exp lam * (deepHoleFrac k C (mrd_nonempty hC) - Real.exp (-lam))| :=
              (abs_mul _ _).symm
        _ = |Real.exp lam * deepHoleFrac k C (mrd_nonempty hC) - 1| := by
              rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrhs : Real.exp lam * (etaR R / Real.exp lam) = etaR R :=
      mul_div_cancel₀ _ (ne_of_gt (Real.exp_pos lam))
    linarith [hmul, hLHS_eq, hrhs]
  have hcov : coveringRadius C (mrd_nonempty hC) = n - k := by
    apply le_antisymm (mrd_coveringRadius_le hC (le_of_lt hk))
    -- Since `|e^lam * p_C - 1| ≤ etaR R < 1`, we have `p_C > 0`, so some `A` has `distToCode C A = n - k`.
    have hp_pos : 0 < deepHoleFrac k C (mrd_nonempty hC) := by
      have h1 := (abs_le.mp hdeep_diff).1
      have h2 : 0 < Real.exp lam * deepHoleFrac k C (mrd_nonempty hC) := by linarith
      exact pos_of_mul_pos_right h2 (le_of_lt (Real.exp_pos lam))
    unfold deepHoleFrac at hp_pos
    have hcard_pos : 0 < (Finset.univ.filter (fun A : LinMap F n m =>
        distToCode C (mrd_nonempty hC) A = n - k)).card := by
      by_contra h0
      push Not at h0
      have h0' : (Finset.univ.filter (fun A : LinMap F n m =>
          distToCode C (mrd_nonempty hC) A = n - k)).card = 0 := Nat.le_zero.mp h0
      rw [h0', Nat.cast_zero, zero_div] at hp_pos
      exact lt_irrefl 0 hp_pos
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hcard_pos
    have hdistA := (Finset.mem_filter.mp hA).2
    rw [← hdistA]
    unfold coveringRadius
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ A))
  exact ⟨htv_bound, heta_lt, hcov, hdeep_diff⟩

end Theorem1

section Corollary1

/-- Triangle inequality for `tvDist`. -/
lemma tvDist_triangle {α : Type*} (p q r : α → ℝ)
    (hpq : Summable (fun x : α => |p x - q x|))
    (hqr : Summable (fun x : α => |q x - r x|)) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hle : ∀ x : α, |p x - r x| ≤ |p x - q x| + |q x - r x| := fun x => by
    have : p x - r x = (p x - q x) + (q x - r x) := by ring
    rw [this]; exact abs_add_le _ _
  have hpr : Summable (fun x : α => |p x - r x|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle (hpq.add hqr)
  rw [← Summable.tsum_add hpq hqr]
  exact Summable.tsum_le_tsum hle hpr (hpq.add hqr)

/-- Coupling bound for pushforwards of the same nonnegative summable measure `p` by two functions
`φ, ψ : α → β`: `tvDist (pushforward φ p) (pushforward ψ p) ≤ ∑'_{x : φ x ≠ ψ x} p x`. -/
lemma tvDist_pushforward_sub_le {α β : Type*} [DecidableEq β]
    (φ ψ : α → β) (p : α → ℝ) (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : Summable p) :
    tvDist (fun b => ∑' x : { x : α // φ x = b }, p x.1)
           (fun b => ∑' x : { x : α // ψ x = b }, p x.1) ≤
      ∑' x : { x : α // φ x ≠ ψ x }, p x.1 := by
  unfold tvDist
  have hfib_φ : ∀ b : β, Summable (fun x : { x : α // φ x = b } => p x.1) :=
    fun b => hp_sum.comp_injective Subtype.val_injective
  have hfib_ψ : ∀ b : β, Summable (fun x : { x : α // ψ x = b } => p x.1) :=
    fun b => hp_sum.comp_injective Subtype.val_injective
  -- Rewrite each fiber sum as `∑' x : α, if φ x = b then p x else 0`.
  have hrew_φ : ∀ b : β, (∑' x : { x : α // φ x = b }, p x.1) =
      ∑' x : α, if φ x = b then p x else 0 := fun b => tsum_subtype_eq_ite _ p
  have hrew_ψ : ∀ b : β, (∑' x : { x : α // ψ x = b }, p x.1) =
      ∑' x : α, if ψ x = b then p x else 0 := fun b => tsum_subtype_eq_ite _ p
  have hterm_b : ∀ b : β,
      |(∑' x : { x : α // φ x = b }, p x.1) - (∑' x : { x : α // ψ x = b }, p x.1)| ≤
        (∑' x : { x : α // φ x ≠ ψ x }, if φ x.1 = b then p x.1 else 0) +
        (∑' x : { x : α // φ x ≠ ψ x }, if ψ x.1 = b then p x.1 else 0) := by
    intro b
    rw [hrew_φ b, hrew_ψ b]
    have hs1 : Summable (fun x : α => if φ x = b then p x else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hp_nn x; exact le_rfl])
        (fun x => by split_ifs <;> [exact le_rfl; exact hp_nn x]) hp_sum
    have hs2 : Summable (fun x : α => if ψ x = b then p x else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hp_nn x; exact le_rfl])
        (fun x => by split_ifs <;> [exact le_rfl; exact hp_nn x]) hp_sum
    rw [← Summable.tsum_sub hs1 hs2]
    have hnorm : Summable (fun x : α => ‖(if φ x = b then p x else 0) - (if ψ x = b then p x else 0)‖) := by
      simp only [Real.norm_eq_abs]
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_) (hp_sum.add hp_sum)
      by_cases h1 : φ x = b <;> by_cases h2 : ψ x = b <;> simp [h1, h2, abs_of_nonneg (hp_nn x), hp_nn x]
    have hle1 : |∑' x : α, ((if φ x = b then p x else 0) - (if ψ x = b then p x else 0))| ≤
        ∑' x : α, |(if φ x = b then p x else 0) - (if ψ x = b then p x else 0)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    refine le_trans hle1 ?_
    have hsum_ne : Summable (fun x : { x : α // φ x ≠ ψ x } => p x.1) :=
      hp_sum.comp_injective Subtype.val_injective
    have hsA : Summable (fun x : { x : α // φ x ≠ ψ x } => if φ x.1 = b then p x.1 else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hp_nn x.1; exact le_rfl])
        (fun x => by split_ifs <;> [exact le_rfl; exact hp_nn x.1]) hsum_ne
    have hsB : Summable (fun x : { x : α // φ x ≠ ψ x } => if ψ x.1 = b then p x.1 else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hp_nn x.1; exact le_rfl])
        (fun x => by split_ifs <;> [exact le_rfl; exact hp_nn x.1]) hsum_ne
    rw [← Summable.tsum_add hsA hsB]
    rw [tsum_subtype_eq_ite (fun x : α => φ x ≠ ψ x)
      (fun x => (if φ x = b then p x else 0) + (if ψ x = b then p x else 0))]
    have hsR : Summable (fun x : α =>
        if φ x ≠ ψ x then (if φ x = b then p x else 0) + (if ψ x = b then p x else 0) else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> linarith [hp_nn x])
        (fun x => by split_ifs <;> linarith [hp_nn x]) (hp_sum.add hp_sum)
    refine Summable.tsum_le_tsum (fun x => ?_) (by simpa only [Real.norm_eq_abs] using hnorm) hsR
    by_cases h1 : φ x = b <;> by_cases h2 : ψ x = b
    · simp [h1, h2]
    · have hne : φ x ≠ ψ x := by rw [h1]; exact Ne.symm h2
      simp [h1, h2, hne, Ne.symm h2, abs_of_nonneg (hp_nn x)]
    · have hne : φ x ≠ ψ x := by rw [h2]; exact h1
      simp [h1, h2, hne, Ne.symm h1, abs_of_nonneg (hp_nn x)]
    · by_cases hne : φ x ≠ ψ x <;> simp [h1, h2, hne]
  -- Sum over `b : β`!
  have hsum_ne : Summable (fun x : { x : α // φ x ≠ ψ x } => p x.1) :=
    hp_sum.comp_injective Subtype.val_injective
  have htot : ∀ (g : α → β),
      HasSum (fun b : β => ∑' x : { x : α // φ x ≠ ψ x }, if g x.1 = b then p x.1 else 0)
        (∑' x : { x : α // φ x ≠ ψ x }, p x.1) := by
    intro g
    let e : { x : α // φ x ≠ ψ x } ≃ (b : β) × { x : { x : α // φ x ≠ ψ x } // g x.1 = b } :=
      { toFun := fun x => ⟨g x.1, ⟨x, rfl⟩⟩
        invFun := fun z => z.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl }
    have hs_sig : Summable (fun z : (b : β) × { x : { x : α // φ x ≠ ψ x } // g x.1 = b } => p z.2.1.1) :=
      hsum_ne.comp_injective e.symm.injective
    have h := hs_sig.hasSum.sigma (fun b => (hsum_ne.comp_injective Subtype.val_injective).hasSum)
    rw [← Equiv.tsum_eq e (fun z => p z.2.1.1)] at h
    convert h using 1
    funext b
    dsimp only [Function.comp_apply]
    exact (tsum_subtype_eq_ite (fun x : { x : α // φ x ≠ ψ x } => g x.1 = b) (fun x => p x.1)).symm
  have hR_hasSum := (htot φ).add (htot ψ)
  have hL_sum : Summable (fun b : β =>
      |(∑' x : { x : α // φ x = b }, p x.1) - (∑' x : { x : α // ψ x = b }, p x.1)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_b hR_hasSum.summable
  have hle := Summable.tsum_le_tsum hterm_b hL_sum hR_hasSum.summable
  rw [hR_hasSum.tsum_eq] at hle
  linarith

/-- Sum of independent Poisson variables over a finite index set `I` with rate `rate ≥ 0`
has law `poissonScalar (|I| * rate)`. -/
lemma tsum_poissonProb_sum_eq {I : Type*} [Fintype I] [DecidableEq I]
    (rate : ℝ) (hr : 0 ≤ rate) (j : ℕ) :
    (∑' x : { x : I → ℕ // (∑ i : I, x i) = j }, poissonProb rate x.1) =
      poissonScalar ((Fintype.card I : ℝ) * rate) j := by
  -- Prove by induction on `L : List I` (`L.Nodup`) that
  -- `∑' x : { x // (∀ i ∉ L, x i = 0) ∧ ∑ i ∈ L.toFinset, x i = j }, convList (L.map (poissonSingle rate)) x = poissonScalar (L.length * rate) j`.
  have hind : ∀ (L : List I), L.Nodup → ∀ j : ℕ,
      (∑' x : { x : I → ℕ // (∑ i ∈ L.toFinset, x i) = j },
        convList (L.map (poissonSingle rate)) x.1) =
      poissonScalar ((L.length : ℝ) * rate) j := by
    intro L hL
    induction L with
    | nil =>
      intro j
      simp only [List.map_nil, convList, List.toFinset_nil, Finset.sum_empty, List.length_nil,
        Nat.cast_zero, zero_mul, poissonScalar, neg_zero, Real.exp_zero, one_mul]
      by_cases hj : j = 0
      · subst hj
        have h1 : (∑' x : { x : I → ℕ // (0 : ℕ) = 0 }, delta (0 : I → ℕ) x.1) = 1 := by
          rw [tsum_eq_single (⟨0, rfl⟩ : { x : I → ℕ // (0 : ℕ) = 0 })]
          · simp [delta]
          · intro ⟨x, _⟩ hne
            have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
            simp [delta, hx0]
        simp [h1]
      · haveI : IsEmpty { x : I → ℕ // (0 : ℕ) = j } := ⟨fun ⟨_, h⟩ => hj h.symm⟩
        simp [hj]
    | cons a L ih =>
      obtain ⟨haL, hLn⟩ := List.nodup_cons.mp hL
      intro j
      rw [convList_poissonSingle rate (a :: L) hL]
      have hconvL := convList_poissonSingle rate L hLn
      -- Partition `{ x | x a + ∑ i ∈ L.toFinset, x i = j }` by `m = x a ∈ Finset.range (j + 1)`!
      let S_all : Set (I → ℕ) := { x | (∑ i ∈ (a :: L).toFinset, x i) = j }
      -- Actually, every term with `¬ ∀ i ∉ a :: L, x i = 0` is `0`, so restrict to `x` supported on `a :: L`!
      have hLHS_fin :
          (∑' x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j },
            if ∀ i : I, i ∉ a :: L → x.1 i = 0
            then ∏ i ∈ (a :: L).toFinset, Real.exp (-rate) * rate ^ (x.1 i) / (Nat.factorial (x.1 i) : ℝ)
            else 0) =
          ∑ m ∈ Finset.range (j + 1),
            (Real.exp (-rate) * rate ^ m / (Nat.factorial m : ℝ)) *
            (∑' y : { y : I → ℕ // (∑ i ∈ L.toFinset, y i) = j - m },
              if ∀ i : I, i ∉ L → y.1 i = 0
              then ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ (y.1 i) / (Nat.factorial (y.1 i) : ℝ)
              else 0) := by
        -- For each `m ≤ j`, let `e_m` send `y` (supported on `L` with sum `j - m`) to `Function.update y a m`.
        -- Better: rewrite the LHS as a finite sum over `m ∈ Finset.range (j + 1)` of fiber `x a = m`.
        have hsum_x : Summable (fun x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j } =>
            if ∀ i : I, i ∉ a :: L → x.1 i = 0
            then ∏ i ∈ (a :: L).toFinset, Real.exp (-rate) * rate ^ (x.1 i) / (Nat.factorial (x.1 i) : ℝ)
            else 0) := by
          -- Only finitely many `x` are nonzero (since `x i ≤ j` for `i ∈ a :: L` and `0` outside)!
          have hfin : Set.Finite (Function.support (fun x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j } =>
              if ∀ i : I, i ∉ a :: L → x.1 i = 0
              then ∏ i ∈ (a :: L).toFinset, Real.exp (-rate) * rate ^ (x.1 i) / (Nat.factorial (x.1 i) : ℝ)
              else 0)) := by
            have hsub : Function.support (fun x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j } =>
                if ∀ i : I, i ∉ a :: L → x.1 i = 0
                then ∏ i ∈ (a :: L).toFinset, Real.exp (-rate) * rate ^ (x.1 i) / (Nat.factorial (x.1 i) : ℝ)
                else 0) ⊆
                Subtype.val ⁻¹' { x : I → ℕ | ∀ i : I, x i ≤ j } := by
              intro ⟨x, hx⟩ hne
              simp only [Function.mem_support, ne_eq] at hne
              have hsupp : ∀ i : I, i ∉ a :: L → x i = 0 := by
                by_contra h; rw [if_neg h] at hne; exact hne rfl
              intro i
              by_cases hi : i ∈ a :: L
              · dsimp only; rw [← hx]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hi)
              · dsimp only; rw [hsupp i hi]; exact Nat.zero_le _
            refine Set.Finite.subset ?_ hsub
            refine Set.Finite.preimage (Subtype.val_injective.injOn) ?_
            have : { x : I → ℕ | ∀ i : I, x i ≤ j } =
                Set.pi Set.univ (fun _ : I => Set.Iic j) := by
              ext x; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const]
            rw [this]
            exact Set.Finite.pi fun _ => Set.finite_Iic j
          exact summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx =>
            by_contra fun hne => hx (hfin.mem_toFinset.mpr hne)
        -- Partition by `x.1 a ∈ Finset.range (j + 1)`!
        have hpart : ∀ x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j }, x.1 a ∈ Finset.range (j + 1) := by
          intro ⟨x, hx⟩
          rw [Finset.mem_range, Nat.lt_succ_iff]
          dsimp only; rw [← hx]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr List.mem_cons_self)
        let e : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j } ≃
            (m : Finset.range (j + 1)) ×
              { x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j } // x.1 a = m.1 } :=
          { toFun := fun x => ⟨⟨x.1 a, hpart x⟩, ⟨x, rfl⟩⟩
            invFun := fun z => z.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl }
        have hsig := (hsum_x.comp_injective e.symm.injective).hasSum.sigma
          (fun m => (hsum_x.comp_injective Subtype.val_injective).hasSum)
        rw [← Equiv.tsum_eq e _] at hsig
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at hsig
        rw [← hsig.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
        rw [Finset.sum_attach (Finset.range (j + 1)) (fun m =>
          ∑' x : { x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j } // x.1 a = m },
            if ∀ i : I, i ∉ a :: L → x.1.1 i = 0
            then ∏ i ∈ (a :: L).toFinset, Real.exp (-rate) * rate ^ (x.1.1 i) / (Nat.factorial (x.1.1 i) : ℝ)
            else 0)]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [← tsum_mul_left]
        -- Biject `{ x | ∑_{a::L} x = j ∧ x a = m }` with `{ y | ∑_L y = j - m }` (on the support where `y a = 0`)!
        let f : { y : I → ℕ // (∑ i ∈ L.toFinset, y i) = j - m } →
            { x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j } // x.1 a = m } := fun y =>
          ⟨⟨Function.update y.1 a m, by
            rw [List.toFinset_cons, Finset.sum_insert (by simpa using haL), Function.update_self]
            have hcongr : ∑ i ∈ L.toFinset, Function.update y.1 a m i = ∑ i ∈ L.toFinset, y.1 i :=
              Finset.sum_congr rfl fun i hi =>
                Function.update_of_ne (fun h : i = a => haL (h ▸ List.mem_toFinset.mp hi)) _ _
            rw [hcongr, y.2]; omega⟩, Function.update_self _ _ _⟩
        -- Actually, `f` is NOT injective on `y` with `y a ≠ 0`, so let's instead restrict both sides to `y a = 0`
        -- (note `y a = 0` is already forced by `∀ i ∉ L, y i = 0` since `a ∉ L`!).
        have hL_eq :
            (∑' x : { x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j } // x.1 a = m },
              if ∀ i : I, i ∉ a :: L → x.1.1 i = 0
              then ∏ i ∈ (a :: L).toFinset, Real.exp (-rate) * rate ^ (x.1.1 i) / (Nat.factorial (x.1.1 i) : ℝ)
              else 0) =
            ∑' y : { y : I → ℕ // (∑ i ∈ L.toFinset, y i) = j - m ∧ y a = 0 },
              (Real.exp (-rate) * rate ^ m / (Nat.factorial m : ℝ)) *
              (if ∀ i : I, i ∉ L → y.1 i = 0
               then ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ (y.1 i) / (Nat.factorial (y.1 i) : ℝ)
               else 0) := by
          let e' : { y : I → ℕ // (∑ i ∈ L.toFinset, y i) = j - m ∧ y a = 0 } ≃
              { x : { x : I → ℕ // (∑ i ∈ (a :: L).toFinset, x i) = j } // x.1 a = m } :=
            { toFun := fun y => f ⟨y.1, y.2.1⟩
              invFun := fun x => ⟨Function.update x.1.1 a 0, by
                refine ⟨?_, Function.update_self _ _ _⟩
                have hcongr : ∑ i ∈ L.toFinset, Function.update x.1.1 a 0 i = ∑ i ∈ L.toFinset, x.1.1 i :=
                  Finset.sum_congr rfl fun i hi =>
                    Function.update_of_ne (fun h : i = a => haL (h ▸ List.mem_toFinset.mp hi)) _ _
                have hsum_ins : ∀ g : I → ℕ, ∑ i ∈ (a :: L).toFinset, g i = g a + ∑ i ∈ L.toFinset, g i :=
                  fun g => by rw [List.toFinset_cons, Finset.sum_insert (by simpa using haL)]
                have hxsum : ∑ i ∈ (a :: L).toFinset, x.1.1 i = j := x.1.2
                have hxa : x.1.1 a = m := x.2
                have hsplit_x := hsum_ins x.1.1
                rw [hcongr]; omega⟩
              left_inv := fun y => by
                apply Subtype.ext; funext i
                by_cases h : i = a
                · subst h; simp [f, y.2.2]
                · simp [f, h]
              right_inv := fun x => by
                apply Subtype.ext; apply Subtype.ext; funext i
                by_cases h : i = a
                · subst h; simp [f, x.2]
                · simp [f, h] }
          rw [← Equiv.tsum_eq e']
          congr 1; funext y
          have hiff : (∀ i : I, i ∉ a :: L → Function.update y.1 a m i = 0) ↔
              (∀ i : I, i ∉ L → y.1 i = 0) := by
            constructor
            · intro h i hi
              by_cases hia : i = a
              · subst hia; exact y.2.2
              · have := h i (by simp [hia, hi])
                simpa [Function.update_of_ne hia] using this
            · intro h i hi
              have hia : i ≠ a := fun heq => hi (heq ▸ List.mem_cons_self)
              have hiL : i ∉ L := fun hmem => hi (List.mem_cons_of_mem a hmem)
              simpa [Function.update_of_ne hia] using h i hiL
          by_cases hc : ∀ i : I, i ∉ L → y.1 i = 0
          · dsimp only [e', f, Equiv.coe_fn_mk]
            rw [if_pos (hiff.mpr hc), if_pos hc]
            have hprod_ins :
                ∏ i ∈ (a :: L).toFinset,
                  Real.exp (-rate) * rate ^ (Function.update y.1 a m i) / (Nat.factorial (Function.update y.1 a m i) : ℝ) =
                (Real.exp (-rate) * rate ^ m / (Nat.factorial m : ℝ)) *
                ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ (y.1 i) / (Nat.factorial (y.1 i) : ℝ) := by
              rw [List.toFinset_cons, Finset.prod_insert (by simpa using haL), Function.update_self]
              congr 1
              refine Finset.prod_congr rfl fun i hi => ?_
              have hia : i ≠ a := fun h => haL (h ▸ List.mem_toFinset.mp hi)
              simp [Function.update_of_ne hia]
            exact hprod_ins
          · dsimp only [e', f, Equiv.coe_fn_mk]
            rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]
        rw [hL_eq]
        -- Drop the redundant `y a = 0` condition on the RHS since `a ∉ L` makes `y a ≠ 0` terms equal `0`!
        let incl : { y : I → ℕ // (∑ i ∈ L.toFinset, y i) = j - m ∧ y a = 0 } →
            { y : I → ℕ // (∑ i ∈ L.toFinset, y i) = j - m } := fun y => ⟨y.1, y.2.1⟩
        have hincl : Function.Injective incl := fun y₁ y₂ h => Subtype.ext (Subtype.mk.inj h)
        let G : { y : I → ℕ // (∑ i ∈ L.toFinset, y i) = j - m } → ℝ := fun y =>
          (Real.exp (-rate) * rate ^ m / (Nat.factorial m : ℝ)) *
            (if ∀ i : I, i ∉ L → y.1 i = 0
             then ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ (y.1 i) / (Nat.factorial (y.1 i) : ℝ)
             else 0)
        exact Function.Injective.tsum_eq (f := G) hincl (fun y hy => by
          have hya : y.1 a = 0 := by
            by_contra hne
            apply hy
            have hnot : ¬ (∀ i : I, i ∉ L → y.1 i = 0) := fun h => hne (h a haL)
            show (Real.exp (-rate) * rate ^ m / (Nat.factorial m : ℝ)) *
              (if ∀ i : I, i ∉ L → y.1 i = 0
               then ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ (y.1 i) / (Nat.factorial (y.1 i) : ℝ)
               else 0) = 0
            rw [if_neg hnot, mul_zero]
          exact ⟨⟨y.1, y.2, hya⟩, rfl⟩)
      trans (∑ m ∈ Finset.range (j + 1),
            (Real.exp (-rate) * rate ^ m / (Nat.factorial m : ℝ)) *
              (∑' y : { y : I → ℕ // (∑ i ∈ L.toFinset, y i) = j - m },
                if ∀ i : I, i ∉ L → y.1 i = 0
                then ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ (y.1 i) / (Nat.factorial (y.1 i) : ℝ)
                else 0))
      · rw [← hLHS_fin]
        congr 1; ext x; dsimp only; split_ifs
        · exact Finset.prod_congr (by ext i; simp) (fun _ _ => rfl)
        · rfl
      -- Apply IH to each inner sum!
      have hterm : ∀ m ∈ Finset.range (j + 1),
          (Real.exp (-rate) * rate ^ m / (Nat.factorial m : ℝ)) *
            (∑' y : { y : I → ℕ // (∑ i ∈ L.toFinset, y i) = j - m },
              if ∀ i : I, i ∉ L → y.1 i = 0
              then ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ (y.1 i) / (Nat.factorial (y.1 i) : ℝ)
              else 0) =
          (Real.exp (-rate) * rate ^ m / (Nat.factorial m : ℝ)) *
            poissonScalar ((L.length : ℝ) * rate) (j - m) := fun m _ => by
        congr 1
        rw [← ih hLn (j - m), hconvL]
        congr 1; ext y; dsimp only; split_ifs
        · exact Finset.prod_congr (by ext i; simp) (fun _ _ => rfl)
        · rfl
      rw [Finset.sum_congr rfl hterm]
      -- Vandermonde / binomial sum!
      unfold poissonScalar
      have hexp : Real.exp (-(((a :: L).length : ℝ) * rate)) =
          Real.exp (-rate) * Real.exp (-((L.length : ℝ) * rate)) := by
        rw [← Real.exp_add]; congr 1; simp; ring
      have hadd_rate : ((a :: L).length : ℝ) * rate = rate + (L.length : ℝ) * rate := by
        simp; ring
      rw [hexp, hadd_rate, add_pow]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch : (Nat.choose j m : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial (j - m) : ℝ) =
          (Nat.factorial j : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
      have hf1 : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf2 : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf3 : (Nat.factorial (j - m) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp [hf1, hf2, hf3]
      rw [← hch]; ring
  let L : List I := (Finset.univ : Finset I).toList
  have hLn : L.Nodup := Finset.nodup_toList _
  have hLfin : L.toFinset = Finset.univ := by ext i; simp [L]
  have hLlen : L.length = Fintype.card I := by simp [L]
  have hconv : convList (L.map (poissonSingle rate)) = poissonProb rate := by
    rw [convList_poissonSingle rate L hLn]
    ext x
    have hall : ∀ j : I, j ∉ L → x j = 0 :=
      fun j hj => absurd (Finset.mem_toList.mpr (Finset.mem_univ j)) hj
    rw [if_pos hall]
    unfold poissonProb
    refine Finset.prod_congr (by ext i; simp [L]) (fun _ _ => rfl)
  have h := hind L hLn j
  rw [hconv, hLlen] at h
  rw [← h]
  let eL : { x : I → ℕ // (∑ i : I, x i) = j } ≃ { x : I → ℕ // (∑ i ∈ L.toFinset, x i) = j } :=
    { toFun := fun x => ⟨x.1, by simpa [hLfin] using x.2⟩
      invFun := fun x => ⟨x.1, by simpa [hLfin] using x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Equiv.tsum_eq eL (fun x => poissonProb rate x.1)

/-- Total mass of `poissonProb rate` is `1` when `0 ≤ rate`. -/
lemma tsum_poissonProb_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    (rate : ℝ) (hr : 0 ≤ rate) :
    (∑' x : I → ℕ, poissonProb rate x) = 1 := by
  have hsum : Summable (poissonProb (I := I) rate) :=
    Summable.of_abs (summable_poissonProb (I := I) rate hr)
  let e : (I → ℕ) ≃ (j : ℕ) × { x : I → ℕ // (∑ i : I, x i) = j } :=
    { toFun := fun x => ⟨∑ i : I, x i, ⟨x, rfl⟩⟩
      invFun := fun z => z.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl }
  have hsig := (hsum.comp_injective e.symm.injective).hasSum.sigma
    (fun j => (hsum.comp_injective Subtype.val_injective).hasSum)
  simp only [Function.comp_apply] at hsig
  change HasSum (fun j => ∑' b : { x : I → ℕ // (∑ i : I, x i) = j }, poissonProb rate b.1)
    (∑' z : (j : ℕ) × { x : I → ℕ // (∑ i : I, x i) = j }, poissonProb rate z.2.1) at hsig
  rw [← Equiv.tsum_eq e (fun z => poissonProb rate z.2.1)] at hsig
  have hsig' : HasSum (fun j => ∑' b : { x : I → ℕ // (∑ i : I, x i) = j }, poissonProb rate b.1)
      (∑' x : I → ℕ, poissonProb rate x) := hsig
  rw [← hsig'.tsum_eq]
  have htsum_eq : ∀ j : ℕ,
      (∑' x : { x : I → ℕ // (∑ i : I, x i) = j }, poissonProb rate x.1) =
      poissonScalar ((Fintype.card I : ℝ) * rate) j := fun j => tsum_poissonProb_sum_eq rate hr j
  simp_rw [htsum_eq]
  unfold poissonScalar
  have hexp : HasSum (fun j : ℕ => ((Fintype.card I : ℝ) * rate) ^ j / (Nat.factorial j : ℝ))
      (Real.exp ((Fintype.card I : ℝ) * rate)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) _
  have hmul := hexp.mul_left (Real.exp (-((Fintype.card I : ℝ) * rate)))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  convert hmul.tsum_eq using 1
  congr 1; funext j; ring

/-- For independent `Pois(rate)` coordinates on `A × B` and any `b₀ : B`, the probability that
the `b₀`-slice sum `∑ a : A, x (a, b₀)` is at least `2` is at most `(|A| * rate)^2 / 2`. -/
lemma poissonProb_slice_ge_two_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (rate : ℝ) (hr : 0 ≤ rate) (b₀ : B) :
    (∑' x : (A × B) → ℕ, if 2 ≤ ∑ a : A, x (a, b₀) then poissonProb rate x else 0) ≤
      ((Fintype.card A : ℝ) * rate) ^ 2 / 2 := by
  let I₂ := A × { b : B // b ≠ b₀ }
  let eI : ((A × B) → ℕ) ≃ ((A → ℕ) × (I₂ → ℕ)) :=
    { toFun := fun x => (fun a => x (a, b₀), fun p => x (p.1, p.2.1))
      invFun := fun y p => if h : p.2 = b₀ then y.1 p.1 else y.2 (p.1, ⟨p.2, h⟩)
      left_inv := fun x => by funext ⟨a, b⟩; by_cases h : b = b₀ <;> simp [h]
      right_inv := fun ⟨y₁, y₂⟩ => Prod.ext (funext fun _ => by simp) (funext fun p => by simp [p.2.2]) }
  have hfactor : ∀ y : (A → ℕ) × (I₂ → ℕ),
      poissonProb rate (eI.symm y) = poissonProb rate y.1 * poissonProb rate y.2 := by
    intro ⟨y₁, y₂⟩
    unfold poissonProb
    rw [Fintype.prod_prod_type_right]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      simp [eI]
    · rw [Fintype.prod_prod_type_right]
      refine Finset.prod_bij (fun b hb => ⟨b, (Finset.mem_erase.mp hb).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨b, hb⟩ _ => ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, rfl⟩) ?_
      intro b hb
      have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
      refine Finset.prod_congr rfl fun a _ => ?_
      simp [eI, hne]
  rw [← Equiv.tsum_eq eI.symm]
  have hrew : ∀ y : (A → ℕ) × (I₂ → ℕ),
      (if 2 ≤ ∑ a : A, eI.symm y (a, b₀) then poissonProb rate (eI.symm y) else 0) =
      (if 2 ≤ ∑ a : A, y.1 a then poissonProb rate y.1 else 0) * poissonProb rate y.2 := fun y => by
    rw [hfactor y]
    have hsum_eq : ∑ a : A, eI.symm y (a, b₀) = ∑ a : A, y.1 a :=
      Finset.sum_congr rfl fun a _ => by simp [eI]
    rw [hsum_eq]
    split_ifs <;> ring
  simp_rw [hrew]
  have hP1_nn : ∀ y₁ : A → ℕ, 0 ≤ poissonProb rate y₁ := fun _ =>
    Finset.prod_nonneg fun _ _ => by positivity
  have hP2_nn : ∀ y₂ : I₂ → ℕ, 0 ≤ poissonProb rate y₂ := fun _ =>
    Finset.prod_nonneg fun _ _ => by positivity
  have hP1_sum : Summable (poissonProb (I := A) rate) :=
    Summable.of_abs (summable_poissonProb rate hr)
  have hs1 : Summable (fun y₁ : A → ℕ => if 2 ≤ ∑ a : A, y₁ a then poissonProb rate y₁ else 0) :=
    Summable.of_nonneg_of_le (fun y₁ => by split_ifs <;> [exact hP1_nn y₁; exact le_rfl])
      (fun y₁ => by split_ifs <;> [exact le_rfl; exact hP1_nn y₁]) hP1_sum
  have hs2 : Summable (poissonProb (I := I₂) rate) :=
    Summable.of_abs (summable_poissonProb rate hr)
  have hmul_tsum := tsum_mul_tsum_of_summable_norm
    (f := fun y₁ : A → ℕ => if 2 ≤ ∑ a : A, y₁ a then poissonProb rate y₁ else 0)
    (g := poissonProb (I := I₂) rate)
    (by convert hs1 using 1; ext y₁; rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> [exact hP1_nn y₁; exact le_rfl])])
    (by convert hs2 using 1; ext y₂; rw [Real.norm_eq_abs, abs_of_nonneg (hP2_nn y₂)])
  rw [← hmul_tsum]
  rw [tsum_poissonProb_eq_one rate hr, mul_one]
  have htot1 := tsum_poissonProb_eq_one (I := A) rate hr
  have hs0 : Summable (fun y₁ : A → ℕ => if (∑ a : A, y₁ a) = 0 then poissonProb rate y₁ else 0) :=
    Summable.of_nonneg_of_le (fun y₁ => by split_ifs <;> [exact hP1_nn y₁; exact le_rfl])
      (fun y₁ => by split_ifs <;> [exact le_rfl; exact hP1_nn y₁]) hP1_sum
  have hs1' : Summable (fun y₁ : A → ℕ => if (∑ a : A, y₁ a) = 1 then poissonProb rate y₁ else 0) :=
    Summable.of_nonneg_of_le (fun y₁ => by split_ifs <;> [exact hP1_nn y₁; exact le_rfl])
      (fun y₁ => by split_ifs <;> [exact le_rfl; exact hP1_nn y₁]) hP1_sum
  have hadd3 : ∀ y₁ : A → ℕ,
      (if 2 ≤ ∑ a : A, y₁ a then poissonProb rate y₁ else 0) +
      (if (∑ a : A, y₁ a) = 0 then poissonProb rate y₁ else 0) +
      (if (∑ a : A, y₁ a) = 1 then poissonProb rate y₁ else 0) = poissonProb rate y₁ := by
    intro y₁
    rcases lt_trichotomy (∑ a : A, y₁ a) 1 with h0 | h1 | h2
    · have : ∑ a : A, y₁ a = 0 := by omega
      simp [this]
    · simp [h1]
    · have hge2 : 2 ≤ ∑ a : A, y₁ a := h2
      have hne0 : (∑ a : A, y₁ a) ≠ 0 := by omega
      have hne1 : (∑ a : A, y₁ a) ≠ 1 := by omega
      simp [hge2, hne0, hne1]
  have hsum_eq : (∑' y₁ : A → ℕ, if 2 ≤ ∑ a : A, y₁ a then poissonProb rate y₁ else 0) +
      (∑' y₁ : A → ℕ, if (∑ a : A, y₁ a) = 0 then poissonProb rate y₁ else 0) +
      (∑' y₁ : A → ℕ, if (∑ a : A, y₁ a) = 1 then poissonProb rate y₁ else 0) = 1 := by
    rw [← hs1.tsum_add hs0, ← (hs1.add hs0).tsum_add hs1']
    simp_rw [hadd3]
    exact htot1
  have h0_eq : (∑' y₁ : A → ℕ, if (∑ a : A, y₁ a) = 0 then poissonProb rate y₁ else 0) =
      poissonScalar ((Fintype.card A : ℝ) * rate) 0 := by
    rw [← tsum_subtype_eq_ite]; exact tsum_poissonProb_sum_eq rate hr 0
  have h1_eq : (∑' y₁ : A → ℕ, if (∑ a : A, y₁ a) = 1 then poissonProb rate y₁ else 0) =
      poissonScalar ((Fintype.card A : ℝ) * rate) 1 := by
    rw [← tsum_subtype_eq_ite]; exact tsum_poissonProb_sum_eq rate hr 1
  have hsplit : (∑' y₁ : A → ℕ, if 2 ≤ ∑ a : A, y₁ a then poissonProb rate y₁ else 0) =
      1 - Real.exp (-((Fintype.card A : ℝ) * rate)) * (1 + (Fintype.card A : ℝ) * rate) := by
    rw [h0_eq, h1_eq] at hsum_eq
    unfold poissonScalar at hsum_eq
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_one,
      Nat.factorial_one] at hsum_eq
    linarith
  rw [hsplit]
  exact one_sub_exp_mul_one_add_le (by positivity)

set_option maxHeartbeats 600000 in
open scoped Classical in
/-- **Corollary 1** (`cor:list`): Under the hypotheses of Theorem 1, the list size
`L(A) = |{B ∈ C : rank(A - B) ≤ n - t}|` satisfies
`d_TV(L(A), J) ≤ e^{-λ} η_R + λ^2 / (2 Q^k)`, where `J ~ Pois(λ)`. -/
theorem corollary1_list_size {n m k : ℕ} {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (hk1 : 1 ≤ k) (hk : k < n)
    (hR : 12 ≤ n / (2 * (k + 1)))
    (hlam : lambdaParam F n m (k + 1) ≤ (n / (2 * (k + 1)) : ℕ) / 8) :
    let t := k + 1
    let R := n / (2 * t)
    let lam := lambdaParam F n m t
    tvDist (lawListSize t C) (poissonScalar lam) ≤
      Real.exp (-lam) * etaR R + lam ^ 2 / (2 * ((Fintype.card F : ℝ) ^ m) ^ k) := by
  intro t R lam
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hQ_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hQk_pos : (0 : ℝ) < ((q : ℝ) ^ m) ^ k := pow_pos hQ_pos k
  have hlam_nn : 0 ≤ lam := by unfold lam lambdaParam; positivity
  let I := PairIndex t C
  let rate : ℝ := 1 / (((q : ℝ) ^ m) ^ t)
  have hrate_nn : 0 ≤ rate := by positivity
  -- Define `φ x = #{B ∈ C | ∃ U, 0 < x (U, B)}` and `ψ x = ∑ i, x i`.
  let φ : (I → ℕ) → ℕ := fun x =>
    (Finset.univ.filter (fun B : { B : LinMap F n m // B ∈ C } =>
      ∃ U : Grassmannian F n t, 0 < x (U, B))).card
  let ψ : (I → ℕ) → ℕ := fun x => ∑ i : I, x i
  -- Step 1: Pushforward of `lawX (t := t) C` by `φ` is `lawListSize t C`!
  have hpush_X : (fun b : ℕ => ∑' x : { x : I → ℕ // φ x = b }, lawX (t := t) C x.1) = lawListSize t C := by
    funext b
    -- `lawX (t := t) C` is supported on the finite image of `agreementProcess C`.
    have hφ_agree : ∀ A : LinMap F n m, φ (agreementProcess C A) = listSize t C A := by
      intro A
      unfold φ listSize
      refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_filter] at hB ⊢
        refine ⟨B.2, ?_⟩
        obtain ⟨U, hU⟩ := hB.2
        have hag : A.domRestrict U.1 = B.1.domRestrict U.1 := by
          dsimp only [agreementProcess] at hU
          by_cases h : A.domRestrict U.1 = B.1.domRestrict U.1
          · exact h
          · simp [h] at hU
        exact (mapRank_sub_le_iff_exists_grassmannian hk A B.1).mpr ⟨U, hag⟩
      · intro B₁ _ B₂ _ h; exact Subtype.ext h
      · intro B hB
        rw [Finset.mem_filter] at hB
        obtain ⟨U, hag⟩ := (mapRank_sub_le_iff_exists_grassmannian hk A B).mp hB.2
        refine ⟨⟨B, hB.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, U, ?_⟩, rfl⟩
        dsimp only [agreementProcess]; rw [if_pos hag]; exact Nat.one_pos
    have hfin : Set.Finite (Function.support (fun x : { x : I → ℕ // φ x = b } => lawX (t := t) C x.1)) := by
      have hsub : Function.support (fun x : { x : I → ℕ // φ x = b } => lawX (t := t) C x.1) ⊆
          Subtype.val ⁻¹' (Set.range (agreementProcess (t := t) C)) := by
        intro ⟨x, _⟩ hne
        simp only [Function.mem_support, ne_eq, lawX] at hne
        have hcard : 0 < (Finset.univ.filter (fun A : LinMap F n m => agreementProcess C A = x)).card := by
          by_contra h0
          push Not at h0
          rw [Nat.le_zero.mp h0, Nat.cast_zero, zero_div] at hne
          exact hne rfl
        obtain ⟨A, hA⟩ := Finset.card_pos.mp hcard
        exact ⟨A, (Finset.mem_filter.mp hA).2⟩
      exact (Set.finite_range _).preimage Subtype.val_injective.injOn |>.subset hsub
    let Sfin : Finset { x : I → ℕ // φ x = b } := hfin.toFinset
    rw [tsum_eq_sum (s := Sfin) (fun x hx => by
      by_contra hne; exact hx (hfin.mem_toFinset.mpr hne))]
    have hlawX_sum : ∑ x ∈ Sfin, lawX (t := t) C x.1 =
        (∑ x ∈ Sfin, ((Finset.univ.filter (fun A : LinMap F n m => agreementProcess C A = x.1)).card : ℝ)) /
          (Fintype.card (LinMap F n m) : ℝ) := by
      rw [Finset.sum_div]; rfl
    rw [hlawX_sum]
    unfold lawListSize
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, hxb⟩, _, rfl⟩; rw [← hxb, hφ_agree]
      · intro hAb
        refine ⟨⟨agreementProcess C A, by rw [hφ_agree, hAb]⟩, ?_, rfl⟩
        dsimp only [Sfin]
        rw [hfin.mem_toFinset]
        simp only [Function.mem_support, ne_eq, lawX]
        have hpos : 0 < (Finset.univ.filter (fun A' : LinMap F n m =>
            agreementProcess (t := t) C A' = agreementProcess (t := t) C A)).card :=
          Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hhom_pos : (0 : ℝ) < Fintype.card (LinMap F n m) := by exact_mod_cast Fintype.card_pos
        exact ne_of_gt (div_pos (by exact_mod_cast hpos) hhom_pos)
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (Subtype.ext (e1.symm.trans e2))
  -- Step 2: Pushforward of `lawY (t := t) C` by `ψ` is `poissonScalar lam`!
  have hpush_Y_ψ : (fun b : ℕ => ∑' x : { x : I → ℕ // ψ x = b }, lawY (t := t) C x.1) = poissonScalar lam := by
    funext b
    dsimp only [lawY, ψ]
    rw [← rate_eq_inv_pow (q := q) (m := m) (t := t)]
    rw [tsum_poissonProb_sum_eq rate hrate_nn b]
    have hI_rate : (Fintype.card I : ℝ) * rate = lam := by
      dsimp only [I, rate, lam]; rw [mul_one_div]; exact card_pairIndex_div_Q_pow hC
    rw [hI_rate]
  -- Step 3: Triangle inequality + data processing + coupling bound!
  have hX_sum : Summable (fun x : I → ℕ => |lawX (t := t) C x|) := by
    have hfin : Set.Finite (Function.support (fun x : I → ℕ => |lawX (t := t) C x|)) := by
      refine (Set.finite_range (agreementProcess (t := t) C)).subset fun x hx => ?_
      simp only [Function.mem_support, ne_eq, abs_eq_zero, lawX] at hx
      have hcard : 0 < (Finset.univ.filter (fun A : LinMap F n m => agreementProcess C A = x)).card := by
        by_contra h0; push Not at h0
        rw [Nat.le_zero.mp h0, Nat.cast_zero, zero_div] at hx; exact hx rfl
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hcard
      exact ⟨A, (Finset.mem_filter.mp hA).2⟩
    exact summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx =>
      by_contra fun hne => hx (hfin.mem_toFinset.mpr hne)
  have hY_sum_abs : Summable (fun x : I → ℕ => |lawY (t := t) C x|) := by
    unfold lawY; rw [← rate_eq_inv_pow (q := q) (m := m) (t := t)]; exact summable_poissonProb rate hrate_nn
  have hY_nn : ∀ x : I → ℕ, 0 ≤ lawY (t := t) C x := fun x => by
    unfold lawY poissonProb
    exact Finset.prod_nonneg fun _ _ => by positivity
  have hY_sum : Summable (lawY (t := t) C) := Summable.of_abs hY_sum_abs
  have hXY_sum : Summable (fun x : I → ℕ => |lawX (t := t) C x - lawY (t := t) C x|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => abs_sub _ _) (hX_sum.add hY_sum_abs)
  have hdp := tvDist_pushforward_le φ (lawX (t := t) C) (lawY (t := t) C) hXY_sum
  rw [hpush_X] at hdp
  have hcoup := tvDist_pushforward_sub_le φ ψ (lawY (t := t) C) hY_nn hY_sum
  rw [hpush_Y_ψ] at hcoup
  have hp1_sum : Summable (fun b : ℕ =>
      |lawListSize t C b - ∑' x : { x : I → ℕ // φ x = b }, lawY (t := t) C x.1|) := by
    -- Follows from `hXY_sum` via `e`!
    have hfib_sum : ∀ b : ℕ, Summable (fun x : { x : I → ℕ // φ x = b } => |lawX (t := t) C x.1 - lawY (t := t) C x.1|) :=
      fun b => hXY_sum.comp_injective Subtype.val_injective
    let e : (I → ℕ) ≃ (b : ℕ) × { x : I → ℕ // φ x = b } :=
      { toFun := fun x => ⟨φ x, ⟨x, rfl⟩⟩
        invFun := fun z => z.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl }
    have houter := (hXY_sum.comp_injective e.symm.injective).hasSum.sigma (fun b => (hfib_sum b).hasSum)
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun b => ?_) houter.summable
    rw [← hpush_X]
    dsimp only
    have hX_fib : Summable (fun x : { x : I → ℕ // φ x = b } => lawX (t := t) C x.1) :=
      (Summable.of_abs hX_sum).comp_injective Subtype.val_injective
    have hY_fib : Summable (fun x : { x : I → ℕ // φ x = b } => lawY (t := t) C x.1) :=
      hY_sum.comp_injective Subtype.val_injective
    rw [← Summable.tsum_sub hX_fib hY_fib]
    have hnorm : Summable (fun x : { x : I → ℕ // φ x = b } => ‖lawX (t := t) C x.1 - lawY (t := t) C x.1‖) := by
      convert hfib_sum b using 1
    have hle := norm_tsum_le_tsum_norm hnorm
    rwa [Real.norm_eq_abs] at hle
  have hp2_sum : Summable (fun b : ℕ =>
      |(∑' x : { x : I → ℕ // φ x = b }, lawY (t := t) C x.1) - poissonScalar lam b|) := by
    have h1 : Summable (fun b : ℕ => ∑' x : { x : I → ℕ // φ x = b }, lawY (t := t) C x.1) := by
      let e : (I → ℕ) ≃ (b : ℕ) × { x : I → ℕ // φ x = b } :=
        { toFun := fun x => ⟨φ x, ⟨x, rfl⟩⟩
          invFun := fun z => z.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl }
      exact ((hY_sum.comp_injective e.symm.injective).hasSum.sigma
        (fun b => (hY_sum.comp_injective Subtype.val_injective).hasSum)).summable
    have h2 : Summable (poissonScalar lam) := by
      have h := (Real.summable_pow_div_factorial lam).mul_left (Real.exp (-lam))
      convert h using 1; ext j; unfold poissonScalar; ring
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun b => ?_) (h1.add h2)
    have hnn1 : 0 ≤ ∑' x : { x : I → ℕ // φ x = b }, lawY (t := t) C x.1 := tsum_nonneg fun x => hY_nn x.1
    have hnn2 : 0 ≤ poissonScalar lam b := by unfold poissonScalar; positivity
    exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2])
  have htri := tvDist_triangle (lawListSize t C)
    (fun b => ∑' x : { x : I → ℕ // φ x = b }, lawY (t := t) C x.1) (poissonScalar lam) hp1_sum hp2_sum
  have hthm1 := (theorem1_agreement_law hC hk1 hk hR hlam).1
  -- Step 4: Bound `∑'_{x : φ x ≠ ψ x} lawY (t := t) C x ≤ lam^2 / (2 * Q^k)`!
  have hne_bound : (∑' x : { x : I → ℕ // φ x ≠ ψ x }, lawY (t := t) C x.1) ≤
      lam ^ 2 / (2 * ((q : ℝ) ^ m) ^ k) := by
    -- If `φ x ≠ ψ x`, then `∃ B, 2 ≤ ∑ U, x (U, B)`.
    have hbad : ∀ x : I → ℕ, φ x ≠ ψ x →
        ∃ B : { B : LinMap F n m // B ∈ C }, 2 ≤ ∑ U : Grassmannian F n t, x (U, B) := by
      intro x hne
      by_contra hall
      push Not at hall
      apply hne
      dsimp only [φ, ψ]
      rw [Fintype.sum_prod_type_right]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hle1 : ∑ U : Grassmannian F n t, x (U, B) ≤ 1 := Nat.lt_succ_iff.mp (hall B)
      by_cases hex : ∃ U : Grassmannian F n t, 0 < x (U, B)
      · rw [if_pos hex]
        obtain ⟨U₀, hU₀⟩ := hex
        have hge1 : 1 ≤ ∑ U : Grassmannian F n t, x (U, B) :=
          le_trans hU₀ (Finset.single_le_sum (f := fun U => x (U, B)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ U₀))
        omega
      · rw [if_neg hex]
        push Not at hex
        have h0 : ∀ U : Grassmannian F n t, x (U, B) = 0 := fun U => Nat.le_zero.mp (hex U)
        simp [h0]
    -- Union bound over `B : { B // B ∈ C }`:
    have hpt_le : ∀ x : I → ℕ,
        (if φ x ≠ ψ x then lawY (t := t) C x else 0) ≤
        ∑ B : { B : LinMap F n m // B ∈ C },
          if 2 ≤ ∑ U : Grassmannian F n t, x (U, B) then lawY (t := t) C x else 0 := by
      intro x
      by_cases hne : φ x ≠ ψ x
      · rw [if_pos hne]
        obtain ⟨B₀, hB₀⟩ := hbad x hne
        calc lawY (t := t) C x
            = (if 2 ≤ ∑ U : Grassmannian F n t, x (U, B₀) then lawY (t := t) C x else 0) :=
              (if_pos hB₀).symm
          _ ≤ ∑ B : { B : LinMap F n m // B ∈ C },
                if 2 ≤ ∑ U : Grassmannian F n t, x (U, B) then lawY (t := t) C x else 0 :=
              Finset.single_le_sum
                (f := fun B : { B : LinMap F n m // B ∈ C } =>
                  if 2 ≤ ∑ U : Grassmannian F n t, x (U, B) then lawY (t := t) C x else 0)
                (fun B _ => by split_ifs <;> [exact hY_nn x; exact le_rfl])
                (Finset.mem_univ B₀)
      · rw [if_neg hne]
        exact Finset.sum_nonneg fun B _ => by split_ifs <;> [exact hY_nn x; exact le_rfl]
    have hsL : Summable (fun x : I → ℕ => if φ x ≠ ψ x then lawY (t := t) C x else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hY_nn x; exact le_rfl])
        (fun x => by split_ifs <;> [exact le_rfl; exact hY_nn x]) hY_sum
    have hsB : ∀ B : { B : LinMap F n m // B ∈ C },
        Summable (fun x : I → ℕ => if 2 ≤ ∑ U : Grassmannian F n t, x (U, B) then lawY (t := t) C x else 0) :=
      fun B => Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hY_nn x; exact le_rfl])
        (fun x => by split_ifs <;> [exact le_rfl; exact hY_nn x]) hY_sum
    have hunion : (∑' x : { x : I → ℕ // φ x ≠ ψ x }, lawY (t := t) C x.1) ≤
        ∑ B : { B : LinMap F n m // B ∈ C },
          ∑' x : I → ℕ, if 2 ≤ ∑ U : Grassmannian F n t, x (U, B) then lawY (t := t) C x else 0 := by
      rw [tsum_subtype_eq_ite (fun x : I → ℕ => φ x ≠ ψ x) (lawY (t := t) C)]
      rw [← Summable.tsum_finsetSum (fun B _ => hsB B)]
      exact Summable.tsum_le_tsum hpt_le hsL (summable_sum fun B _ => hsB B)
    -- For each fixed `B₀`, the marginal of `∑ U, x (U, B₀)` is `Pois(μ)` where `μ = lam / Q^k`!
    let μ : ℝ := lam / (((q : ℝ) ^ m) ^ k)
    have hμ_nn : 0 ≤ μ := by positivity
    have hμ_eq : (Fintype.card (Grassmannian F n t) : ℝ) * rate = μ := by
      dsimp only [μ, lam, lambdaParam, rate]
      rw [pow_succ, mul_one_div, div_div, mul_comm (((q : ℝ) ^ m) ^ k)]
    have hB_bound : ∀ B₀ : { B : LinMap F n m // B ∈ C },
        (∑' x : I → ℕ, if 2 ≤ ∑ U : Grassmannian F n t, x (U, B₀) then lawY (t := t) C x else 0) ≤
        μ ^ 2 / 2 := by
      intro B₀
      have h := poissonProb_slice_ge_two_le (A := Grassmannian F n t) (B := { B : LinMap F n m // B ∈ C })
        rate hrate_nn B₀
      rw [hμ_eq] at h
      have hlaw : ∀ x : I → ℕ, lawY (t := t) C x = poissonProb rate x := fun x => by
        unfold lawY; rw [← rate_eq_inv_pow (q := q) (m := m) (t := t)]
      simpa only [hlaw] using h
    calc (∑' x : { x : I → ℕ // φ x ≠ ψ x }, lawY (t := t) C x.1)
        ≤ ∑ _B : { B : LinMap F n m // B ∈ C }, μ ^ 2 / 2 :=
          le_trans hunion (Finset.sum_le_sum fun B _ => hB_bound B)
      _ = (C.card : ℝ) * (μ ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = lam ^ 2 / (2 * ((q : ℝ) ^ m) ^ k) := by
          rw [hC.1]; push_cast; dsimp only [μ]
          field_simp [ne_of_gt hQk_pos]
          ring
  linarith

end Corollary1

end InfoTheory.PaperProofs.MrdAgreementProcess
