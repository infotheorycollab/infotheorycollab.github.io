import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

open Finset Function
namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
noncomputable section

abbrev Bit := ZMod 2

lemma cancelBit (a : Bit) : a + a = 0 := by revert a; decide

lemma bitCases (a : Bit) : a = 0 ∨ a = 1 := by revert a; decide

variable {X D B I : Type*} [DecidableEq X] [DecidableEq D] [DecidableEq B]
  [Fintype B] [Fintype I]

/-- The d-parallel class is the partition into fibers of key d. -/
def cov (key : D → X → B) (L : Finset (D × B)) (x : X) : Bit :=
  ∑ l ∈ L, if key l.1 x = l.2 then 1 else 0

def delta (t x : X) : Bit := if x = t then 1 else 0

def dataBit (key : D → X → B) (L : Finset (D × B)) (g : Bit) (t x : X) :=
  cov key L x + g + delta t x

variable (key : D → X → B) (T : Finset D) (F : I → Finset (D × B))
  (E : Finset (D × B)) (t : I → X) (last : X)

def finalLines :=
  (T ×ˢ (univ : Finset B)) \ (univ.biUnion F ∪ E) ∪ (E \ (T ×ˢ univ))

omit [DecidableEq X] [DecidableEq D] in
lemma evenCov (h : Even T.card) (x : X) : cov key (T ×ˢ univ) x = 0 := by
  unfold cov
  rw [sum_product]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨n, hn⟩ := h
  rw [hn, Nat.cast_add, cancelBit]


omit [DecidableEq X] [Fintype B] in
lemma covUnion (A C : Finset (D × B)) (h : Disjoint A C) (x : X) :
    cov key (A ∪ C) x = cov key A x + cov key C x := sum_union h

omit [DecidableEq X] [Fintype B] in
lemma covDiff (A C : Finset (D × B)) (x : X) :
    cov key (A \ C) x = cov key A x + cov key (A ∩ C) x := by
  have h : cov key (A ∩ C) x + cov key (A \ C) x = cov key A x :=
    sum_inter_add_sum_sdiff A C _
  rw [← h, add_comm (cov key (A ∩ C) x), add_assoc, cancelBit, add_zero]

def Fits := univ.biUnion F ⊆ T ×ˢ (univ : Finset B)

theorem complementLines (fit : Fits T F) (free : Disjoint (univ.biUnion F) E) :
    Disjoint (univ.biUnion F) (finalLines T F E) ∧
      univ.biUnion F ∪ finalLines T F E =
        ((T ×ˢ univ) \ E) ∪ (E \ (T ×ˢ univ)) := by
  constructor
  · refine disjoint_left.mpr fun l hl hg ↦ ?_
    rcases mem_union.mp hg with ha | hb
    · exact (mem_sdiff.mp ha).2 (mem_union.mpr (.inl hl))
    · exact (mem_sdiff.mp hb).2 (fit hl)
  · ext l
    by_cases h : l ∈ univ.biUnion F
    · have he := disjoint_left.mp free h
      simp only [finalLines, mem_union, mem_sdiff, h, fit h, he]
      tauto
    · simp only [finalLines, mem_union, mem_sdiff, h]
      tauto

theorem readingIdentity (hT : Even T.card) (fit : Fits T F)
    (free : Disjoint (univ.biUnion F) E) (lines : Pairwise (fun i j ↦ Disjoint (F i) (F j))) (x : X) :
    (∑ i, dataBit key (F i) 0 (t i) x) + dataBit key (finalLines T F E) 1 last x =
      1 + cov key E x + ((∑ i, delta (t i) x) + delta last x) := by
  obtain ⟨hd, hu⟩ := complementLines T F E fit free
  have hdis : Disjoint ((T ×ˢ univ) \ E) (E \ (T ×ˢ univ)) :=
    disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have hf : (∑ i, cov key (F i) x) = cov key (univ.biUnion F) x :=
    (sum_biUnion (fun i _ j _ hij ↦ lines hij)).symm
  have hc : (∑ i, cov key (F i) x) + cov key (finalLines T F E) x = cov key E x := by
    rw [hf, ← covUnion key _ _ hd, hu, covUnion key _ _ hdis, covDiff, covDiff,
      evenCov key T hT, zero_add, inter_comm E, ← add_assoc, add_comm _ (cov key E x),
      add_assoc, cancelBit, add_zero]
  simp only [dataBit, add_zero, sum_add_distrib]
  rw [← hc]
  abel

def Used (x : X) := ∃ i, dataBit key (F i) 0 (t i) x = 1

def Separate := ∀ x i j, dataBit key (F i) 0 (t i) x = 1 →
    dataBit key (F j) 0 (t j) x = 1 → i = j

def Compatible := ∀ x, Used key F t x → dataBit key (finalLines T F E) 1 last x = 0

def multBit (x : X) := (∑ i, delta (t i) x) + delta last x

omit [DecidableEq D] [Fintype B] in
lemma sumUsed (sep : Separate key F t) {x : X} (h : Used key F t x) :
    (∑ i, dataBit key (F i) 0 (t i) x) = 1 := by
  obtain ⟨i, hi⟩ := h
  rw [sum_eq_single i, hi]
  · intro j _ hji
    exact (bitCases _).resolve_right (fun hj ↦ hji (sep x j i hj hi))
  · simp

variable (hT : Even T.card) (fit : Fits T F) (free : Disjoint (univ.biUnion F) E)
    (lines : Pairwise (fun i j ↦ Disjoint (F i) (F j))) (sep : Separate key F t)

include hT fit free lines sep in
theorem readingCriterion : Compatible key T F E t last ↔
    ∀ x, Used key F t x → cov key E x = multBit t last x := by
  have eq : ∀ d e m : Bit, 1 + d = 1 + e + m → (d = 0 ↔ e = m) := by decide
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  have h := readingIdentity key T F E t last hT fit free lines x
  rw [sumUsed key F t sep hx] at h
  exact eq _ _ _ h

include hT fit free lines sep in
theorem readingSupport (ok : Compatible key T F E t last) (x : X) :
    (Used key F t x ∨ dataBit key (finalLines T F E) 1 last x = 1) ↔
      cov key E x = multBit t last x := by
  by_cases hx : Used key F t x
  · exact iff_of_true (.inl hx) ((readingCriterion key T F E t last hT fit free lines sep).mp ok x hx)
  have hz : (∑ i, dataBit key (F i) 0 (t i) x) = 0 :=
    sum_eq_zero fun i _ ↦ (bitCases _).resolve_right fun hi ↦ hx ⟨i, hi⟩
  have h := readingIdentity key T F E t last hT fit free lines x
  rw [hz, zero_add] at h
  rw [or_iff_right hx, h]
  exact (show ∀ e m : Bit, 1 + e + m = 1 ↔ e = m by decide) _ _

include hT fit lines sep in
theorem evenCompletion (hm : ∀ x, multBit t last x = 0) :
    Compatible key T F ∅ t last := by
  apply (readingCriterion key T F ∅ t last hT fit (by simp) lines sep).mpr
  intro x _
  simp [cov, hm]

include hT fit lines sep in
theorem oddExcluded (ok : Compatible key T F ∅ t last) {x : X}
    (hm : multBit t last x = 1) :
    ¬Used key F t x ∧ dataBit key (finalLines T F ∅) 1 last x = 0 := by
  have h := readingSupport key T F ∅ t last hT fit (by simp) lines sep ok x
  simp [hm, cov] at h
  exact ⟨h.1, (bitCases _).resolve_right h.2⟩

include hT fit free lines sep in
theorem correction33 {P Q : X} (hp : Used key F t P) (hq : Used key F t Q)
    (hm : ∀ x, multBit t last x = if x = P ∨ x = Q then 1 else 0) :
    Compatible key T F E t last ↔ cov key E P = 1 ∧ cov key E Q = 1 ∧
      ∀ x, Used key F t x → x ≠ P → x ≠ Q → cov key E x = 0 := by
  rw [readingCriterion key T F E t last hT fit free lines sep]
  constructor
  · intro h
    exact ⟨by simpa [hm] using h P hp, by simpa [hm] using h Q hq,
      fun x hx xp xq ↦ by simpa [hm, xp, xq] using h x hx⟩
  · rintro ⟨p,q,d⟩ x hx
    rw [hm]
    split
    · next h => rcases h with rfl | rfl <;> assumption
    · next h => exact d x hx (fun e ↦ h (.inl e)) (fun e ↦ h (.inr e))

end
end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
