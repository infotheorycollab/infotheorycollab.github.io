import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HazardPair

/-! Count increments on the actual path law, tested against an
arbitrary subset of the nonnegative integers and an arbitrary past event. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
noncomputable section

open scoped Classical
def edgeCount (a : ℤ) (k : ℕ) (x : Paths) := defects (fun j z => z (a+j)) x k

lemma edgeCount_succ (a : ℤ) (k : ℕ) (x : Paths) :
    edgeCount a (k+1) x = edgeCount a k x + if x ∈ defectEvent (a+k) then 1 else 0 := by
  classical
  rw [edgeCount,edgeCount,defects,defects,Finset.sum_range_succ]
  simp [defectEvent,add_assoc]

def countHit (P : Set Paths) (a : ℤ) (k : ℕ) (R : ℕ → Prop) :=
  {x : Paths | x ∈ P ∧ R (edgeCount a k x)}

lemma countHit_zero (P : Set Paths) (a : ℤ) (R : ℕ → Prop) [Decidable (R 0)] :
    countHit P a 0 R = if R 0 then P else ∅ := by
  ext x
  by_cases h : R 0 <;> simp [countHit,edgeCount,defects,h]

lemma countHit_step (P : Set Paths) (a : ℤ) (k : ℕ) (R : ℕ → Prop) :
    countHit P a (k+1) R =
      (countHit P a k R \ defectEvent (a+k)) ∪
      (countHit P a k (R ∘ Nat.succ) ∩ defectEvent (a+k)) := by
  ext x
  by_cases h : x ∈ defectEvent (a+k) <;> simp [countHit,edgeCount_succ,h]

lemma countHit_meas {P : Set Paths} {a : ℤ} (hp : MeasurableSet[historySigma a] P)
    (k : ℕ) (R : ℕ → Prop) : MeasurableSet[historySigma (a+k)] (countHit P a k R) := by
  classical
  induction k generalizing R with
  | zero =>
    rw [countHit_zero,Nat.cast_zero,add_zero]
    split
    · exact hp
    exact @MeasurableSet.empty Paths (historySigma a)
  | succ k ih =>
    rw [countHit_step,Nat.cast_succ,← add_assoc]
    have ha := history_mono (by omega : a+k ≤ a+k+1)
    exact ((ha _ (ih R)).diff (defect_past _)).union
      ((ha _ (ih (R ∘ Nat.succ))).inter (defect_past _))

variable (μ : ProbabilityMeasure Paths)
local notation "M" => (μ : Measure Paths)

def hitProb (P : Set Paths) (a : ℤ) (k : ℕ) (R : ℕ → Prop) :=
  (M).real (countHit P a k R)

def hitNext (P : Set Paths) (a : ℤ) (k : ℕ) (R : ℕ → Prop) :=
  (M).real (countHit P a k R ∩ defectEvent (a+k))

lemma hitProb_step {P : Set Paths} {a : ℤ} (hp : MeasurableSet[historySigma a] P)
    (k : ℕ) (R : ℕ → Prop) :
    hitProb μ P a (k+1) R = hitProb μ P a k R-hitNext μ P a k R+
      hitNext μ P a k (R ∘ Nat.succ) := by
  have he := measureReal_inter_add_sdiff (μ := M) (s := countHit P a k R) (defectEvent_meas (a+k))
  have ha := (history_le _ _ (countHit_meas hp k (R ∘ Nat.succ))).inter (defectEvent_meas (a+k))
  unfold hitProb hitNext
  have hd : Disjoint (countHit P a k R \ defectEvent (a+k))
      (countHit P a k (R ∘ Nat.succ) ∩ defectEvent (a+k)) :=
    Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.2)
  rw [countHit_step,measureReal_union hd ha]
  linarith only [he]

lemma hitNext_close {q e : ℝ} (h : PairControl μ q e)
    (P : Set Paths) (a : ℤ) (k : ℕ) (R : ℕ → Prop) :
    |hitNext μ P a (k+1) R-(M).real (countHit P a k R ∩ defectEvent (a+k+1))| ≤ e := by
  let A := countHit P a (k+1) R ∩ defectEvent (a+k+1)
  let B := countHit P a k R ∩ defectEvent (a+k+1)
  let D := defectEvent (a+k) ∩ defectEvent (a+k+1)
  have hh : ∀ x, x ∉ defectEvent (a+k) → (x ∈ A ↔ x ∈ B) := by
    intro x hx
    simp [A,B,countHit,edgeCount_succ,hx]
  have ha : A ⊆ B ∪ D := by
    intro x hx
    by_cases ht : x ∈ defectEvent (a+k)
    · exact Or.inr ⟨ht,hx.2⟩
    exact Or.inl ((hh x ht).mp hx)
  have hb : B ⊆ A ∪ D := by
    intro x hx
    by_cases ht : x ∈ defectEvent (a+k)
    · exact Or.inr ⟨ht,hx.2⟩
    exact Or.inl ((hh x ht).mpr hx)
  rw [hitNext,Nat.cast_succ,← add_assoc,abs_le]
  change -e ≤ (M).real A-(M).real B ∧ (M).real A-(M).real B ≤ e
  have hd : (M).real D ≤ e := h.both _
  exact ⟨by linarith only [hd,(measureReal_mono (μ := M) hb).trans (measureReal_union_le _ _)],
    by linarith only [hd,(measureReal_mono (μ := M) ha).trans (measureReal_union_le _ _)]⟩

end
run_cmd do
  for result in #[``edgeCount_succ, ``countHit_zero, ``countHit_step, ``countHit_meas,
      ``hitProb_step, ``hitNext_close] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
