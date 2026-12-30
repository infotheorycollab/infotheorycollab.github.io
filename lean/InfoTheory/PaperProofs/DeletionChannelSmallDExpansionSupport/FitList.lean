import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Envelope
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Count

/-! Convert positive recursive subsequence counts into increasing paths. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

def bits (x : List Bool) (i : ℕ) := x[i]?.getD false
def Embeds (x y : List Bool) (a : Path) := Fits (bits x) (bits y) x.length y.length a

variable {x y z w : List Bool} {a b : Path}

theorem skip_head (h : Embeds x y a) (c : Bool) :
    Embeds (c::x) y (fun i => a i + 1) := by
  unfold Embeds at *
  constructor
  · intro i hi
    simp [h.bound i hi]
  · intro i j hij hj
    have := h.step i j hij hj
    omega
  · intro i hi
    simpa [bits] using h.same i hi

theorem keep_head (h : Embeds x y a) (c : Bool) :
    Embeds (c::x) (c::y) (fun i => if i = 0 then 0 else a (i-1)+1) := by
  unfold Embeds at *
  constructor
  · rintro (_|i) hi
    · simp
    · simp only [List.length_cons] at hi
      simpa using h.bound i (by omega)
  · intro i j hij hj
    simp only [List.length_cons] at hj
    by_cases hj' : j = 0
    · subst j
      have : i = 0 := by omega
      simp [this]
    · have hh := h.step (i-1) (j-1) (by omega) (by omega)
      have hg := h.step 0 (j-1) (by omega) (by omega)
      split <;> omega
  · rintro (_|i) hi
    · simp [bits]
    · simp only [List.length_cons] at hi
      simpa [bits] using h.same i (by omega)

theorem count_path (h : 0 < subseqCount x y) : ∃ a, Embeds x y a := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨fun _ => 0,⟨by simp,by simp,by simp⟩⟩
    | cons c y => simp [subseqCount] at h
  | cons c x ih =>
    cases y with
    | nil => exact ⟨fun _ => 0,⟨by simp,by simp,by simp⟩⟩
    | cons d y =>
      rw [subseqCount] at h
      by_cases h' : 0 < subseqCount x (d::y)
      · obtain ⟨a,ha⟩ := ih h'
        exact ⟨_,skip_head ha c⟩
      split at h
      · rename_i he
        subst d
        obtain ⟨a,ha⟩ := ih (by omega : 0 < subseqCount x y)
        exact ⟨_,keep_head ha c⟩
      · omega

open Lean in
run_cmd do
  for nm in #[``skip_head,``keep_head,``count_path] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
