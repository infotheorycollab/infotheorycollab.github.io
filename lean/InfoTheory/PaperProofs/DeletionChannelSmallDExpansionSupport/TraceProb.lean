import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceMean

/-! Identify the recursive trace expectation with the channel kernel. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {d : ℝ}

theorem longer_zero {x y : List Bool} (h : x.length < y.length) : subseqCount x y = 0 := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [subseqCount]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.length_cons] at h
      rw [subseqCount,ih (show x.length < (b::y).length by simp; omega),ih (by omega : x.length < y.length)]
      simp

theorem kernel_raw (x y : List Bool) :
    deletionProb d x y = (subseqCount x y : ℝ) * (1-d)^y.length * d^(x.length-y.length) := by
  unfold deletionProb
  split
  · rfl
  · rename_i h
    simp [longer_zero (lt_of_not_ge h)]

theorem kernel_cons (a b : Bool) (x y : List Bool) :
    deletionProb d (a::x) (b::y) =
      d * deletionProb d x (b::y) + (1-d) * (if a = b then deletionProb d x y else 0) := by
  simp only [kernel_raw,List.length_cons,Nat.add_sub_add_right,subseqCount]
  have he : d * ((subseqCount x (b::y):ℝ) * (1-d)^(y.length+1) *
      d^(x.length-(y.length+1))) =
      (subseqCount x (b::y):ℝ) * (1-d)^(y.length+1) * d^(x.length-y.length) := by
    by_cases h : x.length < (b::y).length
    · simp [longer_zero h]
    · simp only [List.length_cons] at h
      rw [show x.length-y.length = x.length-(y.length+1)+1 by omega,pow_succ d]
      ring
  rw [he,pow_succ]
  split <;> push_cast <;> ring

theorem traces_at (x y : List Bool) (v : ℝ) :
    traces d x (fun z => if z = y then v else 0) = deletionProb d x y * v := by
  induction x generalizing y with
  | nil => cases y <;> simp [traces,kernel_raw,subseqCount]
  | cons a x ih =>
    rw [traces,ih]
    cases y with
    | nil =>
      simp [kernel_raw,subseqCount,traces_const,pow_succ]
      ring
    | cons b y =>
      rw [kernel_cons]
      by_cases h : a = b
      · simp [h,ih]; ring
      · simp [h,traces_const]; ring

open Lean in
run_cmd do
  for nm in #[``longer_zero,``kernel_raw,``kernel_cons,``traces_at] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
