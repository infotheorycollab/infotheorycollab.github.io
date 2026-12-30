import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Count

/-! Finite trace expectation computed by successive deletion or retention. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

def traces (d : ℝ) : List Bool → (List Bool → ℝ) → ℝ
  | [], f => f []
  | a::x, f => d * traces d x f + (1-d) * traces d x (fun y => f (a::y))

variable {d : ℝ} {f g : List Bool → ℝ}

theorem traces_const (x : List Bool) (c : ℝ) : traces d x (fun _ => c) = c := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [traces,ih]; ring

theorem traces_add (x : List Bool) (f g : List Bool → ℝ) :
    traces d x (fun y => f y + g y) = traces d x f + traces d x g := by
  induction x generalizing f g with
  | nil => rfl
  | cons a x ih =>
    rw [traces,traces,traces,ih f g,ih (fun y => f (a::y)) (fun y => g (a::y))]
    ring

theorem traces_join (x z : List Bool) (f : List Bool → ℝ) :
    traces d (x ++ z) f = traces d x (fun y => traces d z (fun w => f (y ++ w))) := by
  induction x generalizing f with
  | nil => rfl
  | cons a x ih => simp only [List.cons_append,traces,ih]

theorem traces_mono (hd : 0 ≤ d) (hu : d ≤ 1) (x : List Bool)
    (h : ∀ y, 0 < subseqCount x y → f y ≤ g y) :
    traces d x f ≤ traces d x g := by
  induction x generalizing f g with
  | nil => exact h [] (by simp [subseqCount])
  | cons a x ih =>
    rw [traces,traces]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih ?_) hd)
      (mul_le_mul_of_nonneg_left (ih ?_) (sub_nonneg.mpr hu))
    · intro y hy
      exact h y (hy.trans_le (count_prefix [a] x y))
    · intro y hy
      exact h (a::y) (by simp [subseqCount]; omega)

open Lean in
run_cmd do
  for nm in #[``traces_const,``traces_add,``traces_join,``traces_mono] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
