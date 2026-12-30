import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceLaw

/-! Sum a cylinder statistic across all possible prefixes of a fixed length. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

theorem starts_take {m : ℕ} (z : Word m) (v : List Bool) :
    starts (List.ofFn z) v = if List.ofFn z = v.take m then 1 else 0 := by
  have he : List.ofFn z <+: v ↔ List.ofFn z = v.take m := by
    constructor
    · rintro ⟨w,rfl⟩
      simpa using (List.take_left (l₁ := List.ofFn z) (l₂ := w)).symm
    · intro h
      rw [h]
      exact List.take_prefix _ _
  simp [starts,he]

theorem sum_starts (m : ℕ) (v : List Bool) (f : List Bool → ℝ) :
    ∑ z : Word m, starts (List.ofFn z) v * f (List.ofFn z) =
      if m ≤ v.length then f (v.take m) else 0 := by
  by_cases h : m ≤ v.length
  · rw [ite_eq_left h]
    obtain ⟨z,hz⟩ : ∃ z : Word m, List.ofFn z = v.take m := by
      have hl : (v.take m).length = m := by simp [h]
      generalize v.take m = w at *
      subst m
      exact ⟨w.get,List.ofFn_get _⟩
    simp [starts_take,← hz]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro z _
    have hh : List.ofFn z ≠ v.take m := fun he => by
      have := congrArg List.length he
      simp only [List.length_ofFn,List.length_take] at this
      omega
    simp [starts_take,hh]

namespace StationaryLaw

variable (X : StationaryLaw) {n : ℕ}

def prefixMass (d : ℝ) (n : ℕ) (z : List Bool) :=
  ∑ y, X.traceLaw d n y * starts z (wordOf y)

def shortMass (d : ℝ) (n m : ℕ) :=
  ∑ y, if m ≤ (wordOf y).length then 0 else X.traceLaw d n y

theorem prefix_expect (d : ℝ) (m n : ℕ) (f : List Bool → ℝ) :
    ∑ z : Word m, X.prefixMass d n (List.ofFn z) * f (List.ofFn z) =
      ∑ y, X.traceLaw d n y *
        (if m ≤ (wordOf y).length then f ((wordOf y).take m) else 0) := by
  simp only [prefixMass,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,sum_starts]

theorem prefix_total {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) (m n : ℕ) :
    (∑ z : Word m, X.prefixMass d n (List.ofFn z)) + X.shortMass d n m = 1 := by
  have hh := X.prefix_expect d m n (fun _ => 1)
  simp only [mul_one] at hh
  rw [hh,shortMass,← sum_add_distrib]
  refine Eq.trans ?_ (X.trace_total hd hu n)
  apply sum_congr rfl
  intro y _
  split <;> simp

end StationaryLaw
open Lean in
run_cmd do
  for nm in #[``starts_take,``sum_starts,``StationaryLaw.prefix_expect,
      ``StationaryLaw.prefix_total] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
