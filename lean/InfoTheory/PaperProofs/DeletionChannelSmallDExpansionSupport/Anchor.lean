import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LeftMatch
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RightMatch

/-! Each regular block contains one rank at which every embedding is
forced to select the actual site. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

variable {x y : Stream} {L q M r : ℕ} {a s : Path}

theorem fixed_survivor (h : Regular x y L q M a s) (hr : r < q) :
    ∃ i, s r ≤ i ∧ i < s (r+1) ∧ Inside L r a i ∧
      ∀ b, Fits x y (q*L) M b → b i = a i := by
  obtain ⟨l,u,hl,hu,he⟩ := extremes h.actual
  have lo := h.lower hl (fun i hi => (he a h.actual i hi).1) hr.le
  have hi := h.upper (r := r+1) hu (fun i hi => (he a h.actual i hi).2) hr
  have hc := h.count r hr
  have hp := h.positive
  have hh : ∃ i, s r ≤ i ∧ i < s (r+1) ∧ l i = u i := by
    by_cases hg : IsBad (block x L r)
    · obtain ⟨h₁,h₂,h₃⟩ := h.clean r hr hg
      unfold holes at h₂
      have hx := lo (s r) le_rfl (by omega)
      have hy := hi (s r) (by omega)
      rw [Nat.add_mul,one_mul] at hy
      have := (he u hu (s r) (by omega)).1
      exact ⟨s r,le_rfl,by omega,by omega⟩
    · obtain ⟨h₁,h₂⟩ := h.budgets hr
      obtain ⟨i,ht,hv,hw⟩ := coincidence hl hu hg
        (t := s r + L/1000) (h := L-5*(L/1000)) (by omega) le_rfl (by
          intro j hj
          have hx := lo (s r + L/1000 + j) (by omega) (by omega)
          have hy := hi (s r + L/1000 + j) (by omega)
          have := (he u hu (s r + L/1000 + j) (by omega)).1
          unfold Inside
          constructor <;> constructor <;> omega)
      exact ⟨i,by omega,by omega,hw⟩
  obtain ⟨i,hx,hy,hz⟩ := hh
  refine ⟨i,hx,hy,h.actual_inside hr hx hy,fun b hb => ?_⟩
  have ha := he a h.actual i (by omega)
  have hb' := he b hb i (by omega)
  omega

open Lean in
run_cmd do
  for ax in ← collectAxioms ``fixed_survivor do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
