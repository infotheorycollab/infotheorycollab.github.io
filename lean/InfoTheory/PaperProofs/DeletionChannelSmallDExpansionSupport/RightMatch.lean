import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Regular

/-! Right-to-left displacement control. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

variable {x y : Stream} {L q M r : ℕ} {a s b : Path}

theorem Regular.right_match (h : Regular x y L q M a s) (hr : r < q)
    (hb : Fits x y (q*L) M b) (hle : ∀ i, i < M → a i ≤ b i)
    (hu : Upper s b L q (r+1)) : ∃ i, s r ≤ i ∧ i < s (r+1) ∧ a i = b i := by
  have hc := h.count r hr
  have hp := h.positive
  by_cases hg : IsBad (block x L r)
  · obtain ⟨_,hy,hz⟩ := h.clean r hr hg
    unfold holes at hy
    have ht := hu (s r) (by omega)
    have hl := h.positions r hr (s r) le_rfl (by omega)
    rw [Nat.add_mul,one_mul] at ht
    refine ⟨s r,le_rfl,by omega,?_⟩
    have := hle (s r) (by omega)
    omega
  · have hx := (h.budgets hr).2
    obtain ⟨i,hi,hj,he⟩ := coincidence h.actual hb hg
      (t := s r + L/1000) (h := L-5*(L/1000)) (by omega) le_rfl (by
        intro j hj
        let i := s r + L/1000 + j
        have ha := h.actual_inside hr (i := i) (by unfold i; omega) (by unfold i; omega)
        refine ⟨ha,?_⟩
        change Inside L r b i
        have ht := hu i (by unfold i; omega)
        have := hle i (by unfold i; omega)
        unfold Inside at *
        unfold i at *
        omega)
    exact ⟨i,by omega,by omega,he⟩

theorem Regular.upper (h : Regular x y L q M a s)
    (hb : Fits x y (q*L) M b) (hle : ∀ i, i < M → a i ≤ b i)
    (hr : r ≤ q) : Upper s b L q r := by
  induction hr using Nat.decreasingInduction with
  | self =>
    intro i hi
    rw [h.stop] at hi ⊢
    have ht := hb.step i (M-1) (by omega) (by omega)
    have := hb.bound (M-1) (by omega)
    omega
  | of_succ r hr ih =>
    obtain ⟨j,hj,hj',he⟩ := h.right_match hr hb hle ih
    have ha := (h.positions r hr j hj hj').2
    rw [Nat.add_mul,one_mul] at ha
    have hc := h.count r hr
    intro i hi
    have ht := hb.step i j (by omega) (by omega)
    rw [after,ite_eq_left hr,holes]
    omega

open Lean in
run_cmd do
  for nm in #[``Regular.right_match,``Regular.upper] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
