import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Regular

/-! A left alignment cannot accumulate displacement across good blocks. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

variable {x y : Stream} {L q M r : ℕ} {a s b : Path}

theorem Regular.left_match (h : Regular x y L q M a s) (hr : r < q)
    (hb : Fits x y (q*L) M b) (hle : ∀ i, i < M → b i ≤ a i)
    (hl : Lower s b L M r) : ∃ i, s r ≤ i ∧ i < s (r+1) ∧ a i = b i := by
  have hc := h.count r hr
  have hp := h.positive
  by_cases hg : IsBad (block x L r)
  · obtain ⟨hx,hy,_⟩ := h.clean r hr hg
    unfold holes at hy
    have ht := hl (s r) le_rfl (by omega)
    have hu := h.positions r hr (s r) le_rfl (by omega)
    rw [Nat.add_mul,one_mul] at hu
    refine ⟨s r,le_rfl,by omega,?_⟩
    have := hle (s r) (by omega)
    omega
  · have hx := (h.budgets hr).1
    obtain ⟨i,hi,hj,he⟩ := coincidence h.actual hb hg
      (t := s r + L/1000) (h := L-5*(L/1000)) (by omega) le_rfl (by
        intro j hj
        let i := s r + L/1000 + j
        have ha := h.actual_inside hr (i := i) (by unfold i; omega) (by unfold i; omega)
        refine ⟨ha,?_⟩
        change Inside L r b i
        have hm : i < M := by unfold i; omega
        have ht := hl i (by unfold i; omega) hm
        have := hle i hm
        unfold Inside at *
        unfold i at *
        omega)
    exact ⟨i,by omega,by omega,he⟩

theorem Regular.lower (h : Regular x y L q M a s)
    (hb : Fits x y (q*L) M b) (hle : ∀ i, i < M → b i ≤ a i)
    (hr : r ≤ q) : Lower s b L M r := by
  induction r with
  | zero =>
    intro i _ hi
    have := hb.step 0 i (by omega) hi
    rw [Nat.zero_mul]
    omega
  | succ r ih =>
    obtain ⟨j,hj,hj',he⟩ := h.left_match hr hb hle (ih (by omega))
    have ha := (h.positions r hr j hj hj').1
    intro i hi hi'
    have ht := hb.step j i (by omega) hi'
    rw [before,ite_eq_right (by omega : r+1 ≠ 0),Nat.add_sub_cancel,holes,Nat.add_mul,one_mul]
    omega

open Lean in
run_cmd do
  for nm in #[``Regular.left_match,``Regular.lower] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
