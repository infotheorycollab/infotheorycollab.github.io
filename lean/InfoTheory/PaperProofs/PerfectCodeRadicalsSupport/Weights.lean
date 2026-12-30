import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Project

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



open Finset Known

variable {q n : ℕ} {C : Finset (Word q n)}

theorem sphere_word (hq : 6 ≤ q) (x : Word q n) {r : ℕ} (hr : r ≤ n) :
    ∃ z, hammingDistVec x z = r := by
  have h : 0 < (hammingSphere x r).card := by
    rw [card_hammingSphere]
    exact Nat.mul_pos (Nat.choose_pos hr) (pow_pos (show 0 < q-1 by omega) _)
  obtain ⟨z,hz⟩ := card_pos.mp h
  exact ⟨z, (mem_filter.mp hz).2⟩

theorem Perfect.weights (h : Perfect C) (hq : 6 ≤ q) (hc : 2 ≤ C.card) :
    ∃ D : Finset (Fin n) → ℤ, (∑ S, D S) = 0 ∧
      (∑ S, A q n S.card * D S) = (q:ℤ)^n ∧
      ∀ S, D S ≠ 0 → 1 ≤ S.card ∧ L q n S.card = 0 := by
  have hn := h.length hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨z,hz⟩ := sphere_word hq x (show 1 ≤ n by omega)
  obtain ⟨w,hw⟩ := sphere_word hq x (show 2 ≤ n by omega)
  have hz' : hammingDistVec x z ≤ 2 := by omega
  have hw' := hw.le
  refine ⟨fun S => F C z S - F C w S, ?_, ?_, ?_⟩
  · rw [sum_sub_distrib, F_expand, F_expand, h.at_shell hx hz' (by decide),
      h.at_shell hx hw' (by decide)]
    simp [hz,hw]
  · simp_rw [mul_sub, sum_sub_distrib, F_adjacency,
      h.at_shell hx hz' (show 1 ≤ 2 by decide), h.at_shell hx hw' (show 1 ≤ 2 by decide)]
    simp [hz,hw]
  · intro S hS
    have hs : S.Nonempty := nonempty_iff_ne_empty.mpr fun he => hS (by simp [he, F, K, atom])
    refine ⟨card_pos.mpr hs, (mul_eq_zero.mp ?_).resolve_right hS⟩
    rw [mul_sub, h.annihilate z hs, h.annihilate w hs, sub_zero]

open Lean in
run_cmd do
  for n in #[``sphere_word, ``Perfect.weights] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
