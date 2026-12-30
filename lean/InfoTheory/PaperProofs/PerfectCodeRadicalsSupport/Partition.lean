import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Spectral

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



open Finset Known

variable {q n : ℕ}

/-- The radius-two closed balls of this (possibly nonlinear) code partition the space. -/
def Perfect (C : Finset (Word q n)) :=
  ∀ w, ∃! y, y ∈ C ∧ hammingDistVec y w ≤ 2

variable {C : Finset (Word q n)}

theorem Perfect.length (h : Perfect C) (hc : 2 ≤ C.card) : 3 ≤ n := by
  obtain ⟨x,hx,y,hy,he⟩ := Finset.one_lt_card.mp hc
  by_contra! hn
  exact he ((h x).unique ⟨hx, by simp⟩
    ⟨hy, le_trans (hammingDistVec_le_length y x) (by omega)⟩)

theorem Perfect.sum (h : Perfect C) (F : Word q n → ℤ) :
    ∑ y ∈ C, ∑ w, (if hammingDistVec y w ≤ 2 then F w else 0) =
      ∑ w, F w := by
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  obtain ⟨y,⟨hy,hd⟩,hu⟩ := h w
  rw [sum_eq_single_of_mem y hy, ite_eq_left hd]
  intro x hx hxy
  exact ite_eq_right fun e => hxy (hu x ⟨hx,e⟩)

theorem Perfect.packing (h : Perfect C) :
    L q n 0 * C.card = 2*(q:ℤ)^n := by
  have h' := h.sum (fun _ => 1)
  have aux (y : Word q n) :
      2 * ∑ w, (if hammingDistVec y w ≤ 2 then (1:ℤ) else 0) = L q n 0 := by
    simpa [K, atom] using ball_sum ∅ y y
  have h'' := congrArg (fun t : ℤ => 2*t) h'
  rw [mul_sum] at h''
  simp_rw [aux] at h''
  simpa [Fintype.card_fun, Word, mul_comm] using h''

open Lean in
run_cmd do
  for n in #[``Perfect, ``Perfect.length, ``Perfect.sum, ``Perfect.packing] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
