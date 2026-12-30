import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RestrictCode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Thinning
open scoped Classical
namespace Strategy.MatrixCode
variable {A D : Type} [Fintype A] [Fintype D] {E : Experiment} (C : MatrixCode E A D)

theorem realize_subset {n : ℕ} {r s B δ : ℝ}
    (hs : count r n ≤ Fintype.card A) (ht : count s n ≤ Fintype.card D)
    (hb : ∀ i x y, C.costs i x y ∈ Set.Icc 0 B)
    (hd : 0 ≤ δ) (hc : count r n = Fintype.card A ∨ 3*B^2 ≤ count r n*δ^2)
    (he : count s n = Fintype.card D ∨ 3*B^2 ≤ count s n*δ^2) :
    ∃ e ≤ matrix C.err + 2*δ,
      E.realizes n r s (matrix C.left + 2*δ) (matrix C.right + 2*δ) e := by
  obtain ⟨u,v,h⟩ := extract (M:=Mail r n) (N:=Mail s n) C.costs
    (by simpa using hs) (by simpa using ht) hb hd (by simpa using hc) (by simpa using he)
  exact ⟨_,(matrix_le (C.err_le u v)).trans (h 0),
    exact_code (C.restrict u v) (h 1) (h 2)⟩

theorem loosen {n : ℕ} {r s a b c d e : ℝ} (h : E.realizes n r s a b e)
    (ha : a ≤ c) (hb : b ≤ d) : E.realizes n r s c d e := by
  obtain ⟨he,u,v,t,f,g,hx,hy,hz⟩ := h
  exact ⟨he,u,v,t,f,g,hx,hy.trans ha,hz.trans hb⟩
end Strategy.MatrixCode
open Lean in
run_cmd do
  for n in #[``Strategy.MatrixCode.realize_subset, ``Strategy.MatrixCode.loosen] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
