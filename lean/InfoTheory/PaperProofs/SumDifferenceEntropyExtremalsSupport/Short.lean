import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Clean
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

theorem project_short {S : Finset (ι → ℤ)} (hs : S.Nonempty) {D : ℤ}
    (hD : 2*D < (q:ℤ)) (hx : ∀ x ∈ S, Box D x)
    (hq : 4*(S.card:ℝ)^2 < (q:ℝ))
    (s : Bool) (r : ℝ) (E : Finset (WordPair ι))
    (F B : Finset (ι → ℤ)) (hf : (S ×ˢ S).image (label (!s)) ⊆ F)
    (hu : ∀ p ∈ S ×ˢ S, ambiguous S s p → p ∈ E)
    (hb : ∀ p ∈ S ×ˢ S, label (!s) p ∉ B → p ∈ E) :
    ∃ C : Clean s q r,
      ((S.card:ℝ)-C.A.card)*r ≤ E.card + 4*((S.card:ℝ)^4/q) ∧
      C.B.card ≤ 2*B.card ∧ (oppositeSet C.A s).card ≤ 2*F.card := by
  have h₁ (x) (hx' : x ∈ S) (y) (hy' : y ∈ S) (i) : |x i-y i| < (q:ℤ) := by
    exact (box_diff (hx y hy') (hx x hx') i).trans_lt (by linarith [(hx x hx' i).1,(hx x hx' i).2])
  have h₂ (u) (hu : u ∈ S ×ˢ S) (v) (hv : v ∈ S ×ˢ S) (i) :
      |label s u i-label s v i| < (q:ℤ) := by
    obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp hu
    obtain ⟨h₅,h₆⟩ := Finset.mem_product.mp hv
    have ha := hx _ h₃ i
    have hb' := hx _ h₄ i
    have hc := hx _ h₅ i
    have hd := hx _ h₆ i
    cases s <;> simp only [label,if_true,Bool.false_eq_true,if_false,Pi.add_apply,Pi.sub_apply] <;>
      rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨v,hv,hw⟩ := choose_projection hs s hq h₁ h₂
  obtain ⟨C,hc,hB,hF⟩ := clean_projection S s r v hv E F B hf hu hb
  exact ⟨C,hc.trans (add_le_add le_rfl hw),hB,hF⟩

open Lean in
run_cmd do
  for n in #[``project_short] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
