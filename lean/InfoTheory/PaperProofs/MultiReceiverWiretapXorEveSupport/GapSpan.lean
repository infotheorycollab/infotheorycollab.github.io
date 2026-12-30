import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapModel
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapOpen
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


variable {q : ℕ}

theorem eve_span (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hp : 0 < r) :
    QuadraticSpan (columns (eve hq r hr)) := by
  have hc : 1 < (Fintype.card (Letter q):ℝ) := by
    exact_mod_cast (show 1 < Fintype.card (Letter q) from size hq)
  apply singleton_pair_span (r := r*(1-1/6)) (s := r*(1/6)*(1/((Fintype.card (Letter q):ℝ)-1)))
    (by positivity) (by have := sub_pos.mpr hc;positivity)
  · intro i
    refine ⟨.inr (.inl i),?_⟩
    funext x
    by_cases h : x = i <;> simp [columns,eve,tags,reveal,atom,h,mul_assoc]
  · intro i j hij
    refine ⟨.inr (.inr (two i j hij)),?_⟩
    funext x
    by_cases h : x = i
    · subst x;simp [columns,eve,tags,pairChan,two,atom,hij,mul_assoc]
    by_cases k : x = j
    · subst x;simp [columns,eve,tags,pairChan,two,atom,h,mul_assoc]
    simp [columns,eve,tags,pairChan,two,atom,h,k,Sym2.mem_iff]

open Lean in
run_cmd do
  for n in #[``eve_span] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
