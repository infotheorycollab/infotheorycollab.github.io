import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.PlanCode

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity
namespace Nested
variable {G C : Type} [Fintype G] [AddCommGroup G] [AddCommGroup C] [Fintype C]
  {M K L n : ℕ}

theorem deterministic_code [NeZero M] (ν : ProbDist G)
    (D : Scheme (Word G n)) (π : Word G n →+ C) (hπ : Function.Surjective π)
    (hm : M ≤ Fintype.card C) (hk : Fintype.card D.K ≤ K)
    (hl : Fintype.card (D.L × C) ≤ L) :
    ∃ (enc : Fin M → Word G n) (o : Word G n → Fin K)
      (p : Word (G × G) n → Fin L) (d : Fin K × Fin L → Fin M),
      ∀ m, failure ν enc o p d m ≤ 1-D.code.success (iidDist ν n) := by
  let b : Fin M ↪ C := (Fin.castLEEmb hm).trans (Fintype.equivFin C).symm.toEmbedding
  let i : D.K ↪ Fin K := (Fintype.equivFin D.K).toEmbedding.trans (Fin.castLEEmb hk)
  let j : D.L × C ↪ Fin L :=
    (Fintype.equivFin (D.L × C)).toEmbedding.trans (Fin.castLEEmb hl)
  choose x hx using hπ
  let enc := x ∘ b
  let o := i ∘ D.code.first
  let p : Word (G × G) n → Fin L := fun z =>
    let t := Prod.fst ∘ z
    j (D.code.aux t,π ((Prod.snd ∘ z)+D.code.shift t))
  let d : Fin K × Fin L → Fin M := fun z =>
    let r := Function.invFun j z.2
    Function.invFun b (r.2 - π (D.code.read (Function.invFun i z.1) r.1))
  refine ⟨enc,o,p,d,fun m => failure_bound ν _ _ _ _ D m ?_⟩
  intro t z hw
  change Function.invFun b
    ((Function.invFun j (j (D.code.aux t,π (enc m + z + D.code.shift t)))).2 -
     π (D.code.read (Function.invFun i (i (D.code.first (t+z))))
      (Function.invFun j (j (D.code.aux t,π (enc m + z + D.code.shift t)))).1)) = m
  rw [Function.leftInverse_invFun j.injective _,Function.leftInverse_invFun i.injective _]
  simp only [hw,map_add,enc,Function.comp_apply,hx]
  rw [show b m + π z + π (D.code.shift t) - (π (D.code.shift t) + π z) = b m by abel]
  exact Function.leftInverse_invFun b.injective _

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.deterministic_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
