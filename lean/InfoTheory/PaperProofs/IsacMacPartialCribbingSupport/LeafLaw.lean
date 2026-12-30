import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LeafHull
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Protocol
variable {d : A → B → D → ℝ} {e : B → A → E → ℝ}
    {a : ProbDist A} {b : ProbDist B} {z : Point} {t : ℕ}

theorem leaf_law (h : protocol d e t a b z) :
    ∃ (n : ℕ) (w : ProbDist (Fin n)) (p : Fin n → ProbDist A) (q : Fin n → ProbDist B)
      (y : Fin n → Point), (∀ i, Turns d e [] (p i) (q i) (y i)) ∧
      (∀ x, ∑ i, w.pmf i * (p i).pmf x = a.pmf x) ∧
      (∀ x, ∑ i, w.pmf i * (q i).pmf x = b.pmf x) ∧ mix w y = z := by
  obtain ⟨I,hI,r,v,hn,hs,hv,ht⟩ := mem_convexHull_iff_exists_fintype.mp (public_hull h)
  choose p q y hy eq using (show ∀ i, ∃ (p : ProbDist A) (q : ProbDist B) (w : Point),
    Turns d e [] p q w ∧ v i = (p.pmf,q.pmf,w) from hv)
  let f := (Fintype.equivFin I).symm
  let w : ProbDist (Fin (Fintype.card I)) := ⟨fun i => r (f i),fun i => hn _,(f.sum_comp r).trans hs⟩
  refine ⟨_,w,p ∘ f,q ∘ f,y ∘ f,fun i => hy (f i),?_,?_,?_⟩
  · intro x
    have hx := congrFun (congrArg Prod.fst ht) x
    refine (f.sum_comp (fun i => r i * (p i).pmf x)).trans ?_
    simp only [Prod.fst_sum,Prod.smul_fst,eq,Finset.sum_apply] at hx; exact hx
  · intro x
    have hx := congrFun (congrArg Prod.fst (congrArg Prod.snd ht)) x
    refine (f.sum_comp (fun i => r i * (q i).pmf x)).trans ?_
    simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_snd,Prod.smul_fst,eq,Finset.sum_apply] at hx; exact hx
  · refine (f.sum_comp (fun i => r i • y i)).trans ?_
    simpa only [Prod.snd_sum,Prod.smul_snd,eq] using
      congrArg Prod.snd (congrArg Prod.snd ht)
end Protocol
open Lean in
run_cmd do
  for n in #[``Protocol.leaf_law] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
