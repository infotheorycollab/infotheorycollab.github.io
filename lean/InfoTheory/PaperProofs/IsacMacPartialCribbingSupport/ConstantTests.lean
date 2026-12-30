import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.InnerTests
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Exhaustion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor
open scoped Classical
namespace Strategy

def rawPoint (n : ℕ) (x : Point) : Point := (n*x.1,n*x.2.1,x.2.2)

def regionFrom (T : ℕ → Set Tests) (n : ℕ) : Set Point :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ ∃ t ∈ T n, t.admits (rawPoint n x)}

namespace Experiment
variable (E : Experiment)

def plain (p : ProbDist E.K) (q : ProbDist E.L) (a : E.K → E.A) (b : E.L → E.B) :
    Tests :=
  ⟨0,0,gain (p.prod q) E.W Prod.snd,gain (p.prod q) E.W Prod.fst,
    gain (p.prod q) E.W (fun _ => ()),gain (p.prod q) E.W (fun _ => ()),
    risk p q E.left a,risk q p E.right b⟩

theorem plain_subset (n : ℕ) (T : ℕ → Set Tests)
    (h : ∀ p q a b, E.plain p q a b ∈ T n) :
    E.independent n ⊆ regionFrom T n := by
  rintro x ⟨hr,hs,p,q,a,b,hp,hd,he⟩
  simp only [pentagon,add_zero] at hp
  refine ⟨hr,hs,E.plain p q a b,h p q a b,?_⟩
  exact constant_aux (mul_nonneg (Nat.cast_nonneg n) hr) (mul_nonneg (Nat.cast_nonneg n) hs)
    rfl rfl hp.1 hp.2.1 hp.2.2 hd he
end Experiment

theorem test_exhaustion (E : ℕ → Experiment) (T : ℕ → Set Tests)
    (plain : ∀ n : ℕ, 0 < n → ∀ p q a b, (E n).plain p q a b ∈ T n)
    (coding : ∀ n : ℕ, 0 < n → regionFrom T n ⊆ operational E)
    (sharing : Convex ℝ (operational E)) :
    closure (⋃ i : ℕ, level (regionFrom T) (i+1)) = operational E :=
  exhaustion E (regionFrom T) (fun n hn => (E n).plain_subset n T (plain n hn)) coding sharing
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.rawPoint, ``Strategy.regionFrom, ``Strategy.Experiment.plain, ``Strategy.Experiment.plain_subset, ``Strategy.test_exhaustion] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
