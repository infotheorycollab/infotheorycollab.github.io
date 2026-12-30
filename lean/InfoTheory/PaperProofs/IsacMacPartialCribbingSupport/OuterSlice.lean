import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FairInput
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SideEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

open Finset Bridge Known.Operational
open scoped Classical
abbrev Pair := Bool × Bool
def andBit (s : Pair) := s.1 && s.2

def genie (u v : Pair) := (u.1,v.1)

theorem exact_genie (s x : Pair) :
    andLoss s.1 s.2 (genie (s.1,x.2) (s.2,x.1)) = 0 ∧
    andLoss s.2 s.1 (genie (s.1,x.2) (s.2,x.1)) = 0 := by
  simp [andLoss,genie,Bool.and_comm]

theorem and_code (s : Pair) : andLoss s.1 s.2 (true,andBit s) = 0 := by
  simp [andLoss,andBit]

def leftRoom (p : ProbDist Pair) := shannonEntropy p - shannonEntropy (p.map Prod.snd)
def rightRoom (p : ProbDist Pair) := shannonEntropy p - shannonEntropy (p.map Prod.fst)
def dependence (p : ProbDist Pair) :=
  shannonEntropy (p.map Prod.fst) + shannonEntropy (p.map Prod.snd) - shannonEntropy p

/-- Zero-loss XOR slice of (20)-(23). Both echoes together reveal both
inputs and states, so the posterior dependence is zero. Constant Q
maximizes the two echo entropies for fixed marginal input distribution.
A single AND bit is sufficient for zero sensing loss. -/
def outer : Set (ℝ × ℝ) := {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
  ∃ (n : ℕ) (w : ProbDist (Fin n)) (p : Fin n → ProbDist Pair) (q : ProbDist Pair),
    n ≤ 63 ∧ (∀ x, q.pmf x = ∑ i, w.pmf i * (p i).pmf x) ∧
    r.1 ≤ ∑ i, w.pmf i * leftRoom (p i) ∧
    r.2 ≤ ∑ i, w.pmf i * rightRoom (p i) ∧
    r.1+r.2 ≤ ∑ i, w.pmf i * shannonEntropy (p i) ∧
    r.1+r.2 ≤ shannonEntropy (q.map output) ∧
    (∑ i, w.pmf i * dependence (p i)) ≤ 0 ∧
    shannonEntropy ((fair.prod fair).map andBit) ≤ shannonEntropy fair + rightRoom q ∧
    shannonEntropy ((fair.prod fair).map andBit) ≤ shannonEntropy fair + leftRoom q}

theorem fair_project (g : Pair → Bool)
    (h : g = Prod.fst ∨ g = Prod.snd ∨ g = output) :
    (fair.prod fair).map g = fair := by
  apply probDist_eq_of_pmf
  intro b
  rcases h with rfl|rfl|rfl <;> cases b <;>
    norm_num [ProbDist.map,Fintype.sum_prod_type,ProbDist.prod,output,fair,ProbDist.bernoulli]

theorem outer_triangle (a b : ℝ) :
    (a,b) ∈ outer ↔ 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 := by
  constructor
  · rintro ⟨ha,hb,n,w,p,q,_,_,_,_,_,h,_⟩
    exact ⟨ha,hb,h.trans (bit_bound _)⟩
  rintro ⟨ha,hb,h⟩
  refine ⟨ha,hb,1,ProbDist.uniform,fun _ => fair.prod fair,fair.prod fair,by decide,?_⟩
  have hf := fair_project Prod.fst (.inl rfl)
  have hg := fair_project Prod.snd (.inr (.inl rfl))
  have hu := fair_project output (.inr (.inr rfl))
  have ht := bit_bound ((fair.prod fair).map andBit)
  norm_num [leftRoom,rightRoom,dependence,hf,hg,hu,shannonEntropy_prod,fair_entropy,
    ProbDist.uniform]
  <;> repeat' first | apply And.intro | linarith
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.andBit, ``Xor.genie, ``Xor.exact_genie, ``Xor.and_code, ``Xor.leftRoom, ``Xor.rightRoom, ``Xor.dependence, ``Xor.outer, ``Xor.fair_project, ``Xor.outer_triangle] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
