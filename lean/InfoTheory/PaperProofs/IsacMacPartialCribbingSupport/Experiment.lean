import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.NormalizeRates
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Projection
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Channel Filter Topology
open scoped Classical
namespace Strategy

/-- For a length-n causal strategy channel K,L are trees, Y includes receiver
state information, and A,B are entire local echo-to-reconstruction rules.
Losses average over the channel given both trees, before messages are mixed.
The reduction works for every such finite experiment. -/
structure Experiment where
  K : Type
  L : Type
  Y : Type
  A : Type
  B : Type
  [fk : Fintype K]
  [fl : Fintype L]
  [fy : Fintype Y]
  [fa : Fintype A]
  [fb : Fintype B]
  [ny : Nonempty Y]
  [na : Nonempty A]
  [nb : Nonempty B]
  W : K × L → ProbDist Y
  left : K → L → A → ℝ
  right : L → K → B → ℝ

namespace Experiment
attribute [instance] fk fl fy fa fb ny na nb
variable (E : Experiment) (n : ℕ)

/-- Independent inputs, no cooperation or compression, and local estimators. -/
def independent : Set Point := {x |
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧
  ∃ (p : ProbDist E.K) (q : ProbDist E.L) (a : E.K → E.A) (b : E.L → E.B),
  pentagon p q E.W (n*x.1) (n*x.2.1) 0 ∧ risk p q E.left a ≤ x.2.2.1 ∧
    risk q p E.right b ≤ x.2.2.2}

def realizes (r s δ ε e : ℝ) :=
  0 ≤ e ∧ ∃ (u : Mail r n → E.K) (v : Mail s n → E.L)
    (d : E.Y → Mail r n × Mail s n) (a : Mail r n → E.A) (b : Mail s n → E.B),
    mistake ProbDist.uniform ProbDist.uniform u v E.W d = e ∧
    risk ProbDist.uniform ProbDist.uniform (fun i j => E.left (u i) (v j)) a ≤ δ ∧
    risk ProbDist.uniform ProbDist.uniform (fun j i => E.right (v j) (u i)) b ≤ ε

theorem reduce_code [NeZero n] {r s δ ε e : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hc : E.realizes n r s δ ε e) :
    trim (actualRate r n,actualRate s n,δ,ε) (fanoSlack n r s e) ∈ E.independent n := by
  obtain ⟨hne,u,v,d,a,b,he,h₁,h₂⟩ := hc
  obtain ⟨f,hf⟩ := decoder_projection ProbDist.uniform ProbDist.uniform u v E.left a
  obtain ⟨g,hg⟩ := decoder_projection ProbDist.uniform ProbDist.uniform v u E.right b
  exact ⟨le_max_left _ _,le_max_left _ _,_,_,f,g,normalized E.W hr hs u v d hne he,
    hf.trans h₁,hg.trans h₂⟩
end Experiment
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.Experiment.independent, ``Strategy.Experiment.realizes, ``Strategy.Experiment.reduce_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
