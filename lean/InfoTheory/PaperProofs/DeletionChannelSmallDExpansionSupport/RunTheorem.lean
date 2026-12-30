import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunContinuation
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunDerivative
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunPGF
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunExpected
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunRate

/-! Proposition 2. Starting from the stationary input cylinders, the geometric-gap output law has a single initial residual run and an alternating sequence of independent complete runs. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology

theorem renewal_rate {X : StationaryLaw} {p : RunLaw} {μ d : ℝ}
    (h : Residual X p μ) (hp : Exponential p) (hd : 0 ≤ d) (hu : d < 1) :
    let Y := X.thinned hd hu
    ∃ q : RunLaw, ∃ ν I : ℝ,
      Residual Y q ν ∧
      (∀ a : Bool, HasSum (changed Y a []) (1/2:ℝ) ∧
        Summable (fun k : ℕ => (k+1:ℝ)*changed Y a [] k)) ∧
      (∀ a k w, Y.prob (runPrefix a k ++ ((!a)::w)) =
        q.tail k / (2*ν) * completeLaw Y ν (!a) w) ∧
      (∀ a : Bool, completeLaw Y ν a [] = 1) ∧
      (∀ a k w, completeLaw Y ν a (List.replicate k a ++ ((!a)::w)) =
        q.mass k * completeLaw Y ν (!a) w) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        q.pgf s = (p.pgf (d+(1-d)*s)-p.pgf d)/(1-p.pgf d*p.pgf (d+(1-d)*s))) ∧
      HasDerivWithinAt q.pgf ν (Set.Iio 1) 1 ∧
      Y.rate = q.entropy/ν ∧
      Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) ∧
      (I-1+binaryEntropy d)*log 2 = -d*log 2 + X.A d - (1-d)/ν*q.divergence := by
  obtain ⟨q,ν,hq⟩ := h.output hd hu
  obtain ⟨I,hI,he⟩ := (stationary_variational hd hu).1 X
  exact ⟨q,ν,I,hq,fun a => ⟨h.changed_sum hd hu a,h.delay hd hu hp a⟩,hq.continuation,
    hq.initial,hq.regeneration,fun _ hs hv => h.output_pgf hd hu hq hs hv,
    RunLaw.endpoint_deriv hq.mean,hq.rate,hI,he.trans (output_rate hd hu hq)⟩

open Lean in
run_cmd do
  for nm in #[``renewal_rate] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
