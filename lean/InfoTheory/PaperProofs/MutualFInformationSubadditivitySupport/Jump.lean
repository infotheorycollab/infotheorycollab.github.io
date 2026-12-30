import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.DirectionLimit
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Convex

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}

variable {U : Y → X → ℝ}

theorem Law.transmit (p : Law X) (g : X → ℝ → ℝ) (a : X → ℝ)
    (h : ∀ x, Tendsto (excess (g x)) (𝓝[>] 0) (𝓝 (a x))) :
    Tendsto (excess (fun u => p.E fun x => g x u)) (𝓝[>] 0) (𝓝 (p.E a)) := by
  have hd : Tendsto (fun u => p.E fun x => excess (g x) u) (𝓝[>] 0) (𝓝 (p.E a)) :=
    tendsto_finsetSum _ fun x _ => (h x).const_mul (p.w x)
  apply hd.congr
  intro u
  simp only [excess,p.div,p.sub,p.add,p.mul]

theorem row_limit (hg : Generator f) (ha : Column p A) (v : X → ℝ) :
    Tendsto (excess (row f p A v)) (𝓝[>] 0) (𝓝 (rowJump f p A v)) :=
  p.transmit (fun x => perspective f (A x) (v x) (cross p A v)) _
    (fun x => perspective_jump hg (ha.1 x) _ _)

theorem H_limit (hg : Generator f) (hu : Columns p q U) (v : X → ℝ) :
    Tendsto (excess (H f p q U v)) (𝓝[>] 0) (𝓝 (Hjump f p q U v)) :=
  q.transmit (fun y => row f p (U y) v) _ (fun y => row_limit hg (hu.col y) v)

theorem H_jump (hg : Generator f) (hu : Columns p q U) (v : X → ℝ) :
    jump (H f p q U v) 0 = Hjump f p q U v := by
  obtain ⟨s,hs,hc⟩ := H_convex hg hu v
  exact tendsto_nhds_unique (excess_limit hc hs) (H_limit hg hu v)

theorem rowJump_nonneg (hg : Generator f) (ha : Column p A) (v : X → ℝ) :
    0 ≤ rowJump f p A v :=
  p.nonneg fun i => mul_nonneg (abs_nonneg _) (hg.jump_nonneg (ha.1 i))

theorem Hjump_nonneg (hg : Generator f) (hu : Columns p q U) (v : X → ℝ) :
    0 ≤ Hjump f p q U v := q.nonneg fun y => rowJump_nonneg hg (hu.col y) v

open Lean in
run_cmd do
  for n in #[``Law.transmit, ``row_limit, ``H_limit, ``H_jump, ``rowJump_nonneg, ``Hjump_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
