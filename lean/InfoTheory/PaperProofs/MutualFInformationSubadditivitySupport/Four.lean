import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Thin
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Sufficiency

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def cost (f : ℝ → ℝ) (c a b : ℝ) :=
  (c*f (a*b/c) - f a - f b) -
  ((a*(b-1)*deriv f a + (c-1)*(f a-a*deriv f a)) +
   (b*(a-1)*deriv f b + (c-1)*(f b-b*deriv f b))) +
    deriv (deriv f) 1 * (c-1)

theorem R_cost (f : ℝ → ℝ) (p : Law X) (A B : X → ℝ) :
    R f p A B ↔ p.E (fun x => cost f (cross p A B) (A x) (B x)) ≤ 0 := by
  have h : cross p B A = cross p A B := by simp [cross,mul_comm]
  unfold R F J T d cost
  rw [h]
  simp only [Law.add,Law.sub,Law.const,Law.mul]
  constructor <;> intro he <;> linarith

theorem Four.all (h : Four f) : All f := by
  intro X inst p A B ha hb
  rw [R_cost]
  obtain ⟨U,instU,q,a,hcard,hA,hB,hc,hj⟩ := thin p A B
    (fun x => cost f (cross p A B) (A x) (B x))
  have e := h hcard q (fun x => A (a x)) (fun x => B (a x))
    ⟨fun x => ha.1 _,hA.trans ha.2⟩ ⟨fun x => hb.1 _,hB.trans hb.2⟩
  change cross q (fun x => A (a x)) (fun x => B (a x)) = cross p A B at hc
  rw [R_cost,hc] at e
  exact hj.trans e

theorem Four.subadd (h : Four f) (hf : ∀ x, 0 < x → DifferentiableAt ℝ f x) : Subadd f :=
  All.subadd (Four.all h) (fun x hx => (hf x hx).continuousAt)

open Lean in
run_cmd do
  for n in #[``cost, ``R_cost, ``Four.all, ``Four.subadd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
