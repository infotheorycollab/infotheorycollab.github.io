import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapNoise
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Joint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Reduction

private theorem dmc_eq {U V : DMC X A} (h : ∀ x a, U.trans x a = V.trans x a) : U = V := by
  cases U
  cases V
  congr
  exact funext fun x => funext (h x)

theorem project_blend (W U : DMC X Y) (t : Weight) (j : Y → Z) :
    project (blend W U t) j = blend (project W j) (project U j) t := by
  apply dmc_eq
  intro x z
  simp only [project,rows,ProbDist.map,blend,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : j y = z <;> simp [h]

variable [Nonempty Y] [Nonempty Z]
abbrev Out (Y Z : Type) := (Fin 2 → Y) × Z

theorem uniform_product :
    flat X (Out Y Z) = product (D := fun _ : Fin 2 => Y) (fun _ => flat X Y) (flat X Z) := by
  apply dmc_eq
  intro x z
  simp [Out,product,Segments.bundled,flat,ProbDist.uniform,Fintype.card_fun,mul_comm]

variable (W : Fin 2 → DMC X Y) (E : DMC X Z) (t : Weight)

theorem noisy_receiver (i : Fin 2) :
    project (noisy (product (D := fun _ : Fin 2 => Y) W E) t) (fun y => y.1 i) =
    noisy (W i) t := by
  unfold noisy
  rw [uniform_product,project_blend,receiver_product,receiver_product]

theorem noisy_eve :
    project (noisy (product (D := fun _ : Fin 2 => Y) W E) t) Prod.snd = noisy E t := by
  unfold noisy
  rw [uniform_product,project_blend,eve_product,eve_product]

open Lean in
run_cmd do
  for n in #[``project_blend, ``uniform_product, ``noisy_receiver, ``noisy_eve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
