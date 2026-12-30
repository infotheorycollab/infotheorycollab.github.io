import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Exhaust
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

namespace Exhaustion
variable {P Q : GroupPMF G} (E : Exhaustion P)

theorem entropy_limit (hp : P.HasFiniteEntropy) :
    Tendsto (fun n => (E.law n).entropy) atTop (𝓝 P.entropy) := by
  have h := (countable_truncation_tendsto (m := 1) (fun _ => P) (fun _ => hp)
    (fun _ => E.sets) (fun _ n => E.mono (Nat.le_succ n)) (fun _ => E.cover) (fun _ => E.pos)).1
  change Tendsto (fun n => ((dirac 0).conv (E.law n)).entropy)
    atTop (𝓝 ((dirac 0).conv P).entropy) at h
  simpa only [dirac_zero_conv] using h

theorem conv_limit (D : Exhaustion Q) (hp : P.HasFiniteEntropy) (hq : Q.HasFiniteEntropy) :
    Tendsto (fun n => ((E.law n).conv (D.law n)).entropy) atTop (𝓝 (P.conv Q).entropy) := by
  let Y : Fin 2 → GroupPMF G := ![P,Q]
  let L : Fin 2 → ℕ → Finset G := ![E.sets,D.sets]
  have hf : ∀ i, (Y i).HasFiniteEntropy := by intro i; fin_cases i <;> [exact hp; exact hq]
  have hm : ∀ i n, L i n ⊆ L i (n+1) := by
    intro i n
    fin_cases i <;> [exact E.mono (Nat.le_succ n); exact D.mono (Nat.le_succ n)]
  have hc : ∀ i x, x ∈ (Y i).support → ∃ n, x ∈ L i n := by
    intro i; fin_cases i <;> [exact E.cover; exact D.cover]
  have hw : ∀ i n, 0 < ∑ x ∈ L i n, (Y i).pmf x := by
    intro i; fin_cases i <;> [exact E.pos; exact D.pos]
  have h := (countable_truncation_tendsto Y hf L hm hc hw).1
  change Tendsto (fun n => (((dirac 0).conv (E.law n)).conv (D.law n)).entropy)
    atTop (𝓝 (((dirac 0).conv P).conv Q).entropy) at h
  simpa only [dirac_zero_conv] using h

theorem plus_limit (hp : P.HasFiniteEntropy) :
    Tendsto (fun n => plus (E.law n)) atTop (𝓝 (plus P)) :=
  (E.conv_limit E hp hp).sub (E.entropy_limit hp)
end Exhaustion

open Lean in
run_cmd do
  for n in #[``Exhaustion.entropy_limit, ``Exhaustion.conv_limit, ``Exhaustion.plus_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
