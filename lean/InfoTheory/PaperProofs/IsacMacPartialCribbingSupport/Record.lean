import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Rectangle
import InfoTheory.Bridge.RateDistortion
import InfoTheory.Bridge.UniversalCoding
import InfoTheory.Known.Operational
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Bridge Known.Operational
variable {n : ℕ} {M : Type} [Fintype M]
abbrev Record (M A : Type) (n : ℕ) := (Fin n → A) × M
namespace Record

def symbol (i : Fin n) (x : Record M A n) := x.1 i

theorem word_subadd (p : ProbDist (Fin n → A)) :
    shannonEntropy p ≤ ∑ i, shannonEntropy (p.map (fun x => x i)) := by
  let f := fun x : Fin n → A => (x,())
  have hh := condEntropy_pi_le_sum n (p.map f)
  have h (i : Fin n) : condEntropy ((p.map f).map (fun xy => (xy.1 i,xy.2))) =
      shannonEntropy (p.map (fun x => x i)) := by
    rw [map_comp_eq]
    let g := fun a : A => (a,())
    change condEntropy (p.map (g ∘ fun x => x i)) = _
    rw [← map_comp_eq,condEntropy,← map_snd_eq_snd,
      shannonEntropy_map_of_injective g (fun _ _ h => congrArg Prod.fst h),map_comp_eq]
    rw [show Prod.snd ∘ g = fun _ => () from rfl,shannonEntropy_map_const,sub_zero]
  rw [condEntropy,← map_snd_eq_snd,map_comp_eq,
    shannonEntropy_map_of_injective f (fun _ _ h => congrArg Prod.fst h),
    show Prod.snd ∘ f = fun _ => () from rfl,shannonEntropy_map_const,sub_zero] at hh
  simpa only [h] using hh

theorem residual (p : ProbDist (Record M A n)) :
    shannonEntropy p ≤ condEntropy (p.map Prod.swap) +
      ∑ i, shannonEntropy (p.map (symbol i)) := by
  have h := word_subadd p.fst
  rw [← map_fst_eq_fst] at h
  simp_rw [map_comp_eq] at h
  rw [condEntropy,shannonEntropy_swap,snd_map_swap,← map_fst_eq_fst]
  exact (sub_add_cancel (shannonEntropy p) (shannonEntropy (p.map Prod.fst))).symm.le.trans
    (add_le_add_right h _)

theorem prior (a : ProbDist A) (m : ProbDist M) :
    shannonEntropy ((iidDist a n).prod m) = n * shannonEntropy a + shannonEntropy m := by
  rw [shannonEntropy_prod,shannonEntropy_iidDist]
end Record
open Lean in
run_cmd do
  for n in #[``Record.symbol, ``Record.word_subadd, ``Record.residual, ``Record.prior] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
