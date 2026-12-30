import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PieceLabels
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MixEnergy
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained coupled mix_energy)
open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero b] [NeZero L] [NeZero R] {ρ q : ℝ}

abbrev Draw (n b m R L : ℕ) := Label n b L → Tape n m R

def drawLaw (n R L : ℕ) [NeZero R] (P : Space b m) : ProbDist (Draw n b m R L) :=
  arrayLaw (fun i => tapeLaw n R (P i.1))

def encode (a : Fin L) (z : Draw n b m R L) : Word n :=
  fun x => tapeAt (z (label b a x)) x

def inputLaw (n R L : ℕ) [NeZero R] [NeZero L] (P : Space b m) : ProbDist (Word n) :=
  (ProbDist.uniform.prod (drawLaw n R L P)).map (Function.uncurry encode)

theorem input_sum (P : Space b m) (g : Word n → ℝ) :
    ∑ x, (inputLaw n R L P).pmf x * g x =
      ∑ a : Fin L, ProbDist.uniform.pmf a * ∑ z, (drawLaw n R L P).pmf z * g (encode a z) := by
  rw [inputLaw,← sum_pmf_mul_comp,Fintype.sum_prod_type]
  simp only [ProbDist.prod,mul_assoc,Function.uncurry,Finset.mul_sum]

theorem mapped_energy {α : Type} [Fintype α] (hr : ρ ∈ Interior) (P : ProbDist α)
    (f : α → Word n) (u : Word n) :
    energyAt hr (P.map f) (retained u id) = energyAt hr P (retained u f) := by
  have he (y) : (Observation.effective hr (P.map f) (retained u id)).pmf y =
      (Observation.effective hr P (retained u f)).pmf y :=
    (sum_pmf_mul_comp P f (fun z => (row hr (extract u z)).pmf y)).symm
  simp only [energyAt,cost,he]

theorem avg_input (hr : ρ ∈ Interior) (hq : q ∈ Interior) (P : Space b m) :
    avgEnergy hr hq (inputLaw n R L P) id ≤
      ∑ a : Fin L, ProbDist.uniform.pmf a * avgEnergy hr hq (drawLaw n R L P) (encode a) := by
  have he (u : Word n) :
      energyAt hr (inputLaw n R L P) (retained u id) ≤
        ∑ a : Fin L, ProbDist.uniform.pmf a * energyAt hr (drawLaw n R L P) (retained u (encode a)) := by
    rw [inputLaw,mapped_energy]
    have hh := mix_energy hr (ProbDist.uniform (α := Fin L)) (fun _ => drawLaw n R L P)
      (fun a => retained u (encode a)) (fun _ _ => 0) (ε := 0)
      (fun _ => by simp [ProbDist.sum_one])
    simp only [mul_zero,Finset.sum_const_zero,add_zero] at hh
    exact hh
  have h := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (he u) ((masks hq n).nonneg u)
  refine h.trans (le_of_eq ?_)
  simp only [avgEnergy,Finset.mul_sum,mul_left_comm ((masks hq n).pmf _) (ProbDist.uniform.pmf _)]
  rw [Finset.sum_comm]

theorem avg_encode (hr : ρ ∈ Interior) (hq : q ∈ Interior) (P : Space b m) (a : Fin L) :
    avgEnergy hr hq (drawLaw n R L P) (encode a) =
      ∑ i : Label n b L, avgEnergy hr hq (tapeLaw n R (P i.1))
        (restrictTape (pick (label b a) i)) :=
  avg_groups hr hq (label b a) (fun _ t => tapeAt t)
    (fun i : Label n b L => tapeLaw n R (P i.1))

end

run_cmd do
  for result in #[``input_sum, ``mapped_energy, ``avg_input, ``avg_encode] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
