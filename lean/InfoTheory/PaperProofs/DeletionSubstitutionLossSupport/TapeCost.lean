import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TapeEnergy
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MaskPairs
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GroupMasks
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open InfoTheory.Bridge (sum_pmf_mul_comp)
open Translation (row cost energyAt avgEnergy retained)
variable [NeZero R] {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem tape_output (P : Cell m) (e : Fin k ↪o Fin n) (y : Word k) :
    (Observation.effective hr (tapeLaw n R P) (restrictTape e)).pmf y =
      (Walsh.output (tapeInput R P e) hr).pmf y :=
  sum_pmf_mul_comp (tapeLaw n R P) (restrictTape e) (fun z => (row hr z).pmf y)

theorem tape_ordered (P : Cell m) (e : Fin k ↪o Fin n) (u : Word k)
    (i j : Fin (count u)) :
    Walsh.ordered (tapeInput R P ((siteAt u).trans e)) i j =
      Walsh.ordered (tapeInput R P e) (siteAt u i) (siteAt u j) := by
  rw [Walsh.ordered,Walsh.ordered]
  by_cases h : i < j
  · rw [if_pos h,if_pos ((siteAt u).strictMono h),tape_correlation P _ _ _ h.le,
      tape_correlation P _ _ _ ((siteAt u).monotone h.le)]
    rfl
  rw [if_neg h,if_neg (mt (siteAt u).lt_iff_lt.mp h)]

theorem tape_expected_pairs (P : Cell m) (e : Fin k ↪o Fin n) :
    ∑ u, (masks hq k).pmf u *
      Walsh.pairSum (tapeInput R P ((siteAt u).trans e)) Finset.univ ≤
      q^2 * (k*tickEnergy R P) := by
  simp only [Walsh.pairSum,tape_ordered]
  rw [mask_pairs hq (Walsh.ordered (tapeInput R P e)) (fun i => by simp [Walsh.ordered])]
  exact mul_le_mul_of_nonneg_left (tape_energy P e) (sq_nonneg _)

theorem tape_row_cost (P : Cell m) (e : Fin k ↪o Fin n) (u : Word k) (hl : ρ ≤ 1/2) :
    energyAt hr (tapeLaw n R P) (retained u (restrictTape e)) ≤
      ρ^4 * Walsh.pairSum (tapeInput R P ((siteAt u).trans e)) Finset.univ / 2 +
      (Walsh.K+2)*((count u:ℝ)*ρ^2)^3 := by
  have he : retained u (restrictTape e : Tape n m R → Word k) =
      restrictTape ((siteAt u).trans e) := by
    funext t i
    exact extract_site _ _ _
  rw [he]
  unfold energyAt cost
  simp_rw [tape_output]
  exact Translation.word_energy hr hl _ (tape_symmetric P _)

def residueCost (ρ v : ℝ) :=
  (Walsh.K+2)*(ρ^2)^3*(v^3+3*v^2+v)

theorem tape_cost (P : Cell m) (e : Fin k ↪o Fin n) (hl : ρ ≤ 1/2) :
    avgEnergy hr hq (tapeLaw n R P) (restrictTape e) ≤
      ρ^4/2*q^2*(k*tickEnergy R P) + residueCost ρ (k*q) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (tape_row_cost (R := R) hr P e u hl) ((masks hq k).nonneg u)
  let S (u : Word k) := Walsh.pairSum (tapeInput R P ((siteAt u).trans e)) Finset.univ
  have he (u : Word k) : (masks hq k).pmf u *
      (ρ^4 * S u / 2 + (Walsh.K+2)*((count u:ℝ)*ρ^2)^3) =
      ρ^4/2*((masks hq k).pmf u*S u) +
      (Walsh.K+2)*(ρ^2)^3*((masks hq k).pmf u*(count u:ℝ)^3) := by ring
  change _ ≤ ∑ u, (masks hq k).pmf u * (ρ^4 * S u / 2 + (Walsh.K+2)*((count u:ℝ)*ρ^2)^3) at hh
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  apply hh.trans
  rw [mul_assoc (ρ^4/2),residueCost]
  have hK : 0 ≤ Walsh.K := by unfold Walsh.K; positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (tape_expected_pairs hq P e) (by positivity))
    (mul_le_mul_of_nonneg_left (Translation.count_cube hq k) (by positivity))

end

run_cmd do
  for result in #[``tape_output, ``tape_ordered, ``tape_expected_pairs, ``tape_row_cost, ``tape_cost] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
