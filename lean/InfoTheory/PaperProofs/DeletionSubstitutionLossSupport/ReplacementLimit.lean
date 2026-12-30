import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Replacement
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Extract

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

open Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge

theorem block_replacement {ρ q : ℝ} (hρ : 0 ≤ ρ) (hl : ρ ≤ 1/2)
    (hq : q ∈ Interior) (n : ℕ) (l : Word n → List (Signs ι))
    (hlen : ∀ m, (l m).length = count m) (p : Word n → ProbDist ι) :
    |∑ m, (masks hq n).pmf m * (info (sequence (bits hρ hl) (l m)) (p m) -
      info (sequence (noisy ρ) (l m)) (p m))| ≤ (n:ℝ)*q * (22*ρ^4) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← count_mean hq n,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m _
  rw [abs_mul,abs_of_nonneg ((masks hq n).nonneg m),mul_assoc,← hlen]
  exact mul_le_mul_of_nonneg_left (word_replacement hρ hl (l m) (p m)) ((masks hq n).nonneg m)

theorem replacement_limit (p : Path) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun j => (sites p T j:ℝ)*p.q j * (22*(p.ρ j)^4)) atTop (𝓝 0) := by
  have h := scales_tendsto (d := fun j => 1-p.q j) (ρ := p.ρ)
    (by
      filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hj hr
      exact ⟨sub_pos.mpr hj.2,sub_lt_self _ hj.1,hr⟩)
    (p.bias.mono_right nhdsWithin_le_nhds) p.regime
  apply (((expected_length p hT).mul_const 22).div_atTop h.2.2.1).congr'
  filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hq hr
  have ha : 0 < p.ρ j := hr
  have hd := sub_pos.mpr hq.2
  have hs : 0 < scale (1-p.q j) (p.ρ j) := by unfold scale; positivity
  unfold M block runLength
  field_simp

run_cmd do
  for result in #[``block_replacement, ``replacement_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
