import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Distance
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tuning

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory Filter Topology MeasureTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {T u : ℝ}

theorem tuned_bounds (p : Path) (hT : 2 ≤ T) (hu : 0 < u) (h : u^2 ≤ 1/2) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))), blockLoss hr hq P ≤ 100*T →
        0 < duration p T j ∧ (lag p u j:ℝ) ≤ u^2 * duration p T j ∧
        rawVariation hq P (lag p u j) ≤ 40000*u^2 * duration p T j ∧
        disagreement hq P ≤ 80003*u^2 * duration p T j := by
  filter_upwards [raw_eventually p hu h hT,tuning p hT hu h] with j hb ht
  intro hr hq P hg
  obtain ⟨hf,hl,hl',hr',hv,he⟩ := ht
  have hx : rawVariation hq P (lag p u j) ≤ 40000*u^2 * duration p T j :=
    hb hr hq P _ hl hg
  have hy := disagreement_bound hq P (lag p u j) hr' hv
  change _ ≤ _ + duration p T j * (2+(T+1)*w p j) at hy
  refine ⟨hf,hl',hx,?_⟩
  have hd : 0 < (lag p u j:ℝ) := by unfold lag; positivity
  apply le_of_mul_le_mul_left _ hd
  linarith [mul_le_mul_of_nonneg_left hx hd.le,mul_le_mul_of_nonneg_left he hf.le,
    mul_le_mul_of_nonneg_left hl' hd.le]

/-- Uniform small-bias agreement, Lemma 4 first conclusion. -/
theorem agreement (p : Path) (hT : 2 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))), blockLoss hr hq P ≤ 100*T →
      (∑ x, P.pmf x * ∑ v, (masks hq (sites p T j)).pmf v *
        ∫ t in Set.Ico 0 (duration p T j),
          |sign (input (p.q j) x t)-sign (sample x v t)|) / duration p T j ∈ Set.Ico 0 ε := by
  let u := √(min (1/2) (ε/200000))
  have h1 : 0 < min (1/2) (ε/200000) := by positivity
  have hu : 0 < u := sqrt_pos.mpr h1
  have he : u^2 = min (1/2) (ε/200000) := sq_sqrt h1.le
  have ht : u^2 ≤ 1/2 := he.trans_le (min_le_left _ _)
  have hb : 2 * (80003*u^2) < ε := by linarith [he.trans_le (min_le_right _ _)]
  filter_upwards [tuned_bounds p hT hu ht] with j hj
  intro hr hq P hg
  obtain ⟨hf,_,_,h⟩ := hj hr hq P hg
  rw [show (∑ x, P.pmf x * ∑ v, (masks hq (sites p T j)).pmf v *
        ∫ t in Set.Ico 0 (duration p T j),
          |sign (input (p.q j) x t)-sign (sample x v t)|) = _ from l1_eq hq P]
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (disagreement_nonneg hq P)) hf.le,?_⟩
  rw [div_lt_iff₀ hf]
  linarith [mul_lt_mul_of_pos_right hb hf]

run_cmd do
  for result in #[``tuned_bounds, ``agreement] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
