import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Entropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Filter Topology Real

theorem revealed_limit :
    Tendsto (fun ρ : ℝ => revealed ρ / ρ^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  have h : Tendsto (fun ρ : ℝ => 3*ρ^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).pow 2).const_mul 3
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    h.eventually (gt_mem_nhds hε)] with ρ hp hl he
  change 0 < ρ at hp
  change ρ < 1/2 at hl
  rw [Real.dist_eq, show revealed ρ / ρ^2 - 1/2 = (revealed ρ - ρ^2/2)/ρ^2 by
    field_simp, abs_div, abs_of_pos (by positivity : 0 < ρ^2)]
  refine lt_of_le_of_lt ?_ (show 3*ρ^2 < ε from he)
  rw [div_le_iff₀ (by positivity : 0 < ρ^2)]
  exact (revealed_taylor hp.le hl.le).trans (by ring_nf; exact le_rfl)

/-- Two-site gap, assuming the one- and two-survivor information bounds
combined with their event weights. Bias can be negative in the product term. -/
theorem two_site_gap {ρ v L : ℝ} (hp : 0 < ρ) (hl : ρ < 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : v*revealed ρ/2 + revealed |ρ^2*(1-2*v)|/4 ≤ revealed ρ - L) :
    0 < min (revealed ρ/8) (revealed (ρ^2/2)/4) ∧
    min (revealed ρ/8) (revealed (ρ^2/2)/4) ≤ revealed ρ - L := by
  have hc := revealed_pos hp hl.le
  have hsq : ρ^2 ≤ 1 := by nlinarith
  have hb : |ρ^2*(1-2*v)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hsq).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  constructor
  · exact lt_min (by positivity) (div_pos (revealed_pos (by positivity) (by linarith))
      (by norm_num))
  apply le_trans _ h
  rcases le_total (1/4) v with hlarge | hsmall
  · apply min_le_of_left_le
    have hn := revealed_mono (le_refl 0) (abs_nonneg _) hb
    rw [show revealed 0 = 0 by simp [revealed, one_div]] at hn
    nlinarith
  · apply min_le_of_right_le
    have ha : ρ^2/2 ≤ |ρ^2*(1-2*v)| := by
      apply le_trans _ (le_abs_self _)
      nlinarith [mul_nonneg (sq_nonneg ρ) (show 0 ≤ 1/4-v by linarith)]
    linarith [revealed_mono (by positivity) ha hb, mul_nonneg hv hc.le]

/-- Convert the absolute high-deletion equivalent in nats to the ratio
expansion, with the coefficient doubled by the revealed-mask limit. -/
theorem ratio_limit {L : ℝ → ℝ} {κ : ℝ}
    (h : Tendsto (fun ρ : ℝ => (revealed ρ - L ρ)/ρ^(12/5:ℝ)) (𝓝[>] 0) (𝓝 κ)) :
    Tendsto (fun ρ : ℝ => (1 - L ρ / revealed ρ)/ρ^(2/5:ℝ)) (𝓝[>] 0) (𝓝 (2*κ)) := by
  rw [show 2*κ = κ/(1/2) by ring]
  apply (h.div revealed_limit (by norm_num)).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with ρ hp hl
  change 0 < ρ at hp
  change ρ < 1 at hl
  have hc := revealed_pos hp hl.le
  have hpow : ρ^(12/5:ℝ) = ρ^2 * ρ^(2/5:ℝ) := by
    rw [show (12/5:ℝ) = (2:ℕ) + 2/5 by norm_num, Real.rpow_add hp, Real.rpow_natCast]
  dsimp
  rw [hpow]
  field_simp

run_cmd do
  for result in #[``revealed_limit, ``two_site_gap, ``ratio_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
