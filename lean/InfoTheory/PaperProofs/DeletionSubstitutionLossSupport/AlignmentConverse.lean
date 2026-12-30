import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankControl
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Radius
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ReplacementLimit
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology MeasureTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {b m : ℕ} {T δ s a ε : ℝ}
noncomputable section

theorem alignment_charge (p : Path) (hT : 2 ≤ T) (hb : 0 < b) (ht : (b:ℝ)*δ = T)
    (hm : 1 ≤ m) (hd : 0 < δ) (hs : 0 < s) (ha : 0 < a)
    (g : Fin b → ℝ) (hu : ∀ i, g i ∈ Set.Icc 0 T) (hf : ∀ i, g i/T=i.val/(b:ℝ)) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))), blockLoss hr hq P ≤ 100*T →
    empiricalCost P hq g T δ s m (rankSites p T b j) (rankLag p T δ s b j) ≤
      (∑ x, P.pmf x * alignment hr hq x) + a +
      2*T/s*(√δ + slack T*a) + (2*δ*s⁻¹*b)*a := by
  have hT' : 0 < T := by linarith
  filter_upwards [radius_estimate p hT ha,rankSites_estimate p hT' hb,
    rank_controls p hT' hb ht hd hs ha,rankLag_metric p T b hd hs,
    (Observation.replacement_limit p hT').eventually (gt_mem_nhds ha),
    (p.bias.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    mask_coupling p hT' g hu ha] with j h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro hr hq P hp
  obtain ⟨hw,hD,hD',hd₁,hd₂,hv,hh⟩ := h₁
  obtain ⟨hrv,hgd⟩ := hh hr hq P hp
  obtain ⟨hR,hF,hF'⟩ := h₂
  obtain ⟨hl,hv₁,hv₂⟩ := h₃
  obtain ⟨C,hc,hc'⟩ := h₇ hq
  have hw' : 0 < w p j := by linarith
  have hh' := empirical_bound hr h₆.le hq P g hw' hD hR hF hf
    (show 0 < (√δ+a)*w p j by positivity) (mul_pos ha hw')
    (show 0 < (T+1)*w p j by positivity) hv₁ hv₂ hv hm hs hd.le h₄ C hc
  exact hh'.trans (add_le_add (add_le_add (add_le_add le_rfl h₅.le)
    (budget_bound hq ha hw hT ht hs hd (NeZero.pos _) P hd₁ hd₂ hrv hgd hF' hD' hl hv))
    (mul_le_mul_of_nonneg_left hc'.le (by positivity)))

theorem alignment_converse (p : Path) (hT : 2 ≤ T) (hb : 0 < b) (ht : (b:ℝ)*δ = T)
    (hm : 1 ≤ m) (hd : 0 < δ) (hs : 0 < s) (hε : 0 < ε)
    (g : Fin b → ℝ) (hu : ∀ i, g i ∈ Set.Icc 0 T) (hf : ∀ i, g i/T=i.val/(b:ℝ)) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))), blockLoss hr hq P ≤ 100*T →
    empiricalCost P hq g T δ s m (rankSites p T b j) (rankLag p T δ s b j) ≤
      (∑ x, P.pmf x * alignment hr hq x) + 2*T*√δ/s + ε := by
  let c := 1 + 2*T/s*slack T + 2*δ*s⁻¹*b
  have hT' : 0 < T := by linarith
  have hc : 0 < c := by unfold c slack; positivity
  filter_upwards [alignment_charge p hT hb ht hm hd hs (div_pos hε hc) g hu hf] with j hh
  intro hr hq P hp
  refine (hh hr hq P hp).trans_eq ?_
  have he := mul_div_cancel₀ ε hc.ne'
  unfold c at *
  linear_combination he

end

run_cmd do
  for result in #[``alignment_charge, ``alignment_converse] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
