import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalUpper

/-! Theorem 4 for the stationary renewal-cell source with N=n+1 cells.
The scale L is arbitrary subject to the stated asymptotic ratio. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ} {t p : ι → ℝ} {r : ℝ}

theorem bec_renewal_limit (n : ℕ) (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ 1)
    (h : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale (t i)) l (𝓝 r)) :
    Tendsto (fun i => (t i*Real.log 2-stationaryNats (erasureDmc (t i) (ht i) (hu i))
      (renewalSource n (L i)))/(t i)^(5/3:ℝ)) l (𝓝 (renewalCost deficit (n+1) r)) := by
  apply tends_sandwich
  intro ε he
  have hv := forecast_upper (θ := fun _ => 0) short_bec (fun _ => deficit_linear)
    n h hr hl (by simp; exact tendsto_const_nhds)
  filter_upwards [bec_renewal_lower n ht hu h hr hl he,forecast_ready n (renewal_scale_large h hr hl),
    hv.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with i hi hw hc
  exact ⟨hi,(div_le_div_of_nonneg_right (bec_renewal_finite hw _ (ht i) (hu i))
    (Real.rpow_nonneg (ht i) _)).trans (le_of_lt hc)⟩

theorem bsc_renewal_limit (n : ℕ) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (h : Tendsto (fun i => (1-2*p i)^2) l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale ((1-2*p i)^2)) l (𝓝 r)) :
    Tendsto (fun i => (Real.log 2-Real.binEntropy (p i)-stationaryNats (bsc (p i) (hp i) (hu i))
      (renewalSource n (L i)))/((1-2*p i)^2)^(5/3:ℝ)) l
      (𝓝 (renewalCost (fun x => x^2/2) (n+1) r)) := by
  apply tends_sandwich
  intro ε he
  have hb := forecast_denom n h hr hl
  have ha := (h.mono_right nhdsWithin_le_nhds).sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hb ha
  have hv := forecast_upper (θ := fun i => |1-2*p i|) short_bsc
    (fun x hx hy => by nlinarith) n h hr hl hb
  filter_upwards [bsc_renewal_lower n hp hu h hr hl he,forecast_ready n (renewal_scale_large h hr hl),
    hv.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)),hb.eventually (gt_mem_nhds zero_lt_one),
    ha.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i hi hw hc hd ha'
  exact ⟨hi,(div_le_div_of_nonneg_right (bsc_renewal_finite hw _ (hp i) (hu i) (le_of_lt ha') hd)
    (Real.rpow_nonneg (sq_nonneg _) _)).trans (le_of_lt hc)⟩

end
run_cmd do
  for result in #[``bec_renewal_limit, ``bsc_renewal_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
