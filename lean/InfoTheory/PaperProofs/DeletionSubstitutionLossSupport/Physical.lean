import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.JointLimit
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BridgeLimit

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Real Filter Topology

noncomputable def M (p : Path) (j : ℕ) := block (1-p.q j) (p.ρ j)
noncomputable def w (p : Path) (j : ℕ) := displacement (1-p.q j) (p.ρ j)
noncomputable def sites (p : Path) (T : ℝ) (j : ℕ) := ⌈T*M p j/p.q j⌉₊

theorem physical_scales (p : Path) :
    Tendsto (w p) atTop atTop ∧ Tendsto (M p) atTop atTop := by
  have h := scales_tendsto (d := fun j => 1-p.q j) (ρ := p.ρ)
    (by
      filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hj h
      exact ⟨sub_pos.mpr hj.2,sub_lt_self _ hj.1,h⟩)
    (p.bias.mono_right nhdsWithin_le_nhds) p.regime
  exact ⟨h.2.1,h.2.2.2⟩

theorem expected_length (p : Path) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun j => (sites p T j:ℝ)*p.q j/M p j) atTop (𝓝 T) := by
  have h := (physical_scales p).2
  have he : Tendsto (fun j => T + 1/M p j) atTop (𝓝 T) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := T)).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [p.survival,h.eventually (eventually_gt_atTop 0)] with j hj hm
    rw [le_div_iff₀ hm,← div_le_iff₀ hj.1]
    exact Nat.le_ceil _
  · filter_upwards [p.survival,h.eventually (eventually_gt_atTop 0)] with j hj hm
    have hp := hj.1
    have ha := Nat.ceil_lt_add_one (show 0 ≤ T*M p j/p.q j by positivity)
    rw [div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
    unfold sites
    have hh := mul_lt_mul_of_pos_right ha hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hh
    linarith [hj.2]

theorem sites_top (p : Path) {T : ℝ} (hT : 0 < T) : Tendsto (sites p T) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [p.survival,(physical_scales p).2.eventually
    (eventually_ge_atTop ((b:ℝ)/T))] with j hj hm
  have hh := (div_le_iff₀ hT).mp hm
  have he : (b:ℝ) ≤ (sites p T j:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    rw [le_div_iff₀ hj.1]
    nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg b) hj.2.le]
  exact_mod_cast he

theorem conditional_scale (p : Path) {T : ℝ} (hT : 0 < T) (k : ℕ → ℝ)
    (hk : Tendsto (fun j => k j / ((sites p T j:ℝ)*p.q j)) atTop (𝓝 1))
    (hd : Tendsto (fun j => ((sites p T j:ℝ)-k j) /
      ((sites p T j:ℝ)*(1-p.q j))) atTop (𝓝 1)) :
    Tendsto (fun j => timeScale (sites p T j) (k j) (w p j)) atTop (𝓝 T) := by
  have hn : Tendsto (fun j => (sites p T j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (sites_top p hT)
  have he : Tendsto (fun j => (sites p T j:ℝ)/((sites p T j:ℝ)-1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun j => (sites p T j:ℝ)-1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [hn.eventually (eventually_ge_atTop (b+1))] with j hj
      exact le_sub_iff_add_le.mpr hj
    have hx := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hsub)
    rw [add_zero] at hx
    apply hx.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 1)] with j hj
    have : (sites p T j:ℝ)-1 ≠ 0 := by linarith
    field_simp
    <;> ring
  have ht := ((hk.mul hd).mul (expected_length p hT)).mul he
  rw [one_mul,one_mul,mul_one] at ht
  apply ht.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 1),p.survival,
    (physical_scales p).2.eventually (eventually_gt_atTop 0)] with j hj hq hm
  have hn' : 0 < (sites p T j:ℝ) := by linarith
  have hn₁ : (sites p T j:ℝ)-1 ≠ 0 := by linarith
  have hp := hq.1
  have hd' := sub_pos.mpr hq.2
  have hw : w p j ^ 2 = (1-p.q j)*M p j := Real.sq_sqrt (mul_nonneg hd'.le hm.le)
  unfold timeScale
  rw [hw]
  field_simp

run_cmd do
  for result in #[``physical_scales, ``expected_length, ``sites_top, ``conditional_scale] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
