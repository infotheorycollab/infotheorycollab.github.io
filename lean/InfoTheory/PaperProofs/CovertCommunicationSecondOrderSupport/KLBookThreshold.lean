import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookSelection

/-! Theorem 3(3). At the critical key coefficient the fractional-moment
bound gives a vanishing excess proportional to 1 / √(log w). -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem klBook_threshold (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : 0 < binaryVariance W) :
    let D := klNats (dmcRow W true) (dmcRow W false)
    let V := binaryVariance W
    ∃ C > 0, ∀ ε > 0, ∀ᶠ w : ℕ in atTop, ∀ n L : ℕ, ∀ h : w ≤ n, ∀ hL : 0 < L,
      w*D + √(V*w*log w) + C*log w ≤ log L →
      let N := iidDist (dmcRow W false) n
      let F := binaryShell (dmcRow W false) (dmcRow W true) h
      (∑ X : Fin L → ShellWord n w, klNats (klBook_raw W hL X) N) /
          Fintype.card (Fin L → ShellWord n w) ≤ klNats F N + ε := by
  intro D V
  have hv' : 0 < V := hv
  obtain ⟨b,hb,hcov⟩ := klBook_shell W hw
  refine ⟨2+b^3/V,by positivity,?_⟩
  intro ε hε
  let t := fun w : ℕ => √(log w / (w*V))
  have hg : Tendsto (fun w : ℕ => log w) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hη : Tendsto (fun w : ℕ => 1/(w:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun w : ℕ => √V/√(log w)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hg)
  have ht : Tendsto t atTop (𝓝 0) := by
    have h : Tendsto (fun w : ℕ => log w / (w:ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (isLittleO_log_rpow_atTop
        (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa only [zero_div,sqrt_zero,t,div_div] using (h.div_const V).sqrt
  have hs := hη.add hu
  rw [zero_add] at hs
  filter_upwards [hs.eventually (gt_mem_nhds hε),ht.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds (by positivity : 0 < 1/b)),eventually_gt_atTop 1]
    with w hsmall ht1 ht2 hw' n L h hL hsize
  have hw1 : (1:ℝ) < w := by exact_mod_cast hw'
  have hp := zero_lt_one.trans hw1
  have hl := log_pos hw1
  have ht0 : 0 < t w := by unfold t; positivity
  have hlog : (w:ℝ)*V*(t w)^2 = log w := by
    unfold t
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have hroot : (w:ℝ)*V*t w = √(V*w*log w) := by
    rw [← hlog,show V*w*((w:ℝ)*V*(t w)^2) = ((w:ℝ)*V*t w)^2 by ring,
      sqrt_sq (by positivity)]
  have hη' : 0 < 1/(w:ℝ)^2 := by positivity
  have hth : (w:ℝ)*D + w*V*t w + w*(t w)^2*b^3 - log (1/(w:ℝ)^2) ≤ log L := by
    have he : (w:ℝ)*(t w)^2*b^3 = b^3/V*log w := by
      rw [← hlog]
      field_simp
    rw [hroot,he,one_div,log_inv,log_pow]
    norm_num
    linarith only [hsize]
  have hh := hcov h hL ht0 ht1.le ((lt_div_iff₀ hb).mp ht2).le hη' hth
  change _ ≤ _ + 1/(w:ℝ)^2 + exp (-(w*V*t w^2)/2)/t w at hh
  have he : exp (-(w*V*t w^2)/2)/t w = √V/√(log w) := by
    rw [hlog,neg_div,← log_sqrt hp.le,exp_neg,exp_log (sqrt_pos.mpr hp)]
    unfold t
    rw [sqrt_div hl.le,sqrt_mul hp.le]
    field_simp
  rw [he,add_assoc] at hh
  exact hh.trans (add_le_add le_rfl hsmall.le)

end
open Lean in
run_cmd do
  for decl in [``klBook_threshold] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
