import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Phi

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

variable {d a : ℝ} {D : ℕ → ℝ}

theorem cap_isAdmissible (ha : 0 < a) (m : ℕ) [NeZero m] :
    admissibleCap m a (cap (m+1)) := by
  intro t ht ht'
  have hu := cap_chain m ht ht'
  refine ⟨?_,hu.1.trans hu.2⟩
  rw [lune, lune_volume ht ht' ha, slicedLune, cap, Nat.add_sub_cancel]
  apply mul_le_mul_of_nonneg_left _ (div_pos (v_pos _) (v_pos _)).le
  apply sub_le_self
  apply intervalIntegral.integral_nonneg ht'.le
  intro x _
  exact pow_nonneg (sqrt_nonneg _) _

theorem elementary_isAdmissible (ha : 0 < a) (m : ℕ) [NeZero m] :
    admissibleCap m a (elementary (m+1)) := by
  intro t ht ht'
  have hu := cap_chain m ht ht'
  exact ⟨(cap_isAdmissible ha m t ht ht').1.trans hu.1, hu.2⟩

theorem half_isAdmissible (ha : 0 < a) (m : ℕ) [NeZero m] :
    admissibleCap m a (half (m+1)) := by
  intro t ht ht'
  have hu := cap_isAdmissible ha m t ht ht'
  exact ⟨hu.1.trans hu.2, le_rfl⟩

theorem simple_limit (ha : 0 < a) (hd : 1/2 ≤ d) (hD : Tendsto D atTop (𝓝 d)) :
    Tendsto (fun m : ℕ => (2:ℝ) ^ (((m:ℝ)+1)⁻¹:ℝ) * F (D m) a) atTop (𝓝 (F d a)) := by
  have hp : 0 < d := by linarith
  have hi : Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have ht : Tendsto (fun m => F (D m) a) atTop (𝓝 (F d a)) := by
    have hf : ContinuousAt (fun x => F x a) d := by
      unfold F radius cutoff
      fun_prop (disch := positivity)
    exact hf.tendsto.comp hD
  have hh := ((tendsto_const_nhds (x:=(2:ℝ))).rpow hi (Or.inl two_ne_zero)).mul ht
  rw [rpow_zero, one_mul] at hh
  exact hh

theorem optimality (ha : 0 < a) (hd : 1/2 ≤ d) (hD : Tendsto D atTop (𝓝 d))
    (hpos : ∀ᶠ m in atTop, 1/2 ≤ D m) (hg : Gap D)
    (K : ℕ → ℝ → ℝ) (hk : ∀ᶠ m in atTop, admissibleCap m a (K m)) :
    Tendsto (fun m => Phi m (D m) a) atTop (𝓝 (F d a)) ∧
    Tendsto (fun m => sInf (costs (m+1) (D m) a (K m))) atTop (𝓝 (F d a)) := by
  have hp : 0 < d := by linarith
  have hc := (hpos.and hk).mono fun _ h => radial_compare ha h.1 h.2
  have hu := simple_limit ha hd hD
  have hl : Tendsto (fun m => Phi m (D m) a) atTop (𝓝 (F d a)) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      have hr : 0 < radius a (cutoff d) := by unfold radius cutoff; positivity
      obtain ⟨R, hR, hlt⟩ := exists_between (max_lt hr ((div_lt_iff₀' hp).2 hb))
      obtain ⟨hr',hbr⟩ := max_lt_iff.mp hR
      have ht := (hD.mul_const R).eventually (lt_mem_nhds ((div_lt_iff₀' hp).1 hbr))
      filter_upwards [hc, ht, hpos, infeasible ha hd hD hg hr' hlt] with m h hm hn he
      apply hm.trans_le
      apply le_csInf h.1
      apply radial_lower hn hr'.le
      intro r hrr hsmall
      by_contra! hlt'
      have hm' : 0 < D m := by linarith
      exact he.not_ge ((mul_le_mul_of_nonneg_left (lune_anti m a hrr.le hlt'.le)
        (by positivity : 0 ≤ (2*D m)^(m+1))).trans hsmall.le)
    · intro b hb
      filter_upwards [hc, hu.eventually (gt_mem_nhds hb)] with m h hh using
        (h.2.1.trans h.2.2).trans_lt hh
  exact ⟨hl, tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hc.mono fun _ h => h.2.1) (hc.mono fun _ h => h.2.2)⟩

open Lean in
run_cmd do
  for result in [``cap_isAdmissible, ``elementary_isAdmissible, ``half_isAdmissible, ``simple_limit, ``optimality] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
