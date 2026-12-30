import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockRecovery
import Mathlib.Topology.Instances.EReal.Lemmas

/-! The limiting blocklength obstruction in Theorem 5(2), given exclusion by the zero interval. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open Asymptotics Filter Topology

/-- A sequence outside the prescribed zero intervals has the stated lower limit of blocklength
over log inverse distance. The extended-real lower limit allows divergence to infinity. -/
theorem thm_finite_block_depol_log_liminf {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hδ : Tendsto δ atTop (𝓝[>] 0))
    (houtside : ∀ k, deltaZeroN (n k) < δ k) :
    ((1 / Real.log 15 : ℝ) : EReal) ≤
      liminf (fun k => (((n k : ℝ) / Real.log (1 / δ k) : ℝ) : EReal)) atTop := by
  let N : ℕ → ℝ := fun k => n k
  let L : ℕ → ℝ := fun k => Real.log (1 / δ k)
  let C : ℝ := Real.log (64 * Real.log 12)
  have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
  have hN (k : ℕ) : 0 < N k := by
    unfold N
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hn k))
  have hlogBound (k : ℕ) : L k < N k * Real.log 15 + 2 * Real.log (N k) + C :=
    log_inv_delta_lt_of_gt_deltaZeroN (hn k) (houtside k)
  have hL : Tendsto L atTop atTop := by
    change Tendsto (fun k => Real.log (1 / δ k)) atTop atTop
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hδ)
  have hNtop : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun bound => ?_
    filter_upwards [hL.eventually_ge_atTop (bound * (Real.log 15 + 2) + C)] with k hk
    by_contra! hnk
    have hlogN := Real.log_le_sub_one_of_pos (hN k)
    have hmul := mul_lt_mul_of_pos_right hnk (show 0 < Real.log 15 + 2 by positivity)
    linarith [hlogBound k]
  have hlogSmall : Tendsto (fun k => Real.log (N k) / N k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hNtop
  have hconstSmall : Tendsto (fun k => C / N k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hNtop).const_mul C
  let bound : ℕ → ℝ := fun k => Real.log 15 + 2 * (Real.log (N k) / N k) + C / N k
  have hbound : Tendsto bound atTop (𝓝 (Real.log 15)) := by
    simpa [bound] using
      (tendsto_const_nhds (x := Real.log 15)).add (hlogSmall.const_mul 2) |>.add hconstSmall
  have hrecip : Tendsto (fun k => 1 / bound k) atTop (𝓝 (1 / Real.log 15)) :=
    tendsto_const_nhds.div hbound hlog15.ne'
  have hrecipExtended :
      Tendsto (fun k => ((1 / bound k : ℝ) : EReal)) atTop
        (𝓝 (((1 / Real.log 15 : ℝ) : EReal))) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hrecip
  rw [← hrecipExtended.liminf_eq]
  refine liminf_le_liminf ?_ (hu := isCobounded_ge_of_top) (hv := isBounded_ge_of_bot)
  filter_upwards [hL.eventually_ge_atTop 1] with k hk
  have hLpos : 0 < L k := lt_of_lt_of_le zero_lt_one hk
  have hnorm : L k / N k ≤ bound k := by
    apply (div_le_iff₀ (hN k)).2
    have hrewrite : bound k * N k = N k * Real.log 15 + 2 * Real.log (N k) + C := by
      unfold bound
      field_simp [(hN k).ne']
    rw [hrewrite]
    exact (hlogBound k).le
  have hrecip_le := one_div_le_one_div_of_le (div_pos hLpos (hN k)) hnorm
  exact EReal.coe_le_coe_iff.mpr (by simpa [one_div_div, N, L] using hrecip_le)

run_cmd do
  let result := ``thm_finite_block_depol_log_liminf
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
