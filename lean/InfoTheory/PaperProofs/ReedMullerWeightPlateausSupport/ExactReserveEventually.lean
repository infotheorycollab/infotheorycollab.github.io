import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExactReserveFinite
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.RmExactFromReserve

/-! The finite Reed–Muller reserve hypotheses hold along every interior rate limit. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc Finset
open scoped Topology

private theorem degree_eventually_le {r : ℕ → ℕ} {R : ℝ} (hR : R < 1)
    (hrate : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R)) :
    ∀ᶠ m in atTop, r m ≤ m := by
  filter_upwards [hrate.eventually (eventually_lt_nhds hR)] with m hm
  by_contra! h
  have hcmp : binomialRate m m ≤ binomialRate m (r m) := by
    unfold binomialRate
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h.le))
      (fun _ _ _ => Nat.cast_nonneg _)
  rw [binomialRate_full] at hcmp
  exact (not_lt_of_ge hcmp) hm

private theorem degree_eventual_reserve_bounds {r : ℕ → ℕ} {R : ℝ} (hR : R ∈ Set.Ioo 0 1)
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R)) (t : ℕ) :
    ∀ᶠ m in atTop, 100 ≤ m ∧ t ≤ r m ∧ 2 ≤ m-r m ∧ 49*m ≤ 100*r m := by
  have hfrac := reedMuller_degree_ratio_tendsto (m := id) tendsto_id
    (degree_eventually_le hR.2 hr) hR hr
  have hband := hfrac.eventually (Ioo_mem_nhds (by norm_num : (49/100:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) < 51/100))
  filter_upwards [eventually_ge_atTop (100*(t+1)),hband] with m hm hb
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hl := (lt_div_iff₀ hp).1 hb.1
  have hu := (div_lt_iff₀ hp).1 hb.2
  have hlow : 49*m ≤ 100*r m := by
    exact_mod_cast (show 49*(m:ℝ) ≤ 100*(r m:ℝ) by linarith)
  have hupp : 100*r m ≤ 51*m := by
    exact_mod_cast (show 100*(r m:ℝ) ≤ 51*(m:ℝ) by linarith)
  omega

/-- Along every interior rate limit and lattice-compatible moving weight,
each fixed annular main-block family eventually injects into the shell. -/
theorem reedMuller_annular_reserve_eventual_injection
    {r w : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioc 0 (1/2))
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hw : Tendsto (fun m => (w m:ℝ)/(2:ℝ)^m) atTop (𝓝 x))
    (hD : ∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ w m) :
    ∀ s ≥ 4, 1/(2:ℝ)^s < x →
      ∃ L : ℕ, L+9*2^s=(2^s-1)^2 ∧ ∀ᶠ m in atTop,
        (prefixAnnularCount m (r m) (s+s) (x-1/(2:ℝ)^s) x)^L ≤
          weightCount (indexedReedMuller m (r m)) (w m) := by
  intro s hs hεx
  obtain ⟨V,W,M,hV,hW,hM,hVc,hWc,hMc⟩ := exists_three_prefix_regions hs
  refine ⟨M.card,hMc,?_⟩
  let t := s+s
  let ε := 1/(2:ℝ)^s
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hclose : ∀ᶠ m in atTop, |(w m:ℝ)/(2:ℝ)^m-x| ≤ ε*x/2 := by
    filter_upwards [Metric.tendsto_nhds.1 hw (ε*x/2) (div_pos (mul_pos hε hx.1) (by norm_num))] with m hm
    exact (by simpa only [Real.dist_eq] using hm : |(w m:ℝ)/(2:ℝ)^m-x| < ε*x/2).le
  have hsmall := three_times_exponential_fraction_tendsto_zero.eventually
    (eventually_le_nhds (show 0 < 10*ε*x by exact mul_pos (mul_pos (by norm_num) hε) hx.1))
  filter_upwards [degree_eventual_reserve_bounds hR hr t,valuationSubprefixes_eventually_budget t,
    hclose,hsmall,hD] with m hdeg hL hmClose hmSmall hmD
  obtain ⟨hm,hrt,hd,hrm⟩ := hdeg
  let u := r m-t
  let d := m-r m
  have hN : t+(u+d) = m := by dsimp [u,d]; omega
  have hR' : u+t = r m := by dsimp [u]; omega
  have hS : u+d = m-t := by dsimp [u,d]; omega
  have hFinite := exact_shell_from_annular_prefixes (r := u) (d := d) (w := w m)
    hV hVc hW hWc hM hMc hs hx.1 hx.2 hεx
    (by rwa [hN]) (by rwa [hN,hR']) hd (by rwa [hN])
    (by rwa [hN]) (by rwa [hN]) (by rwa [hN,hR'])
  rw [hN,hR',hS] at hFinite
  exact hFinite

open Lean in
run_cmd do
  for ax in ← collectAxioms ``reedMuller_annular_reserve_eventual_injection do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in eventual exact reserve construction"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
