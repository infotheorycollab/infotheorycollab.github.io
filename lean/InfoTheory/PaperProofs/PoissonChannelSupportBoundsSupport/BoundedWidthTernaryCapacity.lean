import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryBranch
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryObjective
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryContact

/-!
# Local capacity profile at the binary to ternary transition

The stationary branch gives the optimizer on the right. The signed
mutual-information objective permits differentiating its capacity gain
through the binary face.
-/

open Filter Set
open scoped ContDiff Topology
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The center mass and the capacity gain at a fixed transverse
two-to-three transition. The coefficient is the actual Poisson Gram Schur
complement and the slope of the optimized binary contrast. -/
theorem poissonTernaryCapacity_of_transverse_contact
    {b a p t g : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hpl : 1 / 4 < p) (hpr : p < 3 / 4) (htₗ : -a < t) (htᵣ : t < a)
    (hzero : poissonTernaryKKTSystem b (a, p, 0, t) = 0)
    (hneg : deriv (deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s))) t < 0)
    (hleft : deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s)) (-a) < 0)
    (hright : 0 < deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s)) a)
    (hgap : ∀ s ∈ Icc (-a) a, s ≠ -a → s ≠ t → s ≠ a →
      centeredPoissonTernaryDiv b ((a, p, 0, t), s) <
        centeredPoissonTernaryDiv b ((a, p, 0, t), -a))
    (hg : 0 < g) {bin : ℝ → ℝ × ℝ × ℝ} (hbin₀ : bin a = (p, 0, t))
    (hbin : ContDiffAt ℝ 2 bin a)
    (hbinar : ∀ᶠ u in 𝓝 a, (poissonTernaryKKTSystem b (u, bin u)).1 = 0)
    (hbinq : ∀ᶠ u in 𝓝 a, (bin u).2.1 = 0)
    (hcross : HasDerivAt (fun u => (poissonTernaryKKTSystem b (u, bin u)).2.1) g a)
    (hcapL : ∀ᶠ u in 𝓝 a, u ≤ a →
      dtpcCapNats (b ^ 2) (2 * b * u + u ^ 2) (2 * b * u + u ^ 2) =
        centeredPoissonTernaryMI b (u, bin u)) :
    let lo := b ^ 2
    let mid := (b + (a + t) / 2) ^ 2
    let hi := (b + a) ^ 2
    let Q := fun y => (1 - p) * poissonPmf lo y + p * poissonPmf hi y
    let d₁ := fun y => poissonPmf hi y - poissonPmf lo y
    let d₂ := fun y => poissonPmf mid y - poissonPmf lo y
    let S := (∑' y, d₂ y ^ 2 / Q y) - (∑' y, d₁ y * d₂ y / Q y) ^ 2 / (∑' y, d₁ y ^ 2 / Q y)
    let cap := fun u => dtpcCapNats (b ^ 2) (2 * b * u + u ^ 2) (2 * b * u + u ^ 2)
    let binary := fun u => centeredPoissonTernaryMI b (u, bin u)
    0 < S ∧ ContDiffAt ℝ 1 cap a ∧
      HasDerivWithinAt (deriv cap) (deriv (deriv binary) a) (Iio a) a ∧
      HasDerivWithinAt (deriv cap) (deriv (deriv binary) a + g ^ 2 / S) (Ioi a) a ∧
      Tendsto (fun u => (cap u - binary u) / (u - a) ^ 2) (𝓝[>] a) (𝓝 (g ^ 2 / (2 * S))) ∧
      ∃ z : ℝ → ℝ × ℝ × ℝ, HasDerivAt (fun u => (z u).2.1) (g / S) a ∧ z a = (p, 0, t) ∧
        Tendsto (fun u => (z u).2.1 / (u - a)) (𝓝[>] a) (𝓝 (g / S)) ∧
        ∀ᶠ u in 𝓝[>] a, -u < (z u).2.2 ∧ (z u).2.2 < u ∧
          ∃ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 3 ∧
            ∃ i, opt.pts i = (b + (u + (z u).2.2) / 2) ^ 2 - b ^ 2 ∧ opt.w.pmf i = (z u).2.1 := by
  intro lo mid hi Q d₁ d₂ S cap binary
  let J := centeredPoissonTernaryMI b
  let G := fun u => (poissonTernaryKKTSystem b (u, bin u)).2.1
  let q := (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  have hp : 0 < p := by linarith
  have hpp : p < 1 := by linarith
  have hcrit : deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s)) t = 0 :=
    congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hzero
  obtain ⟨z, hz₀, hz, hS, hqz, hKKT, hfeas⟩ :=
    poissonTernaryStationaryBranch_of_transverse_binary hb ha hpl.le hpr.le htₗ htᵣ hzero hcrit hneg hg
      hbin₀ (hbin.differentiableAt (by norm_num)) hbinar hbinq hcross
  have hglobal := poissonTernaryStationaryBranch_eventually_KKT hb ha hp hpp htₗ htᵣ
    hz₀ hz hKKT hneg hleft hright hgap
  have hpu : ∀ᶠ u in 𝓝[>] a, 0 < u :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ u : ℝ in 𝓝 a, 0 < u from Ioi_mem_nhds ha)
  have hopt :
      ∀ᶠ u in 𝓝[>] a, cap u = J (u, z u) ∧
        ∃ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 3 ∧
          ∃ i, opt.pts i = (b + (u + (z u).2.2) / 2) ^ 2 - b ^ 2 ∧ opt.w.pmf i = (z u).2.1 := by
    filter_upwards [hpu, hfeas, hKKT.filter_mono nhdsWithin_le_nhds, hglobal.filter_mono nhdsWithin_le_nhds]
      with u hu hfe hk hg
    obtain ⟨hc, ho⟩ := poissonOptimizer_of_centeredTernaryKKT hb hu hfe.1 hfe.2.1 hfe.2.2.1
      hfe.2.2.2.1 hfe.2.2.2.2 hk hg
    refine ⟨?_, ho⟩
    have hR := congrArg Prod.fst hk
    have hM := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hk
    change centeredPoissonTernaryDiv b ((u, z u), u) -
      centeredPoissonTernaryDiv b ((u, z u), -u) = 0 at hR
    change centeredPoissonTernaryDiv b ((u, z u), (z u).2.2) -
      centeredPoissonTernaryDiv b ((u, z u), -u) = 0 at hM
    change dtpcCapNats (b ^ 2) (2 * b * u + u ^ 2) (2 * b * u + u ^ 2) = J (u, z u)
    rw [hc]
    dsimp only [J, centeredPoissonTernaryMI]
    rw [sub_eq_zero.mp hR, sub_eq_zero.mp hM]
    ring
  have hJ : ContDiffAt ℝ 2 J (a, p, 0, t) :=
    centeredPoissonTernaryMI_contDiffAt hb ha hp hpp htₗ htᵣ 2
  have hTnear : Tendsto (fun u => (u, z u)) (𝓝[>] a) (𝓝 (a, p, 0, t)) := by
    simpa only [id_eq, hz₀] using (continuousAt_id.prodMk hz.continuousAt).tendsto.mono_left
      (show 𝓝[>] a ≤ 𝓝 a from nhdsWithin_le_nhds)
  have hTgrad : ∀ᶠ u in 𝓝[>] a, ∀ v, fderiv ℝ J (u, z u) (0, v) = 0 := by
    have hJnear := (hJ.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
    filter_upwards [hpu, hfeas, hopt, hTnear.eventually hJnear] with u hu hf ho hd
    exact centeredPoissonTernaryMI_stationary_of_optimal hb hu hf.1 hf.2.1 hf.2.2.1
      hf.2.2.2.1 hf.2.2.2.2 ho.1.symm hd
  have hBinNear : ∀ᶠ u in 𝓝 a,
      0 < u ∧ 1 / 4 ≤ (bin u).1 ∧ (bin u).1 ≤ 3 / 4 ∧ -u < (bin u).2.2 ∧ (bin u).2.2 < u := by
    have hl : ContinuousAt (fun u => (bin u).2.2 + u) a := hbin.continuousAt.snd.snd.add continuousAt_id
    have hr : ContinuousAt (fun u => u - (bin u).2.2) a := continuousAt_id.sub hbin.continuousAt.snd.snd
    have hw : ContinuousAt (fun u => (bin u).1) a := hbin.continuousAt.fst
    have hwl : 1 / 4 < (bin a).1 := by simpa [hbin₀] using hpl
    have hwr : (bin a).1 < 3 / 4 := by simpa [hbin₀] using hpr
    have htl : 0 < (bin a).2.2 + a := by rw [hbin₀]; dsimp; linarith
    have htr : 0 < a - (bin a).2.2 := by rw [hbin₀]; dsimp; linarith
    filter_upwards [Ioi_mem_nhds ha, hw.eventually (Ioo_mem_nhds hwl hwr),
      hl.eventually (Ioi_mem_nhds htl), hr.eventually (Ioi_mem_nhds htr)] with u hu hw hl hr
    exact ⟨hu, hw.1.le, hw.2.le,
      by linarith [show 0 < (bin u).2.2 + u from hl],
      by linarith [show 0 < u - (bin u).2.2 from hr]⟩
  have hBgrad : ∀ᶠ u in 𝓝 a, ∀ v, fderiv ℝ J (u, bin u) (0, v) = G u * q v := by
    filter_upwards [hBinNear, hbinar, hbinq] with u hn ha' hq' v
    rcases hn with ⟨hu, hpₗ, hpᵣ, htₗ', htᵣ'⟩
    have he : bin u = ((bin u).1, 0, (bin u).2.2) := by
      exact Prod.ext rfl (Prod.ext hq' rfl)
    have h := centeredPoissonTernaryMI_binary_partial hb hu hpₗ hpᵣ htₗ' htᵣ' v
    rw [← he, ha', mul_zero, zero_add] at h
    change fderiv ℝ J (u, bin u) (0, v) = G u * v.2.1
    simpa only [G, mul_comm] using h
  have hG₀ : G a = 0 := by
    dsimp [G]
    rw [hbin₀, hzero]
    rfl
  obtain ⟨hΔ, hΔ₀, hΔ₁, hΔ₂⟩ := stationaryBranch_gain_curvature (q := q) hJ hbin₀ hz₀
    hbin (hz.of_le (by norm_num)) hG₀ hcross hBgrad hbinq hqz hTgrad
  have hk : g * (g / S) = g ^ 2 / S := by ring
  rw [hk] at hΔ₂
  let Δ := fun u => J (u, z u) - binary u
  let stitch := fun u => if u ≤ a then 0 else Δ u
  have hgain : (fun u => cap u - binary u) =ᶠ[𝓝 a] stitch := by
    have hopt' : ∀ᶠ u in 𝓝 a, a < u → cap u = J (u, z u) :=
      eventually_nhdsWithin_iff.mp (hopt.mono fun _ h => h.1)
    filter_upwards [hcapL, hopt'] with u hL hR
    by_cases h : u ≤ a
    · have hcapB : cap u = binary u := hL h
      simp [stitch, h, hcapB]
    · simp [stitch, Δ, h, hR (lt_of_not_ge h)]
  obtain ⟨hstitch, hleft', hright'⟩ := ternaryGain_stitched_curvature hΔ hΔ₀ hΔ₁ hΔ₂
  have hbinSmooth : ContDiffAt ℝ 2 binary a := by
    have hJ' : ContDiffAt ℝ 2 J (a, bin a) := by simpa only [hbin₀] using hJ
    exact ContDiffAt.comp (g := J) (f := fun u : ℝ => (u, bin u)) a hJ'
      (contDiffAt_id.prodMk hbin)
  have hcap : cap =ᶠ[𝓝 a] (fun u => stitch u + binary u) := by
    filter_upwards [hgain] with u hu
    change cap u - binary u = stitch u at hu
    linarith
  have hcapD : deriv cap =ᶠ[𝓝 a] fun u => deriv stitch u + deriv binary u := by
    filter_upwards [hcap.eventually_nhds, hstitch.eventually (by norm_num),
      hbinSmooth.eventually (by norm_num)] with u he hs hb
    have heu : cap =ᶠ[𝓝 u] fun v => stitch v + binary v := he
    exact (Filter.EventuallyEq.deriv_eq heu).trans (deriv_add (hs.differentiableAt one_ne_zero)
      (hb.differentiableAt (by norm_num)))
  have hbinD := ((hbinSmooth.derivWithin (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasDerivAt
  have hleftCap := (hleft'.add hbinD.hasDerivWithinAt).congr_of_eventuallyEq
    (hcapD.filter_mono nhdsWithin_le_nhds) hcapD.eq_of_nhds
  have hrightCap := (hbinD.hasDerivWithinAt.add hright').congr_of_eventuallyEq
    (hcapD.mono (fun _ he => he.trans (add_comm _ _)) |>.filter_mono nhdsWithin_le_nhds)
    (hcapD.eq_of_nhds.trans (add_comm _ _))
  have hweight : Tendsto (fun u => (z u).2.1 / (u - a)) (𝓝[>] a) (𝓝 (g / S)) := by
    have hq₀ : (z a).2.1 = 0 := by rw [hz₀]
    simpa only [slope_fun_def_field, hq₀, sub_zero] using
      (hasDerivAt_iff_tendsto_slope_left_right.mp hqz).2
  refine ⟨hS, (hstitch.add (hbinSmooth.of_le (by norm_num))).congr_of_eventuallyEq hcap,
    by simpa only [zero_add] using hleftCap, hrightCap, ?_, z, hqz, hz₀, hweight, ?_⟩
  swap
  · filter_upwards [hfeas, hopt] with u hf ho
    exact ⟨hf.2.2.2.1, hf.2.2.2.2, ho.2⟩
  have hlim := ternaryGain_right_quadratic hΔ hΔ₀ hΔ₁ hΔ₂
  have hcoef : (g ^ 2 / S) / 2 = g ^ 2 / (2 * S) := by rw [div_div, mul_comm S]
  rw [hcoef] at hlim
  apply hlim.congr'
  filter_upwards [hopt] with u hu
  change Δ u / (u - a) ^ 2 = (cap u - binary u) / (u - a) ^ 2
  rw [hu.1]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryCapacity_of_transverse_contact
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
