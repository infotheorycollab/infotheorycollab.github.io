import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AnalyticCircleLocalChart
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBoundaryStraightening

/-! Boundary extensions and local one-sided images in the original
domain coordinates. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Metric Set
open scoped Topology

/-- Reflection in a straightening chart gives a nonsingular analytic
extension in the original coordinates. Every sufficiently near disk
point is attained in each neighborhood of the original interior side. -/
theorem HolomorphicBoundaryStraightening.extend_disk_coordinate {Ω : Set ℂ} {z : ℂ}
    (p : HolomorphicBoundaryStraightening Ω z) (hΩ : IsOpen Ω) {f : ℂ → ℂ} {s : ℝ}
    (hs : 0 < s) (hBox : Ioo (-s) s ×ℂ Ioo (-s) s ⊆ ball 0 p.r)
    (hD : DifferentiableOn ℂ f Ω)
    (hN : ∀ w ∈ Ioo (-s) s ×ℂ Ioo 0 s, (1 / 2 : ℝ) ≤ ‖f (p.f w)‖ ∧ ‖f (p.f w)‖ < 1)
    (hM : ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x : ℝ, x ∈ Ioo (-s) s →
      1 - ε ≤ ‖f (p.f ((x : ℂ) + (t : ℂ) * I))‖) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ deriv F z ≠ 0 ∧
      ‖F z‖ = 1 ∧ F =ᶠ[𝓝[Ω] z] f ∧ 𝓝[ball (0 : ℂ) 1] (F z) ≤ map F (𝓝[Ω] z) := by
  let box := Ioo (-s) s ×ℂ Ioo (-s) s
  let upper := Ioo (-s) s ×ℂ Ioo 0 s
  have hU : IsOpen box := isOpen_Ioo.reProdIm isOpen_Ioo
  have h0 : (0 : ℂ) ∈ box := ⟨by simpa using hs, by simpa using hs⟩
  have hsub : upper ⊆ box := fun _ hw => ⟨hw.1, (neg_neg_of_pos hs).trans hw.2.1, hw.2.2⟩
  have hphi : AnalyticAt ℂ p.f 0 := p.analytic 0 (mem_ball_self p.radius_pos)
  have hUpper : MapsTo p.f upper Ω := fun _ hw => p.inside ⟨hBox (hsub hw), hw.2.1⟩
  have hfD : DifferentiableOn ℂ (fun w => f (p.f w)) upper :=
    hD.comp (fun w hw => (p.analytic w (hBox (hsub hw))).differentiableAt.differentiableWithinAt) hUpper
  obtain ⟨H, hH, hHF, _, hLocal⟩ :=
    aloha_circle_reflection_local_chart (by linarith : -s < s) hs hfD hN hM
  have hx0 : (0 : ℝ) ∈ Ioo (-s) s := ⟨neg_neg_of_pos hs, hs⟩
  obtain ⟨hH0, hHD, G, hGA, hGL, hGR, hGside⟩ := hLocal 0 hx0
  simp only [Complex.ofReal_zero] at hH0 hHD hGA hGL hGR hGside
  let R := hphi.hasStrictDerivAt.localInverse p.f (deriv p.f 0) 0 p.deriv_ne
  have hRL : ∀ᶠ w in 𝓝 (0 : ℂ), R (p.f w) = w :=
    HasStrictDerivAt.eventually_left_inverse hphi.hasStrictDerivAt p.deriv_ne
  have hRR : ∀ᶠ w in 𝓝 z, p.f (R w) = w := by
    simpa only [p.value] using
      (HasStrictDerivAt.eventually_right_inverse hphi.hasStrictDerivAt p.deriv_ne)
  have hRz : R z = 0 := by rw [← p.value]; exact hRL.self_of_nhds
  have hRA : AnalyticAt ℂ R z := by
    rw [← p.value]
    exact hphi.analyticAt_localInverse p.deriv_ne
  have hRD : HasDerivAt R (deriv p.f 0)⁻¹ z := by
    simpa only [p.value] using (hphi.hasStrictDerivAt.to_localInverse p.deriv_ne).hasDerivAt
  have hHA : AnalyticAt ℂ H 0 := hH.analyticAt (hU.mem_nhds h0)
  let F := fun w => H (R w)
  have hFA : AnalyticAt ℂ F z :=
    (show AnalyticAt ℂ H (R z) by rw [hRz]; exact hHA).comp hRA
  have hFD : deriv F z ≠ 0 := by
    have hd : HasDerivAt H (deriv H 0) (R z) := by rw [hRz]; exact hHA.differentiableAt.hasDerivAt
    change deriv (H ∘ R) z ≠ 0
    rw [(hd.comp z hRD).deriv]
    exact mul_ne_zero hHD (inv_ne_zero p.deriv_ne)
  have hFz : F z = H 0 := by dsimp [F]; rw [hRz]
  refine ⟨F, hFA, hFD, by rw [hFz]; exact hH0, ?_, ?_⟩
  · have hRb : ∀ᶠ w in 𝓝 z, R w ∈ box := by
      apply hRA.continuousAt.eventually_mem
      rw [hRz]
      exact hU.mem_nhds h0
    filter_upwards [nhdsWithin_le_nhds hRb, nhdsWithin_le_nhds hRR, self_mem_nhdsWithin]
      with w hwB hwR hwΩ
    have hpos : 0 < (R w).im := by
      rcases lt_trichotomy (R w).im 0 with hl | he | hp
      · have hout := p.outside (show R w ∈ ball 0 p.r ∩ {v | v.im < 0} from ⟨hBox hwB, hl⟩)
        rw [hwR] at hout
        exact (hout (subset_closure hwΩ)).elim
      · have hfront := p.on_boundary (show R w ∈ ball 0 p.r ∩ {v | v.im = 0} from ⟨hBox hwB, he⟩)
        rw [hwR, hΩ.frontier_eq] at hfront
        exact (hfront.2 hwΩ).elim
      · exact hp
    change H (R w) = f w
    exact (hHF (show R w ∈ upper from ⟨hwB.1, hpos, hwB.2.2⟩)).trans (congrArg f hwR)
  · let K := fun w => p.f (G w)
    let D := ball (0 : ℂ) 1
    have hGF : G (F z) = 0 := by rw [hFz]; exact hGL.self_of_nhds
    have hGc : ContinuousAt G (F z) := by rw [hFz]; exact hGA.continuousAt
    have hGto : Tendsto G (𝓝[D] (F z)) (𝓝 (0 : ℂ)) := by
      rw [← hGF]
      exact hGc.tendsto.mono_left nhdsWithin_le_nhds
    have hgSide : ∀ᶠ w in 𝓝[D] (F z), G w ∈ upper := by
      have hS : ∀ᶠ w in 𝓝 (F z), ‖w‖ < 1 → G w ∈ upper := by rw [hFz]; exact hGside
      filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin] with w hw hwD
      exact hw (mem_ball_zero_iff.mp hwD)
    have hKto : Tendsto K (𝓝[D] (F z)) (𝓝[Ω] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa only [K, Function.comp_def, p.value] using hphi.continuousAt.tendsto.comp hGto,
        hgSide.mono fun w hw => hUpper hw⟩
    have hRLG : ∀ᶠ w in 𝓝[D] (F z), R (p.f (G w)) = G w := hGto.eventually hRL
    have hGR' : ∀ᶠ w in 𝓝[D] (F z), H (G w) = w := by
      apply nhdsWithin_le_nhds
      rw [hFz]
      exact hGR
    have hFK : (F ∘ K) =ᶠ[𝓝[D] (F z)] id := by
      filter_upwards [hRLG, hGR'] with w hw hw'
      exact (congrArg H hw).trans hw'
    have hm : Tendsto F (𝓝[Ω] z) (map F (𝓝[Ω] z)) := Filter.tendsto_map
    simpa only [Filter.Tendsto, Filter.map_id] using (hm.comp hKto).congr' hFK

private theorem HolomorphicBoundaryStraightening.uniform_base_modulus {Ω : Set ℂ} {z : ℂ}
    (p : HolomorphicBoundaryStraightening Ω z) {f : ℂ → ℂ} {s : ℝ} (hs : s < p.r)
    (hlim : ∀ y ∈ frontier Ω, Tendsto (fun w => ‖f w‖) (𝓝[Ω] y) (𝓝 1)) :
    ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x : ℝ, x ∈ Icc (-s) s →
      1 - ε ≤ ‖f (p.f ((x : ℂ) + (t : ℂ) * I))‖ := by
  intro ε hε
  let K := Icc (-s) s
  let Z := fun q : ℝ × ℝ => (q.2 : ℂ) + (q.1 : ℂ) * I
  let L := 𝓝[>] (0 : ℝ)
  have hAt (x : ℝ) (hx : x ∈ K) :
      ∀ᶠ q : ℝ × ℝ in L ×ˢ 𝓝 x, 1 - ε ≤ ‖f (p.f (Z q))‖ := by
    have hxB : (x : ℂ) ∈ ball 0 p.r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr hx).trans_lt hs
    have hφ := (p.analytic (x : ℂ) hxB).continuousAt
    have hZ : Tendsto Z (L ×ˢ 𝓝 x) (𝓝 (x : ℂ)) := by
      have hc : Continuous Z := by dsimp [Z]; fun_prop
      have hct : Tendsto Z (𝓝 ((0 : ℝ), x)) (𝓝 (Z ((0 : ℝ), x))) := hc.continuousAt.tendsto
      have hz0 : Z ((0 : ℝ), x) = (x : ℂ) := by simp [Z]
      have ht : Tendsto Z (𝓝 ((0 : ℝ), x)) (𝓝 (x : ℂ)) := by simpa only [hz0] using hct
      rw [nhds_prod_eq] at ht
      exact ht.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    have hInto : Tendsto (p.f ∘ Z) (L ×ˢ 𝓝 x) (𝓝[Ω] (p.f (x : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hφ.tendsto.comp hZ, ?_⟩
      have hball := hZ.eventually (isOpen_ball.mem_nhds hxB)
      have hpos : ∀ᶠ q : ℝ × ℝ in L ×ˢ 𝓝 x, 0 < q.1 :=
        tendsto_fst.eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ L)
      filter_upwards [hball, hpos] with q hq hqP
      exact p.inside ⟨hq, by simpa [Z, Complex.add_im, Complex.mul_im] using hqP⟩
    have hF := p.on_boundary (show (x : ℂ) ∈ ball 0 p.r ∩ {w | w.im = 0} by simp [hxB])
    exact ((hlim _ hF).comp hInto).eventually (Ici_mem_nhds (by linarith : 1 - ε < 1))
  have hunif : ∀ᶠ q : ℝ × ℝ in L ×ˢ 𝓝ˢ K, 1 - ε ≤ ‖f (p.f (Z q))‖ :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall hAt
  exact hunif.curry.mono (fun _ h => h.self_of_nhdsSet)

/-- Pointwise modulus convergence of a disk coordinate suffices for a
local analytic extension and a local one-sided image at each
straightened boundary point. -/
theorem HolomorphicBoundaryStraightening.extend_disk_coordinate_of_boundary_modulus
    {Ω : Set ℂ} {z : ℂ} (p : HolomorphicBoundaryStraightening Ω z) (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hD : DifferentiableOn ℂ f Ω) (hMap : MapsTo f Ω (ball 0 1))
    (hlim : ∀ y ∈ frontier Ω, Tendsto (fun w => ‖f w‖) (𝓝[Ω] y) (𝓝 1)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ deriv F z ≠ 0 ∧
      ‖F z‖ = 1 ∧ F =ᶠ[𝓝[Ω] z] f ∧ 𝓝[ball (0 : ℂ) 1] (F z) ≤ map F (𝓝[Ω] z) := by
  let s₀ := p.r / 4
  have hs₀ : 0 < s₀ := div_pos p.radius_pos (by norm_num)
  have hs₀' : s₀ < p.r := by dsimp [s₀]; linarith [p.radius_pos]
  have hUniform := p.uniform_base_modulus hs₀' hlim
  obtain ⟨δ, hδ, hcut⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (hUniform (1 / 2) (by norm_num)))
  let s := min s₀ δ
  have hs : 0 < s := lt_min hs₀ hδ
  have hsle : s ≤ s₀ := min_le_left ..
  have hsδ : s ≤ δ := min_le_right ..
  have hBox : Ioo (-s) s ×ℂ Ioo (-s) s ⊆ ball 0 p.r := by
    intro w hw
    have hRe : |w.re| < s := abs_lt.mpr hw.1
    have hIm : |w.im| < s := abs_lt.mpr hw.2
    rw [mem_ball_zero_iff]
    calc
      ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * I‖ := norm_add_le _ _
      _ = |w.re| + |w.im| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ < p.r := by dsimp [s₀] at hsle; linarith [p.radius_pos]
  apply p.extend_disk_coordinate hΩ hs hBox hD
  · intro w hw
    have hwIn : w ∈ ball 0 p.r ∩ {v | 0 < v.im} :=
      ⟨hBox ⟨hw.1, (neg_neg_of_pos hs).trans hw.2.1, hw.2.2⟩, hw.2.1⟩
    have hn := mem_ball_zero_iff.mp (hMap (p.inside hwIn))
    have hx' : w.re ∈ Icc (-s₀) s₀ := ⟨(neg_le_neg hsle).trans hw.1.1.le, hw.1.2.le.trans hsle⟩
    have ht' : w.im ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hw.2.1]
      exact hw.2.2.trans_le hsδ
    have hside := hcut _ ht' hw.2.1 _ hx'
    rw [Complex.re_add_im] at hside
    exact ⟨by linarith, hn⟩
  · intro ε hε
    exact (hUniform ε hε).mono fun t ht x hx =>
      ht x ⟨(neg_le_neg hsle).trans hx.1.le, hx.2.le.trans hsle⟩

open Lean Elab Command in
run_cmd do
  for n in [``HolomorphicBoundaryStraightening.extend_disk_coordinate,
    ``HolomorphicBoundaryStraightening.extend_disk_coordinate_of_boundary_modulus] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
