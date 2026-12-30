module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Shrink an occupied half-disc to a regular diameter.
Analyticity lets one discard a possibly critical central point before
taking horizontal and vertical derivatives. -/

public noncomputable section

open Complex Filter Set Metric
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A regular holomorphic coordinate taking the diameter into the
imaginary axis and its right side into the right half-plane has a
strictly positive real derivative. -/
theorem positive_derivative_on_diameter {g : ℂ → ℂ} {z : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hz : z ∈ U) (hzr : z.re = 0)
    (hg : DifferentiableOn ℂ g U)
    (hi : ∀ w ∈ U, w.re = 0 → (g w).re = 0)
    (hp : ∀ w ∈ U, 0 < w.re → 0 < (g w).re)
    (hne : deriv g z ≠ 0) :
    0 < (deriv g z).re ∧ (deriv g z).im = 0 := by
  have hd := (hg.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hline (v : ℂ) : HasDerivAt (fun t : ℝ => (g (z + (t : ℂ) * v)).re)
      (deriv g z * v).re 0 := by
    have h₁ : HasDerivAt (fun t : ℂ => z + t * v) v ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const v).const_add z
    have h₂ : HasDerivAt g (deriv g z) (z + ((0 : ℝ) : ℂ) * v) := by simpa using hd
    exact (h₂.comp (h := fun t : ℂ => z + t * v) ((0 : ℝ) : ℂ) h₁).real_of_complex
  have hnear (v : ℂ) : ∀ᶠ t : ℝ in 𝓝 0, z + (t : ℂ) * v ∈ U :=
    (show Continuous (fun t : ℝ => z + (t : ℂ) * v) by fun_prop).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by simpa using hz))
  have him : (deriv g z).im = 0 := by
    have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => (g (z + (t : ℂ) * I)).re := by
      filter_upwards [hnear I] with t ht
      exact (hi _ ht (by simp [hzr])).symm
    have h := ((hline I).congr_of_eventuallyEq heq).unique (hasDerivAt_const 0 0)
    simpa using h
  have hre : 0 ≤ (deriv g z).re := by
    have h₁ : HasDerivAt (fun t : ℝ => (g (z + (t : ℂ))).re) (deriv g z).re 0 := by
      simpa using hline 1
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h₁).2
    filter_upwards [self_mem_nhdsWithin, (hnear 1).filter_mono nhdsWithin_le_nhds] with t ht hmem
    have ht' : 0 < t := ht
    rw [slope_def_field]
    apply div_nonneg _ (sub_nonneg.mpr ht'.le)
    simpa only [Complex.ofReal_zero, add_zero, hi _ hz hzr, sub_zero] using
      (hp _ (show z + (t : ℂ) ∈ U by simpa using hmem) (by simpa [hzr] using ht')).le
  exact ⟨lt_of_le_of_ne hre (fun h => hne (Complex.ext h.symm him)), him⟩

private theorem derivative_nonzero_punctured {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hi : (g 0).re = 0)
    (hp : ∀ w ∈ ball (0 : ℂ) r, 0 < w.re → 0 < (g w).re) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), deriv g w ≠ 0 := by
  have h := (hg.analyticOnNhd isOpen_ball 0 (mem_ball_self hr)).deriv
  refine h.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro hzero
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : ℂ) hr) hzero)
  have hbr : ball (0 : ℂ) δ ⊆ ball 0 r := fun _ hw => (hsub hw).1
  have hconst : EqOn (deriv g) 0 (ball 0 δ) := fun _ hw => (hsub hw).2
  have hhalf : ((δ / 2 : ℝ) : ℂ) ∈ ball 0 δ := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hδ
  have heq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) δ).isPreconnected
    (hg.mono hbr) hconst hhalf (mem_ball_self hδ)
  have hpos := hp _ (hbr hhalf) (by rw [Complex.ofReal_re]; positivity)
  exact hpos.ne' (by rw [heq, hi])

/-- The same subdisc works for every coordinate. It can be moved
away from the original center, which may have critical coordinates. -/
theorem exists_regular_subdisc {m : ℕ} {r : ℝ} (hr : 0 < r)
    (f : ℂ → Fin m → ℂ)
    (hg : ∀ i, DifferentiableOn ℂ (fun w => f w i) (ball 0 r))
    (hi : ∀ w ∈ ball (0 : ℂ) r, w.re = 0 → ∀ i, (f w i).re = 0)
    (hp : ∀ w ∈ ball (0 : ℂ) r, 0 < w.re → ∀ i, 0 < (f w i).re) :
    ∃ (z : ℂ) (ρ : ℝ), z.re = 0 ∧ 0 < ρ ∧ ball z ρ ⊆ ball (0 : ℂ) r ∧
      ∀ w ∈ ball z ρ, w.re = 0 → ∀ i,
        0 < (deriv (fun u => f u i) w).re ∧ (deriv (fun u => f u i) w).im = 0 := by
  have hne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ i, deriv (fun u => f u i) w ≠ 0 :=
    Filter.eventually_all.mpr fun i => derivative_nonzero_punctured hr (hg i)
      (hi _ (mem_ball_self hr) rfl i) (fun w hw hwr => hp w hw hwr i)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : ℂ) hr) (eventually_nhdsWithin_iff.mp hne))
  let z : ℂ := ((δ / 2 : ℝ) : ℂ) * I
  have hz : z ∈ ball (0 : ℂ) δ := by
    rw [mem_ball, dist_zero_right, show z = ((δ / 2 : ℝ) : ℂ) * I from rfl, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hδ
  have hnz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) I_ne_zero
  obtain ⟨ρ, hρ, ht⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hz) (isOpen_ne.mem_nhds hnz))
  refine ⟨z, ρ, by simp [z], hρ, fun _ hw => (hsub (ht hw).1).1, ?_⟩
  intro w hw hwr i
  exact positive_derivative_on_diameter isOpen_ball (hsub (ht hw).1).1 hwr (hg i)
    (fun u hu hur => hi u hu hur i) (fun u hu hur => hp u hu hur i)
    ((hsub (ht hw).1).2 (ht hw).2 i)

/-- If membership in the lifted locus is open along the regular
parameter and closed off the imaginary plane, an occupied point
forces occupation of the whole right half of the slit disc. -/
private theorem occupied_right_half {m : ℕ} {Y : Set (Fin m → ℂ)}
    {g : ℂ → Fin m → ℂ} {R : ℝ}
    (hg : ContinuousOn g (ball 0 R ∩ slitPlane))
    (hopen : ∀ w ∈ ball (0 : ℂ) R, 0 < w.re → g w ∈ Y → ∀ᶠ v in 𝓝 w, g v ∈ Y)
    (hclosed : ∀ w ∈ ball (0 : ℂ) R, 0 < w.re → g w ∈ closure Y → g w ∈ Y)
    (hOcc : ∃ w ∈ ball (0 : ℂ) R, 0 < w.re ∧ g w ∈ Y) :
    ∀ w ∈ ball (0 : ℂ) R, 0 < w.re → g w ∈ Y := by
  let H := ball (0 : ℂ) R ∩ {w : ℂ | 0 < w.re}
  have hH : IsOpen H := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hconn : IsPreconnected H := ((convex_ball _ _).inter (convex_halfSpace_re_gt 0)).isPreconnected
  let A := H ∩ g ⁻¹' Y
  let B := H ∩ g ⁻¹' (closure Y)ᶜ
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun w hw =>
    inter_mem (hH.mem_nhds hw.1) (hopen w hw.1.1 hw.1.2 hw.2)
  have hB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hc := hg.continuousAt ((isOpen_ball.inter isOpen_slitPlane).mem_nhds
      (show w ∈ ball 0 R ∩ slitPlane from ⟨hw.1.1, mem_slitPlane_iff.mpr (Or.inl hw.1.2)⟩))
    exact inter_mem (hH.mem_nhds hw.1) (hc.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hw.2))
  have hDis : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hb.2 (subset_closure ha.2)
  have hCov : H ⊆ A ∪ B := by
    intro w hw
    by_cases h : g w ∈ closure Y
    · exact Or.inl ⟨hw, hclosed w hw.1 hw.2 h⟩
    · exact Or.inr ⟨hw, h⟩
  obtain ⟨w, hw, hw', hY⟩ := hOcc
  have ha : (H ∩ A).Nonempty := ⟨w, ⟨hw, hw'⟩, ⟨hw, hw'⟩, hY⟩
  exact fun _ hv hv' => (hconn.subset_left_of_subset_union hA hB hDis hCov ha ⟨hv, hv'⟩).2

/-- Use the first coordinate of a local ramified parametrization as a
slit-disc coordinate. A phase factor selects the root taking the known
occupied point to its given parameter. The image of the diameter must
lie in the removed plane, because every point of the original locus
has strictly positive real coordinates. -/
theorem exists_occupied_diameter_of_power_chart {m : ℕ} {Y : Set (Fin m → ℂ)}
    (hY : ∀ z ∈ Y, ∀ i, 0 < (z i).re)
    {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k ≠ 0) (i : Fin m)
    (γ : ℂ → Fin m → ℂ)
    (hγ : ∀ j, DifferentiableOn ℂ (fun t => γ t j) (ball 0 r))
    (hpow : ∀ t ∈ ball (0 : ℂ) r, (γ t i).re = (t ^ k).re)
    (hOcc : ∃ t ∈ ball (0 : ℂ) r, γ t ∈ Y)
    (hopen : ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 → γ t ∈ Y → ∀ᶠ u in 𝓝 t, γ u ∈ Y)
    (hclosed : ∀ t ∈ ball (0 : ℂ) r, γ t ∈ closure Y → γ t ∉ Y → ∀ j, (γ t j).re = 0) :
    ∃ (ρ : ℝ) (f : ℂ → Fin m → ℂ), 0 < ρ ∧
      (∀ j, DifferentiableOn ℂ (fun w => f w j) (ball 0 ρ)) ∧
      (∀ w ∈ ball (0 : ℂ) ρ, w.re = 0 → ∀ j, (f w j).re = 0) ∧
      ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.re → f w ∈ Y := by
  obtain ⟨t, ht, htY⟩ := hOcc
  let R := r ^ k
  have hR : 0 < R := pow_pos hr _
  let w₀ := t ^ k
  have hw₀ : 0 < w₀.re := by rw [show w₀ = t ^ k from rfl, ← hpow t ht]; exact hY _ htY i
  have hw₀ne : w₀ ≠ 0 := fun h => hw₀.ne' (by rw [h]; rfl)
  have hw₀ball : w₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, show w₀ = t ^ k from rfl, norm_pow]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hk).mpr (by simpa [mem_ball] using ht)
  let root := fun w : ℂ => w ^ (k⁻¹ : ℂ)
  have hroot (w : ℂ) : root w ^ k = w := Complex.cpow_nat_inv_pow w hk
  have hrootne : root w₀ ≠ 0 := fun h =>
    hw₀ne (by rw [← hroot w₀, h, zero_pow hk])
  let u := fun w => t / root w₀ * root w
  have hu₀ : u w₀ = t := div_mul_cancel₀ _ hrootne
  have hu (w : ℂ) : u w ^ k = w := by
    simp only [u, mul_pow, div_pow, hroot, show t ^ k = w₀ from rfl, div_self hw₀ne, one_mul]
  have humem (w : ℂ) (hw : w ∈ ball 0 R) : u w ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hk, ← norm_pow, hu]
    simpa [mem_ball] using hw
  have hud (w : ℂ) (hw : w ∈ slitPlane) : DifferentiableAt ℂ u w :=
    (differentiableAt_const _).mul (differentiableAt_id.cpow_const hw)
  let g := fun w => γ (u w)
  have hgd (w : ℂ) (hw : w ∈ ball 0 R ∩ slitPlane) (j : Fin m) :
      DifferentiableAt ℂ (fun v => g v j) w :=
    ((hγ j).differentiableAt (isOpen_ball.mem_nhds (humem _ hw.1))).comp w (hud w hw.2)
  have hgc (w : ℂ) (hw : w ∈ ball 0 R ∩ slitPlane) : ContinuousAt g w :=
    continuousAt_pi.mpr fun j => (hgd w hw j).continuousAt
  have hgi (w : ℂ) (hw : w ∈ ball 0 R) : (g w i).re = w.re :=
    (hpow _ (humem _ hw)).trans (congrArg Complex.re (hu w))
  have hright : ∀ w ∈ ball (0 : ℂ) R, 0 < w.re → g w ∈ Y := by
    refine occupied_right_half (g := g) (fun w hw => (hgc w hw).continuousWithinAt) ?_ ?_
      ⟨w₀, hw₀ball, hw₀, by simpa only [g, hu₀] using htY⟩
    · intro w hw hwr hwy
      have hn : u w ≠ 0 := by
        intro h
        have he : w = 0 := by rw [← hu w, h, zero_pow hk]
        exact hwr.ne' (by rw [he]; rfl)
      exact (hud _ (mem_slitPlane_iff.mpr (Or.inl hwr))).continuousAt.eventually
        (hopen _ (humem _ hw) hn hwy)
    · intro w hw hwr hcl
      by_contra hn
      exact hwr.ne' ((hgi w hw).symm.trans (hclosed _ (humem _ hw) hcl hn i))
  let a := ((R / 2 : ℝ) : ℂ) * I
  have ha : a ∈ ball (0 : ℂ) R ∩ slitPlane := by
    constructor
    · simp only [a, mem_ball, dist_zero_right, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ R / 2 by positivity)]
      exact half_lt_self hR
    · exact mem_slitPlane_iff.mpr (Or.inr (by simp [a, hR.ne']))
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.inter isOpen_slitPlane).mem_nhds ha)
  have htr (w : ℂ) (hw : w ∈ ball 0 ρ) : a + w ∈ ball 0 R ∩ slitPlane := by
    apply hsub
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
  have hre (w : ℂ) : (a + w).re = w.re := by simp [a]
  refine ⟨ρ, fun w => g (a + w), hρ, fun j w hw => ?_, ?_, ?_⟩
  · exact ((hgd _ (htr w hw) j).comp w (differentiableAt_const _ |>.add differentiableAt_id)).differentiableWithinAt
  · intro w hw hwr
    have hw' := htr w hw
    have hzero : (a + w).re = 0 := (hre w).trans hwr
    have hcl : g (a + w) ∈ closure Y := by
      have hlim : Tendsto (fun x : ℝ => a + w + (x : ℂ)) (𝓝[>] 0) (𝓝 (a + w)) := by
        simpa using ((show Continuous (fun x : ℝ => a + w + (x : ℂ)) by fun_prop).continuousAt
          (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
      apply mem_closure_of_tendsto ((hgc _ hw').tendsto.comp hlim)
      filter_upwards [self_mem_nhdsWithin, hlim.eventually (isOpen_ball.eventually_mem hw'.1)] with x hx hx'
      exact hright _ hx' (by simpa [hzero] using (show 0 < x from hx))
    apply hclosed _ (humem _ hw'.1) hcl
    intro h
    exact (hY _ h i).ne' ((hgi _ hw'.1).trans hzero)
  · intro w hw hwr
    exact hright _ (htr _ hw).1 (by rwa [hre])

end InfoTheory.PaperProofs.MarkovLz78Oscillations
