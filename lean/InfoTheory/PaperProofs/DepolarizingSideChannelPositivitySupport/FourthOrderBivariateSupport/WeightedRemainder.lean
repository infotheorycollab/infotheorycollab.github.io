import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBivariateSupport.SquareFactor

/-! The weighted remainder for a smooth even function vanishing on both coordinate axes. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open Filter Set
open scoped Topology

private theorem reflect_first_mem {r : ℝ} {z : ℝ × ℝ} (hz : z ∈ Metric.ball 0 r) :
    (-z.1, z.2) ∈ Metric.ball (0 : ℝ × ℝ) r := by
  change z ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r at hz
  change (-z.1, z.2) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r
  rw [← ball_prod_same] at hz ⊢
  simpa only [mem_prod, Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg] using hz

private theorem reflect_second_mem {r : ℝ} {z : ℝ × ℝ} (hz : z ∈ Metric.ball 0 r) :
    (z.1, -z.2) ∈ Metric.ball (0 : ℝ × ℝ) r := by
  change z ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r at hz
  change (z.1, -z.2) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r
  rw [← ball_prod_same] at hz ⊢
  simpa only [mem_prod, Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg] using hz

private theorem swap_mem {r : ℝ} {z : ℝ × ℝ} (hz : z ∈ Metric.ball 0 r) :
    z.swap ∈ Metric.ball (0 : ℝ × ℝ) r := by
  change z ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r at hz
  change z.swap ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r
  rw [← ball_prod_same] at hz ⊢
  exact ⟨hz.2, hz.1⟩

private theorem zero_second_mem {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ}
    (hz : z ∈ Metric.ball 0 r) : (z.1, 0) ∈ Metric.ball (0 : ℝ × ℝ) r := by
  change z ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r at hz
  change (z.1, (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r
  rw [← ball_prod_same] at hz ⊢
  exact ⟨hz.1, Metric.mem_ball_self hr⟩

private theorem eq_on_ball_of_first_ne_zero {r : ℝ} {g h : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Metric.ball 0 r)) (hh : ContinuousOn h (Metric.ball 0 r))
    (heq : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, z.1 ≠ 0 → g z = h z)
    {z : ℝ × ℝ} (hz : z ∈ Metric.ball 0 r) : g z = h z := by
  by_cases hz0 : z.1 = 0
  · let path : ℝ → ℝ × ℝ := fun t => (t, z.2)
    have hp : ContinuousAt path 0 := by dsimp [path]; fun_prop
    have hp0 : path 0 = z := Prod.ext hz0.symm rfl
    have hn : Metric.ball (0 : ℝ × ℝ) r ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have hg0 : Tendsto (g ∘ path) (𝓝[>] (0 : ℝ)) (𝓝 (g z)) :=
      by simpa only [Function.comp_apply, hp0] using
        (((hg.continuousAt hn).comp_of_eq hp hp0).tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    have hh0 : Tendsto (h ∘ path) (𝓝[>] (0 : ℝ)) (𝓝 (h z)) :=
      by simpa only [Function.comp_apply, hp0] using
        (((hh.continuousAt hn).comp_of_eq hp hp0).tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    apply tendsto_nhds_unique_of_eventuallyEq hg0 hh0
    have hpT : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      rw [← hp0]
      exact hp.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hpT hn, self_mem_nhdsWithin] with t ht ht0
    exact heq (path t) ht (ne_of_gt ht0)
  · exact heq z hz hz0

/-- Both coordinate symmetries and the other axis vanishing persist after factoring. -/
private theorem firstSquareFactor_properties {r : ℝ} (hr : 0 < r) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball 0 r))
    (h0x : ∀ y : ℝ, (0, y) ∈ Metric.ball (0 : ℝ × ℝ) r → f (0, y) = 0)
    (hex : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, f (-z.1, z.2) = f z)
    (h0y : ∀ x : ℝ, (x, 0) ∈ Metric.ball (0 : ℝ × ℝ) r → f (x, 0) = 0)
    (hey : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, f (z.1, -z.2) = f z) :
    let G := firstSquareFactor f
    (∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, G (-z.1, z.2) = G z) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, G (z.1, -z.2) = G z) ∧
      (∀ x : ℝ, (x, 0) ∈ Metric.ball (0 : ℝ × ℝ) r → G (x, 0) = 0) := by
  intro G
  let u : Set (ℝ × ℝ) := Metric.ball 0 r
  have hG : ContinuousOn G u := (firstSquareFactor_contDiffOn (m := 0) hf).continuousOn
  have hFac {z : ℝ × ℝ} (hz : z ∈ u) : f z = z.1 ^ 2 * G z :=
    firstSquareFactor_eq hf h0x hex hz
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    by_cases hx : z.1 = 0
    · have hsame : (-z.1, z.2) = z := Prod.ext (by simp [hx]) rfl
      rw [hsame]
    · apply mul_left_cancel₀ (pow_ne_zero 2 hx)
      have he := (hFac (reflect_first_mem hz)).symm.trans ((hex z hz).trans (hFac hz))
      simpa only [neg_sq] using he
  · have hR : Continuous (fun z : ℝ × ℝ => (z.1, -z.2)) := by fun_prop
    apply eq_on_ball_of_first_ne_zero (hG.comp hR.continuousOn (fun _ hz => reflect_second_mem hz)) hG
    intro z hz hx
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    exact (hFac (reflect_second_mem hz)).symm.trans ((hey z hz).trans (hFac hz))
  · intro x hx
    have hZ : Continuous (fun z : ℝ × ℝ => (z.1, (0 : ℝ))) := by fun_prop
    have hEq : ∀ z ∈ u, G (z.1, 0) = (0 : ℝ) := by
      apply eq_on_ball_of_first_ne_zero
        (hG.comp hZ.continuousOn (fun _ hz => zero_second_mem hr hz)) continuousOn_const
      intro z hz hx'
      apply mul_left_cancel₀ (pow_ne_zero 2 hx')
      have hz0 := zero_second_mem hr hz
      change z.1 ^ 2 * G (z.1, 0) = z.1 ^ 2 * 0
      rw [mul_zero, ← hFac hz0, h0y z.1 hz0]
    exact hEq (x, 0) hx

/-- Dividing by the two coordinate squares leaves a twice-continuously differentiable
function with the same two reflection symmetries. -/
theorem factor_two_coordinate_squares {r : ℝ} (hr : 0 < r) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 6 f (Metric.ball 0 r))
    (h0x : ∀ y : ℝ, (0, y) ∈ Metric.ball (0 : ℝ × ℝ) r → f (0, y) = 0)
    (hex : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, f (-z.1, z.2) = f z)
    (h0y : ∀ x : ℝ, (x, 0) ∈ Metric.ball (0 : ℝ × ℝ) r → f (x, 0) = 0)
    (hey : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, f (z.1, -z.2) = f z) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 g (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, f z = z.1 ^ 2 * z.2 ^ 2 * g z) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, g (-z.1, z.2) = g z) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, g (z.1, -z.2) = g z) := by
  let G := firstSquareFactor f
  let H := G ∘ Prod.swap
  let Q := firstSquareFactor H
  have hswap {n : ℕ} : ContDiff ℝ n (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
    change ContDiff ℝ n (fun z : ℝ × ℝ => (z.2, z.1))
    fun_prop
  have hG : ContDiffOn ℝ 4 G (Metric.ball 0 r) := firstSquareFactor_contDiffOn hf
  have hH : ContDiffOn ℝ 4 H (Metric.ball 0 r) :=
    hG.comp hswap.contDiffOn (fun _ hz => swap_mem hz)
  have hf₂ : ContDiffOn ℝ 2 f (Metric.ball 0 r) := hf.of_le (by norm_num)
  have hH₂ : ContDiffOn ℝ 2 H (Metric.ball 0 r) := hH.of_le (by norm_num)
  obtain ⟨hGex, hGey, hG0y⟩ := firstSquareFactor_properties hr hf₂ h0x hex h0y hey
  have hH0x (x : ℝ) (hx : (0, x) ∈ Metric.ball (0 : ℝ × ℝ) r) : H (0, x) = 0 :=
    hG0y x (swap_mem hx)
  have hHex (z : ℝ × ℝ) (hz : z ∈ Metric.ball 0 r) : H (-z.1, z.2) = H z :=
    hGey z.swap (swap_mem hz)
  have hQ : ContDiffOn ℝ 2 Q (Metric.ball 0 r) := firstSquareFactor_contDiffOn hH
  refine ⟨Q ∘ Prod.swap, hQ.comp hswap.contDiffOn (fun _ hz => swap_mem hz), ?_, ?_, ?_⟩
  · intro z hz
    rw [firstSquareFactor_eq hf₂ h0x hex hz]
    change z.1 ^ 2 * H z.swap = _
    rw [firstSquareFactor_eq hH₂ hH0x hHex (swap_mem hz)]
    simp only [Function.comp_apply, Prod.fst_swap, mul_assoc, Q]
  · intro z hz
    have hHe (w : ℝ × ℝ) (hw : w ∈ Metric.ball 0 r) : H (w.1, -w.2) = H w :=
      hGex w.swap (swap_mem hw)
    -- The quotient's second reflection follows from the first factor identity for H.
    have hR : Continuous (fun w : ℝ × ℝ => (w.1, -w.2)) := by fun_prop
    have hEq : ∀ w ∈ Metric.ball (0 : ℝ × ℝ) r, Q (w.1, -w.2) = Q w := by
      apply eq_on_ball_of_first_ne_zero
        (hQ.continuousOn.comp hR.continuousOn (fun _ hw => reflect_second_mem hw)) hQ.continuousOn
      intro w hw hw0
      apply mul_left_cancel₀ (pow_ne_zero 2 hw0)
      exact (firstSquareFactor_eq hH₂ hH0x hHex (reflect_second_mem hw)).symm.trans
        ((hHe w hw).trans (firstSquareFactor_eq hH₂ hH0x hHex hw))
    exact hEq z.swap (swap_mem hz)
  · intro z hz
    by_cases hy : z.2 = 0
    · have hsame : (z.1, -z.2) = z := Prod.ext rfl (by simp [hy])
      rw [hsame]
    · change Q (-z.2, z.1) = Q z.swap
      apply mul_left_cancel₀ (pow_ne_zero 2 hy)
      have he := (firstSquareFactor_eq hH₂ hH0x hHex (reflect_first_mem (swap_mem hz))).symm.trans
        ((hHex z.swap (swap_mem hz)).trans (firstSquareFactor_eq hH₂ hH0x hHex (swap_mem hz)))
      simpa only [Prod.fst_swap, Prod.snd_swap, neg_sq] using he


/-- A twice-continuously differentiable function even in each coordinate differs
from its value at the origin by a uniform quadratic remainder. -/
theorem quadratic_remainder_of_coordinate_reflections {r : ℝ} (hr : 0 < r)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Metric.ball 0 r))
    (hex : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, g (-z.1, z.2) = g z)
    (hey : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, g (z.1, -z.2) = g z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      |g z - g 0| ≤ C * (z.1 ^ 2 + z.2 ^ 2) := by
  let u : Set (ℝ × ℝ) := Metric.ball 0 r
  let keepSecond : ℝ × ℝ → ℝ × ℝ := fun z => (0, z.2)
  let secondAxis : ℝ × ℝ → ℝ × ℝ := fun z => (0, z.1)
  let xDiff : ℝ × ℝ → ℝ := fun z => g z - g (keepSecond z)
  let yDiff : ℝ × ℝ → ℝ := fun z => g (secondAxis z) - g 0
  let gx := firstSquareFactor xDiff
  let gy := firstSquareFactor yDiff
  have hKeep : ContDiff ℝ 2 keepSecond := by dsimp [keepSecond]; fun_prop
  have hAxis : ContDiff ℝ 2 secondAxis := by dsimp [secondAxis]; fun_prop
  have hkeepMaps : MapsTo keepSecond u u := fun z hz => swap_mem (zero_second_mem hr (swap_mem hz))
  have haxisMaps : MapsTo secondAxis u u := fun z hz => swap_mem (zero_second_mem hr hz)
  have hx : ContDiffOn ℝ 2 xDiff u := hg.sub (hg.comp hKeep.contDiffOn hkeepMaps)
  have hy : ContDiffOn ℝ 2 yDiff u := (hg.comp hAxis.contDiffOn haxisMaps).sub contDiffOn_const
  have hx0 (y : ℝ) (_hy : (0, y) ∈ u) : xDiff (0, y) = 0 := by simp [xDiff, keepSecond]
  have hy0 (y : ℝ) (_hy : (0, y) ∈ u) : yDiff (0, y) = 0 := sub_self (g 0)
  have hxe (z : ℝ × ℝ) (hz : z ∈ u) : xDiff (-z.1, z.2) = xDiff z := by
    simp only [xDiff, keepSecond, hex z hz]
  have hye (z : ℝ × ℝ) (hz : z ∈ u) : yDiff (-z.1, z.2) = yDiff z := by
    change g (0, -z.1) - g 0 = g (0, z.1) - g 0
    rw [hey (0, z.1) (haxisMaps hz)]
  have hnhds : u ∈ 𝓝 (0 : ℝ × ℝ) := Metric.ball_mem_nhds 0 hr
  have hCx : ContinuousAt gx 0 :=
    (firstSquareFactor_contDiffOn (m := 0) hx).continuousOn.continuousAt hnhds
  have hCy : ContinuousAt gy 0 :=
    (firstSquareFactor_contDiffOn (m := 0) hy).continuousOn.continuousAt hnhds
  have hSwapAxis : Continuous (fun z : ℝ × ℝ => (z.2, (0 : ℝ))) := by fun_prop
  have hCy' : ContinuousAt (fun z : ℝ × ℝ => gy (z.2, 0)) 0 :=
    hCy.comp_of_eq hSwapAxis.continuousAt rfl
  have hbX : ∀ᶠ z : ℝ × ℝ in 𝓝 0, |gx z| < |gx 0| + 1 :=
    hCx.abs.tendsto (Iio_mem_nhds (lt_add_one _))
  have hbY : ∀ᶠ z : ℝ × ℝ in 𝓝 0, |gy (z.2, 0)| < |gy 0| + 1 :=
    hCy'.abs.tendsto (Iio_mem_nhds (lt_add_one _))
  let C : ℝ := (|gx 0| + 1) + (|gy 0| + 1)
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [hnhds, hbX, hbY] with z hz hbx hby
  have hXeq : g z - g (0, z.2) = z.1 ^ 2 * gx z := firstSquareFactor_eq hx hx0 hxe hz
  have hYeq : g (0, z.2) - g 0 = z.2 ^ 2 * gy (z.2, 0) :=
    firstSquareFactor_eq hy hy0 hye (zero_second_mem hr (swap_mem hz))
  have hsplit : g z - g 0 = z.1 ^ 2 * gx z + z.2 ^ 2 * gy (z.2, 0) := by
    rw [← hXeq, ← hYeq]
    ring
  rw [hsplit]
  calc
    |z.1 ^ 2 * gx z + z.2 ^ 2 * gy (z.2, 0)| ≤
        z.1 ^ 2 * |gx z| + z.2 ^ 2 * |gy (z.2, 0)| := by
      calc
        _ ≤ |z.1 ^ 2 * gx z| + |z.2 ^ 2 * gy (z.2, 0)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z.1),
          abs_of_nonneg (sq_nonneg z.2)]
    _ ≤ C * (z.1 ^ 2 + z.2 ^ 2) := by
      have h1 : |gx z| ≤ C := hbx.le.trans (le_add_of_nonneg_right (by positivity))
      have h2 : |gy (z.2, 0)| ≤ C := hby.le.trans (le_add_of_nonneg_left (by positivity))
      rw [mul_add, mul_comm C (z.1 ^ 2), mul_comm C (z.2 ^ 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

run_cmd do
  for result in #[``factor_two_coordinate_squares, ``quadratic_remainder_of_coordinate_reflections] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
