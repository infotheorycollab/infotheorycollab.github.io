import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveHolomorphicParameter
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonAnalyticCoordinates
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonAnalyticEndpoints

/-! Regular holomorphic parameters for the full symmetric Poisson
boundary, including both endpoints of its real graph. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Set Params3
open scoped Topology

/-- Ratio of real and negative imaginary reciprocal coordinates on the
symmetric Poisson kernel contour, with zero at the real endpoints. -/
def symmetricPoissonBoundaryKappa (z : ℂ) : ℝ :=
  (z.re - Complex.normSq z) / z.im

theorem symmetric_poisson_boundary_kappa_reciprocal {z : ℂ} (hz : z.im ≠ 0) :
    ((z⁻¹ - 1).re / (-(z⁻¹ - 1).im)) = symmetricPoissonBoundaryKappa z := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hnorm := (Complex.normSq_pos.mpr hz0).ne'
  simp only [symmetricPoissonBoundaryKappa, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.inv_re, Complex.inv_im, sub_zero, neg_neg]
  field_simp [hz, hnorm] <;> ring

theorem symmetric_poisson_boundary_kappa_conj (z : ℂ) :
    symmetricPoissonBoundaryKappa (starRingEnd ℂ z) = -symmetricPoissonBoundaryKappa z := by
  simp [symmetricPoissonBoundaryKappa, Complex.normSq_conj, div_neg]

private theorem poisson_complexify_parameter {X Y : ℝ → ℝ} {a : ℝ}
    (hx : AnalyticAt ℝ X a) (hy : AnalyticAt ℝ Y a)
    (hder : deriv X a ≠ 0 ∨ deriv Y a ≠ 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ deriv F (a : ℂ) ≠ 0 ∧
      (∀ᶠ t : ℝ in 𝓝 a, F (t : ℂ) = (X t : ℂ) + (Y t : ℂ) * I) := by
  have hXc : AnalyticAt ℝ (fun t => (X t : ℂ)) a := (ofRealCLM.analyticAt _).comp hx
  have hYc : AnalyticAt ℝ (fun t => (Y t : ℂ)) a := (ofRealCLM.analyticAt _).comp hy
  obtain ⟨F, hF, hEq, hD⟩ := aloha_real_analytic_complexification (hXc.add (hYc.mul analyticAt_const))
  refine ⟨F, hF, ?_, hEq⟩
  have he := ((hx.differentiableAt.hasDerivAt.ofReal_comp).add
    ((hy.differentiableAt.hasDerivAt.ofReal_comp).mul_const I)).deriv
  have hD' : deriv F (a : ℂ) = ((deriv X a : ℝ) : ℂ) + ((deriv Y a : ℝ) : ℂ) * I := by
    rw [hD]
    simpa only [Pi.mul_def, Pi.add_def] using he
  intro h
  rw [hD'] at h
  rcases hder with hxD | hyD
  · apply hxD
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re h
  · apply hyD
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im h

private theorem symm_poisson_height_analyticAt {lam s x : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ (symmetricPoissonGraphHeight lam s) x := by
  have hRad := (symmetric_poisson_graph_coordinates_analyticAt hl.le (hl.trans hls).le hx.2.le).1
  have hS := (aloha_analyticAt_sqrt_of_pos (symmetric_poisson_graph_radicand_pos hl hls hl1 hx)).comp hRad
  refine hS.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact (symmetric_poisson_graph_height_eq_sqrt ⟨ht.1.le, ht.2.le⟩).symm

private theorem poisson_graph_endpoint_parameter {lam s a e : ℝ}
    (hl : 0 < lam) (hls : lam < s)
    (hae : (a = 0 ∧ e = 1) ∨ (a = 1 ∧ e = -1)) {Γ : Set ℂ}
    (hΓ : Γ = {z | z.re ∈ Icc (0 : ℝ) 1 ∧ |z.im| = symmetricPoissonGraphHeight lam s z.re}) :
    ∃ p : HolomorphicBoundaryParameter Γ (a : ℂ), p.t = 0 ∧
      ∃ κ : ℝ → ℝ, AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧ (∀ t, κ (-t) = -κ t) ∧
        ∀ᶠ t : ℝ in 𝓝 0, κ t = symmetricPoissonBoundaryKappa (p.f (t : ℂ)) := by
  let h := symmetricPoissonGraphRadicand lam s
  let n := symmetricPoissonGraphNumerator lam s
  let X := fun t : ℝ => a + e * t ^ 2
  let R := fun t : ℝ => Real.sqrt (e * dslope h a (X t))
  let Y := fun t : ℝ => t * R t
  let κ := fun t : ℝ => t * (e * dslope n a (X t)) / R t
  have ha1 : a ≤ 1 := by rcases hae with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  obtain ⟨ha, hn⟩ := symmetric_poisson_graph_coordinates_analyticAt hl.le (hl.trans hls).le ha1
  obtain ⟨h00, h01, hn0, hn1⟩ := symmetric_poisson_graph_endpoint_values lam s
  obtain ⟨_, _, hd0, hd1⟩ := symmetric_poisson_graph_endpoint_slopes hl hls
  have hh : h a = 0 := by rcases hae with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact h00; exact h01
  have hn' : n a = 0 := by rcases hae with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hn0; exact hn1
  have hD : 0 < e * deriv h a := by
    rcases hae with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [h] using hd0
    · simpa [h] using neg_pos.mpr hd1
  obtain ⟨hX, hY, hκ, hX0, hY0, hYD, hκodd, htrace⟩ :=
    aloha_signed_sqrt_endpoint ha hn hh hn' hD
  change AnalyticAt ℝ X 0 at hX
  change AnalyticAt ℝ Y 0 at hY
  change 0 < deriv Y 0 at hYD
  change ∀ᶠ t : ℝ in 𝓝 0, 0 < R t ∧ Y t ^ 2 = h (X t) ∧ κ t = n (X t) / Y t at htrace
  obtain ⟨F, hF, hFD, hEq⟩ := poisson_complexify_parameter hX hY (Or.inr hYD.ne')
  have hF0 : F ((0 : ℝ) : ℂ) = (a : ℂ) := by
    rw [hEq.self_of_nhds]
    simp [show X 0 = a from hX0, show Y 0 = 0 from hY0]
  have hReal : ∀ᶠ t : ℝ in 𝓝 0, F (t : ℂ) ∈ Γ := by
    filter_upwards [hEq, htrace, Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)] with t he ht htI
    have ht1 : t ^ 2 ≤ 1 := by
      have ht' : |t| ≤ |(1 : ℝ)| := by simpa using (abs_lt.mpr htI).le
      simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg t) (abs_nonneg (1 : ℝ))).mpr ht'
    have hxI : X t ∈ Icc (0 : ℝ) 1 := by
      rcases hae with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [X, zero_add, one_mul] using
          (show t ^ 2 ∈ Icc (0 : ℝ) 1 from ⟨sq_nonneg t, ht1⟩)
      · exact ⟨by dsimp [X]; linarith, by dsimp [X]; linarith [sq_nonneg t]⟩
    rw [hΓ, he]
    have hAbs : |Y t| = symmetricPoissonGraphHeight lam s (X t) := by
      rw [symmetric_poisson_graph_height_eq_sqrt hxI]
      change |Y t| = Real.sqrt (h (X t))
      rw [← ht.2.1, Real.sqrt_sq_eq_abs]
    exact ⟨by simpa [Complex.add_re, Complex.mul_re] using hxI,
      by simpa [Complex.add_im, Complex.mul_im] using hAbs⟩
  have hNear (V : Set ℝ) (hV : V ∈ 𝓝 (0 : ℝ)) :
      ∀ᶠ z in 𝓝 (a : ℂ), z ∈ Γ → ∃ t ∈ V, F (t : ℂ) = z := by
    let A := fun z : ℂ => Real.sqrt (e * (z.re - a))
    let T := fun z : ℂ => if z.im < 0 then -A z else A z
    have hA : Continuous A := by dsimp [A]; fun_prop
    have hA0 : A (a : ℂ) = 0 := by simp [A]
    have hAto : Tendsto A (𝓝 (a : ℂ)) (𝓝 (0 : ℝ)) := by
      have htA : Tendsto A (𝓝 (a : ℂ)) (𝓝 (A (a : ℂ))) := hA.continuousAt
      simpa only [hA0] using htA
    have hAbsT (z : ℂ) : ‖T z‖ = A z := by
      rw [Real.norm_eq_abs]
      by_cases hz : z.im < 0 <;> simp [T, hz, A, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hT : Tendsto T (𝓝 (a : ℂ)) (𝓝 (0 : ℝ)) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [hAbsT] using hAto)
    filter_upwards [hT.eventually hV, hT.eventually hEq, hT.eventually htrace] with z hVz hEqz hzT hz
    have hzG : z.re ∈ Icc (0 : ℝ) 1 ∧ |z.im| = symmetricPoissonGraphHeight lam s z.re := by
      simpa only [hΓ, Set.mem_ofPred_eq] using hz
    have hq0 : 0 ≤ e * (z.re - a) := by
      rcases hae with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hzG.1.1, hzG.1.2]
    have hTSq : (T z) ^ 2 = e * (z.re - a) := by
      by_cases he : z.im < 0 <;> simp [T, A, he, Real.sq_sqrt hq0]
    have hXT : X (T z) = z.re := by
      dsimp [X]
      rw [hTSq]
      rcases hae with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have hYSq : Y (T z) ^ 2 = z.im ^ 2 := by
      rw [hzT.2.1, hXT]
      have hS := congrArg (fun b : ℝ => b ^ 2) hzG.2
      have hn : 0 ≤ h z.re := by rw [← hXT, ← hzT.2.1]; positivity
      change |z.im| ^ 2 = symmetricPoissonGraphHeight lam s z.re ^ 2 at hS
      rw [sq_abs, symmetric_poisson_graph_height_eq_sqrt hzG.1, Real.sq_sqrt hn] at hS
      exact hS.symm
    have hYAbs : |Y (T z)| = |z.im| := (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by
      rw [sq_abs, sq_abs, hYSq])
    have hYT : Y (T z) = z.im := by
      by_cases hsign : z.im < 0
      · have hYnonpos : Y (T z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (by simp [T, hsign, A, Real.sqrt_nonneg]) hzT.1.le
        rwa [abs_of_nonpos hYnonpos, abs_of_neg hsign, neg_inj] at hYAbs
      · have hYnonneg : 0 ≤ Y (T z) := mul_nonneg
          (by simp [T, hsign, A, Real.sqrt_nonneg]) hzT.1.le
        rwa [abs_of_nonneg hYnonneg, abs_of_nonneg (not_lt.mp hsign)] at hYAbs
    refine ⟨T z, hVz, ?_⟩
    rw [hEqz, hXT, hYT, Complex.re_add_im]
  refine ⟨⟨0, F, hF, hFD, hF0, hReal, hNear⟩, rfl, κ, hκ, by simp [κ], hκodd, ?_⟩
  filter_upwards [hEq, htrace] with t he ht
  rw [ht.2.2, he]
  have hq : Complex.normSq ((X t : ℂ) + (Y t : ℂ) * I) =
      symmetricPoissonGraphQ lam s (X t) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, ← pow_two, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [ht.2.1]
    simp only [h, symmetricPoissonGraphRadicand]
    ring
  simp only [symmetricPoissonBoundaryKappa, hq, n, symmetricPoissonGraphNumerator,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero]

private theorem poisson_graph_open_arc_parameter {lam s : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) {Γ : Set ℂ}
    (hΓ : Γ = {z | z.re ∈ Icc (0 : ℝ) 1 ∧ |z.im| = symmetricPoissonGraphHeight lam s z.re})
    {z : ℂ} (hz : z ∈ Γ) (hzi : z.re ∈ Ioo (0 : ℝ) 1) :
    ∃ p : HolomorphicBoundaryParameter Γ z,
      AnalyticAt ℝ (fun t : ℝ => symmetricPoissonBoundaryKappa (p.f (t : ℂ))) p.t := by
  let Y := symmetricPoissonGraphHeight lam s
  let e : ℝ := if z.im < 0 then -1 else 1
  let V := fun t => e * Y t
  have hYa : AnalyticAt ℝ Y z.re := symm_poisson_height_analyticAt hl hls hl1 hzi
  have hVa : AnalyticAt ℝ V z.re := analyticAt_const.mul hYa
  have hzG : z.re ∈ Icc (0 : ℝ) 1 ∧ |z.im| = Y z.re := by
    simpa only [hΓ, Set.mem_ofPred_eq] using hz
  have heabs : |e| = 1 := by dsimp [e]; split <;> norm_num
  have heSq : e ^ 2 = 1 := by dsimp [e]; split <;> norm_num
  have hYpos (t : ℝ) (ht : t ∈ Ioo 0 1) : 0 < Y t := by
    rw [show Y t = symmetricPoissonGraphHeight lam s t from rfl,
      symmetric_poisson_graph_height_eq_sqrt ⟨ht.1.le, ht.2.le⟩]
    exact Real.sqrt_pos.mpr (symmetric_poisson_graph_radicand_pos hl hls hl1 ht)
  have hAlign {w : ℂ} (hw : |w.im| = Y w.re)
      (hsign : w.im < 0 ↔ z.im < 0) : V w.re = w.im := by
    by_cases h : z.im < 0
    · have hw' := (hsign.mpr h)
      rw [abs_of_neg hw'] at hw
      simp [V, e, h, ← hw]
    · have hw' : 0 ≤ w.im := not_lt.mp (fun h' => h (hsign.mp h'))
      rw [abs_of_nonneg hw'] at hw
      simp [V, e, h, ← hw]
  obtain ⟨F, hF, hFD, hEq⟩ := poisson_complexify_parameter
    (X := fun t : ℝ => t) analyticAt_id hVa (Or.inl (by simp))
  have hFz : F (z.re : ℂ) = z := by
    rw [hEq.self_of_nhds, hAlign hzG.2 Iff.rfl, Complex.re_add_im]
  have hReal : ∀ᶠ t : ℝ in 𝓝 z.re, F (t : ℂ) ∈ Γ := by
    filter_upwards [hEq, isOpen_Ioo.mem_nhds hzi] with t he ht
    have hV : |V t| = Y t := by rw [show V t = e * Y t from rfl, abs_mul, heabs,
      abs_of_pos (hYpos t ht), one_mul]
    rw [hΓ, he]
    exact ⟨by simpa [Complex.add_re, Complex.mul_re] using (show t ∈ Icc 0 1 from ⟨ht.1.le, ht.2.le⟩),
      by simpa [Complex.add_im, Complex.mul_im] using hV⟩
  have hSign : ∀ᶠ w in 𝓝 z, w.im < 0 ↔ z.im < 0 := by
    by_cases h : z.im < 0
    · exact (continuous_im.continuousAt.eventually_lt continuousAt_const h).mono
        fun _ hw => iff_of_true hw h
    · have hzp : 0 < z.im := by
        have hAbsZ := hzG.2
        rw [abs_of_nonneg (not_lt.mp h)] at hAbsZ
        rw [hAbsZ]
        exact hYpos _ hzi
      exact (continuousAt_const.eventually_lt continuous_im.continuousAt hzp).mono
        fun _ hw => iff_of_false (not_lt_of_ge hw.le) h
  have hNear (A : Set ℝ) (hA : A ∈ 𝓝 z.re) :
      ∀ᶠ w in 𝓝 z, w ∈ Γ → ∃ t ∈ A, F (t : ℂ) = w := by
    have ht := (Complex.continuous_re.continuousAt (x := z)).tendsto
    have ha : ∀ᶠ w in 𝓝 z, w.re ∈ A := ht hA
    have he : ∀ᶠ w in 𝓝 z, F (w.re : ℂ) = (w.re : ℂ) + (V w.re : ℂ) * I :=
      ht.eventually hEq
    filter_upwards [ha, he, hSign] with w hwA hwE hwS hw
    have hwG : w.re ∈ Icc (0 : ℝ) 1 ∧ |w.im| = Y w.re := by
      simpa only [hΓ, Set.mem_ofPred_eq] using hw
    exact ⟨w.re, hwA, by rw [hwE, hAlign hwG.2 hwS, Complex.re_add_im]⟩
  refine ⟨⟨z.re, F, hF, hFD, hFz, hReal, hNear⟩, ?_⟩
  have hv0 : V z.re ≠ 0 := by
    rw [hAlign hzG.2 Iff.rfl]
    intro h
    exact (hYpos _ hzi).ne' (by simpa [h] using hzG.2.symm)
  have hAn := (symmetric_poisson_graph_coordinates_analyticAt hl.le (hl.trans hls).le hzi.2.le).2.div hVa hv0
  refine hAn.congr ?_
  filter_upwards [hEq, isOpen_Ioo.mem_nhds hzi] with t he ht
  rw [he]
  have hrad (t : ℝ) (ht : t ∈ Ioo 0 1) : (Y t) ^ 2 = symmetricPoissonGraphRadicand lam s t := by
    rw [show Y t = symmetricPoissonGraphHeight lam s t from rfl,
      symmetric_poisson_graph_height_eq_sqrt ⟨ht.1.le, ht.2.le⟩,
      Real.sq_sqrt (symmetric_poisson_graph_radicand_pos hl hls hl1 ht).le]
  have hq : Complex.normSq ((t : ℂ) + (V t : ℂ) * I) = symmetricPoissonGraphQ lam s t := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, ← pow_two, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [show V t ^ 2 = Y t ^ 2 by dsimp [V]; rw [mul_pow, heSq, one_mul], hrad t ht]
    unfold symmetricPoissonGraphRadicand
    ring
  simp only [symmetricPoissonBoundaryKappa, hq, Pi.div_apply, symmetricPoissonGraphNumerator, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero]

/-- The actual symmetric Poisson contour admits regular holomorphic
parameters, and the oblique coefficient has a real-analytic pullback in
each parameter. -/
theorem symmetric_poisson_graph_holomorphic_boundary {lam s : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) :
    let Ω := symmetricGraphDomain (symmetricPoissonGraphHeight lam s)
    ∀ z ∈ frontier Ω, ∃ p : HolomorphicBoundaryParameter (frontier Ω) z,
      AnalyticAt ℝ (fun t : ℝ => symmetricPoissonBoundaryKappa (p.f (t : ℂ))) p.t := by
  dsimp only
  obtain ⟨_, hY0, hY1, _, _, _, _, _, hG, _⟩ := symmetric_poisson_graph_domain hl hls hl1
  intro z hz
  have hzG : z.re ∈ Icc (0 : ℝ) 1 ∧ |z.im| = symmetricPoissonGraphHeight lam s z.re := by
    simpa only [hG, Set.mem_ofPred_eq] using hz
  rcases eq_or_lt_of_le hzG.1.1 with he | he
  · have hIm : z.im = 0 := by rw [← he, hY0, abs_eq_zero] at hzG; exact hzG.2
    have hz0 : z = ((0 : ℝ) : ℂ) := Complex.ext (by simpa using he.symm) (by simp [hIm])
    rw [hz0]
    obtain ⟨p, hp, κ, hκ, _, _, hEq⟩ :=
      poisson_graph_endpoint_parameter hl hls (a := 0) (e := 1) (Or.inl ⟨rfl, rfl⟩) hG
    exact ⟨p, by rw [hp]; exact hκ.congr hEq⟩
  rcases eq_or_lt_of_le hzG.1.2 with he' | he'
  · have hIm : z.im = 0 := by rw [he', hY1, abs_eq_zero] at hzG; exact hzG.2
    have hz1 : z = ((1 : ℝ) : ℂ) := Complex.ext (by simpa using he') (by simp [hIm])
    rw [hz1]
    obtain ⟨p, hp, κ, hκ, _, _, hEq⟩ :=
      poisson_graph_endpoint_parameter hl hls (a := 1) (e := -1) (Or.inr ⟨rfl, rfl⟩) hG
    exact ⟨p, by rw [hp]; exact hκ.congr hEq⟩
  exact poisson_graph_open_arc_parameter hl hls hl1 hG hz ⟨he, he'⟩

/-- At either real endpoint the actual oblique coefficient has an
analytic odd representative in a regular holomorphic chart. -/
theorem symmetric_poisson_graph_odd_endpoint_kappa {lam s a : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) (ha : a = 0 ∨ a = 1) :
    let Ω := symmetricGraphDomain (symmetricPoissonGraphHeight lam s)
    ∃ p : HolomorphicBoundaryParameter (frontier Ω) (a : ℂ), p.t = 0 ∧
      ∃ κ : ℝ → ℝ, AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧ (∀ t, κ (-t) = -κ t) ∧
        ∀ᶠ t : ℝ in 𝓝 0, κ t = symmetricPoissonBoundaryKappa (p.f (t : ℂ)) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, hG, _⟩ := symmetric_poisson_graph_domain hl hls hl1
  rcases ha with rfl | rfl
  · exact poisson_graph_endpoint_parameter hl hls (e := 1) (Or.inl ⟨rfl, rfl⟩) hG
  · exact poisson_graph_endpoint_parameter hl hls (e := -1) (Or.inr ⟨rfl, rfl⟩) hG

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_poisson_boundary_kappa_reciprocal, ``symmetric_poisson_boundary_kappa_conj,
      ``symmetric_poisson_graph_holomorphic_boundary, ``symmetric_poisson_graph_odd_endpoint_kappa] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
