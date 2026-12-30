import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionBarrier
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.ClosedFormHighSnr

/-! The scalar comparison and regularized slice initial-value problem. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private def sliceDrift (b c d1 D1 s M : ℝ) : ℝ :=
  -(Psi0 b c d1 D1 s M / (1 + s))

private theorem hasDerivAt_posPartSq (x : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with t ht
    simp [max_eq_right ht.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, max_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, smul_eq_mul]
    have heq : (fun t : ℝ => t⁻¹ * max t 0 ^ 2) = (fun t => max t 0) := by
      funext t
      rcases le_or_gt t 0 with h | h
      · rw [max_eq_right h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      · rw [max_eq_left h.le]; field_simp
    rw [heq]
    have hcont : ContinuousAt (fun t : ℝ => max t 0) 0 :=
      (continuous_id.max continuous_const).continuousAt
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · rw [max_eq_left h.le]
    refine (show HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x from by simpa using hasDerivAt_pow 2 x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with t ht
    simp [max_eq_left ht.le]

/-- An ordered initial pair stays ordered if the difference has nonpositive derivative
wherever that difference is positive. -/
private theorem le_on_Icc_of_crossing_deriv {T : ℝ} (hT : 0 ≤ T)
    {f g df dg : ℝ → ℝ} (h0 : f 0 ≤ g 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt f (df t) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (dg t) (Icc 0 T) t)
    (hstep : ∀ t ∈ Ioo (0 : ℝ) T, g t < f t → df t ≤ dg t) :
    ∀ t ∈ Icc (0 : ℝ) T, f t ≤ g t := by
  let q : ℝ → ℝ := fun t => max (f t - g t) 0 ^ 2
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt q (2 * max (f t - g t) 0 * (df t - dg t)) (Icc 0 T) t := by
    have h := (hasDerivAt_posPartSq ((f - g) t)).comp_hasDerivWithinAt t ((hf t ht).sub (hg t ht))
    simpa only [q, Function.comp_def, Pi.sub_apply] using h
  have hmono : AntitoneOn q (Icc (0 : ℝ) T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (HasDerivWithinAt.continuousOn hq) ?_ ?_
    · exact (fun t ht => (hq t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
    · intro t ht
      rw [((hq t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
      rw [interior_Icc] at ht
      rcases le_or_gt (f t) (g t) with h | h
      · simp [max_eq_right (sub_nonpos.mpr h)]
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hstep t ht h))
  intro t ht
  have hq_le := hmono ⟨le_rfl, hT⟩ ht ht.1
  have hq0 : q 0 = 0 := by simp [q, max_eq_right (sub_nonpos.mpr h0)]
  rw [hq0] at hq_le
  by_contra! h
  exact (not_lt_of_ge hq_le) (pow_pos (lt_of_lt_of_le (sub_pos.mpr h) (le_max_left _ _)) _)

private theorem sliceDrift_antitone {b c d1 D1 s : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hs : 0 ≤ s) :
    AntitoneOn (sliceDrift b c d1 D1 s) (Ici (dFn b c s)) :=
  fun _ hx _ hy hxy => neg_le_neg
    ((Psi0_div_concaveOn hb0 hb1 hc0 hc1 hs).1.monotoneOn hx hy hxy)

/-- The exact slice ODE has at most one solution above the distortion barrier.
The order comparison remains valid at the common initial value on the barrier. -/
theorem slice_ode_unique {b c d1 D1 w : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hw : 0 ≤ w)
    {z₁ z₂ : ℝ → ℝ} (hzero : z₁ 0 = z₂ 0)
    (h₁ : ∀ s ∈ Icc (0 : ℝ) w, HasDerivWithinAt z₁
      (-(Psi0 b c d1 D1 s (z₁ s) / (1 + s))) (Icc 0 w) s)
    (h₂ : ∀ s ∈ Icc (0 : ℝ) w, HasDerivWithinAt z₂
      (-(Psi0 b c d1 D1 s (z₂ s) / (1 + s))) (Icc 0 w) s)
    (hd₁ : ∀ s ∈ Icc (0 : ℝ) w, dFn b c s ≤ z₁ s)
    (hd₂ : ∀ s ∈ Icc (0 : ℝ) w, dFn b c s ≤ z₂ s) :
    EqOn z₁ z₂ (Icc 0 w) := by
  intro s hs
  refine le_antisymm (le_on_Icc_of_crossing_deriv hw hzero.le h₁ h₂ ?_ s hs)
    (le_on_Icc_of_crossing_deriv hw hzero.ge h₂ h₁ ?_ s hs)
  · intro t ht h
    have ht' : t ∈ Icc (0 : ℝ) w := ⟨ht.1.le,ht.2.le⟩
    exact (sliceDrift_antitone hb0 hb1 hc0 hc1 ht.1.le) (hd₂ t ht') (hd₁ t ht') h.le
  · intro t ht h
    have ht' : t ∈ Icc (0 : ℝ) w := ⟨ht.1.le,ht.2.le⟩
    exact (sliceDrift_antitone hb0 hb1 hc0 hc1 ht.1.le) (hd₁ t ht') (hd₂ t ht') h.le

private theorem continuousOn_sliceDrift_along {b c d1 D1 : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc1 : c < 1)
    {I : Set ℝ} {S M : ℝ → ℝ} (hS : ContinuousOn S I) (hM : ContinuousOn M I)
    (hDom : ∀ t ∈ I, 0 ≤ S t ∧ dFn b c (S t) ≤ M t) :
    ContinuousOn (fun t => sliceDrift b c d1 D1 (S t) (M t)) I := by
  let d : ℝ → ℝ := fun t => dFn b c (S t)
  have hd : ContinuousOn d I := fun t ht =>
    (hasDerivAt_dFn (b := b) hc1 (hDom t ht).1).continuousAt.comp_continuousWithinAt (hS t ht)
  have hdpos (t : ℝ) (ht : t ∈ I) : 0 < d t := dFn_pos hc1 (hDom t ht).1
  have hr : ContinuousOn (fun t => M t / d t) I :=
    hM.div hd (fun t ht => (hdpos t ht).ne')
  have hR : MapsTo (fun t => M t / d t) I (Ici 1) := by
    intro t ht
    exact (one_le_div (hdpos t ht)).mpr (hDom t ht).2
  have hx : ContinuousOn (fun t => xPlus b (M t) (d t)) I := by
    apply (hd.mul ((continuousOn_xPlus_one hb0 hb1).comp hr hR)).congr
    intro t ht
    have h := xPlus_homog hb0 hb1 zero_lt_one (hR ht) (hdpos t ht)
    rw [mul_one, mul_div_cancel₀ _ (hdpos t ht).ne'] at h
    exact h
  have hden (t : ℝ) (ht : t ∈ I) : 1 + S t * (1 - c) ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hDom t ht).1 (sub_nonneg.mpr hc1.le))).ne'
  have hfac : ContinuousOn (fun t => c / (1 + S t * (1 - c))) I :=
    continuousOn_const.div (continuousOn_const.add (hS.mul continuousOn_const)) hden
  have hleft : ContinuousOn (fun t => b * (xPlus b (M t) (d t) - xMinus b D1 d1)) I :=
    continuousOn_const.mul (hx.sub continuousOn_const)
  have hright : ContinuousOn (fun t => c / (1 + S t * (1 - c)) *
      (b * xPlus b (M t) (d t))) I :=
    hfac.mul (continuousOn_const.mul hx)
  have hden' (t : ℝ) (ht : t ∈ I) : 1 + S t ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (hDom t ht).1).ne'
  exact ((hleft.inf hright).div (continuousOn_const.add hS) hden').neg

private theorem sliceDrift_le_zero_and_ge_neg_one {b c d1 D1 s M : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hd1 : 0 < d1)
    (hD1 : d1 ≤ D1) (hs : 0 ≤ s) (hd : d1 ≤ dFn b c s) (hM : dFn b c s ≤ M) (hM1 : M ≤ 1) :
    sliceDrift b c d1 D1 s M ∈ Icc (-1 : ℝ) 0 := by
  have hds := dFn_pos (b := b) hc1 hs
  have hxp := (xPlus_spec hb0 hb1 hds hM).1
  have hxm := xMinus_spec hb0 hb1 hd1 hD1
  have hden : 0 < 1 + s * (1 - c) := by nlinarith
  have hψ : 0 ≤ Psi0 b c d1 D1 s M := by
    exact le_min (mul_nonneg hb0.le (sub_nonneg.mpr (hxm.2.1.trans (hd.trans hxp))))
      (mul_nonneg (div_nonneg hc0.le hden.le) (mul_nonneg hb0.le (hds.le.trans hxp)))
  have hψ1 : Psi0 b c d1 D1 s M ≤ 1 := by
    have hum := xPlus_le_M_div_b hb0 hb1 hds hM
    have hmul := (le_div_iff₀ hb0).mp hum
    exact (min_le_left _ _).trans (by nlinarith [mul_nonneg hb0.le hxm.1.le])
  have h1s : 0 < 1 + s := by linarith
  exact ⟨neg_le_neg ((div_le_one h1s).mpr (by linarith)),
    neg_nonpos.mpr (div_nonneg hψ h1s.le)⟩

/-- Clipping below by the strict subsolution bounds the time-scaled drift's spatial
Lipschitz constant, including at `v=0` where the drift is identically zero. -/
private theorem sliceDrift_clip_lipschitz {b c d1 D1 η v T : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hd1 : 0 < d1)
    (hη : 0 < η) (hv : 0 ≤ v) (hvT : v ≤ T) (hd : d1 ≤ dFn b c (v ^ 2))
    (hu : dFn b c (v ^ 2) + η * v ^ 2 ≤ 1) :
    let K := 2 * ((1 / (b * Real.sqrt (2 * (1 - b) * d1))) / Real.sqrt η) + 2 * T
    LipschitzWith K.toNNReal (fun x => 2 * v * sliceDrift b c d1 D1 (v ^ 2)
      (min 1 (max x (dFn b c (v ^ 2) + η * v ^ 2)))) := by
  let s := v ^ 2
  let ds := dFn b c s
  let lo := ds + η * v ^ 2
  let C := 1 / (b * Real.sqrt (2 * (1 - b) * d1))
  let K := 2 * (C / Real.sqrt η) + 2 * T
  let F : ℝ → ℝ := fun x => 2 * v * sliceDrift b c d1 D1 s x
  let clip : ℝ → ℝ := fun x => min 1 (max x lo)
  have hT : 0 ≤ T := hv.trans hvT
  have hK : 0 ≤ K := by dsimp [K,C]; positivity
  have hclip : LipschitzWith 1 clip := (LipschitzWith.id.max_const lo).const_min 1
  have hclip_mem (x : ℝ) : clip x ∈ Icc lo 1 :=
    ⟨le_min hu (le_max_right _ _), min_le_left _ _⟩
  change LipschitzWith K.toNNReal (F ∘ clip)
  by_cases hvzero : v = 0
  · have heq : F ∘ clip = fun _ => (0 : ℝ) := by ext x; simp [F, hvzero]
    rw [heq]
    exact LipschitzWith.const' (α := ℝ) (0 : ℝ)
  have hv0 : 0 < v := lt_of_le_of_ne hv (Ne.symm hvzero)
  have hs : 0 ≤ s := sq_nonneg _
  have hds : ds < lo := by dsimp only [lo]; linarith [mul_pos hη (sq_pos_of_pos hv0)]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLambda (M : ℝ) (hM : M ∈ Icc lo 1) :
      2 * v * lambdaPsi0 b c d1 D1 s M ≤ K := by
    have hdsM := hds.trans_le hM.1
    have hηv_pos : 0 < Real.sqrt η * v := mul_pos (Real.sqrt_pos.2 hη) hv0
    have hηv_le : Real.sqrt η * v ≤ Real.sqrt (M - ds) := by
      have hMlo : ds + η * v ^ 2 ≤ M := hM.1
      calc
        Real.sqrt η * v = Real.sqrt (η * v ^ 2) := by rw [Real.sqrt_mul hη.le, Real.sqrt_sq hv]
        _ ≤ Real.sqrt (M - ds) := Real.sqrt_le_sqrt (by linarith)
    have hb1' : 0 < 1 - b := sub_pos.mpr hb1
    have hCpos : 0 < b * Real.sqrt (2 * (1 - b) * d1) := by positivity
    have hC_le : 1 / (b * Real.sqrt (2 * (1 - b) * ds)) ≤ C :=
      one_div_le_one_div_of_le hCpos (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (by positivity))) hb0.le)
    have hLambda' := lambdaPsi0_le_inv_sqrt (d1 := d1) (D1 := D1) hb0 hb1 hc0 hc1 hs hdsM hM.2
    calc
      2 * v * lambdaPsi0 b c d1 D1 s M ≤
          2 * v * (C * (1 / (Real.sqrt η * v)) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hLambda'.trans (add_le_add_left ?_ 1)
        exact mul_le_mul hC_le (one_div_le_one_div_of_le hηv_pos hηv_le) (by positivity) hC
      _ = 2 * (C / Real.sqrt η) + 2 * v := by
        field_simp [hv0.ne', (Real.sqrt_pos.2 hη).ne']
      _ ≤ K := by dsimp only [K]; linarith
  have hOrdered {x y : ℝ} (hx : x ∈ Icc lo 1) (hy : y ∈ Icc lo 1) (hxy : x ≤ y) :
      dist (F x) (F y) ≤ K * dist x y := by
    have hdx := hds.trans_le hx.1
    have hdy := hds.trans_le hy.1
    have hF : F y ≤ F x := mul_le_mul_of_nonneg_left
      ((sliceDrift_antitone hb0 hb1 hc0 hc1 hs) hdx.le hdy.le hxy) (by positivity)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hF),
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    have hsg := (lambdaPsi0_supergradient (d1 := d1) (D1 := D1) hb0 hb1 hc0 hc1 hs hdx).2.1 y hdy.le
    calc
      F x - F y ≤ (2 * v * lambdaPsi0 b c d1 D1 s x) * (y - x) := by
        dsimp only [F, sliceDrift]; linarith [mul_le_mul_of_nonneg_left hsg (show 0 ≤ 2 * v by positivity)]
      _ ≤ K * (y - x) := mul_le_mul_of_nonneg_right (hLambda x hx) (sub_nonneg.mpr hxy)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ hK]
  have hxy : dist (clip x) (clip y) ≤ dist x y := by simpa using hclip.dist_le_mul x y
  rcases le_total (clip x) (clip y) with h | h
  · exact (hOrdered (hclip_mem x) (hclip_mem y) h).trans (mul_le_mul_of_nonneg_left hxy hK)
  · rw [dist_comm ((F ∘ clip) x)]
    exact (hOrdered (hclip_mem y) (hclip_mem x) h).trans
      (mul_le_mul_of_nonneg_left (by rwa [dist_comm (clip y)]) hK)

set_option maxHeartbeats 1000000 in
/-- The exact compression slice IVP has a unique solution above the distortion barrier.
Clipping the `s=v²` drift between the strict subsolution and one makes its spatial
Lipschitz constant uniform. Scalar comparison then removes the clipping. -/
theorem exists_exact_slice_ode {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb0 : 0 < b) (hb1 : b < 1)
    (hD1 : p2pLimit P N1 b ≤ D1)
    (hbarrier : p2pLimit P N1 b ^ (1 / b) * p2pLimit P N2 b ^ (1 - 1 / b) <
      xMinus b D1 (p2pLimit P N1 b)) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    ∃ z : ℝ → ℝ, ContDiff ℝ 1 z ∧ z 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) w, HasDerivAt z (-(Psi0 b c d1 D1 s (z s) / (1 + s))) s) ∧
      (∀ s ∈ Ioc (0 : ℝ) w, dFn b c s < z s) ∧
      (∀ s ∈ Icc (0 : ℝ) w, z s ≤ 1) ∧ -(b * c) < deriv z 0 ∧
      (∃ η > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) w, η * s ≤ z s - dFn b c s) ∧
      ∀ y : ℝ → ℝ, y 0 = 1 →
        (∀ s ∈ Icc (0 : ℝ) w, HasDerivWithinAt y
          (-(Psi0 b c d1 D1 s (y s) / (1 + s))) (Icc 0 w) s) →
        (∀ s ∈ Ioc (0 : ℝ) w, dFn b c s < y s) → EqOn y z (Icc 0 w) := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let d1 := p2pLimit P N1 b
  let d := dFn b c
  let T := Real.sqrt w
  let f := sliceDrift b c d1 D1
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hd1 : 0 < d1 := p2pLimit_pos hP hN1
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hT : 0 < T := Real.sqrt_pos.2 hw
  have hT2 : T ^ 2 = w := Real.sq_sqrt hw.le
  have hsquare : MapsTo (fun v : ℝ => v ^ 2) (Icc (0 : ℝ) T) (Icc 0 w) := by
    intro v hv
    exact ⟨sq_nonneg _, by nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (add_nonneg hT.le hv.1)]⟩
  have hsqrt : MapsTo Real.sqrt (Icc (0 : ℝ) w) (Icc 0 T) :=
    fun s hs => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hs.2⟩
  obtain ⟨u, η, hη, hu, hstrict⟩ := exists_linear_lift_subsolution hP hN1 hN12 hb0 hb1 hD1 hbarrier
  let clip : ℝ → ℝ → ℝ := fun s x => min 1 (max x (u.u s))
  let F : ℝ → ℝ → ℝ := fun v x => 2 * v * f (v ^ 2) (clip (v ^ 2) x)
  have hu_barrier (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) : d s ≤ u.u s := by
    rw [hu s]
    exact le_add_of_nonneg_right (mul_nonneg hη.le hs.1)
  have hclip_range (s x : ℝ) (hs : s ∈ Icc (0 : ℝ) w) :
      clip s x ∈ Icc (u.u s) 1 :=
    ⟨le_min (u.u_le_one s hs) (le_max_right _ _), min_le_left _ _⟩
  have hclip_bound (v x : ℝ) (hv : v ∈ Icc (0 : ℝ) T) :
      f (v ^ 2) (clip (v ^ 2) x) ∈ Icc (-1 : ℝ) 0 := by
    have hs := hsquare hv
    have hclip := hclip_range (v ^ 2) x hs
    exact sliceDrift_le_zero_and_ge_neg_one hb0 hb1 hc0 hc1 hd1 hD1 hs.1
      (dFn_gt_d1 hP hN1 hb0 hs.1).le ((hu_barrier _ hs).trans hclip.1) hclip.2
  let L : ℝ≥0 := ⟨2 * T, by positivity⟩
  let a : ℝ≥0 := L * ⟨T, hT.le⟩
  let K : ℝ≥0 := (2 * ((1 / (b * Real.sqrt (2 * (1 - b) * d1))) / Real.sqrt η) + 2 * T).toNNReal
  let t0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hpicard : IsPicardLindelof F t0 (1 : ℝ) a 0 L K := by
    constructor
    · intro v hv
      have hs := hsquare hv
      have hlu : dFn b c (v ^ 2) + η * v ^ 2 ≤ 1 := by
        rw [← hu (v ^ 2)]
        exact u.u_le_one _ hs
      have h := sliceDrift_clip_lipschitz (d1 := d1) (D1 := D1) hb0 hb1 hc0 hc1 hd1 hη hv.1 hv.2
        (dFn_gt_d1 hP hN1 hb0 hs.1).le hlu
      simpa only [K, F, clip, f, hu] using h.lipschitzOnWith
    · intro x _
      have hscont : ContinuousOn (fun v : ℝ => v ^ 2) (Icc 0 T) := (continuous_id.pow 2).continuousOn
      have hucont : ContinuousOn (fun v : ℝ => u.u (v ^ 2)) (Icc 0 T) := u.u_cont.comp hscont hsquare
      have hclipcont : ContinuousOn (fun v : ℝ => clip (v ^ 2) x) (Icc 0 T) :=
        continuousOn_const.inf (continuousOn_const.sup hucont)
      have hfc : ContinuousOn (fun v : ℝ => f (v ^ 2) (clip (v ^ 2) x)) (Icc 0 T) := by
        refine continuousOn_sliceDrift_along hb0 hb1 hc1 hscont hclipcont ?_
        intro v hv
        have hs := hsquare hv
        exact ⟨hs.1, (hu_barrier _ hs).trans (hclip_range _ x hs).1⟩
      exact (continuousOn_const.mul continuous_id.continuousOn).mul hfc
    · intro v hv x _
      have hF := hclip_bound v x hv
      change ‖2 * v * f (v ^ 2) (clip (v ^ 2) x)‖ ≤ 2 * T
      have hv_nonneg : 0 ≤ 2 * v := mul_nonneg (by norm_num) hv.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv_nonneg, abs_of_nonpos hF.2]
      have hneg : -f (v ^ 2) (clip (v ^ 2) x) ≤ 1 := by linarith [hF.1]
      have hprod := mul_le_mul_of_nonneg_left hneg hv_nonneg
      linarith only [hprod, hv.2]
    · simp [t0, a, max_eq_left hT.le]
      change (L : ℝ) * T ≤ (L : ℝ) * T
      exact le_rfl
  obtain ⟨X, hX0, hXderiv⟩ := hpicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change X 0 = 1 at hX0
  have hXcont : ContinuousOn X (Icc (0 : ℝ) T) := HasDerivWithinAt.continuousOn hXderiv
  have hXu : ∀ v ∈ Icc (0 : ℝ) T, u.u (v ^ 2) ≤ X v := by
    have hder (v : ℝ) (hv : v ∈ Icc (0 : ℝ) T) : HasDerivWithinAt
        (fun t : ℝ => u.u (t ^ 2)) (2 * v * deriv u.u (v ^ 2)) (Icc 0 T) v := by
      have hs := hsquare hv
      have hder_s : DifferentiableAt ℝ u.u (v ^ 2) := by
        rw [show u.u = (fun s => d s + η * s) from funext hu]
        exact (hasDerivAt_dFn (b := b) hc1 hs.1).differentiableAt.add
          ((hasDerivAt_id (v ^ 2)).const_mul η).differentiableAt
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
      have hdu : HasDerivAt u.u (deriv u.u (v ^ 2)) (v ^ 2) := hder_s.hasDerivAt
      rw [mul_comm (2 * v) (deriv u.u (v ^ 2))]
      exact (hdu.comp v hsq).hasDerivWithinAt
    refine le_on_Icc_of_crossing_deriv hT.le (by simp [u.u_zero, hX0]) hder hXderiv ?_
    intro v hv hcross
    have hs := hsquare (show v ∈ Icc 0 T from ⟨hv.1.le,hv.2.le⟩)
    have hcl : clip (v ^ 2) (X v) = u.u (v ^ 2) := by
      simp [clip, max_eq_right hcross.le, min_eq_right (u.u_le_one _ hs)]
    rw [show F v (X v) = 2 * v * f (v ^ 2) (u.u (v ^ 2)) by simp only [F, hcl]]
    exact mul_le_mul_of_nonneg_left (hstrict _ hs).le (mul_nonneg (by norm_num) hv.1.le)
  have hX1 : ∀ v ∈ Icc (0 : ℝ) T, X v ≤ 1 := by
    change ∀ v ∈ Icc (0 : ℝ) T, X v ≤ (fun _ : ℝ => (1 : ℝ)) v
    refine le_on_Icc_of_crossing_deriv hT.le (by simp [hX0]) hXderiv
      (dg := fun _ => 0) (fun v _ => (hasDerivAt_const v (1 : ℝ)).hasDerivWithinAt) ?_
    intro v hv _
    have hv' : v ∈ Icc (0 : ℝ) T := ⟨hv.1.le,hv.2.le⟩
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hv.1.le)
      (hclip_bound v (X v) hv').2
  have hFback (v : ℝ) (hv : v ∈ Icc (0 : ℝ) T) : F v (X v) = 2 * v * f (v ^ 2) (X v) := by
    simp [F, clip, max_eq_left (hXu v hv), min_eq_right (hX1 v hv)]
  let G : ℝ → ℝ := fun s => f s (X (Real.sqrt s))
  have hG : ContinuousOn G (Icc (0 : ℝ) w) := by
    have hXS : ContinuousOn (fun s => X (Real.sqrt s)) (Icc 0 w) :=
      hXcont.comp Real.continuous_sqrt.continuousOn hsqrt
    refine continuousOn_sliceDrift_along hb0 hb1 hc1 continuous_id.continuousOn hXS ?_
    intro s hs
    have h := hXu (Real.sqrt s) (hsqrt hs)
    rw [Real.sq_sqrt hs.1] at h
    exact ⟨hs.1, (hu_barrier s hs).trans h⟩
  let Gext : ℝ → ℝ := fun s => G (max 0 (min w s))
  have hGext : Continuous Gext := by
    apply continuousOn_univ.mp
    exact hG.comp ((continuous_const.max (continuous_const.min continuous_id)).continuousOn)
      fun s _ => ⟨le_max_left _ _, max_le hw.le (min_le_left _ _)⟩
  have hGext_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) : Gext s = G s := by
    simp [Gext, min_eq_right hs.2, max_eq_right hs.1]
  let z : ℝ → ℝ := fun s => 1 + ∫ t in (0 : ℝ)..s, Gext t
  have hz0 : z 0 = 1 := by simp [z]
  have hz_all (s : ℝ) : HasDerivAt z (Gext s) s :=
    (hGext.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add 1
  have hZmatch (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) : z s = X (Real.sqrt s) := by
    have hint : ∫ t in (0 : ℝ)..s, Gext t = X (Real.sqrt s) - X (Real.sqrt 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
        ((hXcont.comp Real.continuous_sqrt.continuousOn hsqrt).mono (Icc_subset_Icc le_rfl hs.2))
      · intro t ht
        have ht' : t ∈ Icc (0 : ℝ) w := ⟨ht.1.le, ht.2.le.trans hs.2⟩
        have ht'' : t < w := ht.2.trans_le hs.2
        have hv_pos := Real.sqrt_pos.2 ht.1
        have hv_lt : Real.sqrt t < T := Real.sqrt_lt_sqrt ht.1.le ht''
        have hv_mem : Real.sqrt t ∈ Icc (0 : ℝ) T := ⟨hv_pos.le,hv_lt.le⟩
        have hvD := (hXderiv _ hv_mem).hasDerivAt (Icc_mem_nhds hv_pos hv_lt)
        rw [hFback _ hv_mem, Real.sq_sqrt ht.1.le] at hvD
        have hprod := hvD.comp t (Real.hasDerivAt_sqrt ht.1.ne')
        rw [show (2 * Real.sqrt t * f t (X (Real.sqrt t))) * (1 / (2 * Real.sqrt t)) = Gext t by
          rw [hGext_eq t ht']; dsimp only [G]; field_simp [hv_pos.ne']] at hprod
        exact hprod.hasDerivWithinAt
      · exact hGext.intervalIntegrable 0 s
    dsimp only [z]
    rw [hint, Real.sqrt_zero, hX0]
    ring
  have hz_exact (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) : HasDerivAt z (f s (z s)) s := by
    simpa only [hGext_eq s hs, G, ← hZmatch s hs] using hz_all s
  have hz_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) : z s ≤ 1 := by
    rw [hZmatch s hs]; exact hX1 _ (hsqrt hs)
  have hz_gt (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) w) : d s < z s := by
    have hs' : s ∈ Icc (0 : ℝ) w := ⟨hs.1.le,hs.2⟩
    have h := hXu (Real.sqrt s) (hsqrt hs')
    rw [Real.sq_sqrt hs.1.le, ← hZmatch s hs'] at h
    exact (u.u_gt_d s hs).trans_le h
  have hz_bar (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) : d s ≤ z s := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h, hz0, d, dFn_zero]
    · exact (hz_gt s ⟨h,hs.2⟩).le
  have hz_C1 : ContDiff ℝ 1 z := by
    refine contDiff_one_iff_deriv.2 ⟨fun s => (hz_all s).differentiableAt, ?_⟩
    simpa only [show deriv z = Gext from funext fun s => (hz_all s).deriv] using hGext
  have hz_slope : -(b * c) < deriv z 0 := by
    have hbar := (barrier_ineq_iff (D1 := D1) hP hN1 hN12 hb0 hb1 hD1).mpr hbarrier 0 ⟨le_rfl, hw.le⟩
    rw [(hz_exact 0 ⟨le_rfl, hw.le⟩).deriv, hz0]
    simpa [dFn_zero, f, sliceDrift] using hbar
  have hz_sep (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) w) : η * s ≤ z s - d s := by
    have hs' : s ∈ Icc (0 : ℝ) w := ⟨hs.1.le, hs.2⟩
    have h := hXu (Real.sqrt s) (hsqrt hs')
    rw [Real.sq_sqrt hs.1.le, hu s, ← hZmatch s hs'] at h
    linarith
  refine ⟨z, hz_C1, hz0, hz_exact, hz_gt, hz_le, hz_slope, ⟨η, hη, hz_sep⟩,
    fun y hy0 hyD hygt => ?_⟩
  refine slice_ode_unique hb0 hb1 hc0 hc1 hw.le (hy0.trans hz0.symm) hyD
    (fun s hs => (hz_exact s hs).hasDerivWithinAt) ?_ hz_bar
  intro s hs
  rcases eq_or_lt_of_le hs.1 with h | h
  · simp [← h, hy0, dFn_zero]
  · exact (hygt s ⟨h,hs.2⟩).le

/-- The exact slice solution satisfies the admissibility conditions of the
concave-Gronwall inequality, including linear separation from the barrier. -/
theorem exists_exact_slice_subsolution {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb0 : 0 < b) (hb1 : b < 1)
    (hD1 : p2pLimit P N1 b ≤ D1)
    (hbarrier : p2pLimit P N1 b ^ (1 / b) * p2pLimit P N2 b ^ (1 - 1 / b) <
      xMinus b D1 (p2pLimit P N1 b)) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    ∃ sub : AdmissibleSubsolution b c d1 D1 w,
      ContDiff ℝ 1 sub.u ∧
      ∀ s ∈ Icc (0 : ℝ) w, HasDerivAt sub.u (-(Psi0 b c d1 D1 s (sub.u s) / (1 + s))) s := by
  let w := wParam P N1 N2
  obtain ⟨z, hzC1, hz0, hzDeriv, hzGt, hzLe, _, hzSep, _⟩ :=
    exists_exact_slice_ode hP hN1 hN12 hb0 hb1 hD1 hbarrier
  have hcont := (contDiff_one_iff_deriv.mp hzC1).2
  let sub : AdmissibleSubsolution b (cParam P N1) (p2pLimit P N1 b) D1 w :=
    { u := z
      u_cont := hzC1.continuous.continuousOn
      u_zero := hz0
      u_gt_d := hzGt
      u_le_one := hzLe
      sep_linear := hzSep
      knots := ∅
      u_diff := fun s hs _ => (hzDeriv s ⟨hs.1.le, hs.2.le⟩).differentiableAt
      u_subsol := fun s hs _ => (hzDeriv s ⟨hs.1.le, hs.2.le⟩).deriv.le
      u_ftc := by
        intro r s hr hrs hs
        have hS : Icc r s ⊆ Icc (0 : ℝ) w := Icc_subset_Icc hr hs
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := z) (f' := deriv z)
          (fun t ht => by
            rw [uIcc_of_le hrs] at ht
            exact hasDerivAt_deriv_iff.mpr (hzDeriv t (hS ht)).differentiableAt)
          (hcont.intervalIntegrable r s)
        rw [intervalIntegral.integral_of_le hrs] at hFTC
        exact hFTC.symm
      u_deriv_int := hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self }
  exact ⟨sub, hzC1, hzDeriv⟩

/-- The exact solution at `D₁=d₁` yields a subsolution for nearby `D₁ ≥ d₁` by subtracting
`ε s`. The allowable neighborhood follows explicitly from the decreasing root curve. -/
theorem exists_perturbed_slice_subsolution {b c d1 D1 w ε ξ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hd1 : 0 < d1)
    (hD1 : d1 ≤ D1) (hε : 0 < ε) (hεξ : ε < ξ) (hεd : ε < b * d1)
    (hnear : D1 < Mcurve b d1 (d1 - ε / b))
    (base : AdmissibleSubsolution b c d1 d1 w) (hC1 : ContDiff ℝ 1 base.u)
    (hsol : ∀ s ∈ Icc (0 : ℝ) w,
      HasDerivAt base.u (-(Psi0 b c d1 d1 s (base.u s) / (1 + s))) s)
    (hsep : ∀ s ∈ Ioc (0 : ℝ) w, ξ * s ≤ base.u s - dFn b c s) :
    ∃ sub : AdmissibleSubsolution b c d1 D1 w, ∀ s, sub.u s = base.u s - ε * s := by
  let z : ℝ → ℝ := fun s => base.u s - ε * s
  have hz0 : z 0 = 1 := by simp [z, base.u_zero]
  have hzC1 : ContDiff ℝ 1 z := hC1.sub (contDiff_const.mul contDiff_id)
  have hz_sep (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) w) : (ξ - ε) * s ≤ z s - dFn b c s := by
    dsimp only [z]
    linarith [hsep s hs]
  have hzGt (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) w) : dFn b c s < z s := by
    linarith [hz_sep s hs, mul_pos (sub_pos.mpr hεξ) hs.1]
  have ha0 : 0 < d1 - ε / b := sub_pos.mpr ((div_lt_iff₀ hb0).mpr (by simpa [mul_comm] using hεd))
  have hXM := xMinus_spec hb0 hb1 hd1 hD1
  have hxm : d1 - ε / b < xMinus b D1 d1 := by
    by_contra! hle
    have h := (Mcurve_strictAntiOn_left hb0 hb1 hd1).antitoneOn ⟨hXM.1,hXM.2.1⟩
      ⟨ha0, by linarith [div_pos hε hb0]⟩ hle
    rw [hXM.2.2] at h
    exact (not_le_of_gt hnear) h
  have hder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) :
      HasDerivAt z (-(Psi0 b c d1 d1 s (base.u s) / (1 + s)) - ε) s := by
    have hlinear : HasDerivAt (fun t : ℝ => ε * t) ε s := by
      simpa using (hasDerivAt_id s).const_mul ε
    exact (hsol s hs).sub hlinear
  have hsub (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) w) :
      deriv z s ≤ -(Psi0 b c d1 D1 s (z s) / (1 + s)) := by
    rw [(hder s ⟨hs.1.le, hs.2.le⟩).deriv]
    let d := dFn b c s
    let xp := xPlus b (z s) d
    let x0 := xPlus b (base.u s) d
    let fac := c / (1 + s * (1 - c))
    have hpos : 0 < d := dFn_pos hc1 hs.1.le
    have hfac : 0 ≤ fac := div_nonneg hc0.le (by nlinarith [hs.1])
    have hzle : z s ≤ base.u s := sub_le_self _ (mul_nonneg hε.le hs.1.le)
    have hdle : d ≤ z s := (hzGt s ⟨hs.1,hs.2.le⟩).le
    have hxp : xp ≤ x0 := (xPlus_strictMono_M hb0 hb1 hpos).monotoneOn hdle (hdle.trans hzle) hzle
    have hleft : b * (xp - xMinus b D1 d1) ≤ b * (x0 - d1) + ε := by
      have h : d1 - xMinus b D1 d1 < ε / b := by linarith
      have hmul := (lt_div_iff₀ hb0).mp h
      nlinarith [hmul, mul_le_mul_of_nonneg_left hxp hb0.le]
    have hright : fac * (b * xp) ≤ fac * (b * x0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxp hb0.le) hfac
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hψ : Psi0 b c d1 D1 s (z s) ≤ Psi0 b c d1 d1 s (base.u s) + ε := by
      unfold Psi0
      rw [xMinus_self hb0 hb1 hd1]
      change min (b * (xp - xMinus b D1 d1)) (fac * (b * xp)) ≤
        min (b * (x0 - d1)) (fac * (b * x0)) + ε
      rcases le_total (b * (x0 - d1)) (fac * (b * x0)) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans hleft
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (hright.trans (le_add_of_nonneg_right hε.le))
    have hscaled := div_le_div_of_nonneg_right hψ h1s.le
    rw [add_div] at hscaled
    linarith [div_le_self hε.le (by linarith [hs.1] : 1 ≤ 1 + s)]
  have hcontin := (contDiff_one_iff_deriv.mp hzC1).2
  refine ⟨{ u := z
            u_cont := hzC1.continuous.continuousOn
            u_zero := hz0
            u_gt_d := hzGt
            u_le_one := fun s hs => (sub_le_self _ (mul_nonneg hε.le hs.1)).trans (base.u_le_one s hs)
            sep_linear := ⟨ξ - ε, sub_pos.mpr hεξ, hz_sep⟩
            knots := ∅
            u_diff := fun s hs _ => (hder s ⟨hs.1.le,hs.2.le⟩).differentiableAt
            u_subsol := fun s hs _ => hsub s hs
            u_ftc := by
              intro r s hr hrs hs
              have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := z) (f' := deriv z)
                (fun t ht => hasDerivAt_deriv_iff.mpr ((contDiff_one_iff_deriv.mp hzC1).1 t))
                (hcontin.intervalIntegrable r s)
              rw [intervalIntegral.integral_of_le hrs] at hFTC
              exact hFTC.symm
            u_deriv_int := hcontin.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self },
          fun s => rfl⟩

/-- A single affine perturbation of the optimal-slice solution supplies admissible
subsolutions with a uniform endpoint gap for all nearby first-receiver distortions. -/
theorem exists_subsolutions_near_optimal_first_distortion {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb0 : 0 < b) (hb1 : b < 1) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    let d2 := p2pLimit P N2 b
    ∃ γ > (0 : ℝ), ∃ Dmax > d1, ∀ D1 ∈ Ico d1 Dmax,
      ∃ sub : AdmissibleSubsolution b c d1 D1 w, d2 + γ < sub.u w := by
  let w := wParam P N1 N2
  let d1 := p2pLimit P N1 b
  let d2 := p2pLimit P N2 b
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hd1 : 0 < d1 := p2pLimit_pos hP hN1
  obtain ⟨base, hC1, hsol⟩ := exists_exact_slice_subsolution hP hN1 hN12 hb0 hb1
    (le_refl d1) (barrier_holds_at_d1 hP hN1 hN12 hb0 hb1)
  obtain ⟨ξ, hξ, hsep⟩ := base.sep_linear
  have hwGap : d2 < base.u w := by
    change p2pLimit P N2 b < base.u w
    rw [← dFn_wParam hP hN1 hN12]
    exact base.u_gt_d w ⟨hw, le_rfl⟩
  let γ := (base.u w - d2) / 4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let ε := min (ξ / 2) (min (b * d1 / 2) (γ / (w + 1)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεξ : ε < ξ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεd : ε < b * d1 := by
    have h : ε ≤ b * d1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [mul_pos hb0 hd1]
  have hεw : ε * w ≤ γ := by
    have h : ε ≤ γ / (w + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hi := (le_div_iff₀ (show 0 < w + 1 by positivity)).mp h
    linarith
  let x := d1 - ε / b
  let Dmax := Mcurve b d1 x
  have hx0 : 0 < x := sub_pos.mpr ((div_lt_iff₀ hb0).mpr (by simpa [mul_comm] using hεd))
  have hxd : x < d1 := sub_lt_self _ (div_pos hε hb0)
  have hDmax : d1 < Dmax := by
    have h := (Mcurve_strictAntiOn_left hb0 hb1 hd1) ⟨hx0,hxd.le⟩ ⟨hd1,le_rfl⟩ hxd
    rwa [Mcurve_at_d hb0 hb1 hd1] at h
  refine ⟨γ, hγ, Dmax, hDmax, fun D1 hD1 => ?_⟩
  obtain ⟨sub, hu⟩ := exists_perturbed_slice_subsolution hb0 hb1 (cParam_pos hP hN1)
    (cParam_lt_one hP hN1) hd1 hD1.1 hε hεξ hεd hD1.2 base hC1 hsol hsep
  refine ⟨sub, ?_⟩
  rw [hu w]
  dsimp only [γ] at hεw ⊢
  linarith

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
