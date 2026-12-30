import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveHolomorphicUnitRoot
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveUnitKernel
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.MonomialBarrierArc
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveArcEmbedding

/-! Pointwise uniqueness on the annulus selects a single holomorphic
branch and identifies its values on the corresponding kernel arc. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Set Topology

variable {P : Params3}

private def kernelNormBound (P : Params3) (law : ArrivalLaw) (x : ℂ) : Prop :=
  ‖arrivalPGF law P.lam2 x‖ *
    (‖1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x‖ + P.s3) < 1

/-- The unique open-disk solution wherever the strict norm bound holds. -/
def unitKernelSelectedRoot (hB1 : P.Branch1) (law : ArrivalLaw) (x : ℂ) : ℂ := by
  classical
  exact if h : P.kernelNormBound law x then
    Classical.choose (unitKernel_unique_cleared_root_of_norm_bound hB1 law h).exists
  else 0

private lemma unitKernelSelectedRoot_spec (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hbound : P.kernelNormBound law x) :
    ‖unitKernelSelectedRoot hB1 law x‖ < 1 ∧
      P.unitKernelFixedMap law x (unitKernelSelectedRoot hB1 law x) = unitKernelSelectedRoot hB1 law x := by
  rw [unitKernelSelectedRoot, dif_pos hbound]
  exact Classical.choose_spec (unitKernel_unique_cleared_root_of_norm_bound hB1 law hbound).exists

private lemma differentiableAt_kernelFixedMap (law : ArrivalLaw) {x : ℂ}
    (hx : x ≠ 0) (hd : law = .geometric → 1 + (P.lam2 : ℂ) * (1 - x) ≠ 0)
    (y : ℂ) : DifferentiableAt ℂ (fun z => P.unitKernelFixedMap law z y) x := by
  cases law
  · dsimp only [unitKernelFixedMap, arrivalPGF]
    fun_prop (disch := assumption)
  · have hd' := hd rfl
    dsimp only [unitKernelFixedMap, arrivalPGF]
    fun_prop (disch := first | assumption | positivity)

private lemma arrivalPGF_continuousAt (law : ArrivalLaw) (lam : ℝ) {x : ℂ}
    (hd : law = .geometric → 1 + (lam : ℂ) * (1 - x) ≠ 0) :
    ContinuousAt (arrivalPGF law lam) x := by
  cases law
  · unfold arrivalPGF
    fun_prop
  · have hd' := hd rfl
    unfold arrivalPGF
    fun_prop (disch := assumption)

private lemma kernelNormBound_eventually (law : ArrivalLaw) {x : ℂ}
    (hx : x ≠ 0) (hd : law = .geometric → 1 + (P.lam2 : ℂ) * (1 - x) ≠ 0)
    (hbound : P.kernelNormBound law x) : ∀ᶠ z in 𝓝 x, P.kernelNormBound law z := by
  have ha := arrivalPGF_continuousAt law P.lam2 hd
  have hb : ContinuousAt (fun z : ℂ => 1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / z) x := by
    fun_prop (disch := assumption)
  exact (ha.norm.mul (hb.norm.add continuousAt_const)).eventually_lt continuousAt_const hbound

private lemma unitKernelSelectedRoot_differentiableAt (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : x ≠ 0)
    (hd : law = .geometric → 1 + (P.lam2 : ℂ) * (1 - x) ≠ 0)
    (hbound : P.kernelNormBound law x) :
    DifferentiableAt ℂ (unitKernelSelectedRoot hB1 law) x := by
  let q := P.unitKernelFixedMap law
  let c : ℂ → ℂ := fun z => q z 0
  let b : ℂ → ℂ := fun z => (q z 1 - q z (-1)) / 2
  let a : ℂ → ℂ := fun z => (q z 1 + q z (-1)) / 2 - q z 0
  have hD (y : ℂ) : DifferentiableAt ℂ (fun z => q z y) x :=
    differentiableAt_kernelFixedMap law hx hd y
  have ha : DifferentiableAt ℂ a x := by dsimp only [a]; fun_prop
  have hb : DifferentiableAt ℂ b x := by dsimp only [b]; fun_prop
  have hc : DifferentiableAt ℂ c x := hD 0
  have he (z : ℂ) (hz : P.kernelNormBound law z) :
      (∀ y : ℂ, a z * y ^ 2 + b z * y + c z = q z y) ∧ ‖a z‖ + ‖b z‖ + ‖c z‖ < 1 := by
    obtain ⟨A, B, C, hq, hnorm⟩ := unitKernel_quadratic_of_norm_bound hB1 law hz
    have h0 := hq 0
    have h1 := hq 1
    have hm := hq (-1)
    change A * 0 ^ 2 + B * 0 + C = q z 0 at h0
    change A * 1 ^ 2 + B * 1 + C = q z 1 at h1
    change A * (-1) ^ 2 + B * (-1) + C = q z (-1) at hm
    have hc' : c z = C := by dsimp only [c]; linear_combination -h0
    have hb' : b z = B := by dsimp only [b]; linear_combination (-1/2 : ℂ) * h1 + (1/2 : ℂ) * hm
    have ha' : a z = A := by
      dsimp only [a]
      linear_combination (-1/2 : ℂ) * h1 + (-1/2 : ℂ) * hm + h0
    simpa only [ha', hb', hc'] using And.intro hq hnorm
  have hev := kernelNormBound_eventually law hx hd hbound
  apply differentiableAt_quadratic_unit_fixed_point ha hb hc
  · exact hev.mono fun z hz => (he z hz).2
  · filter_upwards [hev] with z hz
    have hf := unitKernelSelectedRoot_spec hB1 law hz
    exact ⟨hf.1, ((he z hz).1 _).trans hf.2⟩

private lemma geometric_arrival_denom_ne (hB1 : P.Branch1) {x : ℂ}
    (he : ‖x‖ < P.xEq .geometric) :
    1 + (P.lam2 : ℂ) * (1 - x) ≠ 0 := by
  have hs : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
  have hx := (lt_div_iff₀ P.hlam2_pos).mp he
  have hre : 0 < ((1 : ℂ) + (P.lam2 : ℂ) * (1 - x)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_le_mul_of_nonneg_left (Complex.re_le_norm x) P.hlam2_pos.le, P.hlam2_pos]
  intro heq
  simp [heq] at hre

/-- The selected cleared root is holomorphic across the whole open
annulus and across its unit-circle boundary away from one. -/
theorem lemma1_annulus_selected_root_holomorphic (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : 1 ≤ ‖x‖) (hne : x ≠ 1) (he : ‖x‖ < P.xEq law) :
    DifferentiableAt ℂ (unitKernelSelectedRoot hB1 law) x ∧
      ‖unitKernelSelectedRoot hB1 law x‖ < 1 ∧
      P.unitKernelFixedMap law x (unitKernelSelectedRoot hB1 law x) = unitKernelSelectedRoot hB1 law x := by
  have hbound : P.kernelNormBound law x := by
    rcases eq_or_lt_of_le hx with h | h
    · exact unit_kernel_norm_bound_on_circle hB1 law h.symm hne
    · exact unit_kernel_norm_bound_on_annulus hB1 law h he
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  have hd : law = .geometric → 1 + (P.lam2 : ℂ) * (1 - x) ≠ 0 := by
    rintro rfl
    exact geometric_arrival_denom_ne hB1 he
  exact ⟨unitKernelSelectedRoot_differentiableAt hB1 law hx0 hd hbound,
    unitKernelSelectedRoot_spec hB1 law hbound⟩

/-- At a point of the actual upper arc in the closed exterior annulus,
the holomorphic root equals the arc's real parameter. -/
theorem lemma1_selected_root_matches_upper_arc (hB1 : P.Branch1) (law : ArrivalLaw)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hdisc : P.discX law y < 0)
    (hx : 1 ≤ ‖P.xPlusCurve law y‖) (he : ‖P.xPlusCurve law y‖ < P.xEq law) :
    unitKernelSelectedRoot hB1 law (P.xPlusCurve law y) = (y : ℂ) := by
  let x := P.xPlusCurve law y
  obtain ⟨him, hker, _⟩ := thm2_kernel_upper_arc hB1 law hy0 hy1 hdisc
  have hne : x ≠ 1 := by
    intro h
    change 0 < x.im at him
    simp [h] at him
  have hbound : P.kernelNormBound law x := by
    rcases eq_or_lt_of_le hx with h | h
    · exact unit_kernel_norm_bound_on_circle hB1 law h.symm hne
    · exact unit_kernel_norm_bound_on_annulus hB1 law h he
  have hφ : arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0 := by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
    intro hzero
    unfold kernelR at hker
    change (arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y)⁻¹ - 1 -
      (P.s2 : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * ((y : ℂ)⁻¹ - 1) = 0 at hker
    rw [hzero, inv_zero] at hker
    have hi := congrArg Complex.im hker
    simp only [Complex.sub_im, Complex.zero_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.inv_im, zero_mul, mul_zero,
      add_zero, sub_zero, neg_zero, zero_div, neg_div] at hi
    have hp := mul_pos P.s2_pos (div_pos him (Complex.normSq_pos.mpr hx0))
    change 0 < P.s2 * (x.im / Complex.normSq x) at hp
    linarith
  have hyN : ‖(y : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    exact hy1
  have hyF := (unitKernelFixedMap_eq_iff_kernel law (Complex.ofReal_ne_zero.mpr hy0.ne') hφ).2 hker
  obtain ⟨w, _, huniq⟩ := unitKernel_unique_cleared_root_of_norm_bound hB1 law hbound
  exact (huniq _ (unitKernelSelectedRoot_spec hB1 law hbound)).trans (huniq _ ⟨hyN, hyF⟩).symm

/-- The selected root solves the original kernel everywhere in its
exterior annulus where the arrival PGF is nonzero. -/
theorem lemma1_annulus_selected_root_kernel (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : 1 ≤ ‖x‖) (hne : x ≠ 1) (he : ‖x‖ < P.xEq law)
    (hpx : arrivalPGF law P.lam2 x ≠ 0) :
    let y := unitKernelSelectedRoot hB1 law x
    ‖y‖ < 1 ∧ y ≠ 0 ∧ arrivalPGF law P.lam3 y ≠ 0 ∧ kernelR P law x y = 0 := by
  have hbound : P.kernelNormBound law x := by
    rcases eq_or_lt_of_le hx with h | h
    · exact unit_kernel_norm_bound_on_circle hB1 law h.symm hne
    · exact unit_kernel_norm_bound_on_annulus hB1 law h he
  obtain ⟨y, hy, _⟩ := unitKernel_unique_root_of_norm_bound hB1 law hpx hbound
  obtain ⟨z, _, huniq⟩ := unitKernel_unique_cleared_root_of_norm_bound hB1 law hbound
  have hyF := (unitKernelFixedMap_eq_iff_kernel law hy.2.1
    (mul_ne_zero hpx hy.2.2.1)).2 hy.2.2.2
  have hsel := huniq _ (unitKernelSelectedRoot_spec hB1 law hbound)
  rw [hsel, ← huniq _ ⟨hy.1, hyF⟩]
  exact hy

/-- Near an exterior point with a nonzero arrival PGF, the selected
unit root also satisfies the nonsingular rational equation on a full
neighborhood. This includes the interior overlap at a unit-circle point. -/
theorem lemma1_annulus_selected_root_eventually_kernel (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : 1 ≤ ‖x‖) (hne : x ≠ 1) (he : ‖x‖ < P.xEq law)
    (hpx : arrivalPGF law P.lam2 x ≠ 0) :
    ∀ᶠ z in 𝓝 x,
      let y := unitKernelSelectedRoot hB1 law z
      arrivalPGF law P.lam2 z * arrivalPGF law P.lam3 y ≠ 0 ∧ kernelR P law z y = 0 := by
  let f := unitKernelSelectedRoot hB1 law
  have hbound : P.kernelNormBound law x := by
    rcases eq_or_lt_of_le hx with h | h
    · exact unit_kernel_norm_bound_on_circle hB1 law h.symm hne
    · exact unit_kernel_norm_bound_on_annulus hB1 law h he
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  have hd2 : law = .geometric → 1 + (P.lam2 : ℂ) * (1 - x) ≠ 0 := by
    rintro rfl
    exact geometric_arrival_denom_ne hB1 he
  obtain ⟨hyN, hy0, hpy, _⟩ := lemma1_annulus_selected_root_kernel hB1 law hx hne he hpx
  have hd3 : law = .geometric → 1 + (P.lam3 : ℂ) * (1 - f x) ≠ 0 := by
    intro _
    have hpos : 0 < ((1 : ℂ) + (P.lam3 : ℂ) * (1 - f x)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [mul_pos P.hlam3_pos (sub_pos.mpr ((Complex.re_le_norm (f x)).trans_lt hyN))]
    intro hz
    simp [hz] at hpos
  have hf := (lemma1_annulus_selected_root_holomorphic hB1 law hx hne he).1.continuousAt
  have hφC : ContinuousAt (fun z => arrivalPGF law P.lam2 z * arrivalPGF law P.lam3 (f z)) x :=
    (arrivalPGF_continuousAt law P.lam2 hd2).mul ((arrivalPGF_continuousAt law P.lam3 hd3).comp hf)
  filter_upwards [kernelNormBound_eventually law hx0 hd2 hbound, hf.eventually_ne hy0,
    hφC.eventually_ne (mul_ne_zero hpx hpy)] with z hz hyz hφz
  change _ ≠ 0 ∧ kernelR P law z (f z) = 0
  exact ⟨hφz, (unitKernelFixedMap_eq_iff_kernel law hyz hφz).1
    (unitKernelSelectedRoot_spec hB1 law hz).2⟩

/-- The upper-arc identification extends to each endpoint on the closed
exterior annulus, including a left endpoint of modulus one. -/
theorem lemma1_selected_root_matches_closed_upper_arc (hB1 : P.Branch1) (law : ArrivalLaw)
    {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < 1)
    (hDl : P.discX law l = 0) (hDr : P.discX law r = 0)
    (hneg : ∀ y ∈ Ioo l r, P.discX law y < 0)
    (hleft : (P.xPlusCurve law l).re < 0)
    (hright : 1 < ‖P.xPlusCurve law r‖) (he : ‖P.xPlusCurve law r‖ < P.xEq law)
    {y : ℝ} (hy : y ∈ Icc l r) (hx : 1 ≤ ‖P.xPlusCurve law y‖) :
    unitKernelSelectedRoot hB1 law (P.xPlusCurve law y) = (y : ℂ) := by
  let X := P.xPlusCurve law
  have hDle (s : ℝ) (hs : s ∈ Icc l r) : P.discX law s ≤ 0 := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h, hDl]
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · simp [h', hDr]
    exact (hneg s ⟨h, h'⟩).le
  have hN (s : ℝ) (hs : s ∈ Icc l r) :
      ‖X s‖ ^ 2 = P.coeffC law s / P.coeffA law s := by
    rw [Complex.sq_norm]
    exact xPlusCurve_normSq law (P.coeffA_pos_of_mem_Ioc law (hl.trans_le hs.1)
      (hs.2.trans hr.le)) (hDle s hs)
  have hmono : StrictMonoOn (fun s => ‖X s‖) (Icc l r) := by
    intro s hs t ht hst
    have hlt := lemma1_normSq_strictMono hB1 law
      ⟨hl.trans_le hs.1, hs.2.trans hr.le⟩ ⟨hl.trans_le ht.1, ht.2.trans hr.le⟩ hst
    change P.coeffC law s / P.coeffA law s < P.coeffC law t / P.coeffA law t at hlt
    rw [← hN s hs, ← hN t ht] at hlt
    exact (sq_lt_sq₀ (norm_nonneg (X s)) (norm_nonneg (X t))).mp hlt
  have hrad (s : ℝ) (hs : s ∈ Icc l r) : ‖X s‖ < P.xEq law :=
    (hmono.monotoneOn hs ⟨hlr.le, le_rfl⟩ hs.2).trans_lt he
  have hX := xPlusCurve_continuousOn hB1 law hl hr.le y hy
  by_cases hyI : y ∈ Ioo l r
  · exact lemma1_selected_root_matches_upper_arc hB1 law
      (hl.trans hyI.1) (hyI.2.trans hr) (hneg y hyI) hx (hrad y hy)
  have hyE : y = l ∨ y = r := by
    by_contra! heq
    exact hyI ⟨lt_of_le_of_ne hy.1 heq.1.symm, lt_of_le_of_ne hy.2 heq.2⟩
  have hne : X y ≠ 1 := by
    intro h
    rcases hyE with h' | h'
    · rw [h'] at h
      change (X l).re < 0 at hleft
      simp only [h, Complex.one_re] at hleft
      linarith
    · rw [h'] at h
      change 1 < ‖X r‖ at hright
      simp [h] at hright
  have hselC := (lemma1_annulus_selected_root_holomorphic hB1 law hx hne (hrad y hy)).1.continuousAt
  have hcont : ContinuousWithinAt (fun t => unitKernelSelectedRoot hB1 law (X t)) (Ioo l r) y :=
    (hselC.comp_continuousWithinAt hX).mono Ioo_subset_Icc_self
  have hnear : ∀ᶠ t in 𝓝[Ioo l r] y, 1 ≤ ‖X t‖ := by
    rcases hyE with hL | hR
    · subst y
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hx.trans (hmono ⟨le_rfl, hlr.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1).le
    · subst y
      have hnorm : ContinuousWithinAt (fun t => ‖X t‖) (Ioo l r) r :=
        hX.norm.mono Ioo_subset_Icc_self
      have hev : ∀ᶠ t in 𝓝[Ioo l r] r, (1 : ℝ) < ‖X t‖ :=
        tendsto_const_nhds.eventually_lt hnorm hright
      exact hev.mono fun _ ht => ht.le
  haveI : NeBot (𝓝[Ioo l r] y) := mem_closure_iff_nhdsWithin_neBot.mp
    (by rwa [closure_Ioo hlr.ne])
  have heq : (fun t => unitKernelSelectedRoot hB1 law (X t)) =ᶠ[𝓝[Ioo l r] y]
      (fun t : ℝ => (t : ℂ)) := by
    filter_upwards [hnear, self_mem_nhdsWithin] with t ht hti
    exact lemma1_selected_root_matches_upper_arc hB1 law
      (hl.trans hti.1) (hti.2.trans hr) (hneg t hti) ht (hrad t ⟨hti.1.le, hti.2.le⟩)
  exact tendsto_nhds_unique_of_eventuallyEq hcont Complex.continuous_ofReal.continuousWithinAt heq

private lemma unitKernelFixedMap_conj (law : ArrivalLaw) (x y : ℂ) :
    starRingEnd ℂ (P.unitKernelFixedMap law x y) =
      P.unitKernelFixedMap law (starRingEnd ℂ x) (starRingEnd ℂ y) := by
  cases law <;> simp [unitKernelFixedMap, arrivalPGF, map_div₀]

/-- The exterior branch respects conjugation, so the closed upper-arc
identification also gives the reflected arc. -/
theorem lemma1_annulus_selected_root_conj (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : 1 ≤ ‖x‖) (hne : x ≠ 1) (he : ‖x‖ < P.xEq law) :
    unitKernelSelectedRoot hB1 law (starRingEnd ℂ x) =
      starRingEnd ℂ (unitKernelSelectedRoot hB1 law x) := by
  let z := starRingEnd ℂ x
  have hz : ‖z‖ = ‖x‖ := Complex.norm_conj x
  have hzne : z ≠ 1 := by
    intro h
    apply hne
    have h' := congrArg (starRingEnd ℂ) h
    simpa [z] using h'
  have hspec (v : ℂ) (hv : 1 ≤ ‖v‖) (hvne : v ≠ 1) (hvc : ‖v‖ < P.xEq law) :
      P.kernelNormBound law v := by
    rcases eq_or_lt_of_le hv with h | h
    · exact unit_kernel_norm_bound_on_circle hB1 law h.symm hvne
    · exact unit_kernel_norm_bound_on_annulus hB1 law h hvc
  have hxspec := unitKernelSelectedRoot_spec hB1 law (hspec x hx hne he)
  have hzbound := hspec z (by rwa [hz]) hzne (by rwa [hz])
  have hfixed := congrArg (starRingEnd ℂ) hxspec.2
  rw [unitKernelFixedMap_conj] at hfixed
  obtain ⟨w, _, huniq⟩ := unitKernel_unique_cleared_root_of_norm_bound hB1 law hzbound
  exact (huniq _ (unitKernelSelectedRoot_spec hB1 law hzbound)).trans
    (huniq _ ⟨by simpa only [Complex.norm_conj] using hxspec.1, hfixed⟩).symm

/-- The actual ordered branch endpoints determine an arc on which the
holomorphic exterior root matches the contour parameter, including the
reflected arc and every endpoint in the closed exterior annulus. -/
theorem lemma1_actual_exterior_branch (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      P.discX law l = 0 ∧ P.discX law r = 0 ∧
      (P.xPlusCurve law l).re < 0 ∧ 1 < (P.xPlusCurve law r).re ∧
      (P.xPlusCurve law r).re < P.xEq law ∧
      (∀ y ∈ Ioo l r, P.discX law y < 0) ∧
      (∀ y ∈ Icc l r, 1 ≤ ‖P.xPlusCurve law y‖ →
        unitKernelSelectedRoot hB1 law (P.xPlusCurve law y) = (y : ℂ) ∧
        unitKernelSelectedRoot hB1 law (starRingEnd ℂ (P.xPlusCurve law y)) = (y : ℂ)) := by
  obtain ⟨l, r, hl, hlr, hr, hDl, hDr, hleft, hright, he, _⟩ := lemma1_branch_endpoint_order hB1 law
  obtain ⟨l', r', hl', hlr', hr', hDl', hDr', hneg⟩ := lemma1_unique_negative_discriminant_interval hB1 law
  obtain ⟨a, b, -, hab, -, -, -, hzeros⟩ := lemma1_discriminant_simple_positive_roots hB1 law
  have hp (l₀ r₀ : ℝ) (hl₀ : 0 < l₀) (hr₀ : r₀ < P.yMax law) (hlr₀ : l₀ < r₀)
      (hDl₀ : P.discX law l₀ = 0) (hDr₀ : P.discX law r₀ = 0) : l₀ = a ∧ r₀ = b := by
    rcases (hzeros l₀ ⟨hl₀, hlr₀.trans hr₀⟩).1 hDl₀ with h | h <;>
      rcases (hzeros r₀ ⟨hl₀.trans hlr₀, hr₀⟩).1 hDr₀ with h' | h'
    all_goals first | exact ⟨h, h'⟩ | exfalso; linarith
  obtain ⟨ha, hb⟩ := hp l r hl hr hlr hDl hDr
  obtain ⟨ha', hb'⟩ := hp l' r' hl' hr' hlr' hDl' hDr'
  rw [ha'.trans ha.symm, hb'.trans hb.symm] at hneg
  have hneg' (y : ℝ) (hy : y ∈ Ioo l r) : P.discX law y < 0 :=
    (hneg y ⟨hl.trans hy.1, hy.2.trans hr⟩).2 hy
  have hrr : ‖P.xPlusCurve law r‖ = (P.xPlusCurve law r).re := by
    have him : (P.xPlusCurve law r).im = 0 := by simp [xPlusCurve, hDr]
    have hR : P.xPlusCurve law r = (((P.xPlusCurve law r).re : ℝ) : ℂ) := by
      apply Complex.ext
      · exact (Complex.ofReal_re _).symm
      · exact him.trans (Complex.ofReal_im _).symm
    calc
      _ = ‖(((P.xPlusCurve law r).re : ℝ) : ℂ)‖ := congrArg norm hR
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hright)]
  have hrr1 : 1 < ‖P.xPlusCurve law r‖ := by rwa [hrr]
  have hrrE := hrr.trans_lt he
  refine ⟨l, r, hl, hlr, hr, hDl, hDr, hleft, hright, he, hneg', ?_⟩
  intro y hy hx
  have hr1 := hr.trans_le (yMax_le_one (P := P) law)
  have hupper := lemma1_selected_root_matches_closed_upper_arc hB1 law
    hl hlr hr1 hDl hDr hneg' hleft hrr1 hrrE hy hx
  have hne : P.xPlusCurve law y ≠ 1 := by
    intro hi
    have hRe := congrArg Complex.re hi
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h] at hRe
      simp only [Complex.one_re] at hRe
      linarith
    rcases eq_or_lt_of_le hy.2 with h' | h'
    · rw [h'] at hRe
      simp only [Complex.one_re] at hRe
      linarith
    have hI := (thm2_kernel_upper_arc hB1 law (hl.trans h) (h'.trans hr1) (hneg' y ⟨h, h'⟩)).1
    rw [hi, Complex.one_im] at hI
    exact (lt_irrefl _) hI
  have hBnd : ‖P.xPlusCurve law y‖ < P.xEq law := by
    have hdy : P.discX law y ≤ 0 := by
      rcases eq_or_lt_of_le hy.1 with h | h
      · simp [← h, hDl]
      rcases eq_or_lt_of_le hy.2 with h' | h'
      · simp [h', hDr]
      exact (hneg' y ⟨h, h'⟩).le
    have hy0 := hl.trans_le hy.1
    have hy1 := hy.2.trans hr1.le
    have hm := (lemma1_normSq_strictMono hB1 law).monotoneOn
      ⟨hy0, hy1⟩ ⟨hl.trans hlr, hr1.le⟩ hy.2
    rw [← xPlusCurve_normSq law (P.coeffA_pos_of_mem_Ioc law hy0 hy1) hdy,
      ← xPlusCurve_normSq law (P.coeffA_pos_of_mem_Ioc law (hl.trans hlr) hr1.le) hDr.le,
      ← Complex.sq_norm, ← Complex.sq_norm] at hm
    have hle : ‖P.xPlusCurve law y‖ ≤ ‖P.xPlusCurve law r‖ := by
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm
    exact hle.trans_lt hrrE
  refine ⟨hupper, ?_⟩
  rw [lemma1_annulus_selected_root_conj hB1 law hx hne hBnd, hupper, Complex.conj_ofReal]

open Lean Elab Command in
run_cmd do
  for n in [``lemma1_annulus_selected_root_holomorphic, ``lemma1_selected_root_matches_upper_arc,
      ``lemma1_annulus_selected_root_kernel, ``lemma1_annulus_selected_root_eventually_kernel,
      ``lemma1_selected_root_matches_closed_upper_arc,
      ``lemma1_annulus_selected_root_conj, ``lemma1_actual_exterior_branch] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
