import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionOde

/-! A strict subsolution above the point-to-point distortion curve. -/

noncomputable section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- When the drift points strictly above the distortion barrier, an affine lift of that
barrier is an admissible strict subsolution. The lift is uniform over the full interval. -/
theorem exists_linear_lift_subsolution {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb0 : 0 < b) (hb1 : b < 1)
    (hD1 : p2pLimit P N1 b ≤ D1)
    (hbarrier : p2pLimit P N1 b ^ (1 / b) * p2pLimit P N2 b ^ (1 - 1 / b) <
      xMinus b D1 (p2pLimit P N1 b)) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    ∃ (u : AdmissibleSubsolution b c d1 D1 w) (η : ℝ),
      0 < η ∧ (∀ s, u.u s = dFn b c s + η * s) ∧
      ∀ s ∈ Icc (0 : ℝ) w, deriv u.u s < -(Psi0 b c d1 D1 s (u.u s) / (1 + s)) := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let d1 := p2pLimit P N1 b
  let xm := xMinus b D1 d1
  let d := dFn b c
  let d' : ℝ → ℝ := fun s => -(b * c / ((1 + s) * (1 + s * (1 - c)))) * d s
  let gap : ℝ → ℝ := fun s => -(b * (d s - xm) / (1 + s)) - d' s
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hd1 : 0 < d1 := p2pLimit_pos hP hN1
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hd_deriv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt d (d' s) s := hasDerivAt_dFn hc1 hs
  have hbar := (barrier_ineq_iff (D1 := D1) hP hN1 hN12 hb0 hb1 hD1).mpr hbarrier
  have hgap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) : 0 < gap s := by
    have hden : 0 < 1 + s * (1 - c) := by nlinarith [hs.1]
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hbranch : d' s = -(c / (1 + s * (1 - c)) * (b * d s) / (1 + s)) := by
      dsimp only [d']; field_simp
    have hsbar : d' s < -(Psi0 b c d1 D1 s (d s) / (1 + s)) := hbar s hs
    unfold Psi0 at hsbar
    rw [show dFn b c s = d s from rfl, xPlus_self hb0 hb1 (dFn_pos hc1 hs.1)] at hsbar
    rw [hbranch, neg_lt_neg_iff, div_lt_div_iff_of_pos_right h1s, min_lt_iff] at hsbar
    have hfirst := hsbar.resolve_right (lt_irrefl _)
    dsimp only [gap]
    rw [hbranch, sub_pos, neg_lt_neg_iff, div_lt_div_iff_of_pos_right h1s]
    exact hfirst
  have hgap_cont : ContinuousOn gap (Icc (0 : ℝ) w) := by
    intro s hs
    have h1s : 1 + s ≠ 0 := by linarith [hs.1]
    have hq : ContinuousAt (fun t : ℝ => b * (d t - xm) / (1 + t)) s :=
      (continuousAt_const.mul ((hd_deriv s hs.1).continuousAt.sub continuousAt_const)).div
        (continuousAt_const.add continuousAt_id) h1s
    exact (hq.neg.sub (hasDerivAt_dFn_deriv (b := b) hc1 hs.1).continuousAt).continuousWithinAt
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hw.le) hgap_cont
  let γ := gap t
  have hγ : 0 < γ := hgap t ht
  have hγle (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) : γ ≤ gap s := hmin hs
  let a := γ / (4 * b)
  have ha : 0 < a := by dsimp [a]; positivity
  let R := Mcurve b 1 (1 + a)
  have hR : 1 < R := by
    have h := Mcurve_strictMonoOn_right (d := 1) hb0 hb1 zero_lt_one (le_refl (1 : ℝ))
      (show 1 ≤ 1 + a by linarith) (show 1 < 1 + a by linarith)
    rwa [Mcurve_at_d hb0 hb1 zero_lt_one] at h
  have hR_plus : xPlus b R 1 = 1 + a :=
    xPlus_eq_of_Mcurve hb0 hb1 zero_lt_one (by linarith) rfl
  let η := min (γ / 4) (d1 * (R - 1) / (w + 1))
  have hη : 0 < η := lt_min (by positivity) (by positivity [sub_pos.mpr hR])
  have hη1 : η ≤ γ / 4 := min_le_left _ _
  have hη2 : η * (w + 1) ≤ d1 * (R - 1) := (le_div_iff₀ (by positivity : 0 < w + 1)).mp
    (min_le_right _ _)
  let u : ℝ → ℝ := fun s => d s + η * s
  have hu0 : u 0 = 1 := by simp [u, d, dFn_zero]
  have hu_deriv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt u (d' s + η) s := by
    have hlinear : HasDerivAt (fun t : ℝ => η * t) η s := by
      simpa using (hasDerivAt_id s).const_mul η
    exact (hd_deriv s hs).add hlinear
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) w) := fun s hs =>
    (hu_deriv s hs.1).continuousAt.continuousWithinAt
  have hu_gt (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) w) : d s < u s := by
    dsimp only [u]; linarith [mul_pos hη hs.1]
  have hstrict (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) :
      d' s + η < -(Psi0 b c d1 D1 s (u s) / (1 + s)) := by
    have hds : 0 < d s := dFn_pos hc1 hs.1
    have hdle : d s ≤ 1 := dFn_le_one hb0 hc0 hc1 hs.1
    have hd_ge : d1 ≤ d s := (dFn_gt_d1 hP hN1 hb0 hs.1).le
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hu_ge : d s ≤ u s := by dsimp only [u]; linarith [mul_nonneg hη.le hs.1]
    have hu_le : u s ≤ d s * R := by
      have h := calc
        η * s ≤ η * (w + 1) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hη.le
        _ ≤ d1 * (R - 1) := hη2
        _ ≤ d s * (R - 1) := mul_le_mul_of_nonneg_right hd_ge (sub_nonneg.mpr hR.le)
      dsimp only [u]; linarith
    have hxp : xPlus b (u s) (d s) ≤ d s + a := by
      calc
        xPlus b (u s) (d s) ≤ xPlus b (d s * R) (d s) :=
          (xPlus_strictMono_M hb0 hb1 hds).monotoneOn hu_ge (hu_ge.trans hu_le) hu_le
        _ = d s * (1 + a) := by
          conv_lhs => arg 3; rw [← mul_one (d s)]
          rw [xPlus_homog hb0 hb1 zero_lt_one hR.le hds, hR_plus]
        _ ≤ d s + a := by nlinarith [mul_le_mul_of_nonneg_right hdle ha.le]
    have hs_min := mul_le_mul_of_nonneg_right (hγle s hs) h1s.le
    have hs_gap : gap s * (1 + s) = -(b * (d s - xm)) - d' s * (1 + s) := by
      dsimp only [gap]; field_simp
    rw [hs_gap] at hs_min
    have hba : b * a = γ / 4 := by dsimp only [a]; field_simp
    have hηs := mul_le_mul_of_nonneg_right hη1 h1s.le
    have hxp_sq := mul_le_mul_of_nonneg_left hxp hb0.le
    have hpart : (d' s + η) * (1 + s) < -(b * (xPlus b (u s) (d s) - xm)) := by
      nlinarith [mul_pos hγ (show 0 < 1 + s by linarith [hs.1]), mul_nonneg hγ.le hs.1]
    have hdpart := (lt_div_iff₀ h1s).mpr hpart
    rw [neg_div] at hdpart
    exact hdpart.trans_le (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) h1s.le))
  have hu_le_one (s : ℝ) (hs : s ∈ Icc (0 : ℝ) w) : u s ≤ 1 := by
    have hmono : AntitoneOn u (Icc (0 : ℝ) w) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hu_cont ?_ ?_
      · intro r hr
        rw [interior_Icc] at hr
        exact (hu_deriv r hr.1.le).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hr' : r ∈ Icc (0 : ℝ) w := ⟨hr.1.le, hr.2.le⟩
        rw [(hu_deriv r hr.1.le).deriv]
        have hd_ge : d1 ≤ d r := (dFn_gt_d1 hP hN1 hb0 hr.1.le).le
        have hxp_ge := (xPlus_spec hb0 hb1 (dFn_pos hc1 hr.1.le) (hu_gt r ⟨hr.1,hr.2.le⟩).le).1
        have hxm_le : xm ≤ d1 := (xMinus_spec hb0 hb1 hd1 hD1).2.1
        have hden : 0 < 1 + r * (1 - c) := by nlinarith [hr.1]
        have hψ : 0 ≤ Psi0 b c d1 D1 r (u r) := by
          exact le_min (mul_nonneg hb0.le (sub_nonneg.mpr (hxm_le.trans (hd_ge.trans hxp_ge))))
            (mul_nonneg (div_nonneg hc0.le hden.le)
              (mul_nonneg hb0.le ((dFn_pos hc1 hr.1.le).le.trans hxp_ge)))
        exact (hstrict r hr').le.trans (neg_nonpos.mpr (div_nonneg hψ (by linarith [hr.1])))
    simpa only [hu0] using hmono ⟨le_rfl, hw.le⟩ hs hs.1
  have hderiv_cont : ContinuousOn (deriv u) (Icc (0 : ℝ) w) := by
    have hform : ContinuousOn (fun s => d' s + η) (Icc (0 : ℝ) w) := by
      intro s hs
      exact ((hasDerivAt_dFn_deriv (b := b) hc1 hs.1).continuousAt.add
        continuousAt_const).continuousWithinAt
    exact hform.congr (fun s hs => (hu_deriv s hs.1).deriv)
  let sub : AdmissibleSubsolution b c d1 D1 w :=
    { u := u
      u_cont := hu_cont
      u_zero := hu0
      u_gt_d := hu_gt
      u_le_one := hu_le_one
      sep_linear := ⟨η, hη, fun s _ => by dsimp only [u, d]; linarith⟩
      knots := ∅
      u_diff := fun s hs _ => (hu_deriv s hs.1.le).differentiableAt
      u_subsol := fun s hs _ => by rw [(hu_deriv s hs.1.le).deriv]; exact (hstrict s ⟨hs.1.le,hs.2.le⟩).le
      u_ftc := by
        intro r s hr hrs hs
        have hsub : Icc r s ⊆ Icc (0 : ℝ) w := Icc_subset_Icc hr hs
        have hc' := hderiv_cont.mono hsub
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := u) (f' := deriv u)
          (fun t ht => by
            rw [uIcc_of_le hrs] at ht
            exact hasDerivAt_deriv_iff.mpr (hu_deriv t (hsub ht).1).differentiableAt)
          (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hrs]))
        rw [intervalIntegral.integral_of_le hrs] at hFTC
        exact hFTC.symm
      u_deriv_int := hderiv_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self }
  refine ⟨sub, η, hη, fun _ => rfl, fun s hs => ?_⟩
  change deriv u s < _
  rw [(hu_deriv s hs.1).deriv]
  exact hstrict s hs

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
