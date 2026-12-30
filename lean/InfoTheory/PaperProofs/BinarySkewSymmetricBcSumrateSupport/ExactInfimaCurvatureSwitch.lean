import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaAttainment
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaReceiverIntervals

/-! # A curvature switch for the exact one-letter envelope -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

/-- A convex interval branch lies below an affine bound certified at its endpoints. -/
theorem convex_le_affine_of_endpoint_bounds (f : ℝ → ℝ) {l u a m : ℝ}
    (hf : ConvexOn ℝ (Set.Icc l u) f) (hl : f l ≤ a + m * l) (hu : f u ≤ a + m * u) :
    ∀ t ∈ Set.Icc l u, f t ≤ a + m * t := by
  intro t ht
  by_cases hlt : l = t
  · simpa only [← hlt] using hl
  by_cases htu : t = u
  · simpa only [htu] using hu
  have htl : l < t := lt_of_le_of_ne ht.1 hlt
  have hut : t < u := lt_of_le_of_ne ht.2 htu
  have hlu : l < u := htl.trans hut
  have hSec := hf.secant_mono_aux1 (x := l) (y := t) (z := u)
    ⟨le_rfl, hlu.le⟩ ⟨hlu.le, le_rfl⟩ htl hut
  have hL := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2)
  have hU := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.1)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlu)
  calc
    (u - l) * f t ≤ (u - t) * f l + (t - l) * f u := hSec
    _ ≤ (u - t) * (a + m * l) + (t - l) * (a + m * u) := add_le_add hL hU
    _ = (u - l) * (a + m * t) := by ring

/-- A function that switches from convex to concave lies below the ray from
zero tangent to its concave branch. This covers both exact inner and mirror
envelopes. -/
theorem upper_ray_of_one_curvature_switch (f : ℝ → ℝ) {k r s : ℝ}
    (hkr : k ≤ r) (hConvex : ConvexOn ℝ (Set.Icc 0 k) f)
    (hConcave : ConcaveOn ℝ (Set.Icc k r) f) (hZero : f 0 = 0)
    (hContact : f r = s * r) (hDeriv : HasDerivAt f s r) :
    ∀ t ∈ Set.Icc (0 : ℝ) r, f t ≤ s * t := by
  have hTail (t : ℝ) (ht : t ∈ Set.Icc k r) : f t ≤ s * t := by
    have h := concave_le_tangent_of_hasDerivAt hConcave ⟨hkr, le_rfl⟩ ht hDeriv
    nlinarith only [h, hContact]
  have hBefore (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) k) : f t ≤ s * t := by
    have h := convex_le_affine_of_endpoint_bounds f hConvex (a := 0) (m := s)
      (by simp [hZero]) (by simpa only [zero_add] using hTail k ⟨le_rfl, hkr⟩) t ht
    simpa only [zero_add] using h
  intro t ht
  rcases le_total t k with h | h
  · exact hBefore t ⟨ht.1, h⟩
  · exact hTail t ⟨h, ht.2⟩

/-- The common tangent bounds both outer branches when the first changes
from concave to convex and the second remains concave. The joining value
controls the other endpoint of the convex interval. -/
theorem outer_line_of_one_curvature_switch (L R : ℝ → ℝ) {k r xL xR m : ℝ}
    (hk : 0 ≤ k) (hr : r ≤ 1)
    (hxL : xL ∈ Set.Icc 0 k) (hxR : xR ∈ Set.Icc r 1)
    (hBefore : ConcaveOn ℝ (Set.Icc 0 k) L) (hBetween : ConvexOn ℝ (Set.Icc k r) L)
    (hAfter : ConcaveOn ℝ (Set.Icc r 1) R)
    (hL : HasDerivAt L m xL) (hR : HasDerivAt R m xR)
    (hJoin : L r = R r) (hSecant : R xR = L xL + m * (xR - xL)) :
    let line := fun t => L xL + m * (t - xL)
    (∀ t ∈ Set.Icc 0 r, L t ≤ line t) ∧ (∀ t ∈ Set.Icc r 1, R t ≤ line t) := by
  intro line
  have hBeforeLine (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) k) : L t ≤ line t :=
    concave_le_tangent_of_hasDerivAt hBefore hxL ht hL
  have hAfterLine (t : ℝ) (ht : t ∈ Set.Icc r 1) : R t ≤ line t := by
    have h := concave_le_tangent_of_hasDerivAt hAfter hxR ht hR
    dsimp [line]
    nlinarith only [h, hSecant]
  refine ⟨?_, hAfterLine⟩
  intro t ht
  by_cases htk : t ≤ k
  · exact hBeforeLine t ⟨ht.1, htk⟩
  · have hLeft := hBeforeLine k ⟨hk, le_rfl⟩
    have hRight : L r ≤ line r := hJoin.le.trans (hAfterLine r ⟨le_rfl, hr⟩)
    have hAffine (z : ℝ) : line z = (L xL - m * xL) + m * z := by dsimp [line]; ring
    rw [hAffine] at hLeft hRight ⊢
    exact convex_le_affine_of_endpoint_bounds L hBetween hLeft hRight t ⟨(le_of_not_ge htk), ht.2⟩

/-- The curvature of the difference between the auxiliary and left curves
has a linear numerator. The quadratic terms cancel exactly. -/
noncomputable def receiverGapCurvatureNumerator (g₀ g₁ t : ℝ) : ℝ :=
  g₀ * (1 - g₀) + (g₁ - g₀) * (1 - 2 * g₁) * t

private theorem receiverGapMass_interior {g₀ g₁ t : ℝ} (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) * g₀ + t * g₁ ∈ Set.Ioo (0 : ℝ) 1 :=
  convex_Ioo 0 1 h₀ h₁ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)

theorem auxiliaryReceiverGap_deriv_hasDerivAt (g₀ g₁ t : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let q := (1 - t) * g₀ + t * g₁
    HasDerivAt (deriv (fun x => auxiliaryInfo g₀ g₁ x - leftReceiverInfo x))
      (receiverGapCurvatureNumerator g₀ g₁ t / (Real.log 2 * q * (1 - q) * t * (2 - t))) t := by
  have hQt := receiverGapMass_interior h₀ h₁ ht
  have hG := auxiliaryInfo_deriv_hasDerivAt g₀ g₁ t hQt
  have hY := leftReceiverInfo_deriv_hasDerivAt t ht
  refine ((hG.sub hY).congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [receiverGapCurvatureNumerator]
    generalize hqShape : (1 - t) * g₀ + t * g₁ = q at hQt ⊢
    have hLog := (Real.log_pos one_lt_two).ne'
    have ht2 : 2 - t ≠ 0 := by linarith [ht.2]
    have htHalf : t / 2 ≠ 0 := (div_pos ht.1 (by norm_num)).ne'
    have htRest : 1 - t / 2 ≠ 0 := by linarith [ht.2]
    field_simp [hLog, ht.1.ne', ht2, htHalf, htRest, hQt.1.ne', (sub_pos.mpr hQt.2).ne']
    rw [← hqShape]
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hGx := (auxiliaryInfo_hasDerivAt g₀ g₁ x (receiverGapMass_interior h₀ h₁ hx)).differentiableAt.hasDerivAt
    have hYx := (leftReceiverInfo_hasDerivAt x hx).differentiableAt.hasDerivAt
    exact (hGx.sub hYx).deriv

/-- An affine term has no effect on the curvature of a scaled receiver gap. -/
theorem scalar_receiverGap_concave_of_numerator (g₀ g₁ a s l u : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hl : 0 ≤ l) (hu : u ≤ 1)
    (hCurv : ∀ t ∈ Set.Ioo l u, a * receiverGapCurvatureNumerator g₀ g₁ t ≤ 0) :
    ConcaveOn ℝ (Set.Icc l u) (fun t => a * (auxiliaryInfo g₀ g₁ t - leftReceiverInfo t) + s * t) := by
  let d := fun t => auxiliaryInfo g₀ g₁ t - leftReceiverInfo t
  let F' := fun t => a * deriv d t + s
  let F'' := fun t =>
    let q := (1 - t) * g₀ + t * g₁
    a * (receiverGapCurvatureNumerator g₀ g₁ t / (Real.log 2 * q * (1 - q) * t * (2 - t)))
  have hSub : Set.Icc l u ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht => ⟨hl.trans ht.1, ht.2.trans hu⟩
  have hCont : ContinuousOn d (Set.Icc l u) :=
    ((auxiliaryInfo_continuousOn_unit ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩).sub
      leftReceiverInfo_continuousOn_unit).mono hSub
  have hDomain {t : ℝ} (ht : t ∈ Set.Ioo l u) : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hl.trans_lt ht.1, ht.2.trans_le hu⟩
  have hLinear : Continuous fun t : ℝ => s * t := continuous_const.mul continuous_id
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := F') (f'' := F'') (convex_Icc _ _)
    ((continuousOn_const.mul hCont).add hLinear.continuousOn) ?_ ?_ ?_
  · rw [interior_Icc]
    intro t ht
    have hG := auxiliaryInfo_hasDerivAt g₀ g₁ t (receiverGapMass_interior h₀ h₁ (hDomain ht))
    have hY := leftReceiverInfo_hasDerivAt t (hDomain ht)
    have hD := (hG.sub hY).differentiableAt.hasDerivAt
    have hLin : HasDerivAt (fun x : ℝ => s * x) s t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul s
    exact ((hD.const_mul a).add hLin).hasDerivWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (((auxiliaryReceiverGap_deriv_hasDerivAt g₀ g₁ t h₀ h₁ (hDomain ht)).const_mul a).add_const s).hasDerivWithinAt
  · rw [interior_Icc]
    intro t ht
    have htOpen := hDomain ht
    have hQt := receiverGapMass_interior h₀ h₁ htOpen
    have hRest : 0 < 2 - t := by linarith [htOpen.2]
    dsimp only [F'']
    rw [← mul_div_assoc]
    exact div_nonpos_of_nonpos_of_nonneg (hCurv t ht)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.log_pos one_lt_two).le hQt.1.le)
        (sub_nonneg.mpr hQt.2.le)) htOpen.1.le) hRest.le)

/-- Reversing the sign of the curvature test yields convexity. -/
theorem scalar_receiverGap_convex_of_numerator (g₀ g₁ a s l u : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hl : 0 ≤ l) (hu : u ≤ 1)
    (hCurv : ∀ t ∈ Set.Ioo l u, 0 ≤ a * receiverGapCurvatureNumerator g₀ g₁ t) :
    ConvexOn ℝ (Set.Icc l u) (fun t => a * (auxiliaryInfo g₀ g₁ t - leftReceiverInfo t) + s * t) := by
  have hNeg := scalar_receiverGap_concave_of_numerator g₀ g₁ (-a) (-s) l u h₀ h₁ hl hu
    (fun t ht => by rw [neg_mul]; exact neg_nonpos.mpr (hCurv t ht))
  refine hNeg.neg.congr ?_
  intro t _
  change -(-a * (auxiliaryInfo g₀ g₁ t - leftReceiverInfo t) + -s * t) = _
  ring

/-- The inner and outer scalar envelope checks follow from the switch of the
shared receiver gap and its exact stationary tangencies. -/
theorem ChordWitness.exactAuxiliaryChordChecks_of_curvature_switch
    (cw : ChordWitness) (g₀ g₁ k m : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hkL : cw.xL ≤ k) (hkR : k ≤ cw.rL)
    (hBefore : ∀ t ∈ Set.Icc (0 : ℝ) k, 0 ≤ receiverGapCurvatureNumerator g₀ g₁ t)
    (hAfter : ∀ t ∈ Set.Icc k 1, receiverGapCurvatureNumerator g₀ g₁ t ≤ 0) :
    let g := auxiliaryInfo g₀ g₁
    let d := fun t => g t - leftReceiverInfo t
    let L := cw.leftOuterBranch d
    let R := cw.rightOuterBranch d
    HasDerivAt d (d cw.rL / cw.rL) cw.rL → HasDerivAt L m cw.xL → HasDerivAt R m cw.xR →
    R cw.xR = L cw.xL + m * (cw.xR - cw.xL) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, cw.mirrorCurve g t ≤ (cw.mirrorCurve g cw.bR / cw.bR) * t) →
    ExactAuxiliaryChordChecks cw g := by
  intro g d L R hD hDL hDR hSec hMirror
  have hxLr : cw.xL < cw.rL := cw.hxL_lt.trans cw.hrL_gt
  have hr : 0 < cw.rL := cw.hxL0.trans hxLr
  have hr1 : cw.rL < 1 := cw.hrL_lt.trans cw.hxR_lt
  have hk : 0 ≤ k := cw.hxL0.le.trans hkL
  have hk1 : k ≤ 1 := hkR.trans hr1.le
  have hLeftConvex : ConvexOn ℝ (Set.Icc (0 : ℝ) k) d := by
    simpa only [one_mul, zero_mul, add_zero] using
      scalar_receiverGap_convex_of_numerator g₀ g₁ 1 0 0 k h₀ h₁ le_rfl hk1
        (fun t ht => by simpa only [one_mul] using hBefore t ⟨ht.1.le, ht.2.le⟩)
  have hRightConcave : ConcaveOn ℝ (Set.Icc k 1) d := by
    simpa only [one_mul, zero_mul, add_zero] using
      scalar_receiverGap_concave_of_numerator g₀ g₁ 1 0 k 1 h₀ h₁ hk le_rfl
        (fun t ht => by simpa only [one_mul] using hAfter t ⟨ht.1.le, ht.2.le⟩)
  have hRightShort : ConcaveOn ℝ (Set.Icc k cw.rL) d :=
    hRightConcave.subset (fun _ ht => ⟨ht.1, ht.2.trans hr1.le⟩) (convex_Icc _ _)
  have hZero : d 0 = 0 := by simp [d, g, auxiliaryInfo, leftReceiverInfo, binaryEntropy, negPLogP, log2]
  have hInner := upper_ray_of_one_curvature_switch d hkR hLeftConvex hRightShort hZero
    (div_mul_cancel₀ (d cw.rL) hr.ne').symm hD
  obtain ⟨hInnerConc, hInnerMajor⟩ := inner_majorant_of_tangent_and_intervals d hr hr1 hkR
    (fun t ht => hInner t ⟨ht.1, ht.2.trans hkR⟩) hRightConcave hD
  have hNeg : -((1 - cw.lam) / 2) ≤ 0 := by linarith [cw.hlam1]
  have hPos : 0 ≤ (1 + cw.lam) / 2 := by linarith [cw.hlam0]
  have hLC : ConcaveOn ℝ (Set.Icc (0 : ℝ) k) L :=
    scalar_receiverGap_concave_of_numerator g₀ g₁ (-((1 - cw.lam) / 2)) (d cw.rL / cw.rL)
      0 k h₀ h₁ le_rfl hk1 (fun t ht =>
        mul_nonpos_of_nonpos_of_nonneg hNeg (hBefore t ⟨ht.1.le, ht.2.le⟩))
  have hLV : ConvexOn ℝ (Set.Icc k cw.rL) L :=
    scalar_receiverGap_convex_of_numerator g₀ g₁ (-((1 - cw.lam) / 2)) (d cw.rL / cw.rL)
      k cw.rL h₀ h₁ hk hr1.le (fun t ht =>
        mul_nonneg_of_nonpos_of_nonpos hNeg (hAfter t ⟨ht.1.le, ht.2.le.trans hr1.le⟩))
  have hRC : ConcaveOn ℝ (Set.Icc cw.rL 1) R := by
    change ConcaveOn ℝ (Set.Icc cw.rL 1) (fun t => ((1 + cw.lam) / 2) * (auxiliaryInfo g₀ g₁ t - leftReceiverInfo t))
    simpa only [zero_mul, add_zero] using
      scalar_receiverGap_concave_of_numerator g₀ g₁ ((1 + cw.lam) / 2) 0 cw.rL 1 h₀ h₁ hr.le le_rfl
        (fun t ht => mul_nonpos_of_nonneg_of_nonpos hPos (hAfter t ⟨hkR.trans ht.1.le, ht.2.le⟩))
  have hJoin : L cw.rL = R cw.rL := by
    dsimp only [L, R, ChordWitness.leftOuterBranch, ChordWitness.rightOuterBranch]
    rw [div_mul_cancel₀ _ hr.ne']
    ring
  obtain ⟨hLeft, hRight⟩ := outer_line_of_one_curvature_switch L R hk hr1.le
    ⟨cw.hxL0.le, hkL⟩ ⟨cw.hrL_lt.le, cw.hxR_lt.le⟩ hLC hLV hRC hDL hDR hJoin hSec
  have hL (t : ℝ) (ht : t ≤ cw.rL) : cw.edgeCurve d t = L t := by
    simp only [ChordWitness.edgeCurve, L, ChordWitness.leftOuterBranch, piecewiseMajorant, ite_eq_left ht]
  have hR (t : ℝ) (ht : cw.rL < t) : cw.edgeCurve d t = R t := by
    simp only [ChordWitness.edgeCurve, R, ChordWitness.rightOuterBranch, piecewiseMajorant,
      ite_eq_right (not_le.mpr ht), div_mul_cancel₀ _ hr.ne', sub_self, add_zero]
    ring
  let a := L cw.xL - m * cw.xL
  have hAffine (t : ℝ) : L cw.xL + m * (t - cw.xL) = a + m * t := by dsimp only [a]; ring
  refine ⟨hInnerConc, hInnerMajor, ⟨a, m, ?_, ?_, ?_⟩, hMirror⟩
  · intro t ht
    rw [← hAffine]
    by_cases htr : t ≤ cw.rL
    · rw [hL t htr]
      exact hLeft t ⟨ht.1, htr⟩
    · have hrt : cw.rL < t := lt_of_not_ge htr
      rw [hR t hrt]
      exact hRight t ⟨hrt.le, ht.2⟩
  · rw [hL cw.xL hxLr.le, ← hAffine, sub_self, mul_zero, add_zero]
  · rw [hR cw.xR cw.hrL_lt, ← hAffine]
    exact hSec

/-- A single sign switch lies between `6/25` and `1/2` throughout the coarse
row ranges shared by all three exact roots. -/
theorem receiverGapCurvature_sign_switch {g₀ g₁ : ℝ}
    (h₀ : g₀ ∈ Set.Icc (17 / 100 : ℝ) (1 / 5)) (h₁ : g₁ ∈ Set.Icc (79 / 100 : ℝ) (41 / 50)) :
    ∃ k ∈ Set.Icc (6 / 25 : ℝ) (1 / 2),
      (∀ t ≤ k, 0 ≤ receiverGapCurvatureNumerator g₀ g₁ t) ∧
      (∀ t ≥ k, receiverGapCurvatureNumerator g₀ g₁ t ≤ 0) := by
  let d := g₁ - g₀
  let b := 2 * g₁ - 1
  have hd₀ : (59 / 100 : ℝ) ≤ d := by dsimp only [d]; linarith [h₀.2, h₁.1]
  have hd₁ : d ≤ 65 / 100 := by dsimp only [d]; linarith [h₀.1, h₁.2]
  have hb₀ : (58 / 100 : ℝ) ≤ b := by dsimp only [b]; linarith [h₁.1]
  have hb₁ : b ≤ 64 / 100 := by dsimp only [b]; linarith [h₁.2]
  have hd : 0 ≤ d := by linarith
  have hb : 0 ≤ b := by linarith
  have hs₀ : (59 / 100 : ℝ) * (58 / 100) ≤ d * b := mul_le_mul hd₀ hb₀ (by norm_num) hd
  have hs₁ : d * b ≤ (65 / 100 : ℝ) * (64 / 100) := mul_le_mul hd₁ hb₁ hb (by norm_num)
  have hs : 0 < d * b := by linarith only [hs₀]
  have hA₀ : (17 / 100 : ℝ) * (4 / 5) ≤ g₀ * (1 - g₀) :=
    mul_le_mul h₀.1 (by linarith [h₀.2]) (by norm_num) (by linarith [h₀.1])
  have hA₁ : g₀ * (1 - g₀) ≤ (1 / 5 : ℝ) * (83 / 100) :=
    mul_le_mul h₀.2 (by linarith [h₀.1]) (by linarith [h₀.2]) (by norm_num)
  let k := g₀ * (1 - g₀) / (d * b)
  have hk₀ : 6 / 25 ≤ k := (le_div_iff₀ hs).mpr (by nlinarith only [hs₁, hA₀])
  have hk₁ : k ≤ 1 / 2 := (div_le_iff₀ hs).mpr (by nlinarith only [hs₀, hA₁])
  have hK : k * (d * b) = g₀ * (1 - g₀) := div_mul_cancel₀ _ hs.ne'
  have hFactor (t : ℝ) : receiverGapCurvatureNumerator g₀ g₁ t = (d * b) * (k - t) := by
    dsimp only [receiverGapCurvatureNumerator]
    have h : (g₁ - g₀) * (1 - 2 * g₁) = -(d * b) := by dsimp only [d, b]; ring
    rw [h, ← hK]
    ring
  refine ⟨k, ⟨hk₀, hk₁⟩, ?_, ?_⟩
  · intro t ht
    rw [hFactor]
    exact mul_nonneg hs.le (sub_nonneg.mpr ht)
  · intro t ht
    rw [hFactor]
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr ht)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.convex_le_affine_of_endpoint_bounds,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.upper_ray_of_one_curvature_switch,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.outer_line_of_one_curvature_switch,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryReceiverGap_deriv_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalar_receiverGap_concave_of_numerator,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalar_receiverGap_convex_of_numerator,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.exactAuxiliaryChordChecks_of_curvature_switch,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.receiverGapCurvature_sign_switch] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
