import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaCurvatureSwitch

/-! # Curvature of the exact mirror envelope -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private noncomputable def mirrorMass (g₀ g₁ t : ℝ) : ℝ := (1 - t) * g₀ + t * g₁

private noncomputable def mirrorVariance (g₀ g₁ t : ℝ) : ℝ :=
  mirrorMass g₀ g₁ t * (1 - mirrorMass g₀ g₁ t)

noncomputable def mirrorCurvatureNumerator (lam g₀ g₁ t : ℝ) : ℝ :=
  (1 + lam) * mirrorVariance g₀ g₁ (1 - t) - (1 - lam) * mirrorVariance g₀ g₁ t

private theorem mirrorMass_open {g₀ g₁ t : ℝ} (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mirrorMass g₀ g₁ t ∈ Set.Ioo (0 : ℝ) 1 :=
  convex_Ioo 0 1 h₀ h₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)

private theorem flip_unit_closed {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private theorem mirrorVariance_pos {g₀ g₁ t : ℝ} (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < mirrorVariance g₀ g₁ t := by
  have h := mirrorMass_open h₀ h₁ ht
  exact mul_pos h.1 (sub_pos.mpr h.2)

/-- The curvature of the middle branch has the sign of a quadratic numerator. -/
theorem ChordWitness.mirrorCurve_deriv_hasDerivAt (cw : ChordWitness) (g₀ g₁ t : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (cw.mirrorCurve (auxiliaryInfo g₀ g₁)))
      ((g₁ - g₀) ^ 2 * mirrorCurvatureNumerator cw.lam g₀ g₁ t /
        (2 * Real.log 2 * mirrorVariance g₀ g₁ t * mirrorVariance g₀ g₁ (1 - t))) t := by
  let g := auxiliaryInfo g₀ g₁
  have htClosed : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hQ := mirrorMass_open h₀ h₁ htClosed
  have hQF := mirrorMass_open h₀ h₁ (flip_unit_closed htClosed)
  have hG := auxiliaryInfo_deriv_hasDerivAt g₀ g₁ t hQ
  have hGF := auxiliaryInfo_deriv_hasDerivAt g₀ g₁ (1 - t) hQF
  have hFlip (x : ℝ) : HasDerivAt (fun z : ℝ => 1 - z) (-1) x := (hasDerivAt_id x).const_sub 1
  have hSecond := (((hGF.comp_of_eq t (hFlip t) rfl).const_mul (-((1 - cw.lam) / 2))).sub
    (hG.const_mul ((1 + cw.lam) / 2)))
  refine (hSecond.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [mirrorCurvatureNumerator, mirrorVariance, mirrorMass]
    dsimp only [mirrorMass] at hQ hQF
    generalize (1 - t) * g₀ + t * g₁ = q at hQ ⊢
    generalize (1 - (1 - t)) * g₀ + (1 - t) * g₁ = qF at hQF ⊢
    field_simp [(Real.log_pos one_lt_two).ne', hQ.1.ne', hQF.1.ne',
      (sub_pos.mpr hQ.2).ne', (sub_pos.mpr hQF.2).ne']
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hxClosed : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hG' := (auxiliaryInfo_hasDerivAt g₀ g₁ x (mirrorMass_open h₀ h₁ hxClosed)).differentiableAt.hasDerivAt
    have hGF' := (auxiliaryInfo_hasDerivAt g₀ g₁ (1 - x)
      (mirrorMass_open h₀ h₁ (flip_unit_closed hxClosed))).differentiableAt.hasDerivAt
    have hFirst := (((hGF'.comp_of_eq x (hFlip x) rfl).const_mul ((1 - cw.lam) / 2)).sub
      (hG'.const_mul ((1 + cw.lam) / 2)))
    change deriv (cw.mirrorCurve g) x =
      -((1 - cw.lam) / 2) * deriv g (1 - x) - ((1 + cw.lam) / 2) * deriv g x
    calc
      _ = ((1 - cw.lam) / 2) * (deriv g (1 - x) * (-1)) - ((1 + cw.lam) / 2) * deriv g x := hFirst.deriv
      _ = _ := by ring

private theorem mirrorCurve_continuousOn_unit (cw : ChordWitness) {g₀ g₁ : ℝ}
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (cw.mirrorCurve (auxiliaryInfo g₀ g₁)) (Set.Icc 0 1) := by
  have hG := auxiliaryInfo_continuousOn_unit ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩
  have hF : Continuous fun t : ℝ => 1 - t := continuous_const.sub continuous_id
  have hFlip : Set.MapsTo (fun t : ℝ => 1 - t) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun _ ht => flip_unit_closed ht
  exact (continuousOn_const.mul (hG.comp hF.continuousOn hFlip)).sub (continuousOn_const.mul hG)

private theorem mirrorCurve_differentiableAt (cw : ChordWitness) {g₀ g₁ t : ℝ}
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (cw.mirrorCurve (auxiliaryInfo g₀ g₁)) t := by
  have htClosed : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hG := (auxiliaryInfo_hasDerivAt g₀ g₁ t (mirrorMass_open h₀ h₁ htClosed)).differentiableAt
  have hGF := (auxiliaryInfo_hasDerivAt g₀ g₁ (1 - t)
    (mirrorMass_open h₀ h₁ (flip_unit_closed htClosed))).differentiableAt
  have hFlip : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := (hasDerivAt_id t).const_sub 1
  exact (((hGF.hasDerivAt.comp_of_eq t hFlip rfl).const_mul ((1 - cw.lam) / 2)).sub
    (hG.hasDerivAt.const_mul ((1 + cw.lam) / 2))).differentiableAt

private theorem mirrorCurvatureDenominator_pos {g₀ g₁ t : ℝ}
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 2 * Real.log 2 * mirrorVariance g₀ g₁ t * mirrorVariance g₀ g₁ (1 - t) :=
  mul_pos (mul_pos (mul_pos (by norm_num) (Real.log_pos one_lt_two)) (mirrorVariance_pos h₀ h₁ ht))
    (mirrorVariance_pos h₀ h₁ (flip_unit_closed ht))

private theorem mirrorCurve_convex (cw : ChordWitness) {g₀ g₁ l u : ℝ}
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hl : 0 ≤ l) (hu : u ≤ 1)
    (hSign : ∀ t ∈ Set.Ioo l u, 0 ≤ mirrorCurvatureNumerator cw.lam g₀ g₁ t) :
    ConvexOn ℝ (Set.Icc l u) (cw.mirrorCurve (auxiliaryInfo g₀ g₁)) := by
  have hSub : Set.Icc l u ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht => ⟨hl.trans ht.1, ht.2.trans hu⟩
  have hDomain {t : ℝ} (ht : t ∈ Set.Ioo l u) : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hl.trans_lt ht.1, ht.2.trans_le hu⟩
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
    ((mirrorCurve_continuousOn_unit cw h₀ h₁).mono hSub) ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun _ ht => (mirrorCurve_differentiableAt cw h₀ h₁ (hDomain ht)).differentiableWithinAt
  · rw [interior_Icc]
    exact fun _ ht => (cw.mirrorCurve_deriv_hasDerivAt _ _ _ h₀ h₁ (hDomain ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have h := cw.mirrorCurve_deriv_hasDerivAt g₀ g₁ t h₀ h₁ (hDomain ht)
    change 0 ≤ deriv (deriv (cw.mirrorCurve (auxiliaryInfo g₀ g₁))) t
    rw [h.deriv]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hSign t ht))
      (mirrorCurvatureDenominator_pos h₀ h₁ (hSub ⟨ht.1.le, ht.2.le⟩)).le

private theorem mirrorCurve_concave (cw : ChordWitness) {g₀ g₁ l u : ℝ}
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hl : 0 ≤ l) (hu : u ≤ 1)
    (hSign : ∀ t ∈ Set.Ioo l u, mirrorCurvatureNumerator cw.lam g₀ g₁ t ≤ 0) :
    ConcaveOn ℝ (Set.Icc l u) (cw.mirrorCurve (auxiliaryInfo g₀ g₁)) := by
  have hSub : Set.Icc l u ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht => ⟨hl.trans ht.1, ht.2.trans hu⟩
  have hDomain {t : ℝ} (ht : t ∈ Set.Ioo l u) : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hl.trans_lt ht.1, ht.2.trans_le hu⟩
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    ((mirrorCurve_continuousOn_unit cw h₀ h₁).mono hSub) ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun _ ht => (mirrorCurve_differentiableAt cw h₀ h₁ (hDomain ht)).differentiableWithinAt
  · rw [interior_Icc]
    exact fun _ ht => (cw.mirrorCurve_deriv_hasDerivAt _ _ _ h₀ h₁ (hDomain ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have h := cw.mirrorCurve_deriv_hasDerivAt g₀ g₁ t h₀ h₁ (hDomain ht)
    change deriv (deriv (cw.mirrorCurve (auxiliaryInfo g₀ g₁))) t ≤ 0
    rw [h.deriv]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hSign t ht))
      (mirrorCurvatureDenominator_pos h₀ h₁ (hSub ⟨ht.1.le, ht.2.le⟩)).le

/-- The mirror curvature decreases on the unit interval under the parameter
inequality verified by both exact two-auxiliary root boxes. -/
theorem mirrorCurvatureNumerator_antitone (lam g₀ g₁ : ℝ) (hLam : 0 ≤ lam) (hRows : g₀ ≤ g₁)
    (hGap : lam * (g₁ - g₀) ≤ 1 - g₀ - g₁) :
    AntitoneOn (mirrorCurvatureNumerator lam g₀ g₁) (Set.Icc (0 : ℝ) 1) := by
  intro t ht u hu htu
  let d := g₁ - g₀
  have hd : 0 ≤ d := sub_nonneg.mpr hRows
  have hCoef : 0 ≤ 2 * d * ((1 - g₀ - g₁) - lam * d) + 2 * lam * d ^ 2 * (t + u) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) (sub_nonneg.mpr hGap))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLam) (sq_nonneg d)) (add_nonneg ht.1 hu.1))
  have hFactor : mirrorCurvatureNumerator lam g₀ g₁ t - mirrorCurvatureNumerator lam g₀ g₁ u =
      (u - t) * (2 * d * ((1 - g₀ - g₁) - lam * d) + 2 * lam * d ^ 2 * (t + u)) := by
    unfold mirrorCurvatureNumerator mirrorVariance mirrorMass d
    ring
  apply sub_nonneg.mp
  rw [hFactor]
  exact mul_nonneg (sub_nonneg.mpr htu) hCoef

/-- The stationary mirror ray is a global support once the curvature changes
sign before its contact. Only the two endpoint signs and a row inequality
need to be checked on the root box. -/
theorem ChordWitness.mirrorRay_of_curvature_switch (cw : ChordWitness) (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (hRows : g₀ ≤ g₁)
    (hGap : cw.lam * (g₁ - g₀) ≤ 1 - g₀ - g₁)
    (hStart : 0 ≤ mirrorCurvatureNumerator cw.lam g₀ g₁ 0)
    (hContactSign : mirrorCurvatureNumerator cw.lam g₀ g₁ cw.bR ≤ 0) :
    let B := cw.mirrorCurve (auxiliaryInfo g₀ g₁)
    HasDerivAt B (B cw.bR / cw.bR) cw.bR → ∀ t ∈ Set.Icc (0 : ℝ) 1, B t ≤ (B cw.bR / cw.bR) * t := by
  intro B hDeriv
  let N := mirrorCurvatureNumerator cw.lam g₀ g₁
  have hCont : Continuous N := by
    unfold N mirrorCurvatureNumerator mirrorVariance mirrorMass
    fun_prop
  have hb : 0 < cw.bR := by linarith [cw.hbR_gt]
  have hRoot : (0 : ℝ) ∈ N '' Set.Icc (0 : ℝ) cw.bR :=
    intermediate_value_Icc' hb.le hCont.continuousOn ⟨hContactSign, hStart⟩
  obtain ⟨k, hk, hkZero⟩ := hRoot
  have hk1 : k ≤ 1 := hk.2.trans cw.hbR_lt.le
  have hAnti := mirrorCurvatureNumerator_antitone cw.lam g₀ g₁ cw.hlam0 hRows hGap
  have hBefore := mirrorCurve_convex cw h₀ h₁ le_rfl hk1 (fun t ht => by
    have h := hAnti ⟨ht.1.le, ht.2.le.trans hk1⟩ ⟨hk.1, hk1⟩ ht.2.le
    exact hkZero.ge.trans h)
  have hAfter := mirrorCurve_concave cw h₀ h₁ hk.1 le_rfl (fun t ht => by
    have h := hAnti ⟨hk.1, hk1⟩ ⟨hk.1.trans ht.1.le, ht.2.le⟩ ht.1.le
    exact h.trans hkZero.le)
  have hSub : Set.Icc k cw.bR ⊆ Set.Icc k 1 := fun _ ht => ⟨ht.1, ht.2.trans cw.hbR_lt.le⟩
  have hTail := hAfter.subset hSub (convex_Icc k cw.bR)
  have hZero : B 0 = 0 := by simp [B, ChordWitness.mirrorCurve, auxiliaryInfo]
  have hAtContact := (div_mul_cancel₀ (B cw.bR) hb.ne').symm
  have hRay := upper_ray_of_one_curvature_switch B hk.2 hBefore hTail hZero hAtContact hDeriv
  intro t ht
  by_cases htb : t ≤ cw.bR
  · exact hRay t ⟨ht.1, htb⟩
  · have h := concave_le_tangent_of_hasDerivAt hAfter ⟨hk.2, cw.hbR_lt.le⟩
      ⟨hk.2.trans (le_of_not_ge htb), ht.2⟩ hDeriv
    nlinarith only [h, hAtContact]

/-- The coarse row sum, separation, and tilt give the mirror sign switch
before either reported two-auxiliary contact. -/
theorem ChordWitness.mirrorRay_of_coarse_parameters (cw : ChordWitness) (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hRows : (3 / 5 : ℝ) ≤ g₁ - g₀) (hSum : g₀ + g₁ ≤ 97 / 100)
    (hLam : cw.lam ≤ 1 / 5000) (hContact : 3 / 4 ≤ cw.bR) :
    let B := cw.mirrorCurve (auxiliaryInfo g₀ g₁)
    HasDerivAt B (B cw.bR / cw.bR) cw.bR → ∀ t ∈ Set.Icc (0 : ℝ) 1, B t ≤ (B cw.bR / cw.bR) * t := by
  intro B hDeriv
  let d := g₁ - g₀
  let A := 1 - g₀ - g₁
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  have hA : 0 ≤ A := by dsimp only [A]; linarith
  have hVars (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      mirrorVariance g₀ g₁ t ∈ Set.Icc (0 : ℝ) 1 := by
    have h := mirrorMass_open h₀ h₁ ht
    refine ⟨(mirrorVariance_pos h₀ h₁ ht).le, ?_⟩
    exact (mul_le_mul h.2.le (show 1 - mirrorMass g₀ g₁ t ≤ 1 from sub_le_self _ h.1.le)
      (sub_nonneg.mpr h.2.le) zero_le_one).trans_eq (one_mul 1)
  have hSumBound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      mirrorVariance g₀ g₁ (1 - t) + mirrorVariance g₀ g₁ t ≤ 2 := by
    linarith only [(hVars (1 - t) (flip_unit_closed ht)).2, (hVars t ht).2]
  have hForm (t : ℝ) : mirrorCurvatureNumerator cw.lam g₀ g₁ t =
      d * A * (1 - 2 * t) + cw.lam * (mirrorVariance g₀ g₁ (1 - t) + mirrorVariance g₀ g₁ t) := by
    unfold mirrorCurvatureNumerator mirrorVariance mirrorMass d A
    ring
  have hStart : 0 ≤ mirrorCurvatureNumerator cw.lam g₀ g₁ 0 := by
    rw [hForm]
    apply add_nonneg
    · simpa using mul_nonneg hd hA
    · exact mul_nonneg cw.hlam0 (add_nonneg
        (hVars (1 - 0) (flip_unit_closed ⟨le_rfl, zero_le_one⟩)).1 (hVars 0 ⟨le_rfl, zero_le_one⟩).1)
  have hb : cw.bR ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, cw.hbR_lt.le⟩
  have hProd : (3 / 5 : ℝ) * (3 / 100) ≤ d * A :=
    mul_le_mul hRows (by dsimp only [A]; linarith) (by norm_num) hd
  have hDown : d * A * (1 - 2 * cw.bR) ≤ d * A * (-(1 / 2) : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hd hA)
  have hUp : cw.lam * (mirrorVariance g₀ g₁ (1 - cw.bR) + mirrorVariance g₀ g₁ cw.bR) ≤
      (1 / 5000 : ℝ) * 2 :=
    mul_le_mul hLam (hSumBound cw.bR hb) (add_nonneg (hVars _ (flip_unit_closed hb)).1 (hVars _ hb).1)
      (by norm_num)
  have hSign : mirrorCurvatureNumerator cw.lam g₀ g₁ cw.bR ≤ 0 := by
    rw [hForm]
    nlinarith only [hProd, hDown, hUp]
  have hGap : cw.lam * d ≤ A := by
    have hd₁ : d ≤ 1 := by dsimp only [d]; linarith [h₀.1, h₁.2]
    have hBound := mul_le_mul hLam hd₁ hd (by norm_num : 0 ≤ (1 / 5000 : ℝ))
    dsimp only [A]
    linarith only [hBound, hSum]
  exact cw.mirrorRay_of_curvature_switch g₀ g₁ h₀ h₁ (sub_nonneg.mp hd) hGap hStart hSign hDeriv

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.mirrorCurve_deriv_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.mirrorCurvatureNumerator_antitone,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.mirrorRay_of_curvature_switch,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.mirrorRay_of_coarse_parameters] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
