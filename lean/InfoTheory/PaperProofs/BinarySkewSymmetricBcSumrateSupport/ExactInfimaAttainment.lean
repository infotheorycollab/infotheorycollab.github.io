import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaEvaluation
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaUpper
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaResiduals
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaOptimality

/-! # Attainment of the chord values for the actual BSSC marginals -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

private theorem leftReceiverInfo_eq_fa_half : leftReceiverInfo = f_a (1 / 2) := by
  funext t
  unfold leftReceiverInfo f_a
  rw [Known.binaryEntropy_half, mul_one, show (1 / 2 : ℝ) * t = t / 2 by ring]

/-- A right-neighborhood derivative bound yields the supporting ray including
the endpoint, where differentiability itself is unnecessary. -/
theorem upper_ray_of_interior_deriv_bound (f : ℝ → ℝ) (s τ : ℝ) (hτ : 0 ≤ τ)
    (hF : ContinuousOn f (Set.Icc 0 τ)) (hZero : f 0 = 0)
    (hDiff : DifferentiableOn ℝ f (Set.Ioo 0 τ))
    (hSlope : ∀ t ∈ Set.Ioo (0 : ℝ) τ, deriv f t ≤ s) :
    ∀ t ∈ Set.Icc (0 : ℝ) τ, f t ≤ s * t := by
  let gap := fun t : ℝ => s * t - f t
  have hLinear (t : ℝ) : HasDerivAt (fun x : ℝ => s * x) s t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul s
  have hGap (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) τ) :
      HasDerivAt gap (s - deriv f t) t := by
    have hd := (hDiff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    exact (hLinear t).sub hd.hasDerivAt
  have hMono : MonotoneOn gap (Set.Icc 0 τ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((continuous_const.mul continuous_id).continuousOn.sub hF)
      ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hGap t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hGap t ht).deriv]
      exact sub_nonneg.mpr (hSlope t ht)
  intro t ht
  have h := hMono ⟨le_rfl, hτ⟩ ht ht.1
  simpa only [gap, mul_zero, hZero, sub_zero, sub_nonneg] using h

/-- The derivative bound evaluated on the auxiliary curve over the small
interval needs only the single finite left-receiver derivative at its right endpoint. -/
theorem inner_support_near_zero (g : ℝ → ℝ) (s τ : ℝ)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hG₀ : g 0 = 0)
    (hG : ContinuousOn g (Set.Icc 0 τ)) (hGd : DifferentiableOn ℝ g (Set.Ioo 0 τ))
    (hSlope : ∀ t ∈ Set.Ioo (0 : ℝ) τ, deriv g t ≤ s + deriv leftReceiverInfo τ) :
    ∀ t ∈ Set.Icc (0 : ℝ) τ, g t - leftReceiverInfo t ≤ s * t := by
  have hY (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℝ leftReceiverInfo t :=
    (leftReceiverInfo_hasDerivAt t ht).differentiableAt
  have hYconc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) leftReceiverInfo := by
    rw [leftReceiverInfo_eq_fa_half]
    exact (concaveOn_f_a (a := 1 / 2) (by norm_num) (by norm_num)).subset Set.Ioo_subset_Icc_self
      (convex_Ioo _ _)
  have hYc : ContinuousOn leftReceiverInfo (Set.Icc (0 : ℝ) τ) := by
    unfold leftReceiverInfo
    exact (Bridge.binaryEntropy_continuousOn.comp (continuous_id.div_const 2).continuousOn
      (fun t ht => by
        change t / 2 ∈ Set.Icc (0 : ℝ) 1
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).sub continuous_id.continuousOn
  have hDomain {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) τ) : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans hτ₁⟩
  have hYzero : leftReceiverInfo 0 = 0 := by norm_num [leftReceiverInfo, binaryEntropy, negPLogP, log2]
  apply upper_ray_of_interior_deriv_bound _ _ _ hτ₀.le (hG.sub hYc) (by simp [hG₀, hYzero])
  · exact fun t ht => (hGd t ht).sub (hY t (hDomain ht)).differentiableWithinAt
  · intro t ht
    have hGAt := (hGd t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hD := (hGAt.hasDerivAt.sub (hY t (hDomain ht)).hasDerivAt).deriv
    have hAnti := hYconc.antitoneOn_deriv hY (hDomain ht) ⟨hτ₀, hτ₁⟩ ht.2.le
    rw [hD]
    linarith only [hAnti, hSlope t ht]

private theorem auxiliaryInfo_endpoint_zero (g₀ g₁ : ℝ) : auxiliaryInfo g₀ g₁ 0 = 0 := by
  simp [auxiliaryInfo]

/-- The same scalar curvature formula covers the inner gap and both affine
outer branches, with their respective signed coefficients. -/
theorem scalar_auxiliary_receiver_concave_of_curvature (g₀ g₁ a b s l u : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (hl : 0 ≤ l) (hu : u ≤ 1)
    (hCont : ContinuousOn (fun t => a * auxiliaryInfo g₀ g₁ t + b * leftReceiverInfo t + s * t)
      (Set.Icc l u))
    (hCurv : ∀ t ∈ Set.Ioo l u,
      let q := (1 - t) * g₀ + t * g₁
      a * ((g₁ - g₀) ^ 2 * (-1 / (Real.log 2 * q * (1 - q)))) +
      b * ((1 / 4) * (-1 / (Real.log 2 * (t / 2) * (1 - t / 2)))) ≤ 0) :
    ConcaveOn ℝ (Set.Icc l u) (fun t => a * auxiliaryInfo g₀ g₁ t + b * leftReceiverInfo t + s * t) := by
  let F' := fun t => a * deriv (auxiliaryInfo g₀ g₁) t + b * deriv leftReceiverInfo t + s
  let F'' := fun t =>
    let q := (1 - t) * g₀ + t * g₁
    a * ((g₁ - g₀) ^ 2 * (-1 / (Real.log 2 * q * (1 - q)))) +
      b * ((1 / 4) * (-1 / (Real.log 2 * (t / 2) * (1 - t / 2))))
  have hDomain {t : ℝ} (ht : t ∈ Set.Ioo l u) : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hl.trans_lt ht.1, ht.2.trans_le hu⟩
  have hMass {t : ℝ} (ht : t ∈ Set.Ioo l u) : (1 - t) * g₀ + t * g₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    convex_Ioo 0 1 h₀ h₁ (sub_nonneg.mpr (hDomain ht).2.le) (hDomain ht).1.le (by ring)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := F') (f'' := F'') (convex_Icc _ _) hCont ?_ ?_ ?_
  · rw [interior_Icc]
    intro t ht
    have hG := (auxiliaryInfo_hasDerivAt g₀ g₁ t (hMass ht)).differentiableAt.hasDerivAt
    have hY := (leftReceiverInfo_hasDerivAt t (hDomain ht)).differentiableAt.hasDerivAt
    have hLinear : HasDerivAt (fun x : ℝ => s * x) s t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul s
    exact (((hG.const_mul a).add (hY.const_mul b)).add hLinear).hasDerivWithinAt
  · rw [interior_Icc]
    intro t ht
    have hG := auxiliaryInfo_deriv_hasDerivAt g₀ g₁ t (hMass ht)
    have hY := leftReceiverInfo_deriv_hasDerivAt t (hDomain ht)
    exact (((hG.const_mul a).add (hY.const_mul b)).add_const s).hasDerivWithinAt
  · rwa [interior_Icc]

private theorem auxiliaryInfo_endpoint_one (g₀ g₁ : ℝ) : auxiliaryInfo g₀ g₁ 1 = 0 := by
  simp [auxiliaryInfo]

/-- The scalar contact conditions used to show equality in the nested edge
envelope and in the middle ray at the uniform input. -/
structure ExactAuxiliaryChordChecks (cw : ChordWitness) (g : ℝ → ℝ) : Prop where
  innerConcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (piecewiseMajorant (fun t => g t - leftReceiverInfo t)
    cw.rL ((g cw.rL - leftReceiverInfo cw.rL) / cw.rL))
  innerMajorant : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t - leftReceiverInfo t ≤
    piecewiseMajorant (fun s => g s - leftReceiverInfo s) cw.rL ((g cw.rL - leftReceiverInfo cw.rL) / cw.rL) t
  outerContact : ∃ a b,
    (∀ t ∈ Set.Icc (0 : ℝ) 1, cw.edgeCurve (fun s => g s - leftReceiverInfo s) t ≤ a + b * t) ∧
    cw.edgeCurve (fun s => g s - leftReceiverInfo s) cw.xL = a + b * cw.xL ∧
    cw.edgeCurve (fun s => g s - leftReceiverInfo s) cw.xR = a + b * cw.xR
  mirrorRay : ∀ t ∈ Set.Icc (0 : ℝ) 1, cw.mirrorCurve g t ≤ (cw.mirrorCurve g cw.bR / cw.bR) * t

/-- The exact edge expression before the inner tangent. -/
noncomputable def ChordWitness.leftOuterBranch (cw : ChordWitness) (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  -((1 - cw.lam) / 2) * d t + d cw.rL / cw.rL * t

/-- The exact edge expression after the inner tangent. -/
noncomputable def ChordWitness.rightOuterBranch (cw : ChordWitness) (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((1 + cw.lam) / 2) * d t

/-- The local concavity checks and exact tangencies cover the contact neighborhoods.
The remaining finite interval checks extend these supporting lines over the full prior domain. -/
theorem ChordWitness.exactAuxiliaryChordChecks_of_tangencies (cw : ChordWitness) (g : ℝ → ℝ)
    (m : ℝ) (k l₀ u₀ l₁ u₁ l₂ u₂ : ℝ) :
    let d := fun t => g t - leftReceiverInfo t
    let L := cw.leftOuterBranch d
    let R := cw.rightOuterBranch d
    let B := cw.mirrorCurve g
    let line := fun t => L cw.xL + m * (t - cw.xL)
    let ray := fun t => B cw.bR / cw.bR * t
    k ≤ cw.rL →
    (∀ t ∈ Set.Icc (0 : ℝ) k, d t ≤ d cw.rL / cw.rL * t) →
    ConcaveOn ℝ (Set.Icc k 1) d → HasDerivAt d (d cw.rL / cw.rL) cw.rL →
    cw.xL ∈ Set.Icc l₀ u₀ → cw.xR ∈ Set.Icc l₁ u₁ → cw.bR ∈ Set.Icc l₂ u₂ →
    ConcaveOn ℝ (Set.Icc l₀ u₀) L → ConcaveOn ℝ (Set.Icc l₁ u₁) R → ConcaveOn ℝ (Set.Icc l₂ u₂) B →
    HasDerivAt L m cw.xL → HasDerivAt R m cw.xR → R cw.xR = line cw.xR →
    HasDerivAt B (B cw.bR / cw.bR) cw.bR →
    (∀ t ∈ Set.Icc (0 : ℝ) cw.rL, t ∉ Set.Icc l₀ u₀ → L t ≤ line t) →
    (∀ t ∈ Set.Icc cw.rL 1, t ∉ Set.Icc l₁ u₁ → R t ≤ line t) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ Set.Icc l₂ u₂ → B t ≤ ray t) →
    ExactAuxiliaryChordChecks cw g := by
  intro d L R B line ray hk hInner hTail hD hxL hxR hbR hLC hRC hBC hDL hDR hSec hDB hLO hRO hBO
  have hr₀ : 0 < cw.rL := by linarith [cw.hrL_gt]
  have hr₁ : cw.rL < 1 := cw.hrL_lt.trans cw.hxR_lt
  obtain ⟨hInnerConc, hInnerMajor⟩ := inner_majorant_of_tangent_and_intervals d hr₀ hr₁ hk hInner hTail hD
  let i := L cw.xL - m * cw.xL
  have hLine (t : ℝ) : line t = i + m * t := by dsimp only [line, i]; ring
  have hL (t : ℝ) (ht : t ≤ cw.rL) : cw.edgeCurve d t = L t := by
    simp only [ChordWitness.edgeCurve, L, ChordWitness.leftOuterBranch, piecewiseMajorant, ite_eq_left ht]
  have hR (t : ℝ) (ht : cw.rL < t) : cw.edgeCurve d t = R t := by
    simp only [ChordWitness.edgeCurve, R, ChordWitness.rightOuterBranch, piecewiseMajorant,
      ite_eq_right (not_le.mpr ht), div_mul_cancel₀ _ hr₀.ne', sub_self, add_zero]
    ring
  refine ⟨hInnerConc, hInnerMajor, ⟨i, m, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [← hLine]
    by_cases htr : t ≤ cw.rL
    · rw [hL t htr]
      by_cases ht₀ : t ∈ Set.Icc l₀ u₀
      · exact concave_le_tangent_of_hasDerivAt hLC hxL ht₀ hDL
      · exact hLO t ⟨ht.1, htr⟩ ht₀
    · have hrt : cw.rL < t := lt_of_not_ge htr
      rw [hR t hrt]
      by_cases ht₁ : t ∈ Set.Icc l₁ u₁
      · have h := concave_le_tangent_of_hasDerivAt hRC hxR ht₁ hDR
        rw [hSec] at h
        dsimp only [line] at h ⊢
        linarith only [h]
      · exact hRO t ⟨hrt.le, ht.2⟩ ht₁
  · rw [hL cw.xL (by linarith [cw.hxL_lt, cw.hrL_gt]), ← hLine]
    simp [line]
  · rw [hR cw.xR cw.hrL_lt, ← hLine]
    exact hSec
  · intro t ht
    by_cases ht₂ : t ∈ Set.Icc l₂ u₂
    · have h := concave_le_tangent_of_hasDerivAt hBC hbR ht₂ hDB
      have hbne : cw.bR ≠ 0 := by linarith [cw.hbR_gt]
      have hContact : B cw.bR / cw.bR * cw.bR = B cw.bR := div_mul_cancel₀ _ hbne
      change B t ≤ ray t
      dsimp only [ray]
      linarith only [h, hContact]
    · exact hBO t ht ht₂

/-- The certified scalar contacts attain the same chord expression for the actual
BSSC power marginals as for the finite auxiliary used in the interval computations. -/
theorem ChordWitness.bssc_FGK_attains_chord_of_scalar_checks (cw : ChordWitness) (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1)
    (hCheck : ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁)) :
    let W := bcPower binarySkewSymmetricBC 1
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁ h₀ h₁)
    funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo cw.lam ν
        (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform =
      cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo g₀ g₁) := by
  intro W ν
  let G := oneBitBinaryAux g₀ g₁ h₀ h₁
  have hY (p : ProbDist (BoolVec 1)) := (leftReceiverInfo_eq_bssc_power p).symm
  have hG (p : ProbDist (BoolVec 1)) : blackwellMI ν p = auxiliaryInfo g₀ g₁ (p.pmf (fun _ => true)) := by
    exact (blackwellMI_dmcToBlackwellMeasure G p).trans (auxiliaryInfo_eq_dmc g₀ g₁ h₀ h₁ p).symm
  have hK (p : ProbDist (BoolVec 1)) := auxiliaryInfo_eq_reflected_blackwellMI g₀ g₁ h₀ h₁ p
  have hY₀ : leftReceiverInfo 0 = 0 := by norm_num [leftReceiverInfo, binaryEntropy, negPLogP, log2]
  have hUpper : BddAbove (Set.range (fun p : ProbDist (BoolVec 1) =>
      auxiliaryInfo g₀ g₁ (p.pmf (fun _ => true)) - leftReceiverInfo (p.pmf (fun _ => true)))) := by
    refine ⟨log2 (Fintype.card (BoolVec 1)), ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [auxiliaryInfo_eq_dmc g₀ g₁ h₀ h₁, leftReceiverInfo_eq_bssc_power]
    exact (sub_le_self _ (Known.dmc_mutualInfo_nonneg _ p)).trans (Known.dmc_mutualInfo_le_log_card_input G p)
  obtain ⟨a, b, hOuter, hL, hR⟩ := hCheck.outerContact
  rw [← leftReceiverInfo_eq_fa_half]
  exact cw.funcFGKlam_uniform_eq_of_contacts (marginalFst W).mutualInfo (marginalSnd W).mutualInfo ν
    leftReceiverInfo (auxiliaryInfo g₀ g₁) (fun p => (bssc_y_mi_skew p).symm) hY hG hK
    (auxiliaryInfo_endpoint_zero _ _) (auxiliaryInfo_endpoint_one _ _) hY₀ hUpper
    hCheck.innerConcave hCheck.innerMajorant a b hOuter hL hR hCheck.mirrorRay

/-- The corresponding chord expression is attained by the actual binary
symmetric single auxiliary, whose extra mirror ray is identically zero. -/
theorem ChordWitness.bssc_FJ_attains_chord_of_scalar_checks (cw : ChordWitness) (hLam : cw.lam = 0)
    (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hInnerConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (piecewiseMajorant (fun t => auxiliaryInfo a (1 - a) t - leftReceiverInfo t) cw.rL
        ((auxiliaryInfo a (1 - a) cw.rL - leftReceiverInfo cw.rL) / cw.rL)))
    (hInner : ∀ t ∈ Set.Icc (0 : ℝ) 1, auxiliaryInfo a (1 - a) t - leftReceiverInfo t ≤
      piecewiseMajorant (fun s => auxiliaryInfo a (1 - a) s - leftReceiverInfo s) cw.rL
        ((auxiliaryInfo a (1 - a) cw.rL - leftReceiverInfo cw.rL) / cw.rL) t)
    (hOuter : ∃ i m, (∀ t ∈ Set.Icc (0 : ℝ) 1,
      cw.edgeCurve (fun s => auxiliaryInfo a (1 - a) s - leftReceiverInfo s) t ≤ i + m * t) ∧
      cw.edgeCurve (fun s => auxiliaryInfo a (1 - a) s - leftReceiverInfo s) cw.xL = i + m * cw.xL ∧
      cw.edgeCurve (fun s => auxiliaryInfo a (1 - a) s - leftReceiverInfo s) cw.xR = i + m * cw.xR) :
    let W := bcPower binarySkewSymmetricBC 1
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux a (1 - a) ha ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩)
    funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo ν ProbDist.uniform =
      cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo a (1 - a)) := by
  intro W ν
  have hb : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
  have hSym (p : ProbDist (BoolVec 1)) : blackwellMI (ν.reindex (tauBoolVecEquiv 1)) p = blackwellMI ν p := by
    dsimp only [ν]
    rw [auxiliaryInfo_eq_reflected_blackwellMI, auxiliaryInfo_symmetric_prior,
      blackwellMI_dmcToBlackwellMeasure, auxiliaryInfo_eq_dmc]
  have hRay (t : ℝ) : cw.mirrorCurve (auxiliaryInfo a (1 - a)) t = 0 := by
    unfold ChordWitness.mirrorCurve
    rw [hLam, auxiliaryInfo_symmetric_prior]
    norm_num
  have hCheck : ExactAuxiliaryChordChecks cw (auxiliaryInfo a (1 - a)) :=
    ⟨hInnerConc, hInner, hOuter, fun t _ => by rw [hRay t, hRay cw.bR]; simp⟩
  have hEq := cw.bssc_FGK_attains_chord_of_scalar_checks a (1 - a) ha hb hCheck
  rw [funcFJ_eq_funcFGKlam_zero_of_symmetric _ _ ν hSym, ← hLam]
  exact hEq

/-- A certified root, its scalar envelope checks, and the KKT interval checks
give the unique global optimum among all Blackwell pairs. -/
theorem ChordWitness.bssc_FGK_unique_of_checked_root (cw : ChordWitness)
    {g₀ g₁ : ℝ} (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (hne : g₀ ≠ g₁)
    (hRoot : FGKStationarity cw.lam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0)
    (hEnvelope : ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁))
    (l₀ u₀ l₁ u₁ : ℝ) :
    let a := g₀ / (g₀ + g₁)
    let b := (1 - g₀) / (2 - g₀ - g₁)
    let ell := fun t => cw.ell1 t (1 - t)
    let line := fun t => ell a + ((ell b - ell a) / (b - a)) * (t - a)
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁ ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩)
    let ρ := ν.reindex (tauBoolVecEquiv 1)
    let W := bcPower binarySkewSymmetricBC 1
    let F := fun μ σ => funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo cw.lam μ σ ProbDist.uniform
    a ∈ Set.Ioo l₀ u₀ → b ∈ Set.Ioo l₁ u₁ →
    ContinuousOn ell (Set.Icc l₀ u₀) → ContinuousOn ell (Set.Icc l₁ u₁) →
    DifferentiableOn ℝ ell (Set.Ioo l₀ u₀) → DifferentiableOn ℝ ell (Set.Ioo l₁ u₁) →
    StrictMonoOn (deriv ell) (Set.Ioo l₀ u₀) → StrictMonoOn (deriv ell) (Set.Ioo l₁ u₁) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ Set.Icc l₀ u₀ → t ∉ Set.Icc l₁ u₁ → line t < ell t) →
    (∀ μ σ, F ν ρ ≤ F μ σ) ∧ ∀ μ σ, F μ σ = F ν ρ → μ = ν ∧ σ = ρ := by
  intro a b ell line ν ρ W F ha hb hC₀ hC₁ hDiff₀ hDiff₁ hMono₀ hMono₁ hOutside
  obtain ⟨m, c, he₀, he₁, hD₀, hD₁⟩ := cw.kktMirror_scalar_tangencies_of_stationarity h₀ h₁ hRoot
  change ell a = c + m * a at he₀
  change ell b = c + m * b at he₁
  have hab : a ≠ b := blackwell_binary_aux_distinct_contacts h₀ h₁ hne
  have hSecant : m = (ell b - ell a) / (b - a) := by
    apply (eq_div_iff (sub_ne_zero.mpr hab.symm)).mpr
    linarith only [he₀, he₁]
  have hLine (t : ℝ) : c + m * t = line t := by
    dsimp only [line]
    rw [← hSecant]
    linarith only [he₀]
  obtain ⟨hge, hstrict⟩ := strict_affine_minorant_of_contact_intervals ell ha hb he₀ he₁ hD₀ hD₁
    hC₀ hC₁ hDiff₀ hDiff₁ hMono₀ hMono₁ (fun t ht hl hr => (hLine t).trans_lt (hOutside t ht hl hr))
  apply cw.bssc_FGK_unique_of_actual_binary_contacts (lam₀ := m + c) (lam₁ := c) h₀ h₁ hne hge hstrict
  · change ell a = (m + c) * a + c * (1 - a)
    linarith only [he₀]
  · change ell b = (m + c) * b + c * (1 - b)
    linarith only [he₁]
  · exact cw.bssc_FGK_attains_chord_of_scalar_checks g₀ g₁ ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩ hEnvelope

/-- The corresponding single-auxiliary root and interval checks certify uniqueness
of the actual binary symmetric law in the full Blackwell domain. -/
theorem ChordWitness.bssc_FJ_unique_of_checked_root (cw : ChordWitness) (hLam : cw.lam = 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hne : a ≠ 1 / 2)
    (hRoot : FJStationarity ![a, cw.rL, cw.xL, cw.xR] = 0)
    (hEnvelope : ExactAuxiliaryChordChecks cw (auxiliaryInfo a (1 - a)))
    (l₀ u₀ l₁ u₁ : ℝ) :
    let ell := fun t => cw.ell1J t (1 - t)
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux a (1 - a) ⟨ha.1.le, ha.2.le⟩
      ⟨sub_nonneg.mpr ha.2.le, sub_le_self _ ha.1.le⟩)
    let W := bcPower binarySkewSymmetricBC 1
    let F := fun μ => funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo μ ProbDist.uniform
    a ∈ Set.Ioo l₀ u₀ → 1 - a ∈ Set.Ioo l₁ u₁ →
    ContinuousOn ell (Set.Icc l₀ u₀) → ContinuousOn ell (Set.Icc l₁ u₁) →
    DifferentiableOn ℝ ell (Set.Ioo l₀ u₀) → DifferentiableOn ℝ ell (Set.Ioo l₁ u₁) →
    StrictMonoOn (deriv ell) (Set.Ioo l₀ u₀) → StrictMonoOn (deriv ell) (Set.Ioo l₁ u₁) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ Set.Icc l₀ u₀ → t ∉ Set.Icc l₁ u₁ → ell a < ell t) →
    (∀ μ, F ν ≤ F μ) ∧ ∀ μ, F μ = F ν → μ = ν := by
  intro ell ν W F ha₀ ha₁ hC₀ hC₁ hDiff₀ hDiff₁ hMono₀ hMono₁ hOutside
  obtain ⟨hEq, hD₀, hD₁⟩ := cw.kktSingle_scalar_tangencies_of_stationarity hLam ha hRoot
  change ell a = ell (1 - a) at hEq
  have he₀ : ell a = ell a + 0 * a := by simp
  have he₁ : ell (1 - a) = ell a + 0 * (1 - a) := by simpa only [zero_mul, add_zero] using hEq.symm
  obtain ⟨hge, hstrict⟩ := strict_affine_minorant_of_contact_intervals ell ha₀ ha₁ he₀ he₁ hD₀ hD₁
    hC₀ hC₁ hDiff₀ hDiff₁ hMono₀ hMono₁ (fun t ht hl hr => by simpa using hOutside t ht hl hr)
  apply cw.bssc_FJ_unique_of_actual_symmetric_contacts hLam (lam₀ := ell a) (lam₁ := ell a) ha hne
  · simpa only [zero_add] using hge
  · simpa only [zero_add] using hstrict
  · change ell a = ell a * a + ell a * (1 - a)
    ring
  · change ell (1 - a) = ell a * (1 - a) + ell a * (1 - (1 - a))
    rw [← hEq]
    ring
  · exact cw.bssc_FJ_attains_chord_of_scalar_checks hLam a ⟨ha.1.le, ha.2.le⟩
      hEnvelope.innerConcave hEnvelope.innerMajorant hEnvelope.outerContact

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.upper_ray_of_interior_deriv_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.inner_support_near_zero,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalar_auxiliary_receiver_concave_of_curvature,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_FGK_attains_chord_of_scalar_checks,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_FJ_attains_chord_of_scalar_checks,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.exactAuxiliaryChordChecks_of_tangencies,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_FGK_unique_of_checked_root,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_FJ_unique_of_checked_root] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
