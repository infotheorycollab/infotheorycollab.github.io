import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaTangencies

/-! # The optimizer-box equations give the KKT contact residuals -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private theorem root_log_ratio_eq_kkt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    log2 ((1 - t) / t) = kktEntropySlope t := by
  unfold kktEntropySlope log2
  rw [Real.log_div (sub_pos.mpr ht.2).ne' ht.1.ne']
  ring

private theorem open_blend_mem (g₀ g₁ t : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * g₀ + t * g₁ ∈ Set.Ioo (0 : ℝ) 1 :=
  convex_Ioo (0 : ℝ) 1 h₀ h₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)

private theorem ChordWitness.wR_eq_contact_ratio (cw : ChordWitness) :
    cw.wR = (1 / 2 - cw.xL) / (cw.xR - cw.xL) := by
  have hden : cw.xR - cw.xL ≠ 0 := by linarith [cw.hxL_lt, cw.hrL_gt, cw.hrL_lt]
  unfold ChordWitness.wR ChordWitness.wL
  field_simp [hden]
  ring

/-- The last two equations of the six-dimensional certified residual are the
exact row-stationarity residuals that give the common KKT multipliers. -/
theorem ChordWitness.kktMirrorRootResidual_eq_zero_of_stationarity (cw : ChordWitness)
    {g₀ g₁ : ℝ} (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hRoot : FGKStationarity cw.lam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0) :
    ∀ x, cw.kktMirrorRootResidual g₀ g₁ x = 0 := by
  intro x
  let G := fun t => (1 - t) * g₀ + t * g₁
  let dG := fun t => (if x then t else 1 - t) *
    (log2 ((1 - G t) / G t) - log2 ((1 - (if x then g₁ else g₀)) / (if x then g₁ else g₀)))
  have hRow : (if x then g₁ else g₀) ∈ Set.Ioo (0 : ℝ) 1 := by cases x <;> assumption
  have hTerm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      kktMirrorResidualTerm g₀ g₁ t x = dG t := by
    unfold kktMirrorResidualTerm dG G
    rw [root_log_ratio_eq_kkt (open_blend_mem _ _ _ h₀ h₁ ht), root_log_ratio_eq_kkt hRow]
  have hxL := hTerm cw.xL ⟨cw.hxL0.le, by linarith [cw.hxL_lt]⟩
  have hrL := hTerm cw.rL ⟨by linarith [cw.hrL_gt], by linarith [cw.hrL_lt, cw.hxR_lt]⟩
  have hxR := hTerm cw.xR ⟨by linarith [cw.hrL_gt, cw.hrL_lt], cw.hxR_lt.le⟩
  have hbR := hTerm cw.bR ⟨by linarith [cw.hbR_gt], cw.hbR_lt.le⟩
  have hbC := hTerm (1 - cw.bR) ⟨by linarith [cw.hbR_lt], by linarith [cw.hbR_gt]⟩
  have hCoordinate : FGKStationarity cw.lam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR]
      (if x then 5 else 4) =
    -(1 - cw.lam) * cw.wL * dG cw.xL + 2 * cw.wL * cw.uL1 * dG cw.rL +
      (1 + cw.lam) * ((1 / 2 - cw.xL) / (cw.xR - cw.xL)) * dG cw.xR +
      cw.uB1 * ((1 - cw.lam) * dG (1 - cw.bR) - (1 + cw.lam) * dG cw.bR) := by
    cases x <;> rfl
  have hEq := congrFun hRoot (if x then 5 else 4)
  rw [hCoordinate] at hEq
  rw [← cw.wR_eq_contact_ratio] at hEq
  simp only [Pi.zero_apply] at hEq
  unfold ChordWitness.kktMirrorRootResidual
  rw [hxL, hrL, hxR, hbR, hbC]
  linear_combination hEq

/-- The last equation of the four-dimensional certified residual is the exact
symmetric-channel stationarity equation for the one-letter KKT kernel. -/
theorem ChordWitness.kktSingleRootResidual_eq_zero_of_stationarity (cw : ChordWitness)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hRoot : FJStationarity ![a, cw.rL, cw.xL, cw.xR] = 0) :
    cw.kktSingleRootResidual a = 0 := by
  let G := fun t => (1 - t) * a + t * (1 - a)
  let dA := fun t => (1 - 2 * t) * log2 ((1 - G t) / G t) - log2 ((1 - a) / a)
  have hB : 1 - a ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩
  have hTerm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : kktSingleResidualTerm a t = dA t := by
    unfold kktSingleResidualTerm dA G
    rw [root_log_ratio_eq_kkt (open_blend_mem _ _ _ ha hB ht), root_log_ratio_eq_kkt ha]
  have hxL := hTerm cw.xL ⟨cw.hxL0.le, by linarith [cw.hxL_lt]⟩
  have hrL := hTerm cw.rL ⟨by linarith [cw.hrL_gt], by linarith [cw.hrL_lt, cw.hxR_lt]⟩
  have hxR := hTerm cw.xR ⟨by linarith [cw.hrL_gt, cw.hrL_lt], cw.hxR_lt.le⟩
  have hCoordinate : FJStationarity ![a, cw.rL, cw.xL, cw.xR] 3 =
    -cw.wL * dA cw.xL + 2 * cw.wL * cw.uL1 * dA cw.rL +
      ((1 / 2 - cw.xL) / (cw.xR - cw.xL)) * dA cw.xR := rfl
  have hEq := congrFun hRoot 3
  rw [hCoordinate, ← cw.wR_eq_contact_ratio] at hEq
  simpa only [ChordWitness.kktSingleRootResidual, hxL, hrL, hxR, Pi.zero_apply] using hEq

private theorem scalar_deriv_of_atom_tangent (f : ℝ → ℝ → ℝ) {a b m : ℝ} (hSum : a + b = 1)
    (h : HasDerivAt (fun t => f (a + t) (b - t)) m 0) :
    HasDerivAt (fun t => f t (1 - t)) m a := by
  have hShift : HasDerivAt (fun t : ℝ => t - a) 1 a := (hasDerivAt_id a).sub_const a
  have hComp := h.comp_of_eq a hShift (sub_self a).symm
  refine (hComp.congr_deriv (mul_one _)).congr_of_eventuallyEq ?_
  filter_upwards [] with t
  change f t (1 - t) = f (a + (t - a)) (b - (t - a))
  rw [show a + (t - a) = t by ring, show b - (t - a) = 1 - t by linarith only [hSum]]

/-- The exact two-auxiliary root gives the affine line and the two scalar
tangencies at the normalized likelihood ratios of the realized binary channel. -/
theorem ChordWitness.kktMirror_scalar_tangencies_of_stationarity (cw : ChordWitness)
    {g₀ g₁ : ℝ} (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hRoot : FGKStationarity cw.lam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0) :
    let a := g₀ / (g₀ + g₁)
    let b := (1 - g₀) / (2 - g₀ - g₁)
    let ell := fun t => cw.ell1 t (1 - t)
    ∃ m c, ell a = c + m * a ∧ ell b = c + m * b ∧ HasDerivAt ell m a ∧ HasDerivAt ell m b := by
  intro a b ell
  obtain ⟨lam₀, lam₁, _, hSum, hEq, hD⟩ := cw.kktMirror_contact_of_root h₀.1 h₁.1 h₀.2 h₁.2
    (cw.kktMirrorRootResidual_eq_zero_of_stationarity h₀ h₁ hRoot)
  let φ := kktBinaryAtom g₀ g₁
  have ha : φ false false = a := rfl
  have hb : φ true false = b := by
    change (1 - g₀) / ((1 - g₀) + (1 - g₁)) = (1 - g₀) / (2 - g₀ - g₁)
    rw [show (1 - g₀) + (1 - g₁) = 2 - g₀ - g₁ by ring]
  have ha' : φ false true = 1 - a := by rw [← ha]; linarith only [hSum false]
  have hb' : φ true true = 1 - b := by rw [← hb]; linarith only [hSum true]
  have hD₀ := scalar_deriv_of_atom_tangent cw.ell1 (hSum false) (hD false)
  have hD₁ := scalar_deriv_of_atom_tangent cw.ell1 (hSum true) (hD true)
  change HasDerivAt ell (lam₀ - lam₁) (φ false false) at hD₀
  change HasDerivAt ell (lam₀ - lam₁) (φ true false) at hD₁
  rw [ha] at hD₀
  rw [hb] at hD₁
  have hValue₀ := hEq false
  have hValue₁ := hEq true
  change cw.ell1 (φ false false) (φ false true) = lam₀ * φ false false + lam₁ * φ false true at hValue₀
  change cw.ell1 (φ true false) (φ true true) = lam₀ * φ true false + lam₁ * φ true true at hValue₁
  rw [ha, ha'] at hValue₀
  rw [hb, hb'] at hValue₁
  exact ⟨lam₀ - lam₁, lam₁, by dsimp only [ell]; linarith only [hValue₀],
    by dsimp only [ell]; linarith only [hValue₁], hD₀, hD₁⟩

/-- The symmetric root gives horizontal tangents at the two complementary
contacts of the single-auxiliary KKT kernel. -/
theorem ChordWitness.kktSingle_scalar_tangencies_of_stationarity (cw : ChordWitness)
    (hLam : cw.lam = 0) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hRoot : FJStationarity ![a, cw.rL, cw.xL, cw.xR] = 0) :
    let ell := fun t => cw.ell1J t (1 - t)
    ell a = ell (1 - a) ∧ HasDerivAt ell 0 a ∧ HasDerivAt ell 0 (1 - a) := by
  intro ell
  obtain ⟨lam, _, hSum, hEq, hD⟩ := cw.kktSingle_contact_of_root hLam ha.1 ha.2
    (cw.kktSingleRootResidual_eq_zero_of_stationarity ha hRoot)
  let φ := kktBinaryAtom a (1 - a)
  have hLeft : φ false false = a := by norm_num [φ, kktBinaryAtom, show a + (1 - a) = 1 by ring]
  have hRight : φ true false = 1 - a := by
    norm_num [φ, kktBinaryAtom, show 1 - a + (1 - (1 - a)) = 1 by ring]
  have hD₀ := scalar_deriv_of_atom_tangent cw.ell1J (hSum false) (hD false)
  have hD₁ := scalar_deriv_of_atom_tangent cw.ell1J (hSum true) (hD true)
  change HasDerivAt ell 0 (φ false false) at hD₀
  change HasDerivAt ell 0 (φ true false) at hD₁
  rw [hLeft] at hD₀
  rw [hRight] at hD₁
  refine ⟨?_, hD₀, hD₁⟩
  unfold ell ChordWitness.ell1J
  rw [sub_sub_cancel]
  ring

/-- The exact second derivative evaluated by `iv_IGpp` in the concavity checks. -/
theorem auxiliaryInfo_deriv_hasDerivAt (g₀ g₁ t : ℝ)
    (h : (1 - t) * g₀ + t * g₁ ∈ Set.Ioo (0 : ℝ) 1) :
    let q := (1 - t) * g₀ + t * g₁
    HasDerivAt (deriv (auxiliaryInfo g₀ g₁))
      ((g₁ - g₀) ^ 2 * (-1 / (Real.log 2 * q * (1 - q)))) t := by
  let A := fun p => (1 - p) * g₀ + p * g₁
  change HasDerivAt (deriv (auxiliaryInfo g₀ g₁))
    ((g₁ - g₀) ^ 2 * (-1 / (Real.log 2 * A t * (1 - A t)))) t
  have hFlip : HasDerivAt (fun p : ℝ => 1 - p) (-1) t := (hasDerivAt_id t).const_sub 1
  have hA : HasDerivAt A (g₁ - g₀) t := by
    refine ((hFlip.mul_const g₀).add ((hasDerivAt_id t).mul_const g₁)).congr_deriv ?_
    ring
  have hMix : A t ∈ Set.Ioo (0 : ℝ) 1 := h
  have hCurve := (entropySlope_hasDerivAt hMix).comp t hA
  have hSlope := (((hCurve.const_mul (g₁ - g₀)).add_const (binaryEntropy g₀)).sub_const
    (binaryEntropy g₁)).congr_deriv
    (show (g₁ - g₀) * ((-1 / (Real.log 2 * A t * (1 - A t))) * (g₁ - g₀)) =
      (g₁ - g₀) ^ 2 * (-1 / (Real.log 2 * A t * (1 - A t))) by ring)
  apply hSlope.congr_of_eventuallyEq
  filter_upwards [hA.continuousAt.eventually (isOpen_Ioo.mem_nhds hMix)] with p hp
  exact (auxiliaryInfo_hasDerivAt g₀ g₁ p hp).deriv

/-- The exact second derivative evaluated by `iv_IYpp` in the same checks. -/
theorem leftReceiverInfo_deriv_hasDerivAt (t : ℝ) (h : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv leftReceiverInfo) ((1 / 4) * (-1 / (Real.log 2 * (t / 2) * (1 - t / 2)))) t := by
  have hA : HasDerivAt (fun p : ℝ => p / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hMix : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  have hCurve := (entropySlope_hasDerivAt hMix).comp t hA
  have hSlope := ((hCurve.div_const 2).sub_const 1).congr_deriv
    (show (-1 / (Real.log 2 * (t / 2) * (1 - t / 2))) * (1 / 2) / 2 =
      (1 / 4) * (-1 / (Real.log 2 * (t / 2) * (1 - t / 2))) by ring)
  apply hSlope.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with p hp
  exact (leftReceiverInfo_hasDerivAt p hp).deriv

/-- The local tangent and convexity checks cover both exact contact intervals.
The remaining strict inequalities can be checked on their finite interval complement. -/
theorem strict_affine_minorant_of_contact_intervals (ell : ℝ → ℝ)
    {a b l₀ u₀ l₁ u₁ m c : ℝ}
    (ha : a ∈ Set.Ioo l₀ u₀) (hb : b ∈ Set.Ioo l₁ u₁)
    (he₀ : ell a = c + m * a) (he₁ : ell b = c + m * b)
    (hD₀ : HasDerivAt ell m a) (hD₁ : HasDerivAt ell m b)
    (hC₀ : ContinuousOn ell (Set.Icc l₀ u₀)) (hC₁ : ContinuousOn ell (Set.Icc l₁ u₁))
    (hDiff₀ : DifferentiableOn ℝ ell (Set.Ioo l₀ u₀)) (hDiff₁ : DifferentiableOn ℝ ell (Set.Ioo l₁ u₁))
    (hMono₀ : StrictMonoOn (deriv ell) (Set.Ioo l₀ u₀)) (hMono₁ : StrictMonoOn (deriv ell) (Set.Ioo l₁ u₁))
    (hOuter : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ Set.Icc l₀ u₀ → t ∉ Set.Icc l₁ u₁ → c + m * t < ell t) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (m + c) * t + c * (1 - t) ≤ ell t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → t ≠ b → (m + c) * t + c * (1 - t) < ell t := by
  have hStrict (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hta : t ≠ a) (htb : t ≠ b) :
      c + m * t < ell t := by
    by_cases h₀ : t ∈ Set.Icc l₀ u₀
    · have h := strict_tangent_on_of_deriv_strictMono ha h₀ hta hC₀ hDiff₀ hMono₀
      rw [he₀, hD₀.deriv] at h
      linarith only [h]
    by_cases h₁ : t ∈ Set.Icc l₁ u₁
    · have h := strict_tangent_on_of_deriv_strictMono hb h₁ htb hC₁ hDiff₁ hMono₁
      rw [he₁, hD₁.deriv] at h
      linarith only [h]
    exact hOuter t ht h₀ h₁
  have hAff (t : ℝ) : (m + c) * t + c * (1 - t) = c + m * t := by ring
  refine ⟨?_, fun t ht hta htb => (hAff t).trans_lt (hStrict t ht hta htb)⟩
  intro t ht
  rw [hAff]
  by_cases hta : t = a
  · rw [hta, he₀]
  by_cases htb : t = b
  · rw [htb, he₁]
  exact (hStrict t ht hta htb).le

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.kktMirrorRootResidual_eq_zero_of_stationarity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.kktSingleRootResidual_eq_zero_of_stationarity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.kktMirror_scalar_tangencies_of_stationarity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.kktSingle_scalar_tangencies_of_stationarity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_deriv_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.leftReceiverInfo_deriv_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.strict_affine_minorant_of_contact_intervals] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
