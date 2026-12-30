import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CoopAndMartonAlgebraic

/-! # Exact residual functions for the one-letter auxiliary-channel infima -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private noncomputable def entropySlope (x : ℝ) : ℝ := log2 ((1 - x) / x)

/-- The slope derivative is the exact second derivative evaluated by the
interval Jacobian of the stationarity systems. -/
theorem entropySlope_hasDerivAt {t : ℝ} (h : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt entropySlope (-1 / (Real.log 2 * t * (1 - t))) t := by
  have ht : t ≠ 0 := h.1.ne'
  have hOne : 0 < 1 - t := sub_pos.mpr h.2
  have hLog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hRatio : (1 - t) / t ≠ 0 := div_ne_zero hOne.ne' ht
  have hN : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    exact (hasDerivAt_id t).const_sub 1
  have hV := hN.fun_div (hasDerivAt_id t) ht
  have hL := ((Real.hasDerivAt_log hRatio).comp_of_eq t hV rfl).div_const (Real.log 2)
  refine hL.congr_deriv ?_
  dsimp only [id_eq]
  field_simp [ht, hOne.ne', hLog, hRatio]
  ring

noncomputable def auxiliaryInfo (g₀ g₁ t : ℝ) : ℝ :=
  binaryEntropy ((1 - t) * g₀ + t * g₁) - ((1 - t) * binaryEntropy g₀ + t * binaryEntropy g₁)

private noncomputable def auxiliaryPriorSlope (g₀ g₁ t : ℝ) : ℝ :=
  (g₁ - g₀) * entropySlope ((1 - t) * g₀ + t * g₁) + binaryEntropy g₀ - binaryEntropy g₁

noncomputable def leftReceiverInfo (t : ℝ) : ℝ := binaryEntropy (t / 2) - t

private noncomputable def leftReceiverSlope (t : ℝ) : ℝ := entropySlope (t / 2) / 2 - 1

/-- The derivative in the prior of the exact binary auxiliary curve used in the residuals. -/
theorem auxiliaryInfo_hasDerivAt (g₀ g₁ t : ℝ)
    (h : (1 - t) * g₀ + t * g₁ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (auxiliaryInfo g₀ g₁) (auxiliaryPriorSlope g₀ g₁ t) t := by
  have hFlip : HasDerivAt (fun p : ℝ => 1 - p) (-1) t := (hasDerivAt_id t).const_sub 1
  have ha : HasDerivAt (fun p => (1 - p) * g₀ + p * g₁) (g₁ - g₀) t := by
    refine ((hFlip.mul_const g₀).add ((hasDerivAt_id t).mul_const g₁)).congr_deriv ?_
    ring
  have hb : HasDerivAt (fun p => (1 - p) * binaryEntropy g₀ + p * binaryEntropy g₁)
      (binaryEntropy g₁ - binaryEntropy g₀) t := by
    refine ((hFlip.mul_const (binaryEntropy g₀)).add
      ((hasDerivAt_id t).mul_const (binaryEntropy g₁))).congr_deriv ?_
    ring
  have hc := (hasDerivAt_binaryEntropy h.1 h.2).comp t ha
  refine (hc.sub hb).congr_deriv ?_
  dsimp only [entropySlope, auxiliaryPriorSlope]
  ring

/-- Partial derivative in the first row of the binary auxiliary channel. -/
theorem auxiliaryInfo_hasDerivAt_row₀ (g₀ g₁ t : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h : (1 - t) * g₀ + t * g₁ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun g => auxiliaryInfo g g₁ t)
      ((1 - t) * (entropySlope ((1 - t) * g₀ + t * g₁) - entropySlope g₀)) g₀ := by
  have hMix : HasDerivAt (fun g => (1 - t) * g + t * g₁) (1 - t) g₀ := by
    simpa using ((hasDerivAt_id g₀).const_mul (1 - t)).add_const (t * g₁)
  have hFirst := (hasDerivAt_binaryEntropy h.1 h.2).comp g₀ hMix
  have hCond := ((hasDerivAt_binaryEntropy h₀.1 h₀.2).const_mul (1 - t)).add_const (t * binaryEntropy g₁)
  refine (hFirst.sub hCond).congr_deriv ?_
  unfold entropySlope
  ring

/-- Partial derivative in the second row of the binary auxiliary channel. -/
theorem auxiliaryInfo_hasDerivAt_row₁ (g₀ g₁ t : ℝ)
    (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (h : (1 - t) * g₀ + t * g₁ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun g => auxiliaryInfo g₀ g t)
      (t * (entropySlope ((1 - t) * g₀ + t * g₁) - entropySlope g₁)) g₁ := by
  have hMix : HasDerivAt (fun g => (1 - t) * g₀ + t * g) t g₁ := by
    simpa using ((hasDerivAt_id g₁).const_mul t).const_add ((1 - t) * g₀)
  have hFirst := (hasDerivAt_binaryEntropy h.1 h.2).comp g₁ hMix
  have hCond := ((hasDerivAt_binaryEntropy h₁.1 h₁.2).const_mul t).const_add ((1 - t) * binaryEntropy g₀)
  refine (hFirst.sub hCond).congr_deriv ?_
  unfold entropySlope
  ring

/-- Derivative of the symmetric single auxiliary with respect to its crossover parameter. -/
theorem auxiliaryInfo_hasDerivAt_symmetric (a t : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (h : (1 - t) * a + t * (1 - a) ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun a' => auxiliaryInfo a' (1 - a') t)
      ((1 - 2 * t) * entropySlope ((1 - t) * a + t * (1 - a)) - entropySlope a) a := by
  have hFlip : HasDerivAt (fun a' : ℝ => 1 - a') (-1) a := by
    exact (hasDerivAt_id a).const_sub 1
  have hMix : HasDerivAt (fun a' => (1 - t) * a' + t * (1 - a')) (1 - 2 * t) a := by
    refine (((hasDerivAt_id a).const_mul (1 - t)).add (hFlip.const_mul t)).congr_deriv ?_
    ring
  have hFirst := (hasDerivAt_binaryEntropy h.1 h.2).comp a hMix
  have h := (hFirst.sub (hasDerivAt_binaryEntropy ha.1 ha.2)).congr_deriv
    (show entropySlope ((1 - t) * a + t * (1 - a)) * (1 - 2 * t) - entropySlope a =
      (1 - 2 * t) * entropySlope ((1 - t) * a + t * (1 - a)) - entropySlope a by ring)
  apply h.congr_of_eventuallyEq
  filter_upwards [] with y
  dsimp only [auxiliaryInfo, Function.comp_def, Pi.sub_apply]
  rw [← Known.binaryEntropy_symm y]
  ring

/-- The derivative of the exact BSSC left-receiver curve at a positive interior prior. -/
theorem leftReceiverInfo_hasDerivAt (t : ℝ) (h : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt leftReceiverInfo (leftReceiverSlope t) t := by
  have hMix : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  have hLin := (hasDerivAt_id t).div_const (2 : ℝ)
  have hComp := (hasDerivAt_binaryEntropy hMix.1 hMix.2).comp t hLin
  refine (hComp.sub (hasDerivAt_id t)).congr_deriv ?_
  simp only [leftReceiverSlope, entropySlope, div_eq_mul_inv, one_mul]

/-- The exact four residuals in the one-auxiliary Krawczyk check. The coordinates are
the binary symmetric crossover, the inner tangent, and the two outer contacts. -/
noncomputable def FJStationarity (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := z 0
  let rL := z 1
  let xL := z 2
  let xR := z 3
  let d := fun t => auxiliaryInfo a (1 - a) t - leftReceiverInfo t
  let d' := fun t => auxiliaryPriorSlope a (1 - a) t - leftReceiverSlope t
  let s := d rL / rL
  let L := fun t => -(d t) / 2 + s * t
  let L' := fun t => -(d' t) / 2 + s
  let R := fun t => d t / 2
  let R' := fun t => d' t / 2
  let wL := (xR - 1 / 2) / (xR - xL)
  let wR := (1 / 2 - xL) / (xR - xL)
  let dA := fun t => (1 - 2 * t) * entropySlope ((1 - t) * a + t * (1 - a)) - entropySlope a
  ![d' rL - s, L' xL - R' xR, L' xL * (xR - xL) - (R xR - L xL),
    -wL * dA xL + 2 * wL * (xL / rL) * dA rL + wR * dA xR]

/-- The exact six residuals in the two-auxiliary Krawczyk check at fixed weight. The
coordinates are two input rows, the inner tangent, two outer contacts, and the middle tangent. -/
noncomputable def FGKStationarity (lam : ℝ) (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let g₀ := z 0
  let g₁ := z 1
  let rL := z 2
  let xL := z 3
  let xR := z 4
  let bR := z 5
  let d := fun t => auxiliaryInfo g₀ g₁ t - leftReceiverInfo t
  let d' := fun t => auxiliaryPriorSlope g₀ g₁ t - leftReceiverSlope t
  let s := d rL / rL
  let L := fun t => -((1 - lam) / 2) * d t + s * t
  let L' := fun t => -((1 - lam) / 2) * d' t + s
  let R := fun t => ((1 + lam) / 2) * d t
  let R' := fun t => ((1 + lam) / 2) * d' t
  let B := fun t => ((1 - lam) / 2) * auxiliaryInfo g₀ g₁ (1 - t) - ((1 + lam) / 2) * auxiliaryInfo g₀ g₁ t
  let B' := fun t => -((1 - lam) / 2) * auxiliaryPriorSlope g₀ g₁ (1 - t) -
    ((1 + lam) / 2) * auxiliaryPriorSlope g₀ g₁ t
  let wL := (xR - 1 / 2) / (xR - xL)
  let wR := (1 / 2 - xL) / (xR - xL)
  let uB := 1 / (2 * bR)
  let mass := fun t => (1 - t) * g₀ + t * g₁
  let d₀ := fun t => (1 - t) * (entropySlope (mass t) - entropySlope g₀)
  let d₁ := fun t => t * (entropySlope (mass t) - entropySlope g₁)
  let derivative := fun dG : ℝ → ℝ => -(1 - lam) * wL * dG xL +
    2 * wL * (xL / rL) * dG rL + (1 + lam) * wR * dG xR +
    uB * ((1 - lam) * dG (1 - bR) - (1 + lam) * dG bR)
  ![d' rL - s, L' xL - R' xR, L' xL * (xR - xL) - (R xR - L xL),
    B' bR * bR - B bR, derivative d₀, derivative d₁]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.entropySlope_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_hasDerivAt_row₀,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_hasDerivAt_row₁,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_hasDerivAt_symmetric,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.leftReceiverInfo_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.FJStationarity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.FGKStationarity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
