import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianConditionalLogDet
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorTowers
import Mathlib.Probability.Kernel.CondDistrib
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.JointPush

/-! The conditional source log determinant on the actual joint sample law. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- In any joint experiment with a standard Gaussian source marginal,
finite mutual information makes the posterior log determinant integrable
and bounds its expectation from below. -/
theorem gaussian_joint_expected_logDet_ge_neg_information {B : Type*} [MeasurableSpace B] {k : ℕ}
    (J : Measure (B × (Fin k → ℝ))) [IsProbabilityMeasure J]
    (hSource : J.snd = awgnNoise k 1)
    (hFin : klDiv J (J.fst.prod (awgnNoise k 1)) ≠ ∞) :
    let H := MeasurableSpace.comap (Prod.fst : B × (Fin k → ℝ) → B) inferInstance
    letI : MeasurableSpace (B × (Fin k → ℝ)) := Prod.instMeasurableSpace
    let A := conditionalCrossCovariance J H Prod.snd Prod.snd
    (∀ᵐ p ∂J, (A p).PosDef) ∧ Integrable (fun p => Real.log (A p).det) J ∧
      -2 * (klDiv J (J.fst.prod (awgnNoise k 1))).toReal ≤ ∫ p, Real.log (A p).det ∂J := by
  intro H A
  letI : MeasurableSpace (B × (Fin k → ℝ)) := Prod.instMeasurableSpace
  let K := J.condKernel
  let L (y : B) (i : Fin k) := ∫ x, x i ∂K y
  let Q (y : B) : Matrix (Fin k) (Fin k) ℝ :=
    fun i j => (∫ x, x i * x j ∂K y) - L y i * L y j
  have hJ : J.fst ⊗ₘ K = J := Measure.disintegrate J K
  have hS : MeasurePreserving Prod.snd J (awgnNoise k 1) := ⟨measurable_snd, hSource⟩
  have hF : MeasurePreserving Prod.fst J J.fst := ⟨measurable_fst, rfl⟩
  have hLp (i : Fin k) : MemLp (fun p : B × (Fin k → ℝ) => p.2 i) 2 J := by
    refine (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp measurable_snd).aestronglyMeasurable).mpr ?_
    exact hS.integrable_comp_of_integrable (Bridge.integrable_sq_coord_awgnNoise 1 i)
  have hCondLp (i : Fin k) : ∀ᵐ y ∂J.fst, MemLp (fun x : Fin k → ℝ => x i) 2 (K y) := by
    filter_upwards [(hLp i).integrable_sq.condKernel_ae] with y hy
    exact (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr hy
  have hQ : ∀ᵐ y ∂J.fst, ∀ i j : Fin k,
      Q y i j = cov[fun x : Fin k → ℝ => x i, fun x : Fin k → ℝ => x j; K y] := by
    filter_upwards [ae_all_iff.mpr hCondLp] with y hy i j
    exact (covariance_eq_sub (hy i) (hy j)).symm
  have hLm (i : Fin k) : Measurable (fun y => L y i) := by
    have hCoord : Measurable (fun x : Fin k → ℝ => x i) := measurable_pi_apply i
    exact (hCoord.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hQm (i j : Fin k) : Measurable (fun y => Q y i j) := by
    have hProd : Measurable (fun x : Fin k → ℝ => x i * x j) :=
      (measurable_pi_apply i).mul (measurable_pi_apply j)
    exact (hProd.stronglyMeasurable.integral_kernel (κ := K)).measurable.sub ((hLm i).mul (hLm j))
  have hSource' : (J.fst ⊗ₘ K).snd = awgnNoise k 1 := by rwa [hJ]
  have hFin' : klDiv (J.fst ⊗ₘ K) (J.fst.prod (awgnNoise k 1)) ≠ ∞ := by rwa [hJ]
  obtain ⟨hQPos, hInt, hBound⟩ := gaussian_source_expected_logDet_ge_neg_information
    J.fst K hSource' hFin' hQm hQ
  have hCond : condDistrib (Prod.snd : B × (Fin k → ℝ) → _) Prod.fst J = K := by
    have hKernel (J₁ J₂ : Measure (B × (Fin k → ℝ))) [IsFiniteMeasure J₁]
        [IsFiniteMeasure J₂] (hEq : J₁ = J₂) : J₁.condKernel = J₂.condKernel := by
      subst J₂
      rfl
    unfold condDistrib K
    apply hKernel
    change J.map id = J
    exact Measure.map_id
  have hCE {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) (hfi : Integrable (f ∘ Prod.snd) J) :
      J[f ∘ Prod.snd | H] =ᵐ[J] fun q => ∫ x, f x ∂K q.1 := by
    have h := condExp_ae_eq_integral_condDistrib (μ := J) (Y := Prod.snd)
      (X := Prod.fst) measurable_fst measurable_snd.aemeasurable hf.stronglyMeasurable hfi
    rw [hCond] at h
    exact h
  have hEq : A =ᵐ[J] Q ∘ Prod.fst := by
    have hEntry (i j : Fin k) : ∀ᵐ p ∂J, A p i j = Q p.1 i j := by
      have hi := hCE (measurable_pi_apply i) ((hLp i).integrable (by norm_num))
      have hj := hCE (measurable_pi_apply j) ((hLp j).integrable (by norm_num))
      have hij := hCE ((measurable_pi_apply i).mul (measurable_pi_apply j))
        ((hLp i).integrable_mul (hLp j))
      filter_upwards [hi, hj, hij] with p h₁ h₂ h₃
      exact congrArg₂ (· - ·) h₃ (congrArg₂ (· * ·) h₁ h₂)
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with p hp
    exact Matrix.ext hp
  have hLogEq : (fun p => Real.log (A p).det) =ᵐ[J] fun p => Real.log (Q p.1).det :=
    hEq.mono fun _ hp => congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => Real.log M.det) hp
  have hAPos : ∀ᵐ p ∂J, (A p).PosDef := by
    filter_upwards [hEq, hF.quasiMeasurePreserving.ae hQPos] with p hp hPos
    exact hp.symm ▸ hPos
  refine ⟨hAPos, (hF.integrable_comp_of_integrable hInt).congr hLogEq.symm, ?_⟩
  rw [integral_congr_ae hLogEq,
    ← integral_map hF.aemeasurable hInt.aestronglyMeasurable, hF.map_eq]
  simpa only [hJ] using hBound

/-- The information budget (k/2) log(1/d) yields the normalized lower
bound log d used in the projected variance comparisons. -/
theorem gaussian_joint_expected_logDet_ge_of_information_limit {B : Type*} [MeasurableSpace B]
    {k : ℕ} (hk : 0 < k) (J : Measure (B × (Fin k → ℝ))) [IsProbabilityMeasure J]
    (hSource : J.snd = awgnNoise k 1) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hInfo : klDiv J (J.fst.prod (awgnNoise k 1)) ≤
      ENNReal.ofReal ((k : ℝ) / 2 * Real.log (1 / d))) :
    let H := MeasurableSpace.comap (Prod.fst : B × (Fin k → ℝ) → B) inferInstance
    letI : MeasurableSpace (B × (Fin k → ℝ)) := Prod.instMeasurableSpace
    let A := conditionalCrossCovariance J H Prod.snd Prod.snd
    (∀ᵐ p ∂J, (A p).PosDef) ∧ Integrable (fun p => Real.log (A p).det) J ∧
      Real.log d ≤ (∫ p, Real.log (A p).det ∂J) / (k : ℝ) := by
  intro H A
  have hFin := (hInfo.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hPos, hInt, hLower⟩ := gaussian_joint_expected_logDet_ge_neg_information J hSource hFin
  have hNN : 0 ≤ (k : ℝ) / 2 * Real.log (1 / d) :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hd).mpr hd₁))
  have hI := ENNReal.toReal_mono ENNReal.ofReal_ne_top hInfo
  rw [ENNReal.toReal_ofReal hNN, Real.log_div one_ne_zero hd.ne', Real.log_one, zero_sub] at hI
  refine ⟨hPos, hInt, (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr ?_⟩
  linarith only [hLower, hI]

/-- Pull back the Gaussian log-determinant comparison through the actual
source and observation readings on an arbitrary code sample. -/
theorem gaussian_sourcePosterior_logDet_ge_of_information_limit {Ω B : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace B] {k : ℕ} (hk : 0 < k)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Ω → Fin k → ℝ} {Y : Ω → B} (hS : MeasurePreserving S μ (awgnNoise k 1)) (hY : Measurable Y)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hInfo : let J := μ.map (fun ω => (S ω, Y ω))
      klDiv J (J.fst.prod J.snd) ≤ ENNReal.ofReal ((k : ℝ) / 2 * Real.log (1 / d))) :
    let H := MeasurableSpace.comap Y inferInstance
    letI : MeasurableSpace Ω := mΩ
    let A := conditionalCrossCovariance μ H S S
    (∀ᵐ ω ∂μ, (A ω).PosDef) ∧ Integrable (fun ω => Real.log (A ω).det) μ ∧
      Real.log d ≤ (∫ ω, Real.log (A ω).det ∂μ) / (k : ℝ) := by
  intro H A
  letI : MeasurableSpace Ω := mΩ
  let U (ω : Ω) := (S ω, Y ω)
  let W (ω : Ω) := (Y ω, S ω)
  let J := μ.map U
  let e : ((Fin k → ℝ) × B) ≃ᵐ (B × (Fin k → ℝ)) := MeasurableEquiv.prodComm
  let L := J.map e
  have hU : Measurable U := hS.measurable.prodMk hY
  have hW : MeasurePreserving W μ L := by
    refine ⟨hY.prodMk hS.measurable, ?_⟩
    unfold L J
    rw [Measure.map_map e.measurable hU]
    rfl
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hSource : J.fst = awgnNoise k 1 := by
    unfold J Measure.fst
    rw [Measure.map_map measurable_fst hU]
    exact hS.map_eq
  have hLS : L.snd = awgnNoise k 1 := by
    change (J.map Prod.swap).snd = _
    rwa [Measure.snd_map_swap]
  have hIL : klDiv L (L.fst.prod (awgnNoise k 1)) ≤ ENNReal.ofReal ((k : ℝ) / 2 * Real.log (1 / d)) := by
    have hRel : klDiv L (L.fst.prod (awgnNoise k 1)) = klDiv J (J.fst.prod J.snd) := by
      have hSwap : L.fst = J.snd := Measure.fst_map_swap
      rw [hSwap, ← hSource, ← Measure.prod_swap]
      exact GaussianDhtAffineBridge.klDiv_map_measurableEquiv J (J.fst.prod J.snd) e
    rw [hRel]
    exact hInfo
  obtain ⟨hLP, hLI, hLdet⟩ := gaussian_joint_expected_logDet_ge_of_information_limit hk L hLS hd hd₁ hIL
  let σ := MeasurableSpace.comap (Prod.fst : B × (Fin k → ℝ) → B) inferInstance
  letI : MeasurableSpace (B × (Fin k → ℝ)) := Prod.instMeasurableSpace
  let C := conditionalCrossCovariance L σ Prod.snd Prod.snd
  have hSnd : MeasurePreserving Prod.snd L (awgnNoise k 1) := ⟨measurable_snd, hLS⟩
  have hSLp (i : Fin k) : MemLp (fun p => p.2 i) 2 L :=
    ((memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr
      (Bridge.integrable_sq_coord_awgnNoise 1 i)).comp_measurePreserving hSnd
  have hCov := conditionalCrossCovariance_comp hW measurable_fst.comap_le
    (U := Prod.snd) (V := Prod.snd) hSLp hSLp
  have hSigma : σ.comap W = H := by
    unfold σ
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hSigma] at hCov
  have hAeq : A =ᵐ[μ] C ∘ W := hCov
  have hApos : ∀ᵐ ω ∂μ, (A ω).PosDef := by
    filter_upwards [hAeq, hW.quasiMeasurePreserving.ae hLP] with ω hω hPω
    exact hω.symm ▸ hPω
  have hLogEq : (fun ω => Real.log (A ω).det) =ᵐ[μ] fun ω => Real.log (C (W ω)).det :=
    hAeq.mono fun _ hω => congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => Real.log M.det) hω
  refine ⟨hApos, (hW.integrable_comp_of_integrable hLI).congr hLogEq.symm, ?_⟩
  have hMeas : AEStronglyMeasurable (fun z => Real.log (C z).det) (μ.map W) :=
    hW.map_eq.symm ▸ hLI.aestronglyMeasurable
  rw [integral_congr_ae hLogEq, ← integral_map hW.measurable.aemeasurable hMeas, hW.map_eq]
  exact hLdet

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
