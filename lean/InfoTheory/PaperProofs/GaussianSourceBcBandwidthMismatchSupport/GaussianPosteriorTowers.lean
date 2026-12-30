import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDegradation

/-! Conditional covariance under observation pullbacks and independent garbling. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- An intermediate observation which refines the original one and uses only
its information and independent fresh noise has the original conditional means. -/
theorem condExp_intermediate_prod_fst {A B : Type*} [mA : MeasurableSpace A]
    [mB : MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [IsFiniteMeasure μ] [IsProbabilityMeasure ν] {m : MeasurableSpace A}
    {J : MeasurableSpace (A × B)} (hm : m ≤ mA)
    (hBase : m.comap Prod.fst ≤ J) (hTop : J ≤ m.prod mB)
    {f : A → ℝ} (hf : Integrable f μ) :
    letI : MeasurableSpace A := mA
    letI : MeasurableSpace (A × B) := @Prod.instMeasurableSpace A B mA mB
    let joint := μ.prod ν
    joint[f ∘ Prod.fst | J] =ᵐ[joint] μ[f | m] ∘ Prod.fst := by
  letI : MeasurableSpace A := mA
  letI : MeasurableSpace (A × B) := @Prod.instMeasurableSpace A B mA mB
  let joint := μ.prod ν
  have hFull : m.prod mB ≤ inferInstanceAs (MeasurableSpace (A × B)) :=
    MeasurableSpace.prod_mono hm le_rfl
  have hFirst : @Measurable (A × B) A J m Prod.fst := Measurable.of_comap_le hBase
  have hCond : Integrable (μ[f | m]) μ := integrable_condExp
  calc
    joint[f ∘ Prod.fst | J] =ᵐ[joint]
        joint[joint[f ∘ Prod.fst | m.prod mB] | J] :=
      (condExp_condExp_of_le hTop hFull).symm
    _ =ᵐ[joint] joint[μ[f | m] ∘ Prod.fst | J] :=
      condExp_congr_ae (condExp_prod_fst hm hf)
    _ =ᵐ[joint] μ[f | m] ∘ Prod.fst :=
      .of_eq (condExp_of_stronglyMeasurable (hTop.trans hFull)
        (stronglyMeasurable_condExp.comp_measurable hFirst) (hCond.comp_fst ν))

/-- Conditional covariance transforms with a probability-preserving pullback. -/
theorem conditionalCrossCovariance_comp {A B ι κ : Type*} [mA : MeasurableSpace A]
    [mB : MeasurableSpace B] [Fintype ι] [Fintype κ]
    {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : A → B} (hf : MeasurePreserving f μ ν) {m : MeasurableSpace B} (hm : m ≤ mB)
    {U : B → ι → ℝ} {V : B → κ → ℝ}
    (hU : ∀ i, MemLp (fun b => U b i) 2 ν) (hV : ∀ j, MemLp (fun b => V b j) 2 ν) :
    letI : MeasurableSpace B := mB
    conditionalCrossCovariance μ (m.comap f) (U ∘ f) (V ∘ f) =ᵐ[μ]
      conditionalCrossCovariance ν m U V ∘ f := by
  letI : MeasurableSpace B := mB
  have hEntry (i : ι) (j : κ) : ∀ᵐ a ∂μ,
      conditionalCrossCovariance μ (m.comap f) (U ∘ f) (V ∘ f) a i j =
        conditionalCrossCovariance ν m U V (f a) i j := by
    filter_upwards [condExp_comp_of_measurePreserving hf hm ((hU i).integrable (by norm_num)),
      condExp_comp_of_measurePreserving hf hm ((hV j).integrable (by norm_num)),
      condExp_comp_of_measurePreserving hf hm ((hU i).integrable_mul (hV j))] with a hu hv huv
    exact congrArg₂ (· - ·) huv (congrArg₂ (· * ·) hu hv)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with a ha
  ext i j
  exact ha i j

/-- The covariance given a refinement by independently generated observations
is the covariance given the original observation, pulled back by projection. -/
theorem conditionalCrossCovariance_intermediate_prod_fst
    {A B ι κ : Type*} [mA : MeasurableSpace A] [mB : MeasurableSpace B] [Fintype ι] [Fintype κ]
    {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {m : MeasurableSpace A} {J : MeasurableSpace (A × B)} (hm : m ≤ mA)
    (hBase : m.comap Prod.fst ≤ J) (hTop : J ≤ m.prod mB)
    {U : A → ι → ℝ} {V : A → κ → ℝ}
    (hU : ∀ i, MemLp (fun a => U a i) 2 μ) (hV : ∀ j, MemLp (fun a => V a j) 2 μ) :
    letI : MeasurableSpace A := mA
    letI : MeasurableSpace (A × B) := @Prod.instMeasurableSpace A B mA mB
    conditionalCrossCovariance (μ.prod ν) J (U ∘ Prod.fst) (V ∘ Prod.fst) =ᵐ[μ.prod ν]
      conditionalCrossCovariance μ m U V ∘ Prod.fst := by
  letI : MeasurableSpace A := mA
  letI : MeasurableSpace (A × B) := @Prod.instMeasurableSpace A B mA mB
  have hEntry (i : ι) (j : κ) : ∀ᵐ p ∂(μ.prod ν),
      conditionalCrossCovariance (μ.prod ν) J (U ∘ Prod.fst) (V ∘ Prod.fst) p i j =
        conditionalCrossCovariance μ m U V p.1 i j := by
    filter_upwards [condExp_intermediate_prod_fst hm hBase hTop ((hU i).integrable (by norm_num)),
      condExp_intermediate_prod_fst hm hBase hTop ((hV j).integrable (by norm_num)),
      condExp_intermediate_prod_fst hm hBase hTop ((hU i).integrable_mul (hV j))] with p hu hv huv
    exact congrArg₂ (· - ·) huv (congrArg₂ (· * ·) hu hv)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with p hp
  ext i j
  exact hp i j

/-- A scalar conditioning-observable channel coordinate can be paired with the
posterior source mean without changing its covariance at smaller information. -/
theorem conditionalCrossCovariance_of_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {H J : MeasurableSpace Ω}
    (hHJ : H ≤ J) (hJ : J ≤ mΩ) {U V : Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hVm : StronglyMeasurable[J] V) :
    letI : MeasurableSpace Ω := mΩ
    (μ[μ[U | J] * V | H] - μ[μ[U | J] | H] * μ[V | H]) =ᵐ[μ]
      μ[U * V | H] - μ[U | H] * μ[V | H] := by
  letI : MeasurableSpace Ω := mΩ
  have hUV := hU.integrable_mul hV
  have hProd : μ[U * V | J] =ᵐ[μ] μ[U | J] * V :=
    condExp_mul_of_stronglyMeasurable_right hVm hUV (hU.integrable (by norm_num))
  have hProdH : μ[μ[U | J] * V | H] =ᵐ[μ] μ[U * V | H] :=
    (condExp_congr_ae hProd.symm).trans (condExp_condExp_of_le hHJ hJ)
  filter_upwards [hProdH, condExp_condExp_of_le (μ := μ) (f := U) hHJ hJ] with ω hp hu
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [hp, hu]

/-- Conditional means of the coordinates of a finite vector. -/
def conditionalVectorMean {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (J : MeasurableSpace Ω) (U : Ω → ι → ℝ) (ω : Ω) (i : ι) : ℝ :=
  μ[fun y => U y i | J] ω

/-- Conditional expectations of the entries of a finite matrix. -/
def conditionalMatrixMean {Ω ι κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : MeasurableSpace Ω) (M : Ω → Matrix ι κ ℝ)
    (ω : Ω) : Matrix ι κ ℝ :=
  fun i j => μ[fun y => M y i j | H] ω

/-- Total covariance for finite vectors, retaining the actual conditional
means and conditionally averaged posterior covariance. -/
theorem conditionalCrossCovariance_total_matrix {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H J : MeasurableSpace Ω} (hHJ : H ≤ J) (hJ : J ≤ mΩ)
    {U : Ω → ι → ℝ} {V : Ω → κ → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ) :
    letI : MeasurableSpace Ω := mΩ
    conditionalCrossCovariance μ H U V =ᵐ[μ] fun ω =>
      conditionalMatrixMean μ H (conditionalCrossCovariance μ J U V) ω +
      conditionalCrossCovariance μ H (conditionalVectorMean μ J U) (conditionalVectorMean μ J V) ω := by
  letI : MeasurableSpace Ω := mΩ
  have hEntry (i : ι) (j : κ) : ∀ᵐ ω ∂μ,
      conditionalCrossCovariance μ H U V ω i j =
        conditionalMatrixMean μ H (conditionalCrossCovariance μ J U V) ω i j +
        conditionalCrossCovariance μ H (conditionalVectorMean μ J U)
          (conditionalVectorMean μ J V) ω i j := by
    have hu := (hU i).condExp (m := J) (by norm_num)
    have hv := (hV j).condExp (m := J) (by norm_num)
    exact conditionalCovariance_total hHJ hJ _ _ (hu.integrable_mul hv)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with ω hω
  ext i j
  exact hω i j

/-- A source covariance dominates the conditional average of a more
informative posterior covariance in the positive-semidefinite order. -/
theorem conditionalCovariance_sub_mean_posSemidef {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H J : MeasurableSpace Ω} (hHJ : H ≤ J) (hJ : J ≤ mΩ)
    {U : Ω → ι → ℝ} (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) :
    letI : MeasurableSpace Ω := mΩ
    ∀ᵐ ω ∂μ, (conditionalCrossCovariance μ H U U ω -
      conditionalMatrixMean μ H (conditionalCrossCovariance μ J U U) ω).PosSemidef := by
  letI : MeasurableSpace Ω := mΩ
  have hMean (i : ι) : MemLp (fun ω => conditionalVectorMean μ J U ω i) 2 μ :=
    (hU i).condExp (by norm_num)
  filter_upwards [conditionalCrossCovariance_total_matrix hHJ hJ hU hU,
    conditionalCovariance_posSemidef (hHJ.trans hJ) hMean] with ω hTotal hPsd
  rw [hTotal, add_sub_cancel_left]
  exact hPsd

/-- The block with the covariance of the refined posterior mean has the
original cross-covariance against an observable second vector. -/
theorem conditionalCrossCovariance_posterior_block_posSemidef
    {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {H J : MeasurableSpace Ω}
    (hHJ : H ≤ J) (hJ : J ≤ mΩ) {U : Ω → ι → ℝ} {V : Ω → κ → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ)
    (hVm : ∀ j, StronglyMeasurable[J] (fun ω => V ω j)) :
    letI : MeasurableSpace Ω := mΩ
    ∀ᵐ ω ∂μ, (Matrix.fromBlocks
      (conditionalCrossCovariance μ H U U ω -
        conditionalMatrixMean μ H (conditionalCrossCovariance μ J U U) ω)
      (conditionalCrossCovariance μ H U V ω)
      (conditionalCrossCovariance μ H U V ω)ᵀ
      (conditionalCrossCovariance μ H V V ω)).PosSemidef := by
  letI : MeasurableSpace Ω := mΩ
  let M := conditionalVectorMean μ J U
  let UV (ω : Ω) : ι ⊕ κ → ℝ := Sum.elim (M ω) (V ω)
  have hUV (r : ι ⊕ κ) : MemLp (fun ω => UV ω r) 2 μ := by
    rcases r with i | j
    · exact (hU i).condExp (by norm_num)
    · exact hV j
  have hCross (i : ι) (j : κ) : ∀ᵐ ω ∂μ,
      conditionalCrossCovariance μ H M V ω i j = conditionalCrossCovariance μ H U V ω i j :=
    conditionalCrossCovariance_of_condExp hHJ hJ (hU i) (hV j) (hVm j)
  filter_upwards [conditionalCrossCovariance_total_matrix hHJ hJ hU hU,
    conditionalCovariance_posSemidef (hHJ.trans hJ) hUV,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hCross i)] with ω hTotal hPsd hCrossω
  rw [hTotal, add_sub_cancel_left]
  convert hPsd using 1
  ext (i | i) (j | j)
  · rfl
  · exact (hCrossω i j).symm
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, ← hCrossω j i]
    unfold conditionalCrossCovariance
    dsimp [UV]
    rw [show (fun y : Ω => M y j * V y i) = (fun y => V y i * M y j) from
      funext fun y => mul_comm _ _]
    ring
  · rfl

/-- The garbled observations are measurable using the weak observations and
the fresh Gaussian block. -/
theorem degradedSnrObservation_comap_le_prod {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t w s : ℝ) :
    MeasurableSpace.comap (degradedSnrObservation (code := code) t w s) inferInstance ≤
      (dualSnrSigma code t w).prod (inferInstanceAs (MeasurableSpace (Fin n → ℝ))) := by
  let H := dualSnrSigma code t w
  let W : MeasurableSpace (Fin n → ℝ) := inferInstance
  have hWeak : @Measurable (DualSnrSample code) ((Fin k → ℝ) × (Fin n → ℝ))
      H inferInstance (dualSnrObservation (code := code) t w) := Measurable.of_comap_le le_rfl
  have hRead : @Measurable (DegradedSnrSample code) ((Fin k → ℝ) × (Fin n → ℝ))
      (H.prod W) inferInstance (dualSnrObservation (code := code) t w ∘ Prod.fst) :=
    hWeak.comp (@measurable_fst _ _ H W)
  have hFresh : @Measurable (DegradedSnrSample code) (Fin n → ℝ)
      (H.prod W) W Prod.snd := @measurable_snd _ _ H W
  have hMix : Measurable (mixedDegradationNoise (n := n) w s) := by
    unfold mixedDegradationNoise
    fun_prop
  exact ((measurable_fst.comp hRead).prodMk
    (hMix.comp ((measurable_snd.comp hRead).prodMk hFresh))).comap_le

/-- On the actual degraded coupling, the source covariance at `s` dominates
the garbled conditional average of the posterior covariance at `w`. -/
theorem dualSnrSourceCovariance_degraded_posSemidef {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) {w s : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) (hsw : s ≤ w) :
    let H := MeasurableSpace.comap (degradedSnrObservation (code := code) t w s) inferInstance
    letI : MeasurableSpace (DegradedSnrSample code) := @Prod.instMeasurableSpace
      (DualSnrSample code) (Fin n → ℝ)
      (@Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance)
      inferInstance
    ∀ᵐ ω ∂degradedSnrMeasure code,
      (dualSnrSourceCovariance code t s (mixDegradedSnrSample w s ω) -
        conditionalMatrixMean (degradedSnrMeasure code) H
          (dualSnrSourceCovariance code t w ∘ Prod.fst) ω).PosSemidef := by
  intro H
  let M := dualSnrSigma code t w
  let J := M.comap (Prod.fst : DegradedSnrSample code → DualSnrSample code) ⊔ H
  let W : MeasurableSpace (Fin n → ℝ) := inferInstance
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  letI mΩ : MeasurableSpace (DegradedSnrSample code) := @Prod.instMeasurableSpace
    (DualSnrSample code) (Fin n → ℝ) inferInstance W
  let μ := degradedSnrMeasure code
  let S := code.S ∘ (Prod.fst : DualSnrSample code → code.Ω)
  have hM : M ≤ inferInstanceAs (MeasurableSpace (DualSnrSample code)) := dualSnrSigma_le code t w
  have hTop : J ≤ M.prod W := sup_le (@measurable_fst _ _ M W).comap_le
    (degradedSnrObservation_comap_le_prod code t w s)
  have hJ : J ≤ mΩ := hTop.trans (MeasurableSpace.prod_mono hM le_rfl)
  have hH : H ≤ J := le_sup_right
  have hS (i : Fin k) : MemLp (fun ω => S ω i) 2 (dualSnrMeasure code) :=
    (memLp_coord_of_integrable_vecNormSq code.S_meas code.S_sq_int i).comp_measurePreserving
      (dualSnrMeasure_preserving_fst code)
  have hS' (i : Fin k) : MemLp (fun ω : DegradedSnrSample code => S ω.1 i) 2 μ :=
    (hS i).comp_measurePreserving measurePreserving_fst
  have hCond : conditionalCrossCovariance μ J (S ∘ Prod.fst) (S ∘ Prod.fst) =ᵐ[μ]
      dualSnrSourceCovariance code t w ∘ Prod.fst :=
    conditionalCrossCovariance_intermediate_prod_fst hM le_sup_left hTop hS hS
  have hCondMean : conditionalMatrixMean μ H
      (conditionalCrossCovariance μ J (S ∘ Prod.fst) (S ∘ Prod.fst)) =ᵐ[μ]
        conditionalMatrixMean μ H (dualSnrSourceCovariance code t w ∘ Prod.fst) := by
    have hEntry (i j : Fin k) : ∀ᵐ ω ∂μ,
        conditionalMatrixMean μ H (conditionalCrossCovariance μ J (S ∘ Prod.fst) (S ∘ Prod.fst)) ω i j =
          conditionalMatrixMean μ H (dualSnrSourceCovariance code t w ∘ Prod.fst) ω i j :=
      condExp_congr_ae (hCond.mono fun ω hω => congrFun (congrFun hω i) j)
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with ω hω
    ext i j
    exact hω i j
  have hCov := conditionalCrossCovariance_comp (mixDegradedSnrSample_preserving code hw hs hsw)
    (dualSnrSigma_le code t s) hS hS
  have hSigma : (dualSnrSigma code t s).comap (mixDegradedSnrSample w s) = H := by
    unfold dualSnrSigma
    rw [MeasurableSpace.comap_comp, degradedSnrObservation_eq code t hw hs]
  rw [hSigma] at hCov
  filter_upwards [conditionalCovariance_sub_mean_posSemidef hH hJ hS', hCov, hCondMean] with
    ω hPsd hCovω hMeanω
  have hCovEq : conditionalCrossCovariance μ H (S ∘ Prod.fst) (S ∘ Prod.fst) ω =
      dualSnrSourceCovariance code t s (mixDegradedSnrSample w s ω) := hCovω
  change (conditionalCrossCovariance μ H (S ∘ Prod.fst) (S ∘ Prod.fst) ω -
    conditionalMatrixMean μ H (conditionalCrossCovariance μ J (S ∘ Prod.fst) (S ∘ Prod.fst)) ω).PosSemidef at hPsd
  rw [hMeanω, hCovEq] at hPsd
  exact hPsd

/-- The code and source observation noise, without the independent noise of
the channel auxiliary observation. -/
abbrev StrongSnrSample {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) := code.Ω × (Fin k → ℝ)

/-- The two variables used by the strong posterior, namely `T_t` and `G`. -/
def strongSnrObservation {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) (ω : StrongSnrSample code) :
    (Fin k → ℝ) × (Fin n → ℝ) :=
  (fun i => Real.sqrt t * code.S ω.1 i + ω.2 i,
   fun j => (code.X ω.1 j + code.Z 0 ω.1 j) / Real.sqrt (P + N1))

theorem strongSnrObservation_measurable {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) :
    Measurable (strongSnrObservation code t) := by
  unfold strongSnrObservation
  exact (measurable_pi_iff.mpr fun i =>
    (measurable_const.mul ((measurable_pi_apply i).comp (code.S_meas.comp measurable_fst))).add
      ((measurable_pi_apply i).comp measurable_snd)).prodMk
    (measurable_pi_iff.mpr fun j =>
      ((((measurable_pi_apply j).comp (code.X_meas.comp measurable_fst)).add
        ((measurable_pi_apply j).comp ((code.Z_meas 0).comp measurable_fst))).div_const _))

/-- The exact posterior covariance of the source given `(T_t, G)`. -/
def strongSnrSourceCovariance {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ) :
    StrongSnrSample code → Matrix (Fin k) (Fin k) ℝ :=
  conditionalCrossCovariance (code.prob.prod (awgnNoise k 1))
    (MeasurableSpace.comap (strongSnrObservation code t) inferInstance)
    (code.S ∘ Prod.fst) (code.S ∘ Prod.fst)

/-- Strong-posterior covariance on the canonical dual-SNR sample. -/
def dualSnrStrongPosteriorCovariance {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t : ℝ)
    (ω : DualSnrSample code) : Matrix (Fin k) (Fin k) ℝ :=
  strongSnrSourceCovariance code t (ω.1, ω.2.1)

/-- Total covariance with the actual strong posterior gives the compression
proof's positive-semidefinite block with `F = A − E[A₁ | H]`. -/
theorem dualSnrStrongPosteriorCovariance_block_posSemidef {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) :
    ∀ᵐ ω ∂dualSnrMeasure code, (Matrix.fromBlocks
      (dualSnrSourceCovariance code t s ω - conditionalMatrixMean (dualSnrMeasure code)
        (dualSnrSigma code t s) (dualSnrStrongPosteriorCovariance code t) ω)
      (dualSnrCrossCovariance code t s ω) (dualSnrCrossCovariance code t s ω)ᵀ
      (dualSnrChannelCovariance code t s ω)).PosSemidef := by
  let q := code.prob.prod (awgnNoise k 1)
  let ν := awgnNoise n 1
  let r := q.prod ν
  let μ := dualSnrMeasure code
  let hAssoc := (measurePreserving_prodAssoc code.prob (awgnNoise k 1) ν).symm
  let f : DualSnrSample code → StrongSnrSample code × (Fin n → ℝ) := MeasurableEquiv.prodAssoc.symm
  let h := dualSnrSigma code t s
  let m := MeasurableSpace.comap (strongSnrObservation code t) inferInstance
  let W : MeasurableSpace (Fin n → ℝ) := inferInstance
  let j := m.prod W
  let J := j.comap f
  letI : MeasurableSpace (StrongSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω (Fin k → ℝ) code.mΩ inferInstance
  letI : MeasurableSpace (StrongSnrSample code × (Fin n → ℝ)) :=
    @Prod.instMeasurableSpace (StrongSnrSample code) (Fin n → ℝ) inferInstance W
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hm : m ≤ inferInstanceAs (MeasurableSpace (StrongSnrSample code)) :=
    (strongSnrObservation_measurable code t).comap_le
  have hj : j ≤ inferInstanceAs (MeasurableSpace (StrongSnrSample code × (Fin n → ℝ))) :=
    MeasurableSpace.prod_mono hm le_rfl
  have hJ : J ≤ inferInstanceAs (MeasurableSpace (DualSnrSample code)) :=
    (MeasurableSpace.comap_mono hj).trans hAssoc.measurable.comap_le
  have hF : @Measurable (DualSnrSample code) (StrongSnrSample code × (Fin n → ℝ)) J j f :=
    Measurable.of_comap_le le_rfl
  have hStrong : @Measurable (StrongSnrSample code) ((Fin k → ℝ) × (Fin n → ℝ))
      m inferInstance (strongSnrObservation code t) := Measurable.of_comap_le le_rfl
  have hRead := hStrong.comp ((@measurable_fst _ _ m W).comp hF)
  have hFresh := (@measurable_snd _ _ m W).comp hF
  have hG := measurable_snd.comp hRead
  have hObs : @Measurable (DualSnrSample code) ((Fin k → ℝ) × (Fin n → ℝ))
      J inferInstance (dualSnrObservation (code := code) t s) := by
    letI : MeasurableSpace (DualSnrSample code) := J
    exact (measurable_fst.comp hRead).prodMk (measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp hG).const_mul _ |>.add ((measurable_pi_apply i).comp hFresh))
  have hH : h ≤ J := hObs.comap_le
  let S := code.S ∘ (Prod.fst : DualSnrSample code → code.Ω)
  let S₀ := code.S ∘ (Prod.fst : StrongSnrSample code → code.Ω)
  have hS₀ (i : Fin k) : MemLp (fun ω => S₀ ω i) 2 q :=
    (memLp_coord_of_integrable_vecNormSq code.S_meas code.S_sq_int i).comp_measurePreserving
      measurePreserving_fst
  have hS' (i : Fin k) : MemLp (fun ω => (S₀ ∘ Prod.fst) ω i) 2 r :=
    (hS₀ i).comp_measurePreserving measurePreserving_fst
  have hS (i : Fin k) : MemLp (fun ω => S ω i) 2 μ :=
    (hS' i).comp_measurePreserving hAssoc
  have hGm (j : Fin n) : StronglyMeasurable[J]
      (fun ω => dualSnrStrongOutput (code := code) ω j) :=
    ((measurable_pi_apply j).comp hG).stronglyMeasurable
  have hCov : conditionalCrossCovariance μ J S S =ᵐ[μ]
      dualSnrStrongPosteriorCovariance code t := by
    refine (conditionalCrossCovariance_comp hAssoc hj hS' hS').trans ?_
    have hDrop : conditionalCrossCovariance r j (S₀ ∘ Prod.fst) (S₀ ∘ Prod.fst) =ᵐ[r]
        strongSnrSourceCovariance code t ∘ Prod.fst :=
      conditionalCrossCovariance_intermediate_prod_fst hm (@measurable_fst _ _ m W).comap_le
        le_rfl hS₀ hS₀
    exact hAssoc.quasiMeasurePreserving.ae_eq_comp hDrop
  have hMean : conditionalMatrixMean μ h (conditionalCrossCovariance μ J S S) =ᵐ[μ]
      conditionalMatrixMean μ h (dualSnrStrongPosteriorCovariance code t) := by
    have hEntry (i j : Fin k) : ∀ᵐ ω ∂μ,
        conditionalMatrixMean μ h (conditionalCrossCovariance μ J S S) ω i j =
          conditionalMatrixMean μ h (dualSnrStrongPosteriorCovariance code t) ω i j :=
      condExp_congr_ae (hCov.mono fun ω hω => congrFun (congrFun hω i) j)
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with ω hω
    ext i j
    exact hω i j
  filter_upwards [conditionalCrossCovariance_posterior_block_posSemidef hH hJ hS
    (dualSnrStrongOutput_memLp code) hGm, hMean] with ω hPsd hMeanω
  rw [hMeanω] at hPsd
  exact hPsd

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
