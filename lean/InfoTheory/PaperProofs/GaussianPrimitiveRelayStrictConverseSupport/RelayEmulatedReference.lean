import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePosteriorKL
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.SyntheticAndTrial
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationDensity

/-! Gaussian reference disintegration for the emulated relay channel. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

set_option maxHeartbeats 450000 in
/-- Integrating against the shifted Gaussian kernel uses the translated density
on the Lebesgue reference measure. -/
theorem gaussianProbeKernel_lintegral {O : Type*} [MeasurableSpace O] {n : ℕ}
    {m : O → V n} (hm : Measurable m) (v : ℝ) (a : O)
    {g : V n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂(gaussianProbeKernel m v a)) =
      ∫⁻ z, g z * ENNReal.ofReal (gd v (z - m a)) := by
  let D (o : O) (z : V n) := ENNReal.ofReal (gd v (z - m o))
  have hDensity : Measurable (Function.uncurry D) :=
    ((measurable_gd v).comp (measurable_snd.sub (hm.comp measurable_fst))).ennreal_ofReal
  let K := Kernel.const O (volume : Measure (V n))
  have hInt : (∫⁻ z, g z ∂(K.withDensity D a)) = ∫⁻ z, D a z * g z ∂(K a) :=
    Kernel.lintegral_withDensity (f := D) K hDensity a hg
  change (∫⁻ z, g z ∂(K.withDensity D a)) = ∫⁻ z, g z * D a z
  change (∫⁻ z, g z ∂(K.withDensity D a)) = ∫⁻ z, D a z * g z ∂(Kernel.const O volume a) at hInt
  rw [Kernel.const_apply] at hInt
  exact hInt.trans (lintegral_congr fun z => mul_comm (D a z) (g z))

/-- Positive variance gives a probability kernel. -/
theorem gaussianProbeKernel_isMarkov {O : Type*} [MeasurableSpace O] {n : ℕ}
    {m : O → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v) :
    IsMarkovKernel (gaussianProbeKernel m v) := by
  refine ⟨fun a => ⟨?_⟩⟩
  rw [← lintegral_one, gaussianProbeKernel_lintegral hm v a measurable_const]
  simpa only [one_mul] using lintegral_shifted_gd (m a) hv

/-- The conditional law of the emulated pair can be sampled in either order.
The second form gives the exact Gaussian posterior after observing the
synthetic output. -/
theorem relayEmulated_reference_swap {F : Type*} [MeasurableSpace F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] {X m : F → V n}
    (hX : Measurable X) (hm : Measurable m) (S : ℝ) {d w : ℝ}
    (hd : 0 < d) (hw : 0 < w) :
    let q := d + w
    let θ (f : F) := m f - (d * Real.sqrt S) • X f
    let ζ := gaussianProbeKernel m d
    let γ := gaussianProbeKernel (fun p : F × V n => p.2 + (w * Real.sqrt S) • X p.1) w
    let ν := gaussianProbeKernel (fun f => m f + (w * Real.sqrt S) • X f) q
    let χ := gaussianProbeKernel (fun p : F × V n =>
      (d / q) • p.2 + (w / q) • θ p.1) (d * w / q)
    (((ρ ⊗ₘ ζ) ⊗ₘ γ).map (fun p => ((p.1.1, p.2), p.1.2))) = (ρ ⊗ₘ ν) ⊗ₘ χ := by
  let q := d + w
  let θ (f : F) := m f - (d * Real.sqrt S) • X f
  let b₀ (p : F × V n) := p.2 + (w * Real.sqrt S) • X p.1
  let b₁ (f : F) := m f + (w * Real.sqrt S) • X f
  let z₁ (p : F × V n) := (d / q) • p.2 + (w / q) • θ p.1
  let ζ := gaussianProbeKernel m d
  let γ := gaussianProbeKernel b₀ w
  let ν := gaussianProbeKernel b₁ q
  let χ := gaussianProbeKernel z₁ (d * w / q)
  let T (p : (F × V n) × V n) := ((p.1.1, p.2), p.1.2)
  have hb₀ : Measurable b₀ := measurable_snd.add
    ((measurable_const (a := w * Real.sqrt S)).smul (hX.comp measurable_fst))
  have hb₁ : Measurable b₁ := hm.add ((measurable_const (a := w * Real.sqrt S)).smul hX)
  have hθ : Measurable θ := hm.sub ((measurable_const (a := d * Real.sqrt S)).smul hX)
  have hz₁ : Measurable z₁ := ((measurable_const (a := d / q)).smul measurable_snd).add
    ((measurable_const (a := w / q)).smul (hθ.comp measurable_fst))
  have hq : 0 < q := add_pos hd hw
  have hT : Measurable T :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  haveI : IsMarkovKernel ζ := gaussianProbeKernel_isMarkov hm hd
  haveI : IsMarkovKernel γ := gaussianProbeKernel_isMarkov hb₀ hw
  haveI : IsMarkovKernel ν := gaussianProbeKernel_isMarkov hb₁ hq
  haveI : IsMarkovKernel χ := gaussianProbeKernel_isMarkov hz₁ (div_pos (mul_pos hd hw) hq)
  change (((ρ ⊗ₘ ζ) ⊗ₘ γ).map T) = (ρ ⊗ₘ ν) ⊗ₘ χ
  refine Measure.ext_of_lintegral _ fun L hL => ?_
  have hLT : Measurable (fun p : (F × V n) × V n => L (T p)) := hL.comp hT
  rw [lintegral_map hL hT, Measure.lintegral_compProd hLT, Measure.lintegral_compProd hL,
    Measure.lintegral_compProd hLT.lintegral_kernel_prod_right',
    Measure.lintegral_compProd hL.lintegral_kernel_prod_right']
  apply lintegral_congr
  intro f
  let dz (z : V n) := ENNReal.ofReal (gd d (z - m f))
  let db (z b : V n) := ENNReal.ofReal (gd w (b - b₀ (f, z)))
  let db' (b : V n) := ENNReal.ofReal (gd q (b - b₁ f))
  let dz' (b z : V n) := ENNReal.ofReal (gd (d * w / q) (z - z₁ (f, b)))
  let G (z b : V n) := L ((f, b), z)
  have hG : Measurable (Function.uncurry G) := hL.comp
    ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have hdb : Measurable (Function.uncurry db) := ((measurable_gd w).comp
    (measurable_snd.sub (hb₀.comp (measurable_const.prodMk measurable_fst)))).ennreal_ofReal
  have hdz' : Measurable (Function.uncurry dz') := ((measurable_gd (d * w / q)).comp
    (measurable_snd.sub (hz₁.comp (measurable_const.prodMk measurable_fst)))).ennreal_ofReal
  have hLeft (z : V n) :
      ∫⁻ b, G z b ∂(γ (f, z)) = ∫⁻ b, G z b * db z b :=
    gaussianProbeKernel_lintegral hb₀ w (f, z)
      (hG.comp measurable_prodMk_left)
  have hRight (b : V n) :
      ∫⁻ z, G z b ∂(χ (f, b)) = ∫⁻ z, G z b * dz' b z :=
    gaussianProbeKernel_lintegral hz₁ (d * w / q) (f, b)
      (hG.comp measurable_prodMk_right)
  have hEq (z b : V n) : db z b * dz z = dz' b z * db' b := by
    have h := lemma_7_gaussian_posterior (S12 := S) hd hw (m f) (X f) z b
    change gd d (z - m f) * gd w (b - z - (w * Real.sqrt S) • X f) =
      gd q (b - m f - (w * Real.sqrt S) • X f) *
        gd (d * w / q) (z - (d / q) • b - (w / q) • θ f) at h
    have hLeft : b - b₀ (f, z) = b - z - (w * Real.sqrt S) • X f := sub_add_eq_sub_sub ..
    have hRight : b - b₁ f = b - m f - (w * Real.sqrt S) • X f := sub_add_eq_sub_sub ..
    have hFinal : z - z₁ (f, b) = z - (d / q) • b - (w / q) • θ f := sub_add_eq_sub_sub ..
    dsimp only [db, dz, db', dz']
    rw [hLeft, hRight, hFinal, mul_comm, ← ENNReal.ofReal_mul (gd_pos hd _).le, h,
      ENNReal.ofReal_mul (gd_pos hq _).le, mul_comm]
  change (∫⁻ z, ∫⁻ b, G z b ∂(γ (f, z)) ∂(ζ f)) =
    ∫⁻ b, ∫⁻ z, G z b ∂(χ (f, b)) ∂(ν f)
  simp_rw [hLeft, hRight]
  have hA' : Measurable (fun z => ∫⁻ b, G z b * db z b) :=
    (hG.mul hdb).lintegral_prod_right'
  have hB' : Measurable (fun b => ∫⁻ z, G z b * dz' b z) :=
    ((hG.comp measurable_swap).mul hdz').lintegral_prod_right'
  rw [gaussianProbeKernel_lintegral hm d f hA', gaussianProbeKernel_lintegral hb₁ q f hB']
  change (∫⁻ z, (∫⁻ b, G z b * db z b) * dz z) =
    ∫⁻ b, (∫⁻ z, G z b * dz' b z) * db' b
  have hMulA (z : V n) : (∫⁻ b, G z b * db z b) * dz z =
      ∫⁻ b, G z b * db z b * dz z := by
    have hMeas : Measurable (fun b => G z b * db z b) :=
      (hG.mul hdb).comp measurable_prodMk_left
    exact (lintegral_mul_const (dz z) hMeas).symm
  have hMulB (b : V n) : (∫⁻ z, G z b * dz' b z) * db' b =
      ∫⁻ z, G z b * dz' b z * db' b := by
    have hMeas : Measurable (fun z => G z b * dz' b z) :=
      ((hG.comp measurable_swap).mul hdz').comp measurable_prodMk_left
    exact (lintegral_mul_const (db' b) hMeas).symm
  simp_rw [hMulA, hMulB]
  have hMeas : Measurable (Function.uncurry fun z b => G z b * db z b * dz z) :=
    (hG.mul hdb).mul (((measurable_gd d).comp
      (measurable_fst.sub measurable_const)).ennreal_ofReal)
  rw [lintegral_lintegral_swap hMeas.aemeasurable]
  refine lintegral_congr fun b => lintegral_congr fun z => ?_
  rw [mul_assoc, hEq, ← mul_assoc]

/-- Adding the same synthetic observation kernel preserves the input KL.
Disintegrating in reverse order separates the synthetic marginal divergence
from the posterior divergence. -/
theorem relayEmulated_kl_chain {F : Type*} [MeasurableSpace F] {n : ℕ}
    (P R : Measure (F × V n)) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (γ : Kernel (F × V n) (V n)) [IsMarkovKernel γ]
    (R₁ : Measure (F × V n)) [IsProbabilityMeasure R₁]
    (χ : Kernel (F × V n) (V n)) [IsMarkovKernel χ]
    (hR : ((R ⊗ₘ γ).map (fun p => ((p.1.1, p.2), p.1.2))) = R₁ ⊗ₘ χ) :
    let P' := (P ⊗ₘ γ).map (fun p => ((p.1.1, p.2), p.1.2))
    klDiv P R = klDiv P'.fst R₁ + klDiv P' (P'.fst ⊗ₘ χ) := by
  let T (p : (F × V n) × V n) := ((p.1.1, p.2), p.1.2)
  let P' := (P ⊗ₘ γ).map T
  have hT : Measurable T :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  haveI : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure P'.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hInv : T ∘ T = id := by funext p; cases p; rfl
  have hMap : klDiv (P ⊗ₘ γ) (R ⊗ₘ γ) = klDiv P' ((R ⊗ₘ γ).map T) := by
    refine le_antisymm ?_ (klDiv_map_le (P ⊗ₘ γ) (R ⊗ₘ γ) hT)
    have h := klDiv_map_le P' ((R ⊗ₘ γ).map T) hT
    change klDiv (((P ⊗ₘ γ).map T).map T) (((R ⊗ₘ γ).map T).map T) ≤ _ at h
    rwa [Measure.map_map hT hT, Measure.map_map hT hT, hInv, Measure.map_id,
      Measure.map_id] at h
  change klDiv P R = klDiv P'.fst R₁ + klDiv P' (P'.fst ⊗ₘ χ)
  rw [← klDiv_compProd_left P R γ, hMap, hR]
  have h := klDiv_compProd_eq_add P'.fst R₁ P'.condKernel χ
  rw [P'.disintegrate P'.condKernel] at h
  exact h

set_option maxHeartbeats 650000 in
/-- A finite joint KL with a common first marginal is the average of the
conditional divergences, with finite conditional KL almost everywhere. -/
theorem klDiv_compProd_eq_integral_of_ne_top {F E : Type*}
    [MeasurableSpace F] [MeasurableSpace E] [MeasurableSpace.CountableOrCountablyGenerated F E]
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ η : Kernel F E)
    [IsMarkovKernel κ] [IsMarkovKernel η] (hFin : klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ η) ≠ ⊤) :
    (∀ᵐ f ∂ρ, klDiv (κ f) (η f) ≠ ⊤) ∧
      Integrable (fun f => (klDiv (κ f) (η f)).toReal) ρ ∧
      (klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ η)).toReal = ∫ f, (klDiv (κ f) (η f)).toReal ∂ρ := by
  classical
  let A := {f | κ f ≪ η f}
  have hA : MeasurableSet A := Kernel.measurableSet_absolutelyContinuous κ η
  let κ' := Kernel.piecewise hA κ η
  haveI : IsMarkovKernel κ' := inferInstanceAs (IsMarkovKernel (Kernel.piecewise hA κ η))
  have hAc : (ρ ⊗ₘ κ) ≪ (ρ ⊗ₘ η) := (klDiv_ne_top_iff.mp hFin).1
  have hκ' : κ' =ᵐ[ρ] κ := by
    filter_upwards [hAc.kernel_of_compProd] with f hf
    change Kernel.piecewise hA κ η f = κ f
    rw [Kernel.piecewise_apply]
    exact if_pos hf
  have hAc' (f : F) : κ' f ≪ η f := by
    change Kernel.piecewise hA κ η f ≪ η f
    rw [Kernel.piecewise_apply]
    split_ifs with hf
    · exact hf
    · rfl
  have hEq : ρ ⊗ₘ κ' = ρ ⊗ₘ κ := Measure.compProd_congr hκ'
  have hD : κ' = η.withDensity (κ'.rnDeriv η) :=
    Kernel.ext fun f => (Kernel.withDensity_rnDeriv_eq (hAc' f)).symm
  have hFin' : klDiv (ρ ⊗ₘ κ') (ρ ⊗ₘ η) ≠ ⊤ := by rwa [hEq]
  obtain ⟨hFinκ', hInt⟩ := klDiv_compProd_eq_integral_of_density ρ κ' η
    (κ'.rnDeriv η) (κ'.measurable_rnDeriv η) hD hFin'
  let G (p : F × E) := ENNReal.ofReal (klFun ((κ'.rnDeriv η p.1 p.2).toReal))
  have hG : Measurable G :=
    (show Measurable (fun r : ℝ≥0∞ => ENNReal.ofReal (klFun r.toReal)) by fun_prop).comp
      (κ'.measurable_rnDeriv η)
  have hFibre (f : F) : klDiv (κ' f) (η f) = ∫⁻ z, G (f, z) ∂(η f) := by
    rw [klDiv_eq_lintegral_klFun_of_ac (hAc' f)]
    refine lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ') (η := η) (a := f)] with z hz
    exact congrArg (fun r : ℝ≥0∞ => ENNReal.ofReal (klFun r.toReal)) hz.symm
  have hMeas : Measurable (fun f => klDiv (κ' f) (η f)) := by
    simp_rw [hFibre]
    exact hG.lintegral_kernel_prod_right'
  have hAvg : (∫⁻ f, klDiv (κ' f) (η f) ∂ρ) ≠ ⊤ := by
    rw [← klDiv_compProd_eq_lintegral_of_density ρ κ' η (d := κ'.rnDeriv η)
      (κ'.measurable_rnDeriv η) hD]
    exact hFin'
  have hiAvg : Integrable (fun f => (klDiv (κ' f) (η f)).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable hAvg
  have hCongr :
      (fun f => (klDiv (κ' f) (η f)).toReal) =ᵐ[ρ] fun f => (klDiv (κ f) (η f)).toReal :=
    hκ'.mono fun f hf => congrArg (fun ν : Measure E => (klDiv ν (η f)).toReal) hf
  refine ⟨?_, hiAvg.congr hCongr, ?_⟩
  · filter_upwards [hFinκ', hκ'] with f hf hκ
    simpa only [hκ] using hf
  · rw [← hEq, hInt]
    exact integral_congr_ae hCongr

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
