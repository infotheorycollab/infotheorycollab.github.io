import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianInformationReference
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianShiftDivergence
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorDensity

/-! Independent Gaussian observations of two functions of a latent input. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn sqn_nonneg)
open InfoTheory.PaperProofs.GaussianDhtAffineBridge
  (klDiv_common_marginal_eq_lintegral measurable_conditional_kl)

/-- An additive Gaussian kernel with a measurable drift on any latent
input space. -/
def gaussianShiftKernel {A : Type*} [MeasurableSpace A] {n : ℕ}
    (u : A → Fin n → ℝ) (hu : Measurable u) (N : ℝ) : Kernel A (Fin n → ℝ) :=
  (((Kernel.id : Kernel (Fin n → ℝ) (Fin n → ℝ)).comap u hu) ×ₖ
    Kernel.const A (awgnNoise n N)).map (fun p => p.1 + p.2)

instance {A : Type*} [MeasurableSpace A] {n : ℕ} (u : A → Fin n → ℝ) (hu : Measurable u) (N : ℝ) :
    IsMarkovKernel (gaussianShiftKernel u hu N) := by
  unfold gaussianShiftKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem gaussianShiftKernel_apply {A : Type*} [MeasurableSpace A] {n : ℕ}
    (u : A → Fin n → ℝ) (hu : Measurable u) (N : ℝ) (x : A) :
    gaussianShiftKernel u hu N x = (awgnNoise n N).map (fun z => u x + z) := by
  unfold gaussianShiftKernel
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.comap_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

/-- A Gaussian shift kernel gives the same joint experiment as sampling
independent Gaussian noise and then adding the latent drift. -/
theorem gaussianShiftKernel_compProd_eq_gaussianObservation {A : Type*} [MeasurableSpace A]
    {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    {u : A → Fin n → ℝ} (hu : Measurable u) (N : ℝ) :
    μ ⊗ₘ gaussianShiftKernel u hu N = gaussianObservationJoint μ u N := by
  let f (p : A × (Fin n → ℝ)) := (p.1, u p.1 + p.2)
  have hf : Measurable f := measurable_fst.prodMk ((hu.comp measurable_fst).add measurable_snd)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  change (∫⁻ p, g p ∂μ ⊗ₘ gaussianShiftKernel u hu N) =
    ∫⁻ p, g p ∂Measure.map f (μ.prod (awgnNoise n N))
  rw [Measure.lintegral_compProd hg, lintegral_map hg hf]
  change _ = ∫⁻ p, (g ∘ f) p ∂(μ.prod (awgnNoise n N))
  rw [lintegral_prod _ (hg.comp hf).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [gaussianShiftKernel_apply]
  have hEval : Measurable (fun b : Fin n → ℝ => g (x, b)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hShift : Measurable (fun z : Fin n → ℝ => u x + z) :=
    measurable_const.add measurable_id
  exact lintegral_map hEval hShift

/-- The joint product-kernel law is the latent input extended by two
independent Gaussian noise blocks and the two additive observations. -/
theorem gaussianShiftKernel_prod_compProd_eq_map {A : Type*} [MeasurableSpace A]
    {k n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    {u : A → Fin k → ℝ} {v : A → Fin n → ℝ} (hu : Measurable u) (hv : Measurable v)
    (N M : ℝ) :
    μ ⊗ₘ (gaussianShiftKernel u hu N ×ₖ gaussianShiftKernel v hv M) =
      (μ.prod ((awgnNoise k N).prod (awgnNoise n M))).map
        (fun p => (p.1, (u p.1 + p.2.1, v p.1 + p.2.2))) := by
  let W := (awgnNoise k N).prod (awgnNoise n M)
  let F (p : A × ((Fin k → ℝ) × (Fin n → ℝ))) :=
    (p.1, (u p.1 + p.2.1, v p.1 + p.2.2))
  have hF : Measurable F := measurable_fst.prodMk
    (((hu.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
      ((hv.comp measurable_fst).add (measurable_snd.comp measurable_snd)))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable (f ∘ F) := hf.comp hF
  rw [Measure.lintegral_compProd hf, lintegral_map hf hF]
  change _ = ∫⁻ p, (f ∘ F) p ∂(μ.prod W)
  rw [lintegral_prod _ hf'.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [Kernel.prod_apply, gaussianShiftKernel_apply, gaussianShiftKernel_apply]
  have hS₁ : Measurable (fun z : Fin k → ℝ => u x + z) := measurable_const.add measurable_id
  have hS₂ : Measurable (fun z : Fin n → ℝ => v x + z) := measurable_const.add measurable_id
  have hEval : Measurable (fun b : (Fin k → ℝ) × (Fin n → ℝ) => f (x, b)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_prod_map _ _ hS₁ hS₂]
  exact lintegral_map hEval (hS₁.prodMap hS₂)

private theorem klDiv_product_add {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountablyGenerated B]
    (μ ν : Measure A) (P Q : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (μ.prod P) (ν.prod Q) = klDiv μ ν + klDiv P Q := by
  rw [← Measure.compProd_const (μ := μ) (ν := P), ← Measure.compProd_const (μ := ν) (ν := Q),
    klDiv_compProd_eq_add, klDiv_common_marginal_eq_lintegral]
  simp

/-- For two outputs independent given the same latent input, their
joint input information plus their mutual information equals the sum
of their separate input informations. The identity includes infinite KL. -/
theorem conditionallyIndependentObservations_information_add {A B C : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace B] [MeasurableSpace.CountablyGenerated B]
    [MeasurableSpace C] [MeasurableSpace.CountablyGenerated C]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (K : Kernel A B) [IsMarkovKernel K] (L : Kernel A C) [IsMarkovKernel L] :
    let J := μ ⊗ₘ (K ×ₖ L)
    let J₁ := μ ⊗ₘ K
    let J₂ := μ ⊗ₘ L
    klDiv J (μ.prod J.snd) + klDiv J.snd (J₁.snd.prod J₂.snd) =
      klDiv J₁ (μ.prod J₁.snd) + klDiv J₂ (μ.prod J₂.snd) := by
  intro J J₁ J₂
  have hFirst : J.fst = μ := Measure.fst_compProd μ (K ×ₖ L)
  have hSplit := jointInformation_add_outputDivergence_eq J (J₁.snd.prod J₂.snd)
  rw [hFirst] at hSplit
  rw [hSplit]
  change klDiv (μ ⊗ₘ (K ×ₖ L)) (μ.prod (J₁.snd.prod J₂.snd)) =
    klDiv (μ ⊗ₘ K) (μ.prod J₁.snd) + klDiv (μ ⊗ₘ L) (μ.prod J₂.snd)
  rw [← Measure.compProd_const (μ := μ) (ν := J₁.snd.prod J₂.snd),
    ← Measure.compProd_const (μ := μ) (ν := J₁.snd),
    ← Measure.compProd_const (μ := μ) (ν := J₂.snd),
    klDiv_common_marginal_eq_lintegral (κ := K ×ₖ L) (η := Kernel.const A (J₁.snd.prod J₂.snd)),
    klDiv_common_marginal_eq_lintegral (κ := K) (η := Kernel.const A J₁.snd),
    klDiv_common_marginal_eq_lintegral (κ := L) (η := Kernel.const A J₂.snd),
    ← lintegral_add_left (measurable_conditional_kl K (Kernel.const A J₁.snd)) _]
  refine lintegral_congr fun x => ?_
  simp only [Kernel.prod_apply, Kernel.const_apply, klDiv_product_add]

/-- An extra output drawn from a fixed law independently of the latent
input leaves its joint information with an existing output unchanged. -/
theorem jointInformation_with_independentOutput {A B C : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace B] [MeasurableSpace.CountablyGenerated B]
    [MeasurableSpace C] [MeasurableSpace.CountablyGenerated C]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (K : Kernel A B) [IsMarkovKernel K] (R : Measure C) [IsProbabilityMeasure R] :
    let J := μ ⊗ₘ (K ×ₖ Kernel.const A R)
    let J₀ := μ ⊗ₘ K
    klDiv J (μ.prod J.snd) = klDiv J₀ (μ.prod J₀.snd) := by
  intro J J₀
  have hConst : μ ⊗ₘ Kernel.const A R = μ.prod R := Measure.compProd_const
  have hMarginal : J.snd = J₀.snd.prod R := by
    refine Measure.ext_prod fun {s} {t} hs ht => ?_
    change (μ ⊗ₘ (K ×ₖ Kernel.const A R)).snd (s ×ˢ t) = (J₀.snd.prod R) (s ×ˢ t)
    rw [Measure.snd_apply (hs.prod ht), Measure.prod_prod,
      Measure.snd_apply hs]
    have hPreimage (u : Set B) : Prod.snd ⁻¹' u = (Set.univ : Set A) ×ˢ u := by ext p; simp
    have hPreimage' : Prod.snd ⁻¹' (s ×ˢ t) = (Set.univ : Set A) ×ˢ (s ×ˢ t) := by
      ext p
      simp
    rw [hPreimage', hPreimage, Measure.compProd_apply_prod MeasurableSet.univ (hs.prod ht),
      Measure.compProd_apply_prod MeasurableSet.univ hs, Measure.restrict_univ]
    simp only [Kernel.prod_apply_prod, Kernel.const_apply, Measure.restrict_univ]
    exact lintegral_mul_const _ (Kernel.measurable_coe K hs)
  have hSplit := conditionallyIndependentObservations_information_add μ K (Kernel.const A R)
  change klDiv J (μ.prod J.snd) + klDiv J.snd (J₀.snd.prod (μ ⊗ₘ Kernel.const A R).snd) =
    klDiv J₀ (μ.prod J₀.snd) + klDiv (μ ⊗ₘ Kernel.const A R)
      (μ.prod (μ ⊗ₘ Kernel.const A R).snd) at hSplit
  rw [hConst, Measure.snd_prod, hMarginal, klDiv_self, klDiv_self, add_zero, add_zero] at hSplit
  simpa only [hMarginal] using hSplit

/-- The two additive Gaussian observations carry at most the sum of
the log variance ratios when their latent signal energies fit those
variance budgets. -/
theorem gaussianProductObservation_information_le {A : Type*} [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A] {k n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    {u : A → Fin k → ℝ} {v : A → Fin n → ℝ} (hu : Measurable u) (hv : Measurable v)
    {N M V₁ V₂ : ℝ} (hN : 0 < N) (hM : 0 < M) (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (huInt : Integrable (fun x => sqn (u x)) μ) (hvInt : Integrable (fun x => sqn (v x)) μ)
    (huBound : (∫ x, sqn (u x) ∂μ) + (k : ℝ) * N ≤ (k : ℝ) * V₁)
    (hvBound : (∫ x, sqn (v x) ∂μ) + (n : ℝ) * M ≤ (n : ℝ) * V₂) :
    let J := μ ⊗ₘ (gaussianShiftKernel u hu N ×ₖ gaussianShiftKernel v hv M)
    klDiv J (μ.prod J.snd) ≤ ENNReal.ofReal
      ((k : ℝ) / 2 * log (V₁ / N) + (n : ℝ) / 2 * log (V₂ / M)) := by
  intro J
  let K := gaussianShiftKernel u hu N ×ₖ gaussianShiftKernel v hv M
  let R := (awgnNoise k V₁).prod (awgnNoise n V₂)
  let a (x : A) := ((k : ℝ) * log (V₁ / N) + (sqn (u x) + (k : ℝ) * N) / V₁ - (k : ℝ)) / 2
  let b (x : A) := ((n : ℝ) * log (V₂ / M) + (sqn (v x) + (n : ℝ) * M) / V₂ - (n : ℝ)) / 2
  have hA (x : A) : klDiv (gaussianShiftKernel u hu N x) (awgnNoise k V₁) = ENNReal.ofReal (a x) := by
    rw [gaussianShiftKernel_apply]
    obtain ⟨hFin, hVal⟩ := gaussianShift_klDiv (u x) hN hV₁
    rw [← ENNReal.ofReal_toReal hFin]
    congr 1
    change _ = a x
    unfold a
    linarith only [hVal]
  have hB (x : A) : klDiv (gaussianShiftKernel v hv M x) (awgnNoise n V₂) = ENNReal.ofReal (b x) := by
    rw [gaussianShiftKernel_apply]
    obtain ⟨hFin, hVal⟩ := gaussianShift_klDiv (v x) hM hV₂
    rw [← ENNReal.ofReal_toReal hFin]
    congr 1
    change _ = b x
    unfold b
    linarith only [hVal]
  have ha (x : A) : 0 ≤ a x := by
    obtain ⟨_, hv⟩ := gaussianShift_klDiv (u x) hN hV₁
    unfold a
    linarith only [hv, ENNReal.toReal_nonneg (a :=
      klDiv ((awgnNoise k N).map (fun z => u x + z)) (awgnNoise k V₁))]
  have hb (x : A) : 0 ≤ b x := by
    obtain ⟨_, hv⟩ := gaussianShift_klDiv (v x) hM hV₂
    unfold b
    linarith only [hv, ENNReal.toReal_nonneg (a :=
      klDiv ((awgnNoise n M).map (fun z => v x + z)) (awgnNoise n V₂))]
  have hIntA : Integrable a μ := ((integrable_const _).add
    ((huInt.add (integrable_const _)).div_const _)).sub (integrable_const _) |>.div_const _
  have hIntB : Integrable b μ := ((integrable_const _).add
    ((hvInt.add (integrable_const _)).div_const _)).sub (integrable_const _) |>.div_const _
  have hIntUpperA : (∫ x, a x ∂μ) ≤ (k : ℝ) / 2 * log (V₁ / N) := by
    have hScaled := (div_le_iff₀ hV₁).2 huBound
    let E (x : A) := sqn (u x) + (k : ℝ) * N
    let L := (k : ℝ) * log (V₁ / N)
    have hE : Integrable E μ := huInt.add (integrable_const _)
    have hEval : (∫ x, E x ∂μ) = (∫ x, sqn (u x) ∂μ) + (k : ℝ) * N :=
      (integral_add huInt (integrable_const _)).trans (by simp)
    have hSub : (∫ x, L + E x / V₁ - (k : ℝ) ∂μ) =
        (∫ x, L + E x / V₁ ∂μ) - ∫ _ : A, (k : ℝ) ∂μ :=
      integral_sub ((integrable_const L).add (hE.div_const V₁)) (integrable_const _)
    have hAdd : (∫ x, L + E x / V₁ ∂μ) = (∫ _ : A, L ∂μ) + ∫ x, E x / V₁ ∂μ :=
      integral_add (integrable_const L) (hE.div_const V₁)
    change (∫ x, (L + E x / V₁ - (k : ℝ)) / 2 ∂μ) ≤ _
    rw [integral_div, hSub, hAdd, integral_div, hEval]
    simp only [integral_const, probReal_univ, one_smul, L]
    linarith only [hScaled]
  have hIntUpperB : (∫ x, b x ∂μ) ≤ (n : ℝ) / 2 * log (V₂ / M) := by
    have hScaled := (div_le_iff₀ hV₂).2 hvBound
    let E (x : A) := sqn (v x) + (n : ℝ) * M
    let L := (n : ℝ) * log (V₂ / M)
    have hE : Integrable E μ := hvInt.add (integrable_const _)
    have hEval : (∫ x, E x ∂μ) = (∫ x, sqn (v x) ∂μ) + (n : ℝ) * M :=
      (integral_add hvInt (integrable_const _)).trans (by simp)
    have hSub : (∫ x, L + E x / V₂ - (n : ℝ) ∂μ) =
        (∫ x, L + E x / V₂ ∂μ) - ∫ _ : A, (n : ℝ) ∂μ :=
      integral_sub ((integrable_const L).add (hE.div_const V₂)) (integrable_const _)
    have hAdd : (∫ x, L + E x / V₂ ∂μ) = (∫ _ : A, L ∂μ) + ∫ x, E x / V₂ ∂μ :=
      integral_add (integrable_const L) (hE.div_const V₂)
    change (∫ x, (L + E x / V₂ - (n : ℝ)) / 2 ∂μ) ≤ _
    rw [integral_div, hSub, hAdd, integral_div, hEval]
    simp only [integral_const, probReal_univ, one_smul, L]
    linarith only [hScaled]
  have hEq : klDiv J (μ.prod R) = ENNReal.ofReal ((∫ x, a x ∂μ) + ∫ x, b x ∂μ) := by
    change klDiv (μ ⊗ₘ K) (μ.prod R) = _
    rw [← Measure.compProd_const, klDiv_common_marginal_eq_lintegral, ← integral_add hIntA hIntB]
    change _ = ENNReal.ofReal (∫ x, (a + b) x ∂μ)
    rw [ofReal_integral_eq_lintegral_ofReal (hIntA.add hIntB)
      (ae_of_all _ fun x => add_nonneg (ha x) (hb x))]
    refine lintegral_congr fun x => ?_
    rw [Kernel.const_apply, show K x = (gaussianShiftKernel u hu N x).prod (gaussianShiftKernel v hv M x)
      from Kernel.prod_apply _ _ _, klDiv_product_add, hA, hB, ← ENNReal.ofReal_add (ha x) (hb x)]
    simp only [Pi.add_apply]
  have hJ : J.fst = μ := Measure.fst_compProd μ K
  rw [← hJ]
  exact (jointInformation_le_independentReference J R).trans
    (by rw [hJ, hEq]; exact ENNReal.ofReal_le_ofReal (add_le_add hIntUpperA hIntUpperB))

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
