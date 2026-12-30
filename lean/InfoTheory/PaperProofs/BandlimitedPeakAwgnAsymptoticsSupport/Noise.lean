import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Defs

/-! # Finite-dimensional laws of white noise -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω}

namespace IsWhiteNoise

/-- The law of a linear combination, for an indexed family (repetitions allowed). -/
lemma law_family (hW : IsWhiteNoise W P) {ι : Type*} [Fintype ι] (h : ι → Sig) (a : ι → ℝ) :
    P.map (fun ω => ∑ i, a i * W (h i) ω) = gaussianReal 0 (‖∑ i, a i • h i‖₊ ^ 2) := by
  classical
  have key := hW.law (Finset.univ.image h)
    (fun v => ∑ i ∈ Finset.univ.filter (fun i => h i = v), a i)
  have e1 : ∀ ω, ∑ v ∈ Finset.univ.image h,
      (∑ i ∈ Finset.univ.filter (fun i => h i = v), a i) * W v ω = ∑ i, a i * W (h i) ω := by
    intro ω
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image h) (g := h)
      (fun i _ => Finset.mem_image_of_mem h (Finset.mem_univ i)) (fun i => a i * W (h i) ω)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have e2 : ∑ v ∈ Finset.univ.image h,
      (∑ i ∈ Finset.univ.filter (fun i => h i = v), a i) • v = ∑ i, a i • h i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image h) (g := h)
      (fun i _ => Finset.mem_image_of_mem h (Finset.mem_univ i)) (fun i => a i • h i)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  simp_rw [e1, e2] at key
  exact key

lemma isProbabilityMeasure (hW : IsWhiteNoise W P) : IsProbabilityMeasure P := by
  have h := hW.law ∅ (fun _ => 0)
  have h1 := congrArg (fun μ : Measure ℝ => μ univ) h
  simp only [Finset.sum_empty] at h1
  rw [Measure.map_apply measurable_const MeasurableSet.univ] at h1
  exact ⟨by simpa using h1⟩

/-- White noise is linear almost surely. -/
lemma ae_linear (hW : IsWhiteNoise W P) {ι : Type*} [Fintype ι] (h : ι → Sig) (a : ι → ℝ)
    (v : Sig) (hv : v = ∑ i, a i • h i) : ∀ᵐ ω ∂P, W v ω = ∑ i, a i * W (h i) ω := by
  have key := hW.law_family (fun o : Option ι => o.elim v h) (fun o => o.elim (-1) a)
  simp only [Fintype.sum_option, Option.elim] at key
  rw [← hv] at key
  have hz : (-1 : ℝ) • v + v = 0 := by simp
  rw [hz, nnNorm_zero, zero_pow two_ne_zero, gaussianReal_zero_var] at key
  have hm : Measurable fun ω => -1 * W v ω + ∑ i, a i * W (h i) ω :=
    ((hW.measurable v).const_mul _).add
      (Finset.measurable_sum _ fun i _ => (hW.measurable (h i)).const_mul _)
  have h2 : ∀ᵐ y ∂(P.map fun ω => -1 * W v ω + ∑ i, a i * W (h i) ω), y = 0 := by
    rw [key, ae_dirac_iff (measurableSet_singleton 0)]
  filter_upwards [ae_of_ae_map hm.aemeasurable h2] with ω hω
  linarith

/-- Along an orthonormal family, white noise is a vector of independent standard Gaussians. -/
lemma map_orthonormal (hW : IsWhiteNoise W P) {ι : Type*} [Fintype ι] {e : ι → Sig}
    (he : Orthonormal ℝ e) :
    P.map (fun ω i => W (e i) ω) = Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have := hW.isProbabilityMeasure
  have hm : Measurable fun ω => fun i => W (e i) ω :=
    measurable_pi_iff.2 fun i => hW.measurable (e i)
  have hto : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) := by fun_prop
  have key : (P.map fun ω => fun i => W (e i) ω).map (WithLp.toLp 2)
      = stdGaussian (EuclideanSpace ℝ ι) := by
    have : IsFiniteMeasure ((P.map fun ω => fun i => W (e i) ω).map
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)) := inferInstance
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
    ext t
    rw [charFun_stdGaussian, charFun_apply, Measure.map_map hto hm,
      integral_map (hto.comp hm).aemeasurable (by fun_prop)]
    have h1 := hW.law_family e (fun i => t i)
    have hm1 : Measurable fun ω => ∑ i, t i * W (e i) ω :=
      Finset.measurable_sum _ fun i _ => (hW.measurable (e i)).const_mul _
    have h2 := congrArg (fun μ : Measure ℝ => charFun μ 1) h1
    simp only [charFun_gaussianReal] at h2
    rw [charFun_apply_real, integral_map hm1.aemeasurable (by fun_prop)] at h2
    have hn : ‖∑ i, t i • e i‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq, he.inner_sum]
      simp [sq]
    convert h2 using 2
    · funext ω
      congr 2
      simp [PiLp.inner_apply, mul_comm]
    · have hn' : ((‖∑ i, t i • e i‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖t‖ ^ 2 := by push_cast; exact hn
      rw [hn']
      push_cast
      ring
  have h3 := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)))
    (key.trans map_pi_eq_stdGaussian.symm)
  rw [Measure.map_map hof hto, Measure.map_map hof hto] at h3
  have hid : (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) ∘ (WithLp.toLp 2) = id := rfl
  rwa [hid, Measure.map_id, Measure.map_id] at h3

end IsWhiteNoise

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
