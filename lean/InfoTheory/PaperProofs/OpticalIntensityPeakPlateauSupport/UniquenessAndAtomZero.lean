import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Kkt
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.SmallMean

/-! # Uniqueness of optimizers and Lemma 1 (atom at zero and symmetry)

Proves:
- `optimal_unique`: any two capacity-achieving input laws on `(S, m)` are equal.
- `info_map_sub`, `info_map_sub_left`: translation and reflection invariance of mutual information.
- `atom_at_zero_of_optimal`: every optimal law on `[0, A]` or `[0, ∞)` has `0` in its support.
- `capPeak_eq_of_ge_half`: for `m ≥ A / 2`, the average constraint is redundant (`capPeak A m = capPeak A A`)
  and any optimizer has mean `A / 2`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-- **Uniqueness of optimizers (H2).** Any two feasible laws achieving the finite capacity are equal. -/
theorem optimal_unique {S : Set ℝ} {m : ℝ} {P Q : Measure ℝ}
    (hP : Feasible S m P) (hQ : Feasible S m Q)
    (hPopt : info P = capacityOn S m) (hQopt : info Q = capacityOn S m)
    (hfin : capacityOn S m ≠ ∞) : Q = P := by
  haveI := hP.prob
  haveI := hQ.prob
  have h1 : info Q + klDiv (output Q) (output P) =
      ∫⁻ x, ENNReal.ofReal (divergence (dens P) x) ∂Q := by
    rw [info_add_klDiv_output Q (output P)]
    exact lintegral_congr fun x => klDiv_output P x
  have h2 : ∫⁻ x, ENNReal.ofReal (divergence (dens P) x) ∂Q ≤ info P :=
    kkt_necessary hP hQ hPopt.ge (by rwa [hPopt])
  have h3 : info Q + klDiv (output Q) (output P) ≤ info Q := by
    rw [h1]; exact h2.trans (by rw [hPopt, hQopt])
  have hQfin : info Q ≠ ∞ := by rwa [hQopt]
  have hkl : klDiv (output Q) (output P) = 0 := by
    by_contra hne
    exact absurd h3 (not_le.mpr (ENNReal.lt_add_right hQfin hne))
  exact output_injective (klDiv_eq_zero_iff.mp hkl)

private lemma prob_map (P : Measure ℝ) [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

lemma dens_map_sub (P : Measure ℝ) [IsProbabilityMeasure P] (c y : ℝ) :
    dens (P.map (fun x => x - c)) y = dens P (y + c) := by
  unfold dens
  have hmf : AEStronglyMeasurable (fun x : ℝ => normalPdf (y - x)) (P.map (fun x => x - c)) :=
    (continuous_normalPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [integral_map (measurable_sub_const c).aemeasurable hmf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; congr 1; ring

lemma divergence_dens_map_sub (P : Measure ℝ) [IsProbabilityMeasure P] (c x : ℝ) :
    divergence (dens (P.map (fun t => t - c))) (x - c) = divergence (dens P) x := by
  unfold divergence
  have hfun : (fun z => Real.log (normalPdf z) -
      Real.log (dens (P.map (fun t => t - c)) (x - c + z))) =
      fun z => Real.log (normalPdf z) - Real.log (dens P (x + z)) := by
    funext z
    rw [dens_map_sub, show x - c + z + c = x + z by ring]
  rw [hfun]

/-- Translation invariance of mutual information. -/
theorem info_map_sub (P : Measure ℝ) [IsProbabilityMeasure P] (c : ℝ) :
    info (P.map (fun x => x - c)) = info P := by
  have := prob_map P (f := fun x => x - c) (measurable_sub_const c)
  have hm : Measurable (fun x => klDiv (gaussianReal x 1) (output (P.map (fun t => t - c)))) :=
    GaussianDhtAffineBridge.measurable_conditional_kl channel
      (Kernel.const ℝ (output (P.map (fun t => t - c))))
  rw [info_eq_lintegral, info_eq_lintegral, lintegral_map hm (measurable_sub_const c)]
  refine lintegral_congr fun x => ?_
  rw [klDiv_output, klDiv_output, divergence_dens_map_sub]

lemma dens_map_sub_left (P : Measure ℝ) [IsProbabilityMeasure P] (A y : ℝ) :
    dens (P.map (fun x => A - x)) y = dens P (A - y) := by
  unfold dens
  have hmf : AEStronglyMeasurable (fun x : ℝ => normalPdf (y - x)) (P.map (fun x => A - x)) :=
    (continuous_normalPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [integral_map (measurable_const_sub A).aemeasurable hmf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [show y - (A - x) = -(A - y - x) by ring, normalPdf_neg]

lemma divergence_dens_map_sub_left (P : Measure ℝ) [IsProbabilityMeasure P] (A x : ℝ) :
    divergence (dens (P.map (fun t => A - t))) (A - x) = divergence (dens P) x := by
  unfold divergence
  have hneg : noise.map (fun z : ℝ => -z) = noise := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have := prob_map P (f := fun t => A - t) (measurable_const_sub A)
  have hmeas : AEStronglyMeasurable
      (fun z => Real.log (normalPdf z) - Real.log (dens (P.map (fun t => A - t)) (A - x + z)))
      noise := (integrable_log_normalPdf.sub (log_dens_integrable _ _)).aestronglyMeasurable
  rw [← hneg, integral_map (measurable_neg (G := ℝ)).aemeasurable (by rwa [hneg])]
  have hfun : (fun z => Real.log (normalPdf (-z)) -
      Real.log (dens (P.map (fun t => A - t)) (A - x + -z))) =
      fun z => Real.log (normalPdf z) - Real.log (dens P (x + z)) := by
    funext z
    rw [normalPdf_neg, dens_map_sub_left, show A - (A - x + -z) = x + z by ring]
  rw [hneg]
  exact congrArg (fun f => ∫ z, f z ∂noise) hfun

/-- Reflection invariance of mutual information: `I(A - X; A - X + Z) = I(X; X + Z)`. -/
theorem info_map_sub_left (P : Measure ℝ) [IsProbabilityMeasure P] (A : ℝ) :
    info (P.map (fun x => A - x)) = info P := by
  have := prob_map P (f := fun x => A - x) (measurable_const_sub A)
  have hm : Measurable (fun x => klDiv (gaussianReal x 1) (output (P.map (fun t => A - t)))) :=
    GaussianDhtAffineBridge.measurable_conditional_kl channel
      (Kernel.const ℝ (output (P.map (fun t => A - t))))
  rw [info_eq_lintegral, info_eq_lintegral, lintegral_map hm (measurable_const_sub A)]
  refine lintegral_congr fun x => ?_
  rw [klDiv_output, klDiv_output, divergence_dens_map_sub_left]

/-- **Lemma 1 (Atom at zero, general form).** If `P` is optimal on a measurable shift-downward set
`S` (such as `Icc 0 A` or `Ici 0`), then `0` lies in the support of `P`: no `x₀ > 0` satisfies
`x₀ ≤ x` `P`-almost surely. -/
theorem atom_at_zero_of_optimal {S : Set ℝ} (hSm : MeasurableSet S) {m : ℝ} {P : Measure ℝ}
    (hS_shift : ∀ c > 0, ∀ x ∈ S, c ≤ x → x - c ∈ S)
    (hP : Feasible S m P) (hopt : info P = capacityOn S m) (hfin : capacityOn S m ≠ ∞)
    {x₀ : ℝ} (hx₀ : 0 < x₀) : ¬ (∀ᵐ x ∂P, x₀ ≤ x) := by
  intro hae
  have := hP.prob
  set Q := P.map (fun x => x - x₀)
  have hQprob : IsProbabilityMeasure Q := prob_map P (f := fun x => x - x₀) (measurable_sub_const x₀)
  have hQmem : ∀ᵐ x ∂Q, x ∈ S := by
    dsimp only [Q]
    exact (ae_map_iff (measurable_sub_const x₀).aemeasurable hSm).mpr
      ((hP.mem.and hae).mono fun x ⟨hxS, hx0⟩ => hS_shift x₀ hx₀ x hxS hx0)
  have hQint : Integrable (fun x => x) Q := by
    dsimp only [Q]
    exact (integrable_map_measure (f := fun x => x - x₀) (g := fun x : ℝ => x)
      aestronglyMeasurable_id (measurable_sub_const x₀).aemeasurable).mpr
      (hP.integrable.sub (integrable_const x₀))
  have hQmean : ∫ x, x ∂Q = (∫ x, x ∂P) - x₀ := by
    dsimp only [Q]
    rw [integral_map (φ := fun x => x - x₀) (f := fun x : ℝ => x)
      (measurable_sub_const x₀).aemeasurable aestronglyMeasurable_id,
      integral_sub hP.integrable (integrable_const x₀)]
    simp
  have hQfeas : Feasible S m Q := ⟨hQprob, hQmem, hQint, by linarith [hP.mean]⟩
  have hQP : Q = P :=
    optimal_unique hP hQfeas hopt ((info_map_sub P x₀).trans hopt) hfin
  have : ∫ x, x ∂Q = ∫ x, x ∂P := by rw [hQP]
  linarith

/-- Atom at zero specialized to Model B (`capPeak A m`). -/
theorem atom_at_zero_capPeak {A m : ℝ} {P : Measure ℝ}
    (hP : Feasible (Icc 0 A) m P) (hopt : info P = capPeak A m)
    {x₀ : ℝ} (hx₀ : 0 < x₀) : ¬ (∀ᵐ x ∂P, x₀ ≤ x) :=
  atom_at_zero_of_optimal measurableSet_Icc
    (fun c hc _ hx hcx => ⟨by linarith, by linarith [hx.2]⟩)
    hP hopt (capPeak_ne_top A m) hx₀

/-- Atom at zero specialized to Model A (`capMean m`). -/
theorem atom_at_zero_capMean {m : ℝ} {P : Measure ℝ}
    (hP : Feasible (Ici 0) m P) (hopt : info P = capMean m)
    {x₀ : ℝ} (hx₀ : 0 < x₀) : ¬ (∀ᵐ x ∂P, x₀ ≤ x) :=
  atom_at_zero_of_optimal measurableSet_Ici
    (fun c _ x _ hcx => by show 0 ≤ x - c; linarith)
    hP hopt (capMean_ne_top m) hx₀

/-- Concavity of mutual information under time-sharing. -/
theorem info_share_ge {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ENNReal.ofReal (1 - t) * info P + ENNReal.ofReal t * info Q ≤ info (share t P Q) := by
  haveI := share_prob (P := P) (Q := Q) h0 h1
  rw [info_eq_lintegral (share t P Q), share_lintegral]
  refine add_le_add ?_ ?_
  · gcongr
    rw [← info_add_klDiv_output P (output (share t P Q))]
    exact le_self_add
  · gcongr
    rw [← info_add_klDiv_output Q (output (share t P Q))]
    exact le_self_add

/-- **Lemma 1 (Redundancy of average constraint for `m ≥ A / 2`).** For every `A > 0` and
`m ≥ A / 2`, `capPeak A m = capPeak A A` (the average constraint is redundant), and any
optimizer for `capPeak A m` has mean `A / 2`. -/
theorem capPeak_eq_of_ge_half {A m : ℝ} (hA : 0 < A) (hm : A / 2 ≤ m) :
    capPeak A m = capPeak A A := by
  refine le_antisymm (iSup₂_le fun P hP => info_le_capacityOn ⟨hP.prob, hP.mem, hP.integrable, ?_⟩)
    (iSup₂_le fun P hP => ?_)
  · haveI := hP.prob
    calc ∫ x, x ∂P ≤ ∫ _, A ∂P := integral_mono_ae hP.integrable (integrable_const A)
            (hP.mem.mono fun x hx => hx.2)
      _ = A := by simp
  · haveI := hP.prob
    set Q := P.map (fun x => A - x)
    have hQprob : IsProbabilityMeasure Q := prob_map P (f := fun x => A - x) (measurable_const_sub A)
    have hQmem : ∀ᵐ x ∂Q, x ∈ Icc 0 A := by
      dsimp only [Q]
      exact (ae_map_iff (measurable_const_sub A).aemeasurable measurableSet_Icc).mpr
        (hP.mem.mono fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    have hQint : Integrable (fun x => x) Q := by
      dsimp only [Q]
      exact (integrable_map_measure (f := fun x => A - x) (g := fun x : ℝ => x)
        aestronglyMeasurable_id (measurable_const_sub A).aemeasurable).mpr
        ((integrable_const A).sub hP.integrable)
    have hQmean : ∫ x, x ∂Q = A - ∫ x, x ∂P := by
      dsimp only [Q]
      rw [integral_map (φ := fun x => A - x) (f := fun x : ℝ => x)
        (measurable_const_sub A).aemeasurable aestronglyMeasurable_id,
        integral_sub (integrable_const A) hP.integrable]
      simp
    set R := share (1 / 2) P Q
    have hRfeas : Feasible (Icc 0 A) m R := by
      refine ⟨share_prob (by norm_num) (by norm_num), ?_,
        share_integrable hP.integrable hQint, ?_⟩
      · unfold R share
        rw [ae_add_measure_iff]
        exact ⟨Measure.ae_smul_measure hP.mem _, Measure.ae_smul_measure hQmem _⟩
      · rw [share_integral (by norm_num) (by norm_num) hP.integrable hQint, hQmean]
        linarith
    have hinfo : info P ≤ info R := by
      have h1 := info_share_ge (P := P) (Q := Q) (t := 1 / 2) (by norm_num) (by norm_num)
      rw [info_map_sub_left P A] at h1
      have h2 : ENNReal.ofReal (1 - 1 / 2) * info P + ENNReal.ofReal (1 / 2) * info P = info P := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rwa [h2] at h1
    exact hinfo.trans (info_le_capacityOn hRfeas)

/-- Any optimizer of `capPeak A m` with `m ≥ A / 2` is symmetric and has mean `A / 2`. -/
theorem optimal_mean_eq_half_of_ge_half {A m : ℝ} (hA : 0 < A) (hm : A / 2 ≤ m) {P : Measure ℝ}
    (hP : Feasible (Icc 0 A) m P) (hopt : info P = capPeak A m) :
    ∫ x, x ∂P = A / 2 := by
  haveI := hP.prob
  have hcap_eq := capPeak_eq_of_ge_half hA hm
  have hP_AA : Feasible (Icc 0 A) A P := ⟨hP.prob, hP.mem, hP.integrable, by
    calc ∫ x, x ∂P ≤ ∫ _, A ∂P := integral_mono_ae hP.integrable (integrable_const A)
            (hP.mem.mono fun x hx => hx.2)
      _ = A := by simp⟩
  set Q := P.map (fun x => A - x)
  have hQprob : IsProbabilityMeasure Q := prob_map P (f := fun x => A - x) (measurable_const_sub A)
  have hQmem : ∀ᵐ x ∂Q, x ∈ Icc 0 A := by
    dsimp only [Q]
    exact (ae_map_iff (measurable_const_sub A).aemeasurable measurableSet_Icc).mpr
      (hP.mem.mono fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hQint : Integrable (fun x => x) Q := by
    dsimp only [Q]
    exact (integrable_map_measure (f := fun x => A - x) (g := fun x : ℝ => x)
      aestronglyMeasurable_id (measurable_const_sub A).aemeasurable).mpr
      ((integrable_const A).sub hP.integrable)
  have hQmean : ∫ x, x ∂Q = A - ∫ x, x ∂P := by
    dsimp only [Q]
    rw [integral_map (φ := fun x => A - x) (f := fun x : ℝ => x)
      (measurable_const_sub A).aemeasurable aestronglyMeasurable_id,
      integral_sub (integrable_const A) hP.integrable]
    simp
  have hQ_AA : Feasible (Icc 0 A) A Q := ⟨hQprob, hQmem, hQint, by
    calc ∫ x, x ∂Q ≤ ∫ _, A ∂Q := integral_mono_ae hQint (integrable_const A)
            (hQmem.mono fun x hx => hx.2)
      _ = A := by simp⟩
  have hQP : Q = P := optimal_unique hP_AA hQ_AA (hopt.trans hcap_eq)
    ((info_map_sub_left P A).trans (hopt.trans hcap_eq)) (capPeak_ne_top A A)
  have hmean_eq : ∫ x, x ∂Q = ∫ x, x ∂P := by rw [hQP]
  linarith

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
