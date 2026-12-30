import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.CentroidError
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.PositiveSimplePartition

/-! Finite conditional-mean quantizations of a centered square-integrable Euclidean law. -/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

private theorem exists_simple_with_integral_sq_error {n : ℕ} {μ : Measure (Euc n)}
    (hSq : Integrable (fun x : Euc n => ‖x‖^2) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SimpleFunc (Euc n) (Euc n), Integrable (fun x => ‖x-g x‖^2) μ ∧
      (∫ x, ‖x-g x‖^2 ∂μ) < ε := by
  have hLp : MemLp (fun x : Euc n => x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2 hSq
  obtain ⟨g,hg,hgLp⟩ := hLp.exists_simpleFunc_eLpNorm_sub_lt
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ε := ENNReal.ofReal (Real.sqrt ε))
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr hε))
  have hErrLp := hLp.sub hgLp
  have hErrInt := (memLp_two_iff_integrable_sq_norm hErrLp.aestronglyMeasurable).1 hErrLp
  have hNorm : eLpNorm ((fun x : Euc n => x) - ⇑g) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖x-g x‖^2 ∂μ)) := by
    rw [hErrLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat,Pi.sub_apply,Real.rpow_two,Real.sqrt_eq_rpow,one_div]
  rw [hNorm] at hg
  have hRoot := (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr hε)).mp hg
  have hInt₀ : 0 ≤ ∫ x, ‖x-g x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  exact ⟨g,hErrInt,(Real.sqrt_lt_sqrt_iff hInt₀).mp hRoot⟩

private theorem integral_partition_sum {Ω G ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {μ : Measure Ω} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i))
    (hDisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hCover : (⋃ i, A i) = Set.univ)
    {f : Ω → G} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i, ∫ x in A i, f x ∂μ := by
  classical
  have hμ : μ = ∑ i, μ.restrict (A i) := by
    ext s hs
    have hsum_apply : ∀ S : Finset ι, (∑ i ∈ S, μ.restrict (A i)) s = ∑ i ∈ S, (μ.restrict (A i)) s := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => rw [Finset.sum_insert ha, Measure.add_apply, ih, Finset.sum_insert ha]
    rw [hsum_apply]
    have hDisj' : Pairwise (fun i j => Disjoint (s ∩ A i) (s ∩ A j)) := fun i j hij =>
      (hDisj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hUnion : (⋃ i, s ∩ A i) = s := by rw [← Set.inter_iUnion,hCover,Set.inter_univ]
    calc
      μ s = μ (⋃ i, s ∩ A i) := by rw [hUnion]
      _ = ∑' i, μ (s ∩ A i) := measure_iUnion hDisj' fun i => hs.inter (hA i)
      _ = ∑ i, μ (s ∩ A i) := tsum_fintype _
      _ = ∑ i, (μ.restrict (A i)) s := by
        exact Finset.sum_congr rfl fun i _ => (Measure.restrict_apply hs).symm
  conv_lhs => rw [hμ]
  exact integral_finsetSum_measure fun i _ => hf.restrict

/-- Finite positive-mass conditional-mean quantizations preserve the
center of the original law and approximate its second moment from below. -/
theorem exists_centered_centroid_partition {n : ℕ} (μ : Measure (Euc n))
    [IsProbabilityMeasure μ] (hInt : Integrable (fun x : Euc n => x) μ)
    (hSq : Integrable (fun x : Euc n => ‖x‖^2) μ)
    (hMean : (∫ x : Euc n, x ∂μ) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Set (Euc n)) (pts : ι → Euc n) (w : ι → ℝ),
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = Set.univ ∧ (∀ i, 0 < w i) ∧ (∀ i, μ (A i) = ENNReal.ofReal (w i)) ∧
      (∑ i, w i = 1) ∧ (∀ i, ∫ x in A i, x ∂μ = w i • pts i) ∧
      (∑ i, w i • pts i = 0) ∧
      0 ≤ (∫ x : Euc n, ‖x‖^2 ∂μ) - ∑ i, w i * ‖pts i‖^2 ∧
      (∫ x : Euc n, ‖x‖^2 ∂μ) - ∑ i, w i * ‖pts i‖^2 < ε := by
  classical
  obtain ⟨g,hError,hApprox⟩ := exists_simple_with_integral_sq_error hSq hε
  obtain ⟨ι,hFinite,A,c,hA,hDisj,hCover,hProb,hAE⟩ := exists_positive_simple_partition μ g
  letI : Fintype ι := hFinite
  let w (i : ι) := μ.real (A i)
  let pts (i : ι) := (w i)⁻¹ • ∫ x in A i, x ∂μ
  have hw (i : ι) : 0 < w i :=
    ENNReal.toReal_pos (hProb i) (measure_ne_top μ (A i))
  have hμA (i : ι) : μ (A i) = ENNReal.ofReal (w i) := by
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (A i))).symm
  have hCellMean (i : ι) : (∫ x in A i, x ∂μ) = w i • pts i := by
    simp only [pts,smul_smul,mul_inv_cancel₀ (hw i).ne',one_smul]
  have hMass (i : ι) : (μ.restrict (A i)).real univ = w i := by
    simp only [measureReal_def,Measure.restrict_apply_univ,w]
  have hSplit {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {f : Euc n → G} (hf : Integrable f μ) :
      (∫ x, f x ∂μ) = ∑ i, ∫ x in A i, f x ∂μ :=
    integral_partition_sum hA hDisj hCover hf
  have hSum : ∑ i, w i = 1 := by
    have h := hSplit (f := fun _ => (1:ℝ)) (integrable_const _)
    simpa only [integral_const,smul_eq_mul,mul_one,hMass,measureReal_def,measure_univ,
      ENNReal.toReal_one] using h.symm
  have hCent : ∑ i, w i • pts i = 0 := by
    simpa only [hCellMean,hMean] using (hSplit hInt).symm
  have hCellEnergy (i : ι) :
      (∫ x in A i, ‖x-pts i‖^2 ∂μ) + w i * ‖pts i‖^2 = ∫ x in A i, ‖x‖^2 ∂μ := by
    have hp : (∫ x, x ∂(μ.restrict (A i))) = (μ.restrict (A i)).real univ • pts i := by
      rw [hMass]
      exact hCellMean i
    simpa only [sub_zero,hMass] using centroid_squared_error hInt.restrict hSq.restrict hp 0
  have hCellError (i : ι) :
      (∫ x in A i, ‖x-pts i‖^2 ∂μ) ≤ ∫ x in A i, ‖x-g x‖^2 ∂μ := by
    have hp : (∫ x, x ∂(μ.restrict (A i))) = (μ.restrict (A i)).real univ • pts i := by
      rw [hMass]
      exact hCellMean i
    refine (centroid_squared_error_minimal hInt.restrict hSq.restrict hp (c i)).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [hAE i] with x hx
    rw [hx]
  have hGap : (∫ x : Euc n, ‖x‖^2 ∂μ) - ∑ i, w i * ‖pts i‖^2 =
      ∑ i, ∫ x in A i, ‖x-pts i‖^2 ∂μ := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hCellEnergy i)
    rw [Finset.sum_add_distrib,← hSplit hSq] at h
    linarith
  refine ⟨ι,inferInstance,A,pts,w,hA,hDisj,hCover,hw,hμA,hSum,hCellMean,hCent,?_,?_⟩
  · rw [hGap]
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  · rw [hGap]
    refine (Finset.sum_le_sum (fun i _ => hCellError i)).trans_lt ?_
    rwa [← hSplit hError]

open Lean in
run_cmd do
  for ax in ← collectAxioms ``exists_centered_centroid_partition do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in centered centroid partition"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
