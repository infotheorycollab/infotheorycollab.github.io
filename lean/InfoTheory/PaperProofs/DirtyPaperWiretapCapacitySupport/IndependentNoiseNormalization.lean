import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.NormalizedStateSeed

/-! Equivalence between the normalized experiment and physical receiver noise units. -/

open MeasureTheory ProbabilityTheory Set
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

theorem gaussian_standardize {n : ℕ} {Q : ℝ} (hQ : 0 < Q) :
    (heatNoise n Q).map (fun x : V n => (Real.sqrt Q)⁻¹ • x) = heatNoise n 1 := by
  change (heatNoise n Q).map (fun z i => (Real.sqrt Q)⁻¹*z i) = _
  rw [scale_noise n hQ, inv_pow, Real.sq_sqrt hQ.le, inv_mul_cancel₀ hQ.ne']

theorem heatNoise_point_zero (n : ℕ) :
    heatNoise n 0 = Measure.dirac (0 : V n) := by
  unfold heatNoise
  refine Measure.pi_eq (μ := fun _ : Fin n => gaussianReal 0 (0:ℝ).toNNReal) fun s hs => ?_
  simp only [Real.toNNReal_zero, gaussianReal_zero_var]
  by_cases h : ∀ i : Fin n, (0 : ℝ) ∈ s i
  · have hmem : (0 : V n) ∈ Set.pi univ s := mem_univ_pi.mpr h
    rw [Measure.dirac_apply_of_mem hmem]
    simp [Measure.dirac_apply_of_mem (h _)]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hmem : (0 : V n) ∉ Set.pi univ s := fun hh => h (mem_univ_pi.mp hh)
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), indicator_of_notMem hmem]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Measure.dirac_apply' _ (hs i), hi]

/-- Normalizing and restoring the state agrees almost surely with the
physical state in both the positive-state and private dummy-state branches. -/
theorem restore_normalized_state {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {S G : Ω → V n} (hS : Measurable S) {Q : ℝ} (hQ : 0 ≤ Q)
    (hLaw : μ.map S = heatNoise n Q) :
    (fun x => Real.sqrt Q • normalizeState Q (S x) (G x)) =ᵐ[μ] S := by
  by_cases hz : Q = 0
  · subst Q
    rw [heatNoise_point_zero] at hLaw
    have hs : ∀ᵐ x : V n ∂μ.map S, x ∈ ({0} : Set (V n)) := by rw [hLaw]; simp
    have hz' := (ae_map_iff hS.aemeasurable (measurableSet_singleton (0 : V n))).mp hs
    filter_upwards [hz'] with x hx
    have he : S x = 0 := Set.mem_singleton_iff.mp hx
    change Real.sqrt 0 • normalizeState 0 (S x) (G x) = S x
    simp [he]
  · have hp : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hz)
    refine ae_of_all _ fun x => ?_
    change Real.sqrt Q • normalizeState Q (S x) (G x) = S x
    rw [normalizeState, if_neg hz, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne', one_smul]

open Lean in
run_cmd do
  for decl in #[``gaussian_standardize, ``heatNoise_point_zero, ``restore_normalized_state] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
