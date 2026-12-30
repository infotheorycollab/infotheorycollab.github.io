import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FinitePrior
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
variable {b m : ℕ} {δ s T : ℝ} {u : Fin b → ℝ}

noncomputable def variation (δ s : ℝ) (P Q : Space b m) :=
  ∑ i, δ * |intensity s (P i)-intensity s (Q i)|

theorem variation_continuous (δ s : ℝ) :
    Continuous (fun w : Space b m × Space b m => variation δ s w.1 w.2) := by
  apply continuous_finsetSum
  intro i _
  have h := (intensity_continuous (m := m) s).comp (continuous_apply (A := fun _ : Fin b => Cell m) i)
  exact continuous_const.mul (((h.comp continuous_fst).sub (h.comp continuous_snd)).abs)

theorem alignment_perturb (hδ : 0 ≤ δ) (hs : 0 < s) (hT : 0 < T)
    (hu : ∀ i, u i ∈ Set.Icc 0 T) (P Q : Space b m) :
    alignment (bridge T u) id δ s P - alignment (bridge T u) id δ s Q ≤
      2*√T*variation δ s P Q := by
  have h := alignment_change hδ hs P Q measurable_id (bridge_int T u)
  rw [sub_le_iff_le_add,add_comm]
  apply le_trans h
  apply add_le_add le_rfl
  rw [variation,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (bridge_abs hT hu i)
    (by positivity : 0 ≤ 2*δ*|intensity s (P i)-intensity s (Q i)|)).trans_eq (by ring)

theorem objective_perturb (hδ : 0 ≤ δ) (hs : 0 < s) (hT : 0 < T)
    (hu : ∀ i, u i ∈ Set.Icc 0 T) (ν : Prior b m) {f : Space b m → Space b m} (hf : Measurable f) :
    |objective T δ s u ν - objective T δ s u (ν.map f)| ≤
      √((b*δ)*((m+1)*s)) * (∫ P, ‖signal δ s P - signal δ s (f P)‖ ∂(ν : Measure (Space b m))) +
        2*√T*(∫ P, variation δ s P (f P) ∂(ν : Measure (Space b m))) := by
  let μ := (ν : Measure (Space b m))
  let g := alignment (m := m) (bridge T u) id δ s
  let W := signal (b := b) (m := m) δ s
  have hc : Continuous g := alignment_continuous hδ hs measurable_id (bridge_int T u)
  have hw : Continuous W := signal_continuous δ s
  have hi : Integrable g μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable g (μ.map f) := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun P => variation δ s P (f P)) μ :=
    ((variation_continuous δ s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := μ.map (fun P => (P,f P)))).comp_measurable
        (measurable_id.prodMk hf)
  have hd : divergence (μ.map f) W = divergence μ (W ∘ f) := by
    have he (y) : mixDensity (μ.map f) W y = mixDensity μ (W ∘ f) y := by
      unfold mixDensity
      rw [integral_map hf.aemeasurable (by unfold Shift.likelihood; fun_prop)]
      rfl
    simp_rw [divergence,he]
  change |(divergence μ W + ∫ P, g P ∂μ) -
    (divergence (μ.map f) W + ∫ P, g P ∂μ.map f)| ≤ _
  have hk : Integrable (fun P => g (f P)) μ := hj.comp_measurable hf
  rw [hd,integral_map hf.aemeasurable hc.aestronglyMeasurable,add_sub_add_comm,
    ← integral_sub hi hk,← integral_const_mul (2*√T)]
  apply le_trans (abs_add_le _ _)
  refine add_le_add (divergence_lipschitz hw.measurable (signal_bound hδ hs.le)
    (hw.measurable.comp hf) (fun P => signal_bound hδ hs.le (f P))) ?_
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (hi.sub hk).abs (hv.const_mul _)
  intro P
  refine abs_le.mpr ⟨?_,alignment_perturb hδ hs hT hu P (f P)⟩
  have h := alignment_perturb hδ hs hT hu (f P) P
  have he : variation δ s (f P) P = variation δ s P (f P) :=
    Finset.sum_congr rfl fun i _ => by rw [abs_sub_comm]
  rw [he] at h
  change _ ≤ g P - g (f P)
  unfold g
  linarith

run_cmd do
  for result in #[``variation_continuous, ``alignment_perturb, ``objective_perturb] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
