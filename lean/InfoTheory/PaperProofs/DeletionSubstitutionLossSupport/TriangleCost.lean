import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LinearTest
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TriangleTest
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Objective
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
variable {b m : ℕ} {δ s T : ℝ} {u : Fin b → ℝ}
open InnerProductSpace
open scoped RealInnerProductSpace
variable {k : ℕ}

noncomputable def clipped (s : ℝ) (P : Space b m) := (∑ i, clip s (P i))/(b:ℝ)

noncomputable def fraction (s : ℝ) (ν : Prior b m) :=
  ∫ P, clipped s P ∂(ν : Measure (Space b m))

theorem clipped_continuous (s : ℝ) :
    Continuous (clipped (b := b) (m := m) s) := by
  apply Continuous.div_const
  exact continuous_finsetSum _ fun i _ => (clip_continuous s).comp (continuous_apply i)

theorem clipped_bound (hs : 0 < s) (hb : 0 < b) (P : Space b m) :
    clipped s P ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (clip_bound hs _).1) (by positivity),
    (div_le_one (by positivity : 0 < (b:ℝ))).mpr ?_⟩
  exact (Finset.sum_le_sum fun i _ => (clip_bound hs (P i)).2).trans_eq (by simp)

theorem fraction_bound (hs : 0 < s) (hb : 0 < b) (ν : Prior b m) :
    fraction s ν ∈ Set.Icc (0:ℝ) 1 := by
  have hi : Integrable (clipped s) (ν : Measure (Space b m)) :=
    (clipped_continuous s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨integral_nonneg fun P => (clipped_bound hs hb P).1,
    (integral_mono hi (integrable_const 1) fun P => (clipped_bound hs hb P).2).trans_eq (by simp)⟩

noncomputable def taperError (s : ℝ) (k m : ℕ) := s/2+a₀/2*((k:ℝ)/(m+1))

theorem projected_lower (hδ : 0 ≤ δ) (hs : 0 < s) (hb : 0 < b) (hk : k ≤ m)
    (ha : (k:ℝ)*s = a₀) (P : Space b m) :
    b*δ*(a₀/2*(1-clipped s P)-taperError s k m) ≤
      ⟪triangle b m k δ s,signal δ s P⟫ := by
  rw [triangle_pair hδ hs hk]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (triangular_projection (P i) hs hk ha) hδ)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,clipped,taperError]
  exact le_of_eq (by field_simp)

theorem projected_mean (hδ : 0 ≤ δ) (hs : 0 < s) (hb : 0 < b) (hk : k ≤ m)
    (ha : (k:ℝ)*s = a₀) (ν : Prior b m) :
    b*δ*(a₀/2*(1-fraction s ν)-taperError s k m) ≤
      ∫ P, ⟪triangle b m k δ s,signal δ s P⟫ ∂(ν : Measure (Space b m)) := by
  let μ := (ν : Measure (Space b m))
  have hi : Integrable (clipped s) μ :=
    (clipped_continuous s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun P => 1-clipped s P) μ := (integrable_const _).sub hi
  have h2 : Integrable (fun P => a₀/2*(1-clipped s P)) μ := h1.const_mul _
  have h3 : Integrable (fun P => a₀/2*(1-clipped s P)-taperError s k m) μ :=
    h2.sub (integrable_const _)
  have hc : Continuous (fun P => ⟪triangle b m k δ s,signal δ s P⟫) :=
    continuous_const.inner (signal_continuous δ s)
  have h := integral_mono (h3.const_mul (b*δ))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (projected_lower hδ hs hb hk ha)
  rw [integral_const_mul,integral_sub h2 (integrable_const _),integral_const_mul,
    integral_sub (integrable_const _) hi] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  exact h

theorem divergence_lower (hδ : 0 < δ) (hs : 0 < s) (hb : 0 < b) (hk : k ≤ m)
    (ha : (k:ℝ)*s = a₀) (ν : Prior b m) :
    3*a₀/8*(1-fraction s ν)^2 - 3/2*taperError s k m ≤
      divergence (ν : Measure (Space b m)) (signal δ s)/(b*δ) := by
  have hf := fraction_bound hs hb ν
  let t := 3/2*(1-fraction s ν)
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (sub_nonneg.mpr hf.2)
  have he : 0 ≤ taperError s k m := by unfold taperError a₀; positivity
  apply (le_div_iff₀ (by positivity : 0 < (b:ℝ)*δ)).mpr
  refine le_trans ?_ (scaled_test (signal_continuous δ s).measurable (signal_bound hδ.le hs.le)
    (triangle b m k δ s) t)
  have h₁ := mul_le_mul_of_nonneg_left (projected_mean hδ.le hs hb hk ha ν) ht
  have h₂ := mul_le_mul_of_nonneg_left (triangle_sq (b := b) hδ.le hs hk ha) (sq_nonneg t)
  have h₃ := mul_nonneg (mul_nonneg hf.1 he) (show 0 ≤ (b:ℝ)*δ by positivity)
  unfold t at *
  linarith only [h₁,h₂,h₃]

run_cmd do
  for result in #[``clipped_continuous, ``clipped_bound, ``fraction_bound, ``projected_lower, ``projected_mean, ``divergence_lower] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
