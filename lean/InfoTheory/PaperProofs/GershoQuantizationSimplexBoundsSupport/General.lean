import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Dilate

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open MeasureTheory Module
variable {d : ℕ}

def PeriodicExcess (d : ℕ) (τ : ℝ) : Prop :=
  ∀ (b : PeriodBasis d) (X : Set (Source d)), X.Finite → X.Nonempty → Separated b X →
    0 ≤ spatialMean b (sites b X) - 1 + density b X * d * V d *
      (2 / ((d:ℝ)*(d+2))) * τ

theorem detVol_pos (b : PeriodBasis d) : 0 < detVol b :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b)
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

theorem density_pos (b : PeriodBasis d) {X : Set (Source d)} (hx : X.Finite) (hn : X.Nonempty) :
    0 < density b X :=
  div_pos (Nat.cast_pos.mpr ((Set.ncard_pos hx).mpr hn)) (detVol_pos b)

theorem periodic_scaling (hd : 0 < d) {τ : ℝ} (ht : 0 < τ)
    (h : PeriodicExcess d τ) (b : PeriodBasis d) (X : Set (Source d))
    (hx : X.Finite) (hn : X.Nonempty) (hs : Separated b X) :
    spatialMean b (sites b X) / d ≥
      density b X ^ ((-2:ℝ)/d) * sphereBound d * τ ^ ((-2:ℝ)/d) := by
  apply optimal_scale hd (density_pos b hx hn) ht
  intro t hp
  have hg := h (b.map (dilation d t hp)) (dilation d t hp '' X)
    (hx.image _) (hn.image _) (dilated_sep b _ X hs)
  rw [mean_scale _ _ _ _ hn, density_scale] at hg
  have hd' : (0:ℝ) < d := by positivity
  convert hg using 2
  field_simp
  <;> ring

noncomputable def unitBasis (d : ℕ) : PeriodBasis d :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

theorem unit_repr (x : Source d) (i : Fin d) : (unitBasis d).repr x i = x i := by
  change (EuclideanSpace.basisFun (Fin d) ℝ).repr x i = _
  rfl

theorem unit_volume (d : ℕ) : detVol (unitBasis d) = 1 := by
  unfold detVol
  rw [measureReal_def,measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
  have h : volume (parallelepiped (unitBasis d)) = 1 :=
    (EuclideanSpace.basisFun (Fin d) ℝ).volume_parallelepiped
  rw [h,ENNReal.toReal_one]

theorem unit_cube (d : ℕ) : ZSpan.fundamentalDomain (unitBasis d) =ᵐ[volume] cube d := by
  apply (ZSpan.fundamentalDomain_ae_parallelepiped _ volume).trans
  suffices e : parallelepiped (unitBasis d) = cube d by rw [e]
  rw [parallelepiped_basis_eq]
  ext x
  simp only [Set.mem_ofPred_eq, unit_repr, cube, Set.mem_image]
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x,⟨fun i => (hx i).1, fun i => (hx i).2⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩ i
    exact ⟨hy.1 i,hy.2 i⟩

theorem unit_spatial (S : Set (Source d)) : spatialMean (unitBasis d) S = distortion S := by
  unfold spatialMean distortion
  rw [unit_volume,div_one]
  exact setIntegral_congr_set (unit_cube d)

/-- Periodization into arbitrary basis coordinates, retaining one site
per occupied half-open lattice coset. -/
theorem lift_reps (b : PeriodBasis d) {N : ℕ} (C : Fin N → Source d) (hN : 0 < N) :
    ∃ X : Set (Source d), X.Finite ∧ X.Nonempty ∧ Separated b X ∧
      Set.range C ⊆ sites b X ∧ X.ncard ≤ N := by
  let X := ZSpan.fract b '' Set.range C
  have hx : (Set.range C).Finite := Set.finite_range _
  have hn : (Set.range C).Nonempty := ⟨_,⟨⟨0,hN⟩,rfl⟩⟩
  refine ⟨X,hx.image _,hn.image _,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    have eq := (ZSpan.fract_eq_fract b (ZSpan.fract b y) (ZSpan.fract b x)).mpr
      (by rw [neg_add_eq_sub]; exact he)
    simpa using eq.symm
  · intro x hx
    refine ⟨ZSpan.fract b x, Set.mem_image_of_mem _ hx, ?_⟩
    rw [ZSpan.fract_apply, sub_sub_cancel]
    exact (ZSpan.floor b x).property
  · apply le_trans (Set.ncard_image_le hx)
    rw [← Set.image_univ]
    apply le_trans (Set.ncard_image_le Set.finite_univ)
    simp

/-- Finite-N conclusion of the periodization lemma, with its premise on
all full-rank periodic sets. -/
theorem unrestricted_finite (hd : 0 < d) {τ : ℝ} (ht : 0 < τ)
    (h : PeriodicExcess d τ) (N : ℕ) (hN : 0 < N) :
    sphereBound d * τ ^ ((-2:ℝ)/d) ≤ (N:ℝ) ^ ((2:ℝ)/d) * minimumMSE d N / d := by
  have hv := V_pos d
  have hn : 0 < (N:ℝ) := by positivity
  rw [le_div_iff₀ (by positivity), ← div_le_iff₀' (by positivity)]
  apply le_ciInf
  intro C
  let b := unitBasis d
  obtain ⟨X,hx,hne,hs,hsub,hcard⟩ := lift_reps b C hN
  have hρ : density b X ≤ N := by
    rw [density, unit_volume, div_one]
    exact_mod_cast hcard
  have hp := Real.rpow_le_rpow_of_nonpos (density_pos b hx hne) hρ
    (show (-2:ℝ)/d ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hB : 0 < sphereBound d := by unfold sphereBound; positivity
  have lower := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hB.le)
    (Real.rpow_nonneg ht.le ((-2:ℝ)/d))).trans (periodic_scaling hd ht h b X hx hne hs)
  rw [unit_spatial, le_div_iff₀ (by positivity), neg_div, Real.rpow_neg hn.le] at lower
  have hi (S : Set (Source d)) :
      IntegrableOn (fun x => (Metric.infDist x S)^2) (cube d) volume :=
    ((Metric.continuous_infDist_pt S).pow 2).continuousOn.integrableOn_compact (cube_compact d)
  have mono : distortion (sites b X) ≤ distortion (Set.range C) := by
    apply setIntegral_mono_on (hi _) (hi _) (cube_compact d).measurableSet
    intro x _
    have hC : (Set.range C).Nonempty := ⟨_,⟨⟨0,hN⟩,rfl⟩⟩
    exact pow_le_pow_left₀ Metric.infDist_nonneg
      (Metric.infDist_le_infDist_of_subset hsub hC) _
  apply le_trans _ (lower.trans mono)
  apply le_of_eq
  ring

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
