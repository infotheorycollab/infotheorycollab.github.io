import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EllipseNoise

/-!
# Isometries of the constraint set, and two-point laws

An optimal law on a set invariant under a linear isometry is itself invariant.  A two-point law
invariant under all coordinate reflections and under `-1` is an equiprobable pair on a coordinate
axis.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

open Noise

variable {d : ℕ} {μ : Measure (Eu d)}

lemma iso_emb (σ : Eu d ≃ₗᵢ[ℝ] Eu d) : MeasurableEmbedding σ :=
  σ.toHomeomorph.measurableEmbedding

lemma mn_map (σ : Eu d ≃ₗᵢ[ℝ] Eu d) (y : Eu d) :
    (eu d).Mn (μ.map σ) (σ y) = (eu d).Mn μ y := by
  rw [Mn, (iso_emb σ).integral_map]
  simp only [den, eu_ip, LinearIsometryEquiv.inner_map_map]
  rfl

lemma dv_map (σ : Eu d ≃ₗᵢ[ℝ] Eu d) (s : Eu d) :
    (eu d).Dv (μ.map σ) (σ s) = (eu d).Dv μ s := by
  have h : ∫ z, (eu d).lg (μ.map σ) (σ s + z) ∂(stdGaussian (Eu d)) =
      ∫ z, (eu d).lg μ (s + z) ∂(stdGaussian (Eu d)) := by
    conv_lhs => rw [← stdGaussian_map σ]
    rw [(iso_emb σ).integral_map]
    simp only [← map_add, lg, mn_map]
  simp only [Dv, eu_ip, eu_γ, LinearIsometryEquiv.inner_map_map, h]

lemma iv_map (σ : Eu d ≃ₗᵢ[ℝ] Eu d) : (eu d).Iv (μ.map σ) = (eu d).Iv μ := by
  rw [Iv, (iso_emb σ).integral_map]
  simp only [dv_map]
  rfl

/-- Optimal laws inherit the symmetries of the constraint set. -/
theorem opt_map {K : Set (Eu d)} (hKm : MeasurableSet K) {R : ℝ} (hK : ∀ x ∈ K, ‖x‖ ≤ R)
    (h : (eu d).IsOpt K μ) (σ : Eu d ≃ₗᵢ[ℝ] Eu d) (hσ : ∀ x, σ x ∈ K ↔ x ∈ K) :
    μ.map σ = μ := by
  haveI := h.prob
  haveI : IsProbabilityMeasure (μ.map σ) :=
    (Measure.isProbabilityMeasure_map_iff (iso_emb σ).measurable.aemeasurable).mpr h.prob
  have h0 : (μ.map σ) Kᶜ = 0 := by
    rw [Measure.map_apply (iso_emb σ).measurable hKm.compl]
    have : σ ⁻¹' Kᶜ = Kᶜ := by ext x; simp [hσ]
    rw [this]; exact h.supp
  refine opt_unique hKm hK h ⟨inferInstance, h0, fun ν hν h1 => ?_⟩
  rw [mi_le_iff (bal_of_supp hK h0) (bal_of_supp hK h1), iv_map]
  exact (mi_le_iff (bal_of_supp hK h.supp) (bal_of_supp hK h1)).mp (h.max ν hν h1)

/-- Reflection of the coordinate `j`. -/
noncomputable def fl (j : Fin d) : Eu d ≃ₗᵢ[ℝ] Eu d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma fl_apply (j i : Fin d) (x : Eu d) : fl j x i = if i = j then -x i else x i := by
  simp only [fl, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs with h <;> simp [h]

/-- The equiprobable pair `±r e_j`. -/
noncomputable def pr (j : Fin d) (r : ℝ) : Measure (Eu d) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single j r) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single j (-r))

lemma pr_neg (j : Fin d) (r : ℝ) : pr j (-r) = pr j r := by
  rw [pr, pr, neg_neg, add_comm]

instance (j : Fin d) (r : ℝ) : IsProbabilityMeasure (pr j r) :=
  ⟨by simp [pr, ENNReal.inv_two_add_inv_two]⟩

/-- Structure of two-point laws. -/
lemma two_pt [IsProbabilityMeasure μ] {x y : Eu d} (hxy : x ≠ y) (h : μ.support = {x, y}) :
    0 < μ {x} ∧ 0 < μ {y} ∧ μ {x} + μ {y} = 1 ∧ ∀ z, 0 < μ {z} → z = x ∨ z = y := by
  have h0 : μ {x, y}ᶜ = 0 := by rw [← h]; exact Measure.measure_compl_support
  have key : ∀ x y : Eu d, x ≠ y → μ.support = {x, y} → μ {x, y}ᶜ = 0 → 0 < μ {x} := by
    intro x y hxy h h0
    by_contra hx
    have hx0 : μ {x} = 0 := by simpa using hx
    have hs : μ.support ⊆ {y} := by
      refine Measure.support_subset_of_isClosed isClosed_singleton ?_
      rw [mem_ae_iff]
      refine measure_mono_null (t := {x, y}ᶜ ∪ {x}) (fun z hz => ?_)
        (measure_union_null h0 hx0)
      by_cases hzx : z = x
      · exact Or.inr hzx
      · left; simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff] at hz ⊢; tauto
    have : x ∈ μ.support := by rw [h]; exact mem_insert _ _
    exact hxy (hs this)
  refine ⟨key x y hxy h h0, key y x hxy.symm (by rw [h, pair_comm]) (by rwa [pair_comm]), ?_, ?_⟩
  · have h1 : μ ({x} ∪ {y}) = μ {x} + μ {y} :=
      measure_union (by simpa using hxy) (measurableSet_singleton y)
    rw [← h1, singleton_union]
    have h2 := prob_add_prob_compl (μ := μ) ((measurableSet_singleton y).insert x)
    rwa [h0, add_zero] at h2
  · intro z hz
    by_contra hcon
    refine hz.ne' (measure_mono_null (t := {x, y}ᶜ) (fun w hw => ?_) h0)
    rw [mem_singleton_iff.mp hw]; simpa using hcon

lemma two_pt_eq [IsProbabilityMeasure μ] {x y : Eu d} (hxy : x ≠ y) (h : μ.support = {x, y}) :
    μ = μ {x} • Measure.dirac x + μ {y} • Measure.dirac y := by
  have h0 : μ {x, y}ᶜ = 0 := by rw [← h]; exact Measure.measure_compl_support
  have h1 : μ = μ.restrict ({x} ∪ {y}) := by
    rw [singleton_union]
    exact (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr h0)).symm
  conv_lhs => rw [h1, Measure.restrict_union (by simpa using hxy) (measurableSet_singleton y),
    Measure.restrict_singleton, Measure.restrict_singleton]

lemma map_atom {σ : Eu d ≃ₗᵢ[ℝ] Eu d} (h : μ.map σ = μ) (x : Eu d) : μ {σ x} = μ {x} := by
  conv_lhs => rw [← h, Measure.map_apply (iso_emb σ).measurable (measurableSet_singleton _)]
  congr 1
  ext z; simp

/-- A two-point law invariant under the coordinate reflections and `-1` is a pair on an axis. -/
theorem two_pt_axis [IsProbabilityMeasure μ] (h2 : μ.support.ncard = 2)
    (hn : μ.map (LinearIsometryEquiv.neg ℝ : Eu d ≃ₗᵢ[ℝ] Eu d) = μ)
    (hf : ∀ j, μ.map (fl j) = μ) : ∃ (j : Fin d) (r : ℝ), 0 < r ∧ μ = pr j r := by
  obtain ⟨x, y, hxy, hs⟩ := ncard_eq_two.mp h2
  obtain ⟨px, py, hsum, hat⟩ := two_pt hxy hs
  have hx : -x = x ∨ -x = y := hat _ (by have := map_atom hn x; simp at this; rwa [this])
  have hy : -y = x ∨ -y = y := hat _ (by have := map_atom hn y; simp at this; rwa [this])
  have hz : ∀ z : Eu d, -z = z → z = 0 := fun z h => by
    ext i
    have := congrArg (fun w : Eu d => w i) h
    simp only [PiLp.neg_apply] at this
    simp only [PiLp.zero_apply]; linarith
  have hyx : y = -x := by
    rcases hx with h | h
    · have x0 := hz x h
      rcases hy with h' | h'
      · have : y = 0 := by rw [← neg_neg y, h', x0, neg_zero]
        exact absurd (x0.trans this.symm) hxy
      · exact absurd ((hz x h).trans (hz y h').symm) hxy
    · exact h.symm
  subst hyx
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxy
  have hw : μ {-x} = μ {x} := by have := map_atom hn x; simpa using this
  have hhalf : μ {x} = 2⁻¹ := by
    rw [hw, ← two_mul] at hsum
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (by ext i; simpa using hcon i)
  have hfx : fl j x = -x := by
    rcases hat (fl j x) (by rwa [map_atom (hf j) x]) with h | h
    · exfalso
      have := congrArg (fun z : Eu d => z j) h
      simp only [fl_apply, if_true] at this
      exact hj (self_eq_neg.mp this.symm)
    · exact h
  have hxe : x = EuclideanSpace.single j (x j) := by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · have := congrArg (fun z : Eu d => z i) hfx
      simp only [fl_apply, if_neg hi, PiLp.neg_apply] at this
      simp [hi, self_eq_neg.mp this]
  have hxe' : -x = EuclideanSpace.single j (-(x j)) := by
    ext i
    have := congrArg (fun z : Eu d => z i) hxe
    simp only at this
    rw [PiLp.neg_apply, this]
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  have hμ : μ = pr j (x j) := by
    have := two_pt_eq hxy hs
    rw [hw, hhalf] at this
    rw [this, pr, ← hxe, ← hxe']
  rcases lt_or_gt_of_ne hj with h | h
  · exact ⟨j, -x j, by linarith, by rw [pr_neg]; exact hμ⟩
  · exact ⟨j, x j, h, hμ⟩

end InfoTheory.PaperProofs.PolygonalGaussianSupport
