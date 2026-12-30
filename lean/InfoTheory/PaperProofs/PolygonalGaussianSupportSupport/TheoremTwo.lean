import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.StripFinal
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CompactHull

/-!
# Theorem 2: discreteness of the complex stationary points
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- The hypothesis of Theorem 2.  The hull of the support has nonempty interior, the support meets
the boundary of the hull in finitely many points, and each of them is isolated in the support.
Such a hull is a polygon. -/
structure PolygonSupport (μ : Measure (ℝ × ℝ)) : Prop where
  compact : IsCompact μ.support
  nonflat : (_root_.interior (convexHull ℝ μ.support)).Nonempty
  finite : (μ.support ∩ frontier (convexHull ℝ μ.support)).Finite
  isolated : ∀ x ∈ μ.support ∩ frontier (convexHull ℝ μ.support), x ∉ closure (μ.support \ {x})

lemma dot_le_of_mem_hull {W : Finset (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (W : Set (ℝ × ℝ))) (y : ℝ × ℝ) : ∃ v ∈ W, dot y p ≤ dot y v := by
  have hconv : ConvexOn ℝ (convexHull ℝ (W : Set (ℝ × ℝ))) (dot y) := by
    refine ⟨convex_convexHull ℝ _, fun a _ b _ s t _ _ _ => le_of_eq ?_⟩
    simp [dot]; ring
  obtain ⟨v, hv, h⟩ := hconv.exists_ge_of_mem_convexHull (subset_convexHull ℝ _) hp
  exact ⟨v, hv, h⟩

/-- The hull is the hull of the finitely many support points on its boundary. -/
lemma PolygonSupport.hull_eq {μ : Measure (ℝ × ℝ)} (h : PolygonSupport μ) :
    convexHull ℝ μ.support = convexHull ℝ (h.finite.toFinset : Set (ℝ × ℝ)) := by
  set P := convexHull ℝ μ.support with hP
  have hPc : IsCompact P := (isCompact_hull h.compact)
  have hext : extremePoints ℝ P ⊆ (h.finite.toFinset : Set (ℝ × ℝ)) := by
    intro x hx
    rw [Set.Finite.coe_toFinset]
    refine ⟨extremePoints_convexHull_subset hx, ?_⟩
    rw [hPc.isClosed.frontier_eq]
    exact ⟨extremePoints_subset hx, fun hi => (disjoint_interior_extremePoints P).le_bot ⟨hi, hx⟩⟩
  refine Subset.antisymm ?_ (convexHull_mono fun x hx => ?_)
  · have h1 := closure_convexHull_extremePoints hPc (convex_convexHull ℝ _)
    exact h1.symm.subset.trans (closure_minimal (convexHull_mono hext)
      (h.finite.toFinset.finite_toSet.isCompact_convexHull ℝ).isClosed)
  · rw [Set.Finite.coe_toFinset] at hx; exact hx.1

/-- The hypotheses of Theorem 2 give the hull data used in the analytic part. -/
theorem PolygonSupport.hull {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (h : PolygonSupport μ) : Hull μ h.finite.toFinset := by
  set V := h.finite.toFinset with hV
  have hPV := h.hull_eq
  have hmemV : ∀ x, x ∈ V ↔ x ∈ μ.support ∧ x ∈ frontier (convexHull ℝ μ.support) := fun x => by
    rw [hV, Set.Finite.mem_toFinset]; rfl
  have hae : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hsub : (V : Set (ℝ × ℝ)).Subsingleton := fun a ha b hb => hcon a ha b hb
    have hi := h.nonflat
    rw [hPV] at hi
    rcases hsub.eq_empty_or_singleton with h0 | ⟨a, h0⟩
    · rw [h0, convexHull_empty, interior_empty] at hi; exact Set.not_nonempty_empty hi
    · rw [h0, convexHull_singleton, interior_singleton] at hi; exact Set.not_nonempty_empty hi
  · intro v hv
    obtain ⟨hv1, hv2⟩ := (hmemV v).mp hv
    have hnot := h.isolated v ⟨hv1, hv2⟩
    have hU : (closure (μ.support \ {v}))ᶜ ∈ 𝓝 v := isClosed_closure.isOpen_compl.mem_nhds hnot
    have h1 := (Measure.mem_support_iff_forall v).mp hv1 _ hU
    have h2 : μ (closure (μ.support \ {v}))ᶜ ≤ μ {v} := by
      refine measure_mono_ae ?_
      filter_upwards [hae] with x hx hxU
      by_contra hne
      exact hxU (subset_closure ⟨hx, hne⟩)
    exact ENNReal.toReal_pos (h1.trans_le h2).ne' (measure_ne_top _ _)
  · -- remaining support points form a compact subset of the open hull
    have hS' : IsCompact (μ.support \ (V : Set (ℝ × ℝ))) := by
      have hcl : IsClosed (μ.support \ (V : Set (ℝ × ℝ))) := by
        rw [← isOpen_compl_iff]
        have : (μ.support \ (V : Set (ℝ × ℝ)))ᶜ =
            (μ.support)ᶜ ∪ ⋃ v ∈ V, (closure (μ.support \ {v}))ᶜ := by
          ext x
          simp only [mem_union, mem_iUnion]
          constructor
          · intro hx
            by_cases hxs : x ∈ μ.support
            · have hxV : x ∈ V := by_contra fun h' => hx ⟨hxs, h'⟩
              exact Or.inr ⟨x, hxV, h.isolated x ((hmemV x).mp hxV)⟩
            · exact Or.inl hxs
          · rintro (hx | ⟨v, hv, hx⟩) ⟨hxs, hxV⟩
            · exact hx hxs
            · refine hx (subset_closure ⟨hxs, fun hxv => hxV ?_⟩)
              rw [mem_singleton_iff.mp hxv]; exact hv
        rw [this]
        exact h.compact.isClosed.isOpen_compl.union
          (isOpen_biUnion fun v _ => isClosed_closure.isOpen_compl)
      exact h.compact.of_isClosed_subset hcl (fun x hx => hx.1)
    have hsub : μ.support \ (V : Set (ℝ × ℝ)) ⊆ _root_.interior (convexHull ℝ μ.support) := by
      rintro x ⟨hx, hxV⟩
      by_contra hni
      refine hxV ((hmemV x).mpr ⟨hx, ?_⟩)
      rw [(isCompact_hull h.compact).isClosed.frontier_eq]
      exact ⟨subset_convexHull ℝ _ hx, hni⟩
    obtain ⟨δ, hδ, hth⟩ := hS'.exists_cthickening_subset_open isOpen_interior hsub
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hae] with x hx
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · right
      intro y
      set e : ℝ × ℝ := (SignType.sign y.1, SignType.sign y.2) with he
      have hs : ∀ a : ℝ, |((SignType.sign a : SignType) : ℝ)| ≤ 1 := fun a => by
        rcases lt_trichotomy a 0 with h | h | h
        · simp [sign_neg h]
        · simp [h]
        · simp [sign_pos h]
      have hen : ‖e‖ ≤ 1 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le (hs _) (hs _)
      have hmem : x + δ • e ∈ convexHull ℝ (V : Set (ℝ × ℝ)) := by
        rw [← hPV]
        refine interior_subset (hth ?_)
        refine mem_cthickening_of_dist_le _ x δ _ ⟨hx, hxV⟩ ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
        exact mul_le_of_le_one_right hδ.le hen
      obtain ⟨v, hv, h1⟩ := dot_le_of_mem_hull hmem y
      refine ⟨v, hv, le_trans (le_of_eq ?_) h1⟩
      have h2 : ∀ a : ℝ, a * ((SignType.sign a : SignType) : ℝ) = |a| := fun a => self_mul_sign a
      simp only [dot, l1, he, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [← h2 y.1, ← h2 y.2]; ring
  · obtain ⟨R, hR⟩ := h.compact.isBounded.exists_norm_le
    refine ⟨2 * R, ?_⟩
    filter_upwards [hae] with x hx
    have h1 := hR x hx
    have h2 : |x.1| ≤ ‖x‖ := norm_fst_le x
    have h3 : |x.2| ≤ ‖x‖ := norm_snd_le x
    linarith

/-- **Theorem 2.** Let `μ` be a compactly supported probability measure on the plane whose support
hull has nonempty interior and meets the support on its boundary only in finitely many isolated
points.  Then the complex stationary set `{s ∈ ℂ² : s = G(s)}` of the averaged posterior mean has
no accumulation point in `ℂ²`. -/
theorem complex_stationary_discrete (hdisk : HolomorphicDiskTheorem) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h : PolygonSupport μ) (s : ℂ × ℂ) :
    ∀ᶠ z in 𝓝[≠] s, z ≠ GG μ z := by
  by_contra hcon
  have hf : ∃ᶠ z in 𝓝[≠] s, GG μ z = z := by
    rw [Filter.not_eventually] at hcon
    exact hcon.mono fun z hz => (not_not.mp hz).symm
  have hG := (GG_differentiable h.hull).continuous
  have hs : GG μ s = s := by
    have hcl : IsClosed {z | GG μ z = z} := isClosed_eq hG continuous_id
    exact hcl.mem_of_frequently_of_tendsto (hf.filter_mono nhdsWithin_le_nhds) tendsto_id
  have : s ∈ Nonisol (GG μ) := ⟨hs, hf⟩
  rw [stationary_isolated hdisk h.hull] at this
  exact this

end InfoTheory.PaperProofs.PolygonalGaussianSupport
