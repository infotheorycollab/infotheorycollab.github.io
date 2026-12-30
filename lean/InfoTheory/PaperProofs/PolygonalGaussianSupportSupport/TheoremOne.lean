import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.GapEntire

/-!
# Theorem 1: boundary finiteness forces finiteness of all contacts
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

open Noise

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {R : ℝ}

lemma Gr_le (hμ : Bal μ R) {v : ℝ × ℝ} {c : ℝ} (h : ∀ x ∈ μ.support, dot v x ≤ c) (s : ℝ × ℝ) :
    dot v (Gr μ s) ≤ c := by
  obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  exact Gr_strict hμ (fun x hx => (h x hx).trans (by linarith))
    ⟨x₀, hx₀, (h x₀ hx₀).trans_lt (by linarith)⟩ s

lemma Gr_line (hμ : Bal μ R) {v : ℝ × ℝ} {c : ℝ} (h : ∀ x ∈ μ.support, dot v x = c) (s : ℝ × ℝ) :
    dot v (Gr μ s) = c := by
  refine le_antisymm (Gr_le hμ (fun x hx => (h x hx).le) s) ?_
  have := Gr_le hμ (v := -v) (c := -c) (fun x hx => by
    have := h x hx; simp only [dot, Prod.fst_neg, Prod.snd_neg] at this ⊢; linarith) s
  simp only [dot, Prod.fst_neg, Prod.snd_neg] at this ⊢; linarith

lemma stat_iff (hμ : Bal μ R) (s : ℝ × ℝ) : s = Gr μ s ↔ rc s = GG μ (rc s) := by
  rw [← rc_Gr hμ]
  constructor
  · intro h; exact congrArg rc h
  · intro h
    simp only [rc, Prod.mk.injEq, Complex.ofReal_inj] at h
    exact Prod.ext h.1 h.2

/-- Every linear functional on the plane is a dot product. -/
lemma dual_dot (f : ℝ × ℝ →L[ℝ] ℝ) : ∃ v : ℝ × ℝ, ∀ x, f x = dot v x := by
  refine ⟨(f (1, 0), f (0, 1)), fun x => ?_⟩
  have : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]
  simp [dot]; ring

/-- A planar set either lies on a line or has a hull with interior. -/
lemma line_or_interior {S : Set (ℝ × ℝ)} (hS : S.Nonempty) :
    (∃ v : ℝ × ℝ, v ≠ 0 ∧ ∃ c, ∀ x ∈ S, dot v x = c) ∨ (interior (convexHull ℝ S)).Nonempty := by
  by_cases h : affineSpan ℝ S = ⊤
  · right; exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr h
  · left
    obtain ⟨x₀, hx₀⟩ := hS
    have hD : vectorSpan ℝ S < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun h' => h ?_
      exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨x₀, hx₀⟩).mpr h'
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hD
    obtain ⟨v, hv⟩ := dual_dot (LinearMap.toContinuousLinearMap f)
    have hv' : ∀ x, f x = dot v x := hv
    refine ⟨v, fun h0 => hf0 (LinearMap.ext fun x => ?_), dot v x₀, fun x hx => ?_⟩
    · rw [hv', h0]; simp [dot]
    · have h1 : x -ᵥ x₀ ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hx hx₀
      have h2 : f (x - x₀) = 0 := LinearMap.mem_ker.mp (hf h1)
      rw [← hv', ← hv']
      rwa [map_sub, sub_eq_zero] at h2

/-- No stationary point lies on the relative boundary of the support hull. -/
lemma not_stationary_frontier (hμ : Bal μ R) (hne : (interior (convexHull ℝ μ.support)).Nonempty)
    {x : ℝ × ℝ} (hx : x ∉ interior (convexHull ℝ μ.support)) : x ≠ Gr μ x := by
  intro hst
  have hconv := convex_convexHull ℝ μ.support
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hx
  obtain ⟨v, hv⟩ := dual_dot f
  have hle : ∀ y ∈ μ.support, dot v y ≤ dot v x := by
    intro y hy
    have h1 : y ∈ closure (interior (convexHull ℝ μ.support)) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
      exact subset_closure (subset_convexHull ℝ _ hy)
    have h2 : closure (interior (convexHull ℝ μ.support)) ⊆ {y | f y ≤ f x} :=
      closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
    have := h2 h1
    rw [← hv, ← hv]; exact this
  have hlt : ∃ y ∈ μ.support, dot v y < dot v x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := hne
    have h1 : convexHull ℝ μ.support ⊆ {y | f x ≤ f y} := by
      refine convexHull_min (fun y hy => ?_)
        (convex_halfSpace_ge f.toLinearMap.isLinear _)
      show f x ≤ f y
      rw [hv, hv]; exact hcon y hy
    exact absurd (hf z hz) (not_lt.mpr (h1 (interior_subset hz)))
  have := Gr_strict hμ hle hlt x
  rw [← hst] at this
  exact lt_irrefl _ this

/-- Discreteness of the complex stationary set gives finitely many real stationary points in a
compact set. -/
lemma finite_stationary (hμ : Bal μ R) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h : ∀ s, ∀ᶠ z in 𝓝[≠] s, z ≠ GG μ z) : {s ∈ K | s = Gr μ s}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (sep_subset _ _)
  rw [accPt_iff_frequently] at hx
  have hinj : Function.Injective rc := fun a b hab => by
    simp only [rc, Prod.mk.injEq, Complex.ofReal_inj] at hab; exact Prod.ext hab.1 hab.2
  have h1 := (continuous_rc.tendsto x).eventually (eventually_nhdsWithin_iff.mp (h (rc x)))
  obtain ⟨y, ⟨hy1, -, hy2⟩, hy3⟩ := (hx.and_eventually h1).exists
  exact hy3 (fun h0 => hy1 (hinj h0)) ((stat_iff hμ y).mp hy2)

lemma stationary_closed (hμ : Bal μ R) : IsClosed {s | s = Gr μ s} := by
  have e : {s | s = Gr μ s} = {s | rc s = GG μ (rc s)} := by ext s; exact stat_iff hμ s
  have hb := bdd_of_bal hμ
  have h1 := avg_differentiable hb (g := fun x => (x.1 : ℂ)) (by fun_prop) (bdd_nonneg hb)
    fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg x.2]
  have h2 := avg_differentiable hb (g := fun x => (x.2 : ℂ)) (by fun_prop) (bdd_nonneg hb)
    fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg x.1]
  rw [e]
  exact isClosed_eq continuous_rc ((h1.prodMk h2).continuous.comp continuous_rc)

/-- Contacts off the boundary of `K` are stationary. -/
lemma contact_stationary {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKR : ∀ x ∈ K, ‖x‖ ≤ R)
    (h : pl.IsOpt K μ) {s : ℝ × ℝ} (hs : s ∈ pl.contacts K μ) (hsK : s ∉ frontier K) :
    s = Gr μ s := by
  refine stationary_of_interior hKR hK.isClosed.measurableSet h ?_ hs.2
  by_contra hni
  exact hsK (by rw [hK.isClosed.frontier_eq]; exact ⟨hs.1, hni⟩)

/-- The support hull of an optimal law with finitely many boundary contacts satisfies the
hypotheses of Theorem 2, unless the support lies on a line. -/
theorem polygonSupport_of_opt {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKR : ∀ x ∈ K, ‖x‖ ≤ R)
    (h : pl.IsOpt K μ) (hfin : (pl.contacts K μ ∩ frontier K).Finite)
    (hne : (interior (convexHull ℝ μ.support)).Nonempty) : PolygonSupport μ := by
  have hμ := bal_of_supp hKR h.supp
  have hsupp := gap_eq_zero_of_support hK.isClosed hKR h
  have hSc : IsCompact μ.support :=
    hK.of_isClosed_subset Measure.isClosed_support fun x hx => (hsupp hx).1
  have hfr : ∀ x ∈ μ.support ∩ frontier (convexHull ℝ μ.support), x ≠ Gr μ x := fun x hx =>
    not_stationary_frontier hμ hne hx.2.2
  refine ⟨hSc, hne, hfin.subset fun x hx => ⟨hsupp hx.1, ?_⟩, fun x hx hcl => ?_⟩
  · by_contra hxK; exact hfr x hx (contact_stationary hK hKR h (hsupp hx.1) hxK)
  · have hU : ((pl.contacts K μ ∩ frontier K) \ {x})ᶜ ∈ 𝓝 x :=
      (hfin.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds fun h' => h'.2 rfl
    refine hfr x hx ((stationary_closed hμ).closure_subset (mem_closure_iff_nhds.mpr fun t ht => ?_))
    obtain ⟨y, ⟨hyt, hyU⟩, hy, hyx⟩ := mem_closure_iff_nhds.mp hcl _ (inter_mem ht hU)
    exact ⟨y, hyt, contact_stationary hK hKR h (hsupp hy) fun hyK =>
      hyU ⟨⟨hsupp hy, hyK⟩, hyx⟩⟩

/-- **Theorem 1.**  Let `K` be a compact planar signal set and `μ` its capacity-achieving law.  If
the optimality gap has finitely many zeros on the boundary of `K`, then it has finitely many zeros
on `K`. -/
theorem finite_contacts (hdisk : HolomorphicDiskTheorem) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h : pl.IsOpt K μ) (hfin : (pl.contacts K μ ∩ frontier K).Finite) :
    (pl.contacts K μ).Finite := by
  obtain ⟨R, hKR⟩ := hK.isBounded.exists_norm_le
  have hμ := bal_of_supp hKR h.supp
  rcases line_or_interior (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)) with
    ⟨v, hv, c, hc⟩ | hne
  · have hvv : 0 < v.1 * v.1 + v.2 * v.2 := by simpa [pl_ip, dot] using pl.pos v hv
    have h1 := finite_on_line hμ ((c / (v.1 * v.1 + v.2 * v.2)) • v) (tr v)
      (fun h0 => hv (by
        simp only [tr, Prod.mk_eq_zero, neg_eq_zero] at h0; exact Prod.ext h0.2 h0.1)) R
    refine (hfin.union h1).subset fun s hs => ?_
    by_cases hsK : s ∈ frontier K
    · exact Or.inl ⟨hs, hsK⟩
    · refine Or.inr ⟨⟨dot (tr v) s / (v.1 * v.1 + v.2 * v.2), ?_⟩, hKR s hs.1, hs.2⟩
      have h2 : dot v s = c := by
        rw [contact_stationary hK hKR h hs hsK]; exact Gr_line hμ hc s
      rw [← h2]
      have hne := hvv.ne'
      refine Prod.ext ?_ ?_
      · simp only [dot, tr, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]; ring
      · simp only [dot, tr, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]; ring
  · have hP := polygonSupport_of_opt hK hKR h hfin hne
    have h1 := finite_stationary hμ hK (complex_stationary_discrete hdisk μ hP)
    refine (hfin.union h1).subset fun s hs => ?_
    by_cases hsK : s ∈ frontier K
    · exact Or.inl ⟨hs, hsK⟩
    · exact Or.inr ⟨hs.1, contact_stationary hK hKR h hs hsK⟩

/-- **Theorem 1, polynomial boundaries.** -/
theorem finite_contacts_of_poly (hdisk : HolomorphicDiskTheorem) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (h : pl.IsOpt K μ) {n : ℕ} (p q : Fin n → Polynomial ℝ) (a b : Fin n → ℝ)
    (hcov : frontier K ⊆ ⋃ i, (fun u : ℝ => ((p i).eval u, (q i).eval u)) '' Icc (a i) (b i)) :
    (pl.contacts K μ).Finite := by
  obtain ⟨R, hKR⟩ := hK.isBounded.exists_norm_le
  have hμ := bal_of_supp hKR h.supp
  refine finite_contacts hdisk hK h
    ((Set.finite_iUnion fun i => finite_on_poly hμ (p i) (q i) (a i) (b i)).subset ?_)
  rintro s ⟨hs, hsK⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hsK)
  exact mem_iUnion.mpr ⟨i, hi, hs.2⟩

/-- The unique capacity-achieving law of a compact planar set. -/
theorem exists_unique_opt {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃! μ : Measure (ℝ × ℝ), pl.IsOpt K μ := by
  obtain ⟨μ, hμ⟩ := opt_exists (N := pl) hK hne
  obtain ⟨R, hKR⟩ := hK.isBounded.exists_norm_le
  refine ⟨μ, hμ, fun ν hν => ?_⟩
  haveI := hμ.prob
  haveI := hν.prob
  exact opt_unique hK.isClosed.measurableSet hKR hμ hν

/-- The support of the optimal law consists of contacts. -/
theorem support_subset_contacts {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : pl.IsOpt K μ) :
    μ.support ⊆ pl.contacts K μ := by
  obtain ⟨R, hKR⟩ := hK.isBounded.exists_norm_le
  exact gap_eq_zero_of_support hK.isClosed hKR h

end InfoTheory.PaperProofs.PolygonalGaussianSupport
