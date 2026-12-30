import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.TheoremOne

/-!
# Hulls of `m` points of bounded diameter, and translation invariance

`PolyHull D m K` is the class of sets in Theorem 3: nonempty convex hulls of at most `m` points of
the plane whose Euclidean diameter is at most `D`.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform

open Noise

/-- The Euclidean diameter of a planar set.  (The type `ℝ × ℝ` itself carries the maximum norm.) -/
noncomputable def eDiam (K : Set (ℝ × ℝ)) : ℝ :=
  Metric.diam ((WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) '' K)

/-- Nonempty convex hulls of at most `m` points in the plane, of Euclidean diameter at most `D`. -/
def PolyHull (D : ℝ) (m : ℕ) (K : Set (ℝ × ℝ)) : Prop :=
  ∃ V : Finset (ℝ × ℝ), V.Nonempty ∧ V.card ≤ m ∧ K = convexHull ℝ (V : Set (ℝ × ℝ)) ∧ eDiam K ≤ D

lemma toLp_dist (x y : ℝ × ℝ) : dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) =
    √((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
  rw [WithLp.prod_dist_eq_of_L2, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rfl

lemma norm_sub_le_eDiam {K : Set (ℝ × ℝ)} (hK : IsCompact K) {x y : ℝ × ℝ} (hx : x ∈ K)
    (hy : y ∈ K) : ‖x - y‖ ≤ eDiam K := by
  have hc : IsCompact ((WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) '' K) :=
    hK.image (WithLp.prod_continuous_toLp 2 ℝ ℝ)
  refine le_trans ?_ (dist_le_diam_of_mem hc.isBounded (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy))
  rw [toLp_dist, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_) <;> rw [sq_abs]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

section Hull

variable {m : ℕ} {v : Fin m → ℝ × ℝ}

lemma isCompact_hull_range (v : Fin m → ℝ × ℝ) : IsCompact (convexHull ℝ (range v)) :=
  isCompact_hull (finite_range v).isCompact

/-- Points of the hull as weighted sums. -/
lemma mem_hull_range {x : ℝ × ℝ} : x ∈ convexHull ℝ (range v) ↔
    ∃ w ∈ stdSimplex ℝ (Fin m), ∑ i, w i • v i = x := by
  constructor
  · intro hx
    have hc : Convex ℝ ((fun w : Fin m → ℝ => ∑ i, w i • v i) '' stdSimplex ℝ (Fin m)) := by
      refine (convex_stdSimplex ℝ (Fin m)).is_linear_image ⟨fun a b => ?_, fun c a => ?_⟩
      · simp [add_smul, Finset.sum_add_distrib]
      · simp [Finset.smul_sum, mul_smul]
    have hs : range v ⊆ (fun w : Fin m → ℝ => ∑ i, w i • v i) '' stdSimplex ℝ (Fin m) := by
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, by simp [Pi.single_apply]⟩
    exact convexHull_min hs hc hx
  · rintro ⟨w, ⟨h0, h1⟩, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1
      fun i _ => subset_convexHull ℝ _ (mem_range_self i)

/-- A point of a polygonal hull is interior or lies on a segment between two generators. -/
lemma mem_hull_cases {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range v)) :
    x ∈ interior (convexHull ℝ (range v)) ∨ ∃ i j, x ∈ segment ℝ (v i) (v j) := by
  classical
  obtain ⟨ι, hι, z, w, hz, ha, hw, h1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hcard := ha.card_le_finrank_succ
  have hvs := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
  by_cases h3 : Fintype.card ι = 3
  · left
    have htop : affineSpan ℝ (Set.range z) = ⊤ :=
      ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [hfin, h3])
    let b : AffineBasis ι ℝ (ℝ × ℝ) := ⟨z, ha, htop⟩
    have hb : x ∈ interior (convexHull ℝ (Set.range b)) := by
      rw [b.interior_convexHull]
      intro i
      have e : x = Finset.univ.affineCombination ℝ b w := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ h1]; exact hsum.symm
      rw [e, b.coord_apply_combination_of_mem (Finset.mem_univ i) h1]
      exact hw i
    exact interior_mono (convexHull_mono hz) hb
  · right
    have h2 : (Finset.univ : Finset ι).card ≤ 2 := by rw [Finset.card_univ]; omega
    have hxz : x ∈ convexHull ℝ (Set.range z) := by
      rw [← hsum]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) h1
        fun i _ => subset_convexHull ℝ _ (mem_range_self i)
    have hne : Nonempty ι := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      simp at h1
    obtain ⟨p, q, hpq⟩ : ∃ p q : ι, ∀ r, r = p ∨ r = q := by
      obtain ⟨p⟩ := hne
      by_cases hs : ∃ q, q ≠ p
      · obtain ⟨q, hq⟩ := hs
        refine ⟨p, q, fun r => ?_⟩
        by_contra hr
        push Not at hr
        have : ({p, q, r} : Finset ι).card ≤ 2 := (Finset.card_le_univ _).trans h2
        rw [Finset.card_eq_three.mpr ⟨p, q, r, hq.symm, hr.1.symm, hr.2.symm, rfl⟩] at this
        omega
      · push Not at hs
        exact ⟨p, p, fun r => Or.inl (hs r)⟩
    obtain ⟨i, hi⟩ := hz (mem_range_self p)
    obtain ⟨j, hj⟩ := hz (mem_range_self q)
    refine ⟨i, j, ?_⟩
    rw [hi, hj, ← convexHull_pair]
    refine convexHull_mono ?_ hxz
    rintro _ ⟨r, rfl⟩
    rcases hpq r with h | h <;> simp [h]

/-- A unit direction along a possibly degenerate segment. -/
lemma exists_dir (a b : ℝ × ℝ) : ∃ d : ℝ × ℝ, ‖d‖ = 1 ∧ b = a + ‖b - a‖ • d := by
  by_cases h : b = a
  · exact ⟨(1, 0), by simp [Prod.norm_def], by simp [h]⟩
  · have h0 : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    refine ⟨‖b - a‖⁻¹ • (b - a), ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]; abel

lemma seg_param {a b d x : ℝ × ℝ} (h : b = a + ‖b - a‖ • d) (hx : x ∈ segment ℝ a b) :
    ∃ u ∈ Icc 0 ‖b - a‖, x = a + u • d := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hx
  refine ⟨t * ‖b - a‖, ⟨by positivity, mul_le_of_le_one_left (norm_nonneg _) h1⟩, ?_⟩
  have : b - a = ‖b - a‖ • d := by conv_lhs => rw [h]; simp
  show a + t • (b - a) = _
  rw [mul_smul, ← this]

end Hull

/-! ### Translations -/

section Shift

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {R : ℝ}

/-- Translation of a law. -/
noncomputable def shiftM (a : ℝ × ℝ) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) := μ.map (· + a)

instance (a : ℝ × ℝ) : IsProbabilityMeasure (shiftM a μ) := by unfold shiftM; infer_instance

lemma int_shiftM (a : ℝ × ℝ) (f : ℝ × ℝ → ℝ) : ∫ x, f x ∂shiftM a μ = ∫ x, f (x + a) ∂μ :=
  (measurableEmbedding_addRight a).integral_map f

lemma bal_shift (hμ : Bal μ R) (a : ℝ × ℝ) : Bal (shiftM a μ) (R + ‖a‖) := by
  unfold Bal shiftM
  rw [ae_map_iff (by fun_prop) (measurableSet_le measurable_norm measurable_const)]
  exact hμ.mono fun x hx => (norm_add_le x a).trans (by linarith)

lemma lg_shift (hμ : Bal μ R) (a y : ℝ × ℝ) :
    pl.lg (shiftM a μ) y = pl.den a y + pl.lg μ (y - a) := by
  have e : pl.Mn (shiftM a μ) y = Real.exp (pl.den a y) * pl.Mn μ (y - a) := by
    rw [Mn, int_shiftM, Mn, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []
    rw [← Real.exp_add]
    congr 1
    simp only [den, pl_ip, dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
  rw [Noise.lg, e, Real.log_mul (Real.exp_pos _).ne' (mn_pos hμ _).ne', Real.log_exp]; rfl

lemma dv_shift (hμ : Bal μ R) (a s : ℝ × ℝ) : pl.Dv (shiftM a μ) (s + a) = pl.Dv μ s := by
  have e : ∀ z, pl.lg (shiftM a μ) (s + a + z) =
      (pl.ip a s + pl.ip a a / 2 + pl.ip a z) + pl.lg μ (s + z) := fun z => by
    rw [lg_shift hμ, show s + a + z - a = s + z by abel]
    congr 1
    simp only [den, pl_ip, dot, Prod.fst_add, Prod.snd_add]; ring
  have i1 : Integrable (fun z => pl.ip a s + pl.ip a a / 2 + pl.ip a z) pl.γ :=
    (integrable_const _).add (ip_int a)
  rw [Dv, Dv]
  simp only [e]
  rw [integral_add i1 (lg_shift_int hμ s), integral_add (integrable_const _) (ip_int a),
    pl.mean a]
  simp only [integral_const, probReal_univ, one_smul, pl_ip, dot, Prod.fst_add, Prod.snd_add]
  ring

lemma gap_shift (hμ : Bal μ R) (a s : ℝ × ℝ) : pl.gap (shiftM a μ) (s + a) = pl.gap μ s := by
  rw [gap_eq (bal_shift hμ a), gap_eq hμ, dv_shift hμ, int_shiftM]
  simp only [dv_shift hμ]

lemma opt_shift {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : pl.IsOpt K μ) (a : ℝ × ℝ) :
    pl.IsOpt ((· + a) '' K) (shiftM a μ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hμ := bal_of_supp hR h.supp
  refine opt_of_gap (R := R + ‖a‖) ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (norm_add_le x a).trans (by linarith [hR x hx])
  · have hc : IsCompact ((· + a) '' K) := hK.image (by fun_prop)
    rw [shiftM, Measure.map_apply (by fun_prop) hc.isClosed.measurableSet.compl]
    have hsub : (fun x => x + a) ⁻¹' ((· + a) '' K)ᶜ ⊆ Kᶜ := fun x hx hxK => hx ⟨x, hxK, rfl⟩
    exact measure_mono_null hsub h.supp
  · rintro _ ⟨x, hx, rfl⟩
    show pl.gap (shiftM a μ) (x + a) ≤ 0
    rw [gap_shift hμ]
    exact gap_nonpos_of_opt hK.isClosed.measurableSet hR h hx

lemma contacts_shift {K : Set (ℝ × ℝ)} (hμ : Bal μ R) (a : ℝ × ℝ) :
    (pl.contacts ((· + a) '' K) (shiftM a μ)).encard = (pl.contacts K μ).encard := by
  have e : pl.contacts ((· + a) '' K) (shiftM a μ) = (· + a) '' pl.contacts K μ := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h0⟩
      exact ⟨y, ⟨hy, by rw [← h0]; exact (gap_shift hμ a y).symm⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h0⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by rw [← h0]; exact gap_shift hμ a y⟩
  rw [e, (add_left_injective a).encard_image]

end Shift

/-- Every member of the class is, up to a translation, the hull of an `m`-tuple in the ball of
radius `D`; contact counts are preserved. -/
lemma PolyHull.normal {D : ℝ} {m : ℕ} {K : Set (ℝ × ℝ)} (h : PolyHull D m K)
    {μ : Measure (ℝ × ℝ)} (hμ : pl.IsOpt K μ) :
    ∃ v : Fin m → ℝ × ℝ, (∀ i, ‖v i‖ ≤ D) ∧ ∃ ν, pl.IsOpt (convexHull ℝ (range v)) ν ∧
      (pl.contacts (convexHull ℝ (range v)) ν).encard = (pl.contacts K μ).encard := by
  obtain ⟨V, hV, hcard, rfl, hD⟩ := h
  haveI := hμ.prob
  obtain ⟨a, ha⟩ := hV
  haveI : Nonempty V := ⟨⟨a, ha⟩⟩
  have hKc : IsCompact (convexHull ℝ (V : Set (ℝ × ℝ))) := isCompact_hull V.finite_toSet.isCompact
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨e⟩ : Nonempty (V ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  set f : Fin m → V := Function.invFun e with hf
  have hfs : Function.Surjective f := Function.invFun_surjective e.injective
  have hr : range (fun i => (f i : ℝ × ℝ) + -a) = (· + -a) '' (V : Set (ℝ × ℝ)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨f i, (f i).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := hfs ⟨y, hy⟩
      exact ⟨i, by simp only [hi]⟩
  have hh : convexHull ℝ (range fun i => (f i : ℝ × ℝ) + -a) =
      (· + -a) '' convexHull ℝ (V : Set (ℝ × ℝ)) := by
    rw [hr]
    have h1 := (AffineEquiv.vaddConst ℝ (-a)).toAffineMap.image_convexHull (V : Set (ℝ × ℝ))
    simpa using h1.symm
  refine ⟨fun i => (f i : ℝ × ℝ) + -a, fun i => ?_, shiftM (-a) μ, ?_, ?_⟩
  · show ‖(f i : ℝ × ℝ) + -a‖ ≤ D
    rw [← sub_eq_add_neg]
    exact (norm_sub_le_eDiam hKc (subset_convexHull ℝ _ (f i).2) (subset_convexHull ℝ _ ha)).trans hD
  · rw [hh]; exact opt_shift hKc hμ (-a)
  · rw [hh]; exact contacts_shift (bal_of_supp hR hμ.supp) (-a)

end InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform
