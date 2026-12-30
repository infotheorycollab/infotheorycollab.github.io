import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.UniformBound
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.UniformLower

/-!
# Theorem 3

The final statement of the uniform contact bound for convex polygons, with the lower bound.
-/

open Set MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform

/-- `N` bounds the number of contacts `|𝓔_K|` for every nonempty convex hull `K` of at most `m`
points of the plane with Euclidean diameter at most `D`.  Here `𝓔_K` is the set of points of `K` at
which the optimality gap of the capacity-achieving law `μ` of `K` vanishes; `μ` exists and is unique
by `exists_unique_opt`. -/
def ContactBound (D : ℝ) (m N : ℕ) : Prop :=
  ∀ K : Set (ℝ × ℝ), PolyHull D m K → ∀ μ : Measure (ℝ × ℝ), pl.IsOpt K μ →
    (pl.contacts K μ).encard ≤ N

lemma PolyHull.exists_unique_opt {D : ℝ} {m : ℕ} {K : Set (ℝ × ℝ)} (h : PolyHull D m K) :
    ∃! μ : Measure (ℝ × ℝ), pl.IsOpt K μ := by
  obtain ⟨V, hV, -, rfl, -⟩ := h
  exact PolygonalGaussianSupport.exists_unique_opt (isCompact_hull V.finite_toSet.isCompact)
    (convexHull_nonempty_iff.mpr hV)

/-- **Theorem 3, lower bound.**  For `D > 0` and `m ≥ 3` every contact bound is at least `m`, by
regular `m`-gons of circumradius less than `min 1 (D/2)`. -/
theorem contactBound_ge {D : ℝ} (hD : 0 < D) {m : ℕ} (hm : 3 ≤ m) {N : ℕ}
    (h : ContactBound D m N) : m ≤ N := by
  have hm0 : m ≠ 0 := by omega
  set r := min 1 (D / 2) / 2 with hr
  have h0 : 0 < min 1 (D / 2) := lt_min one_pos (by linarith)
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith [min_le_left 1 (D / 2)]
  have hr2 : 2 * r ≤ D := by linarith [min_le_right 1 (D / 2)]
  obtain ⟨h1, h2⟩ := regular_polygon hm0 hr0 hr1
  have h3 := h _ (polygon_mem hm0 hr0 hr2) _ h1
  rw [h2, encard_coe_eq_coe_finsetCard, vset_card hm0 hr0] at h3
  exact_mod_cast h3

/-- **Theorem 3.**  For `0 ≤ D < ∞` and every integer `m ≥ 1` there is a finite `N(D,m)` such that
`|𝓔_K| ≤ N(D,m)` for every nonempty convex hull `K` of at most `m` points in the plane with
diameter at most `D`.  For `D > 0` and `m ≥ 3`, any such bound is at least `m`.

The hypotheses `hdisk` and `hzero` are published theorems of several complex variables. -/
theorem uniform_contact_bound (hdisk : HolomorphicDiskTheorem) (hzero : LocalZeroCount) {D : ℝ}
    (_hD : 0 ≤ D) {m : ℕ} (_hm : 1 ≤ m) :
    (∃ N : ℕ, ContactBound D m N) ∧ (0 < D → 3 ≤ m → ∀ N : ℕ, ContactBound D m N → m ≤ N) :=
  ⟨uniform_contacts hdisk hzero D m, fun hD hm _ h => contactBound_ge hD hm h⟩

/-- Consequently the contact set of every such hull is finite, with `|𝓔_K| ≤ N(D,m)` in terms of
the cardinality of a finite set. -/
theorem uniform_contact_card (hdisk : HolomorphicDiskTheorem) (hzero : LocalZeroCount) (D : ℝ)
    (m : ℕ) : ∃ N : ℕ, ∀ K, PolyHull D m K → ∃ μ, pl.IsOpt K μ ∧ (pl.contacts K μ).Finite ∧
      (pl.contacts K μ).ncard ≤ N := by
  obtain ⟨N, hN⟩ := uniform_contacts hdisk hzero D m
  refine ⟨N, fun K hK => ?_⟩
  obtain ⟨μ, hμ, -⟩ := PolyHull.exists_unique_opt hK
  have h := hN K hK μ hμ
  have hf : (pl.contacts K μ).Finite := finite_of_encard_le_coe h
  refine ⟨μ, hμ, hf, ?_⟩
  rw [← hf.cast_ncard_eq] at h
  exact_mod_cast h

end InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform
