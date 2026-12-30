import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.UniformSegment

/-!
# Theorem 3, upper bound: a common contact bound for all polygons of bounded diameter

Printed statement: for `0 ≤ D < ∞` and integer `m ≥ 1` there is a finite `N(D,m)` with
`|𝓔_K| ≤ N(D,m)` for every nonempty convex hull `K` of at most `m` points of `ℝ²` with diameter at
most `D`; for `D > 0` and `m ≥ 3` any such bound is at least `m`.

Plan.
* `UniformCited`: the assumed local multiplicity theorem, and zero counts on compact sets.
* `UniformLimit`: weak limits of optimal laws are optimal, the capacities converge, and the entire
  gaps `FF` and averaged posterior means `GG` converge continuously on `ℂ²`.
* `UniformShape`: the class `PolyHull D m`, faces of a hull, translation to a fixed ball.
* `UniformSegment`: uniform counts of the zeros of the gaps on moving segments.
* this file: isolation of the complex stationary points at every limit law, including laws on a
  line or at a point, and the compactness argument over `m`-tuples of generators and unit
  directions.
* `UniformLower`: the regular `m`-gon.
* `UniformMain`: the final statements.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform

open Noise

/-! ### Entire functions vanishing at real points -/

lemma entire_zero_of_real {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ u : ℝ, f u = 0) (z : ℂ) :
    f z = 0 := by
  have han : AnalyticOnNhd ℂ f univ := (Complex.analyticOnNhd_univ_iff_differentiable).mpr hf
  have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using this
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact Complex.ofReal_ne_zero.mpr this.ne'
  have hfr : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = 0 :=
    ht.frequently (Eventually.of_forall fun n => h _).frequently
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) hfr
    (mem_univ z)

lemma entire2_zero_of_real {f : ℂ × ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ y : ℝ × ℝ, f (rc y) = 0) (z : ℂ × ℂ) : f z = 0 := by
  have h1 : ∀ (u : ℝ) (w : ℂ), f (u, w) = 0 := fun u w =>
    entire_zero_of_real (f := fun w => f (u, w)) (by fun_prop) (fun v => h (u, v)) w
  exact entire_zero_of_real (f := fun w => f (w, z.2)) (by fun_prop) (fun u => h1 u z.2) z.1

/-! ### Isolation of the stationary points of a law on a line -/

section Iso

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {R : ℝ}

/-- **Degenerate support.**  If the support lies on a line (or is a point), the complex stationary
points are isolated. -/
lemma line_iso (hμ : Bal μ R) {v : ℝ × ℝ} (hv : v ≠ 0) {c : ℝ} (hc : ∀ x ∈ μ.support, dot v x = c)
    (a : ℂ × ℂ) : ∀ᶠ z in 𝓝[≠] a, z ≠ GG μ z := by
  have hG := GG_diff hμ
  have hR := bal_nonneg hμ
  set q : ℝ := v.1 * v.1 + v.2 * v.2 with hq
  have hq0 : 0 < q := by simpa [pl_ip, dot] using pl.pos v hv
  have hqC : (v.1 : ℂ) * v.1 + v.2 * v.2 = q := by rw [hq]; push_cast; ring
  have hqC0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  -- the averaged posterior mean stays on the complex line
  have hline : ∀ z, (v.1 : ℂ) * (GG μ z).1 + v.2 * (GG μ z).2 = c := fun z => by
    have := entire2_zero_of_real (f := fun z => (v.1 : ℂ) * (GG μ z).1 + v.2 * (GG μ z).2 - c)
      (by fun_prop) (fun y => by
        have h1 := Gr_line hμ hc y
        rw [← rc_Gr hμ]
        simp only [dot] at h1
        simp only [rc]
        rw [← h1]; push_cast; ring) z
    exact sub_eq_zero.mp this
  -- parametrization of that line
  set P : ℂ → ℂ × ℂ := fun w => (c / q * v.1 - w * v.2, c / q * v.2 + w * v.1) with hP
  set W : ℂ × ℂ → ℂ := fun z => (z.2 * v.1 - z.1 * v.2) / q with hW
  have hPW : ∀ z, z = GG μ z → P (W z) = z := fun z hz => by
    have h1 := hline z
    rw [← hz] at h1
    simp only [hP, hW]
    refine Prod.ext ?_ ?_
    · show (c : ℂ) / q * v.1 - (z.2 * v.1 - z.1 * v.2) / q * v.2 = z.1
      rw [← h1]; field_simp; rw [← hqC]; ring
    · show (c : ℂ) / q * v.2 + (z.2 * v.1 - z.1 * v.2) / q * v.1 = z.2
      rw [← h1]; field_simp; rw [← hqC]; ring
  set f : ℂ → ℂ := fun w => q * w - ((GG μ (P w)).2 * v.1 - (GG μ (P w)).1 * v.2) with hf
  have hPd : Differentiable ℂ P := by unfold P; fun_prop
  have hfd : Differentiable ℂ f := by
    have : Differentiable ℂ fun w => GG μ (P w) := hG.comp hPd
    unfold f; fun_prop
  have hf0 : ∀ z, z = GG μ z → f (W z) = 0 := fun z hz => by
    simp only [hf]
    rw [hPW z hz, ← hz, hW]; field_simp; ring
  by_contra hcon
  have hfr : ∃ᶠ z in 𝓝[≠] a, z = GG μ z := by
    rw [Filter.not_eventually] at hcon; exact hcon.mono fun z h => not_not.mp h
  have ha : a = GG μ a :=
    (isClosed_eq continuous_id hG.continuous).mem_of_frequently_of_tendsto
      (hfr.filter_mono nhdsWithin_le_nhds) tendsto_id
  have hWc : Continuous W := by unfold W; fun_prop
  have hfr2 : ∃ᶠ w in 𝓝[≠] (W a), f w = 0 := by
    rw [frequently_nhdsWithin_iff] at hfr ⊢
    refine (hWc.tendsto a).frequently (hfr.mono ?_)
    rintro z ⟨hz, hza⟩
    refine ⟨hf0 z hz, fun h => hza ?_⟩
    have h' : W z = W a := h
    show z = a
    rw [← hPW z hz, h', hPW a ha]
  have hall : ∀ w, f w = 0 := fun w =>
    ((Complex.analyticOnNhd_univ_iff_differentiable).mpr
      hfd).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _) hfr2
      (mem_univ w)
  -- contradiction at a large real point
  have hreal : ∀ u : ℝ, |q * u| ≤ 4 * R * (|v.1| + |v.2|) := fun u => by
    have h1 := hall u
    have e : P u = rc (c / q * v.1 - u * v.2, c / q * v.2 + u * v.1) := by
      simp only [hP, rc]; push_cast; rfl
    simp only [hf, e, ← rc_Gr hμ] at h1
    set g := Gr μ (c / q * v.1 - u * v.2, c / q * v.2 + u * v.1) with hg
    have h2 : q * u = g.2 * v.1 - g.1 * v.2 := by
      have h3 := sub_eq_zero.mp h1
      simp only [rc] at h3
      exact_mod_cast h3
    have hgn : ‖g‖ ≤ 4 * R := by
      rw [hg, Gr]
      refine (norm_integral_le_of_norm_le (integrable_const (4 * R))
        (Eventually.of_forall fun z => pm_le hμ _)).trans ?_
      simp
    have h4 : |g.1| ≤ 4 * R := (norm_fst_le g).trans hgn
    have h5 : |g.2| ≤ 4 * R := (norm_snd_le g).trans hgn
    rw [h2]
    calc |g.2 * v.1 - g.1 * v.2| ≤ |g.2 * v.1| + |g.1 * v.2| := abs_sub _ _
      _ = |g.2| * |v.1| + |g.1| * |v.2| := by rw [abs_mul, abs_mul]
      _ ≤ 4 * R * |v.1| + 4 * R * |v.2| := by gcongr
      _ = _ := by ring
  have h1 := hreal ((4 * R * (|v.1| + |v.2|) + 1) / q)
  rw [mul_div_cancel₀ _ hq0.ne', abs_of_nonneg (by positivity)] at h1
  linarith

/-- **Isolation at every optimal law of a polygonal hull**, degenerate or not. -/
theorem hull_iso (hdisk : HolomorphicDiskTheorem) {m : ℕ} {v : Fin m → ℝ × ℝ}
    (h : pl.IsOpt (convexHull ℝ (range v)) μ) (a : ℂ × ℂ) : ∀ᶠ z in 𝓝[≠] a, z ≠ GG μ z := by
  have hK := isCompact_hull_range v
  obtain ⟨R, hKR⟩ := hK.isBounded.exists_norm_le
  have hμ := bal_of_supp hKR h.supp
  rcases line_or_interior (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)) with
    ⟨w, hw, c, hc⟩ | hne
  · exact line_iso hμ hw hc a
  · refine complex_stationary_discrete hdisk μ (polygonSupport_of_opt hK hKR h ?_ hne) a
    choose d hd1 hd using fun i j => exists_dir (v i) (v j)
    refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      finite_on_line hμ (v i) (d i j) (fun h0 => by
        have := hd1 i j; rw [h0, norm_zero] at this; exact zero_ne_one this) R).subset ?_
    rintro s ⟨hs, hsK⟩
    rcases mem_hull_cases hs.1 with hi | ⟨i, j, hij⟩
    · exact absurd hi hsK.2
    · obtain ⟨u, -, hu⟩ := seg_param (hd i j) hij
      exact mem_iUnion₂.mpr ⟨i, j, ⟨u, hu⟩, hKR s hs.1, hs.2⟩

end Iso

/-! ### The compactness argument -/

section Compact

variable {m : ℕ} {D : ℝ}

/-- Convergent subsequence of the generators, unit directions and optimal laws. -/
lemma exists_limit {v : ℕ → Fin m → ℝ × ℝ} (hv : ∀ n i, ‖v n i‖ ≤ D)
    {d : ℕ → Fin m → Fin m → ℝ × ℝ} (hd : ∀ n i j, ‖d n i j‖ = 1) {ν : ℕ → Measure (ℝ × ℝ)}
    (hp : ∀ n, IsProbabilityMeasure (ν n)) (hb : ∀ n, Bal (ν n) D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (v₀ : Fin m → ℝ × ℝ) (d₀ : Fin m → Fin m → ℝ × ℝ)
      (μ : Measure (ℝ × ℝ)), (∀ i, Tendsto (fun n => v (φ n) i) atTop (𝓝 (v₀ i))) ∧
      (∀ i j, Tendsto (fun n => d (φ n) i j) atTop (𝓝 (d₀ i j))) ∧ (∀ i j, ‖d₀ i j‖ = 1) ∧
      WConv (ν ∘ φ) μ D := by
  have hc1 : IsCompact (Set.pi univ fun _ : Fin m => closedBall (0 : ℝ × ℝ) D) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 D
  have hc2 : IsCompact (Set.pi univ fun _ : Fin m => Set.pi univ fun _ : Fin m =>
      closedBall (0 : ℝ × ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  obtain ⟨⟨v₀, d₀⟩, -, φ, hφ, hlim⟩ := (hc1.prod hc2).tendsto_subseq
    (x := fun n => (v n, d n)) fun n =>
      ⟨fun i _ => mem_closedBall_zero_iff.mpr (hv n i),
        fun i _ j _ => mem_closedBall_zero_iff.mpr (hd n i j).le⟩
  obtain ⟨ψ, hψ, μ, hμ⟩ := exists_wconv (κ := ν ∘ φ) (fun n => hp _) (fun n => hb _)
  have hlim' := hlim.comp hψ.tendsto_atTop
  have h1 : Tendsto (fun n => v (φ (ψ n))) atTop (𝓝 v₀) := (continuous_fst.tendsto _).comp hlim'
  have h2 : Tendsto (fun n => d (φ (ψ n))) atTop (𝓝 d₀) := (continuous_snd.tendsto _).comp hlim'
  have h3 : ∀ i j, Tendsto (fun n => d (φ (ψ n)) i j) atTop (𝓝 (d₀ i j)) := fun i j =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h2 i) j
  refine ⟨φ ∘ ψ, hφ.comp hψ, v₀, d₀, μ, fun i => tendsto_pi_nhds.mp h1 i, h3, fun i j => ?_, hμ⟩
  refine tendsto_nhds_unique (h3 i j).norm ?_
  simp only [hd]; exact tendsto_const_nhds

/-- The limit law is the optimal law of the limit hull, and capacities converge. -/
lemma limit_opt {v : ℕ → Fin m → ℝ × ℝ} (hv : ∀ n i, ‖v n i‖ ≤ D) {v₀ : Fin m → ℝ × ℝ}
    (hv₀ : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (v₀ i))) {ν : ℕ → Measure (ℝ × ℝ)}
    {μ : Measure (ℝ × ℝ)} (hw : WConv ν μ D)
    (hopt : ∀ n, pl.IsOpt (convexHull ℝ (range (v n))) (ν n)) :
    pl.IsOpt (convexHull ℝ (range v₀)) μ ∧
      Tendsto (fun n => pl.Iv (ν n)) atTop (𝓝 (pl.Iv μ)) := by
  have hball : ∀ u : Fin m → ℝ × ℝ, (∀ i, ‖u i‖ ≤ D) → ∀ x ∈ convexHull ℝ (range u), ‖x‖ ≤ D :=
    fun u hu x hx => by
      have h1 : convexHull ℝ (range u) ⊆ closedBall 0 D := convexHull_min (by
        rintro _ ⟨i, rfl⟩; exact mem_closedBall_zero_iff.mpr (hu i)) (convex_closedBall 0 D)
      exact mem_closedBall_zero_iff.mp (h1 hx)
  have hv₀D : ∀ i, ‖v₀ i‖ ≤ D := fun i => le_of_tendsto' (hv₀ i).norm fun n => hv n i
  have hK := isCompact_hull_range v₀
  have hne : (convexHull ℝ (range v₀)).Nonempty := by
    have h1 : (convexHull ℝ (range (v 0))).Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty] at h0
      have h2 := (hopt 0).supp
      haveI := hw.probs 0
      rw [h0, compl_empty, measure_univ] at h2
      exact one_ne_zero h2
    rw [convexHull_nonempty_iff, range_nonempty_iff_nonempty] at h1 ⊢
    exact h1
  have hε : Tendsto (fun n => ∑ i, ‖v n i - v₀ i‖) atTop (𝓝 0) := by
    have h1 : ∀ i ∈ Finset.univ, Tendsto (fun n => ‖v n i - v₀ i‖) atTop (𝓝 0) := fun i _ => by
      have := ((hv₀ i).sub_const (v₀ i)).norm
      simpa using this
    simpa using tendsto_finsetSum _ h1
  have hsupp := hw.supp_lim hK.isClosed hne (A := fun n => convexHull ℝ (range (v n)))
    (fun n => (hopt n).supp) hε fun n x hx => by
      obtain ⟨w, hw', rfl⟩ := mem_hull_range.mp hx
      refine (infDist_le_dist_of_mem (mem_hull_range.mpr ⟨w, hw', rfl⟩)).trans ?_
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw'.1 i)]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [← hw'.2]
      exact Finset.single_le_sum (fun j _ => hw'.1 j) (Finset.mem_univ i)
  refine hw.opt_lim (fun n => (isCompact_hull_range (v n)).isClosed.measurableSet)
    (fun n => hball _ (hv n)) (hball _ hv₀D) hopt hsupp fun s hs => ?_
  obtain ⟨w, hw', rfl⟩ := mem_hull_range.mp hs
  exact ⟨fun n => ∑ i, w i • v n i, fun n => mem_hull_range.mpr ⟨w, hw', rfl⟩,
    tendsto_finsetSum _ fun i _ => (hv₀ i).const_smul (w i)⟩

/-- **Uniform bound over tuples** in the ball of radius `D`. -/
theorem bound_tuples (hdisk : HolomorphicDiskTheorem) (hz : LocalZeroCount) (D : ℝ) (m : ℕ) :
    ∃ N : ℕ, ∀ v : Fin m → ℝ × ℝ, (∀ i, ‖v i‖ ≤ D) → ∀ ν, pl.IsOpt (convexHull ℝ (range v)) ν →
      (pl.contacts (convexHull ℝ (range v)) ν).encard ≤ N := by
  by_contra hcon
  push Not at hcon
  choose v hv ν hopt hbig using hcon
  have hball : ∀ n, ∀ x ∈ convexHull ℝ (range (v n)), ‖x‖ ≤ D := fun n x hx => by
    have h1 : convexHull ℝ (range (v n)) ⊆ closedBall 0 D := convexHull_min (by
      rintro _ ⟨i, rfl⟩; exact mem_closedBall_zero_iff.mpr (hv n i)) (convex_closedBall 0 D)
    exact mem_closedBall_zero_iff.mp (h1 hx)
  have hp : ∀ n, IsProbabilityMeasure (ν n) := fun n => (hopt n).prob
  have hb : ∀ n, Bal (ν n) D := fun n => by
    haveI := hp n; exact bal_of_supp (hball n) (hopt n).supp
  choose d hd1 hd using fun n i j => exists_dir (v n i) (v n j)
  obtain ⟨φ, hφ, v₀, d₀, μ, hv₀, hd₀, hd₀1, hw⟩ := exists_limit hv hd1 hp hb
  obtain ⟨hμ, hI⟩ := limit_opt (fun n => hv (φ n)) hv₀ hw fun n => hopt (φ n)
  haveI := hw.prob
  -- interior contacts
  obtain ⟨N₁, hN₁⟩ := zeros_compact hz (F := fun z => z - GG μ z)
    (Fn := fun n z => z - GG (ν (φ n)) z) (C := rc '' closedBall 0 D)
    (differentiable_id.sub (GG_diff hw.bal))
    (fun n => by haveI := hp (φ n); exact differentiable_id.sub (GG_diff (hb (φ n))))
    (fun z => tendsto_snd.sub (hw.GG_lim z))
    (fun a _ => (hull_iso hdisk hμ a).mono fun z h h0 => h (sub_eq_zero.mp h0))
    ((isCompact_closedBall 0 D).image continuous_rc)
  -- boundary contacts
  choose N₂ hN₂ using fun i j => segment_count hz hw hI (hv₀ i) (hd₀ i j) (hd₀1 i j)
    (b := fun n => v (φ n) j) (fun n => hd (φ n) i j)
    fun n => (norm_sub_le _ _).trans (by linarith [hv (φ n) i, hv (φ n) j])
  have hN₂' := eventually_all.mpr fun i => eventually_all.mpr fun j => hN₂ i j
  obtain ⟨n, h1, h2, h3⟩ := (hN₁.and (hN₂'.and
    (eventually_ge_atTop (N₁ + ∑ i, ∑ j, N₂ i j)))).exists
  haveI := hp (φ n)
  have hinj : Function.Injective rc := fun a b hab => by
    simp only [rc, Prod.mk.injEq, Complex.ofReal_inj] at hab; exact Prod.ext hab.1 hab.2
  set S : Set (ℝ × ℝ) := {s ∈ closedBall 0 D | s = Gr (ν (φ n)) s} with hS
  have hS1 : S.encard ≤ N₁ := by
    rw [← hinj.encard_image]
    refine (encard_le_encard ?_).trans h1
    rintro _ ⟨s, ⟨hs, h0⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hs, sub_eq_zero.mpr ((stat_iff (hb (φ n)) s).mp h0)⟩
  have hsub : pl.contacts (convexHull ℝ (range (v (φ n)))) (ν (φ n)) ⊆ S ∪ ⋃ i, ⋃ j,
      {x ∈ segment ℝ (v (φ n) i) (v (φ n) j) | pl.gap (ν (φ n)) x = 0} := by
    intro s hs
    rcases mem_hull_cases hs.1 with hi | ⟨i, j, hij⟩
    · exact Or.inl ⟨mem_closedBall_zero_iff.mpr (hball _ s hs.1),
        stationary_of_interior (hball _) (isCompact_hull_range _).isClosed.measurableSet
          (hopt (φ n)) hi hs.2⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, j, hij, hs.2⟩)
  have htot : (pl.contacts (convexHull ℝ (range (v (φ n)))) (ν (φ n))).encard ≤
      ((N₁ + ∑ i, ∑ j, N₂ i j : ℕ) : ℕ∞) := by
    refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
    rw [Nat.cast_add]
    refine add_le_add hS1 ((encard_iUnion_le_of_fintype _).trans ?_)
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => (encard_iUnion_le_of_fintype _).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => h2 i j
  refine absurd htot (not_le.mpr (lt_of_le_of_lt ?_ (hbig (φ n))))
  exact_mod_cast h3.trans (hφ.id_le n)

/-- **Theorem 3, upper bound.** -/
theorem uniform_contacts (hdisk : HolomorphicDiskTheorem) (hz : LocalZeroCount) (D : ℝ) (m : ℕ) :
    ∃ N : ℕ, ∀ K, PolyHull D m K → ∀ μ, pl.IsOpt K μ → (pl.contacts K μ).encard ≤ N := by
  obtain ⟨N, hN⟩ := bound_tuples hdisk hz D m
  refine ⟨N, fun K hK μ hμ => ?_⟩
  obtain ⟨v, hv, ν, hν, e⟩ := hK.normal hμ
  rw [← e]; exact hN v hv ν hν

end Compact

end InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform
