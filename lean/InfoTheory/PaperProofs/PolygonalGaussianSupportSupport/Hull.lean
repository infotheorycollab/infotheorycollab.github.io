import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Moment

/-!
# Geometry of the support hull

`V` is the finite set of support points on the boundary of the hull.  Far from the origin, every
real point `y` is either in a bounded tube around the outward normal ray of an edge, or one vertex
beats all other support points in the direction `y` by a fixed margin.
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- Real dot product. -/
def dot (y x : ℝ × ℝ) : ℝ := y.1 * x.1 + y.2 * x.2
/-- Real tangent vector. -/
def tr (n : ℝ × ℝ) : ℝ × ℝ := (-n.2, n.1)
/-- The `ℓ¹` size. -/
def l1 (y : ℝ × ℝ) : ℝ := |y.1| + |y.2|

lemma l1_nonneg (y : ℝ × ℝ) : 0 ≤ l1 y := by unfold l1; positivity

lemma continuous_dot (x : ℝ × ℝ) : Continuous fun y => dot y x := by unfold dot; fun_prop

lemma abs_dot_le (y x : ℝ × ℝ) : |dot y x| ≤ l1 y * l1 x := by
  unfold dot l1
  have h := abs_add_le (y.1 * x.1) (y.2 * x.2)
  rw [abs_mul, abs_mul] at h
  nlinarith [mul_nonneg (abs_nonneg y.1) (abs_nonneg x.2),
    mul_nonneg (abs_nonneg y.2) (abs_nonneg x.1)]

lemma l1_unit {n : ℝ × ℝ} (hn : IsUnitV n) : 1 ≤ l1 n ∧ l1 n ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_coord_le_one hn
  unfold IsUnitV at hn
  unfold l1
  refine ⟨?_, by linarith⟩
  have e1 : n.1 ^ 2 ≤ |n.1| := by rw [← sq_abs]; nlinarith [abs_nonneg n.1]
  have e2 : n.2 ^ 2 ≤ |n.2| := by rw [← sq_abs]; nlinarith [abs_nonneg n.2]
  linarith

lemma l1_tr (n : ℝ × ℝ) : l1 (tr n) = l1 n := by simp [l1, tr, add_comm]

/-- Coordinates in the frame of `n`. -/
lemma dot_frame {n : ℝ × ℝ} (hn : IsUnitV n) (y x : ℝ × ℝ) :
    dot y x = dot y n * dot n x + dot y (tr n) * dot (tr n) x := by
  unfold IsUnitV at hn
  simp only [dot, tr]
  linear_combination (-(y.1 * x.1 + y.2 * x.2)) * hn

lemma l1_frame {n : ℝ × ℝ} (hn : IsUnitV n) (y : ℝ × ℝ) :
    l1 y ≤ 2 * (|dot y n| + |dot y (tr n)|) := by
  have hn' := hn
  unfold IsUnitV at hn
  obtain ⟨h1, h2⟩ := abs_coord_le_one hn'
  have e1 : y.1 = dot y n * n.1 - dot y (tr n) * n.2 := by
    simp only [dot, tr]; linear_combination (-y.1) * hn
  have e2 : y.2 = dot y n * n.2 + dot y (tr n) * n.1 := by
    simp only [dot, tr]; linear_combination (-y.2) * hn
  have a1 : |y.1| ≤ |dot y n| + |dot y (tr n)| := by
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_of_le_one_right (abs_nonneg _) (by assumption)
  have a2 : |y.2| ≤ |dot y n| + |dot y (tr n)| := by
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_of_le_one_right (abs_nonneg _) (by assumption)
  unfold l1; linarith

lemma finite_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ∃ C > 0, ∀ i ∈ s, f i ≤ C := by
  refine ⟨1 + ∑ i ∈ s, |f i|, by positivity, fun i hi => ?_⟩
  have := Finset.single_le_sum (f := fun i => |f i|) (fun j _ => abs_nonneg (f j)) hi
  linarith [le_abs_self (f i)]

lemma finite_gap {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∃ g > 0, ∀ i ∈ s, f i ≤ 0 ∨ g ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, hg, h⟩ := ih
    by_cases h0 : f a ≤ 0
    · refine ⟨g, hg, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl h0
      · exact h i hi
    · refine ⟨min g (f a), lt_min hg (not_le.mp h0), fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inr (min_le_right _ _)
      · exact (h i hi).imp id fun h => (min_le_left _ _).trans h

/-- `n` is an outward unit normal of an edge of the hull of `V`. -/
def IsEdge (V : Finset (ℝ × ℝ)) (n : ℝ × ℝ) : Prop :=
  IsUnitV n ∧ ∃ v ∈ V, ∃ v' ∈ V, v ≠ v' ∧ dot n v = dot n v' ∧ ∀ x ∈ V, dot n x ≤ dot n v

/-- Standing description of a law whose hull has finitely many, isolated boundary support points
`V`: they are atoms, and all other support points are strictly inside the hull of `V`. -/
structure Hull (μ : Measure (ℝ × ℝ)) (V : Finset (ℝ × ℝ)) : Prop where
  two : ∃ v ∈ V, ∃ v' ∈ V, v ≠ v'
  atom : ∀ v ∈ V, 0 < μ.real {v}
  gap : ∃ d > 0, ∀ᵐ x ∂μ, x ∈ V ∨ ∀ y, ∃ v ∈ V, dot y x + d * l1 y ≤ dot y v
  bdd : ∃ r, Bdd μ r

/-- Unit vector perpendicular to `u`. -/
noncomputable def nrm (u : ℝ × ℝ) : ℝ × ℝ :=
  (-u.2 / √(u.1 ^ 2 + u.2 ^ 2), u.1 / √(u.1 ^ 2 + u.2 ^ 2))

lemma len_pos {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < √(u.1 ^ 2 + u.2 ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  by_contra h
  have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  exact hu (Prod.ext h1 h2)

lemma nrm_unit {u : ℝ × ℝ} (hu : u ≠ 0) : IsUnitV (nrm u) := by
  have h := len_pos hu
  have h2 : √(u.1 ^ 2 + u.2 ^ 2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)
  simp only [IsUnitV, nrm, div_pow, neg_sq]
  rw [← add_div, h2, div_eq_one_iff_eq (by rw [← h2]; positivity)]; ring

lemma dot_nrm (u : ℝ × ℝ) : dot (nrm u) u = 0 := by simp only [dot, nrm]; ring

lemma dot_tr_nrm (y u : ℝ × ℝ) : dot y (tr (nrm u)) = -(dot y u) / √(u.1 ^ 2 + u.2 ^ 2) := by
  simp only [dot, nrm, tr]; ring

lemma nrm_neg (u : ℝ × ℝ) : nrm (-u) = -nrm u := by
  simp [nrm, neg_div]

lemma dot_sub (y x x' : ℝ × ℝ) : dot y (x - x') = dot y x - dot y x' := by simp [dot]; ring
lemma dot_neg_right (y x : ℝ × ℝ) : dot y (-x) = -dot y x := by simp [dot]; ring
lemma dot_neg_left (y x : ℝ × ℝ) : dot (-y) x = -dot y x := by simp [dot]; ring
lemma dot_comm (y x : ℝ × ℝ) : dot y x = dot x y := by simp [dot]; ring

open Classical in
/-- The finite set of edge normals. -/
noncomputable def edges (V : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  ((V ×ˢ V).image fun p => nrm (p.1 - p.2)).filter (IsEdge V)

/-- A unit vector orthogonal to `u ≠ 0` is `± nrm u`. -/
lemma eq_nrm {n u : ℝ × ℝ} (hn : IsUnitV n) (hu : u ≠ 0) (h : dot n u = 0) :
    n = nrm u ∨ n = nrm (-u) := by
  have hm := nrm_unit hu
  have hl := len_pos hu
  set m := nrm u with hm'
  -- `n = c • m` with `c² = 1`
  have h1 : dot n (tr m) = 0 := by rw [hm', dot_tr_nrm, h]; simp
  have e1 : n.1 = dot n m * m.1 := by
    have := hm; unfold IsUnitV at this; simp only [dot, tr] at h1 ⊢
    linear_combination (-n.1) * this - m.2 * h1
  have e2 : n.2 = dot n m * m.2 := by
    have := hm; unfold IsUnitV at this; simp only [dot, tr] at h1 ⊢
    linear_combination (-n.2) * this + m.1 * h1
  have h2 : (dot n m) ^ 2 = 1 := by
    unfold IsUnitV at hn hm
    rw [e1, e2] at hn
    linear_combination hn - (dot n m) ^ 2 * hm
  rcases (pow_eq_one_iff_cases.mp h2 |>.resolve_left two_ne_zero |>.imp id And.left) with h3 | h3
  · left; rw [h3] at e1 e2; exact Prod.ext (by rw [e1, one_mul]) (by rw [e2, one_mul])
  · right; rw [h3] at e1 e2; rw [nrm_neg, ← hm']
    exact Prod.ext (by rw [e1]; simp) (by rw [e2]; simp)

lemma mem_edges {V : Finset (ℝ × ℝ)} {n : ℝ × ℝ} : n ∈ edges V ↔ IsEdge V n := by
  classical
  unfold edges
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hn, v, hv, v', hv', hne, he, -⟩
  have hu : v - v' ≠ 0 := sub_ne_zero.mpr hne
  rw [Finset.mem_image]
  rcases eq_nrm hn hu (by rw [dot_sub, he, sub_self]) with h | h
  · exact ⟨(v, v'), Finset.mk_mem_product hv hv', h.symm⟩
  · exact ⟨(v', v), Finset.mk_mem_product hv' hv, by rw [h]; simp⟩

variable {μ : Measure (ℝ × ℝ)} {V : Finset (ℝ × ℝ)}

/-- Along the normal `n` of a segment, far out the maximizing vertices of `y` maximize `n`. -/
lemma exposed_of_far {n v : ℝ × ℝ} (hn : IsUnitV n) (V : Finset (ℝ × ℝ)) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r₀, ∀ y, r₀ ≤ l1 y → |dot y (tr n)| ≤ K → 0 ≤ dot y n → (∀ x ∈ V, dot y x ≤ dot y v) →
      ∀ x ∈ V, dot n x ≤ dot n v := by
  obtain ⟨g, hg, hgap⟩ := finite_gap V fun x => dot n x - dot n v
  obtain ⟨B, hB, hb⟩ := finite_bound V fun x => |dot (tr n) (x - v)|
  refine ⟨2 * (K * B / g + 1 + K), fun y hy ht hp hmax x hx => ?_⟩
  rcases hgap x hx with h | h
  · linarith
  exfalso
  have h1 := l1_frame hn y
  rw [abs_of_nonneg hp] at h1
  have h2 : K * B / g + 1 ≤ dot y n := by linarith
  have h3 := hmax x hx
  have h4 : dot y (x - v) = dot y n * dot n (x - v) + dot y (tr n) * dot (tr n) (x - v) :=
    dot_frame hn _ _
  rw [dot_sub, dot_sub] at h4
  have h5 : |dot y (tr n) * dot (tr n) (x - v)| ≤ K * B := by
    rw [abs_mul]; exact mul_le_mul ht (hb x hx) (abs_nonneg _) hK
  have h6 := neg_abs_le (dot y (tr n) * dot (tr n) (x - v))
  have h7 : (K * B / g + 1) * g ≤ dot y n * (dot n x - dot n v) :=
    mul_le_mul h2 h hg.le hp
  have h8 : (K * B / g + 1) * g = K * B + g := by field_simp
  linarith

lemma pair_edge {v v' : ℝ × ℝ} (hv : v ∈ V) (hv' : v' ∈ V) (hne : v ≠ v') {K : ℝ} (hK : 0 ≤ K) :
    ∃ L > 0, ∃ r₀, ∀ y, r₀ ≤ l1 y → (∀ x ∈ V, dot y x ≤ dot y v) → dot y v - dot y v' ≤ K →
      ∃ n, IsEdge V n ∧ |dot y (tr n)| < L ∧ 0 < dot y n := by
  have hu : v - v' ≠ 0 := sub_ne_zero.mpr hne
  have hl := len_pos hu
  set l := √((v - v').1 ^ 2 + (v - v').2 ^ 2) with hldef
  have hun := nrm_unit hu
  have hun' := nrm_unit (neg_ne_zero.mpr hu)
  obtain ⟨r1, h1⟩ := exposed_of_far (v := v) hun V (K := K / l) (by positivity)
  obtain ⟨r2, h2⟩ := exposed_of_far (v := v) hun' V (K := K / l) (by positivity)
  refine ⟨K / l + 1, by positivity, max (max r1 r2) (2 * (K / l + 1)), fun y hy hmax hK' => ?_⟩
  have hy1 : r1 ≤ l1 y := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
  have hy2 : r2 ≤ l1 y := ((le_max_right _ _).trans (le_max_left _ _)).trans hy
  have hy3 : 2 * (K / l + 1) ≤ l1 y := (le_max_right _ _).trans hy
  have ht : |dot y (tr (nrm (v - v')))| ≤ K / l := by
    rw [dot_tr_nrm, ← hldef, abs_div, abs_neg, abs_of_pos hl, dot_sub,
      abs_of_nonneg (by linarith [hmax v' hv'])]
    gcongr
  have ht' : |dot y (tr (nrm (-(v - v'))))| ≤ K / l := by
    have : tr (nrm (-(v - v'))) = -tr (nrm (v - v')) := by rw [nrm_neg]; simp [tr]
    rw [this, dot_neg_right, abs_neg]; exact ht
  have hne0 : dot y (nrm (v - v')) ≠ 0 := fun h0 => by
    have := l1_frame hun y
    rw [h0, abs_zero] at this; linarith
  have hd : dot (nrm (v - v')) v = dot (nrm (v - v')) v' := by
    have := dot_nrm (v - v'); rw [dot_sub] at this; linarith
  rcases lt_or_gt_of_ne hne0 with h | h
  · have hp : 0 < dot y (nrm (-(v - v'))) := by rw [nrm_neg, dot_neg_right]; linarith
    refine ⟨nrm (-(v - v')), ⟨hun', v, hv, v', hv', hne, ?_, h2 y hy2 ht' hp.le hmax⟩,
      by linarith, hp⟩
    rw [nrm_neg, dot_neg_left, dot_neg_left, hd]
  · exact ⟨nrm (v - v'), ⟨hun, v, hv, v', hv', hne, hd, h1 y hy1 ht h.le hmax⟩, by linarith, h⟩

/-- **Dichotomy.** -/
lemma dichotomy (H : Hull μ V) {K : ℝ} (hK : 0 ≤ K) :
    ∃ L > 0, ∃ r₀, ∀ y, r₀ ≤ l1 y →
      (∃ n ∈ edges V, |dot y (tr n)| < L ∧ 0 < dot y n) ∨
      ∃ v ∈ V, ∀ᵐ x ∂μ, x ≠ v → dot y x ≤ dot y v - K := by
  classical
  obtain ⟨d, hd, hgap⟩ := H.gap
  have hV : V.Nonempty := let ⟨v, hv, _⟩ := H.two; ⟨v, hv⟩
  have hp : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), ∃ L > 0, ∃ r₀, p.1 ∈ V → p.2 ∈ V → p.1 ≠ p.2 →
      ∀ y, r₀ ≤ l1 y → (∀ x ∈ V, dot y x ≤ dot y p.1) → dot y p.1 - dot y p.2 ≤ K →
      ∃ n, IsEdge V n ∧ |dot y (tr n)| < L ∧ 0 < dot y n := fun p => by
    by_cases h : p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2
    · obtain ⟨L, hL, r₀, h1⟩ := pair_edge h.1 h.2.1 h.2.2 hK
      exact ⟨L, hL, r₀, fun _ _ _ => h1⟩
    · exact ⟨1, one_pos, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose L hL r₀ hr using hp
  obtain ⟨L', hL', hLb⟩ := finite_bound (V ×ˢ V) L
  obtain ⟨r', hr', hrb⟩ := finite_bound (V ×ˢ V) r₀
  refine ⟨L', hL', max r' (K / d), fun y hy => ?_⟩
  obtain ⟨v, hv, hmax⟩ := V.exists_max_image (dot y) hV
  by_cases hclose : ∃ v' ∈ V, v ≠ v' ∧ dot y v - dot y v' ≤ K
  · left
    obtain ⟨v', hv', hne, hc⟩ := hclose
    have hm : (v, v') ∈ V ×ˢ V := Finset.mk_mem_product hv hv'
    obtain ⟨n, hn, h1, h2⟩ := hr (v, v') hv hv' hne y
      ((hrb _ hm).trans ((le_max_left _ _).trans hy)) hmax hc
    exact ⟨n, mem_edges.mpr hn, h1.trans_le (hLb _ hm), h2⟩
  · right
    push Not at hclose
    refine ⟨v, hv, ?_⟩
    filter_upwards [hgap] with x hx hxv
    rcases hx with hx | hx
    · linarith [hclose x hx (Ne.symm hxv)]
    · obtain ⟨w, hw, h1⟩ := hx y
      have h2 := hmax w hw
      have h3 : K ≤ d * l1 y := by
        have := (le_max_right r' (K / d)).trans hy
        rwa [div_le_iff₀' hd] at this
      linarith

/-- There is at least one edge. -/
lemma edges_nonempty (H : Hull μ V) : (edges V).Nonempty := by
  classical
  by_contra hcon
  have hno : ∀ n, ¬ IsEdge V n := fun n hn => hcon ⟨n, mem_edges.mpr hn⟩
  obtain ⟨a, ha, b, hb, hab⟩ := H.two
  have hV : V.Nonempty := ⟨a, ha⟩
  set U : ℝ × ℝ → Set (ℝ × ℝ) := fun v => {y | ∀ v' ∈ V, v' ≠ v → dot y v' < dot y v} with hU
  have hUo : ∀ v, IsOpen (U v) := fun v => by
    have : U v = ⋂ v' ∈ V, {y | v' ≠ v → dot y v' < dot y v} := by ext y; simp [hU]
    rw [this]
    refine isOpen_biInter_finset fun v' _ => ?_
    by_cases h : v' = v
    · simp [h]
    · simpa [h] using isOpen_lt (continuous_dot v') (continuous_dot v)
  -- away from zero the maximizer is unique
  have hcov : ∀ y : ℝ × ℝ, y ≠ 0 → ∃ v ∈ V, y ∈ U v := fun y hy => by
    obtain ⟨v, hv, hmax⟩ := V.exists_max_image (dot y) hV
    refine ⟨v, hv, fun v' hv' hne => lt_of_le_of_ne (hmax v' hv') fun he => ?_⟩
    have hl := len_pos hy
    set l := √(y.1 ^ 2 + y.2 ^ 2) with hldef
    have h2 : l ^ 2 = y.1 ^ 2 + y.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hdot : ∀ x, dot (y.1 / l, y.2 / l) x = dot y x / l := fun x => by
      simp only [dot]; ring
    refine hno (y.1 / l, y.2 / l) ⟨?_, v, hv, v', hv', Ne.symm hne, ?_, fun x hx => ?_⟩
    · simp only [IsUnitV, div_pow]
      rw [← add_div, h2, div_eq_one_iff_eq (by rw [← h2]; positivity)]
    · rw [hdot, hdot, he]
    · rw [hdot, hdot]; have := hmax x hx; gcongr
  have hc : IsPreconnected ({(0 : ℝ × ℝ)}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, Module.finrank_prod]; norm_num) 0).isPreconnected
  have hy0 : ((1:ℝ), (0:ℝ)) ≠ (0 : ℝ × ℝ) := fun h => by simpa using congrArg Prod.fst h
  obtain ⟨v, hv, hv1⟩ := hcov _ hy0
  have hsub : ({(0 : ℝ × ℝ)}ᶜ) ⊆ U v := by
    refine hc.subset_left_of_subset_union (hUo v)
      (isOpen_biUnion fun w (_ : w ∈ {w ∈ V | w ≠ v}) => hUo w) ?_ ?_ ⟨_, hy0, hv1⟩
    · rw [Set.disjoint_left]
      rintro y hy hy'
      obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hy'
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
      exact absurd (hy w hw1 hw2) (not_lt.mpr (hyw v hv (Ne.symm hw2)).le)
    · intro y hy
      obtain ⟨w, hw, hyw⟩ := hcov y hy
      by_cases h : w = v
      · left; rwa [h] at hyw
      · right; exact mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩, hyw⟩
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ V, w ≠ v := by
    by_cases h : a = v
    · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, ha, h⟩
  have h1 := hsub (show _ ∈ _ from hy0) w hw hwv
  have h2 := hsub (show -((1:ℝ), (0:ℝ)) ∈ _ from neg_ne_zero.mpr hy0) w hw hwv
  rw [dot_neg_left, dot_neg_left] at h2
  linarith

/-- Support height in the direction `n`. -/
noncomputable def hh (V : Finset (ℝ × ℝ)) (n : ℝ × ℝ) : ℝ :=
  if h : V.Nonempty then V.sup' h (dot n) else 0

lemma hh_eq {n v : ℝ × ℝ} (hv : v ∈ V) (h : ∀ x ∈ V, dot n x ≤ dot n v) : hh V n = dot n v := by
  unfold hh
  rw [dif_pos ⟨v, hv⟩]
  exact le_antisymm (Finset.sup'_le _ _ h) (Finset.le_sup' (dot n) hv)

lemma le_hh {n x : ℝ × ℝ} (hx : x ∈ V) : dot n x ≤ hh V n := by
  unfold hh; rw [dif_pos ⟨x, hx⟩]; exact Finset.le_sup' (dot n) hx

lemma edge_two {n : ℝ × ℝ} (h : n ∈ edges V) :
    IsUnitV n ∧ ∃ v ∈ V, ∃ v' ∈ V, v ≠ v' ∧ dot n v = hh V n ∧ dot n v' = hh V n := by
  obtain ⟨h1, v, hv, v', hv', hne, he, hm⟩ := mem_edges.mp h
  exact ⟨h1, v, hv, v', hv', hne, (hh_eq hv hm).symm, by rw [← he, hh_eq hv hm]⟩

/-- Support points off an edge are uniformly below it. -/
lemma edge_gap (H : Hull μ V) : ∃ δ > 0, ∀ n ∈ edges V, ∀ᵐ x ∂μ,
    (x ∈ V ∧ dot n x = hh V n) ∨ dot n x ≤ hh V n - δ := by
  obtain ⟨d, hd, hgap⟩ := H.gap
  obtain ⟨g, hg, h⟩ := finite_gap (edges V ×ˢ V) fun p => hh V p.1 - dot p.1 p.2
  refine ⟨min g d, lt_min hg hd, fun n hn => ?_⟩
  filter_upwards [hgap] with x hx
  rcases hx with hx | hx
  · rcases h (n, x) (Finset.mk_mem_product hn hx) with h1 | h1
    · exact Or.inl ⟨hx, le_antisymm (le_hh hx) (by simpa using h1)⟩
    · right; have := min_le_left g d; simp only at h1; linarith
  · obtain ⟨v, hv, h1⟩ := hx n
    right
    have h2 := le_hh (n := n) hv
    have h3 := (l1_unit (edge_two hn).1).1
    have h4 := min_le_right g d
    nlinarith

lemma weight_pos (H : Hull μ V) : ∃ c > 0, ∀ v ∈ V, c ≤ μ.real {v} * gw v := by
  obtain ⟨g, hg, h⟩ := finite_gap V fun v => μ.real {v} * gw v
  exact ⟨g, hg, fun v hv => (h v hv).resolve_left
    (not_le.mpr (mul_pos (H.atom v hv) (gw_pos v)))⟩

/-- Tubes around different edge normals are disjoint far out. -/
lemma tubes_disjoint (V : Finset (ℝ × ℝ)) {L : ℝ} (hL : 0 ≤ L) :
    ∃ r₀ > 0, ∀ n ∈ edges V, ∀ n' ∈ edges V, n ≠ n' → ∀ y, r₀ ≤ dot y n → |dot y (tr n)| ≤ L →
      r₀ ≤ dot y n' → |dot y (tr n')| ≤ L → False := by
  have hp : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), ∃ r₀, p.1 ∈ edges V → p.2 ∈ edges V → p.1 ≠ p.2 → ∀ y,
      r₀ ≤ dot y p.1 → |dot y (tr p.1)| ≤ L → r₀ ≤ dot y p.2 → |dot y (tr p.2)| ≤ L → False := by
    rintro ⟨n, n'⟩
    by_cases h : n ∈ edges V ∧ n' ∈ edges V ∧ n ≠ n'
    swap
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
    obtain ⟨h1, h2, h3⟩ := h
    have hn := (edge_two h1).1
    have hn' := (edge_two h2).1
    set c := dot n n' with hc
    have hc1 : c < 1 := by
      have e : (n.1 - n'.1) ^ 2 + (n.2 - n'.2) ^ 2 = 2 - 2 * c := by
        unfold IsUnitV at hn hn'; simp only [hc, dot]; linear_combination hn + hn'
      by_contra h
      have a1 : n.1 - n'.1 = 0 := by nlinarith [sq_nonneg (n.1 - n'.1), sq_nonneg (n.2 - n'.2)]
      have a2 : n.2 - n'.2 = 0 := by nlinarith [sq_nonneg (n.1 - n'.1), sq_nonneg (n.2 - n'.2)]
      exact h3 (Prod.ext (by linarith) (by linarith))
    refine ⟨2 * L / (1 - c) + 2 * L + 1, fun _ _ _ y h4 h5 h6 h7 => ?_⟩
    have b1 : dot y n' ≤ dot y n * c + 2 * L := by
      have := dot_frame hn y n'
      have h8 : |dot y (tr n) * dot (tr n) n'| ≤ L * 2 := by
        rw [abs_mul]
        refine mul_le_mul h5 ?_ (abs_nonneg _) hL
        have a1 := abs_coord_le_one hn
        have a2 := abs_coord_le_one hn'
        simp only [dot, tr]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg]
        nlinarith [abs_nonneg n.1, abs_nonneg n.2, abs_nonneg n'.1, abs_nonneg n'.2]
      linarith [le_abs_self (dot y (tr n) * dot (tr n) n')]
    have b2 : dot y n ≤ dot y n' * c + 2 * L := by
      have := dot_frame hn' y n
      rw [dot_comm n' n, ← hc] at this
      have h8 : |dot y (tr n') * dot (tr n') n| ≤ L * 2 := by
        rw [abs_mul]
        refine mul_le_mul h7 ?_ (abs_nonneg _) hL
        have a1 := abs_coord_le_one hn
        have a2 := abs_coord_le_one hn'
        simp only [dot, tr]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg]
        nlinarith [abs_nonneg n.1, abs_nonneg n.2, abs_nonneg n'.1, abs_nonneg n'.2]
      linarith [le_abs_self (dot y (tr n') * dot (tr n') n)]
    have hs : 0 < 1 - c := by linarith
    have hq : 0 ≤ 2 * L / (1 - c) := by positivity
    have e : 2 * L / (1 - c) * (1 - c) = 2 * L := by field_simp
    have h9 : (dot y n + dot y n') * (1 - c) ≤ 4 * L := by nlinarith
    have h10 : 2 * (2 * L / (1 - c) + 2 * L + 1) * (1 - c) ≤ (dot y n + dot y n') * (1 - c) :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    nlinarith
  choose r₀ hr using hp
  obtain ⟨C, hC, h⟩ := finite_bound (edges V ×ˢ edges V) r₀
  refine ⟨C, hC, fun n hn n' hn' hne y h1 h2 h3 h4 => ?_⟩
  have := h (n, n') (Finset.mk_mem_product hn hn')
  exact hr (n, n') hn hn' hne y (this.trans h1) h2 (this.trans h3) h4

end InfoTheory.PaperProofs.PolygonalGaussianSupport
