import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Face-to-face gluing in Step 6 of strictness. -/
namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def powerGap (c d x : E) := ‖x-d‖ ^ 2 - ‖x-c‖ ^ 2

theorem power_affine (c d x y : E) (a b : ℝ) (hab : a+b=1) :
    powerGap c d (a • x + b • y) = a * powerGap c d x + b * powerGap c d y := by
  simp only [powerGap, norm_sub_sq_real, inner_add_left, real_inner_smul_left]
  linear_combination (‖c‖ ^ 2 - ‖d‖ ^ 2) * hab

/-- On the zero set, the hull can only use generators of zero gap. -/
theorem power_hull (c d : E) (A B : Set E)
    (h : ∀ x ∈ A, 0 ≤ powerGap c d x ∧ (powerGap c d x = 0 → x ∈ B)) :
    ∀ x ∈ convexHull ℝ A, 0 ≤ powerGap c d x ∧
      (powerGap c d x = 0 → x ∈ convexHull ℝ (A ∩ B)) := by
  let S := {x : E | 0 ≤ powerGap c d x ∧ (powerGap c d x = 0 → x ∈ convexHull ℝ (A ∩ B))}
  have incl : A ⊆ S := fun x hx =>
    ⟨(h x hx).1, fun he => subset_convexHull ℝ _ ⟨hx, (h x hx).2 he⟩⟩
  have cv : Convex ℝ S := by
    rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      simpa [this] using (show y ∈ S from ⟨hy, ey⟩)
    rcases hb.eq_or_lt with rfl | hb'
    · have : a = 1 := by linarith
      simpa [this] using (show x ∈ S from ⟨hx, ex⟩)
    have ha₀ := mul_nonneg ha hx
    have hb₀ := mul_nonneg hb hy
    refine ⟨by rw [power_affine c d x y a b hab]; exact add_nonneg ha₀ hb₀, ?_⟩
    intro eq
    rw [power_affine c d x y a b hab] at eq
    apply convex_convexHull ℝ (A ∩ B) (ex ?_) (ey ?_) ha hb hab
    · exact (mul_eq_zero.mp (show a * powerGap c d x = 0 by linarith)).resolve_left ha'.ne'
    · exact (mul_eq_zero.mp (show b * powerGap c d y = 0 by linarith)).resolve_left hb'.ne'
  exact fun _ hx => convexHull_min incl cv hx

/-- Two empty-sphere cells with no extra sites tied on either sphere meet
precisely along the hull of their common vertices. -/
theorem face_to_face (c d : E) (A B : Set E) (W : ℝ)
    (ha : ∀ x ∈ A, ‖x-c‖ ^ 2 = W ∧ W ≤ ‖x-d‖ ^ 2 ∧ (‖x-d‖ ^ 2 = W → x ∈ B))
    (hb : ∀ x ∈ B, ‖x-d‖ ^ 2 = W ∧ W ≤ ‖x-c‖ ^ 2) :
    convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hy⟩
    have h := power_hull c d A B (by
      intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := ha p hp
      unfold powerGap
      exact ⟨by linarith, fun he => h₃ (by linarith)⟩) x hx
    have g := power_hull d c B Set.univ (by
      intro p hp
      obtain ⟨h₁,h₂⟩ := hb p hp
      unfold powerGap
      exact ⟨by linarith, fun _ => Set.mem_univ _⟩) x hy
    apply h.2
    unfold powerGap at *
    linarith [h.1, g.1]
  · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_mono Set.inter_subset_right)


/-- On a sphere every point is exposed, including for an infinite generator set. -/
theorem sphere_vertex (A : Set E) (p c : E) (W : ℝ)
    (hs : ∀ x ∈ A, ‖x-c‖ ^ 2 = W) (hp : ‖p-c‖ ^ 2 = W)
    (hx : p ∈ convexHull ℝ A) : p ∈ A := by
  by_contra hn
  let S := {x : E | powerGap c p x > -W}
  have incl : A ⊆ S := by
    intro x h
    have ne : x ≠ p := fun he => hn (he ▸ h)
    change -W < powerGap c p x
    rw [powerGap, hs x h]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))]
  have cv : Convex ℝ S := by
    intro x hx' y hy a b ha hb hab
    change -W < powerGap c p x at hx'
    change -W < powerGap c p y at hy
    change -W < powerGap c p _
    rw [power_affine c p x y a b hab]
    rcases ha.eq_or_lt with rfl | h
    · have eq : b = 1 := by linarith
      simpa [eq] using hy
    · have h₁ := mul_lt_mul_of_pos_left hx' h
      have h₂ := mul_le_mul_of_nonneg_left hy.le hb
      nlinarith [congrArg (fun t : ℝ => t * W) hab]
  have bad : -W < powerGap c p p := convexHull_min incl cv hx
  simp [powerGap, hp] at bad

/-- A center in the interior of its own cell rules out hidden ties.
The cells need only cover space, with the center of a distinct cell outside
the interior of the given cell. No local finiteness hypothesis is needed. -/
theorem no_extra_site (A : Set E) (c p : E) (W : ℝ)
    (hs : ∀ x ∈ A, ‖x-c‖ ^ 2 = W) (hp : ‖p-c‖ ^ 2 = W)
    (hc : c ∈ interior (convexHull ℝ A)) (hclosed : IsClosed (convexHull ℝ A))
    (cover : ∀ q : E, ∃ (d : E) (B : Set E), q ∈ convexHull ℝ B ∧
      (∀ x ∈ B, ‖x-d‖ ^ 2 = W ∧ W ≤ ‖x-c‖ ^ 2) ∧
      (∀ x ∈ insert p A, W ≤ ‖x-d‖ ^ 2) ∧
      (d = c → B = A)) : p ∈ A := by
  let H := convexHull ℝ (insert p A)
  have ci : c ∈ interior H :=
    interior_mono (convexHull_mono (Set.subset_insert p A)) hc
  have sub : interior H ⊆ convexHull ℝ A := by
    intro q hq
    obtain ⟨d,B,hb,sB,emptyB,unique⟩ := cover q
    have lower (x : E) (hx : x ∈ H) : 0 ≤ powerGap c d x := by
      refine (power_hull c d (insert p A) Set.univ ?_ x hx).1
      intro y hy
      have sy : ‖y-c‖ ^ 2 = W := by
        rcases hy with rfl | hy
        · exact hp
        · exact hs _ hy
      exact ⟨by rw [powerGap, sy]; exact sub_nonneg.mpr (emptyB y hy), fun _ => Set.mem_univ _⟩
    have upper := (power_hull d c B Set.univ (by
      intro x hx
      obtain ⟨he,hle⟩ := sB x hx
      exact ⟨by rw [powerGap, he]; exact sub_nonneg.mpr hle, fun _ => Set.mem_univ _⟩)
      q hb).1
    have le : powerGap c d q ≤ 0 := by unfold powerGap at *; linarith
    have mem : q ∈ closure (openSegment ℝ q d) :=
      segment_subset_closure_openSegment (left_mem_segment ..)
    obtain ⟨x,hxi,a,b,ha,hb',hab,rfl⟩ := mem_closure_iff.mp mem (interior H)
      isOpen_interior hq
    have hh := lower _ (interior_subset hxi)
    rw [power_affine c d q d a b hab] at hh
    have hd : 0 ≤ powerGap c d d := by
      by_contra! hn
      linarith [mul_neg_of_pos_of_neg hb' hn, mul_nonpos_of_nonneg_of_nonpos ha.le le]
    have eq : d = c := by
      simp only [powerGap, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_sub, neg_nonneg] at hd
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))))
    rwa [← unique eq]
  have ch : closure (interior H) = closure H :=
    (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior ⟨c,ci⟩
  apply sphere_vertex A p c W hs hp
  apply closure_minimal sub hclosed
  rw [ch]
  exact subset_closure (subset_convexHull ℝ _ (Set.mem_insert p A))

/-- The global gluing implication, for any collection of empty-sphere
cells with interior circumcenters and the same squared radius. -/
theorem glue_cells {ι : Type*} (X : Set E) (A : ι → Set E) (c : ι → E) (W : ℝ)
    (sites : ∀ i, A i ⊆ X) (sphere : ∀ i, ∀ p ∈ A i, ‖p-c i‖ ^ 2 = W)
    (empty : ∀ i, ∀ p ∈ X, W ≤ ‖p-c i‖ ^ 2)
    (centers : ∀ i, c i ∈ interior (convexHull ℝ (A i)))
    (closed : ∀ i, IsClosed (convexHull ℝ (A i)))
    (cover : ∀ x : E, ∃ i, x ∈ convexHull ℝ (A i))
    (disjoint : ∀ i j, i ≠ j → Disjoint (interior (convexHull ℝ (A i)))
      (interior (convexHull ℝ (A j)))) :
    (∀ i, ∀ p ∈ X, ‖p-c i‖ ^ 2 = W → p ∈ A i) ∧
    (∀ i j, convexHull ℝ (A i) ∩ convexHull ℝ (A j) = convexHull ℝ (A i ∩ A j)) := by
  have ties (i : ι) (p : E) (hp : p ∈ X) (he : ‖p-c i‖ ^ 2 = W) : p ∈ A i := by
    apply no_extra_site (A i) (c i) p W (sphere i) he (centers i) (closed i)
    intro x
    obtain ⟨j,hj⟩ := cover x
    refine ⟨c j, A j, hj, fun y hy => ⟨sphere j y hy, empty i y (sites j hy)⟩,
      fun y hy => empty j y (Set.insert_subset hp (sites i) hy), ?_⟩
    intro eq
    have hji : j = i := by
      by_contra hn
      exact Set.disjoint_left.mp (disjoint j i hn) (centers j) (by rw [eq]; exact centers i)
    exact congrArg A hji
  exact ⟨ties, fun i j => face_to_face (c i) (c j) _ _ W
    (fun y hy => ⟨sphere i y hy, empty j y (sites i hy), ties j y (sites i hy)⟩)
    (fun y hy => ⟨sphere j y hy, empty i y (sites j hy)⟩)⟩

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
