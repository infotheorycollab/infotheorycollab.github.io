import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! Clipping all rates at once. A rational polygon is encoded by
the upper bound on the second rate and the upper bound on the sum.
Both coefficients are nonnegative even for rows of zero information. -/

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

def fadingPoly (u : ℚ × ℚ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ u.1 ∧ z.1 + z.2 ≤ u.2}

def innerPoly (a b c τ : ℚ) : ℚ × ℚ :=
  (max 0 (b - 4*τ), min (max 0 (a - 2*τ)) (max 0 (c + b - 6*τ)))

theorem innerPoly_sound {a b c τ : ℚ} {A B C : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h₁ : (a:ℝ) - 2*τ ≤ A) (h₂ : (b:ℝ) - 4*τ ≤ B) (h₃ : (c:ℝ) - 2*τ ≤ C)
    {z : ℝ × ℝ} (hz : z ∈ fadingPoly (innerPoly a b c τ)) :
    0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ B ∧ z.1 + z.2 ≤ A ∧ z.1 + z.2 ≤ C+B := by
  simp only [fadingPoly,Set.mem_setOf_eq,innerPoly] at hz
  push_cast at hz
  obtain ⟨hx,hy,hb',hs⟩ := hz
  obtain ⟨ha',hc'⟩ := le_min_iff.mp hs
  exact ⟨hx,hy,hb'.trans (max_le hb h₂),ha'.trans (max_le ha h₁),
    hc'.trans (max_le (add_nonneg hc hb) (by linarith only [h₂,h₃]))⟩

private theorem positive_part_sum {x y r d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (h : x + y ≤ r+d) :
    max 0 (x-d) + max 0 (y-d) ≤ max 0 r := by
  simp only [max_def]
  split_ifs <;> linarith

theorem innerPoly_cover {a b c τ : ℚ} (ht : 0 < τ) {z : ℝ × ℝ}
    (hx : 0 ≤ z.1) (hy : 0 ≤ z.2)
    (h₁ : z.1 + z.2 ≤ (a:ℝ) + 7*τ) (h₂ : z.2 ≤ (b:ℝ) + 14*τ)
    (h₃ : z.1 + z.2 ≤ (c:ℝ) + b + 21*τ) :
    ∃ y ∈ fadingPoly (innerPoly a b c τ), dist z y ≤ 27*(τ:ℝ) := by
  have ht' : 0 < (τ:ℝ) := by exact_mod_cast ht
  let d : ℝ := 27*τ
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨(max 0 (z.1-d),max 0 (z.2-d)),?_,?_⟩
  · simp only [fadingPoly,Set.mem_setOf_eq,innerPoly]
    push_cast
    exact ⟨le_max_left _ _,le_max_left _ _,
      max_le_max le_rfl (by unfold d; linarith only [h₂,ht']),
      le_min (positive_part_sum hx hy hd (by unfold d; linarith only [h₁,ht']))
        (positive_part_sum hx hy hd (by unfold d; linarith only [h₃]))⟩
  · have he (x : ℝ) (h : 0 ≤ x) : dist x (max 0 (x-d)) ≤ d := by
      rw [Real.dist_eq,abs_le]
      have h' : max 0 (x-d) ≤ x := max_le h (sub_le_self _ hd)
      exact ⟨by linarith,by linarith [le_max_right (0:ℝ) (x-d)]⟩
    exact max_le (he _ hx) (he _ hy)

theorem fadingPoly_hausdorff {S : Set (ℝ × ℝ)} {T : Finset (ℚ × ℚ)} {τ : ℝ} (ht : 0 < τ)
    (hsub : (⋃ u ∈ T, fadingPoly u) ⊆ closure S)
    (h : ∀ z ∈ S, ∃ u ∈ T, ∃ y ∈ fadingPoly u, dist z y ≤ 27*τ) :
    Metric.hausdorffDist (⋃ u ∈ T, fadingPoly u) (closure S) ≤ 28*τ := by
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · exact fun x hx => ⟨x,hsub hx,by rw [dist_self]; positivity⟩
  · intro z hz
    obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hz τ ht
    obtain ⟨u,hu,y,hy,he⟩ := h x hx
    exact ⟨y,Set.mem_iUnion₂.mpr ⟨u,hu,hy⟩,(dist_triangle z x y).trans (by linarith)⟩

open Lean in
run_cmd do
  for decl in [``fadingPoly,``innerPoly,``innerPoly_sound,``innerPoly_cover,``fadingPoly_hausdorff] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
