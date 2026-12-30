import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Axis
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Exchange

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric MeasureTheory Real

variable {m : ℕ} [NeZero m] {a t : ℝ}

theorem occupied_bound (ha : 0 < a) (ht : 0 ≤ t) (ht' : t < 1)
    (S : Finset (E (m+1))) (hb : ∀ y ∈ S, ‖y‖ ≤ 1) :
    volume.real (occupied (S:Set (E (m+1))) (2*a)) ≤
      (radius a t)^(m+1) * v (m+1) +
      S.card * ((2*a)^(m+1) * (cap (m+1) t * v (m+1))) := by
  let W := closedBall (0:E (m+1)) (radius a t)
  let U := fun x => ball x (2*a) \ W
  have hu : occupied (S:Set (E (m+1))) (2*a) ⊆ W ∪ ⋃ x ∈ S, U x := by
    intro y hy
    by_cases h : y ∈ W
    · exact Or.inl h
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨x,hx,hxy,h⟩)
  have hf (x : E (m+1)) : volume (U x) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top
  apply (measureReal_mono hu (measure_union_lt_top measure_closedBall_lt_top
    (measure_biUnion_lt_top (f:=U) S.finite_toSet (fun x _ => hf x))).ne).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · unfold W
    rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball]
    exact le_of_eq (volume_ball _ _ (sqrt_nonneg _))
  · apply (measureReal_biUnion_finset_le S U).trans
    exact (Finset.sum_le_sum (fun y hy => outside_bound ha ht ht' (hb y hy))).trans_eq
      (by simp)

theorem cluster_cost (ha : 0 < a) (ht : 0 ≤ t) (ht' : t < 1)
    (S : Finset (E (m+1))) (hb : ∀ y ∈ S, ‖y‖ ≤ 1)
    (hs : Sep a (S:Set (E (m+1)))) {K : ℝ} (hk : cap (m+1) t ≤ K) :
    (1 - (2*D (m+1))^(m+1) * K) * (S.card * a^(m+1)) ≤
      (D (m+1) * radius a t)^(m+1) := by
  have hp := v_pos (m+1)
  have hd : 0 ≤ Delta (m+1) := by
    have h := (density_interval (∅:Set (E (m+1))) 1).1
    exact h.trans (le_csSup (densities_bdd _) ⟨∅,1,one_pos,by simp [Sep],trivial,rfl⟩)
  have he := (eviction ha hs hb).trans
    (mul_le_mul_of_nonneg_left (occupied_bound ha ht ht' S hb) hd)
  have hpow : D (m+1) ^ (m+1) = Delta (m+1) :=
    rpow_inv_natCast_pow hd (Nat.succ_ne_zero _)
  rw [mul_pow, mul_pow, hpow]
  rw [mul_pow] at he
  apply le_of_mul_le_mul_right _ hp
  linear_combination he + (Delta (m+1)*2^(m+1)*(S.card:ℝ)*a^(m+1)*v (m+1)) * hk

open Lean in
run_cmd do
  for result in [``occupied_bound, ``cluster_cost] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
