import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonFloors
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonNormalized

/-! A fixed-width interval beneath the cutoff eventually certifies every
strictly larger integer witness distance. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Filter Topology
variable {a u R C e : ℝ} {L n i w : ℕ}

theorem edges (ha : 0 ≤ a) (hu : 0 < u ∧ u < 1/2)
    (hR : upRate a u 0 + downRate a u 0 < R)
    (hC : C < sqrt (upRate a u 0 * downRate a u 0)) (L : ℕ) :
    ∀ᶠ n in atTop, ∀ j ∈ Finset.range (L+2),
      rising a u j n + falling a u (j+1) n < R ∧
      C < sqrt (rising a u j n * falling a u j n) := by
  refine (eventually_all_finset _).mpr fun j _ => ?_
  have h₁ := (edge_limit ha hu j).1
  have h₂ := (edge_limit ha hu j).2
  have h₃ := (edge_limit ha hu (j+1)).2
  exact ((h₁.add h₃).eventually (gt_mem_nhds hR)).and
    ((h₁.mul h₂).sqrt.eventually (lt_mem_nhds hC))

theorem scaled_le {x y : ℝ} (hn : 0 < n) (hc : C < sqrt ((n*x)*(n*y))) :
    C/n ≤ sqrt (x*y) := by
  rw [show (n*x)*(n*y)=(n:ℝ)^2*(x*y) by ring,sqrt_mul (sq_nonneg _),
    sqrt_sq (Nat.cast_nonneg n)] at hc
  exact (div_le_iff₀' (by positivity : 0 < (n:ℝ))).mpr hc.le

theorem edge_rows (hn : 2*index a n ≤ n) (h₀ : 0 < n) (x : Slice n (index a n))
    (hk : index u n ≤ index a n) (hi : 0 < i) (hi' : i < index u n)
    (hj : index u n-i ≤ L+1)
    (h : ∀ j ∈ Finset.range (L+2),
      rising a u j n + falling a u (j+1) n < R ∧
      C < sqrt (rising a u j n * falling a u j n)) :
    1-R/n ≤ step hn (scale n) i i ∧
    C/n ≤ sqrt (step hn (scale n) i (i+1)*step hn (scale n) (i+1) i) := by
  have hh := h (index u n-i) (Finset.mem_range.mpr (by omega))
  have h₁ := up_normal hn (show i+1 ≤ index a n by omega)
  have h₂ := down_normal hn (show i+1 ≤ index a n by omega)
  have h₃ := down_normal hn (show i-1+1 ≤ index a n by omega)
  rw [Nat.sub_add_cancel hi] at h₃
  unfold rising falling at hh
  rw [show index u n-(index u n-i)=i by omega,
    show index u n-(index u n-i+1)=i-1 by omega,← h₁,← h₂,← h₃] at hh
  refine ⟨?_,scaled_le h₀ hh.2⟩
  rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [hh.1,congrArg (fun a : ℝ => (n:ℝ)*a) (three_step hn x (scale n) hi (by omega))]

theorem witness_loss (he : 0 < e)
    (h : ((L:ℝ)+1)*R - L*(2*C) < ((L:ℝ)+1)*(e/2)) :
    ∀ᶠ n : ℕ in atTop,
    ((L:ℝ)+1)*(1-scale n*index (e/2) n) <
      ((L:ℝ)+1)*(1-R/n)+L*(2*(C/n)) := by
  have ht := (index_limit (show 0 ≤ e/2 by linarith)).const_mul ((L:ℝ)+1)
  filter_upwards [ht.eventually (lt_mem_nhds h),eventually_gt_atTop 0] with n hn hn'
  have h₁ : 0 < (n:ℝ) := by positivity
  change ((L:ℝ)+1)*R - L*(2*C) < ((L:ℝ)+1)*((index (e/2) n:ℝ)/n) at hn
  unfold scale
  field_simp at hn ⊢
  linarith only [hn]

end
open Lean Elab Command in
run_cmd do
  for result in #[``edges,``scaled_le,``edge_rows,``witness_loss] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
