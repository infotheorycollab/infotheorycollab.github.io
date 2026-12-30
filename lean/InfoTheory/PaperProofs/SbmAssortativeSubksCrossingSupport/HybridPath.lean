import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.HybridBounds
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeApply

open MeasureTheory Set
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

def pathCost {q : ℕ} (c p t : ℝ) (P : Posterior q) := pathD c p t P.val
variable {q : ℕ} {c p t : ℝ}

set_option maxHeartbeats 900000 in
lemma pathCost_cont (hq : 3 ≤ q) (hp : p ∈ Ioo (0:ℝ) 1) (ht : t ∈ domain q) (c : ℝ) :
    Continuous (pathCost (q := q) c p t) := by
  have hh := continuous_tree_hybrid (show 2 ≤ q by omega) c
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  refine continuous_tsum (f := fun (j : ℕ) (P : Posterior q) =>
    p^j * hybrid c (potts (t^(j+1)) P.val)) (fun j => continuous_const.mul
      (hh.comp (treeEdge_cont hq (pow_domain hq ht (j+1)))))
      ((summable_geometric_of_lt_one hp.1.le hp.2).mul_right B) ?_
  intro j P
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp.1.le _)]
  exact mul_le_mul_of_nonneg_left
    (hB (treeEdge hq (pow_domain hq ht (j+1)) P) (mem_univ _)) (pow_nonneg hp.1.le _)

lemma pathCost_nn (hq : 3 ≤ q) (hp : 0 ≤ p) (ht : t ∈ domain q) (hc : 0 ≤ c)
    (P : Posterior q) : 0 ≤ pathCost c p t P :=
  tsum_nonneg fun j => mul_nonneg (pow_nonneg hp j)
    (hybrid_nn_tree (by omega : 2 ≤ q) hc (treeEdge hq (pow_domain hq ht (j+1)) P))

lemma pathCost_step (hq : 3 ≤ q) (hp : p ∈ Ioo (0:ℝ) 1) (ht : t ∈ domain q)
    (c : ℝ) (P : Posterior q) :
    pathCost c p t P = hybrid c (treeEdge hq ht P).val + p * pathCost c p t (treeEdge hq ht P) := by
  unfold pathCost pathD
  rw [(pathD_summable hq hp.1.le hp.2 ht c P.val).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.zero_add, pow_zero, pow_one, one_mul]
  congr 1
  apply tsum_congr
  intro j
  rw [pow_succ p, mul_comm (p^j), mul_assoc]
  have he : potts (t^(j+1+1)) P.val = potts (t^(j+1)) (treeEdge hq ht P).val := by
    ext i
    simp only [treeEdge,potts,pow_succ]
    ring
  rw [he]

lemma tree_cost_bound (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : p ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ domain q) (ht1 : t < 1) (hne : t ≠ 0) (edge : 0 < t → Edge q c)
    (P : Posterior q) :
    pathCost c p t P ≤ maxR q c p t * hybrid c P.val := by
  by_cases hu : P.val = fun _ => 1 / (q:ℝ)
  · have he (u : ℝ) : potts u P.val = P.val := by ext i; rw [hu]; unfold potts; ring
    have hq' : (q:ℝ) ≠ 0 := by positivity
    have hz : hybrid c P.val = 0 := by simp [hu,hybrid,hq']
    simp [pathCost,pathD,he,hz]
  exact pathD_bound hq hc hp.1.le hp.2 ht1 (((domain_iff (by omega : 2 ≤ q)).mp ht).1)
    hne edge P.property hu

lemma maxR_pos_tree (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : p ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ domain q) (hne : t ≠ 0) : 0 < maxR q c p t := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := by simp
  apply lt_of_lt_of_le _ (pathR_le_maxR hq hc hp.1.le hp.2 ht h0)
  unfold pathR
  rw [(pathR_summable hq hc hp.1.le hp.2 ht h0).tsum_eq_zero_add]
  apply add_pos_of_pos_of_nonneg
  · simp only [Nat.zero_add,pow_zero,pow_one,one_mul,R,mul_zero]
    have h := H_offset_pos hq hc (unit_domain hq h0)
    exact div_pos (mul_pos (sq_pos_of_ne_zero hne) h) h
  exact tsum_nonneg fun i => mul_nonneg (pow_nonneg hp.1.le _)
    (R_nonneg_path hq hc (pow_domain hq ht _) h0)


run_cmd do
  for result in #[``pathCost_cont, ``pathCost_nn, ``pathCost_step, ``tree_cost_bound, ``maxR_pos_tree] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
