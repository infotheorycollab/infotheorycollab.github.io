import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardReduction

/-! Pointwise information densities for the coding theorem. -/
namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
open Finset Bridge
variable {Z X U I : Type} [Fintype Z] [Fintype X] [Fintype U]
  {Y : I → Type} [∀ i, Fintype (Y i)]

private theorem np_log {a : ℝ} (ha : 0 ≤ a) : negPLogP a = a * (-log2 a) := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,negPLogP]
  · simp [negPLogP,not_le.mpr h]

theorem rowEnt_eq_log (q : X → ℝ) (hq : 0 ≤ q) :
    rowEnt q = ∑ x, q x * (-log2 (q x / (∑ y, q y))) := by
  unfold rowEnt
  rw [np_log (sum_nonneg (fun x _ => hq x)), sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [np_log (hq x)]
  rcases (hq x).eq_or_lt with h|h
  · simp [← h]
  · have hs := h.trans_le (single_le_sum (f := q) (fun y _ => hq y) (mem_univ x))
    rw [log2_div_pos h hs]
    ring

private theorem row_gain_log (q : X → ℝ) (hq : 0 ≤ q)
    (k : X → U → ℝ) (hk : ∀ x, k x ∈ stdSimplex ℝ U) :
    rowEnt q - ∑ u, rowEnt (fun x => q x * k x u) =
      ∑ x, q x * ∑ u, k x u * (log2 (k x u) -
        log2 ((∑ y, q y * k y u) / (∑ y, q y))) := by
  let m (u : U) := ∑ y, q y * k y u
  have hm : 0 ≤ m := fun u => sum_nonneg fun y _ => mul_nonneg (hq y) ((hk y).1 u)
  have hs : ∑ u, m u = ∑ y, q y := by
    unfold m
    rw [sum_comm]
    simp [← mul_sum, fun x => (hk x).2]
  have he : (∑ u, ∑ x, negPLogP (q x * k x u)) =
      (∑ x, q x * ∑ u, negPLogP (k x u)) + ∑ x, negPLogP (q x) := by
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [fun u => negPLogP_mul (hq x) ((hk x).1 u), sum_add_distrib,
      ← mul_sum, ← sum_mul, (hk x).2, one_mul]
  have e : rowEnt q - ∑ u, rowEnt (fun x => q x * k x u) =
      rowEnt m - ∑ x, q x * ∑ u, negPLogP (k x u) := by
    unfold rowEnt
    rw [sum_sub_distrib, he, hs]
    unfold m
    ring
  rw [e,rowEnt_eq_log m hm, hs]
  have h : (∑ u, m u * -log2 (m u / ∑ y, q y)) =
      ∑ x, q x * ∑ u, k x u * -log2 (m u / ∑ y, q y) := by
    simp only [m, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  rw [h, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [np_log ((hk x).1 u)]
  unfold m
  ring

theorem gains_log (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)
    (K : Z → X → U → ℝ) (hK : Valid K) :
    (gains μ f K).1 = ∑ zx, μ.pmf zx * ∑ u, K zx.1 zx.2 u *
      (log2 (K zx.1 zx.2 u) -
       log2 ((∑ x, μ.pmf (zx.1,x) * K zx.1 x u) / μ.fst.pmf zx.1)) := by
  simp only [gains, base, residual, Prod.fst_sub, Prod.fst_sum, entVec]
  rw [Fintype.sum_prod_type, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => row_gain_log (fun x => μ.pmf (z,x)) (fun x => μ.nonneg _)
    (K z) (hK z)

open Lean in
run_cmd do
  for decl in [``rowEnt_eq_log, ``gains_log] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc
