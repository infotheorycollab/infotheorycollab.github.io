import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Hybrid
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Shape
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.KernelResults

open MeasureTheory Finset Set
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
variable {q : ℕ} {c t : ℝ}

def xs (P : Posterior q) := (q:ℝ) * sqNorm P - 1
lemma xs_nn (hq : 2 ≤ q) (P : Posterior q) : 0 ≤ xs P := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < (q:ℝ) by positivity)
  rw [xs, ← centered_sq_sum]
  exact sum_nonneg fun i _ => sq_nonneg _

lemma alphaKL_pos_tree (hq : 2 ≤ q) : 0 < alphaKL q := by
  have h := q_gt hq
  have h0 : 0 < (q:ℝ) := by positivity
  apply div_pos _ (sq_pos_of_pos (sub_pos.mpr h))
  have a := Real.log_lt_sub_one_of_pos (inv_pos.mpr h0) (inv_ne_one.mpr h.ne')
  rw [Real.log_inv] at a
  have b := mul_lt_mul_of_pos_left a h0
  rw [mul_sub, mul_inv_cancel₀ h0.ne'] at b
  linarith

lemma xs_bounds (hq : 2 ≤ q) (P : Posterior q) :
    alphaKL q * xs P ≤ kDiv P ∧ kDiv P ≤ xs P := by
  have h : 0 < (q:ℝ) := by positivity
  let f := fun i => q * kTerm i P - centered i P
  have hr (i : Fin q) : alphaKL q * centered i P ^ 2 ≤ f i ∧
      f i ≤ centered i P ^ 2 := by
    have h0 := mul_nonneg h.le (P.property.1 i)
    have h1 : P.val i ≤ 1 := (single_le_sum (f := P.val) (fun j _ => P.property.1 j)
      (mem_univ i)).trans P.property.2.le
    unfold f kTerm centered
    rw [← mul_assoc]
    constructor
    · linarith only [hybrid_scalar hq h0 (mul_le_of_le_one_right h.le h1)]
    · rcases h0.eq_or_lt with he|he
      · rw [← he]; norm_num
      nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos he) he.le]
  have a := Finset.sum_le_sum (s := univ) fun i _ => (hr i).1
  have b := Finset.sum_le_sum (s := univ) fun i _ => (hr i).2
  simp only [f, sum_sub_distrib, ← mul_sum, centered_sum, centered_sq_sum, sub_zero] at a b
  exact ⟨le_of_mul_le_mul_left (by rw [mul_left_comm]; exact a) h,
    le_of_mul_le_mul_left b h⟩

lemma hybrid_eq_xs (hq : 2 ≤ q) (c : ℝ) (P : Posterior q) :
    hybrid c P.val = kDiv P + c / 2 * xs P := by
  have h : (q:ℝ) ≠ 0 := by positivity
  unfold hybrid
  rw [sum_add_distrib]
  congr 1
  have he (i : Fin q) :
      c * q / 2 * (P.val i - 1 / q)^2 = c / (2*q) * centered i P ^ 2 := by
    unfold centered
    field_simp
  simp only [he, ← mul_sum, centered_sq_sum, xs]
  field_simp

lemma continuous_tree_hybrid (hq : 2 ≤ q) (c : ℝ) :
    Continuous (fun P : Posterior q => hybrid c P.val) := by
  simp_rw [hybrid_eq_xs hq]
  exact continuous_kDiv.add (continuous_const.mul
    ((continuous_const.mul continuous_sqNorm).sub continuous_const))

lemma integral_hybrid (hq : 2 ≤ q) (c : ℝ) (μ : Measure (Posterior q)) [IsProbabilityMeasure μ] :
    (∫ P, hybrid c P.val ∂μ) = hybridInfo c μ := by
  simp_rw [hybrid_eq_xs hq, xs]
  rw [integral_add (hybrid_int continuous_kDiv) (hybrid_int (continuous_const.fun_mul
      ((continuous_const.fun_mul continuous_sqNorm).fun_sub continuous_const))), integral_const_mul,
    integral_sub (hybrid_int (continuous_const.fun_mul continuous_sqNorm)) (integrable_const _),
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, hybridInfo, chiInfo, twiceChi, kInfo]
  ring

lemma tree_kl_bounds (hq : 2 ≤ q) (μ : Measure (Posterior q)) [IsProbabilityMeasure μ] :
    alphaKL q * twiceChi μ ≤ kInfo μ ∧ kInfo μ ≤ twiceChi μ := by
  have hx : Continuous (xs (q := q)) := (continuous_const.mul continuous_sqNorm).sub continuous_const
  have he : twiceChi μ = ∫ P, xs P ∂μ := by
    unfold xs
    rw [integral_sub (hybrid_int (continuous_const.fun_mul continuous_sqNorm)) (integrable_const _),
      integral_const_mul, integral_const]
    simp [twiceChi]
  rw [he, ← integral_const_mul]
  exact ⟨integral_mono (hybrid_int (continuous_const.fun_mul hx)) (hybrid_int continuous_kDiv)
    (fun P => (xs_bounds hq P).1), integral_mono (hybrid_int continuous_kDiv) (hybrid_int hx)
    (fun P => (xs_bounds hq P).2)⟩

lemma tree_potts_mem (hq : 3 ≤ q) (ht : t ∈ domain q) (P : Posterior q) :
    potts t P.val ∈ stdSimplex ℝ (Fin q) := by
  have h : 0 < (q:ℝ) := by positivity
  constructor
  · intro i
    have h1 : P.val i ≤ 1 := (single_le_sum (f := P.val) (fun j _ => P.property.1 j)
      (mem_univ i)).trans P.property.2.le
    unfold potts
    rcases le_total 0 t with u|u
    · exact add_nonneg (div_nonneg (sub_nonneg.mpr ht.2) h.le) (mul_nonneg u (P.property.1 i))
    have z := ((domain_iff (by omega : 2 ≤ q)).mp ht).1
    have v : -t ≤ (1-t)/q := (le_div_iff₀ h).mpr (by linarith)
    linarith [mul_le_mul_of_nonpos_left h1 u]
  · simp only [potts,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,P.property.2]
    field_simp
    ring

def treeEdge (hq : 3 ≤ q) (ht : t ∈ domain q) (P : Posterior q) : Posterior q :=
  ⟨potts t P.val, tree_potts_mem hq ht P⟩

lemma treeEdge_cont (hq : 3 ≤ q) (ht : t ∈ domain q) : Continuous (treeEdge hq ht) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_const.add
    (continuous_const.mul (continuous_coord i))) _

lemma xs_edge (hq : 3 ≤ q) (ht : t ∈ domain q) (P : Posterior q) :
    xs (treeEdge hq ht P) = t^2 * xs P := by
  have h : (q:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h
  unfold xs
  rw [mul_left_comm (q:ℝ) (t^2), ← centered_sq_sum, ← centered_sq_sum, mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_pow]
  congr 1
  simp only [centered, treeEdge, potts]
  field_simp
  ring

lemma hybrid_nn_tree (hq : 2 ≤ q) (hc : 0 ≤ c) (P : Posterior q) : 0 ≤ hybrid c P.val := by
  rw [hybrid_eq_xs hq]
  have h := xs_nn hq P
  exact add_nonneg ((mul_nonneg (alphaKL_pos_tree hq).le h).trans (xs_bounds hq P).1)
    (by positivity)


run_cmd do
  for result in #[``alphaKL_pos_tree, ``xs_bounds, ``hybrid_eq_xs, ``integral_hybrid, ``tree_kl_bounds, ``tree_potts_mem, ``xs_edge, ``hybrid_nn_tree] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
