import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.TensorModes
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Divergence

/-! Fixed-marginal entropy deficit and conditional likelihood ratios. -/
noncomputable section
open InfoTheory.Bridge
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor

variable {A B : Type*} [Fintype A] [Fintype B] {n : ℕ}

def full (P : ProbDist A) := ∀ a, 0 < P.pmf a
def shift (P Q : ProbDist A) (a : A) := Q.pmf a / P.pmf a - 1
def coord (v : A → B) (w : Fin n → A) : Fin n → B := v ∘ w
def fixed (P : ProbDist A) (Q : ProbDist (Fin n → A)) :=
  ∀ (i : Fin n) (g : A → ℝ), ∑ w, Q.pmf w * g (w i) = ∑ a, P.pmf a * g a

theorem shift_eq {P : ProbDist A} (h : full P) (Q : ProbDist A) (a : A) :
    Q.pmf a = P.pmf a * (1+shift P Q a) := by
  rw [shift, add_sub_cancel, mul_div_cancel₀ _ (h a).ne']

theorem shift_diff {P : ProbDist A} (h : full P) (Q : ProbDist A) (a : A) :
    P.pmf a * shift P Q a = Q.pmf a - P.pmf a := by
  rw [shift, mul_sub, mul_div_cancel₀ _ (h a).ne', mul_one]

theorem product_full {P : ProbDist A} (h : full P) : full (iidDist P n) :=
  by intro w; change 0 < ∏ i, P.pmf (w i); exact Finset.prod_pos fun i _ => h (w i)

theorem map_sum (P : ProbDist A) (v : A → B) (g : B → ℝ) :
    ∑ b, (P.map v).pmf b * g b = ∑ a, P.pmf a * g (v a) := by
  classical
  simp only [ProbDist.map, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem product_map (P : ProbDist A) (v : A → B) :
    (iidDist P n).map (coord v) = iidDist (P.map v) n := by
  classical
  unfold ProbDist.map
  congr 1
  funext w
  let G (i : Fin n) (a : A) := if v a = w i then P.pmf a else 0
  change _ = ∏ i, ∑ a, G i a
  rw [Fintype.prod_sum G]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases he : coord v z = w
  · rw [if_pos he]
    change (∏ i, P.pmf (z i)) = ∏ i, G i (z i)
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [G,show v (z i) = w i from congrFun he i]
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext he)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi : G i (z i) = 0)).symm

theorem fixed_map {P : ProbDist A} {Q : ProbDist (Fin n → A)} (h : fixed P Q) (v : A → B) :
    fixed (P.map v) (Q.map (coord v)) := by
  intro i g
  rw [map_sum Q (coord v) (fun w => g (w i)), map_sum]
  exact h i (g ∘ v)

theorem fixed_tangent {P : ProbDist A} {Q : ProbDist (Fin n → A)} (h : fixed P Q)
    (hp : full P) : tangent P (shift (iidDist P n) Q) := by
  constructor
  · simp_rw [shift_diff (product_full hp), Finset.sum_sub_distrib, Q.sum_one,
      (iidDist P n).sum_one, sub_self]
  intro i g
  simp only [dot, ← mul_assoc, shift_diff (product_full hp), sub_mul, Finset.sum_sub_distrib,
    h i g, iidDist_sum_coord P g i, sub_self]

theorem shift_dot {P : ProbDist A} (hp : full P) (Q : ProbDist A) (v : A → B)
    (hv : full (P.map v)) (g : B → ℝ) :
    dot (P.map v) (shift (P.map v) (Q.map v)) g = dot P (shift P Q) (g ∘ v) := by
  simp only [dot, ← mul_assoc, shift_diff hp, shift_diff hv, sub_mul, Finset.sum_sub_distrib,
    map_sum, Function.comp_apply]

theorem shift_bound {P : ProbDist A} (hp : full P) (Q : ProbDist A) (v : A → B)
    (hv : full (P.map v)) {t : ℝ} (ht : ∀ a, |shift P Q a| ≤ t) (b : B) :
    |shift (P.map v) (Q.map v) b| ≤ t := by
  classical
  apply le_of_mul_le_mul_left _ (hv b)
  rw [← abs_of_pos (hv b), ← abs_mul, abs_of_pos (hv b), shift_diff hv]
  simp only [ProbDist.map, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  split
  · rw [← shift_diff hp, abs_mul, abs_of_pos (hp a)]
    exact mul_le_mul_of_nonneg_left (ht a) (hp a).le
  · simp

private theorem cross_entropy (P Q : ProbDist A) (hp : full P) :
    klDivergence Q P = -(∑ a, Q.pmf a * log2 (P.pmf a)) - shannonEntropy Q := by
  rw [Divergence.kl_sum, shannonEntropy, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases (Q.nonneg a).eq_or_lt with h|h
  · simp [← h,negPLogP]
  rw [negPLogP, if_neg (not_le.mpr h), log2, log2, log2, Real.log_div h.ne' (hp a).ne']
  ring

theorem deficit {P : ProbDist A} {Q : ProbDist (Fin n → A)} (hp : full P) (h : fixed P Q) :
    klDivergence Q (iidDist P n) = shannonEntropy (iidDist P n) - shannonEntropy Q := by
  have ht (w : Fin n → A) : log2 ((iidDist P n).pmf w) = ∑ i, log2 (P.pmf (w i)) := by
    simp only [log2, iidDist, Real.log_prod (fun i _ => (hp (w i)).ne'), Finset.sum_div]
  have he : (∑ w, Q.pmf w * log2 ((iidDist P n).pmf w)) =
      ∑ w, (iidDist P n).pmf w * log2 ((iidDist P n).pmf w) := by
    simp only [ht, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := Fin n))]
    exact Finset.sum_congr rfl fun i _ => (h i (fun a => log2 (P.pmf a))).trans
      (iidDist_sum_coord P (fun a => log2 (P.pmf a)) i).symm
  rw [cross_entropy _ _ (product_full hp), he, shannonEntropy, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by
    rw [negPLogP, if_neg (not_le.mpr (product_full hp w)), neg_mul]

run_cmd do
  for result in [``fixed_tangent, ``product_map, ``shift_dot, ``shift_bound, ``deficit] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor
