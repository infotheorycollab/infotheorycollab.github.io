import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorSpread

/-! Theorem 4 and Theorem 5 converse. Joint acceptance on an arbitrary event determined by the active outputs, with the active-score spread explicit. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_cdf_upper {t a d : ℝ} (hd : 0 ≤ d) (ht : t ≤ a+d) :
    stdNormalCDF t ≤ stdNormalCDF a+d := by
  rcases le_total t a with h|h
  · exact (multiTesting_cdf_strict.monotone h).trans (le_add_of_nonneg_right hd)
  have hh : stdNormalCDF t-stdNormalCDF a ≤ t-a :=
    (normalCDF_increment_bounds h (show -(|a|+|t|) ≤ a by linarith [abs_nonneg t,neg_le_abs a])
      (by linarith [abs_nonneg a,le_abs_self t])).2
  linarith

theorem floor_joint (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    (s : Finset (Fin n)) (hk : 0 < sᶜ.card) (A : Finset (Fin n → Z))
    (ha : ∀ x y : Fin n → Z, (∀ i ∈ s, x i = y i) → (x ∈ A ↔ y ∈ A)) (t : ℝ) :
    let P := dmcRow W false
    let Q := dmcRow W true
    let χ := chiSqDivergence Q P
    let u := moderateScore W
    let R := dmcRow (W.power n) (shellInput s)
    let B := 1 + ∑ z, |u z|
    let v := √(sᶜ.card*χ)
    eventMass R (A ∩ univ.filter fun z => (∑ i, u (z i)) ≤ t) ≤
      eventMass R A * stdNormalCDF ((t-s.card*χ)/v) +
      (30*B+√(s.card*finiteVariance Q u))/v := by
  intro P Q χ u R B v
  have hp : 0 < χ := hχ
  have hv : 0 < v := by unfold v; positivity
  have hB : 0 < B := by unfold B; positivity
  let T := fun i => dmcRow W (shellInput s i)
  let f := fun x : Fin n → Z => ∑ i ∈ s, u (x i)
  let a := stdNormalCDF ((t-s.card*χ)/v)
  let e := fun x => |f x-s.card*χ|
  let C := fun x => univ.filter fun y : Fin n → Z => (∑ i ∈ sᶜ, u (y i)) ≤ t-f x
  obtain ⟨hm,hv',_⟩ := moderate_moments W hw
  have hv'' : ∑ z, P.pmf z*(u z-0)^2 = χ := by simpa only [sub_zero] using hv'
  have hb (z) : |u z-0| ≤ B := by
    rw [sub_zero]
    exact (single_le_sum (fun y _ => abs_nonneg (u y)) (mem_univ z)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hpt (x : Fin n → Z) :
      eventMass R (C x) ≤ a+(30*B+e x)/v := by
    have h := (abs_le.mp (moderate_berry T P u hm hv'' hp hb sᶜ hk
      (fun i hi => by simp [T,P,shellInput,mem_compl.mp hi]) ((t-f x)/v))).2
    rw [mul_zero,zero_add,show √(sᶜ.card*χ) = v from rfl,mul_div_cancel₀ _ hv.ne'] at h
    change eventMass R (C x)-stdNormalCDF ((t-f x)/v) ≤ 30*B/v at h
    have ht : (t-f x)/v ≤ (t-s.card*χ)/v+e x/v := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by unfold e; linarith [neg_le_abs (f x-s.card*χ)]) hv.le
    have hh : stdNormalCDF ((t-f x)/v) ≤ a+e x/v :=
      floor_cdf_upper (div_nonneg (abs_nonneg _) hv.le) ht
    rw [add_div]
    linarith
  refine (floor_condition T s A u t ha).trans_le ?_
  change (∑ x ∈ A, R.pmf x * eventMass R (C x)) ≤ _
  refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpt x) (R.nonneg x))).trans ?_
  simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,← sum_mul]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hv.le)
  have hA : ∑ x ∈ A, R.pmf x ≤ 1 := by
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => R.nonneg x)).trans_eq R.sum_one
  refine add_le_add (mul_le_of_le_one_left (by positivity) hA) ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun x _ _ => mul_nonneg (R.nonneg x) (abs_nonneg _))).trans (floor_spread W hw s)

end
open Lean in
run_cmd do
  for decl in [``floor_cdf_upper,
      ``floor_joint] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
