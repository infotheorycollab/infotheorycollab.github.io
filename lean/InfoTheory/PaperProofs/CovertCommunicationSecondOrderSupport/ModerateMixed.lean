import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateInactive

/-! Exact standardized score comparison for an arbitrary binary codeword, retaining the active variance. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_mixed (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ B > 0, ∃ D : ℝ, ∀ n : ℕ, ∀ x : Fin n → Bool, ∀ t L : ℝ,
      let w := (binaryWeight x : ℝ)
      let V := n*χ + w*D
      0 < V →
      eventMass (dmcRow (W.power n) x) (moderateAccept W n t L) ≤
        stdNormalCDF ((t*√χ*√n+L-w*χ)/√V) + B/√V := by
  intro χ
  let u := moderateScore W
  let d := fun b => ∑ z, W.trans b z*u z
  let v := fun b => ∑ z, W.trans b z*(u z-d b)^2
  let b := 1+∑ i : Bool, ∑ z, |u z-d i|
  have hb : 0 < b := by unfold b; positivity
  have hbound (i z) : |u z-d i| ≤ b := by
    refine le_trans (single_le_sum (fun y _ => abs_nonneg (u y-d i)) (mem_univ z)) ?_
    exact le_trans (single_le_sum (f := fun j => ∑ y, |u y-d j|)
      (fun j _ => by positivity) (mem_univ i)) (le_add_of_nonneg_left zero_le_one)
  obtain ⟨hm,hv,he⟩ := moderate_moments W hw
  have h0 : d false = 0 := hm
  have h1 : d true = χ := by
    simp only [sub_mul,sum_sub_distrib] at he
    change d true - d false = χ at he
    simpa [h0] using he
  have hv0 : v false = χ := by unfold v; rw [h0]; simp only [sub_zero]; exact hv
  let D := v true-χ
  refine ⟨30*b,by positivity,D,?_⟩
  intro n x t L w V hp
  have hsum (g : Bool → ℝ) :
      (∑ i, g (x i)) = n*g false+w*(g true-g false) := by
    have h (i) : g (x i) = g false + (if x i then (1:ℝ) else 0)*(g true-g false) := by
      cases hi : x i <;> simp
    simp_rw [h,sum_add_distrib,← sum_mul]
    simp [w,binaryWeight,Fintype.card_subtype]
  have hmean : ∑ i, d (x i) = w*χ := by rw [hsum,h0,h1]; ring
  have hvar : ∑ i, v (x i) = V := by rw [hsum,hv0]
  let R := fun i => dmcRow W (x i)
  let T := ∑ i, ∑ z, (R i).pmf z*|u z-d (x i)|^3
  have ht : T ≤ b*V := by
    rw [← hvar]
    unfold T v
    simp_rw [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun z _ => ?_
    rw [pow_succ,sq_abs,mul_left_comm b,mul_comm b]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hbound _ _) (sq_nonneg _)) ((R i).nonneg _)
  let a := (t*√χ*√n+L-w*χ)/√V
  have hh := multiPetrov_independent R (fun _ => u)
    (show 0 < ∑ i, v (x i) by rw [hvar]; exact hp) a
  change |(∑ z : Fin n → Z, if (∑ i, u (z i)) ≤ (∑ i, d (x i)) + √(∑ i, v (x i))*a
    then (trueWordLaw R).pmf z else 0) - stdNormalCDF a| ≤ 30*T/(√(∑ i, v (x i)))^3 at hh
  rw [hmean,hvar,show w*χ+√V*a = t*√χ*√n+L by unfold a; rw [mul_div_cancel₀ _ (by positivity)]; ring] at hh
  have hu : 30*T/(√V)^3 ≤ 30*b/√V := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)).trans_eq ?_
    rw [pow_succ,sq_sqrt hp.le]
    field_simp
  rw [eventMass,moderateAccept,sum_filter]
  exact (sub_le_iff_le_add'.mp ((abs_le.mp hh).2.trans hu))

end
open Lean in
run_cmd do
  for decl in [``moderate_mixed] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
