import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateBlocks

/-! Independent row normal bound on any subset of coordinates with a common row, including null coordinates. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_berry (R : Fin n → ProbDist Z) (P : ProbDist Z)
    (f : Z → ℝ) {μ V B : ℝ} (hm : ∑ z, P.pmf z * f z = μ)
    (hv : ∑ z, P.pmf z * (f z-μ)^2 = V) (hV : 0 < V)
    (hb : ∀ z, |f z-μ| ≤ B)
    (s : Finset (Fin n)) (hs : 0 < s.card) (hR : ∀ i ∈ s, R i = P) (t : ℝ) :
    |eventMass (trueWordLaw R) (univ.filter fun y =>
      (∑ i ∈ s, f (y i)) ≤ s.card*μ + √(s.card*V)*t) - stdNormalCDF t| ≤
      30*B/√(s.card*V) := by
  let F := fun (i : Fin n) z => if i ∈ s then f z else 0
  let d := fun i => ∑ z, (R i).pmf z * F i z
  have hd (i) : d i = if i ∈ s then μ else 0 := by
    by_cases hi : i ∈ s
    · simp [d,F,hi,hR i hi,hm]
    simp [d,F,hi]
  have hs' : univ.filter (fun i => i ∈ s) = s := by ext; simp
  have he (g : ℝ → ℝ) (h0 : g 0 = 0) :
      (∑ i, ∑ z, (R i).pmf z * g (F i z - d i)) =
        s.card * ∑ z, P.pmf z * g (f z-μ) := by
    have h (i) : (∑ z, (R i).pmf z * g (F i z - d i)) =
        if i ∈ s then ∑ z, P.pmf z * g (f z-μ) else 0 := by
      by_cases hi : i ∈ s
      · simp [F,hd,hi,hR i hi]
      simp [F,hd,hi,h0]
    simp_rw [h]
    rw [← sum_filter,hs',sum_const,nsmul_eq_mul]
  have hvar := he (fun x => x^2) (by norm_num)
  rw [hv] at hvar
  have hp : 0 < (s.card:ℝ)*V := by positivity
  have hh := multiPetrov_independent R F (by rw [show _ = (s.card:ℝ)*V from hvar]; exact hp) t
  have ht := he (fun x => |x|^3) (by norm_num)
  have hu : (∑ z, P.pmf z * |f z-μ|^3) ≤ B*V := by
    rw [← hv,mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [pow_succ,sq_abs,mul_left_comm B,mul_comm B]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb z) (sq_nonneg _)) (P.nonneg _)
  have hd' : ∑ i, d i = s.card*μ := by
    simp_rw [hd]
    rw [← sum_filter,hs',sum_const,nsmul_eq_mul]
  have hf (y : Fin n → Z) : ∑ i, F i (y i) = ∑ i ∈ s, f (y i) := by
    unfold F
    rw [← sum_filter,hs']
  have hd'' (i) : (∑ z, (R i).pmf z * F i z) = d i := rfl
  simp_rw [hd''] at hh
  rw [hvar,ht,hd'] at hh
  simp_rw [hf] at hh
  rw [eventMass,sum_filter]
  refine hh.trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) (by norm_num)) (by positivity)).trans_eq ?_
  have hsq := sq_sqrt hp.le
  field_simp
  rw [hsq]; ring

end
open Lean in
run_cmd do
  for decl in [``moderate_berry] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
