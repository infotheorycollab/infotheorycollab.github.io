import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateKLConverse

/-! A deterministic score threshold with sufficient size reserve to reject the likelihood union under the null. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def moderateAccept (W : DMC Bool Z) (n : ℕ) (t L : ℝ) :=
  univ.filter fun z : Fin n → Z => (∑ i, moderateScore W (z i)) ≤
    t*√(chiSqDivergence (dmcRow W true) (dmcRow W false))*√n + L

theorem moderate_null (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false)) (t : ℝ) :
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, stdNormalCDF t + exp (-((n:ℝ)^(1/4:ℝ))) ≤
      eventMass (iidDist (dmcRow W false) n) (moderateAccept W n t L) := by
  let P := dmcRow W false
  let χ := chiSqDivergence (dmcRow W true) P
  have hp : 0 < χ := hχ
  let u := moderateScore W
  let B := 1+∑ z, |u z|
  have hb : 0 < B := by unfold B; positivity
  have hbound (z) : |u z-0| ≤ B := by
    rw [sub_zero]
    exact (single_le_sum (fun y _ => abs_nonneg (u y))
      (mem_univ z)).trans (le_add_of_nonneg_left zero_le_one)
  let p := gaussianPdf1D 1 (|t|+1)
  have hpos : 0 < p := gaussianPdf1D_pos (by norm_num) _
  let C := (64+30*B/√χ)/p
  have hc : 0 < C := by unfold C; positivity
  have he : p*C = 64+30*B/√χ := mul_div_cancel₀ _ hpos.ne'
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C*√χ,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop C),eventually_gt_atTop 0] with n hn hn'
  have hsn : 0 < √(n:ℝ) := by positivity
  have h1 : t ≤ t+C/√n := le_add_of_nonneg_right (by positivity)
  have h2 : t+C/√n ≤ |t|+1 := add_le_add (le_abs_self t) ((div_le_one hsn).mpr hn)
  have h3 := (normalCDF_increment_bounds h1 (by linarith [neg_le_abs t] : -(|t|+1) ≤ t) h2).1
  rw [add_sub_cancel_left,← mul_div_assoc,show gaussianPdf1D 1 (|t|+1) = p from rfl,he,
    add_div,div_div,mul_comm (√χ)] at h3
  obtain ⟨hm,hv,_⟩ := moderate_moments W hw
  have hv' : ∑ z, P.pmf z*(u z-0)^2 = χ := by simpa only [sub_zero] using hv
  have hh := (abs_le.mp (moderate_berry (n := n) (fun _ => P) P u hm hv' hp
    hbound univ (by simpa using hn') (fun _ _ => rfl) (t+C/√n))).1
  rw [card_univ,Fintype.card_fin,mul_zero,zero_add,sqrt_mul (Nat.cast_nonneg _),
    show √n*√χ*(t+C/√n) = t*√χ*√n+C*√χ by field_simp] at hh
  change -(30*B/(√n*√χ)) ≤ eventMass (iidDist P n) (moderateAccept W n t (C*√χ)) -
    stdNormalCDF (t+C/√n) at hh
  have hs := (exp_le_exp.mpr (show -((n:ℝ)^(1/4:ℝ)) ≤ -((n:ℝ)^(1/4:ℝ))/4 by
    linarith only [show 0 < (n:ℝ)^(1/4:ℝ) by positivity])).trans (moderate_decay hn')
  change _ ≤ eventMass (iidDist P n) (moderateAccept W n t (C*√χ))
  linarith only [h3,hh,hs]

end
open Lean in
run_cmd do
  for decl in [``moderateAccept,
      ``moderate_null] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
