import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateMGF

/-! Projected KL budget left for a rare rejection event after paying for the actual codeword mean. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_kl_budget (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false)) {A : ℝ} (ha : 0 < A) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ {I : Type*} [Fintype I] (prior : ProbDist I)
      (enc : I → Fin n → Bool) (S : Finset (Fin n → Z)),
      let R := codebookWardenLaw W prior enc
      let N := iidDist (dmcRow W false) n
      let q := (n:ℝ)^(1/4:ℝ)
      klNats R N ≤ A^2*χ/2 → eventMass N S ≤ exp (-q) →
      q/4*eventMass R S * √n ≤ C+A*χ*(A*√n-averageActiveWeight prior enc) := by
  intro χ
  have hχ' : 0 < χ := hχ
  obtain ⟨L,hL,hl⟩ := moderate_mgf W hw ha
  obtain ⟨B,hB,hb⟩ := moderate_mgf W hw (show 0 < 2*A by positivity)
  let U := exp ((2*A)^2*χ/2+B)
  have hu : 0 < U := exp_pos _
  refine ⟨L+64*(U+1),by positivity,?_⟩
  filter_upwards [hl,hb,eventually_ge_atTop 1] with n h1 h2 hn I _ prior enc S R N q hkl hs
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := hn
  have hp : 0 < √(n:ℝ) := by positivity
  let g := fun z : Fin n → Z => ∑ i, A/√n*moderateScore W (z i)
  have hN (z) : 0 < N.pmf z := prod_pos (s := univ) fun i _ => hw (z i)
  have hu' : finiteMean N (fun z => exp (2*g z)) ≤ U := by
    have he (z : Fin n → Z) : 2*g z = ∑ i, 2*A/√n*moderateScore W (z i) := by
      unfold g
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring
    simp_rw [he]
    exact h2.trans (exp_le_exp.mpr (add_le_add le_rfl (div_le_self hB.le
      (Real.one_le_sqrt.mpr hn'))))
  have ht : 0 ≤ A^2*χ/2+L/√n := by positivity
  have h := moderate_dual R N hN g S ht hs h1 hu'
  have hm : finiteMean R g = A/√n*averageActiveWeight prior enc*χ :=
    moderate_mean W hw prior enc hn0 (A/√n)
  rw [hm] at h
  have he := mul_le_mul_of_nonneg_right (moderate_decay hn0) (show 0 ≤ U+1 by positivity)
  have hh : A/√n*averageActiveWeight prior enc*χ + q/4*eventMass R S ≤
      A^2*χ + (L+64*(U+1))/√n := by
    rw [add_div,show 64*(U+1)/√n = 64/√n*(U+1) by ring]
    change exp (-q/4)*(U+1) ≤ _ at he
    linarith only [h,hkl,he]
  have hx := mul_le_mul_of_nonneg_right hh hp.le
  rw [add_mul,add_mul,div_mul_cancel₀ _ hp.ne',show A/√n*averageActiveWeight prior enc*χ*√n =
    A*averageActiveWeight prior enc*χ by field_simp] at hx
  linarith only [hx]

end
open Lean in
run_cmd do
  for decl in [``moderate_kl_budget] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
