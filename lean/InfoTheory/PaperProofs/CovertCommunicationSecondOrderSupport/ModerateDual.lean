import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateUnion
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageDV

/-! KL dual test with a likelihood-union boost. A square bound pays for the event under the null through the second exponential moment. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_dual (R N : ProbDist Z) (hn : ∀ z, 0 < N.pmf z)
    (g : Z → ℝ) (S : Finset Z) {d T C : ℝ} (ht : 0 ≤ T)
    (hs : eventMass N S ≤ exp (-d))
    (h1 : finiteMean N (fun z => exp (g z)) ≤ exp T)
    (h2 : finiteMean N (fun z => exp (2*g z)) ≤ C) :
    finiteMean R g + d/4*eventMass R S ≤ klNats R N + T + exp (-d/4)*(C+1) := by
  let F := fun z => exp (g z + if z ∈ S then d/4 else 0)
  have hp (z) : 0 < F z := exp_pos _
  have h := average_dv R N hn F hp
  have he : finiteMean R (fun z => log (F z)) = finiteMean R g + d/4*eventMass R S := by
    have hh : eventMass R S = ∑ z, if z ∈ S then R.pmf z else 0 := by
      rw [eventMass,← sum_filter,show univ.filter (fun z => z ∈ S) = S by ext; simp]
    rw [hh,finiteMean,finiteMean,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold F
    rw [log_exp]
    split <;> ring
  have hm : finiteMean N F ≤ exp T + exp (-d/4)*(C+1) := by
    have hh (z) : F z ≤ exp (g z) + exp (-d/4)*exp (2*g z) +
        (if z ∈ S then exp (3*d/4) else 0) := by
      unfold F
      split
      · by_cases hv : g z ≤ d/2
        · exact (exp_le_exp.mpr (show g z+d/4 ≤ 3*d/4 by linarith)).trans
            (le_add_of_nonneg_left (by positivity))
        have he' : exp (g z+d/4) ≤ exp (-d/4)*exp (2*g z) := by
          rw [← exp_add,exp_le_exp]; linarith
        linarith only [he',exp_pos (g z),exp_pos (3*d/4)]
      · rw [add_zero,add_zero]
        exact le_add_of_nonneg_right (by positivity)
    have hu := sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left (hh z) (N.nonneg z)
    simp only [mul_add,mul_left_comm (N.pmf _) (exp (-d/4)),sum_add_distrib,← mul_sum,
      mul_ite,mul_zero,← sum_filter,show univ.filter (fun z => z ∈ S) = S by ext; simp,
      ← sum_mul] at hu
    have hx := mul_le_mul_of_nonneg_right hs (exp_pos (3*d/4)).le
    rw [← exp_add,show -d+3*d/4 = -d/4 by ring] at hx
    unfold eventMass at hx
    unfold finiteMean at h1 h2 ⊢
    linarith only [hu,h1,mul_le_mul_of_nonneg_left h2 (exp_pos (-d/4)).le,hx]
  have hpos : 0 < finiteMean N F := by
    have hex : ∃ z, 0 < N.pmf z := by
      by_contra! h
      have h' := sum_nonpos (s := univ) fun z _ => h z
      rw [N.sum_one] at h'
      linarith
    obtain ⟨z,hz⟩ := hex
    exact sum_pos' (fun a _ => mul_nonneg (N.nonneg a) (hp a).le) ⟨z,mem_univ _,mul_pos hz (hp _)⟩
  have hl : log (finiteMean N F) ≤ T + exp (-d/4)*(C+1) := by
    rw [log_le_iff_le_exp hpos,exp_add]
    refine hm.trans ?_
    have hC : 0 ≤ C := le_trans (sum_nonneg fun z _ =>
      mul_nonneg (N.nonneg z) (exp_pos (2*g z)).le) h2
    have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (exp (-d/4)*(C+1))) (exp_pos T).le
    linarith only [hu,mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr ht)
      (show 0 ≤ exp (-d/4)*(C+1) by positivity)]
  rw [he] at h
  linarith only [h,hl]

end
open Lean in
run_cmd do
  for decl in [``moderate_dual] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
