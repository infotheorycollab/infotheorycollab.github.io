import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookSharp

/-! Theorem 3(1). A cubic correction controls the removed mass of each actual word, including rows with vanishing active probabilities. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_deleted (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z) :
    let D := klNats (dmcRow W true) (dmcRow W false)
    let V := binaryVariance W
    ∃ b > 0, ∀ {n w : ℕ} (X : ShellWord n w) {t T : ℝ}, 0 < t → t*b ≤ 1 →
      w*D + w*V*t + w*t^2*b^3 + √(w*V) ≤ T →
      multiDeletedMass (dmcRow W false) (keylessRows W X) T ≤
        exp (-(w*V*t^2)/2 - t*√(w*V)) := by
  intro D V
  obtain ⟨b,hb,hmgf⟩ := klBook_wordMGF W hw
  refine ⟨b,hb,?_⟩
  intro n w X t T ht htb hsz
  refine le_trans (le_trans ?_ (hmgf X t T ht.le htb)) ?_
  · let Q := iidDist (dmcRow W false) n
    let P := trueWordLaw (keylessRows W X)
    unfold multiDeletedMass
    refine sum_le_sum fun z _ => ?_
    split
    · next h =>
      have hn : 0 < Q.pmf z := prod_pos (s := univ) fun i _ => hw (z i)
      have hp := (mul_pos (exp_pos _) hn).trans h
      have hl := (Real.lt_log_iff_exp_lt (div_pos hp hn)).mpr ((lt_div_iff₀ hn).mpr h)
      exact le_mul_of_one_le_right hp.le (Real.one_le_exp_iff.mpr
        (mul_nonneg ht.le (sub_nonneg.mpr hl.le)))
    · exact mul_nonneg (P.nonneg z) (exp_pos _).le
  · apply exp_le_exp.mpr
    change w*(t^2/2*V+(t*b)^3)+t*(w*D-T) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hsz ht.le]

end
open Lean in
run_cmd do
  for decl in [``equalPositive_deleted] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
