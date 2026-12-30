import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RatioBinary
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RatioSufficient

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Ratio
open Real

lemma necessary (A : DMC X Y) (B : DMC X Z) {c : ℝ} (hc : 0 < c)
    (h : ∀ P, c*A.mutualInfo P ≤ B.mutualInfo P) : Rows A B ∧ Nested A B := by
  have k (P : ProbDist X) : c * natInfo A P ≤ natInfo B P := by
    rw [natInfo_eq,natInfo_eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h P) (log_pos (by norm_num)).le
  constructor
  · intro i j he
    funext y
    have hhalf : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    have hz : natInfo B (two i j (1/2) hhalf) = 0 := by
      rw [two_eq]
      simp [he,js_same]
    have hu := le_of_mul_le_mul_left
      ((k (two i j (1/2) hhalf)).trans (show natInfo B _ ≤ c*0 by rw [hz,mul_zero])) hc
    have hj := (js_le A i j _ hhalf y).trans hu
    nlinarith [js_lower (row_mem A i y) (row_mem A j y)]
  intro i j hs y hy
  by_contra hn
  have hb := lt_of_le_of_ne (A.nonneg j y) (Ne.symm hn)
  let L := ∑ z, 2 / B.trans i z
  let u := max (log 2) (L / (c * A.trans j y)) + 1
  let t := exp (-u)
  have ht : 0 < t := exp_pos _
  have hu : t ≤ 1/2 := by
    rw [← log_le_log_iff ht (by norm_num)]
    unfold t
    rw [log_exp,one_div,log_inv]
    unfold u
    linarith [le_max_left (log 2) (L / (c * A.trans j y))]
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.le,by linarith⟩
  have hupper : natInfo B (two i j t ht') ≤ L*t := by
    rw [two_eq]
    unfold L
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ =>
      js_upper (row_mem B i z) (row_mem B j z) (hs z) ⟨ht.le,hu⟩
  have hl := (mul_le_mul_of_nonneg_left (js_le A i j _ ht' y) hc.le).trans
    ((k _).trans hupper)
  rw [hy,js_zero hb ht,show log t = -u from log_exp _,neg_neg] at hl
  have hr : L/(c*A.trans j y) < u := by
    unfold u
    linarith [le_max_right (log 2) (L/(c*A.trans j y))]
  rw [div_lt_iff₀ (mul_pos hc hb)] at hr
  linarith only [hl,mul_lt_mul_of_pos_right hr ht]

/-- Theorem 4. A positive uniform ratio is equivalent to inclusion of
both row-equality relations and ordered row-support relations. -/
theorem positive_ratio (A : DMC X Y) (B : DMC X Z) :
    (∃ c : ℝ, 0 < c ∧ ∀ P, c*A.mutualInfo P ≤ B.mutualInfo P) ↔
      Rows A B ∧ Nested A B :=
  ⟨fun ⟨_,hc,h⟩ => necessary A B hc h, fun h => sufficient A B h.1 h.2⟩

end Ratio

open Lean in
run_cmd do
  for n in #[``Ratio.positive_ratio] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
