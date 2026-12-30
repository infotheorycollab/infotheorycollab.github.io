import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RatioBound

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Ratio
open Real

lemma singular_ineq {a b p q r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : 0 ≤ q) (hu : p*a ≤ q) (hv : p*b ≤ r) :
    p * gap a q ≤ a/b * (p * gap b r + r) + q := by
  rcases hp.1.eq_or_lt with e|h
  · subst p
    simp only [zero_mul,zero_add] at *
    exact add_nonneg (mul_nonneg (by positivity) hv) hq
  have hy := (mul_pos h ha).trans_le hu
  have hz := (mul_pos h hb).trans_le hv
  have hl := log_le_log (mul_pos h ha) hu
  rw [log_mul h.ne' ha.ne'] at hl
  have he := log_le_sub_one_of_pos (div_pos hz (mul_pos h hb))
  rw [log_div hz.ne' (mul_pos h hb).ne',log_mul h.ne' hb.ne',
      le_sub_iff_add_le,le_div_iff₀ (mul_pos h hb)] at he
  unfold gap
  rw [← sub_le_iff_le_add,div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ a*p*b by positivity),
    mul_le_mul_of_nonneg_left he ha.le,
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hq hp.2) hb.le,
    mul_nonneg (mul_nonneg ha.le h.le) hz.le, mul_nonneg (mul_nonneg ha.le h.le) hb.le]

lemma cell_bound {A : DMC X Y} {B : DMC X Z} (h : Rows A B) (k : Nested A B)
    (i j : X) (y : Y) : Bound B i (fun P => cell A P j y) := by
  rcases (A.nonneg i y).eq_or_lt with e|e
  · obtain ⟨c,hc,hc'⟩ := output_bound h i y
    have hu (P : ProbDist X) (hm : MaxAt P i) : out A P y ≤ c * natInfo B P := by
      simpa [← e,abs_of_nonneg (out_mem A P y).1] using hc' P hm
    rcases (A.nonneg j y).eq_or_lt with f|f
    · refine ⟨c,hc,fun P hm => ?_⟩
      simp only [cell,← f,gap,zero_mul,sub_self,zero_add]
      exact (mul_le_of_le_one_left (out_mem A P y).1 (Bridge.pmf_le_one _ _)).trans (hu P hm)
    have : ¬ ∀ z, B.trans i z = 0 → B.trans j z = 0 := fun g =>
      f.ne' (k i j g y e.symm)
    push Not at this
    obtain ⟨z,hz,hz'⟩ := this
    have hb := lt_of_le_of_ne (B.nonneg j z) (Ne.symm hz')
    obtain ⟨d,hd,hd'⟩ := output_bound (B:=B) (A:=B) (fun _ _ H => H) i z
    refine ⟨A.trans j y / B.trans j z * (1+d) + c,by positivity,fun P hm => ?_⟩
    have hv : out B P z ≤ d * natInfo B P := by
      simpa [hz,abs_of_nonneg (out_mem B P z).1] using hd' P hm
    refine (singular_ineq f hb ⟨P.nonneg j,Bridge.pmf_le_one _ _⟩
      (out_mem A P y).1 (out_lower A P j y) (out_lower B P j z)).trans ?_
    rw [add_mul,mul_assoc,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (cell_le B P j z) hv)
      (by positivity)) (hu P hm)
  exact smooth_cell h i j y e

theorem sufficient (A : DMC X Y) (B : DMC X Z) (h : Rows A B) (k : Nested A B) :
    ∃ c : ℝ, 0 < c ∧ ∀ P, c * A.mutualInfo P ≤ B.mutualInfo P := by
  have b (i : X) : Bound B i (natInfo A) :=
    bound_sum (f:=fun j P => ∑ y, cell A P j y)
      fun j => bound_sum (f:=fun y P => cell A P j y) (cell_bound h k i j)
  unfold Bound at b
  choose c hc hb using b
  have hp : 0 < 1 + ∑ i, c i := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => hc _)
  refine ⟨_,inv_pos.mpr hp,fun P => ?_⟩
  haveI : Nonempty X := by
    by_contra! hn
    have he := P.sum_one
    simp at he
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ P.pmf Finset.univ_nonempty
  have he := hb i P (fun j => hi j (Finset.mem_univ _))
  have hsum := Finset.single_le_sum (f:=c) (fun _ _ => hc _) (Finset.mem_univ i)
  rw [inv_mul_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  rw [mul_assoc,← natInfo_eq,← natInfo_eq]
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (nat_nonneg _ _))

end Ratio

open Lean in
run_cmd do
  for n in #[``Ratio.sufficient] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
