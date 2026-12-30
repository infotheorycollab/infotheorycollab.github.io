import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RatioMass

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Ratio
open Real

def Rows (A : DMC X Y) (B : DMC X Z) : Prop :=
  ∀ i j, B.trans i = B.trans j → A.trans i = A.trans j

def Nested (A : DMC X Y) (B : DMC X Z) : Prop :=
  ∀ i j, (∀ z, B.trans i z = 0 → B.trans j z = 0) →
         (∀ y, A.trans i y = 0 → A.trans j y = 0)

def MaxAt (P : ProbDist X) (i : X) := ∀ j, P.pmf j ≤ P.pmf i

lemma max_mass {P : ProbDist X} {i : X} (h : MaxAt P i) :
    1 ≤ (Fintype.card X : ℝ) * P.pmf i := by
  have k := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  simpa [P.sum_one] using k

lemma max_pos {P : ProbDist X} {i : X} (h : MaxAt P i) : 0 < P.pmf i := by
  rcases (P.nonneg i).eq_or_lt with e|e
  · have k := max_mass h
    rw [← e,mul_zero] at k
    exact False.elim (by linarith)
  exact e

def Bound (B : DMC X Z) (i : X) (f : ProbDist X → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ P, MaxAt P i → f P ≤ c * natInfo B P

lemma bound_sum {ι : Type} [Fintype ι] {B : DMC X Z} {i : X}
    {f : ι → ProbDist X → ℝ} (h : ∀ j, Bound B i (f j)) :
    Bound B i (fun P => ∑ j, f j P) := by
  unfold Bound at *
  choose c hc hg using h
  refine ⟨∑ j, c j, Finset.sum_nonneg fun j _ => hc j, fun P hp => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => hg j P hp

lemma weight_bound (B : DMC X Z) (i j : X) (h : B.trans i ≠ B.trans j) :
    Bound B i (fun P => P.pmf j) := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  have hδ : 0 < (B.trans i z - B.trans j z)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz)
  refine ⟨16 / (B.trans i z-B.trans j z)^2,by positivity,fun P hp => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  have hl (x : X) : P.pmf x * (B.trans x z - out B P z)^2 ≤ 4*natInfo B P :=
    (cell_lower B P x z).trans (by linarith [cell_le B P x z])
  have hs : (B.trans i z-B.trans j z)^2 ≤
      2*(B.trans i z-out B P z)^2 + 2*(B.trans j z-out B P z)^2 := by
    nlinarith [sq_nonneg (B.trans i z + B.trans j z - 2*out B P z)]
  linarith only [mul_le_mul_of_nonneg_left hs (P.nonneg j),hl i,hl j,
    mul_le_mul_of_nonneg_right (hp j) (sq_nonneg (B.trans i z-out B P z))]

lemma output_bound {A : DMC X Y} {B : DMC X Z} (h : Rows A B) (i : X) (y : Y) :
    Bound B i (fun P => |A.trans i y - out A P y|) := by
  have H (j : X) : Bound B i (fun P => |P.pmf j * (A.trans i y-A.trans j y)|) := by
    by_cases he : B.trans i = B.trans j
    · exact ⟨0,le_rfl,fun P _ => by simp [h i j he]⟩
    obtain ⟨c,hc,hp⟩ := weight_bound B i j he
    refine ⟨c,hc,fun P hm => ?_⟩
    dsimp only
    rw [abs_mul,abs_of_nonneg (P.nonneg j)]
    refine le_trans (mul_le_of_le_one_right (P.nonneg j) ?_) (hp P hm)
    rw [abs_le]
    have hu := row_mem A i y
    have hv := row_mem A j y
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  obtain ⟨c,hc,hp⟩ := bound_sum (f:=fun j P => |P.pmf j * (A.trans i y-A.trans j y)|) H
  refine ⟨c,hc,fun P hm => le_trans ?_ (hp P hm)⟩
  have e : A.trans i y - out A P y = ∑ j, P.pmf j * (A.trans i y-A.trans j y) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P.sum_one,one_mul]
    rfl
  dsimp only
  rw [e]
  exact Finset.abs_sum_le_sum_abs _ _

lemma smooth_cell {A : DMC X Y} {B : DMC X Z} (h : Rows A B) (i j : X) (y : Y)
    (ha : 0 < A.trans i y) : Bound B i (fun P => cell A P j y) := by
  obtain ⟨c,hc,hh⟩ := output_bound h i y
  have k : Bound B i (fun P => P.pmf j * |A.trans j y - A.trans i y|) := by
    by_cases e : B.trans i = B.trans j
    · exact ⟨0,le_rfl,fun _ _ => by simp [h i j e]⟩
    obtain ⟨b,hb,ht⟩ := weight_bound B i j e
    refine ⟨b * |A.trans j y-A.trans i y|,by positivity,fun P hm => ?_⟩
    rw [mul_right_comm b]
    exact mul_le_mul_of_nonneg_right (ht P hm) (abs_nonneg _)
  obtain ⟨b,hb,ht⟩ := k
  let m : ℝ := Fintype.card X
  have hm0 : 0 ≤ m := by unfold m; positivity
  refine ⟨m*(b+c)/A.trans i y,by positivity,fun P hm => ?_⟩
  have hq := (mul_pos (max_pos hm) ha).trans_le (out_lower A P i y)
  have hmq : A.trans i y ≤ m * out A P y := by
    linarith only [mul_le_mul_of_nonneg_left (out_lower A P i y) hm0,
      mul_le_mul_of_nonneg_right (show 1 ≤ m * P.pmf i from max_mass hm) ha.le]
  have hs : (A.trans j y-out A P y)^2 ≤ |A.trans j y-out A P y| := by
    have u := row_mem A j y
    have v := out_mem A P y
    have hu : |A.trans j y-out A P y| ≤ 1 := by
      rw [abs_le];constructor <;> linarith [u.1,u.2,v.1,v.2]
    nlinarith [sq_abs (A.trans j y-out A P y),abs_nonneg (A.trans j y-out A P y)]
  have hv : out A P y * cell A P j y ≤ (b+c)*natInfo B P := by
    have he := (gap_upper (A.nonneg j y) hq).trans (hs.trans
      (abs_sub_le (A.trans j y) (A.trans i y) (out A P y)))
    unfold cell
    linarith only [mul_le_mul_of_nonneg_left he (P.nonneg j),ht P hm,hh P hm,
      mul_le_of_le_one_left (abs_nonneg (A.trans i y-out A P y)) (Bridge.pmf_le_one P j)]
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_right hmq (cell_nonneg A P j y),
    mul_le_mul_of_nonneg_left hv hm0]

end Ratio

open Lean in
run_cmd do
  for n in #[``Ratio.smooth_cell, ``Ratio.weight_bound, ``Ratio.output_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
