import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RatioMass

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Ratio
open Real
open scoped Classical

def two (i j : X) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ProbDist X where
  pmf x := (if i = x then 1-t else 0) + (if j = x then t else 0)
  nonneg x := add_nonneg (by split;exact sub_nonneg.mpr ht.2;exact le_rfl)
    (by split;exact ht.1;exact le_rfl)
  sum_one := by simp [Finset.sum_add_distrib]

lemma two_sum (i j : X) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (f : X → ℝ) :
    ∑ x, (two i j t ht).pmf x * f x = (1-t)*f i + t*f j := by
  simp [two,add_mul,Finset.sum_add_distrib,ite_mul]

def blend (a b t : ℝ) := (1-t)*a + t*b
def js (a b t : ℝ) := (1-t)*gap a (blend a b t) + t*gap b (blend a b t)

lemma two_eq (A : DMC X Y) (i j : X) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    natInfo A (two i j t ht) = ∑ y, js (A.trans i y) (A.trans j y) t := by
  have h (y : Y) : out A (two i j t ht) y = blend (A.trans i y) (A.trans j y) t :=
    two_sum i j t ht (fun x => A.trans x y)
  rw [natInfo,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [cell,h]
  exact two_sum i j t ht (fun x => gap (A.trans x y) _)

lemma js_le (A : DMC X Y) (i j : X) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (y : Y) :
    js (A.trans i y) (A.trans j y) t ≤ natInfo A (two i j t ht) := by
  have h (z : Y) : 0 ≤ js (A.trans i z) (A.trans j z) t := by
    have he : out A (two i j t ht) z = blend (A.trans i z) (A.trans j z) t :=
      two_sum i j t ht (fun x => A.trans x z)
    have hh := Finset.sum_nonneg (s:=Finset.univ) (fun x _ => cell_nonneg A (two i j t ht) x z)
    simp only [cell,he] at hh
    rw [two_sum] at hh
    exact hh
  rw [two_eq]
  exact Finset.single_le_sum (f:=fun z => js (A.trans i z) (A.trans j z) t)
    (fun z _ => h z) (Finset.mem_univ y)

lemma js_same (a t : ℝ) : js a a t = 0 := by
  have h : blend a a t = a := by unfold blend; ring
  simp [js,h,gap]

lemma js_lower {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (a-b)^2 ≤ 16 * js a b (1/2) := by
  by_cases e : a = b
  · simp [e,js_same]
  have h : 0 < blend a b (1/2) := by
    unfold blend
    rcases lt_or_gt_of_ne e with g|g <;> linarith [ha.1,hb.1]
  have hu : blend a b (1/2) ∈ Icc (0:ℝ) 1 :=
    ⟨h.le,by unfold blend;linarith [ha.2,hb.2]⟩
  have h1 := gap_lower ha hu (Or.inr h)
  have h2 := gap_lower hb hu (Or.inr h)
  unfold js
  unfold blend at *
  linarith

lemma js_zero {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    js 0 b t = t*b*(-log t) := by
  simp only [js,blend,mul_zero,zero_add,gap,log_mul ht.ne' hb.ne']
  ring

lemma js_upper {a b t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (h : a = 0 → b = 0) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    js a b t ≤ (2/a)*t := by
  rcases ha.1.eq_or_lt with e|hp
  · simp [h e.symm,← e,js_same]
  have hu : 0 ≤ 1-t := by linarith [ht.2]
  have hl : a/2 ≤ blend a b t := by
    unfold blend
    nlinarith [ht.2,mul_nonneg ht.1 hb.1]
  have hq := (half_pos hp).trans_le hl
  have hs : (a-b)^2 ≤ 1 := by nlinarith [ha.1,ha.2,hb.1,hb.2]
  have hv : blend a b t * js a b t ≤ t := by
    have h1 := mul_le_mul_of_nonneg_left (gap_upper ha.1 hq) hu
    have h2 := mul_le_mul_of_nonneg_left (gap_upper hb.1 hq) ht.1
    have h3 := mul_le_mul_of_nonneg_left hs (mul_nonneg hu ht.1)
    unfold js
    unfold blend at *
    linarith only [h1,h2,h3,sq_nonneg t]
  rw [div_mul_eq_mul_div]
  apply le_of_mul_le_mul_left _ hq
  apply hv.trans
  rw [← mul_div_assoc,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hl ht.1]

end Ratio

open Lean in
run_cmd do
  for n in #[``Ratio.two_eq, ``Ratio.js_le, ``Ratio.js_upper, ``Ratio.js_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
