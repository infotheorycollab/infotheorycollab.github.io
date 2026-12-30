import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Achievability
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Order
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

/-- The shifted cap L may be any positive upper bound. Taking the smallest
one is equivalent, since the score decreases with L. -/
def scores (p : ℝ) := {y : ℝ | ∃ (b : ℕ) (q L : ℝ) (F : ℝ → ℝ),
  0 < b ∧ 0 < q ∧ q < 1 ∧ 0 < L ∧ Block b L F ∧ F q = 1 ∧
  (∀ x ∈ Set.Icc (0:ℝ) 1, F x ≤ 1) ∧ y = (-log L/b)/log 2 - max (p-q) 0/p}

def V (p : ℝ) := sSup (scores p)

variable {p q L : ℝ} {b : ℕ} {F : ℝ → ℝ}
theorem score_le (hb : 0 < b) (hq : 0 < q) (hv : q < 1)
    (hL : 0 < L) (hf : Block b L F) (he : F q = 1)
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, F x ≤ 1) :
    (-log L/b)/log 2 ≤ D q := by
  obtain ⟨c,v,hh,hc,hw,rfl⟩ := hf
  have h := max_expectation hb hh hc hq hv (by rw [he];norm_num)
    (by rw [he];exact hm) hL hw
  rwa [he,log_one,zero_sub] at h

theorem scores_upper (hp : 0 < p) (hu : p < 1) : D p ∈ upperBounds (scores p) := by
  rintro y ⟨b,q,L,F,hb,hq,hv,hL,hf,he,hm,rfl⟩
  exact sub_le_iff_le_add.mpr ((score_le hb hq hv hL hf he hm).trans (comparison hp hu hq hv))

theorem zero_score (hp : 0 < p) (hu : p < 1) : 0 ∈ scores p := by
  refine ⟨1,p,1,fun _ => 1,by decide,hp,hu,zero_lt_one,?_,rfl,fun _ _ => le_rfl,by simp⟩
  exact ⟨_,_,identity_paired 1,fun _ _ => zero_le_one,fun _ _ => by simp,
    funext (identity_expect 1)⟩

theorem V_le (hp : 0 < p) (hu : p < 1) : V p ≤ D p :=
  csSup_le ⟨_,zero_score hp hu⟩ (scores_upper hp hu)

theorem peak_scores (hp : 0 < p) (hu : p < 1) (hb : 0 < b) (hq : 0 < q) (hv : q < 1)
    (hL : 0 < L) (hf : Block b L F) (he : 0 < F q)
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, F x ≤ F q) :
    ((log (F q)-log L)/b)/log 2 ≤ 1 ∧
    ((log (F q)-log L)/b)/log 2 ≤ V p + max (p-q) 0/p := by
  have hw := hf.scale (inv_pos.mpr he).le
  have hL' : 0 < (F q)⁻¹*L := by positivity
  have he' : (F q)⁻¹*F q = 1 := inv_mul_cancel₀ he.ne'
  have hm' : ∀ x ∈ Set.Icc (0:ℝ) 1, (F q)⁻¹*F x ≤ 1 :=
    fun x hx => by rw [inv_mul_eq_div,div_le_one he]; exact hm x hx
  rw [show log (F q)-log L = -log ((F q)⁻¹*L) by rw [Real.log_mul (by positivity) hL.ne',Real.log_inv];ring]
  refine ⟨(score_le hb hq hv hL' hw he' hm').trans (capacity_le_one hq.le hv.le),?_⟩
  exact sub_le_iff_le_add.mp (le_csSup (show BddAbove (scores p) from ⟨_,scores_upper hp hu⟩)
    ⟨b,q,_,_,hb,hq,hv,hL',hw,he',hm',rfl⟩)

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.score_le, ``PPT.scores_upper, ``PPT.zero_score, ``PPT.V_le, ``PPT.peak_scores] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
