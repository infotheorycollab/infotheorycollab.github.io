import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonChain
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonPositive
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonTranslate

/-! Average the positive minorant over all translates and isolate the diagonal. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset Spectrum
variable {n w M k t : ℕ} (hn : 2*w ≤ n) {a : ℝ} (C : Fin M → Word n)

def diag (a : ℝ) (k t : ℕ) := minorant (step hn a) k t (fun _ => 1)

theorem self_cost (a : ℝ) (hk : k ≤ w) (x : Slice n w) (t : ℕ) :
    minorant (step hn a) k t (kernel hn x x) = diag hn a k t := by
  have he (u) : stay (step hn a) k u (kernel hn x x) =
      stay (step hn a) k u (fun _ => 1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [kernel_self hn ((mem_range.mp hi).le.trans hk)]
  simp only [minorant,diag,he,kernel_self hn hk]

def charge (a b : ℝ) (t : ℕ) (i j : Fin M) :=
  if i=j then b else (1-a*wordDistance (C i) (C j)/2)^t

theorem local_charge (ha : 0 ≤ a) (hw : a*w ≤ 1/2) (hk' : 0 < k) (hk : k ≤ w)
    (t : ℕ) (y : Word n) :
    killed (step hn a) k t 0*((active C w y).card:ℝ)^2 ≤
      ∑ i : ↥(active C w y), ∑ j : ↥(active C w y), charge C a (diag hn a k t) t i j := by
  have hp (i) (hi : i < k) (j) (hj : j ≤ k) := step_nonneg hn ha hw
    (show i ≤ w by omega) (show j ≤ w by omega)
  have h := minorant_pos hn (translate C w y) hk hk' hp t
  rw [Fintype.card_coe] at h
  apply h.trans
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [charge]
  split
  · rename_i he
    obtain rfl := Subtype.ext he
    exact (self_cost hn a hk (translate C w y i) t).le
  rw [← translate_test C a w y i j]
  exact slice_minorant hn ha hw hk' hk _ _ t

theorem cube_charge (ha : 0 ≤ a) (hw : a*w ≤ 1/2) (hk' : 0 < k) (hk : k ≤ w) (t : ℕ) :
    killed (step hn a) k t 0*(M*(n.choose w:ℝ))^2 ≤ (2:ℝ)^n *
      ∑ i, ∑ j, (commonCount n w (wordDistance (C i) (C j)):ℝ) *
        charge C a (diag hn a k t) t i j := by
  have hh := sum_le_sum (s:=univ) fun y _ => local_charge hn C ha hw hk' hk t y
  rw [← Finset.mul_sum,pairs_count] at hh
  have hp := killed_nonneg (P:=step hn a) (k:=k)
    (fun i hi j hj => step_nonneg hn ha hw (by omega) (by omega)) t (Nat.zero_le k)
  apply le_trans (mul_le_mul_of_nonneg_left (active_square C w) hp)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

def pairs (z : ℝ) := ∑ i, ∑ j, if i=j then 0 else z^wordDistance (C i) (C j)

theorem weighted_charge {z V b : ℝ}
    (h : ∀ d ≤ n, V*(commonCount n w d:ℝ)*(1-a*d/2)^t ≤ z^d) :
    V * (∑ i, ∑ j, (commonCount n w (wordDistance (C i) (C j)):ℝ) *
      charge C a b t i j) ≤ M*(n.choose w:ℝ)*V*b + pairs C z := by
  have he : M*(n.choose w:ℝ)*V*b =
      ∑ i : Fin M, ∑ j : Fin M, if i=j then V*(n.choose w:ℝ)*b else 0 := by
    simp
    ring
  rw [he,pairs,← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [charge,← mul_assoc]
  by_cases hij : i=j
  · subst j
    have hh : wordDistance (C i) (C i) = 0 := by simp [wordDistance]
    simp [hh,commonCount]
  have hd : wordDistance (C i) (C j) ≤ n := by
    rw [← positions_card]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  simp only [ite_eq_right hij,zero_add]
  exact h _ hd

end
open Lean Elab Command in
run_cmd do
  for result in #[``self_cost,``local_charge,``cube_charge,``weighted_charge] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
