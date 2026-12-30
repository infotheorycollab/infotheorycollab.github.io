import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Regularized
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

/-- The objective with the exact spectral norm, witnessed by an index i
attaining the maximum absolute eigenvalue of the shifted sector vector. -/
def exactScores (p : ℝ) := {y : ℝ | ∃ (b i : ℕ) (q : ℝ) (c v : ℕ → ℝ),
  0 < b ∧ 0 < q ∧ q < 1 ∧ Paired b c v ∧ (∀ j ≤ b, 0 ≤ c j) ∧
  i ≤ b ∧ (∀ j ≤ b, |v j| ≤ |v i|) ∧ expect b c q = 1 ∧
  (∀ x ∈ Set.Icc (0:ℝ) 1, expect b c x ≤ 1) ∧
  y = (-log |v i|/b)/log 2 - max (p-q) 0/p}

theorem cap_positive {b : ℕ} {c v : ℕ → ℝ} {q L : ℝ} (hq : 0 < q) (hu : q < 1)
    (hp : Paired b c v) (hv : ∀ j ≤ b, |v j| ≤ L) (he : expect b c q = 1) : 0 < L := by
  have h := fidelity_bound hp hv hq.le hu.le
  rw [he,abs_one] at h
  exact pos_of_mul_pos_left (zero_lt_one.trans_le h) (by positivity)

theorem exact_subset (p : ℝ) : exactScores p ⊆ scores p := by
  rintro _ ⟨b,i,q,c,v,hb,hq,hu,hp,hc,_,hv,he,hm,rfl⟩
  exact ⟨b,q,_,_,hb,hq,hu,cap_positive hq hu hp hv he,⟨c,v,hp,hc,hv,rfl⟩,he,hm,rfl⟩

theorem cofinal_scores {p y : ℝ} (h : y ∈ scores p) :
    ∃ z ∈ exactScores p, y ≤ z := by
  obtain ⟨b,q,L,F,hb,hq,hu,_,hf,he,hm,rfl⟩ := h
  obtain ⟨c,v,hp,hc,hv,rfl⟩ := hf
  obtain ⟨i,hi,hi'⟩ := exists_max_image (range (b+1)) (fun i => |v i|) ⟨0,mem_range_succ_iff.mpr (Nat.zero_le _)⟩
  have him : ∀ j ≤ b, |v j| ≤ |v i| := fun j hj => hi' j (mem_range_succ_iff.mpr hj)
  have hi'' := mem_range_succ_iff.mp hi
  have hl := Real.log_le_log (cap_positive hq hu hp him he) (hv i hi'')
  refine ⟨_,⟨b,i,q,c,v,hb,hq,hu,hp,hc,hi'',him,he,hm,rfl⟩,?_⟩
  exact sub_le_sub (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (neg_le_neg hl) (Nat.cast_nonneg _)) (by positivity)) le_rfl

theorem exact_variational {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    D p = sSup (exactScores p) := by
  have he : D p ∈ upperBounds (exactScores p) :=
    fun _ h => scores_upper hp hu (exact_subset p h)
  obtain ⟨z,hz,_⟩ := cofinal_scores (zero_score hp hu)
  refine le_antisymm ?_ (csSup_le ⟨z,hz⟩ he)
  rw [regularized hp hu]
  refine csSup_le ⟨_,zero_score hp hu⟩ ?_
  intro y hy
  obtain ⟨x,hx,hxy⟩ := cofinal_scores hy
  exact hxy.trans (le_csSup ⟨_,he⟩ hx)

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.cap_positive, ``PPT.exact_subset, ``PPT.cofinal_scores, ``PPT.exact_variational] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
