import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BlockInfo

/-! Comparison of a concatenated trace with its two separated segments. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
variable {d : ℝ} {p : Law} {n : ℕ} (hd : 0 ≤ d) (hu : d < 1)

theorem score_atom {a b c e u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 < a*b → 0 < c ∧ 0 < e ∧ 0 < u ∧ 0 < v) :
    a*b*(log u-log v) ≤ a*b*((log a-log c)+(log b-log e)) +
      c*e*(u/v) - a*b := by
  rcases (mul_nonneg ha hb).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_add,sub_zero]
    exact mul_nonneg (mul_nonneg hc he) (div_nonneg hu hv)
  obtain ⟨hc',he',hu',hv'⟩ := hs h
  have ha' := pos_of_mul_pos_left h hb
  have hb' := pos_of_mul_pos_right h ha
  have hh := log_le_sub_one_of_pos (by positivity : 0 < c*e*(u/v)/(a*b))
  have hmul := mul_le_mul_of_nonneg_right hh h.le
  rw [log_div (by positivity) h.ne',log_mul (by positivity) (by positivity),
    log_mul hc'.ne' he'.ne',log_div hu'.ne' hv'.ne',log_mul ha'.ne' hb'.ne',
    sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at hmul
  linarith

include hd hu

theorem mix_pos (hp : Good p n) (x : Word n) (hx : 0 < p (List.ofFn x))
    (y : List Bool) (hy : 0 < deletionProb d (List.ofFn x) y) :
    0 < mixture p d n y :=
  (mul_pos hx hy).trans_le (single_le_sum (fun z _ =>
    mul_nonneg (hp.1 z) (kernel_nonneg hd hu _ _)) (mem_univ x))

theorem prod_kernel (x z y w : List Bool)
    (hy : y.length ≤ x.length) (hw : w.length ≤ z.length) :
    deletionProb d x y * deletionProb d z w ≤ deletionProb d (x ++ z) (y ++ w) := by
  rw [kernel_raw,kernel_raw,kernel_raw,List.length_append,List.length_append,
    show x.length + z.length - (y.length + w.length) =
      x.length - y.length + (z.length - w.length) by omega,pow_add,pow_add]
  have hh : (subseqCount x y : ℝ) * subseqCount z w ≤ subseqCount (x ++ z) (y ++ w) := by
    exact_mod_cast count_join x y z w
  have : 0 < 1-d := sub_pos.mpr hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
  ring

omit hd hu in
theorem mix_ratio (p : Law) (n : ℕ) (y : List Bool) :
    (∑ x : Word n, p (List.ofFn x) *
      (deletionProb d (List.ofFn x) y / mixture p d n y)) ≤ 1 := by
  simp only [← mul_div_assoc,← sum_div]
  exact div_self_le_one _

open Lean in
run_cmd do
  for nm in #[``score_atom,``mix_pos,``prod_kernel,``mix_ratio] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
