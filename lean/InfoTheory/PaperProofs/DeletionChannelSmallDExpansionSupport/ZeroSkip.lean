import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Gaps

/-! The atom of the zero-gap vector gives a uniform lower bound for
thinning on every cylinder, regardless of the dependence in the input. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {μ : List Bool → ℝ} {d : ℝ}

theorem skip_bounds (h : Consistent μ) {f : List Bool → ℝ}
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ μ u) (k : ℕ) (u : List Bool) :
    0 ≤ skip k f u ∧ skip k f u ≤ μ u := by
  induction k generalizing u with
  | zero => exact hf u
  | succ k ih =>
    rw [skip]
    exact ⟨add_nonneg (ih _).1 (ih _).1,
      (add_le_add (ih _).2 (ih _).2).trans_eq (h.2 u).2⟩

theorem future_bounds (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w)
    (hd : 0 ≤ d) (hd' : d < 1) (w u : List Bool) :
    (1-d)^w.length * μ (u ++ w) ≤ future μ d w u ∧ future μ d w u ≤ μ u := by
  have hd1 : 0 < 1-d := by linarith
  induction w generalizing u with
  | nil => simp [future]
  | cons a w ih =>
    let f := fun z => future μ d w (z ++ [a])
    have hf (z : List Bool) : 0 ≤ f z ∧ f z ≤ μ z := by
      refine ⟨le_trans (mul_nonneg (by positivity) (hp _)) (ih _).1, (ih _).2.trans ?_⟩
      cases a <;> linarith [(h.2 z).2, hp (z ++ [true]), hp (z ++ [false])]
    let g := fun k => ((1-d) * d^k) * skip k f u
    have hg (k : ℕ) : 0 ≤ g k :=
      mul_nonneg (by positivity) (skip_bounds h hf k u).1
    have hu (k : ℕ) : g k ≤ ((1-d) * d^k) * μ u :=
      mul_le_mul_of_nonneg_left (skip_bounds h hf k u).2 (by positivity)
    have hgeom := ((hasSum_geometric_of_lt_one hd hd').mul_left (1-d)).mul_right (μ u)
    have hs : Summable g := Summable.of_nonneg_of_le hg hu hgeom.summable
    rw [future]
    refine ⟨le_trans ?_ (hs.le_tsum 0 (fun j _ => hg j)), (hs.tsum_le_tsum hu hgeom.summable).trans_eq ?_⟩
    · have hx := mul_le_mul_of_nonneg_left (ih (u ++ [a])).1 hd1.le
      simpa [g, skip, f, List.append_assoc, pow_succ', mul_assoc] using hx
    · rw [hgeom.tsum_eq, mul_inv_cancel₀ hd1.ne', one_mul]

theorem zero_skip (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w)
    (hd : 0 ≤ d) (hd' : d < 1) (w : List Bool) :
    (1-d)^(w.length-1) * μ w ≤ thin μ d w := by
  cases w with
  | nil => simp [thin]
  | cons a w => simpa [thin] using (future_bounds h hp hd hd' w [a]).1

open Lean in
run_cmd do
  for nm in #[``skip_bounds, ``future_bounds, ``zero_skip] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
