import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnPairs

/-! Predicting the corrected sign two times ahead and comparing
with the original endpoint statistic. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

variable {X : Type} [Fintype X] {M : ReturnChain X} (R : PairProcess M)
    {f : X → ℝ} {l : ℝ}

def PairProcess.bilinear (k : ℕ) (u v : X → ℝ) :=
  av (R.pair k) (fun p => u p.1 * v p.2)

def PairProcess.cor (k : ℕ) := R.bilinear k M.sign M.sign

def PairProcess.corrected (f : X → ℝ) (k : ℕ) := R.bilinear k M.test f

lemma PairProcess.bilinear_diff (k : ℕ) (u v w : X → ℝ) (c : ℝ) :
    R.bilinear k u v-c*R.bilinear k u w = R.bilinear k u (fun x => v x-c*w x) := by
  unfold bilinear
  rw [← av_scale,← av_sub]
  apply congrArg (av (R.pair k))
  funext x
  ring

lemma PairProcess.bilinear_bound (k : ℕ) {u v w : X → ℝ} (hu : ∀ x, |u x| ≤ 1)
    (hv : ∀ x, |v x| ≤ w x) : |R.bilinear k u v| ≤ av R.π w := by
  rw [← R.right k w]
  apply av_abs_bound
  intro p
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hu p.1)).trans (hv _)

lemma PairProcess.corrected_zero (h : Correction M f l) :
    R.corrected f 0 = 1-R.beta := by
  classical
  unfold corrected bilinear beta
  rw [R.initial,← av_const R.π 1,← av_sub]
  apply congrArg (av R.π)
  funext x
  change M.test x*f x = 1-M.bad x
  by_cases hx : x = M.A
  · simp [hx,ReturnChain.test,ReturnChain.good,ReturnChain.bad,M.pos,h.one]
  by_cases hy : x = M.B
  · simp [hy,ReturnChain.test,ReturnChain.good,ReturnChain.bad,M.neg,h.neg]
  simp [ReturnChain.test,ReturnChain.good,ReturnChain.bad,hx,hy]

lemma PairProcess.corrected_one (h : Correction M f l) :
    |R.corrected f 1+(1-R.beta)| ≤ 2*M.q := by
  rw [← R.corrected_zero h,← sub_neg_eq_add,← neg_one_mul (R.corrected f 0)]
  unfold corrected
  rw [show R.bilinear 1 M.test f = R.bilinear 0 M.test (M.next f) from R.step 0 M.test f,
    R.bilinear_diff]
  rw [← av_const R.π (2*M.q)]
  apply R.bilinear_bound 0 M.bound_test
  intro x
  rw [h.step,show -f x+l*M.iA x- -1*f x = l*M.iA x by ring]
  unfold ReturnChain.iA
  split
  · rw [mul_one,abs_of_nonneg h.scale.1]; exact h.scale.2
  simp [M.hq]

lemma PairProcess.corrected_two (h : Correction M f l) {d : ℝ}
    (hd : M.q * av R.π M.iA ≤ d) (k : ℕ) :
    |R.corrected f (k+2)-(1-l)*R.corrected f k| ≤ 2*M.q*(R.beta+d) := by
  have hstep (j : ℕ) (g : X → ℝ) :
      R.bilinear (j+1) M.test g = R.bilinear j M.test (M.next g) := R.step j M.test g
  unfold corrected
  rw [hstep,hstep,R.bilinear_diff]
  apply le_trans (R.bilinear_bound k M.bound_test (M.two_step h))
  rw [av_scale,av_add,av_scale]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (by linarith [M.hq])

end
run_cmd do
  for result in #[``PairProcess.bilinear_diff, ``PairProcess.bilinear_bound, ``PairProcess.corrected_zero, ``PairProcess.corrected_one,
      ``PairProcess.corrected_two] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
