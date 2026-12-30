import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnPrediction
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnEstimate

/-! The uniform return estimate for finite-state context chains. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

variable {X : Type} [Fintype X] {M : ReturnChain X} (R : PairProcess M)
    {f : X → ℝ} {l : ℝ}

lemma ReturnChain.signed_error (h : Correction M f l) (x y : X) :
    |M.sign x*M.sign y-M.test x*f y| ≤ M.bad x+2*(M.good x*M.bad y) := by
  classical
  have h0 : |M.sign y-f y| ≤ 2*M.bad y := by
    by_cases h1 : y = M.A
    · simp [h1,M.pos,h.one,ReturnChain.bad]
    by_cases h2 : y = M.B
    · simp [h2,M.neg,h.neg,ReturnChain.bad]
    rw [show M.bad y = 1 by simp [ReturnChain.bad,h1,h2]]
    exact (abs_sub _ _).trans (by linarith [h.unit y,M.bound y])
  have h1 := M.bound x
  have h2 := M.bound y
  rcases eq_or_ne (M.bad x) 0 with hz|hp
  · simp only [ReturnChain.test,ReturnChain.good,hz,sub_zero,mul_one,one_mul,zero_add,← mul_sub]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h0
  have ho : M.bad x = 1 := by
    unfold ReturnChain.bad at hp ⊢
    split
    · exact False.elim (hp (if_pos (by assumption)))
    rfl
  simp only [ReturnChain.test,ReturnChain.good,ho,sub_self,mul_zero,zero_mul,sub_zero,
    add_zero,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2

lemma PairProcess.compare (h : Correction M f l) (k : ℕ) :
    |(-1:ℝ)^k*R.cor k-(-1:ℝ)^k*R.corrected f k| ≤
       R.beta+2*min R.beta (k*M.q) := by
  rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  apply le_trans _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (R.crossing_bound k) (by norm_num : (0:ℝ) ≤ 2)))
  unfold cor corrected bilinear beta crossing
  rw [← av_sub,← R.left k M.bad,← av_scale,← av_add]
  apply av_abs_bound
  exact fun p => ReturnChain.signed_error h p.1 p.2

theorem PairProcess.return_bound {d : ℝ} (hd : 0 ≤ d) (hs : M.q*av R.π M.iA ≤ d) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∀ k : ℕ, ∀ w : ℝ, 1 ≤ w →
      |(-1:ℝ)^k*R.cor k-(1-2*M.q*u)^(k/2)| ≤
        2*R.beta+(4+2*((k/2:ℕ)+1:ℝ)*(R.beta+d))/w+4*w*M.q := by
  obtain ⟨u,hu,f,hf⟩ := M.correct
  refine ⟨u,hu,?_⟩
  intro k w hw
  have hμ : |1-2*M.q*u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hf.scale.2,M.hu],by linarith [hf.scale.1]⟩
  have hr : |(-1:ℝ)^k*R.cor k| ≤ 1 := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (R.bilinear_bound k M.bound M.bound).trans_eq (av_const R.π 1)
  exact return_error R.beta_nonneg hd M.hq hμ hr (R.corrected_zero hf)
    (R.corrected_one hf) (R.corrected_two hf hs) k (R.compare hf k) hw

end
run_cmd do
  for result in #[``ReturnChain.signed_error, ``PairProcess.compare, ``PairProcess.return_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
