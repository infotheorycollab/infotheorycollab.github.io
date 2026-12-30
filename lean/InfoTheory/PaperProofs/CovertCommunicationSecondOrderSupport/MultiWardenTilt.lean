import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceMoments

/-! Theorem 1, Step 3 (KL). Alternative proof by exponential tilting of the
innocent product distribution. The tilt is defined even when the alternative
distribution has zeros. -/

open InfoTheory InfoTheory.Bridge Finset Real

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z : Type*} [Fintype Z] {n : ℕ}

def multiWardenMGF (Q : ProbDist Z) (f : Z → ℝ) := finiteMean Q (fun z => exp (f z))

theorem multiWardenMGF_pos (Q : ProbDist Z) (f : Z → ℝ) : 0 < multiWardenMGF Q f := by
  have h : ∃ z, 0 < Q.pmf z := by
    by_contra! h
    have hs : ∑ z, Q.pmf z ≤ 0 := sum_nonpos fun z _ => h z
    rw [Q.sum_one] at hs
    exact one_pos.not_ge hs
  obtain ⟨z,hp⟩ := h
  exact sum_pos' (fun a _ => mul_nonneg (Q.nonneg a) (exp_pos _).le)
    ⟨z,mem_univ z,mul_pos hp (exp_pos _)⟩

def multiWardenTilt (Q : ProbDist Z) (f : Z → ℝ) : ProbDist Z where
  pmf z := Q.pmf z * exp (f z) / multiWardenMGF Q f
  nonneg z := div_nonneg (mul_nonneg (Q.nonneg z) (exp_pos _).le) (multiWardenMGF_pos Q f).le
  sum_one := by
    rw [← sum_div]
    exact div_self (multiWardenMGF_pos Q f).ne'

/-- The residual KL divergence is retained, for later uses of Pinsker. -/
theorem multiWardenTilt_split (Q : ProbDist Z) (hQ : ∀ z, 0 < Q.pmf z)
    (f : Z → ℝ) (R : ProbDist (Fin n → Z)) :
    let N := iidDist Q n
    let T := iidDist (multiWardenTilt Q f) n
    0 ≤ klNats R T ∧ klNats R N = klNats R T +
      finiteMean R (fun x => ∑ i, f (x i)) - n * log (multiWardenMGF Q f) := by
  intro N T
  have hN (x) : 0 < N.pmf x := prod_pos (s := univ) fun i _ => hQ (x i)
  have hT (x) : 0 < T.pmf x := prod_pos (s := univ) fun i _ =>
    div_pos (mul_pos (hQ (x i)) (exp_pos _)) (multiWardenMGF_pos Q f)
  refine ⟨mul_nonneg (Real.log_nonneg (by norm_num))
    (klDivergence_nonneg R T fun x hx => ((hT x).ne' hx).elim),?_⟩
  have he (x) : log (T.pmf x) = log (N.pmf x) + (∑ i, f (x i)) - n * log (multiWardenMGF Q f) := by
    change log (∏ i, Q.pmf (x i) * exp (f (x i)) / multiWardenMGF Q f) =
      log (∏ i, Q.pmf (x i)) + _ - _
    rw [prod_div_distrib,prod_mul_distrib,← Real.exp_sum,prod_const,card_univ,Fintype.card_fin]
    change log (N.pmf x * exp (∑ i, f (x i)) / multiWardenMGF Q f ^ n) = _
    rw [Real.log_div (mul_pos (hN x) (exp_pos _)).ne' (pow_pos (multiWardenMGF_pos Q f) n).ne',
      Real.log_mul (hN x).ne' (exp_pos _).ne',Real.log_exp,Real.log_pow]
    rfl
  have hm : n * log (multiWardenMGF Q f) =
      ∑ x, R.pmf x * (n * log (multiWardenMGF Q f)) := by
    rw [← sum_mul,R.sum_one,one_mul]
  rw [klNats_eq_sum,klNats_eq_sum,hm]
  unfold finiteMean
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · next h => simp [le_antisymm h (R.nonneg x)]
  · next h =>
    have hx := lt_of_not_ge h
    rw [Real.log_div hx.ne' (hN x).ne',Real.log_div hx.ne' (hT x).ne',he]
    ring

private theorem wardenExpCubic {x b : ℝ} (hx : |x| ≤ b) (hb : b ≤ 1) :
    exp x ≤ 1 + x + x^2 / 2 + b^3 := by
  have h := Real.exp_bound (hx.trans hb) (n := 3) (by decide)
  have he : (∑ m ∈ range 3, x^m / m.factorial) = 1 + x + x^2 / 2 := by
    norm_num [sum_range_succ,Nat.factorial]
  rw [he] at h
  have h' : exp x - (1 + x + x^2/2) ≤ b^3 := by
    refine ((le_abs_self _).trans h).trans (le_trans ?_ (pow_le_pow_left₀ (abs_nonneg x) hx 3))
    refine mul_le_of_le_one_right (by positivity) ?_
    norm_num [Nat.factorial]
  linarith only [h']

/-- Natural-log MGF bound with the sharp quadratic coefficient. -/
theorem multiWardenMGF_log (Q : ProbDist Z) (f : Z → ℝ) (hm : finiteMean Q f = 0)
    {b : ℝ} (hf : ∀ z, |f z| ≤ b) (hb : b ≤ 1) :
    log (multiWardenMGF Q f) ≤ finiteMean Q (fun z => (f z)^2) / 2 + b^3 := by
  have h : multiWardenMGF Q f ≤ 1 + finiteMean Q (fun z => (f z)^2) / 2 + b^3 := by
    calc
      _ ≤ ∑ z, Q.pmf z * (1 + f z + (f z)^2 / 2 + b^3) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (wardenExpCubic (hf z) hb) (Q.nonneg z)
      _ = _ := by
        unfold finiteMean at hm ⊢
        simp only [mul_add,mul_one,← mul_div_assoc,sum_add_distrib,← sum_div,← sum_mul,
          hm,Q.sum_one,one_mul,add_zero]
  linarith only [h,Real.log_le_sub_one_of_pos (multiWardenMGF_pos Q f)]

end

open Lean in
run_cmd do
  for decl in [``multiWardenMGF_pos, ``multiWardenTilt_split, ``wardenExpCubic,
      ``multiWardenMGF_log] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
