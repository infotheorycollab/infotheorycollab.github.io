import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectTail

/-! One block of the common or private channel, decoded with a side-dependent
likelihood for the reconstructed noise. The likelihood may be mismatched. -/
open InfoTheory.Bridge Finset
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {A X Z Y M S : Type} [Fintype A] [Fintype X] [Fintype Z] [Fintype Y]
  [Fintype M] [Nonempty M] {n : ℕ}

theorem likelihood_pack (φ : X → Z ≃ Y) (π : ProbDist X) (P : ProbDist A)
    (m : A → M) (s : A → S) (z : A → Fin n → Z)
    (w : S → Fin n → ProbDist Z)
    (hu : ∀ a, 0 < P.pmf a → ∀ t y,
      (∑ x, if φ x (z a t) = y then π.pmf x else 0) = 1 / (Fintype.card Y : ℝ))
    {T : ℝ} (hT : 0 < T) :
    ∃ (e : M → Fin n → X) (d : S → (Fin n → Y) → M),
      avg P (fun a => flag (d (s a) (fun t => φ (e (m a) t) (z a t)) ≠ m a)) ≤
        avg P (fun a => flag (¬T ≤ ∏ t, (w (s a) t).pmf (z a t))) +
          Fintype.card M * ((1 / (Fintype.card Y : ℝ)) ^ n / T) := by
  let test (u : S) (x : Fin n → X) (y : Fin n → Y) :=
    T ≤ ∏ t, (w u t).pmf ((φ (x t)).symm (y t))
  apply pack P (iidDist π n) m s (fun a x t => φ (x t) (z a t)) test
    (fun a => T ≤ ∏ t, (w (s a) t).pmf (z a t)) (by positivity)
  · intro a ha x
    simpa [test] using ha
  · intro a ha x'
    apply (le_div_iff₀ hT).mpr
    rw [← score_block φ π (z a) (hu a ha) (w (s a)) x']
    unfold avg
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ((iidDist π n).nonneg _)
    simp only [flag, test]
    split
    next h => simpa using h
    next => rw [zero_mul]; exact prod_nonneg fun _ _ => ProbDist.nonneg _ _

lemma exp_log2 (x : ℝ) (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  rw [log2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (Real.log_pos
    (by norm_num : (1 : ℝ) < 2)).ne', Real.exp_log hx]

lemma product_log2 {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    (2 : ℝ) ^ (∑ i, log2 (p i)) = ∏ i, p i := by
  rw [← exp_log2 (∏ i, p i) (prod_pos fun i _ => hp i)]
  congr 1
  unfold log2
  rw [Real.log_prod (fun i _ => (hp i).ne'), sum_div]

end
end InfoTheory.PaperProofs.Dmbc.Direct
