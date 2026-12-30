import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SparseComparison

/-! Theorem 1, achievability. A transmitted word is averaged over the composition
shell. The M other words are drawn independently with replacement. Comparing
likelihoods directly handles zero entries of the active rows. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y : Type*} [Fintype Y] {n : ℕ}

private theorem rival_union {A : Type*} [Fintype A] [Nonempty A] (M : ℕ)
    (p : A → Prop) [DecidablePred p] :
    (∑ X : Fin M → A, if ∃ i, p (X i) then (1:ℝ) else 0) /
      Fintype.card (Fin M → A) ≤
      M * ((∑ a : A, if p a then (1:ℝ) else 0) / Fintype.card A) := by
  classical
  let f := fun a => if p a then (1:ℝ) else 0
  have h (X : Fin M → A) :
      (if ∃ i, p (X i) then (1:ℝ) else 0) ≤ ∑ i, f (X i) := by
    have h₀ (i : Fin M) (_ : i ∈ univ) : 0 ≤ f (X i) := by unfold f; split <;> norm_num
    split
    · next hp =>
      obtain ⟨i,hi⟩ := hp
      simpa only [f, if_pos hi] using single_le_sum (f := fun i => f (X i)) h₀ (mem_univ i)
    · exact sum_nonneg h₀
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun X _ => h X)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [sum_comm, sum_div]
  have he (i : Fin M) : (∑ X : Fin M → A, f (X i)) / Fintype.card (Fin M → A) =
      (∑ a, f a) / Fintype.card A := by
    let swap : ((Fin M → A) × A) → ((Fin M → A) × A) :=
      fun z => (Function.update z.1 i z.2, z.1 i)
    have hi : Function.Involutive swap := by
      rintro ⟨X,a⟩
      simp [swap, Function.update_idem]
    have hs := Equiv.sum_comp (hi.toPerm swap) (fun z => f z.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
    have hA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    have hX : (0:ℝ) < Fintype.card (Fin M → A) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff hX.ne' hA.ne', mul_comm, mul_comm _ (Fintype.card (Fin M → A):ℝ)]
    simpa [swap, nsmul_eq_mul, ← mul_sum] using hs
  simp_rw [he]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, f]

/-- Probability that at least one of M independent rivals passes, integrated
against the output of an independent uniform true word. -/
noncomputable def multiFalsePass (Q : ProbDist Y) (R : Fin n → ProbDist Y)
    (γ : ℝ) (M : ℕ) : ℝ :=
  ∑ y, (permutedRows R).pmf y *
    ((∑ X : Fin M → Equiv.Perm (Fin n),
      if ∃ j, exp γ * (iidDist Q n).pmf y < ∏ i, (R (X j i)).pmf (y i)
      then (1:ℝ) else 0) / Fintype.card (Fin M → Equiv.Perm (Fin n)))

/-- The exact second-moment union bound, with no sparsity restriction. -/
theorem multiFalsePass_le (Q : ProbDist Y) (R : Fin n → ProbDist Y)
    (hQ : ∀ y, 0 < Q.pmf y) (γ : ℝ) (M : ℕ) :
    let N := iidDist Q n
    let F := permutedRows R
    multiFalsePass Q R γ M ≤ M * exp (-γ) * (nullNorm N (fun y => F.pmf y / N.pmf y))^2 := by
  intro N F
  have hN (y : Fin n → Y) : 0 < N.pmf y :=
    Finset.prod_pos (s := univ) fun i _ => hQ (y i)
  unfold multiFalsePass nullNorm
  have hsq : 0 ≤ ∑ y, N.pmf y * (F.pmf y / N.pmf y)^2 :=
    sum_nonneg fun y _ => mul_nonneg (hN y).le (sq_nonneg _)
  rw [sq_sqrt hsq, mul_sum]
  apply sum_le_sum
  intro y _
  let g := fun σ : Equiv.Perm (Fin n) => ∏ i, (R (σ i)).pmf (y i)
  let t := exp γ * N.pmf y
  have ht : 0 < t := mul_pos (exp_pos _) (hN y)
  have h (σ) : (if t < g σ then (1:ℝ) else 0) ≤ g σ / t := by
    split
    · next h => exact (one_le_div ht).mpr h.le
    · exact div_nonneg (prod_nonneg fun _ _ => ProbDist.nonneg _ _) ht.le
  have hp : (∑ σ, if t < g σ then (1:ℝ) else 0) / Fintype.card (Equiv.Perm (Fin n)) ≤
      F.pmf y / t := by
    refine (div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← sum_div]
    exact div_right_comm _ _ _
  refine (mul_le_mul_of_nonneg_left ((rival_union M (fun σ => t < g σ)).trans
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))) (F.nonneg y)).trans_eq ?_
  dsimp only [t]
  rw [exp_neg]
  have hn := (hN y).ne'
  have he := (exp_pos γ).ne'
  field_simp
  <;> ring

/-- Uniform polynomial false-pass budget of Theorem 1, Step 1. Here M counts
only rivals, so the bound also applies after rounding the book size down. -/
theorem multiFalsePass_sparse {I : Type*} [Fintype I] (Q : ProbDist Y) (P : I → ProbDist Y)
    (hQ : ∀ y, 0 < Q.pmf y) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, ∀ (n : ℕ), 0 < n → ∀ (R : Fin n → ProbDist Y) (A : Finset (Fin n)),
      (∀ i ∉ A, R i = Q) → (∀ i ∈ A, ∃ j, R i = P j) → (A.card:ℝ) ≤ C * √n →
      ∀ (γ : ℝ) (M : ℕ), (M:ℝ) ≤ exp γ / (n:ℝ)^13 →
        multiFalsePass Q R γ M ≤ B / (n:ℝ)^13 := by
  obtain ⟨_,B,_,h⟩ := sparse_constant_composition Q P hQ hC
  refine ⟨B^2, ?_⟩
  intro n hn R A ha hp hc γ M hM
  have hb := (h n hn R A ha hp hc).2.1
  have hf := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hb
  refine (multiFalsePass_le Q R hQ γ M).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hM (exp_pos (-γ)).le)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hf 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [exp_neg]
  have he := (exp_pos γ).ne'
  field_simp

run_cmd do
  for result in #[``rival_union, ``multiFalsePass_le, ``multiFalsePass_sparse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
