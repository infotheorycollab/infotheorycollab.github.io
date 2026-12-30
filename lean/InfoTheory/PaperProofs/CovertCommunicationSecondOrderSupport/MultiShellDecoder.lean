import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTrueWord

/-! Theorem 1, Step 1. A book of M+1 messages at one key consists of
independent uniform permutations of a fixed list of rows. All conditional
bounds hold separately for each transmitted message, including for M = 0. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Y : Type*} [Fintype Y] {n M : ℕ}

/-- Return the unique passing message. If there is no unique passer, give
the deterministic default answer 0. Exact threshold ties do not pass. -/
def multiThresholdDecoder (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (X : Fin (M+1) → Equiv.Perm (Fin n)) (y : Fin n → Y) : Fin (M+1) := by
  classical
  exact if h : ∃! j, exp γ * (iidDist Q n).pmf y < (trueWordLaw (R ∘ X j)).pmf y
    then h.exists.choose else 0

def multiDecoderError (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (X : Fin (M+1) → Equiv.Perm (Fin n)) (j : Fin (M+1)) : ℝ :=
  ∑ y, if multiThresholdDecoder Q R γ X y ≠ j then (trueWordLaw (R ∘ X j)).pmf y else 0

/-- The rivals are all positions except j. -/
def multiBookFalsePass (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (X : Fin (M+1) → Equiv.Perm (Fin n)) (j : Fin (M+1)) : ℝ :=
  ∑ y, (trueWordLaw (R ∘ X j)).pmf y *
    if ∃ k, exp γ * (iidDist Q n).pmf y < (trueWordLaw (R ∘ X (j.succAbove k))).pmf y
    then (1:ℝ) else 0

theorem multiTrueMiss_perm (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    multiTrueMiss Q (R ∘ σ) γ = multiTrueMiss Q R γ := by
  symm
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl Y)) _ _ fun y => ?_
  change (if (trueWordLaw R).pmf y ≤ exp γ * (iidDist Q n).pmf y
    then (trueWordLaw R).pmf y else 0) =
    if (trueWordLaw (R ∘ σ)).pmf (y ∘ σ) ≤ exp γ * (iidDist Q n).pmf (y ∘ σ)
    then (trueWordLaw (R ∘ σ)).pmf (y ∘ σ) else 0
  have h₁ : (trueWordLaw (R ∘ σ)).pmf (y ∘ σ) = (trueWordLaw R).pmf y :=
    Equiv.prod_comp σ (fun i => (R i).pmf (y i))
  have h₂ : (iidDist Q n).pmf (y ∘ σ) = (iidDist Q n).pmf y :=
    Equiv.prod_comp σ (fun i => Q.pmf (y i))
  rw [h₁, h₂]

/-- Deterministic inequality, with the same miss budget for every book. -/
theorem multiDecoderError_le (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (X : Fin (M+1) → Equiv.Perm (Fin n)) (j : Fin (M+1)) :
    multiDecoderError Q R γ X j ≤ multiTrueMiss Q R γ + multiBookFalsePass Q R γ X j := by
  rw [← multiTrueMiss_perm Q R γ (X j)]
  unfold multiDecoderError multiTrueMiss multiBookFalsePass
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  let p := fun i => exp γ * (iidDist Q n).pmf y < (trueWordLaw (R ∘ X i)).pmf y
  have hn := (trueWordLaw (R ∘ X j)).nonneg y
  by_cases h : ∃ k, p (j.succAbove k)
  · rw [if_pos h, mul_one]
    split_ifs <;> linarith
  rw [if_neg h, mul_zero, add_zero]
  by_cases hm : p j
  · have hu : ∃! i, p i := by
      refine ⟨j, hm, fun i hi => ?_⟩
      by_contra hij
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      exact h ⟨k, hi⟩
    have hd : multiThresholdDecoder Q R γ X y = j := by
      unfold multiThresholdDecoder
      rw [dif_pos hu]
      exact hu.unique hu.exists.choose_spec hm
    rw [if_neg (not_ne_iff.mpr hd), if_neg (not_le.mpr hm)]
  · rw [if_pos (le_of_not_gt hm)]
    split <;> first | exact le_rfl | exact hn

/-- The uniform book law factors into its jth draw and the ordered
remaining M independent draws. Repeated permutations are allowed. -/
private theorem book_factor {A : Type*} [Fintype A] (j : Fin (M+1))
    (f : A → ℝ) (g : (Fin M → A) → ℝ) :
    (∑ X : Fin (M+1) → A, f (X j) * g (X ∘ j.succAbove)) / Fintype.card (Fin (M+1) → A) =
      ((∑ a, f a) / Fintype.card A) * ((∑ Z, g Z) / Fintype.card (Fin M → A)) := by
  let e := Fin.insertNthEquiv (fun _ => A) j
  rw [← Equiv.sum_comp e (fun X => f (X j) * g (X ∘ j.succAbove)),
    ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    div_mul_div_comm, sum_mul_sum]
  refine congrArg (fun a : ℝ => a / _) (sum_congr rfl fun a _ => sum_congr rfl fun Z _ => ?_)
  have he : e (a,Z) ∘ j.succAbove = Z := by
    funext k
    simp [e, Fin.insertNthEquiv_apply]
  rw [he]
  simp [e, Fin.insertNthEquiv_apply]

/-- Exact expectation of the false-pass component, separated from the
decoder error for use in message pruning. The right side is the unfolded
multiFalsePass Q R γ M of MultiShellRival. -/
theorem multiBookFalsePass_mean (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (j : Fin (M+1)) :
    (∑ X : Fin (M+1) → Equiv.Perm (Fin n), multiBookFalsePass Q R γ X j) /
      Fintype.card (Fin (M+1) → Equiv.Perm (Fin n)) =
    ∑ y : Fin n → Y,
      ((∑ σ : Equiv.Perm (Fin n), ∏ i, (R (σ i)).pmf (y i)) /
        Fintype.card (Equiv.Perm (Fin n))) *
      ((∑ Z : Fin M → Equiv.Perm (Fin n),
        if ∃ k, exp γ * (iidDist Q n).pmf y < ∏ i, (R (Z k i)).pmf (y i)
        then (1:ℝ) else 0) / Fintype.card (Fin M → Equiv.Perm (Fin n))) := by
  unfold multiBookFalsePass
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun y _ => ?_
  exact book_factor j (fun σ : Equiv.Perm (Fin n) => (trueWordLaw (R ∘ σ)).pmf y)
    (fun Z => if ∃ k, exp γ * (iidDist Q n).pmf y < (trueWordLaw (R ∘ Z k)).pmf y
      then (1:ℝ) else 0)

/-- In particular the hypotheses can be supplied by multiTrueMiss_positive
or multiTrueMiss_zero, and multiFalsePass_sparse for M rivals. -/
theorem multiDecoder_expected (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ)
    (j : Fin (M+1)) {ε δ : ℝ} (hm : multiTrueMiss Q R γ ≤ ε)
    (hf : (∑ y : Fin n → Y,
      ((∑ σ : Equiv.Perm (Fin n), ∏ i, (R (σ i)).pmf (y i)) /
        Fintype.card (Equiv.Perm (Fin n))) *
      ((∑ Z : Fin M → Equiv.Perm (Fin n),
        if ∃ k, exp γ * (iidDist Q n).pmf y < ∏ i, (R (Z k i)).pmf (y i)
        then (1:ℝ) else 0) / Fintype.card (Fin M → Equiv.Perm (Fin n)))) ≤ δ) :
    (∑ X : Fin (M+1) → Equiv.Perm (Fin n), multiDecoderError Q R γ X j) /
      Fintype.card (Fin (M+1) → Equiv.Perm (Fin n)) ≤ ε + δ := by
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun X _ => multiDecoderError_le Q R γ X j))
    (Nat.cast_nonneg _)).trans ?_
  rw [sum_add_distrib, add_div, multiBookFalsePass_mean, sum_const, card_univ, nsmul_eq_mul]
  refine add_le_add (le_trans ?_ hm) hf
  have h : (Fintype.card (Fin (M+1) → Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm, mul_div_cancel_right₀ _ h]

end

open Lean in
run_cmd do
  for decl in [``multiTrueMiss_perm, ``multiDecoderError_le, ``book_factor,
      ``multiBookFalsePass_mean, ``multiDecoder_expected] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
