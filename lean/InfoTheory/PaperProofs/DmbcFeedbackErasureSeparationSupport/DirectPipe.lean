import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectCover

/-! Achieving a private or common rate with a deterministic side-information function. -/
open InfoTheory.Bridge Finset Filter
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {N X Z Y S : Type} [Fintype N] [Fintype X] [Fintype Z] [Fintype Y] {n : ℕ}

/-- A block may be taken from a longer experiment. This only fixes its marginal law. -/
def HasLaw {A B : Type} [Fintype A] [Fintype B] (P : ProbDist A) (z : A → B)
    (Q : ProbDist B) := ∀ f : B → ℝ, avg P (f ∘ z) = avg Q f

lemma HasLaw.pos {A B : Type} [Fintype A] [Fintype B] {P : ProbDist A} {z : A → B}
    {Q : ProbDist B} (h : HasLaw P z Q) (a : A) (ha : 0 < P.pmf a) : 0 < Q.pmf (z a) := by
  have hh := h (fun b => flag (b = z a))
  rw [avg, avg] at hh
  simp only [Function.comp_def, flag, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true] at hh
  rw [← hh]
  apply lt_of_lt_of_le ha
  simpa using (single_le_sum (f := fun i => if z i = z a then P.pmf i else 0)
    (fun i _ => by split; exact P.nonneg _; exact le_rfl) (mem_univ a))

lemma coord_pos {P : ProbDist N} {x : Fin n → N} (h : 0 < (iidDist P n).pmf x)
    (i : Fin n) : 0 < P.pmf (x i) := by
  apply (P.nonneg _).lt_of_ne
  intro he
  exact h.ne' (prod_eq_zero (mem_univ i) he.symm)

/-- A channel code exists for arbitrary message statistics, including dependence
on earlier noise. The decoder is given a prescribed function of this block's noise. -/
def Pipe (μ : ProbDist N) (φ : X → Z ≃ Y) (v : N → Z) (s : (Fin n → N) → S)
    (R δ : ℝ) :=
  ∀ {A M : Type} [Fintype A] [Fintype M] [Nonempty M] (P : ProbDist A)
    (z : A → Fin n → N) (m : A → M), HasLaw P z (iidDist μ n) →
    (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ (n * R) →
    ∃ (e : M → Fin n → X) (d : S → (Fin n → Y) → M),
      avg P (fun a => flag (d (s (z a)) (fun t => φ (e (m a) t) (v (z a t))) ≠ m a)) ≤ δ

end
end InfoTheory.PaperProofs.Dmbc.Direct
