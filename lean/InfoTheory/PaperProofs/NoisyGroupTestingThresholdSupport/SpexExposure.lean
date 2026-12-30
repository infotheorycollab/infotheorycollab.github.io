import Mathlib.Tactic

/-! Sequential exposure of independent, uniformly sampled columns.
The event at index i may depend on the previously exposed columns. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

noncomputable section

open scoped Classical

variable {ι α Ω : Type*}

def weight [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ∑ x, if P x then (1:ℝ) else 0

variable [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

omit [Fintype ι] [Fintype α] [Nonempty α] in
private def swapColumn (i : ι) : ((ι → α) × α) ≃ ((ι → α) × α) :=
  let f := fun t : (ι → α) × α => (Function.update t.1 i t.2, t.1 i)
  have inv : Function.Involutive f := by
    rintro ⟨x,a⟩
    simp [f]
  ⟨f,f,inv,inv⟩

omit [Nonempty α] in
theorem resample_sum (i : ι) (P : (ι → α) → Prop) :
    (∑ x : ι → α, weight (fun a => P (Function.update x i a))) =
      (Fintype.card α:ℝ) * weight P := by
  have h := Equiv.sum_comp (swapColumn (α := α) i)
    (fun t => if P t.1 then (1:ℝ) else 0)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  unfold weight
  refine Eq.trans ?_ (Eq.trans h ?_)
  · rfl
  · rw [mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [h]

/-- For each fixed exposure order, a uniform conditional bound for one
column multiplies over any specified receiver set R. Overlap between
donors and receivers is allowed. -/
theorem exposure_le (order : ι → ℕ) (P : (ι → α) → ι → Prop) {q : ℝ}
    (hq : 0 ≤ q)
    (hold : ∀ i j, i ≠ j → order j ≤ order i → ∀ x a, P (Function.update x i a) j ↔ P x j)
    (hnew : ∀ i x, weight (fun a => P (Function.update x i a) i) ≤ (Fintype.card α:ℝ)*q)
    (R : Finset ι) :
    weight (fun x => ∀ i ∈ R, P x i) ≤ (Fintype.card (ι → α):ℝ)*q^R.card := by
  induction R using Finset.induction_on_max_value order with
  | empty => simp [weight]
  | insert i R hi ho ih =>
    have hstep (x : ι → α) :
        weight (fun a => ∀ j ∈ insert i R, P (Function.update x i a) j) ≤
          (Fintype.card α:ℝ)*q*(if ∀ j ∈ R, P x j then (1:ℝ) else 0) := by
      have hh (a : α) : (∀ j ∈ R, P (Function.update x i a) j) ↔ ∀ j ∈ R, P x j := by
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        exact hold i j (by rintro rfl; contradiction) (ho j hj) x a
      by_cases h : ∀ j ∈ R, P x j
      · rw [if_pos h, mul_one]
        have he (a : α) : (∀ j ∈ insert i R, P (Function.update x i a) j) ↔
            P (Function.update x i a) i := by
          rw [forall_mem_insert, hh a, and_iff_left h]
        simpa only [weight, he] using hnew i x
      · simp [weight, forall_mem_insert, hh, h]
    have ht := sum_le_sum (s := univ) (fun x _ => hstep x)
    rw [resample_sum i (fun x => ∀ j ∈ insert i R, P x j), ← mul_sum] at ht
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := α)) : (0:ℝ) < _)
    refine ht.trans ?_
    rw [card_insert_of_notMem hi, pow_succ]
    have ih' : (∑ x, if ∀ j ∈ R, P x j then (1:ℝ) else 0) ≤
        (Fintype.card (ι → α):ℝ)*q^R.card := by
      refine le_trans (le_of_eq ?_) ih
      unfold weight
      apply sum_congr rfl
      intro x _
      split_ifs <;> rfl
    apply le_trans (mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤ (Fintype.card α:ℝ)*q))
    exact le_of_eq (by ring)

end

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``exposure_le
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
