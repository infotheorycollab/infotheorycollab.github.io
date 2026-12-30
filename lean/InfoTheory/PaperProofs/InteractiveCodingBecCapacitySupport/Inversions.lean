import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- Opposite-parity levels that reach the threshold out of order. Missing times
are encoded by the sentinel R. -/
def IsInversion {T : ℕ} (R : ℕ) (τ : Fin T → ℕ) (a b : Fin T) : Prop :=
  a < b ∧ a.val % 2 ≠ b.val % 2 ∧ τ b < R ∧ τ b < τ a

theorem inversion_count {T R : ℕ} (τ : Fin T → ℕ) (hτ : ∀ i, τ i ≤ R)
    (parity : ∀ i j, τ i = τ j → τ i < R → i.val % 2 = j.val % 2) :
    ∃ missing : Finset (Fin T), (∀ i, i ∈ missing ↔ τ i = R) ∧
      ∃ inversions : Finset (Fin T × Fin T),
        (∀ i j, (i, j) ∈ inversions ↔ IsInversion R τ i j) ∧
        T ≤ missing.card + R + 2 * inversions.card := by
  classical
  let hits := (Finset.univ : Finset (Fin T)).filter (fun i => τ i < R)
  let missing := (Finset.univ : Finset (Fin T)).filter (fun i => ¬ τ i < R)
  let later (i : Fin T) := ∃ j : Fin T, i < j ∧ τ i = τ j
  let dup := hits.filter later
  let final := hits.filter (fun i => ¬ later i)
  let inv := (Finset.univ : Finset (Fin T × Fin T)).filter (fun z => IsInversion R τ z.1 z.2)
  have hcovered : hits.card + missing.card = T := by
    simpa [hits, missing] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin T))) (fun i => τ i < R)
  have hsplit : dup.card + final.card = hits.card :=
    Finset.card_filter_add_card_filter_not (s := hits) later
  have hfinal : final.card ≤ R := by
    simpa using (Finset.card_le_card_of_injOn (s := final) (t := Finset.range R) τ
      (fun i hi => by simpa [hits] using ((Finset.mem_filter.mp hi).1))
      (fun i hi j hj eq => by
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact (hi' ⟨j, hij, eq⟩).elim
        · rfl
        · exact (hj' ⟨i, hji, eq.symm⟩).elim))
  have step (i : dup) : ∃ j : Fin T, i.val < j ∧ τ i.val = τ j :=
    (Finset.mem_filter.mp i.property).2
  let next (i : dup) : Fin T := ⟨i.val.val + 1, by
    obtain ⟨j, hij, _⟩ := step i
    exact (Nat.succ_le_of_lt hij).trans_lt j.isLt⟩
  let witness (i : dup) : (Fin T × Fin T) × Bool :=
    if τ (next i) < τ i.val then ((i.val, next i), false)
    else ((next i, (step i).choose), true)
  have hw (i : dup) : (witness i).1 ∈ inv := by
    have hi : τ i.val < R := (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2
    have he := (step i).choose_spec
    have hs := parity i.val (step i).choose he.2 hi
    have hn : (next i).val = i.val.val + 1 := rfl
    have hj : i.val.val < (step i).choose.val := he.1
    have hdiff : (next i).val % 2 ≠ i.val.val % 2 := by omega
    have hne : τ (next i) ≠ τ i.val := fun eq =>
      hdiff (parity (next i) i.val eq (eq ▸ hi))
    by_cases h : τ (next i) < τ i.val
    · simp only [witness, h, ↓reduceIte, inv, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by change i.val.val < (next i).val; omega, hdiff.symm, h.trans hi, h⟩
    · simp only [witness, h, ↓reduceIte, inv, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, he.2 ▸ hi, ?_⟩
      · change (next i).val < (step i).choose.val
        omega
      · exact fun e => hdiff (e.trans hs.symm)
      · omega
  have hinj : Function.Injective witness := by
    intro i j eq
    have seq := congrArg Prod.snd eq
    have feq := congrArg (fun z => z.1.1) eq
    by_cases hi : τ (next i) < τ i.val <;> by_cases hj : τ (next j) < τ j.val
    · exact Subtype.ext (by simpa [witness, hi, hj] using feq)
    · simp [witness, hi, hj] at seq
    · simp [witness, hi, hj] at seq
    · simp only [witness, hi, hj, ↓reduceIte] at feq
      apply Subtype.ext
      apply Fin.ext
      have he := congrArg Fin.val feq
      change i.val.val + 1 = j.val.val + 1 at he
      omega
  have hdup : dup.card ≤ 2 * inv.card := by
    let f (i : dup) : inv × Bool := (⟨(witness i).1, hw i⟩, (witness i).2)
    have hi : Function.Injective f := by
      intro i j he
      apply hinj
      exact Prod.ext (congrArg (fun z => z.1.val) he) (congrArg (fun z : inv × Bool => z.2) he)
    simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective f hi
  refine ⟨missing, fun i => ?_, inv, fun i j => by simp [inv], by omega⟩
  simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi := hτ i
  omega

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
