import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Exchange
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

abbrev ExchangeCorrect {m N : ℕ}
    (s : OrderedStrategy (Fin m → Bool) (Fin m → Bool) (2 * m) N)
    (e : Fin N → Bool) (z : (Fin m → Bool) × (Fin m → Bool)) :=
  s.outputs z.1 z.2 e = ((exchange m).transcript z.1 z.2, (exchange m).transcript z.1 z.2)

theorem exchange_joint_count_alice {m N : ℕ}
    (s : OrderedStrategy (Fin m → Bool) (Fin m → Bool) (2 * m) N) (e : Fin N → Bool) :
    Fintype.card {z // ExchangeCorrect s e z} ≤ 2 ^ m * 2 ^ Fintype.card (Audible s.schedule e true) := by
  classical
  let Good (y : Fin m → Bool) :=
    {x : Fin m → Bool // (s.outputs x y e).2 = (exchange m).transcript x y}
  let f (z : {z // ExchangeCorrect s e z}) : Sigma Good :=
    ⟨z.val.2, ⟨z.val.1, congrArg Prod.snd z.property⟩⟩
  have hf : Function.Injective f := by
    intro z w eq
    exact Subtype.ext (Prod.ext
      (congrArg (fun v : Sigma Good => v.2.val) eq) (congrArg Sigma.fst eq))
  calc
    _ ≤ Fintype.card (Sigma Good) := Fintype.card_le_of_injective f hf
    _ ≤ _ := by
      rw [Fintype.card_sigma]
      calc
        _ ≤ ∑ _ : Fin m → Bool, 2 ^ Fintype.card (Audible s.schedule e true) :=
          Finset.sum_le_sum fun y _ => exchange_alice_count s y e
        _ = _ := by simp [Fintype.card_fun, Nat.mul_comm]

theorem exchange_joint_count_bob {m N : ℕ}
    (s : OrderedStrategy (Fin m → Bool) (Fin m → Bool) (2 * m) N) (e : Fin N → Bool) :
    Fintype.card {z // ExchangeCorrect s e z} ≤
      2 ^ m * 2 ^ Fintype.card (Audible s.schedule e false) := by
  classical
  let Good (x : Fin m → Bool) :=
    {y : Fin m → Bool // (s.outputs x y e).1 = (exchange m).transcript x y}
  let f (z : {z // ExchangeCorrect s e z}) : Sigma Good :=
    ⟨z.val.1, ⟨z.val.2, congrArg Prod.fst z.property⟩⟩
  have hf : Function.Injective f := by
    intro z w eq
    exact Subtype.ext (Prod.ext
      (congrArg Sigma.fst eq) (congrArg (fun v : Sigma Good => v.2.val) eq))
  calc
    _ ≤ Fintype.card (Sigma Good) := Fintype.card_le_of_injective f hf
    _ ≤ _ := by
      rw [Fintype.card_sigma]
      calc
        _ ≤ ∑ _ : Fin m → Bool, 2 ^ Fintype.card (Audible s.schedule e false) :=
          Finset.sum_le_sum fun x _ => exchange_bob_count s x e
        _ = _ := by simp [Fintype.card_fun, Nat.mul_comm]

def deliveredCount {N : ℕ} (e : Fin N → Bool) : ℕ :=
  Fintype.card {i : Fin N // e i = false}

private def audiblePartition {N : ℕ} (schedule e : Fin N → Bool) :
    Audible schedule e true ⊕ Audible schedule e false ≃ {i : Fin N // e i = false} where
  toFun
    | .inl i => ⟨i.val, i.property.2⟩
    | .inr i => ⟨i.val, i.property.2⟩
  invFun i := if h : schedule i.val = true then
    .inr ⟨i.val, fun hh => Bool.noConfusion (h.symm.trans hh), i.property⟩
    else .inl ⟨i.val, h, i.property⟩
  left_inv i := by
    cases i with
    | inl i => simp [i.property.1]
    | inr i =>
      have h : schedule i.val = true := Bool.eq_true_of_not_eq_false i.property.1
      simp [h]
  right_inv i := by by_cases h : schedule i.val = true <;> simp [h]

theorem audible_total {N : ℕ} (schedule e : Fin N → Bool) :
    Fintype.card (Audible schedule e true) + Fintype.card (Audible schedule e false) =
      deliveredCount e := by
  simpa [deliveredCount, Fintype.card_sum] using Fintype.card_congr (audiblePartition schedule e)

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
