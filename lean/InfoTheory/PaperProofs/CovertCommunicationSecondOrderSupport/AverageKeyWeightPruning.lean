import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageRetainedPairs

/-! Key- and weight-class specialization of the average-error converse pruning. -/
open Finset
open scoped BigOperators
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

/-- For K keys and M messages, pruning good key-message pairs in classes of
size below M/(n+1)^3 loses at most the fraction (n+1)^−2. -/
theorem average_key_weight_retained {K M n : ℕ}
    (err : Fin K × Fin M → ℝ) (weight : Fin K × Fin M → Fin (n+1))
    (η ε : ℝ) (hη : η < 1) (h0 : ∀ a, 0 ≤ err a)
    (hsum : ∑ a, err a ≤ ε * ((K : ℝ)*(M : ℝ))) :
    let good := univ.filter (fun a => err a ≤ 1-η)
    let label := fun a : Fin K × Fin M => (a.1,weight a)
    let b : ℝ := (M : ℝ)/((n : ℝ)+1)^3
    let kept := good.filter (fun a => b ≤ ((good.filter (fun x => label x = label a)).card : ℝ))
    ((K : ℝ)*(M : ℝ)) * (1 - ε/(1-η) - 1/((n : ℝ)+1)^2) ≤ kept.card := by
  classical
  let label := fun a : Fin K × Fin M => (a.1,weight a)
  let b : ℝ := (M : ℝ)/((n : ℝ)+1)^3
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hs : ∑ a, err a ≤ ε * Fintype.card (Fin K × Fin M) := by
    simpa [Fintype.card_prod] using hsum
  have h := average_retained_pairs_bound err label η ε b hη hb h0 hs
  dsimp only at h ⊢
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have he : ((K : ℝ)*((n : ℝ)+1))*b = ((K : ℝ)*(M : ℝ))/((n : ℝ)+1)^2 := by
    dsimp [b]
    field_simp
    <;> ring
  rw [he] at h
  convert h using 1 <;> ring

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``average_key_weight_retained).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "average_key_weight_retained depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
