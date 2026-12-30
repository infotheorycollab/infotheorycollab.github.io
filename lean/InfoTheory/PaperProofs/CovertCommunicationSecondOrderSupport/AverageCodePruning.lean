import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageKeyWeightPruning
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WeightShortfall

/-! Average-error pruning for actual finite binary channel codes. -/
open Finset InfoTheory InfoTheory.Bridge
open scoped BigOperators
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

/-- Error probability of a specific message at a specific key. -/
noncomputable def pairError {Y : Type*} [Fintype Y] [DecidableEq Y] {n M K : ℕ}
    (B : DMC Bool Y) (enc : Fin K → Fin M → Fin n → Bool)
    (dec : Fin K → (Fin n → Y) → Fin M) (a : Fin K × Fin M) : ℝ :=
  ∑ y, if dec a.1 y ≠ a.2 then (B.power n).trans (enc a.1 a.2) y else 0

/-- A binary codeword's active weight as a value among n+1 classes. -/
noncomputable def pairWeight {n M K : ℕ} (enc : Fin K → Fin M → Fin n → Bool)
    (a : Fin K × Fin M) : Fin (n+1) :=
  ⟨binaryWeight (enc a.1 a.2), Nat.lt_succ_of_le (by
    unfold binaryWeight
    simpa using (Fintype.card_subtype_le (fun i : Fin n => enc a.1 a.2 i = true)))⟩

/-- The exact manuscript pruning fraction for a real keyed code with uniform
key and message, before any Gaussian or asymptotic estimates. -/
theorem average_code_key_weight_retained {Y : Type*} [Fintype Y] [DecidableEq Y]
    {n M K : ℕ} (B : DMC Bool Y) (hM : 0 < M) (hK : 0 < K)
    (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M)
    (η ε : ℝ) (hη : η < 1)
    (herr : (∑ k, dmcAvgError B n M (enc k) (dec k)) / K ≤ ε) :
    let err := pairError B enc dec
    let weight := pairWeight enc
    let good := univ.filter (fun a => err a ≤ 1-η)
    let label := fun a : Fin K × Fin M => (a.1,weight a)
    let b : ℝ := (M : ℝ)/((n : ℝ)+1)^3
    let kept := good.filter (fun a => b ≤ ((good.filter (fun x => label x = label a)).card : ℝ))
    ((K : ℝ)*(M : ℝ)) * (1 - ε/(1-η) - 1/((n : ℝ)+1)^2) ≤ kept.card := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h0 (a : Fin K × Fin M) : 0 ≤ pairError B enc dec a := by
    apply sum_nonneg
    intro y _
    split_ifs <;> [exact (B.power n).nonneg _ _; exact le_rfl]
  have havg : (∑ k, dmcAvgError B n M (enc k) (dec k)) / K =
      (∑ a, pairError B enc dec a) / ((K : ℝ)*(M : ℝ)) := by
    simp only [dmcAvgError, if_neg hM.ne', ← mul_sum, pairError, Fintype.sum_prod_type]
    field_simp
    <;> ring
  rw [havg] at herr
  have hsum : ∑ a, pairError B enc dec a ≤ ε * ((K : ℝ)*(M : ℝ)) :=
    (div_le_iff₀ (mul_pos hK' hM')).mp herr
  exact average_key_weight_retained (pairError B enc dec) (pairWeight enc) η ε hη h0 hsum

open Lean in
run_cmd do
  for decl in #[``average_code_key_weight_retained] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
