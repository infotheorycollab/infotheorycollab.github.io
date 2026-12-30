import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Trim
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Budget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {P Q k M : ℕ} {ε : ℝ}

theorem unequal_product [NeZero Q] (S : Finset (Fin P × Fin Q))
    (he : 0 ≤ ε) (hb : (Sᶜ.card : ℝ) ≤ ε*P*Q) :
    ∃ A : Finset (Fin P), ∃ B : Finset (Fin Q), (P+1)/2 ≤ A.card ∧
      B.card = (if ε = 0 then Q else min Q ⌊(2*ε)⁻¹⌋₊) ∧ A ×ˢ B ⊆ S := by
  have hu := count_budget (E := Sᶜ.card) (C := Q*P) (by
    rw [Nat.cast_mul,mul_comm (Q:ℝ),← mul_assoc]; exact hb)
    (retain_budget (k := 1) one_ne_zero he Q)
  rw [pow_one] at hu
  simpa [retain] using unequal S (retain_le Q 1 ε) hu

theorem symmetric_product [NeZero M] (S : Finset (Fin (k+1) → Fin M))
    (hk : 0 < k) (he : 0 ≤ ε) (hb : (Sᶜ.card : ℝ) ≤ ε*(M:ℝ)^(k+1)) :
    ∃ T : Fin (k+1) → Finset (Fin M), (∀ i, (T i).card = min (retain M k ε) ((M+1)/2)) ∧
      ∀ x : Fin (k+1) → Fin M, (∀ i, x i ∈ T i) → x ∈ S := by
  apply symmetric_box S (retain_le M k ε) _ (min_le_left _ _) (min_le_right _ _)
  rw [← pow_succ]
  exact count_budget (by rw [Nat.cast_pow]; exact hb) (retain_budget hk.ne' he M)

open Lean in
run_cmd do
  for n in #[``unequal_product, ``symmetric_product] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
