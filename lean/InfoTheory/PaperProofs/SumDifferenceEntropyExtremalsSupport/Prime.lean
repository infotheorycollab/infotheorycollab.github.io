import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Archimedean
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


theorem find_prime (x : ℝ) (hx : 1 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ 2*x := by
  have h₁ : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (by omega)
  refine ⟨p,hp,?_,?_⟩
  · exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (Nat.succ_le_of_lt hl))
  exact (show (p:ℝ) ≤ 2*⌊x⌋₊ by exact_mod_cast hu).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))

theorem size_window {m x : ℝ} (hm : 16 ≤ m) (h : (x-m)^2 ≤ 4*m) :
    m/2 ≤ x ∧ x ≤ 2*m := by
  have he : 4*m ≤ (m/2)^2 := by nlinarith
  have hu : |x-m| ≤ m/2 := le_of_sq_le_sq (by rw [sq_abs]; exact h.trans he) (by linarith)
  constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]

open Lean in
run_cmd do
  for n in #[``find_prime, ``size_window] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
