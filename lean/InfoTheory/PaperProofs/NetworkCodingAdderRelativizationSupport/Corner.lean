import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Root
import Mathlib.Data.Fintype.BigOperators
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type} {u v : ℝ}

variable {M : ℕ}

theorem square_power (ht : 0 < t) (hm : 0 < M) :
    (2:ℝ)^((2*rate t M)*t) = (M:ℝ)^2 := by
  rw [show 2*rate t M*(t:ℝ) = (rate t M*t)*((2:ℕ):ℝ) by push_cast; ring,
    Real.rpow_mul_natCast (by norm_num),rate_power ht hm]

theorem half_rate (ht : 0 < t) (hm : 0 < M) (h : M^2 ≤ 2^t) :
    rate t M ≤ 1/2 := by
  have hu : (2:ℝ)^((2*rate t M)*t) ≤ 2^((1:ℝ)*t) := by
    rw [square_power ht hm,one_mul,Real.rpow_natCast]
    exact_mod_cast h
  linarith [power_order ht hu]

theorem corner (external : AKKN) (ht : 0 < t) (hm : 0 < M)
    {f : Fin M × Fin M → Bits t} {g : Fin M → Bits t}
    (h : Resolves f g univ) : rate t M ≤ threshold := by
  let j : Fin M := ⟨0,hm⟩
  have hf : Function.Injective f := by
    intro x y he
    exact congrArg Prod.fst (h (x,j) (mem_univ _) (y,j) (mem_univ _)
      (congrArg (fun z => addWord z (g j)) he))
  have hc := Fintype.card_le_of_injective f hf
  have hh := half_rate ht hm (by simpa [Bits,pow_two,Fintype.card_fun] using hc)
  apply root_bound hh
  apply rectangle_bound external ht h (A := univ) (B := univ) (subset_univ _) (by linarith)
  · rw [square_power ht hm]
    simp [pow_two]
  rw [rate_power ht hm]
  simp

open Lean in
run_cmd do
  for n in #[``square_power, ``half_rate, ``corner] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
