import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Book
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Allocate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open scoped Classical
namespace Stream

def fraction (b R : ℕ) := (b:ℝ) / ((R:ℝ)+1)

theorem mail {b R m n : ℕ} {v r : ℝ} (hr : r ∈ Set.Icc 0 v)
    (hn : n ≤ (R+1)*m) :
    Nonempty (Stream (Mail (fraction b R*v) n) (Mail (v-r) m) (Mail r m) b) := by
  apply exists_of_card (Classical.arbitrary _) (Classical.arbitrary _)
  simp only [Mail,Fintype.card_fin]
  unfold count
  apply Nat.ceil_le.mpr
  push_cast
  have h : (n:ℝ) ≤ ((R:ℝ)+1)*m := by exact_mod_cast hn
  have hv := hr.1.trans hr.2
  apply le_trans _ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (Nat.le_ceil ((2:ℝ)^((m:ℝ)*(v-r)))) (Nat.le_ceil ((2:ℝ)^((m:ℝ)*r)))
      (by positivity) (by positivity)) b)
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold fraction
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (b:ℝ)/(R+1)*v)).trans_eq ?_
  field_simp
  <;> ring
end Stream
open Lean in
run_cmd do
  for n in #[``Stream.fraction, ``Stream.mail] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
