import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MailStream
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Design
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Stream
namespace Sensing

def adjusted (b R : ℕ) (H L : ℝ) := L + (1 - fraction b R)*H

theorem overhead_le {b R m n : ℕ} {H L D e ε : ℝ}
    (hn : 0 < n) (hb : b*m ≤ n) (hr : n ≤ (R+1)*m)
    (hh : 0 ≤ H) (hd : 0 ≤ D) (hl : L ≤ D) (he : e ≤ ε) (hp : 0 ≤ ε) :
    overhead b m n H e L ≤ adjusted b R H D + 2*H*ε := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hb' : (b:ℝ)*m ≤ n := by exact_mod_cast hb
  have hr' : (n:ℝ) ≤ ((R:ℝ)+1)*m := by exact_mod_cast hr
  have hq : fraction b R*n ≤ (b:ℝ)*m := by
    unfold fraction
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ (b:ℝ))]
  have h₁ := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (b:ℝ)*m)).trans
    (mul_le_mul_of_nonneg_right hb' hd)
  have h₂ := mul_le_mul_of_nonneg_right hq hh
  have h₃ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*H)) (by positivity : 0 ≤ (b:ℝ)*m)).trans
    (mul_le_mul_of_nonneg_right hb' (by positivity))
  unfold overhead adjusted
  rw [div_le_iff₀ hn']
  linarith only [h₁,h₂,h₃]

theorem lengths {n R : ℕ} (hr : 0 < R) (hn : R*R ≤ n) :
    0 < n/R ∧ R*(n/R) ≤ n ∧ n ≤ (R+1)*(n/R) := by
  have h : R ≤ n/R := (Nat.le_div_iff_mul_le hr).mpr hn
  refine ⟨hr.trans_le h,Nat.mul_div_le _ _,?_⟩
  rw [add_mul,one_mul]
  have := Nat.mod_add_div n R
  have := Nat.mod_lt n hr
  omega
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.adjusted, ``Sensing.overhead_le, ``Sensing.lengths] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
