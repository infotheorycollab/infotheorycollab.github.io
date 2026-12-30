import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Quarter
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


theorem fraction_error {q L m J a b F x y D N : ℝ}
    (hq : 0 < q) (hk : q ≤ 1/4) (hl : 2*log 2 ≤ L) (hm : 0 ≤ m)
    (hj : J ∈ Set.Icc 0 (log 2)) (ha : a ∈ Set.Icc 0 m) (hb : b ∈ Set.Icc 0 m)
    (hx : x ∈ Set.Icc 0 (3*q^2*L)) (hy : y ∈ Set.Icc 0 (3*q^2*L))
    (hf : q*L/10 ≤ F)
    (hr : q*(L+1-2*log 2) - 4*q^2*L ≤ F ∧ F ≤ q*(L+1-2*log 2))
    (hd : D = q*(1-q)*m + q^2*a + 2*q*(1-q)*J + F + x)
    (hn : N = 2*q*(1-q)*J + q^2*(a-b) + x - y) :
    0 < D ∧ |N/D - 2*J/(L+m+1-2*log 2+2*J)| ≤ 108*q := by
  let B := L+m+1-2*log 2+2*J
  let z := 2*J/B
  have hL : 0 < L := by linarith [log_two_gt_d9]
  have hB : 0 < B := by unfold B; linarith [hj.1]
  have hJ := hj.1
  have hz : 0 ≤ z := div_nonneg (by positivity) hB.le
  have hz' : z ≤ 1 := (div_le_one hB).mpr (by unfold B; linarith)
  have h₁ : q*(L+m)/10 ≤ D := by
    have ht : 0 ≤ q*(1-q)*J := mul_nonneg (mul_nonneg hq.le (by linarith)) hJ
    linarith only [hd,hf,hx.1,ht,mul_nonneg (sq_nonneg q) ha.1,
      mul_le_mul_of_nonneg_right hk (mul_nonneg hq.le hm),mul_nonneg hq.le hm]
  have hD := lt_of_lt_of_le (by positivity : 0 < q*(L+m)/10) h₁
  have h₂ : 0 ≤ q^2*J := mul_nonneg (sq_nonneg _) hJ
  have h₃ := mul_le_mul_of_nonneg_left (show 2*J ≤ L by linarith [hj.2]) (sq_nonneg q)
  have ha₀ := mul_nonneg (sq_nonneg q) ha.1
  have hb₀ := mul_nonneg (sq_nonneg q) hb.1
  have ha' := mul_le_mul_of_nonneg_left ha.2 (sq_nonneg q)
  have hb' := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg q)
  have h₄ : D - q*B ≤ 3*q^2*L := by
    unfold B
    linarith only [hd,h₂,ha',hr.2,hx.2]
  have h₅ : q*B-D ≤ q^2*(m+5*L) := by
    unfold B
    linarith only [hd,h₃,ha₀,hr.1,hx.1]
  have h₆ := (mul_le_mul_of_nonneg_left h₄ hz).trans
    (mul_le_of_le_one_left (by positivity) hz')
  have h₇ := (mul_le_mul_of_nonneg_left h₅ hz).trans
    (mul_le_of_le_one_left (by positivity) hz')
  have he : z*(q*B) = q*(2*J) := by unfold z; field_simp
  have h₈ := mul_le_mul_of_nonneg_left h₁ hq.le
  refine ⟨hD,?_⟩
  change |N/D-z| ≤ _
  rw [div_sub' hD.ne',abs_div,abs_of_pos hD,div_le_iff₀ hD,abs_le]
  constructor <;> linarith only [h₆,h₇,he,h₈,hn,ha₀,hb₀,ha',hb',h₂,h₃,hx.1,hx.2,hy.1,hy.2,
    mul_nonneg (sq_nonneg q) hm,mul_nonneg (sq_nonneg q) hL.le]

open Lean in
run_cmd do
  for n in #[``fraction_error] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
