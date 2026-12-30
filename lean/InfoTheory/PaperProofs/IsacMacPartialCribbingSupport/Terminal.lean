import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Power
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set

def binary (p : ℝ) := binEntropy p/log 2

def loss (p q : ℝ) := p*min q (1-q)
def err (p q : ℝ) := loss p q + loss q p

theorem loss_nn {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    0 ≤ loss p q := mul_nonneg hp.1 (le_min hq.1 (sub_nonneg.mpr hq.2))

theorem err_nn {z : ℝ × ℝ} (hz : z ∈ square) : 0 ≤ err z.1 z.2 :=
  add_nonneg (loss_nn hz.1 hz.2) (loss_nn hz.2 hz.1)

theorem support {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (he : err p q = 0) : p = 0 ∨ q = 0 ∨ p = 1 ∧ q = 1 := by
  by_cases ha : p = 0
  · exact .inl ha
  by_cases hb : q = 0
  · exact .inr (.inl hb)
  have h := loss_nn hp hq
  have g := loss_nn hq hp
  unfold err at he
  have hu := (mul_eq_zero.mp (show loss p q = 0 by linarith)).resolve_left ha
  have hv := (mul_eq_zero.mp (show loss q p = 0 by linarith)).resolve_left hb
  right; right
  constructor
  · rcases min_choice p (1-p) with h|h <;> simp only [h] at hv <;> grind
  · rcases min_choice q (1-q) with h|h <;> simp only [h] at hu <;> grind

def residual (a p q : ℝ) :=
  binary p + binary q + a * (p*q/8) - (F p q + a*excess p q)

theorem residual_nonpos {a p q : ℝ} (ha : 0 ≤ a)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (he : err p q = 0) :
    residual a p q ≤ 0 := by
  have hh : 0 ≤ a * excess p q := mul_nonneg ha (pow_nonneg (le_max_right _ _) _)
  unfold residual
  rcases support hp hq he with rfl|rfl|⟨rfl,rfl⟩
  · rw [symm,axis hq.1]
    simp only [binary,binEntropy_zero,zero_div,zero_mul,mul_zero]
    linarith
  · rw [axis hp.1]
    simp only [binary,binEntropy_zero,zero_div,mul_zero]
    linarith
  · norm_num [binary,excess,upper_edge le_rfl]
    <;> linarith

theorem continuous_residual (a : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => residual a z.1 z.2) square := by
  have ha : Continuous (fun z : ℝ × ℝ => binary z.1 + binary z.2 + a*(z.1*z.2/8)) := by
    unfold binary
    fun_prop
  have hb : Continuous (fun z : ℝ × ℝ => a*excess z.1 z.2) := by
    unfold excess
    fun_prop
  exact ha.continuousOn.sub (continuous_F.add hb.continuousOn)

theorem continuous_err : Continuous (fun z : ℝ × ℝ => err z.1 z.2) := by
  unfold err loss
  fun_prop

open Lean in
run_cmd do
  for n in #[``loss_nn, ``err_nn, ``support, ``residual_nonpos, ``continuous_residual, ``continuous_err] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
