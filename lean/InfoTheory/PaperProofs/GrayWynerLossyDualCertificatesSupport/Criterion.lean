import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ScaledDual
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Bridge
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

variable [Nonempty X] {D F : ℝ} (hi : interiorPair p W V d e D F)
    (hd : ∀ x y, 0 ≤ d x y) (he : ∀ x y, 0 ≤ e x y)
include hi hd he

theorem criterion (n : ℕ) (hn : 0 < n) :
    let H := sInf (innerRates p W V d e D F)
    let L := sInf (Block.feasible n p W V d e D F)
    L ≤ n*H ∧ (L = n*H ↔
      ∃ a b w, 0 ≤ a ∧ 0 ≤ b ∧ w ∈ Icc (0:ℝ) 1 ∧ single p W V d e D F a b w = H ∧
        many p W V d e D F n a b w = n*single p W V d e D F a b w) := by
  intro H L
  obtain ⟨a,b,w,ha,hb,hw,ht⟩ := block_optimum p W V d e hi hd he n hn
  have h₁ : L ≤ n*single p W V d e D F a b w :=
    ht.ge.trans (sublinear p W V d e D F n a b w)
  have h₂ : single p W V d e D F a b w ≤ H := single_bound p W V d e hi hd he ha hb hw
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n))
  refine ⟨h₃,?_,?_⟩
  · intro h
    have h₄ := le_antisymm h₂ ((mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp
      (h.ge.trans h₁))
    exact ⟨a,b,w,ha,hb,hw,h₄,ht.trans (h.trans (by rw [h₄]))⟩
  · rintro ⟨c,f,z,hc,hf,hz,hu,hv⟩
    have hk := block_bound p W V d e hi hd he n hc hf hz
    rw [hv,hu] at hk
    exact le_antisymm h₃ hk

theorem equality (ach : superLetters p W V d e) :
    let H := sInf (innerRates p W V d e D F)
    (sInf (rates p W V d e D F) = H ↔
      ∀ n : ℕ, 0 < n → sInf (Block.feasible n p W V d e D F) = n*H) ∧
    ((∀ n : ℕ, 0 < n → sInf (Block.feasible n p W V d e D F) = n*H) ↔
      ∀ n : ℕ, 0 < n → ∃ a b w, 0 ≤ a ∧ 0 ≤ b ∧ w ∈ Icc (0:ℝ) 1 ∧
        single p W V d e D F a b w = H ∧
        many p W V d e D F n a b w = n*single p W V d e D F a b w) := by
  intro H
  have h := criterion p W V d e hi hd he
  refine ⟨⟨?_,?_⟩,forall_congr' fun n => forall_congr' fun hn => (h n hn).2⟩
  · intro ht n hn
    have hl : sInf (rates p W V d e D F) ≤ perSymbol p W V d e D F n :=
      csInf_le ⟨0,fun _ hx => hx.1⟩ (block_achievable p W V d e hi ach n hn)
    rw [ht,perSymbol,le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm] at hl
    exact le_antisymm (h n hn).1 hl
  · intro ht
    apply tendsto_nhds_unique (regularization p W V d e hi ach).1
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [perSymbol,ht n hn,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne']

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.criterion, ``Operational.equality] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
