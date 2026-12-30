import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Raise
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Pool
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

def affordable (t : ℕ) : Set Point := {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ total x ≤ 1 ∧
  ∃ z, protocol andLoss andLoss t fair fair z ∧ x.1 ≤ z.1 ∧ x.2.1 ≤ z.2.1 ∧
    z.2.2.1 ≤ x.2.2.1 ∧ z.2.2.2 ≤ x.2.2.2}

theorem realize_budget (t : ℕ) : affordable t ⊆ C.region t := by
  rintro x ⟨hr,hs,hu,z,h,h₁,h₂,hd,he⟩
  refine ⟨_,h,independent,hr,hs,hd,he,0,0,⟨le_rfl,hr⟩,⟨le_rfl,hs⟩,?_⟩
  have hf : shannonEntropy C.a = 1 := fair_entropy
  have hg : shannonEntropy C.b = 1 := fair_entropy
  rw [hf,hg,budget.1,budget.2,cut_zero first_inj,cut_zero second_inj,
    cut_zero tag_inj,joint_bit]
  exact ⟨by linarith,by linarith,le_rfl,le_rfl,by norm_num,hu⟩

theorem affordable_convex (t : ℕ) : Convex ℝ (affordable t) := by
  rintro x ⟨hx,hy,ht,z,hz,h₁,h₂,h₃,h₄⟩ y ⟨ha,hb,hs,w,hw,g₁,g₂,g₃,g₄⟩ a b h k hk
  have p : b ∈ Icc (0:ℝ) 1 := ⟨k,by linarith⟩
  have q : protocol andLoss andLoss t fair fair (a • z + b • w) := by
    rw [show a = 1-b by linarith,← mix_two p]
    apply Protocol.pool
    intro i
    fin_cases i
    · exact hz
    exact hw
  have mono {i j k' l : ℝ} (u : i ≤ j) (v : k' ≤ l) :
      a*i+b*k' ≤ a*j+b*l :=
    add_le_add (mul_le_mul_of_nonneg_left u h) (mul_le_mul_of_nonneg_left v k)
  refine ⟨add_nonneg (mul_nonneg h hx) (mul_nonneg k ha),
    add_nonneg (mul_nonneg h hy) (mul_nonneg k hb),?_,_,q,mono h₁ g₁,mono h₂ g₂,
    mono h₃ g₃,mono h₄ g₄⟩
  have H := mono ht hs
  simp only [total,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linarith only [H,hk]
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.affordable, ``Xor.realize_budget, ``Xor.affordable_convex] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
