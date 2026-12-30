import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Reverse
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Padding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
namespace Xor

def kernel (x y : ℝ) := binary x / (4*x^2*y) + binary y / (4*y^2*x)
def contribution (x y : ℝ) := (y-x)*kernel x y

def residualAt (u : Param) (t : ℕ) (f : ℝ) :=
  ∃ (l : List Bool) (r s : ℝ), l.length = t ∧
    Turns andLoss andLoss l (coin u) (coin u) (r,s,0,0) ∧ r+s = 4*u.val^2*f

theorem base : residualAt hi 0 0 :=
  ⟨[],0,0,rfl,finish,by ring⟩

theorem advance {u v : Param} {t : ℕ} {f : ℝ} (hu : 0 < u.val)
    (h : u.val ≤ v.val) (k : residualAt v t f) :
    residualAt u (t+2) (contribution u v + f) := by
  obtain ⟨l,r,s,hl,hk,he⟩ := k
  have hv := hu.trans_le h
  have h₁ : Turns andLoss andLoss l (coin v) (coin lo) (binary v,0,0,0) := by
    have hf := flip (stop (l.map Bool.not) v)
    simpa [swap,List.map_map,Function.comp_def] using hf
  have h₂ := raise_right h hv h₁ hk
  have h₃ := raise_left h hv (stop (true::l) u) h₂
  let w := u.val/v.val
  refine ⟨false::true::l,w*((1-w)*binary v+w*r),(1-w)*binary u+w*(w*s),by simp [hl],?_,?_⟩
  · simpa [w,Prod.smul_mk,Prod.mk_add_mk] using h₃
  calc
    _ = (1-w)*binary u + w*(1-w)*binary v + w^2*(r+s) := by ring
    _ = _ := by rw [he]; unfold w contribution kernel; field_simp

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.base, ``Xor.advance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
