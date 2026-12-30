import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Raise
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset
namespace Xor

def swap (x : Point) : Point := (x.2.1,x.1,x.2.2.2,x.2.2.1)

theorem swap_mix {n : ℕ} (w : ProbDist (Fin n)) (z : Fin n → Point) :
    swap (mix w z) = mix w (fun i => swap (z i)) := by
  ext <;> simp [mix,swap,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd]

theorem flip {a b : ProbDist Bool} {u : List Bool} {z : Point}
    (h : Turns andLoss andLoss u a b z) :
    Turns andLoss andLoss (u.map Bool.not) b a (swap z) := by
  induction h with
  | leaf a b g h => exact Turns.leaf b a h g
  | left s _ ih =>
    rw [swap_mix]
    exact Turns.right s ih
  | right s _ ih =>
    rw [swap_mix]
    exact Turns.left s ih

theorem symmetrize {u : List Bool} {r s : ℝ}
    (h : Turns andLoss andLoss u fair fair (r,s,0,0)) :
    protocol andLoss andLoss u.length fair fair ((r+s)/2,(r+s)/2,0,0) := by
  have hw : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  refine ⟨2,weights hw,![(r,s,0,0),(s,r,0,0)],?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨u,rfl,h⟩
    exact ⟨u.map Bool.not, by simp,flip h⟩
  rw [mix_two]
  ext <;> simp <;> ring

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.swap_mix, ``Xor.flip, ``Xor.symmetrize] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
