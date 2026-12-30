import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FairRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset
namespace Xor

abbrev Param := Icc (0:ℝ) 1

def coin (u : Param) := ProbDist.bernoulli u u.property.1 u.property.2

def lo : Param := ⟨0,le_rfl,zero_le_one⟩
def hi : Param := ⟨1,zero_le_one,le_rfl⟩

def weights {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : ProbDist (Fin 2) where
  pmf := ![1-r,r]
  nonneg i := by
    fin_cases i
    · exact sub_nonneg.mpr hr.2
    exact hr.1
  sum_one := by simp [Fin.sum_univ_two]

theorem mix_two {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (x y : Point) :
    mix (weights hr) ![x,y] = (1-r) • x + r • y := by
  simp [mix,Fin.sum_univ_two,weights]

theorem ratio {u v : Param} (h : u.val ≤ v.val) (hv : 0 < v.val) :
    u.val / v.val ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg u.property.1 hv.le,(div_le_one hv).mpr h⟩

def raiseSplit {u v : Param} (h : u.val ≤ v.val) (hv : 0 < v.val) : Split (coin u) where
  n := 2
  w := weights (ratio h hv)
  row := ![coin lo,coin v]
  mean x := by
    cases x <;> simp [coin,lo,ProbDist.bernoulli,Fin.sum_univ_two,weights]
    all_goals field_simp <;> ring

theorem raise_left {u v : Param} (h : u.val ≤ v.val) (hv : 0 < v.val)
    {a : ProbDist Bool} {x y : Point} {l : List Bool}
    (hx : Turns andLoss andLoss l (coin lo) a x)
    (hy : Turns andLoss andLoss l (coin v) a y) :
    Turns andLoss andLoss (false::l) (coin u) a
      ((1-u.val/v.val) • x + (u.val/v.val) • y) := by
  rw [← mix_two (ratio h hv)]
  apply Turns.left (raiseSplit h hv) (z := ![x,y])
  intro i
  fin_cases i
  · exact hx
  exact hy

theorem raise_right {u v : Param} (h : u.val ≤ v.val) (hv : 0 < v.val)
    {a : ProbDist Bool} {x y : Point} {l : List Bool}
    (hx : Turns andLoss andLoss l a (coin lo) x)
    (hy : Turns andLoss andLoss l a (coin v) y) :
    Turns andLoss andLoss (true::l) a (coin u)
      ((1-u.val/v.val) • x + (u.val/v.val) • y) := by
  rw [← mix_two (ratio h hv)]
  apply Turns.right (raiseSplit h hv) (z := ![x,y])
  intro i
  fin_cases i
  · exact hx
  exact hy

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.mix_two, ``Xor.ratio, ``Xor.raise_left, ``Xor.raise_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
