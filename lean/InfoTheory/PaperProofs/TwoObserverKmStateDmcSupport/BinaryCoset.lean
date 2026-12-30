import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.BinaryFull
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.ExactRegions
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Mixture

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity
namespace Binary
open Nested

local instance binaryCosetModule : Module (ZMod 2) Alphabet := inferInstanceAs (Module (ZMod 2) (ZMod 2))

theorem coset_corner (ν : ProbDist Alphabet) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Region ν u 1 (1+u-mglFun (ν.pmf 1) u) := by
  obtain ⟨P,hP⟩ := law hu
  have h := side_information (ZMod 2) ν P
  rwa [width,convolve,hP] at h

theorem coset_code (ν : ProbDist Alphabet) {u r : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hr' : r < 1+u-mglFun (ν.pmf 1) u) :
    IsTwoObserverAchievable (km ν) u 1 r :=
  (coset_corner ν hu).below le_rfl le_rfl hr hr'

theorem strict_gain (ν : ProbDist Alphabet) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hp : 0 < ν.pmf 1) (hp' : ν.pmf 1 < 1/2) :
    1+u-mglFun (ν.pmf 1) u < twoObserverCapacity (km ν) u 1 := by
  obtain ⟨P,hP⟩ := law (Ioo_subset_Icc_self hu)
  have h := (nested (ZMod 2) ν P).full
  rw [width,convolve,hP] at h
  have g := decode_forward (ZMod 2) ν
  dsimp only at g
  rw [width,entropy] at g
  obtain ⟨α,hα,ha,hb,hr⟩ := dominate hp hp' hu
  have hh := g.mix h hα.1.le hα.2.le
  rw [mul_zero,zero_add,mul_one] at hh
  exact hr.trans_le (hh.lower ha (by linarith))
end Binary

open Lean in
run_cmd do
  for n in #[``Binary.coset_corner, ``Binary.coset_code, ``Binary.strict_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
