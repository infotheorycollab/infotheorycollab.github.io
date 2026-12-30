import Mathlib.Algebra.Field.ZMod
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.FullRate
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.BinaryBound

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity
namespace Binary
open Frontier

local instance : Module (ZMod 2) Alphabet := inferInstanceAs (Module (ZMod 2) (ZMod 2))

lemma width : log2 (Fintype.card Alphabet) = 1 := by
  rw [Fintype.card_fin,Nat.cast_ofNat]
  exact div_self (Real.log_pos one_lt_two).ne'

theorem full (ν : ProbDist Alphabet) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < ν.pmf 1) (hp' : ν.pmf 1 < 1/2) :
    twoObserverCapacity (km ν) a b = 1 ↔
      binaryEntropy (ν.pmf 1) ≤ a ∧ 1 + overhead (ν.pmf 1) (min 1 a) ≤ b := by
  have h := full_rate (ZMod 2) ν (by decide) ha hb
  rw [width,hull_eq] at h
  simpa only [add_comm (1:ℝ),← le_sub_iff_add_le] using
    (show twoObserverCapacity (km ν) a b = 1 ↔
      binaryEntropy (ν.pmf 1) ≤ a ∧ overhead (ν.pmf 1) (min 1 a) ≤ b-1 from
      h.trans (by
        simp only [add_comm (1:ℝ),← le_sub_iff_add_le]
        exact hull_criterion hp hp' a (b-1)))

lemma law {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ P : ProbDist Alphabet, shannonEntropy P = u := by
  let p := invBinaryEntropy u
  have hp : 0 ≤ p := (invBinaryEntropy_mem_Icc hu.1 hu.2).1
  have hp' : p ≤ 1 := by unfold p; linarith [(invBinaryEntropy_mem_Icc hu.1 hu.2).2]
  let P : ProbDist Alphabet := ⟨fun a => if a=1 then p else 1-p,
    fun i => by split <;> linarith,by rw [Fin.sum_univ_two];norm_num⟩
  have he : shannonEntropy P = u := by
    rw [entropy]
    change binaryEntropy p = u
    exact binaryEntropy_invBinaryEntropy hu.1 hu.2
  exact ⟨P,he⟩

theorem reduced (ν : ProbDist Alphabet) {u a b r : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : mglFun (ν.pmf 1) u ≤ a) (hb : r+mglFun (ν.pmf 1) u-u ≤ b) :
    IsTwoObserverAchievable (km ν) a b r := by
  obtain ⟨P,hP⟩ := law hu
  have h := Nested.nested (ZMod 2) ν P
  rw [convolve,hP] at h
  exact Nested.realize ν (by decide) h hr (by rwa [width]) ha (by linarith)

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.full, ``Binary.reduced] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
