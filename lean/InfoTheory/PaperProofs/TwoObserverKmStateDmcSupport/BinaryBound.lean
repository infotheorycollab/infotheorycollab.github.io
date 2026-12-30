import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.BinaryChannel

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity
open Known.Certificates.TwoObserverDmcCapacity
namespace Binary

theorem cost_eq (r : ℝ) : Frontier.penalty (Fintype.card Alphabet) r = penalty r := by
  have he : log2 2 = 1 := div_self (Real.log_pos one_lt_two).ne'
  unfold Frontier.penalty continuityCost penalty
  rw [Fintype.card_fin,Nat.cast_ofNat,he,Real.qaryEntropy_two]
  rw [show (1:ℝ)-1/2=1/2 by norm_num,
    show Real.log 2 * (1-r) / 2 = Real.log 2 / 2 * (1-r) by ring]
  symm
  exact binaryEntropy_eq_binEntropy_div
    (le_min (by norm_num) (Real.sqrt_nonneg _)) ((min_le_left _ _).trans (by norm_num))

theorem binary_converse (ν : ProbDist Alphabet)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < ν.pmf 1) (hp' : ν.pmf 1 < 1/2)
    (hr : IsTwoObserverAchievable (km ν) a b r ∨ r = twoObserverCapacity (km ν) a b) :
    r ≤ b ∧ binaryEntropy (ν.pmf 1) ≤ a + penalty r ∧
      overhead (ν.pmf 1) (min 1 (a + penalty r)) ≤ b - r + penalty r := by
  obtain ⟨h,hc⟩ := Frontier.quantitative ν (by decide) ha hb hr
  unfold Frontier.constraint at hc
  rw [cost_eq,hull_eq] at hc
  exact ⟨h,(hull_criterion hp hp' _ _).mp hc⟩

theorem strict_separation (ν : ProbDist Alphabet) (hp : ν.pmf 1 = 1/16) :
    twoObserverCapacity (km ν) (1/2) 1 < 1 - 1/4096 := by
  have hc := (Frontier.quantitative ν (by decide) (show (0:ℝ) ≤ 1/2 by norm_num)
    zero_le_one (.inr rfl)).2
  unfold Frontier.constraint at hc
  rw [cost_eq,hull_eq,hp] at hc
  exact rational_separation hc

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.binary_converse, ``Binary.strict_separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
