import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Generation
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RationalWeights
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ZeroError
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
open InfoTheory.Problems.NetworkCodingCapacityDecidability
variable {V K : ℕ}

/-- The scalar comparisons common to both families. The denominator b
includes the factor n−1, with the tightening loss kept separate. -/
structure Bounds (h g : Space n) (b : ℝ) (N : MultiSourceDAG V K) : Prop where
  positive : 0 < b
  exact_rate : dagZeroErrorCapacity N = dagAsympCapacity N
  ceiling : dagAsympCapacity N ≤ 1
  lower_shift : coneDist h / (((2:ℝ)*n-1)*b) ≤ coneDist g / b
  lower : coneDist g / b ≤ 1 - dagAsympCapacity N
  upper : 1 - dagZeroErrorCapacity N ≤ 3*coneDist g / (1+2*coneDist g)
  upper_shift : 3*coneDist g / (1+2*coneDist g) ≤ 3*coneDist h / (1+2*coneDist h)
  linear : 3*coneDist h / (1+2*coneDist h) ≤ 3*coneDist h

lemma sandwich {h : Space n} (hn : 2 ≤ n) (hp : IsPolymatroid n h)
    (ht : TightPreservation n) {b : ℝ} (hb : 0 < b)
    {N : MultiSourceDAG V K} (he : dagZeroErrorCapacity N = dagAsympCapacity N)
    (hl : dagAsympCapacity N ≤ 1 ∧ coneDist (h+modular n) ≤ b*(1-dagAsympCapacity N))
    (hu : 1 - dagZeroErrorCapacity N ≤
      3*coneDist (h+modular n)/(1+2*coneDist (h+modular n))) :
    Bounds h (h+modular n) b N := by
  obtain ⟨hs,hs'⟩ := dist_clGammaStar_shift_bounds hn h hp ht
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he' : 0 < (2:ℝ)*n - 1 := by linarith
  have hh : 0 ≤ coneDist h := Metric.infDist_nonneg
  have hg : 0 ≤ coneDist (h+modular n) := Metric.infDist_nonneg
  refine ⟨hb,he,hl.1,?_,(div_le_iff₀ hb).mpr (by rw [mul_comm];exact hl.2),hu,?_,?_⟩
  · rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ he').mpr
      (by rw [mul_comm];exact hs')) hb.le
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hs]
  · exact div_le_self (by positivity) (by linarith only [hh])

lemma Bounds.rate_one {h g : Space n} {b : ℝ} {N : MultiSourceDAG V K}
    (H : Bounds h g b N) (hn : 2 ≤ n) :
    dagAsympCapacity N = 1 ↔ InAlmostEntropicCone n h := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 < ((2:ℝ)*n-1)*b := mul_pos (by linarith) H.positive
  constructor
  · intro he
    have h0 := H.lower_shift.trans H.lower
    rw [he,sub_self,div_le_iff₀ hb,zero_mul] at h0
    have hz : coneDist h = 0 := le_antisymm h0 Metric.infDist_nonneg
    exact ((almost_cone n).closed.mem_iff_infDist_zero
      ⟨0,(almost_cone n).zero⟩).mpr hz
  · intro he
    have hz : coneDist h = 0 := Metric.infDist_zero_of_mem he
    have hu := H.upper.trans (H.upper_shift.trans H.linear)
    rw [hz,mul_zero,H.exact_rate] at hu
    exact le_antisymm H.ceiling (sub_nonpos.mp hu)

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.sandwich, ``Gadget.Bounds.rate_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
