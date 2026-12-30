import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SandwichMath
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.CutBits
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.PipeLower
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability

abbrev bounds (C : ℝ) := RangeBound (indexCodingBroadcastRate G) n (used G).card p q C

theorem sandwich (hn : 0 < n) (hq : 0 < q) :
    bounds G p q (dagZeroErrorCapacity (dag G p q)) ∧
    dagZeroErrorCapacity (dag G p q) ≤ dagAsympCapacity (dag G p q) ∧
    bounds G p q (dagAsympCapacity (dag G p q)) := by
  have hh := nonlocal_demand G p q hn
  have hle := dagZeroErrorCapacity_le_dagAsympCapacity _ hh
  have hb := lt_of_lt_of_le zero_lt_one (one_le_beta G hn)
  have hu : dagAsympCapacity (dag G p q) ≤ min (q:ℝ)
      ((p + (↑(used G).card:ℝ)*q) / (indexCodingBroadcastRate G + (used G).card)) := by
    apply csSup_le ⟨0,InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed.zero_achievable _⟩
    intro R h
    refine le_min (capacity_private G p q hn h) ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [mul_comm]
    exact capacity_bits G p q h
  have hl := lower G p q hn
  have hm : ((used G).card:ℝ) ≤ n :=
    Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _))
  exact ⟨⟨hb,beta_le_n G,by positivity,hm,by positivity,hl,hle.trans hu⟩,hle,
    ⟨hb,beta_le_n G,by positivity,hm,by positivity,hl.trans hle,hu⟩⟩

theorem edgeless (hn : 0 < n) (hq : 0 < q) (hm : (used G).card = 0) :
    dagZeroErrorCapacity (dag G p q) = min (q:ℝ) (p/n : ℝ) ∧
    dagAsympCapacity (dag G p q) = min (q:ℝ) (p/n : ℝ) := by
  have he : ∀ i j, ¬ G.sideInfo i j := by
    intro i j hij
    have hj : j ∈ used G := mem_filter.mpr ⟨mem_univ _,i,hij⟩
    rw [card_eq_zero.mp hm] at hj
    exact notMem_empty _ hj
  obtain ⟨a,_,b⟩ := sandwich G p q hn hq
  have hx : ((used G).card:ℝ) = 0 := by simp [hm]
  simpa only [beta_edgeless G he] using And.intro (RangeBound.empty a hx)
    (RangeBound.empty b hx)
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.bounds, ``Pipe.sandwich, ``Pipe.edgeless] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
