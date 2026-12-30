import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Regroup
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.TighteningDistance
import InfoTheory.Bridge.FeketeAndCopyLemma
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset StrictLinearIipUndecidability
namespace Vamos

def zy (h : Space 4) : ℝ :=
  (-1) * h {0} +
  (-1) * h {0,1} +
  (-2) * h {2} +
  (-2) * h {3} +
  (3) * h {2,3} +
  (3) * h {2,0} +
  (3) * h {3,0} +
  (1) * h {2,1} +
  (1) * h {3,1} +
  (-4) * h {2,3,0} +
  (-1) * h {2,3,1}

lemma positive {h : Space 4} (hh : InAlmostEntropicCone 4 h) : 0 ≤ zy h := by
  have hz := Bridge.zhang_yeung_almostEntropic hh
  dsimp only at hz
  simp only [singleton_union,insert_union] at hz
  rw [show ({0,2,3} : Finset (Fin 4)) = {2,3,0} by decide] at hz
  unfold zy
  linarith only [hz]

def pairs : Fin 4 → Finset (Fin 8) := ![{4,5},{6,7},{0,1},{2,3}]

def compressed (g : Space 8) : Space 4 := fun s => g (s.biUnion pairs)

/-- Zhang–Yeung applied to the four pairs C,D,A,B, with the full
coefficient loss of 22 and no tightening step. -/
theorem separation (g : Space 8) (h : zy (compressed g) = -1) :
    1/22 ≤ coneDist g := by
  have hn : {u | InAlmostEntropicCone 8 u}.Nonempty := ⟨_,almostEntropic_zero 8⟩
  apply (Metric.le_infDist hn).mpr
  intro u hu
  have hz : 0 ≤ zy (compressed u) := positive (almost_biUnion hu pairs)
  have bound (s : Finset (Fin 4)) :
      |compressed g s - compressed u s| ≤ dist g u := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist g u _
  unfold zy at h hz
  linarith only [h,hz,
    (abs_le.mp (bound {0})).2,
    (abs_le.mp (bound {0,1})).2,
    (abs_le.mp (bound {2})).2,
    (abs_le.mp (bound {3})).2,
    (abs_le.mp (bound {2,3})).1,
    (abs_le.mp (bound {2,0})).1,
    (abs_le.mp (bound {3,0})).1,
    (abs_le.mp (bound {2,1})).1,
    (abs_le.mp (bound {3,1})).1,
    (abs_le.mp (bound {2,3,0})).2,
    (abs_le.mp (bound {2,3,1})).2]

end Vamos

open Lean in
run_cmd do
  for n in #[``Vamos.positive, ``Vamos.separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
