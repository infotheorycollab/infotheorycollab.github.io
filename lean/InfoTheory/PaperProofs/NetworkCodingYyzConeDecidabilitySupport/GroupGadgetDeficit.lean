import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagCapacity
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupGadgetMask
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.TighteningDistance

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace Gadget
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed

variable {n V K D : ℕ} [NeZero n] {w : Label n → ℕ} {g : Space n}

/-- A realization of the finite interface by a unit-edge network. -/
def Lifts (w : Label n → ℕ) (N : MultiSourceDAG V K) : Prop :=
  ∀ R : ℝ, 0 ≤ R → R ≤ 1 →
    (∀ᶠ t : ℕ in atTop, Nonempty (Code n w t (IC.count t R))) → IsZeroErrorAchievable N R

lemma near (g : Space n) :
    ∃ u, InAlmostEntropicCone n u ∧ ∀ A, |u A - g A| ≤ coneDist g := by
  obtain ⟨u,hu,e⟩ := (almost_cone n).closed.exists_infDist_eq_dist
    ⟨0,(almost_cone n).zero⟩ g
  refine ⟨u,hu,fun A => ?_⟩
  rw [coneDist,e,dist_comm,← Real.dist_eq]
  exact dist_le_pi_dist _ _ _

theorem deficit (N : MultiSourceDAG V K) (hn : ∃ v i, N.dem v i = true ∧ N.src i ≠ v)
    (hlift : Lifts w N) (d : Density n) (hg : ∀ l, 1 ≤ weight g l) (hD : 0 < D)
    (hw : ∀ l, (w l : ℝ) = D * weight g l) :
    1 - dagAsympCapacity N ≤ 1 - dagZeroErrorCapacity N ∧
    1 - dagZeroErrorCapacity N ≤ 3 * coneDist g / (1 + 2 * coneDist g) := by
  refine ⟨sub_le_sub_left (dagZeroErrorCapacity_le_dagAsympCapacity N hn) _,?_⟩
  have h0 : 0 ≤ coneDist g := Metric.infDist_nonneg
  have hp : 0 < 1 + 2 * coneDist g := by positivity
  have h1 := (well_posed N hn).2.2.1
  suffices hh : (1-coneDist g)/(1+2*coneDist g) ≤ dagZeroErrorCapacity N by
    rw [div_le_iff₀ hp] at hh
    rw [le_div_iff₀ hp]
    linarith
  by_contra! hk
  obtain ⟨R,hR,hR'⟩ := exists_between hk
  obtain ⟨u,hu,he⟩ := near g
  have hr := h1.trans hR.le
  have hr' : R ≤ 1 := hR'.le.trans ((div_le_iff₀ hp).mpr (by linarith))
  have ha := hlift R hr hr' (achieve d hu he h0 hg hD hw hr hR')
  have hb : BddAbove {r | IsZeroErrorAchievable N r} :=
    (bddAbove_achievable _ hn).mono (fun _ h => zeroError_implies_asymp _ h)
  exact hR.not_ge (le_csSup hb ha)

theorem ic_deficit (hw' : ∀ z, 0 < w z) (d : Density n)
    (hg : ∀ l, 1 ≤ weight g l) (hD : 0 < D) (hw : ∀ l, (w l : ℝ) = D * weight g l) :
    let N := (ic w hw').dag 1
    1 - dagAsympCapacity N ≤ 1 - dagZeroErrorCapacity N ∧
    1 - dagZeroErrorCapacity N ≤ 3 * coneDist g / (1 + 2 * coneDist g) :=
  deficit _ ((ic w hw').dag_nonlocal 1 (ic_nonempty w hw')) (w:=w)
    (fun _ => ic_achievable hw') d hg hD hw

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.deficit, ``Gadget.ic_deficit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
