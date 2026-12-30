import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.IndexSignals
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ProjectDag
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Capacity
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagCapacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

open IC
variable {w : Label n → ℕ} {hw : ∀ l, 0 < w l}
  {r : ℝ} {x : Space (countLabels n + 1)}

variable {D : ℕ} {g : Space n}

open InfoTheory.Problems.NetworkCodingCapacityDecidability

theorem direct_bound (hn : 2 ≤ n) (hg : IsPolymatroid n g)
    (hD : 0 < D) (hd : ∀ l, (w l:ℝ) = D*weight g l)
    (hy : Dag.YYZ ((ic w hw).dag 1)) :
    let N := (ic w hw).dag 1
    dagAsympCapacity N ≤ 1 ∧ coneDist g ≤
      2*((n:ℝ)-1)*(g univ+total g)*(1-dagAsympCapacity N) := by
  let I := ic w hw
  have hne := ic_nonempty w hw
  obtain ⟨p,hp,he,_⟩ := Dag.operational_maximum (I.dag_nonlocal 1 hne) hy
  obtain ⟨u,hu,hu'⟩ := I.project_exact 1 hne (ic_fresh w hw)
    ((Dag.system (I.dag 1)).yyz_subset_outer hp.1) hp.2.1
  have hb : 0 ≤ total g := by
    have ha : (0:ℝ) ≤ bandwidth w := by positivity
    rw [bandwidth_eq hd] at ha
    exact nonneg_of_mul_nonneg_right ha (by exact_mod_cast hD)
  have h1 := rate_le_one hu
  have hx := Signals.index_distance hn hg (direct_readable hu hu' hD hd) h1 hb
    (fun _ _ h => direct_pair hu hD hd h) (fun _ => rfl)
  dsimp only
  rw [← he]
  exact ⟨h1,hx⟩

theorem direct_outer_le_one (w : Label n → ℕ) (hw : ∀ l, 0 < w l) :
    (ic w hw).outer ≤ 1 := by
  let I := ic w hw
  refine csSup_le ⟨_,I.zero_to_outer I.zero_mem⟩ ?_
  rintro r ⟨_,x,hx⟩
  exact rate_le_one hx

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.direct_bound, ``Gadget.direct_outer_le_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
