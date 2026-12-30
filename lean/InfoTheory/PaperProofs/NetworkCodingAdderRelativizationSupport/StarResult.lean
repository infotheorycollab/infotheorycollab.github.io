import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Achieve
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Sources
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.StarCode
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.FrameBound
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Characterization
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

open Filter

theorem star_cut {P : Policy star} {r δ : ℝ} (hd : 0 < δ)
    (h : WithLoss P r (fun _ => 1-δ)) : r ≤ 1/2 := by
  apply six.strong_converse (C := units 6) hd (fun _ => rfl)
  filter_upwards [h.2] with t ht
  obtain ⟨a,_,ha⟩ := ht
  exact ⟨a,(six_separate a).2,ha⟩

theorem star_half {P : Policy star} {r : ℝ} (h : Vanishing P r) : r ≤ 1/2 :=
  star_cut (δ := 1/2) (by norm_num) (h _ (by norm_num))

theorem star_route {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) :
    Exact (N := star) Free r := by
  refine ⟨hr,Eventually.of_forall fun t => ?_⟩
  obtain ⟨a,ha⟩ := (implements_six _ t).route (square_fits t hr hu)
  exact ⟨a,trivial,ha⟩

theorem star_free {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    capacity (Exact (N := star) Free) = ENNReal.ofReal (1/2) ∧
    capacity (Vanishing (N := star) Free) = ENNReal.ofReal (1/2) ∧
    capacity (fun r => WithLoss (N := star) Free r (fun _ => 1-δ)) = ENNReal.ofReal (1/2) := by
  refine ⟨le_antisymm (capacity_upper fun _ h => star_half h.vanishes)
    (capacity_lower fun _ h k => star_route h k.le),
    le_antisymm (capacity_upper fun _ h => star_half h)
    (capacity_lower fun _ h k => (star_route h k.le).vanishes),
    le_antisymm (capacity_upper fun _ h => star_cut hd h)
    (capacity_lower fun _ h k => (star_route h k.le).vanishes _ (sub_pos.mpr hu))⟩

theorem star_vanishing : capacity (Vanishing StarAdder) = ENNReal.ofReal (1/2) :=
  le_antisymm (capacity_upper fun _ h => star_half h)
    (capacity_lower fun _ h k => six.vanishes h k (fun t => implements_six _ t))

theorem star_zero (external : AKKN) :
    capacity (Exact StarAdder) ≤ ENNReal.ofReal threshold := by
  apply capacity_upper
  intro r h
  apply floor_rate_bound
  filter_upwards [h.2,eventually_gt_atTop 0] with t ht hn
  obtain ⟨a,ha,hd⟩ := ht
  exact six.zero_bound external ha (six_separate a) hn (msg_pos _ _) hd

open Lean in
run_cmd do
  for n in #[``star_cut, ``star_half, ``star_route, ``star_free, ``star_vanishing, ``star_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
