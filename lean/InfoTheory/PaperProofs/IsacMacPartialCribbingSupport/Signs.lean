import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.UseBlocks
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Filter Topology
variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O] [Nonempty O]
  [Nonempty X] [Nonempty Y] [Nonempty D] [Nonempty E]
namespace Channel
variable (C : Channel A B X Y G H O D E)

open Packing Sensing
variable [Nonempty A] [Nonempty B] (U : Cloud X Y) {x z : Point}
  {r s η W : ℝ} {t : Tests} {b k R n m : ℕ}

open Dialogue Bridge

theorem distortion_sign (hd : ∀ i j w, 0 ≤ C.d i j w) (he : ∀ i j w, 0 ≤ C.e i j w)
    (S : Sensing A B D E m k) (hp : packed C.a C.b C.d C.e z η S) :
    0 ≤ z.2.2.1+η ∧ 0 ≤ z.2.2.2+η := by
  constructor
  · apply le_trans _ hp.1
    unfold firstLoss
    apply div_nonneg _ (by positivity)
    rw [← average_const (iidDist C.a m) (iidDist C.b m) 0]
    exact average_le _ _ fun _ _ => sum_nonneg fun _ _ => hd _ _ _
  · apply le_trans _ hp.2.1
    unfold secondLoss
    apply div_nonneg _ (by positivity)
    rw [← average_const (iidDist C.a m) (iidDist C.b m) 0]
    exact average_le _ _ fun _ _ => sum_nonneg fun _ _ => he _ _ _

theorem growing {R : ℕ} (h : 0 < R) :
    Tendsto (fun i : ℕ => (i+1)/R) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n*R)] with i hi
  exact (Nat.le_div_iff_mul_le h).mpr (by omega)
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.distortion_sign, ``Channel.growing] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
