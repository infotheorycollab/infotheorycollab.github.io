import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedCode
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedLayout
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ShiftWeights
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget
namespace Lifted
variable {n : ℕ} [NeZero n]

open Fragment Chain
variable (w : Label n → ℕ)


def totalRate (g : Space n) := ∑ A : Part n, ((steps A:ℝ)+1)*g A.val
def overhead := (nodes w:ℝ)-(sources w).card

theorem source_rate {g : Space n} {d : ℕ} (hw : ∀ l, (w l:ℝ) = d * weight g l) :
    ((sources w).card:ℝ) = d * totalRate g := by
  rw [sourceSize,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,totalRate,mul_sum]
  apply sum_congr rfl
  intro A _
  rw [Nat.cast_mul,hw]
  change (d:ℝ)*g A.val + steps A * ((d:ℝ)*g A.val) = _
  ring

theorem bounds {d : ℕ} {g : Space n} (hn : 2 ≤ n) (hd : 0 < d)
    (hp : IsPolymatroid n g) (hT : TightPreservation n) (hden : InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (hw : ∀ l, (w l:ℝ) = d * weight (g + modular n) l) :
    let β := indexCodingBroadcastRate (graph w)
    let K := overhead w
    (d:ℝ)/(5*((n:ℝ)-1)*(2*n-1))*coneDist g ≤ β - K ∧
    β - K ≤ 3*(sources w).card*coneDist g ∧
    K ≤ β ∧ (β = K ↔ InAlmostEntropicCone n g) := by
  have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h2 : (0:ℝ) < 2*n-1 := by linarith
  have h3 : 0 < (n:ℝ)-1 := sub_pos.mpr h1
  have hc : 0 < (d:ℝ)/(5*((n:ℝ)-1)*(2*n-1)) := by positivity
  have hl := converse w hn hd hp hT hw
  have hu := (Route.upper (lift w) hden (shift_weights hp) hd hw).trans
    (mul_le_mul_of_nonneg_left (dist_clGammaStar_shift_bounds hn g hp hT).1 (by positivity))
  have h0 := sub_nonneg.mp ((mul_nonneg hc.le (show 0 ≤ coneDist g from
    Metric.infDist_nonneg)).trans hl)
  refine ⟨hl,hu,h0,?_,?_⟩
  · intro he
    have hz : coneDist g = 0 := by
      refine le_antisymm ?_ Metric.infDist_nonneg
      apply le_of_mul_le_mul_left _ hc
      rw [mul_zero]
      exact hl.trans (sub_nonpos.mpr he.le)
    exact ((almost_cone n).closed.mem_iff_infDist_zero ⟨0,(almost_cone n).zero⟩).mpr hz
  intro he
  have hz : coneDist g = 0 := Metric.infDist_zero_of_mem he
  rw [hz,mul_zero] at hu
  exact le_antisymm (sub_nonpos.mp hu) h0

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.totalRate, ``Lifted.source_rate, ``Lifted.bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
