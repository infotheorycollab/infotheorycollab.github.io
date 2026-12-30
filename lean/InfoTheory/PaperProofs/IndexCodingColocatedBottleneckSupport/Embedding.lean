import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayCode
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Lifted
namespace Relay
variable {n : ℕ} [NeZero n]

open Chain Fragment
variable (w : Label n → ℕ)

def overhead := (count w:ℝ) - (Lifted.sources w).card

theorem compare :
    indexCodingBroadcastRate (Lifted.graph w) - Lifted.overhead w ≤
      indexCodingBroadcastRate (expanded w) - overhead w := by
  have h := le_of_tendsto_of_tendsto' (savings_limit (expanded w))
    (savings_limit (Lifted.graph w)) (fun t =>
      div_le_div_of_nonneg_right (InfoTheory.Known.Certificates.IndexCodingSingleLetter.log2_le_log2 (alpha_pos _ t)
        (Nat.cast_le.mpr (no_gain w t))) (Nat.cast_nonneg t))
  unfold overhead Lifted.overhead
  linarith

/-- The projection and the explicit network code bound the same
graph. The offset is the number of nonsource fragments. -/
theorem embedding {d : ℕ} {g : Space n} (hn : 2 ≤ n) (hd : 0 < d)
    (hp : IsPolymatroid n g) (hT : TightPreservation n) (hden : InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (hw : ∀ l, (w l:ℝ) = d * weight (g + modular n) l) :
    let β := indexCodingBroadcastRate (expanded w)
    let K := overhead w
    (d:ℝ)/(5*((n:ℝ)-1)*(2*n-1))*coneDist g ≤ β - K ∧
    β - K ≤ 3*(Lifted.sources w).card*coneDist g ∧
    K ≤ β ∧ (β = K ↔ InAlmostEntropicCone n g) := by
  obtain ⟨hl,_,hb,he⟩ := Lifted.bounds w hn hd hp hT hden hw
  have h0 := sub_nonneg.mp ((sub_nonneg.mpr hb).trans (compare w))
  have hu := (Route.upper (realize w) hden (shift_weights hp) hd hw).trans
    (mul_le_mul_of_nonneg_left (dist_clGammaStar_shift_bounds hn g hp hT).1 (by positivity))
  refine ⟨hl.trans (compare w),hu,h0,?_,?_⟩
  · intro eq
    exact he.mp (le_antisymm (sub_nonpos.mp ((compare w).trans (sub_nonpos.mpr eq.le))) hb)
  intro h
  have hz : coneDist g = 0 := Metric.infDist_zero_of_mem h
  rw [hz,mul_zero] at hu
  exact le_antisymm (sub_nonpos.mp hu) h0

theorem ratio {d : ℕ} {g : Space n} (hd : 0 < d)
    (hw : ∀ l, (w l:ℝ) = d * weight g l) :
    ((d:ℝ)/(5*((n:ℝ)-1)*(2*n-1))) / (3*(Lifted.sources w).card) =
      (15*((n:ℝ)-1)*(2*n-1)*totalRate g)⁻¹ := by
  rw [source_rate w hw,div_div]
  have he : 5*((n:ℝ)-1)*(2*n-1)*(3*(d * totalRate g)) =
      d * (15*((n:ℝ)-1)*(2*n-1)*totalRate g) := by ring
  rw [he,← div_div,div_self (by positivity : (d:ℝ) ≠ 0),one_div]

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.compare, ``Relay.embedding, ``Relay.ratio] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
