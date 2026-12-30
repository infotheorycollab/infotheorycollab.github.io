import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FixedBlocks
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

open Sensing

theorem fraction_limit (k : ℕ) :
    Tendsto (fun b : ℕ => Stream.fraction b (b+k+1)) atTop (𝓝 1) := by
  have h : Tendsto (fun b : ℕ => (b:ℝ) + ((k:ℝ)+2)) atTop atTop :=
    tendsto_atTop_mono (fun b => show (b:ℝ) ≤ b+((k:ℝ)+2) by linarith) tendsto_natCast_atTop_atTop
  have g := ((tendsto_const_nhds (x:=(k:ℝ)+2)).div_atTop h).const_sub (1:ℝ)
  rw [sub_zero] at g
  apply g.congr'
  filter_upwards with b
  unfold Stream.fraction
  push_cast
  rw [show (b:ℝ)+k+1+1 = (b:ℝ)+((k:ℝ)+2) by ring]
  field_simp
  <;> ring

def raiseLoss (x : Point) (η : ℝ) : Point := (x.1,x.2.1,x.2.2.1+η,x.2.2.2+η)

theorem operating_limit (k : ℕ) (W η : ℝ) (x : Point) :
    Tendsto (fun b => operating b (b+k+1) W η x) atTop (𝓝 (raiseLoss x η)) := by
  have h := fraction_limit k
  have d (v : ℝ) : Tendsto (fun b => adjusted b (b+k+1) W v) atTop (𝓝 v) := by
    unfold adjusted
    simpa using (((h.const_sub 1).mul_const W).const_add v)
  have h' := (h.mul_const x.1).prodMk_nhds ((h.mul_const x.2.1).prodMk_nhds
    ((d (x.2.2.1+η)).prodMk_nhds (d (x.2.2.2+η))))
  simp only [one_mul] at h'
  exact h'
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.fraction_limit, ``Channel.raiseLoss, ``Channel.operating_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
