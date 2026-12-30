import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Strict
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O]
namespace Channel
variable (C : Channel A B X Y G H O D E) (U : Cloud X Y)

open Filter Topology
def interiorRates := {x : Point | ∃ (t : ℕ) (z : Point) (V : Cloud X Y),
  protocol C.d C.e t C.a C.b z ∧ C.strict V z x}

theorem strict_dense [Nonempty D] [Nonempty E] {t : ℕ} :
    C.region t ⊆ closure C.interiorRates := by
  rintro x ⟨z,hp,V,hf⟩
  let u := Classical.arbitrary D
  let v := Classical.arbitrary E
  let y := Protocol.quiet C.a C.b C.d C.e u v
  have h : Continuous (adjust x y) := by unfold adjust; fun_prop
  have ht : Tendsto (adjust x y) (𝓝[Set.Ico (0:ℝ) 1] 1) (𝓝 x) := by
    have he : adjust x y 1 = x := by simp [adjust]
    simpa only [ContinuousWithinAt,he] using h.continuousWithinAt (x:=1) (s:=Set.Ico (0:ℝ) 1)
  have hn : NeBot (𝓝[Set.Ico (0:ℝ) 1] 1) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)];simp)
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨z',hp',hs⟩ := C.scaled V hp hf hr u v
  exact ⟨t,z',V,hp',hs⟩
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.interiorRates, ``Channel.strict_dense] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
