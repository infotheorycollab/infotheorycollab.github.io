import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Margin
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

theorem scaled {t : ℕ} {z x : Point} (hp : protocol C.d C.e t C.a C.b z)
    (hf : C.feasible U z x) {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) (u : D) (v : E) :
    let y := Protocol.quiet C.a C.b C.d C.e u v
    ∃ z', protocol C.d C.e t C.a C.b z' ∧ C.strict U z' (adjust x y r) := by
  intro y
  obtain ⟨hx,hx',hd,he,p,q,hp',hq,hb,hc,h1,h2,h3,h4⟩ := hf
  obtain ⟨ha,ha'⟩ := protocol_budget hp
  refine ⟨_,Protocol.skip hp ⟨hr.1,hr.2.le⟩ u v,mul_nonneg hr.1 hx,mul_nonneg hr.1 hx',
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hr.1),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left he hr.1),r*p,r*q,
    ⟨mul_nonneg hr.1 hp'.1,mul_le_mul_of_nonneg_left hp'.2 hr.1⟩,
    ⟨mul_nonneg hr.1 hq.1,mul_le_mul_of_nonneg_left hq.2 hr.1⟩,
    room_budget hr hp'.2 ha hb,room_budget hr hq.2 ha' hc,
    room hr hp'.1 h1,room hr hq.1 h2,?_,?_⟩
  · rw [← mul_add]
    exact room hr (add_nonneg hp'.1 hq.1) h3
  · change inside (r*x.1+r*x.2.1) _
    rw [← mul_add]
    exact room hr (add_nonneg hx hx') h4
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.scaled] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
