import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Face
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

theorem unique_fixed {x : Bell} (h : x.face) (ht : x.step = x) : x = fixed := by
  have hs := square_form h.simplex
  have hp : 0 < x.success := by linarith [lower h.simplex]
  obtain ⟨ha,hb,hc,hd,hsum⟩ := h
  rw [ha,show 1/(2:ℝ) + x.b - 1/2 = x.b by ring] at hs
  have hb' : x.b < 1/2 := by linarith
  have hl : x.success < 1 := by nlinarith
  have he := congrArg Bell.d ht
  have hf := congrArg Bell.b ht
  simp only [step,ha,div_eq_iff hp.ne'] at he hf
  have he' : x.b = x.d * x.success := by linarith
  have ec : x.c = x.success^2/2 := by
    apply mul_left_cancel₀ hd.ne'
    rw [he'] at hf
    linarith
  have ed : x.d = (1-x.success)/2 := by
    apply mul_left_cancel₀ (show 1+x.success ≠ 0 by positivity)
    linarith
  have eb : x.b = x.success*(1-x.success)/2 := by rw [he',ed]; ring
  have ep : x.success = Pstar := by
    apply unique_root hp hl
    rw [eb] at hs
    linarith
  rw [ep] at ec ed eb
  cases x
  simp only [fixed,Bell.mk.injEq] at *
  exact ⟨ha,eb,ec,ed⟩

theorem face_fixed_iff (x : Bell) : x.face ∧ x.step = x ↔ x = fixed := by
  exact ⟨fun h => unique_fixed h.1 h.2,fun h => h.symm ▸ And.intro fixed_face fixed_step⟩

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.unique_fixed, ``Bell.face_fixed_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
