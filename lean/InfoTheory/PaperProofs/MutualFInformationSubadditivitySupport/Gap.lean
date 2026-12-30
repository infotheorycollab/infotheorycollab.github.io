import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Test
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Product

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}

variable {W : Chan X Y} {V : Chan X Z} {U : Y → X → ℝ} {L : Z → X → ℝ}

theorem Represents.joint (hw : Represents p W q U) (hv : Represents p V r L)
    (y : Y) (z : Z) :
    ((W.prod V).out p).w (y,z) = q.w y * r.w z * cross p (U y) (L z) := by
  change p.E (fun i => W.W y i * V.W z i) = _
  rw [cross, ← p.mul]
  apply p.congr
  intro x hx
  rw [hw y x hx,hv z x hx]
  ring

theorem Represents.joint_I (hw : Represents p W q U) (hv : Represents p V r L)
    (f : ℝ → ℝ) :
    I f p (W.prod V) = q.E fun y => r.E fun z => J f p (U y) (L z) := by
  unfold I
  rw [Law.E,Fintype.sum_prod_type,Law.E]
  apply Finset.sum_congr rfl
  intro y _
  rw [Law.E,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [hw.joint hv]
  rcases (q.nn y).eq_or_lt with hq|hq
  · simp [← hq]
  rcases (r.nn z).eq_or_lt with hr|hr
  · simp [← hr]
  unfold J
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  apply p.congr
  intro i hi
  change f ((W.W y i * V.W z i) / _) = _
  rw [hw y i hi,hv z i hi, mul_mul_mul_comm (q.w y) (U y i),
    mul_div_mul_left _ _ (mul_pos hq hr).ne']

theorem Represents.gap (hw : Represents p W q U) (hv : Represents p V r L)
    (hu : Columns p q U) (hl : Columns p r L) (f : ℝ → ℝ) :
    I f p (W.prod V) - I f p W - I f p V =
      q.E fun y => r.E fun z => F f p (U y) (L z) := by
  rw [hw.joint_I hv, hw.info hu, hv.info hl]
  simp only [F, Law.sub, Law.const]

theorem Binary.columns (h : Binary f) (hx : Fintype.card X ≤ 4)
    {q r : Law Bool} {U L : Bool → X → ℝ} (hu : Columns p q U) (hl : Columns p r L)
    (hq : ∀ y, 0 < q.w y) (hr : ∀ z, 0 < r.w z) :
    (q.E fun y => r.E fun z => F f p (U y) (L z)) ≤ 0 := by
  rw [← hu.rep.gap hl.rep hu hl]
  exact h.real hx p _ _ (hu.strict hq) (hl.strict hr)

open Lean in
run_cmd do
  for n in #[``Represents.joint, ``Represents.joint_I, ``Represents.gap, ``Binary.columns] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
