import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Gap

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem Columns.d_zero {U : Y → X → ℝ} (hu : Columns p q U) (ha : Column p A) :
    q.E (fun y => d p A (U y)) = 0 := by
  unfold d cross
  rw [q.sub,q.const,q.comm p (fun y x => A x * U y x)]
  simp [Law.mul, hu.mix,ha.2]

theorem Columns.T_zero {U : Y → X → ℝ} (hu : Columns p q U) (ha : Column p A)
    (f : ℝ → ℝ) : q.E (fun y => T f p A (U y)) = 0 := by
  unfold T
  rw [q.add,q.mul',hu.d_zero ha,zero_mul,add_zero,
    q.comm p (fun y x => A x * (U y x-1) * deriv f (A x))]
  simp [Law.mul',Law.mul,Law.sub,hu.mix]

theorem All.regular (h : All f) {W : Chan X Y} {V : Chan X Z}
    (hw : W.Regular p) (hv : V.Regular p) :
    I f p (W.prod V) ≤ I f p W + I f p V := by
  obtain ⟨U,hu,eu⟩ := Chan.columns hw
  obtain ⟨L,hl,el⟩ := Chan.columns hv
  have e := eu.gap el hu hl f
  let q := W.out p
  let r := V.out p
  have ht : (q.E fun y => r.E fun z => T f p (L z) (U y)) = 0 := by
    rw [q.comm r (fun y z => T f p (L z) (U y))]
    change r.E (fun z => q.E fun y => T f p (L z) (U y)) = 0
    simp_rw [show ∀ z, q.E (fun y => T f p (L z) (U y)) = 0 from
      fun z => hu.T_zero (hl.col z) f, Law.const]
  have hx : (q.E fun y => r.E fun z => F f p (U y) (L z)) ≤ 0 := by
    apply le_trans (q.mono fun y => r.mono fun z =>
      show F f p (U y) (L z) ≤ T f p (U y) (L z) + T f p (L z) (U y) -
        deriv (deriv f) 1 * d p (U y) (L z) from h p _ _ (hu.col y) (hl.col z))
    have hd : ∀ y, r.E (fun z => d p (U y) (L z)) = 0 := fun y => hl.d_zero (hu.col y)
    have he : ∀ y, r.E (fun z => T f p (U y) (L z)) = 0 :=
      fun y => hl.T_zero (hu.col y) f
    simp only [Law.sub,Law.add,Law.mul,hd,he,zero_add,mul_zero,sub_zero,ht,le_refl]
  change I f p (W.prod V) - I f p W - I f p V =
    (q.E fun y => r.E fun z => F f p (U y) (L z)) at e
  linarith

open Lean in
run_cmd do
  for n in #[``Columns.d_zero, ``Columns.T_zero, ``All.regular] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
