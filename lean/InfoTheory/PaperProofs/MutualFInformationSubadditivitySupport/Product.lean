import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Pull

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



def ProductSubadd (f : ℝ → ℝ) : Prop :=
  ∀ {X U Y Z : Type} [Fintype X] [Fintype U] [Fintype Y] [Fintype Z],
    ∀ (p : Law (X × U)) (W : Chan X Y) (V : Chan U Z),
      MI f p ((W.pull Prod.fst).prod (V.pull Prod.snd)) ≤
        MI f (p.map Prod.fst) W + MI f (p.map Prod.snd) V

theorem product_iff (f : ℝ → ℝ) : ProductSubadd f ↔ Subadd f := by
  constructor
  · intro h X Y Z _ _ _ p W V
    let diag : X → X × X := fun x => (x,x)
    have e := h (p.map diag) W V
    rw [← pull_MI f (p.map diag) W Prod.fst, ← pull_MI f (p.map diag) V Prod.snd,
      ← pull_MI f p _ diag, ← pull_MI f p _ diag, ← pull_MI f p _ diag] at e
    exact e
  · intro h X U Y Z _ _ _ _ p W V
    rw [← pull_MI, ← pull_MI]
    exact h p _ _

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]


theorem regular_MI {p : Law X} {W : Chan X Y} (h : W.Regular p) (f : ℝ → ℝ) :
    MI f p W = ↑(I f p W) := by
  rw [MI, ite_eq_left (Or.inr h)]
  congr 1
  apply Law.congr
  intro y hy
  apply Law.congr
  intro x hx
  exact extZero_pos (div_pos (h y hy x hx) hy)

theorem Binary.real {f : ℝ → ℝ} (h : Binary f) (hx : Fintype.card X ≤ 4)
    (p : Law X) (W V : Chan X Bool) (hw : W.Strict) (hv : V.Strict) :
    I f p (W.prod V) - I f p W - I f p V ≤ 0 := by
  have e := h hx p W V hw hv
  rw [regular_MI ((W.prod V).strict_regular p (W.strict_prod hw hv)),
    regular_MI (W.strict_regular p hw), regular_MI (V.strict_regular p hv),
    ← WithTop.coe_add, WithTop.coe_le_coe] at e
  linarith

open Lean in
run_cmd do
  for n in #[``ProductSubadd, ``product_iff, ``regular_MI, ``Binary.real] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
