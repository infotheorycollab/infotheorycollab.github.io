import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Propagation
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SelectorBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

variable {G p q} {F : Wire (size G p q) n t M} {S : Finset (Inputs n M)}

theorem audited (h : Reliable (dag G p q) F S) :
    Audited G S (B := Fin q → Fin (2^t)) (C := Fin p → Fin (2^t))
      (fun i => signal G p q F (some i)) (signal G p q F none) := by
  constructor
  · intro i x hx y hy he
    apply terminal h hx hy (false,i)
    rintro (_|j) hj
    · exact False.elim hj
    change j = i at hj
    subst j
    exact he
  intro i x hx y hy he hs
  apply terminal h hx hy (true,i)
  rintro (_|j) hj
  · exact he
  exact hs j hj

theorem audit_cut (h : Reliable (dag G p q) F S) :
    S.card ≤ (2^t)^(q*n) := by
  let f : Inputs n M → Fin n → Fin q → Fin (2^t) :=
    fun x i => signal G p q F (some i) x
  have hi : Set.InjOn f ↑S := fun x hx y hy he =>
    funext fun i => (audited h).privateSink i x hx y hy (congrFun he i)
  rw [← card_image_iff.mpr hi]
  apply (card_le_univ _).trans_eq
  simp [pow_mul]

theorem selector_cut (h : Reliable (dag G p q) F S) :
    (S.card:ℝ)^2 ≤ (((2:ℝ)^t)^q)^(used G).card * (M:ℝ)^(n-(used G).card) *
      ((independence G (Fin M):ℝ) * ((2:ℝ)^t)^p) := by
  simpa using (audited h).bound
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.audited, ``Pipe.audit_cut, ``Pipe.selector_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
