import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Body
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
namespace Moments
abbrev Point := Fin 5 → ℝ
variable {X : Type} [Fintype X] (A B : Layer X) (q : X → ℝ)

/-- In moment coordinates the four rate cuts and two distortion bounds
are affine. The two sum cuts retain both branches of the maximum. -/
def meets (p : Point) (s : Stats) : Prop :=
  (∀ i, 0 ≤ p i) ∧
  A.H q - s (true,some true) ≤ p 0 + p 1 ∧
  B.H q - s (false,some true) ≤ p 0 + p 2 ∧
  A.H q - s (true,some true) + s (false,none) - s (false,some true) ≤ p 0 + p 1 + p 2 ∧
  B.H q - s (false,some true) + s (true,none) - s (true,some true) ≤ p 0 + p 1 + p 2 ∧
  s (true,some false) ≤ p 3 ∧ s (false,some false) ≤ p 4

def region := {p | ∃ s ∈ body A B q, meets A B q p s}

theorem region_closed : IsClosed (region A B q) := by
  let S := body A B q
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (body_compact A B)
  let F := {z : Point × S | meets A B q z.1 z.2.val}
  have e : region A B q = Prod.fst '' F := by
    ext p
    constructor
    · rintro ⟨s,hs,h⟩
      exact ⟨(p,⟨s,hs⟩),h,rfl⟩
    · rintro ⟨⟨p,s⟩,h,rfl⟩
      exact ⟨s.val,s.property,h⟩
  rw [e]
  apply isClosedMap_fst_of_compactSpace
  unfold F meets
  simp only [setOf_and,setOf_forall]
  have hc (j : Coord) : Continuous (fun b : Point × S => b.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  repeat' first | apply IsClosed.inter | apply isClosed_iInter;intro i
  all_goals apply isClosed_le
  all_goals repeat' first | apply hc | exact continuous_const | apply Continuous.sub | apply Continuous.add | fun_prop

theorem region_convex : Convex ℝ (region A B q) := by
  rintro x ⟨s,hs,hx,h₁,h₂,h₃,h₄,h₅,h₆⟩ y ⟨t,ht,hy,k₁,k₂,k₃,k₄,k₅,k₆⟩ a b ha hb he
  refine ⟨a • s + b • t,body_convex A B hs ht ha hb he,?_⟩
  unfold meets
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hA := congrArg (· * A.H q) he
  have hB := congrArg (· * B.H q) he
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),
    ?_,?_,?_,?_,add_le_add (mul_le_mul_of_nonneg_left h₅ ha) (mul_le_mul_of_nonneg_left k₅ hb),
    add_le_add (mul_le_mul_of_nonneg_left h₆ ha) (mul_le_mul_of_nonneg_left k₆ hb)⟩
  · linarith only [hA,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left k₁ hb]
  · linarith only [hB,mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_left k₂ hb]
  · linarith only [hA,mul_le_mul_of_nonneg_left h₃ ha,mul_le_mul_of_nonneg_left k₃ hb]
  · linarith only [hB,mul_le_mul_of_nonneg_left h₄ ha,mul_le_mul_of_nonneg_left k₄ hb]

theorem region_upper : IsUpperSet (region A B q) := by
  rintro x y h ⟨s,hs,hx,h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hu := add_le_add (h 0) (h 1)
  have hv := add_le_add hu (h 2)
  exact ⟨s,hs,fun i => (hx i).trans (h i),h₁.trans hu,h₂.trans (add_le_add (h 0) (h 2)),
    h₃.trans hv,h₄.trans hv,h₅.trans (h 3),h₆.trans (h 4)⟩

end Moments

open Lean in
run_cmd do
  for n in #[``Moments.region_closed, ``Moments.region_convex, ``Moments.region_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
