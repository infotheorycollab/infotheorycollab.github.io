import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityPenalty
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


lemma min_change {a b c d r : ℝ} (h : |a-b| ≤ r) (g : |c-d| ≤ r) :
    |min a c - min b d| ≤ r := by
  rw [abs_le] at *
  rcases le_total a c with h₁|h₁ <;> rcases le_total b d with h₂|h₂ <;>
    simp only [min_eq_left,min_eq_right,h₁,h₂] <;> constructor <;> linarith

lemma sup_change {T : Type*} [Nonempty T] {f g : T → ℝ} {r : ℝ}
    (hf : ∀ x, f x ≤ sSup (Set.range f)) (hg : ∀ x, g x ≤ sSup (Set.range g))
    (h : ∀ x, |f x - g x| ≤ r) :
    |sSup (Set.range f) - sSup (Set.range g)| ≤ r := by
  rw [abs_le]
  constructor
  · have ha : sSup (Set.range g) ≤ sSup (Set.range f)+r := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x,rfl⟩
      linarith [(abs_le.mp (h x)).1,hf x]
    linarith
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    linarith [(abs_le.mp (h x)).2,hg x]

variable [Nonempty Y] [Nonempty Z] [Nonempty B]
variable {W W' : DMC X Y} {E E' : DMC X Z} {V V' : DMC X B} {δ η ξ : ℝ}

theorem first_gap (h : Close W W' δ) (he : Close E E' η) (p : Aux X) :
    |(info₁ W p-info₁ E p)-(info₁ W' p-info₁ E' p)| ≤
      modulus (Fintype.card Y) δ + modulus (Fintype.card Z) η := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add
    (aux_close h p fun t => (t.2.1,t.2.2.1)) (aux_close he p fun t => (t.2.1,t.2.2.1)))

theorem second_gap (h : Close V V' ξ) (he : Close E E' η) (p : Aux X) :
    |(info₂ V p-info₂ E p)-(info₂ V' p-info₂ E' p)| ≤
      modulus (Fintype.card B) ξ + modulus (Fintype.card Z) η := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add
    (aux_close h p fun t => (t.2.1,t.2.2.2.1)) (aux_close he p fun t => (t.2.1,t.2.2.2.1)))

theorem YAG_continuity [Nonempty X] (h : Close W W' δ) (g : Close V V' ξ) (he : Close E E' η) :
    |YAG W V E - YAG W' V' E'| ≤
      2*max (modulus (Fintype.card Y) δ) (modulus (Fintype.card B) ξ) +
      2*modulus (Fintype.card Z) η := by
  haveI : Nonempty (Aux X) := ⟨{ Q := Unit, U := Unit, A := Unit, B := Unit, law := ProbDist.uniform }⟩
  refine sup_change (score_le_YAG W V E) (score_le_YAG W' V' E') ?_
  intro p
  have h₁ := abs_le.mp (first_gap h he p)
  have h₂ := abs_le.mp (second_gap g he p)
  have h₃ := abs_le.mp (penalty_close he p)
  have h₄ := le_max_left (modulus (Fintype.card Y) δ) (modulus (Fintype.card B) ξ)
  have h₅ := le_max_right (modulus (Fintype.card Y) δ) (modulus (Fintype.card B) ξ)
  have hx := Classical.choice (inferInstance : Nonempty X)
  have hy := modulus_nonneg ((tvDistance_nonneg _ _).trans (h hx)) (Fintype.card Y)
  unfold YAGScore CEGScore
  apply min_change
  · apply min_change <;> rw [abs_le] <;> constructor <;> linarith
  · rw [abs_le];constructor <;> linarith

open Lean in
run_cmd do
  for n in #[``min_change, ``sup_change, ``first_gap, ``second_gap, ``YAG_continuity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
