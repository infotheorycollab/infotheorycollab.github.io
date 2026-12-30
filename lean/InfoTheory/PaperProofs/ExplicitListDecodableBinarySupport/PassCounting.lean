import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassTail

/-! Finite weighted counting bound for an entire family of hard or soft passes. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset
variable {I A B C T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype C]
    [Fintype T] {W : Channel I A B} {Z : T → Rule I A B} {X : C → I → A} {ε γ : ℝ} {d : ℕ}

def Covered (W : Channel I A B) (X : C → I → A) (Z : T → Rule I A B) : Prop :=
  ∀ x y, 0 < W.prob (X x) y → ∃ t, Hits (Z t) (X x) y

lemma charge_dom (hc : Covered W X Z) (hg : 0 ≤ γ) (hs : ∀ t, Sparse W (Z t) ε γ d)
    (x : C) (y : I → B) :
    W.prob (X x) y * γ^d ≤ ∑ t, charge W (Z t) ε d (X x) y := by
  rcases (W.prob_nonneg (X x) y).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact sum_nonneg fun _ _ => charge_nonneg _ _ _ _ _ _
  obtain ⟨t,ht⟩ := hc x y h
  exact (charge_lower (hs t) hg ht).trans
    (single_le_sum (f:=fun t => charge W (Z t) ε d (X x) y)
      (fun _ _ => charge_nonneg _ _ _ _ _ _) (mem_univ t))

theorem counting [Nonempty C] (hc : Covered W X Z) (hX : Uniform X d)
    (hg : 0 ≤ γ) (he : 0 ≤ ε) (hs : ∀ t, Sparse W (Z t) ε γ d) :
    γ^d ≤ Fintype.card T * (2:ℝ)^Fintype.card I * ε^d := by
  have hl : ∀ x, γ^d ≤ ∑ t, ∑ y, charge W (Z t) ε d (X x) y := by
    intro x
    have hi := sum_le_sum (s:=univ) (fun y _ => charge_dom hc hg hs x y)
    rw [← sum_mul,W.prob_total,one_mul,sum_comm] at hi
    exact hi
  have ha := sum_le_sum (s:=univ) (fun x _ => hl x)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at ha
  have hb := ha.trans (sum_le_sum (fun t _ => charge_upper W (Z t) hX he))
  rw [sum_const,card_univ,nsmul_eq_mul] at hb
  exact le_of_mul_le_mul_left (hb.trans_eq (by ring)) (show (0:ℝ)<Fintype.card C by positivity)

open Lean in
run_cmd do
  for n in #[``Covered, ``charge_dom, ``counting] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
