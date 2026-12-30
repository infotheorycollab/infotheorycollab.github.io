import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SupportPrice
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset RateLP
namespace Moments
variable {X : Type} [Fintype X] (A B : Layer X) {q : X → ℝ} (P : Prices)

def pack (x y z d e : ℝ) : Point := fun i =>
  match i.val with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => d
  | _ => e

theorem distortion_nonneg (ha : ∀ r ∈ simplex X, 0 ≤ A.e r)
    (s : Split q) (t : ∀ i, Split (s.r i)) :
    0 ≤ A.distortion s t :=
  sum_nonneg fun i _ => mul_nonneg (s.weights.1 i) (Tree.bounded ha (t i))

theorem optimal_links (t : Tree q)
    (ha : ∀ r ∈ simplex X, 0 ≤ A.e r) (hb : ∀ r ∈ simplex X, 0 ≤ B.e r) :
    ∃ p ∈ region A B q, cost P p = max (P.score A B 1 t) (P.score A B 0 t) := by
  let a := A.common t.root
  let b := B.common t.root
  let c := A.priv t.root t.first
  let d := B.priv t.root t.second
  let u := A.distortion t.root t.first
  let v := B.distortion t.root t.second
  have h₁ : 0 ≤ a := A.common_nonneg _
  have h₂ : 0 ≤ b := B.common_nonneg _
  have h₃ : 0 ≤ c := A.priv_nonneg _ _
  have h₄ : 0 ≤ d := B.priv_nonneg _ _
  have h₅ : 0 ≤ u := distortion_nonneg A ha _ _
  have h₆ : 0 ≤ v := distortion_nonneg B hb _ _
  obtain ⟨x,y,z,hf,he⟩ := attain (T := max a b + c + d) P.hc P.hu P.hv
    (add_nonneg h₁ h₃) (add_nonneg h₂ h₄)
    (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
    (by rcases le_total a b with h|h
        · rw [max_eq_right h];linarith
        · rw [max_eq_left h];linarith)
  refine ⟨pack x y z u v,⟨profile A B t,(body_iff A B).mpr ⟨t,rfl⟩,
    (meets_iff A B t _).mpr ⟨?_,hf,le_rfl,le_rfl⟩⟩,?_⟩
  · intro i
    obtain ⟨hx,hy,hz,_⟩ := hf
    fin_cases i <;> first | exact hx | exact hy | exact hz | exact h₅ | exact h₆
  · unfold Prices.score
    rw [P.branch_max]
    exact congrArg (fun r => r + P.μ*u + P.ν*v) he

theorem dual_bound (hq : q ∈ simplex X) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    {p : Point} (hp : p ∈ region A B q) :
    P.dual A B w q ≤ cost P p := by
  obtain ⟨t,_,_,hf,hd,he⟩ := (region_iff A B p).mp hp
  have h : P.dual A B w q ≤ P.score A B w t := (P.infimum A B hq w).1 ⟨t,rfl⟩
  exact h.trans (P.branch_bound hw hf hd he)

/-- The support formula, with both primal and dual attainment. -/
theorem strong_duality (hq : q ∈ simplex X)
    (ha : ∀ r ∈ simplex X, 0 ≤ A.e r) (hb : ∀ r ∈ simplex X, 0 ≤ B.e r) :
    ∃ v : ℝ, IsLeast (cost P '' region A B q) v ∧
      IsGreatest ((fun w => P.dual A B w q) '' Icc (0:ℝ) 1) v := by
  obtain ⟨t,w,hw,hs⟩ := saddle A B q P hq
  obtain ⟨p,hp,he⟩ := optimal_links A B P t ha hb
  have eq := (he.le.trans hs).antisymm (dual_bound A B P hq hw hp)
  refine ⟨cost P p,⟨⟨p,hp,rfl⟩,?_⟩,⟨⟨w,hw,eq.symm⟩,?_⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact eq.le.trans (dual_bound A B P hq hw hy)
  · rintro _ ⟨a,h,rfl⟩
    exact dual_bound A B P hq h hp

end Moments

open Lean in
run_cmd do
  for n in #[``Moments.distortion_nonneg, ``Moments.optimal_links, ``Moments.dual_bound, ``Moments.strong_duality] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
