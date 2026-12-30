import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildRows
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeAssemble

/-! The exact message and list sizes of the fixed-depth successive decoder. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Decode InfoTheory.PaperProofs.CssStabilizerGvBarriers
open scoped Classical

variable {p η z : ℝ} {M J N b H a : ℕ} {x : ℚ} {L : List (Step p)}
    {G : Inner a (M*b)}

theorem tree (d : Chain p L x z) (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hm : 0 < M*b)
    (ha : ∀ D ∈ L, dim M D.e*b ≤ a)
    (hs : ∀ D ∈ L, Slack D η) (hl : ∀ D ∈ L, Small G J D)
    (hr : ∀ D ∈ L, Row D η M J N b H) :
    Built G (p+η) (dim M x*b) N (2^(b*coeffs M N L)) (H^L.length) := by
  induction d with
  | nil =>
    refine ⟨Unit,inferInstance,by simp [coeffs],?_⟩
    simpa [dim] using (show Nonempty (Tree G (p+η) 0 N 1 Unit) from ⟨Decode.empty _ _ _⟩)
  | @cons L x z h D hD ih =>
    subst x
    obtain ⟨U,fu,hU,⟨T⟩⟩ := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    obtain ⟨A,C,fc,E,X,hC,hX,⟨R⟩⟩ := hr D (by simp)
    have he : dim M D.b*b + D.W M*b = dim M D.e*b := by rw [← add_mul,D.add]
    have hu : dim M D.b*b + D.W M*b ≤ a := he.le.trans (ha D (by simp))
    have hv (y : Received (M*b) N) (i : Fin N) :
        (lists G (dim M D.b*b) E D.t y i).card ≤ 2^J := by
      unfold lists
      rw [he]
      exact Finset.card_image_le.trans (hl D (by simp) _)
    have hw : p+η ≤ (1-((D.r:ℝ)+η))*D.t := by linarith [(hs D (by simp)).2]
    have ht := stage T E X hu hm (D.ball_mem hp).1 hw hX (2^J) R hv
    rw [he] at ht
    refine ⟨C × U,inferInstance,?_,?_⟩
    · rw [Fintype.card_prod,hC,hU,← pow_add,← mul_add]
      rfl
    · rw [List.length_cons,pow_succ']
      exact ⟨ht⟩

open Lean in
run_cmd do
  for n in #[``tree] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
