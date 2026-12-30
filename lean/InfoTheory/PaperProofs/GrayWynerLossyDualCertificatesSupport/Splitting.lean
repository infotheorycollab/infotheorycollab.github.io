import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
variable {X : Type} [Fintype X]

abbrev simplex (X : Type) [Fintype X] := stdSimplex ℝ X

/-- A finite posterior splitting at prior q. Zero weights may be used for padding. -/
structure Split (q : X → ℝ) where
  n : ℕ
  w : Fin n → ℝ
  r : Fin n → X → ℝ
  weights : w ∈ simplex (Fin n)
  rows : ∀ i, r i ∈ simplex X
  mean : (∑ i, w i • r i) = q

namespace Split
variable {q : X → ℝ}

def pure (hq : q ∈ simplex X) : Split q where
  n := 1
  w := fun _ => 1
  r := fun _ => q
  weights := ⟨fun _ => zero_le_one, by simp⟩
  rows := fun _ => hq
  mean := by simp

def avg (s : Split q) (f : (X → ℝ) → ℝ) := ∑ i, s.w i * f (s.r i)

theorem own (s : Split q) : q ∈ simplex X := by
  have h := (convex_stdSimplex ℝ X).sum_mem (fun i _ => s.weights.1 i)
    s.weights.2 (fun i _ => s.rows i)
  exact s.mean ▸ h

theorem avg_pure (hq : q ∈ simplex X) (f : (X → ℝ) → ℝ) :
    (pure hq).avg f = f q := by
  change (∑ i, (pure hq).w i * f q) = f q
  rw [← Finset.sum_mul,(pure hq).weights.2,one_mul]

theorem jensen (s : Split q) {f L : (X → ℝ) → ℝ}
    (hc : ConvexOn ℝ (simplex X) L) (hl : ∀ p ∈ simplex X, L p ≤ f p) :
    L q ≤ s.avg f := by
  have h := hc.map_sum_le (t := Finset.univ) (w := s.w) (p := s.r)
    (fun i _ => s.weights.1 i) s.weights.2 (fun i _ => s.rows i)
  rw [s.mean] at h
  exact h.trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hl _ (s.rows i)) (s.weights.1 i))

theorem coordinate (s : Split q) (x : X) : ∑ i, s.w i * s.r i x = q x := by
  simpa [Finset.sum_apply] using congrFun s.mean x

end Split

def lowerConvexEnvelope (f : (X → ℝ) → ℝ) (q : X → ℝ) :=
  sInf (range (fun s : Split q => s.avg f))

theorem minorant_le {q : X → ℝ} (hq : q ∈ simplex X) {f L : (X → ℝ) → ℝ}
    (hc : ConvexOn ℝ (simplex X) L) (hl : ∀ p ∈ simplex X, L p ≤ f p) :
    L q ≤ lowerConvexEnvelope f q := by
  apply le_csInf (range_nonempty_iff_nonempty.mpr ⟨Split.pure hq⟩)
  rintro _ ⟨s,rfl⟩
  exact s.jensen hc hl

open Lean in
run_cmd do
  for n in #[``Split.own, ``Split.avg_pure, ``Split.jensen, ``Split.coordinate, ``minorant_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
