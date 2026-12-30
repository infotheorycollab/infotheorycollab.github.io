import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunStep

/-! The transform of the first change evolves by substituting the binomial argument at each further site of the input run. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ d s : ℝ} {a : Bool}
  {u : ℕ → List Bool} {g : ℕ → ℝ}

def marked (a : Bool) (w : List Bool) (n : ℕ) := List.replicate n a ++ ((!a)::w)

def curve (a : Bool) (w : List Bool) (f : Law) (n : ℕ) := f (marked a w n)

theorem marked_succ (a : Bool) (w : List Bool) (n : ℕ) :
    marked a w (n+1) = a :: marked a w n := by
  simp only [marked,List.replicate_succ,List.cons_append]

def box (f : Law) := ∀ w, 0 ≤ f w ∧ f w ≤ 1

theorem box.curve_unit {f : Law} (h : box f) (a : Bool) (w : List Bool) :
    UnitSeq (curve a w f) := fun _ => h _

theorem box.move_unit {f : Law} (h : box f) (hd : 0 ≤ d) (hu : d < 1)
    (a : Bool) : box (move d a f) := by
  intro w
  cases w with
  | nil => exact h []
  | cons b w =>
    obtain ⟨h₁,h₂⟩ := h (b::w)
    obtain ⟨h₃,h₄⟩ := h w
    rw [move]
    split <;> constructor <;> nlinarith

theorem observe_bound (X : StationaryLaw) (hd : 0 ≤ d) (hu : d < 1)
    (a : Bool) : box (observe X d a) :=
  box.move_unit (follow_bound X hd hu (fun k => (!a)::runPrefix a k) 0) hd hu a

theorem move_curve {f : Law} (hf : box f) (hd : 0 ≤ d) (hu : d < 1)
    (hs : 0 ≤ s) (hv : s < 1) (a : Bool) (w : List Bool) :
    transform s (curve a w (move d a f)) =
      (d+(1-d)*s) * transform s (curve a w f) := by
  have ho := hf.curve_unit a w
  have hm := (hf.move_unit hd hu a).curve_unit a w
  have he (n : ℕ) : curve a w (move d a f) (n+1) =
      d * curve a w f (n+1) + (1-d) * curve a w f n := by simp [curve,marked_succ,move]
  have hz : curve a w (move d a f) 0 = d * curve a w f 0 := by
    cases a <;> simp [curve,marked,move]
  have ht := UnitSeq.linear (v := fun k => curve a w (move d a f) (k+1)) ho.shift ho he hs hv
  rw [hm.restart hs hv,hz,ht]
  linarith [congrArg (fun x => d*x) (ho.restart hs hv)]

open Lean in
run_cmd do
  for nm in #[``marked_succ,``box.curve_unit,``box.move_unit,``observe_bound,``move_curve] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
