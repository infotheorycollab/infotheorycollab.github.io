import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SampleProduct
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Detector
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge
open scoped Classical
namespace Packing
variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] {m : ℕ}

theorem mean_project (P : Fin m → ProbDist A) (Q : Fin m → ProbDist B)
    (f : A → B) (he : ∀ i, (P i).map f = Q i) (F : (Fin m → B) → ℝ) :
    mean (piProdDist P) (fun a => F (fun i => f (a i))) = mean (piProdDist Q) F := by
  have hp := push_pi P (fun _ => f)
  rw [show (fun i => (P i).map f) = Q from funext he] at hp
  rw [← hp]
  exact (project_mean _ _ _).symm

theorem join_map (P : ProbDist A) (Q : ProbDist B) (f : A → B)
    (he : P.map f = Q) (W : B → ProbDist O) :
    (join P (W ∘ f)).map (fun w => (f w.1,w.2)) = join Q W := by
  apply law_of_mean
  intro F
  rw [join_mean,join_mean,← he]
  exact (project_mean P f (fun b => mean (W b) (fun o => F (b,o)))).symm

theorem sample_mean (P : ProbDist A) (Q : ProbDist B) (f : A → B)
    (he : P.map f = Q) (W : Fin m → B → ProbDist O) (F : (Fin m → B × O) → ℝ) :
    mean (iidDist P m) (fun a => mean (piProdDist (fun i => W i (f (a i))))
      (fun o => F (fun i => (f (a i),o i)))) =
    mean (piProdDist (fun i => join Q (W i))) F := by
  refine Eq.trans ?_ (mean_project (fun i => join P (W i ∘ f))
    (fun i => join Q (W i)) (fun w => (f w.1,w.2)) (fun i => join_map P Q f he (W i)) F)
  exact (zip_mean (fun _ => P) (fun i => W i ∘ f) (fun w =>
    F (fun i => (f (w i).1,(w i).2)))).symm

theorem sample_false (P : ProbDist A) (W : Fin m → A → ProbDist O)
    (f : Fin m → A → O → ℝ) (hn : ∀ i a o, 0 ≤ f i a o)
    (he : ∀ i, mean P (fun a => mean (W i a) (f i a)) ≤ 1) (r : ℝ) :
    mean (iidDist P m) (fun a => mean (piProdDist (fun i => W i (a i)))
      (fun o => Decode.fault (¬ accepts r (fun i => f i (a i) (o i))))) ≤
      1 / (2:ℝ)^((m:ℝ)*r) := by
  have h := false_alarm (fun i => join P (W i)) (fun i w => f i w.1 w.2)
    (fun i w => hn i w.1 w.2) (fun i => (join_mean _ _ _).trans_le (he i)) r
  rw [zip_mean (fun _ => P) W] at h
  exact h
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.mean_project, ``Packing.join_map, ``Packing.sample_mean, ``Packing.sample_false] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
