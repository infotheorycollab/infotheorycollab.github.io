import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Tables
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Bridge
open scoped Classical
set_option synthInstance.maxSize 1024
namespace Packing
variable {A B D E X Y G H O L R J K I : Type} {m : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype L] [Fintype R] [Fintype J] [Fintype K] [Fintype I]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K] [DecidableEq I]
  (C : Channel A B X Y G H O D E) (U : Cloud X Y)
  (l : L) (r : R) (w : Candidates I J K)
  (a : Fin m → A) (b : Fin m → B)

def privateMetric {T : Type} (s : X × Y → T) (x : A) (y : B) (z : Fin U.n × X × Y) :=
  density (U.atLabel z.1) (C.W x y) s z.2

def fullMetric (x : A) (y : B) (z : Fin U.n × X × Y) :=
  density U.law (C.W x y) (fun _ => ()) z.2

theorem score_le (v : Candidates I J K) (f : A → B → Fin U.n × X × Y → O → ℝ)
    (hn : ∀ x y u o, 0 ≤ f x y u o)
    (he : ∀ x y, mean (tables C U I L R J K) (fun t =>
      mean (C.W x y (symbol U l r w t).2) (f x y (symbol U l r v t))) ≤ 1)
    (d : ℝ) :
    riskOf (sample C U l r w a b) (fun t => ¬ score U l r v a b f d t) ≤
      1 / (2:ℝ)^((m:ℝ)*d) := by
  apply false_alarm (fun i => join (tables C U I L R J K) (noiseLaw C U l r w a b i))
    (fun i t => f (a i) (b i) (symbol U l r v t.1) t.2)
  · exact fun _ _ => hn _ _ _ _
  · intro i
    rw [join_mean]
    exact he _ _

theorem full_le (v : Candidates I J K) (hne : v.1 ≠ w.1) (d : ℝ) :
    riskOf (sample C U l r w a b) (fun t => ¬ score U l r v a b (fullMetric C U) d t) ≤
      1 / (2:ℝ)^((m:ℝ)*d) := by
  refine score_le C U l r w a b v _ (fun _ _ _ _ => density_nonneg _ _ _ _ _) ?_ d
  exact fun x y => wrong_cloud U C.g C.h (C.W x y) l r w.2.1 v.2.1 w.2.2 v.2.2 hne.symm

theorem private_le (j : J) (k : K) {T : Type} [Fintype T] (s : X × Y → T)
    (he : ∀ u v, both (visible C.g w.2.1 j) (visible C.h w.2.2 k) u =
      both (visible C.g w.2.1 j) (visible C.h w.2.2 k) v ↔ s u = s v) (d : ℝ) :
    riskOf (sample C U l r w a b) (fun t =>
      ¬ score U l r (w.1,j,k) a b (privateMetric C U s) d t) ≤
      1 / (2:ℝ)^((m:ℝ)*d) := by
  refine score_le C U l r w a b _ _ (fun _ _ _ _ => density_nonneg _ _ _ _ _) ?_ d
  intro x y
  refine le_trans ?_ (wrong_cut U C.g C.h (C.W x y) l r w.2.1 j w.2.2 k s he)
  exact (one_mean (layer U C.g C.h L R J K) w.1 (fun t =>
    mean (C.W x y (letter U l r w.2.1 w.2.2 t))
      (fun o => density (U.atLabel t.1) (C.W x y) s (letter U l r j k t) o))).le
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.privateMetric, ``Packing.fullMetric, ``Packing.score_le, ``Packing.full_le, ``Packing.private_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
