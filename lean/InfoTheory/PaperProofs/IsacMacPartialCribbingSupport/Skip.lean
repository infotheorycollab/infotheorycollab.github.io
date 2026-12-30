import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Protocol
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Protocol
variable {a : ProbDist A} {b : ProbDist B} {t : ℕ} {z : Point}
  {d : A → B → D → ℝ} {e : B → A → E → ℝ}

def same (a : ProbDist A) : Split a where
  n := 1
  w := ProbDist.uniform
  row _ := a
  mean x := by simp [ProbDist.uniform]

def quiet (a : ProbDist A) (b : ProbDist B) (d : A → B → D → ℝ) (e : B → A → E → ℝ)
    (u : D) (v : E) : Point :=
  (shannonEntropy a,shannonEntropy b,risk a b d (fun _ => u),risk b a e (fun _ => v))

theorem idle (t : ℕ) (u : D) (v : E) :
    Turns d e (List.replicate t false) a b (quiet a b d e u v) := by
  induction t with
  | zero => exact Turns.leaf _ _ _ _
  | succ t ih =>
    rw [List.replicate_succ]
    have hm : mix (ProbDist.uniform (α:=Fin 1)) (fun _ => quiet a b d e u v) = quiet a b d e u v := by
      simp [mix,ProbDist.uniform]
    rw [← hm]
    exact Turns.left (same a) (z:=fun _ => quiet a b d e u v) (fun _ => ih)

def skipLaw {n : ℕ} (w : ProbDist (Fin n)) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ProbDist (Fin (n+1)) where
  pmf := Fin.cases (1-r) (fun i => r*w.pmf i)
  nonneg := Fin.cases (by simpa using sub_nonneg.mpr hr.2)
    (fun i => by simpa using mul_nonneg hr.1 (w.nonneg i))
  sum_one := by simp [Fin.sum_univ_succ,← mul_sum,w.sum_one]

theorem skip (h : protocol d e t a b z) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (u : D) (v : E) :
    protocol d e t a b ((1-r) • quiet a b d e u v + r • z) := by
  obtain ⟨n,w,g,ht,rfl⟩ := h
  refine ⟨n+1,skipLaw w hr,Fin.cases (quiet a b d e u v) g,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨_,List.length_replicate, idle t _ _⟩
    | succ i => exact ht i
  · simp [mix,skipLaw,Fin.sum_univ_succ,smul_sum,mul_smul]
end Protocol
open Lean in
run_cmd do
  for n in #[``Protocol.same, ``Protocol.quiet, ``Protocol.idle, ``Protocol.skipLaw, ``Protocol.skip] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
