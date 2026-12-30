import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertChannel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

open Bridge
variable [DecidableEq I]

abbrev Book (X : Type) (B n : ℕ) := Fin B → Fin n → X

def stream (C : I → Book X B n) (m : I → Fin B) (j : Fin n) (i : I) :=
  C i (m i) j

variable [Nonempty X]

lemma select (m : I → Fin B) (g : (I → X) → ℝ) :
    avg (fun C : I → Fin B → X => g (fun i => C i (m i))) = avg g := by
  let T := fun p : (I → Fin B → X) × (I → X) =>
    ((fun i => Function.update (p.1 i) (m i) (p.2 i)),fun i => p.1 i (m i))
  have ht : Function.Involutive T := by
    intro p
    simp [T]
  have h := avg_change (Equiv.mk T T ht ht) (fun p => g p.2)
  rw [avg_pair,avg_pair] at h
  change avg (fun x : I → Fin B → X => avg (fun _ : I → X => g (fun i => x i (m i)))) =
    avg (fun _ : I → Fin B → X => avg g) at h
  simpa only [avg_const] using h

lemma stream_law (m : I → Fin B) (g : (Fin n → I → X) → ℝ) :
    avg (fun C => g (stream C m)) = avg g := by
  let e : (I → Fin n → X) ≃ (Fin n → I → X) :=
    ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
  exact (select m (fun u => g (e u))).trans (avg_change e g)

omit [Fintype X] [Fintype I] [Nonempty X] in
lemma stream_update (i : I) (m : I → Fin B) (C : I → Book X B n) (E : Book X B n) :
    stream (Function.update C i E) m =
      fun j => Function.update (stream C m j) i (E (m i) j) := by
  funext j k
  by_cases hk : k = i
  · subst k; simp [stream]
  simp [stream,Function.update_of_ne hk]

lemma one_word (i : I) (f : (I → X) → Y) (m : I → Fin B)
    (g : Book X B n → (Fin n → Y) → ℝ) :
    avg (fun C => g (C i) (fun j => f (stream C m j))) =
    avg (fun E => ∑ y, ((channel i f).power n).trans (E (m i)) y * g E y) := by
  rw [refresh i]
  apply congrArg avg
  funext E
  simp_rw [Function.update_self,stream_update]
  exact (stream_law m (fun u => g E (fun j => f (Function.update (u j) i (E (m i) j))))).trans
    (channel_average i f (E (m i)) (g E))

variable [NeZero B] [DecidableEq Y]

def miss (i : I) (f : (I → X) → Y) (d : Book X B n → (Fin n → Y) → Fin B)
    (C : I → Book X B n) (m : I → Fin B) : ℝ :=
  if d (C i) (fun j => f (stream C m j)) ≠ m i then 1 else 0

lemma expected (i : I) (f : (I → X) → Y) (d : Book X B n → (Fin n → Y) → Fin B) :
    avg (fun C => avg (miss i f d C)) =
      avg (fun E => dmcAvgError (channel i f) n B E (d E)) := by
  let g (a : Fin B) (E : Book X B n) :=
    ∑ y, if d E y ≠ a then ((channel i f).power n).trans (E a) y else 0
  rw [avg_comm (miss i f d)]
  have e (m : I → Fin B) : avg (fun C => miss i f d C m) = avg (g (m i)) := by
    simpa [miss,g,mul_ite] using one_word i f m
      (fun E y => if d E y ≠ m i then (1:ℝ) else 0)
  simp_rw [e]
  rw [avg_eval i (fun a => avg (g a)),avg_comm g]
  simp only [dmcAvgError,NeZero.ne B,↓reduceIte,avg,Fintype.card_fin,g]

omit [NeZero B] in
lemma uniform_book (E : Book X B n) :
    codebookProb ProbDist.uniform n B E = 1 / (Fintype.card (Book X B n):ℝ) := by
  simp [codebookProb,iidDist,ProbDist.uniform,Book]

open Lean in
run_cmd do
  for n in #[``Book, ``stream, ``select, ``stream_law, ``stream_update, ``one_word, ``miss, ``expected, ``uniform_book] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
