import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Projection
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

/-- The two private records may include other coordinates, local messages
and private coins. A leaf label can encode the full public transcript. -/
inductive Conversation (X Y L : Type) [Fintype X] [Fintype Y] :
    List Bool → ProbDist X → ProbDist Y → Type where
  | stop (p : ProbDist X) (q : ProbDist Y) (l : L) : Conversation X Y L [] p q
  | left {p : ProbDist X} {q : ProbDist Y} {u : List Bool} (s : Split p)
      (k : ∀ i, Conversation X Y L u (s.row i) q) : Conversation X Y L (false :: u) p q
  | right {p : ProbDist X} {q : ProbDist Y} {u : List Bool} (s : Split q)
      (k : ∀ i, Conversation X Y L u p (s.row i)) : Conversation X Y L (true :: u) p q

def improves (z v : Point) :=
  z.1 = v.1 ∧ z.2.1 = v.2.1 ∧ z.2.2.1 ≤ v.2.2.1 ∧ z.2.2.2 ≤ v.2.2.2

theorem mix_improves {n : ℕ} (w : ProbDist (Fin n)) {z v : Fin n → Point}
    (h : ∀ i, improves (z i) (v i)) : improves (mix w z) (mix w v) := by
  simp only [improves,mix,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨sum_congr rfl (fun i _ => congrArg _ (h i).1),
    sum_congr rfl (fun i _ => congrArg _ (h i).2.1),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).2.2.1 (w.nonneg i)),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).2.2.2 (w.nonneg i))⟩

namespace Conversation
variable {L : Type} {u : List Bool} {p : ProbDist X} {q : ProbDist Y}

def evaluate (F : ProbDist X → ProbDist Y → L → Point) :
    {s : List Bool} → {a : ProbDist X} → {b : ProbDist Y} → Conversation X Y L s a b → Point
  | _,_,_,.stop a b l => F a b l
  | _,_,_,.left r k => mix r.w fun i => evaluate F (k i)
  | _,_,_,.right r k => mix r.w fun i => evaluate F (k i)

def projected (f : X → A) (g : Y → B) (d : A → B → D → ℝ) (e : B → A → E → ℝ)
    (r : L → X → D) (s : L → Y → E) (a : ProbDist X) (b : ProbDist Y) (l : L) : Point :=
  (shannonEntropy (a.map f), shannonEntropy (b.map g),
   risk a b (fun x y => d (f x) (g y)) (r l),risk b a (fun y x => e (g y) (f x)) (s l))

theorem simulate [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
    (c : Conversation X Y L u p q) (f : X → A) (g : Y → B)
    (d : A → B → D → ℝ) (e : B → A → E → ℝ) (r : L → X → D) (s : L → Y → E) :
    ∃ z, Turns d e u (p.map f) (q.map g) z ∧
      improves z (evaluate (projected f g d e r s) c) := by
  induction c with
  | stop a b l =>
    obtain ⟨v,hv⟩ := decoder_projection a b f g d (r l)
    obtain ⟨w,hw⟩ := decoder_projection b a g f e (s l)
    exact ⟨_,Turns.leaf _ _ v w,rfl,rfl,hv,hw⟩
  | left a k ih =>
    choose z hz hi using ih
    rw [evaluate]
    exact ⟨_,Turns.left (a.project f) hz,mix_improves a.w hi⟩
  | right b k ih =>
    choose z hz hi using ih
    rw [evaluate]
    exact ⟨_,Turns.right (b.project g) hz,mix_improves b.w hi⟩
end Conversation
open Lean in
run_cmd do
  for n in #[``mix_improves, ``Conversation.evaluate, ``Conversation.projected, ``Conversation.simulate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
