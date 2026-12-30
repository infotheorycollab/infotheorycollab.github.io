import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Results
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Joint

/-! Transfer the less-noisy polynomial test all the way to integer weights
on the joint output. The real-closed-field decision algorithm and the
Makur–Polyanskiy comparison criterion are cited results. The Boolean
specification does not formalize a Turing machine for real quantifier elimination. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Decision
open Finset Continuity Segments
variable {I Y Z A : Type} [Fintype I] [Fintype Y] [Fintype Z] [Fintype A]

structure Weights (I A : Type) [Fintype I] [Fintype A] where
  val : I → A → ℕ
  pos : ∀ i, 0 < ∑ a, val i a

namespace Weights
variable (w : Weights I A)

def prob (i : I) (a : A) : ℚ := (w.val i a : ℚ) / (∑ b, w.val i b : ℕ)

theorem nn (i : I) (a : A) : 0 ≤ w.prob i a := by unfold prob; positivity

theorem total (i : I) : ∑ a, w.prob i a = 1 := by
  simp only [prob, ← sum_div, ← Nat.cast_sum]
  exact div_self (Nat.cast_ne_zero.mpr (w.pos i).ne')

def channel : DMC I A where
  trans i a := w.prob i a
  nonneg i a := by exact_mod_cast w.nn i a
  sum_one i := by rw [← Rat.cast_sum,w.total,Rat.cast_one]

def marginal [DecidableEq Y] (f : A → Y) : Weights I Y where
  val i y := ∑ a, if f a = y then w.val i a else 0
  pos i := by rw [sum_comm]; simpa using w.pos i

theorem marginal_channel [DecidableEq Y] (f : A → Y) :
    (w.marginal f).channel = Reduction.project w.channel f := by
  classical
  have ext : ∀ U V : DMC I Y, (∀ i y, U.trans i y = V.trans i y) → U = V := by
    rintro ⟨u,_,_⟩ ⟨v,_,_⟩ h
    cases (show u = v from funext fun i => funext (h i))
    rfl
  apply ext
  intro i y
  have h : ∑ b, (w.marginal f).val i b = ∑ a, w.val i a := by
    simp only [marginal]
    rw [sum_comm]
    simp
  simp only [channel,Reduction.project,rows,ProbDist.map,prob,h,Rat.cast_div,Rat.cast_natCast]
  simp only [marginal,Nat.cast_sum,sum_div]
  exact sum_congr rfl fun a _ => by by_cases ha : f a = y <;> simp [ha]

end Weights

/-- Proposition 8, part (2), applied on reachable output alphabets.
Zero columns contribute zero to the quadratic form. -/
def Comparison (E : Weights I Z) (W : Weights I Y) : Prop :=
  LessNoisy E.channel W.channel ↔ Loewner E.prob W.prob

theorem pair_decision [DecidableEq Z] [DecidableEq Y] (E : Weights I Z) (W : Weights I Y)
    (cmp : Comparison E W) (qe : Poly I → Bool) (hq : ∀ p, qe p = true ↔ Sentence p) :
    qe (test E.prob W.prob) = true ↔ LessNoisy E.channel W.channel := by
  rw [hq, ← polynomial_criterion E.nn E.total W.nn W.total]
  exact cmp.symm

variable {K : ℕ} [NeZero K] {D : Fin K → Type} [∀ j, Fintype (D j)]
  [∀ j, Nonempty (D j)] [∀ j, DecidableEq (D j)] [DecidableEq Z]
  (w : Weights I ((∀ j, D j) × Z))

def check (qe : Poly I → Bool) : Bool :=
  (List.finRange K).all fun i => !(qe (test (w.marginal Prod.snd).prob (w.marginal (fun t => t.1 i)).prob))

theorem check_spec [Nonempty I] (qe : Poly I → Bool) (hq : ∀ p, qe p = true ↔ Sentence p)
    (cmp : ∀ i, Comparison (w.marginal Prod.snd) (w.marginal (fun t => t.1 i)))
    (h : ∀ i, CK (w.marginal (fun t => t.1 i)).channel (w.marginal Prod.snd).channel)
    (code : ∀ i, UniformCode (w.marginal (fun t => t.1 i)).channel (w.marginal Prod.snd).channel
      (single (w.marginal (fun t => t.1 i)).channel (w.marginal Prod.snd).channel)) :
    check w qe = true ↔ 0 < capacity (D := D)
      (fun i => Reduction.project w.channel (fun t => t.1 i))
      (Reduction.project w.channel Prod.snd) := by
  simp only [← Weights.marginal_channel]
  rw [all_positive (D := D) _ _ h code]
  simp only [check,List.all_eq_true,List.mem_finRange,true_implies]
  apply forall_congr'
  intro i
  rw [← pair_decision _ _ (cmp i) qe hq]
  simp

run_cmd do
  for r in #[``check_spec,``pair_decision] do
    for ax in ← Lean.collectAxioms r do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{r} depends on {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Decision
