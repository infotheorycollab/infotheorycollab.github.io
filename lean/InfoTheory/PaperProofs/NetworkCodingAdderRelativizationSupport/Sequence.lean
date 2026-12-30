import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Model
import Mathlib.Data.Fin.Tuple.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {K M n L : ℕ} {q : ℝ}

structure Sequential (w : Msg K n → Msg K M) : Prop where
  causalPrefix : ∀ x y i, (∀ j, j ≤ i → x j = y j) → w x i = w y i
  recover : ∀ x y i, w x i = w y i → x i = y i

def appendWord (p : Msg K M) (z : Fin M) : Msg (K+1) M :=
  Fin.snoc (α := fun _ => Fin M) p z

def startWord (x : Msg (K+1) n) : Msg K n := fun i => x i.castSucc

def extendWord (w : Msg K n → Msg K M) (a : Fin n × Fin L ↪ Fin M)
    (j : Fin n → Msg K n → Fin L) (x : Msg (K+1) n) : Msg (K+1) M :=
  appendWord (w (startWord x)) (a (x (Fin.last K),j (x (Fin.last K)) (startWord x)))

theorem Sequential.extend {w : Msg K n → Msg K M} (h : Sequential w)
    (a : Fin n × Fin L ↪ Fin M) (j : Fin n → Msg K n → Fin L) :
    Sequential (extendWord w a j) := by
  constructor
  · intro x y i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · intro hh
      exact congrArg (fun z => extendWord w a j z (Fin.last K))
        (funext fun l => hh l (Fin.le_last l))
    intro hh
    simp only [extendWord,appendWord,Fin.snoc_castSucc]
    exact h.causalPrefix _ _ k fun l hl => hh l.castSucc (Fin.castSucc_le_castSucc_iff.mpr hl)
  intro x y i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · intro hh
    simp only [extendWord,appendWord,Fin.snoc_last] at hh
    exact congrArg Prod.fst (a.injective hh)
  intro hh
  simp only [extendWord,appendWord,Fin.snoc_castSucc] at hh
  exact h.recover _ _ k hh

open Lean in
run_cmd do
  for n in #[``Sequential.causalPrefix, ``Sequential.recover, ``appendWord, ``startWord, ``extendWord, ``Sequential.extend] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
