import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Sequence
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {K M n L : ℕ} {q : ℝ}

def history (w : Msg K n → Msg K M) (i : Fin K) (x : Msg K n) : Msg i.val M :=
  fun j => w x ⟨j.val,j.isLt.trans i.isLt⟩

theorem factor_map {A B C : Type} [Nonempty A] (f : A → B) (g : A → C)
    (h : ∀ x y, f x = f y → g x = g y) : ∃ d : B → C, ∀ x, d (f x) = g x :=
  ⟨fun b => g (Function.invFun f b),fun x => h _ x (Function.invFun_eq ⟨x,rfl⟩)⟩

theorem Sequential.maps [NeZero n] {w : Msg K n → Msg K M} (hw : Sequential w) :
    ∃ (ψ : Fin K → Fin M → Fin n) (φ : (i : Fin K) → Msg i.val M × Fin n → Fin M),
      (∀ i x, ψ i (w x i) = x i) ∧ (∀ i x, φ i (history w i x,x i) = w x i) := by
  have hd (i : Fin K) := factor_map (fun x => w x i) (fun x => x i)
    (fun x y => hw.recover x y i)
  have he (i : Fin K) : ∃ f : Msg i.val M × Fin n → Fin M,
      ∀ x, f (history w i x,x i) = w x i := by
    apply factor_map (fun x => (history w i x,x i)) (fun x => w x i)
    intro x y h
    apply hw.causalPrefix
    intro j hj
    rcases hj.eq_or_lt with rfl|hlt
    · exact congrArg Prod.snd h
    exact hw.recover _ _ j (congrFun (congrArg Prod.fst h) ⟨j.val,hlt⟩)
  exact ⟨fun i => (hd i).choose,fun i => (he i).choose,
    fun i => (hd i).choose_spec,fun i => (he i).choose_spec⟩

theorem Sequential.initial [NeZero K] {w : Msg K n → Msg K M} (hw : Sequential w) :
    ∃ a : Fin n ↪ Fin M, ∀ x, a (x 0) = w x 0 :=
  ⟨⟨fun u => w (fun _ => u) 0,fun u v h =>
    hw.recover (fun _ => u) (fun _ => v) 0 h⟩,
    fun x => hw.causalPrefix _ _ 0 fun j hj => by rw [le_antisymm hj (Fin.zero_le _)]⟩

open Lean in
run_cmd do
  for n in #[``history, ``factor_map, ``Sequential.maps, ``Sequential.initial] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
