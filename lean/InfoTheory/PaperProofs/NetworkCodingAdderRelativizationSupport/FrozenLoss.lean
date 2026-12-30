import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.BadSet
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

open Filter

theorem vanishing_model (N : MultiSourceDAG V K) (R : ℝ) :
    Vanishing (Free (N := N)) R ↔ IsAsympAchievable N R := by
  constructor
  · intro h
    refine ⟨(h 1 one_pos).1,?_⟩
    intro ε he
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h ε he).2
    refine ⟨n+1,by omega,?_⟩
    intro t ht
    obtain ⟨e,_,S,hd,hl⟩ := hn t (by omega)
    have hm : 0 < messages t R := by unfold messages; omega
    refine ⟨edge e,decode e S hm,e.off,?_,?_,?_⟩
    · intro x y u hw hi v
      exact Fin.ext (e.causal x y u ⟨fun w => congrArg Fin.val (hw w),hi⟩ v)
    · intro v i z x y hxy
      exact recover_local e S v i _ x y hm hxy
    change ((bad N (edge e) (decode e S hm)).card : ℝ) / ((messages t R ^ K : ℕ) : ℝ) ≤ ε
    rw [Nat.cast_pow]
    exact le_trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (errors_subset hd hm))) (by positivity)) hl
  rintro ⟨hr,h⟩ ε he
  obtain ⟨n,_,hn⟩ := h ε he
  refine ⟨hr,?_⟩
  filter_upwards [eventually_ge_atTop n] with t ht
  obtain ⟨f,d,hoff,hf,hl,hd⟩ := hn t ht
  let e : Encoder N (messages t R) (units V t) :=
    ⟨fun x u v => (f x u v).val,hoff,fun x u v => (f x u v).isLt,
      fun x y u h v => congrArg Fin.val (hf x y u (fun w => Fin.ext (h.1 w)) h.2 v)⟩
  refine ⟨e,trivial,_,good_decodes e d hl,?_⟩
  rw [loss,compl_compl,← Nat.cast_pow]
  exact hd

open Lean in
run_cmd do
  for n in #[``vanishing_model] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
