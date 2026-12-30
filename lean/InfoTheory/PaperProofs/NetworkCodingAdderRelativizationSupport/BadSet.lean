import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.FrozenExact
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

abbrev Signals (K M V t : ℕ) := Msg K M → Fin V → Fin V → Fin (2^t)
abbrev Decoder (K M V t : ℕ) := Fin V → Fin K → (Fin V → Fin (2^t)) → Msg K M → Fin M

def bad (N : MultiSourceDAG V K) (f : Signals K M V t) (d : Decoder K M V t) :=
  univ.filter fun x : Msg K M => ∃ v i, N.dem v i = true ∧
    d v i (fun w => f x w v) x ≠ x i

theorem errors_subset {e : Encoder N M (units V t)} {S : Finset (Msg K M)}
    (h : Decodes e S) (hm : 0 < M) : bad N (edge e) (decode e S hm) ⊆ Sᶜ := by
  intro x hx
  obtain ⟨v,i,hd,he⟩ := (mem_filter.mp hx).2
  exact mem_compl.mpr (fun hs => he (recover_correct h hs hd hm))

theorem good_decodes (e : Encoder N M (units V t)) (d : Decoder K M V t)
    (hl : ∀ v i z x y, (∀ j, N.src j = v → x j = y j) → d v i z x = d v i z y) :
    Decodes e (bad N (edge e) d)ᶜ := by
  intro v i hi x hx y hy hxy
  have ok (z : Msg K M) (hz : z ∈ (bad N (edge e) d)ᶜ) :
      d v i (fun w => edge e z w v) z = z i := by
    by_contra h
    exact mem_compl.mp hz (mem_filter.mpr ⟨mem_univ _,v,i,hi,h⟩)
  have hw : (fun w => edge e x w v) = fun w => edge e y w v :=
    funext fun w => Fin.ext (hxy.1 w)
  have hh := ok x hx
  rw [hw,hl v i _ x y hxy.2,ok y hy] at hh
  exact hh.symm

open Lean in
run_cmd do
  for n in #[``Signals, ``Decoder, ``bad, ``errors_subset, ``good_decodes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
