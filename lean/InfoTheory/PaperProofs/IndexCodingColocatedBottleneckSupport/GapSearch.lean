import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.StableRE
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ComputableGap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render
namespace UpperCut

open RootGap
abbrev Pair := Digraph × ℕ
def equal (x : Pair) := rate x.1 = x.2
def recognizes (P : Pair → Prop) (r : Pair → Prop) :=
  ∀ x, P x → (r x ↔ equal x)

def Gap (P : Pair → Prop) :=
  ∃ b : Pair → ℕ × ℕ, Computable b ∧ ∀ x, P x → (x.2:ℝ) < rate x.1 →
    ((b x).1+1:ℝ)/((b x).2+1:ℝ) ≤ rate x.1 - x.2

def PolynomialOutput (P : Pair → Prop) :=
  ∃ f : Digraph → Poly, Computable f ∧
    ∀ x, P x → Nonzero (f x.1) ∧ evalAt (f x.1) (rate x.1) = 0

theorem gap_search {P : Pair → Prop} (hp : ∀ x, P x → (x.2:ℝ) ≤ rate x.1)
    (hg : Gap P) : ∃ r, REPred r ∧ recognizes P r := by
  obtain ⟨b,hb,he⟩ := hg
  let f : Pair → Query := fun x => (x.1,x.2*((b x).2+1)+((b x).1+1),(b x).2)
  have hf : Computable f :=
    Computable.fst.pair ((Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp Computable.snd (Computable.succ.comp (Computable.snd.comp hb)))
      (Computable.succ.comp (Computable.fst.comp hb))).pair (Computable.snd.comp hb))
  refine ⟨_,re_preimage upper_re hf,?_⟩
  intro x hx
  change rate x.1 < ((↑(x.2*((b x).2+1)+((b x).1+1)) : ℝ)/((b x).2+1:ℝ)) ↔ rate x.1 = x.2
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_div,
    mul_div_cancel_right₀ _ (by positivity)]
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun hh => by linarith [he x hx hh]) (hp x hx)
  intro h
  rw [h]
  exact lt_add_of_pos_right _ (by positivity)

theorem polynomial_gap {P : Pair → Prop} (hp : PolynomialOutput P) : Gap P := by
  obtain ⟨f,hf,h⟩ := hp
  obtain ⟨D,hD,hd,he⟩ := computable_gap
  refine ⟨fun x => (0,D ((x.2,0),f x.1)),(Computable.const 0).pair
    (hD.to_comp.comp ((Computable.snd.pair (Computable.const 0)).pair
      (hf.comp Computable.fst))),?_⟩
  intro x hx ht
  have hk : (SignedCode.value (x.2,0) : ℝ) = x.2 := by simp [SignedCode.value]
  have hl := he (x.2,0) _ (h x hx).1 _ (show rate x.1 ≠ (SignedCode.value (x.2,0):ℝ) by
    rw [hk];exact ht.ne') (h x hx).2
  rw [hk,abs_of_pos (sub_pos.mpr ht)] at hl
  simp only [Nat.cast_zero,zero_add]
  exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr (hd _)) (le_add_of_nonneg_right zero_le_one)).trans hl

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.gap_search, ``UpperCut.polynomial_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
