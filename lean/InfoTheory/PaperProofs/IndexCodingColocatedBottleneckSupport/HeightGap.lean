import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Height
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

def BoundedHeight (P : Pair → Prop) :=
  ∃ f : Digraph → ℕ × ℕ, Computable f ∧ ∀ x, P x → ∃ p : Poly,
    Nonzero p ∧ evalAt p (rate x.1) = 0 ∧ p.length ≤ (f x.1).1 + 1 ∧
    ∀ c ∈ p, magnitude c ≤ (f x.1).2

def BoundedDenom (P : Pair → Prop) :=
  ∃ f : Digraph → ℕ, Computable f ∧ ∀ x, P x → ∃ a b : ℕ,
    0 < b ∧ b ≤ f x.1 ∧ rate x.1 = (a:ℝ)/b

theorem height_gap {P : Pair → Prop} (hb : BoundedHeight P) : Gap P := by
  obtain ⟨f,hf,h⟩ := hb
  have he : Computable (fun x : Pair => f x.1) := hf.comp Computable.fst
  refine ⟨fun x => (0,(f x.1).2 * (x.2+2)^((f x.1).1+1)),(Computable.const 0).pair
    (Primrec.nat_mul.to_comp.comp (Computable.snd.comp he)
      (CertRec.power.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.snd
        (Computable.const 2)) (Computable.succ.comp (Computable.fst.comp he)))),?_⟩
  intro x hx ht
  obtain ⟨p,hp,hr,hd,hh⟩ := h x hx
  let k : Coeff := (x.2,0)
  have hk : (k.value:ℝ) = x.2 := by simp [k,SignedCode.value]
  have hm : magnitude k = x.2 := by simp [k,magnitude]
  have hl := (separation k p hp (show rate x.1 ≠ (k.value:ℝ) by rw [hk];exact ht.ne') hr).2
  rw [hk,abs_of_pos (sub_pos.mpr ht)] at hl
  have hu := (tail_sum _).trans (shift_sum k p _ hh)
  rw [hm] at hu
  have hv := hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd))
  simp only [Nat.cast_zero,zero_add]
  apply le_trans _ hl
  apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (denominator_pos _ _))
  rw [denominator,Nat.cast_add,Nat.cast_one,add_comm]
  exact add_le_add_left (Nat.cast_le.mpr hv) _

theorem denom_gap {P : Pair → Prop} (hb : BoundedDenom P) : Gap P := by
  obtain ⟨f,hf,h⟩ := hb
  refine ⟨fun x => (0,f x.1),(Computable.const 0).pair (hf.comp Computable.fst),?_⟩
  intro x hx ht
  obtain ⟨a,b,hb,hu,hr⟩ := h x hx
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  rw [hr,lt_div_iff₀ hb'] at ht
  have hv : x.2*b + 1 ≤ a := Nat.succ_le_of_lt (by exact_mod_cast ht)
  have hw : (x.2:ℝ)*b + 1 ≤ a := by exact_mod_cast hv
  simp only [Nat.cast_zero,zero_add,hr]
  refine (one_div_le_one_div_of_le hb'
    ((Nat.cast_le.mpr hu).trans (le_add_of_nonneg_right zero_le_one))).trans ?_
  rw [le_sub_iff_add_le,← mul_div_cancel_right₀ (x.2:ℝ) hb'.ne',← add_div,div_le_div_iff_of_pos_right hb']
  linarith

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.height_gap, ``UpperCut.denom_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
