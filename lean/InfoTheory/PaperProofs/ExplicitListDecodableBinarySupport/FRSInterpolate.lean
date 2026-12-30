import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRSBase
import Mathlib.Data.Fintype.Pigeonhole
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {K W N w ℓ D : ℕ} {r η : ℝ}

abbrev Coeff (F : Type) (w D : ℕ) := Option (Fin w) → Fin (D+1) → F

def atWindow (A : Coeff F w D) (x : F) (v : Fin w → F) : F :=
  (poly (A none)).eval x + ∑ h, (poly (A (some h))).eval x * v h

lemma atWindow_sub (A B : Coeff F w D) (x : F) (v : Fin w → F) :
    atWindow (A-B) x v = atWindow A x v - atWindow B x v := by
  simp only [atWindow, eval_poly, Pi.sub_apply,sub_mul,sum_sub_distrib]
  ring

def win (hw : w ≤ W) (v : Fin W → F) (j : Fin (W-w+1)) (h : Fin w) : F :=
  v ⟨j.val+h.val,by omega⟩

def Fits (γ : F) (A : Coeff F w D) (S : Fin N → Finset (Fin W → F)) (hw : w ≤ W) :=
  ∀ (i : Fin N) (v : Fin W → F), v ∈ S i → ∀ j : Fin (W-w+1),
    atWindow A (γ^(W*i.val+j.val)) (win hw v j) = 0

theorem interpolate [Fintype F] (γ : F) (hw : w ≤ W)
    (S : Fin N → Finset (Fin W → F)) (hs : ∀ i, (S i).card ≤ ℓ)
    (hd : N*ℓ*(W-w+1) < (D+1)*(w+1)) : ∃ A : Coeff F w D, A ≠ 0 ∧ Fits γ A S hw := by
  let I := Σ i : Fin N, ↥(S i) × Fin (W-w+1)
  have hi : Fintype.card I ≤ N*ℓ*(W-w+1) := by
    simp only [I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    calc
      _ ≤ ∑ _i : Fin N, ℓ*(W-w+1) := sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hs i)
      _ = _ := by simp [mul_assoc]
  let L : Coeff F w D → I → F := fun A t =>
    atWindow A (γ^(W*t.1.val+t.2.2.val)) (win hw t.2.1.val t.2.2)
  have hl : Fintype.card (I → F) < Fintype.card (Coeff F w D) := by
    simp only [Coeff,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,← pow_mul]
    exact pow_lt_pow_right₀ Fintype.one_lt_card (hi.trans_lt hd)
  obtain ⟨A,B,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt L hl
  refine ⟨A-B,sub_ne_zero.mpr hne,fun i v hv j => ?_⟩
  rw [atWindow_sub, sub_eq_zero]
  exact congrFun h ⟨i,⟨v,hv⟩,j⟩

open Lean in
run_cmd do
  for n in #[``Coeff, ``atWindow, ``atWindow_sub, ``win, ``Fits, ``interpolate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
end
