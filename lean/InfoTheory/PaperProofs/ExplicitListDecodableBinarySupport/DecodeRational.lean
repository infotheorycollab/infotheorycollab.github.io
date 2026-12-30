import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeMain
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshRefine

/-! Rational threshold meshes for the conditional explicit reduction.
The advertised agreement budget can always be used on these meshes. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open InfoTheory.PaperProofs.CssStabilizerGvBarriers Mesh Real Set
open scoped Classical

variable {p δ : ℝ} {D : Piece p} {J m N : ℕ}

def explicitCut (D : Piece p) (δ : ℝ) (J m N : ℕ) (i : Fin D.scheme.n) :=
  ⌈(D.rate/(1-Nested.lambda m (dim m D.e) J (D.t i) δ D.b D.e)+δ)*N⌉₊

lemma explicit_le (ha : Active D δ J m N) (i : Fin D.scheme.n) :
    Nested.lambda m (dim m D.e) J (D.t i) δ D.b D.e ∈ Ico (0:ℝ) 1 ∧
      explicitCut D δ J m N i ≤ D.g N i := by
  have hδ := Ready.delta ha
  have ht := D.agreement ha.block ha.rank ha.shift ha.prefixDim (by linarith [ha.margin]) i
  exact ⟨ht.1,Nat.ceil_mono (mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg _))⟩

lemma explicit_available {A C : Type} [Fintype C] {H : ℕ}
    (ha : Active D δ J m N) (E : A ≃ BitVector (span m D))
    (X : C → Fin N → A) (hX : Function.Injective X)
    (h : Recovery X (D.cap m (dim m D.e) J δ) (explicitCut D δ J m N) H) :
    Available D δ J m N (Fintype.card C) H :=
  ⟨A,C,inferInstance,E,X,_,rfl,hX,fun i => (explicit_le ha i).2,⟨h⟩⟩
theorem rational_mesh {p R : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hR : R < M p) :
    ∃ (L : List (Piece p)) (x : ℚ) (z : ℝ), Design p L x z ∧ L ≠ [] ∧ R < z ∧
    (∀ D ∈ L, ∃ q : ℚ, D.scheme.w = q) ∧
    ∃ δ : ℚ, 0 < (δ:ℝ) ∧ ∃ J : ℕ, 2 ≤ J*(δ:ℝ) ∧
    ∃ B : ℕ, 0 < B ∧ ∃ n : ℕ, ∀ m N, n ≤ m → n ≤ N → B ∣ m →
      Large L x δ J m N R ∧
      (∀ lin, bound L (cost lin m) ≤ meshes L*(2^m)^exponent lin m) ∧
      ∀ rows : List (BitVector (dim m x)), (∀ v, v ∈ rows) →
      ∃ G : Inner (dim m x) m, Function.Injective G ∧
        (∀ lin, Built G p (dim m x) N (volume L (count m N)) (bound L (cost lin m))) ∧
        ∀ F H, (∀ D ∈ L, Available D δ J m N (F D) (H D)) →
          Built G p (dim m x) N (volume L F) (bound L H) := by
  obtain ⟨S,x,z,d₀,hS,hz⟩ := design hp hR
  obtain ⟨L,d,hl,hq⟩ := rationalize hp.1 d₀
  have hL : L ≠ [] := fun e => hS (List.length_eq_zero_iff.mp (by rw [← hl,e];rfl))
  obtain ⟨δ,hd,J,hJ,B,hB,n,hn⟩ := large d hz
  refine ⟨L,x,z,d,hL,hz,hq,δ,hd,J,hJ,B,hB,n,?_⟩
  intro m N hm hN hM
  have h := hn m N hm hN hM
  exact ⟨h,list_bound d m,simultaneous d h.strict h.block h.length hd.le hJ
    h.indices h.levels h.active⟩

open Lean in
run_cmd do
  for n in #[``explicitCut, ``explicit_le, ``explicit_available, ``rational_mesh] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
