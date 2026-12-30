import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeLarge
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeCost

/-! The multilevel combinatorial theorem, including a common deterministic
inner, the random outer choices and the conditional decoder composition. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open InfoTheory.PaperProofs.CssStabilizerGvBarriers Mesh Real Set
open scoped Classical

theorem multilevel {p R : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hR : R < M p) :
    ∃ (L : List (Piece p)) (x : ℚ) (z : ℝ), Design p L x z ∧ L ≠ [] ∧ R < z ∧
    ∃ δ : ℚ, 0 < (δ:ℝ) ∧ ∃ J : ℕ, 2 ≤ J*(δ:ℝ) ∧
    ∃ B : ℕ, 0 < B ∧ ∃ n : ℕ, ∀ m N, n ≤ m → n ≤ N → B ∣ m →
      Large L x δ J m N R ∧
      (∀ lin, bound L (cost lin m) ≤ meshes L*(2^m)^exponent lin m) ∧
      ∀ rows : List (BitVector (dim m x)), (∀ v, v ∈ rows) →
      ∃ G : Inner (dim m x) m, Function.Injective G ∧
        (∀ lin, Built G p (dim m x) N (volume L (count m N)) (bound L (cost lin m))) ∧
        ∀ F H, (∀ D ∈ L, Available D δ J m N (F D) (H D)) →
          Built G p (dim m x) N (volume L F) (bound L H) := by
  obtain ⟨L,x,z,d,hL,hz⟩ := design hp hR
  obtain ⟨δ,hd,J,hJ,B,hB,n,hn⟩ := large d hz
  refine ⟨L,x,z,d,hL,hz,δ,hd,J,hJ,B,hB,n,?_⟩
  intro m N hm hN hM
  have h := hn m N hm hN hM
  exact ⟨h,list_bound d m,simultaneous d h.strict h.block h.length hd.le hJ
    h.indices h.levels h.active⟩

open Lean in
run_cmd do
  for n in #[``multilevel] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
