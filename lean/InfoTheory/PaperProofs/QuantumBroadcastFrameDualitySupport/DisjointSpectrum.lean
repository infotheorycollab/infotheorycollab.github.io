import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
open Matrix Polynomial
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D]
abbrev Op (D : Type) := Matrix D D ℂ

lemma poly_add {A B : Op D} (h : A*B = 0) :
    A.charpoly * B.charpoly = (0 : Op D).charpoly * (A+B).charpoly := by
  have he : charmatrix A * charmatrix B = charmatrix (0 : Op D) * charmatrix (A+B) := by
    apply matPolyEquiv.injective
    rw [map_mul,map_mul,matPolyEquiv_charmatrix,matPolyEquiv_charmatrix,
      matPolyEquiv_charmatrix,matPolyEquiv_charmatrix,map_zero,sub_zero,
      map_add,sub_mul,mul_sub,mul_sub,← map_mul,h,map_zero,sub_zero,
      ← X_mul,mul_sub,mul_add]
    rw [sub_sub,add_comm,X_mul (p:=C A)]
  rw [charpoly,charpoly,charpoly,charpoly,← det_mul,← det_mul,he]

lemma zero_map (f : ℂ → ℝ) (h : f 0 = 0) (n : ℕ) :
    ((n • ({0} : Multiset ℂ)).map f).sum = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih]; simp [h]

def entropyTerm (z : ℂ) := z.re * Real.log z.re
def negS (A : Op D) := (A.charpoly.roots.map entropyTerm).sum

lemma negS_eq {A : Op D} (ha : A.IsHermitian) :
    negS A = ∑ i, ha.eigenvalues i * Real.log (ha.eigenvalues i) := by
  rw [negS,ha.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  change ∑ i, entropyTerm (RCLike.ofReal (ha.eigenvalues i)) = _
  simp [entropyTerm]

theorem negS_add {A B : Op D} (h : A*B = 0) :
    negS (A+B) = negS A + negS B := by
  have hp := congrArg Polynomial.roots (poly_add h)
  rw [roots_mul (mul_ne_zero (charpoly_monic A).ne_zero (charpoly_monic B).ne_zero),
    roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero)] at hp
  have hz : negS (0 : Op D) = 0 := by
    rw [negS,charpoly_zero,roots_X_pow]
    exact zero_map _ (by simp [entropyTerm]) _
  have he := congrArg (fun s => (Multiset.map entropyTerm s).sum) hp
  simp only [Multiset.map_add,Multiset.sum_add] at he
  change negS A + negS B = negS 0 + negS (A+B) at he
  rw [hz,zero_add] at he
  exact he.symm

open Lean in
run_cmd do
  for n in #[``poly_add, ``negS_eq, ``negS_add] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
end
