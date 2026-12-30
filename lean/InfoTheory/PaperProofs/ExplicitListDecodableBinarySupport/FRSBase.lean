import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassOuter
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {K W N w ℓ D : ℕ} {r η : ℝ}

def poly (P : Fin K → F) : F[X] := ((degreeLTEquiv F K).symm P).val

@[simp] lemma at_coeff (P : Fin K → F) (i : Fin K) : (poly P).coeff i.val = P i :=
  congrFun ((degreeLTEquiv F K).apply_symm_apply P) i

lemma eval_poly (P : Fin K → F) (x : F) :
    (poly P).eval x = ∑ i, P i * x^i.val := by
  rw [poly, eval_eq_sum_degreeLTEquiv ((degreeLTEquiv F K).symm P).property,
    LinearEquiv.apply_symm_apply]

lemma deg_poly (P : Fin K → F) (hK : 0 < K) : (poly P).natDegree < K := by
  by_cases h : poly P = 0
  · simpa [h]
  exact (natDegree_lt_iff_degree_lt h).mpr
    (mem_degreeLT.mp ((degreeLTEquiv F K).symm P).property)

lemma poly_inj : Function.Injective (poly (K:=K) (F:=F)) := by
  intro x y h
  funext i
  simpa only [at_coeff] using congrArg (fun p : F[X] => p.coeff i.val) h

def folded (γ : F) (K W N : ℕ) (P : Fin K → F) (i : Fin N) (j : Fin W) : F :=
  (poly P).eval (γ^(W*i.val+j.val))

lemma grid_inj {γ : F} (hγ : Function.Injective (fun i : Fin (W*N) => γ^i.val))
    (I : Finset (Fin N)) {U : ℕ} (hU : U ≤ W) :
    Function.Injective (fun x : I × Fin U => γ^(W*x.1.val.val + x.2.val)) := by
  have h (i : Fin N) (j : Fin U) : W*i.val+j.val < W*N :=
    lt_of_lt_of_le (by rw [Nat.mul_succ]; omega : W*i.val+j.val < W*(i.val+1))
      (Nat.mul_le_mul_left W i.isLt)
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  have hv := congrArg Fin.val (hγ (a₁:=⟨_,h i j⟩) (a₂:=⟨_,h k l⟩) he)
  dsimp at hv
  have hi : i.val.val = k.val.val := by
    rcases lt_trichotomy i.val.val k.val.val with ha|ha|ha
    · have hn := Nat.mul_le_mul_left W ha
      rw [Nat.mul_succ] at hn
      omega
    · exact ha
    · have hn := Nat.mul_le_mul_left W ha
      rw [Nat.mul_succ] at hn
      omega
  rw [hi] at hv
  exact Prod.ext (Subtype.ext (Fin.ext hi)) (Fin.ext (Nat.add_left_cancel hv))

theorem from_bundles {γ : F} (hγ : Function.Injective (fun i : Fin (W*N) => γ^i.val))
    {P Q : Fin K → F} {I : Finset (Fin N)}
    (ha : ∀ i ∈ I, folded γ K W N P i = folded γ K W N Q i) (hk : K ≤ I.card*W) :
    P = Q := by
  rcases Nat.eq_zero_or_pos K with h|h
  · funext i; have := i.isLt; omega
  apply poly_inj
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (grid_inj hγ I le_rfl)
    (fun x => congrFun (ha x.1.val x.1.property) x.2) ?_
  simpa using (lt_of_lt_of_le (max_lt (deg_poly P h) (deg_poly Q h)) hk)

theorem injective {γ : F} (hγ : Function.Injective (fun i : Fin (W*N) => γ^i.val))
    (hK : K ≤ W*N) : Function.Injective (folded γ K W N) := by
  intro P Q h
  exact from_bundles hγ (I:=univ) (fun i _ => congrFun h i) (by simpa [mul_comm] using hK)

open Lean in
run_cmd do
  for n in #[``poly, ``at_coeff, ``eval_poly, ``deg_poly, ``poly_inj, ``folded, ``grid_inj, ``from_bundles, ``injective] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
end
