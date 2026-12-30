import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRSSubstitute
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {K W N w ℓ D : ℕ} {r η : ℝ}

lemma first_product (A B : F[X]) (d j : ℕ)
    (hd : ∀ k < d, A.coeff k = 0) (hj : ∀ i < j, B.coeff i = 0) :
    (A * B).coeff (d+j) = A.coeff d * B.coeff j := by
  rw [coeff_mul, sum_eq_single_of_mem (d,j) (Finset.mem_antidiagonal.mpr rfl)]
  rintro ⟨k,i⟩ h hne
  have hs : k+i = d+j := Finset.mem_antidiagonal.mp h
  by_cases hk : k < d
  · exact mul_eq_zero_of_left (hd k hk) _
  have hi : i < j := by
    by_contra! hn
    exact hne (Prod.ext (show k=d by omega) (show i=j by omega))
  exact mul_eq_zero_of_right _ (hj i hi)

def pivot (A : Coeff F w D) (d : Fin (D+1)) (h : Fin w) := A (some h) d

lemma pivot_exists {γ : F} {A : Coeff F w D} (ha : A ≠ 0)
    {P : Fin K → F} (hp : equation γ A P = 0) :
    ∃ d : Fin (D+1), pivot A d ≠ 0 ∧ ∀ k < d, pivot A k = 0 := by
  have h : ∃ d : Fin (D+1), pivot A d ≠ 0 := by
    by_contra! hz
    have he (i : Fin w) : A (some i) = 0 := by
      funext k; exact congrFun (hz k) i
    have hf : poly (0 : Fin (D+1) → F) = 0 := by simp [poly]
    simp only [equation,he,hf,zero_mul,sum_const_zero,add_zero] at hp
    apply ha
    funext i
    cases i with
    | none => exact poly_inj (hp.trans hf.symm)
    | some i => exact he i
  let T := univ.filter (fun d => pivot A d ≠ 0)
  have ht : T.Nonempty := by simpa [T,Finset.Nonempty] using h
  refine ⟨T.min' ht,(mem_filter.mp (min'_mem T ht)).2,fun k hk => ?_⟩
  by_contra hne
  exact hk.not_ge (min'_le T k (mem_filter.mpr ⟨mem_univ _,hne⟩))

lemma exceptional {γ : F} {A : Coeff F w D} {d : Fin (D+1)}
    (hd : ∀ k < d, pivot A k = 0)
    {P Q : Fin K → F} (hp : equation γ A P = 0) (hq : equation γ A Q = 0)
    {j : Fin K} (hne : P j ≠ Q j) (hj : ∀ i < j, P i = Q i) :
    (poly (pivot A d)).eval (γ^j.val) = 0 := by
  have hh (h : Fin w) :
      (poly (A (some h)) * (poly (dilate γ h.val P) - poly (dilate γ h.val Q))).coeff
        (d.val+j.val) =
      (P j-Q j) * (pivot A d h * (γ^j.val)^h.val) := by
    rw [first_product]
    · rw [at_coeff,coeff_sub,at_coeff,at_coeff,dilate,dilate,pivot]
      ring
    · intro k hk
      let t : Fin (D+1) := ⟨k,hk.trans d.isLt⟩
      exact (at_coeff (A (some h)) t).trans (congrFun (hd t hk) h)
    · intro i hi
      let t : Fin K := ⟨i,hi.trans j.isLt⟩
      rw [coeff_sub,sub_eq_zero]
      exact (at_coeff (dilate γ h.val P) t).trans
        ((show dilate γ h.val P t = dilate γ h.val Q t by rw [dilate,dilate,hj t hi]).trans
          (at_coeff (dilate γ h.val Q) t).symm)
  have he := hp.trans hq.symm
  rw [equation,equation,add_left_cancel_iff,← sub_eq_zero,← sum_sub_distrib] at he
  simp_rw [← mul_sub] at he
  have hc := congrArg (fun p : F[X] => p.coeff (d.val+j.val)) he
  simp only [finsetSum_coeff,hh,← mul_sum,coeff_zero] at hc
  rw [eval_poly]
  exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hne)

open Lean in
run_cmd do
  for n in #[``first_product, ``pivot, ``pivot_exists, ``exceptional] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
end
