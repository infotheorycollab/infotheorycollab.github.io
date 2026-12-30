import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRSFiber
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRSInterpolate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {K W N w ℓ D : ℕ} {r η : ℝ}

def dilate (γ : F) (h : ℕ) (P : Fin K → F) (j : Fin K) := P j * (γ^j.val)^h

def equation (γ : F) (A : Coeff F w D) (P : Fin K → F) : F[X] :=
  poly (A none) + ∑ h : Fin w, poly (A (some h)) * poly (dilate γ h.val P)

lemma eval_dilate (γ : F) (h n : ℕ) (P : Fin K → F) :
    (poly (dilate γ h P)).eval (γ^n) = (poly P).eval (γ^(n+h)) := by
  rw [eval_poly,eval_poly]
  refine sum_congr rfl fun i _ => ?_
  rw [dilate, pow_add, mul_pow, mul_assoc, mul_comm ((γ^i.val)^h),
    ← pow_mul γ i.val h, Nat.mul_comm i.val h, pow_mul γ h i.val]

lemma equation_small (γ : F) (A : Coeff F w D) (P : Fin K → F) (hk : 0 < K) :
    (equation γ A P).natDegree < D+K := by
  have ha (i : Option (Fin w)) := deg_poly (A i) (Nat.succ_pos D)
  unfold equation
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt
  · exact (ha none).trans_le (by omega)
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=D+K-1) ?_) (by omega)
  intro i _
  exact (natDegree_mul_le).trans (by have := ha (some i); have := deg_poly (dilate γ i.val P) hk; omega)

lemma vanishes {γ : F} (hγ : Function.Injective (fun i : Fin (W*N) => γ^i.val))
    {A : Coeff F w D} {S : Fin N → Finset (Fin W → F)} {hw : w ≤ W}
    (hfit : Fits γ A S hw) (hw₀ : 0 < w) (hk : 0 < K) (P : Fin K → F)
    (hn : D+K ≤ Pass.agree (folded γ K W N P) S * (W-w+1)) :
    equation γ A P = 0 := by
  let I := univ.filter fun i => folded γ K W N P i ∈ S i
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (grid_inj hγ I
    (show W-w+1 ≤ W by omega))
  · rintro ⟨i,j⟩
    have hi := hfit i _ (mem_filter.mp i.property).2 j
    simp only [equation, eval_add, eval_finsetSum, eval_mul, eval_dilate]
    simpa only [atWindow,win,folded,← Nat.add_assoc] using hi
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    have hi : I.card = Pass.agree (folded γ K W N P) S := by
      apply congrArg Finset.card; ext i; simp [I]
    rw [hi]
    exact (equation_small γ A P hk).trans_le hn

lemma poly_comb (x y z : Fin K → F) (c : F) :
    poly (x+c • (y-z)) = poly x + c • (poly y - poly z) := by
  simp [poly,map_smul]

lemma equation_comb (γ : F) (A : Coeff F w D) (x y z : Fin K → F) (c : F) :
    equation γ A (x+c • (y-z)) =
      equation γ A x + c • (equation γ A y - equation γ A z) := by
  have he (h : ℕ) : dilate γ h (x+c • (y-z)) =
      dilate γ h x + c • (dilate γ h y - dilate γ h z) := by
    funext j
    simp [dilate,add_mul,mul_assoc,sub_mul]
  simp only [equation,he,poly_comb,mul_add,mul_smul_comm,mul_sub,sum_add_distrib,
    sum_sub_distrib,← Finset.smul_sum,add_sub_add_left_eq_sub,add_assoc]

def candidates [Fintype F] (γ : F) (A : Coeff F w D) (K : ℕ) :=
  (univ : Finset (Fin K → F)).filter (fun x => equation γ A x = 0)

lemma closed_candidates [Fintype F] (γ : F) (A : Coeff F w D) (K : ℕ) :
    Closed (candidates γ A K) := by
  intro x hx y hy z hz c
  simp only [candidates, mem_filter,mem_univ,true_and] at *
  rw [equation_comb,hx,hy,hz,sub_self,smul_zero,add_zero]

open Lean in
run_cmd do
  for n in #[``dilate, ``equation, ``eval_dilate, ``equation_small, ``vanishes, ``poly_comb, ``equation_comb, ``candidates, ``closed_candidates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
end
