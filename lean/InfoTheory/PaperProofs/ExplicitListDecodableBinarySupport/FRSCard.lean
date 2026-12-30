import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRSPivot
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {K W N w ℓ D : ℕ} {r η : ℝ}

/-- The exceptional coefficients determine every solution. This handles an
inconsistent equation by a vacuous projection onto the empty set. -/
theorem projection [Fintype F] {γ : F}
    (hγ : Function.Injective (fun i : Fin (W*N) => γ^i.val))
    (hk : K ≤ W*N) (hw : 0 < w) {A : Coeff F w D} (ha : A ≠ 0) :
    ∃ J : Finset (Fin K), J.card ≤ w-1 ∧
      Function.Injective (fun P : candidates γ A K => fun i : J => P.val i.val) := by
  let C := candidates γ A K
  have hzero (x : C) : equation γ A x.val = 0 := (mem_filter.mp x.property).2
  by_cases hc : C.Nonempty
  · obtain ⟨p,hp⟩ := hc
    obtain ⟨d,hd,hm⟩ := pivot_exists ha (hzero ⟨p,hp⟩)
    let J := univ.filter (fun i : Fin K => (poly (pivot A d)).eval (γ^i.val) = 0)
    have hj : J.card ≤ w-1 := by
      by_contra! hlt
      have hi : Function.Injective (fun i : J => γ^i.val.val) := by
        intro i j he
        have h := hγ (a₁:=Fin.castLE hk i.val) (a₂:=Fin.castLE hk j.val) he
        exact Subtype.ext (Fin.ext (congrArg (@Fin.val (W*N)) h))
      have h := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (poly (pivot A d)) hi
        (fun i => (mem_filter.mp i.property).2)
        (by rw [Fintype.card_coe]; have := deg_poly (pivot A d) hw; omega)
      exact hd (poly_inj (h.trans (show (0:F[X]) = poly (0 : Fin w → F) by simp [poly])))
    refine ⟨J,hj,?_⟩
    intro x y he
    apply Subtype.ext
    by_contra hne
    let T := univ.filter (fun i : Fin K => x.val i ≠ y.val i)
    have ht : T.Nonempty := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let j := T.min' ht
    have hdiff : x.val j ≠ y.val j := (mem_filter.mp (min'_mem T ht)).2
    have hsame (i : Fin K) (hi : i < j) : x.val i = y.val i := by
      by_contra hv
      exact hi.not_ge (min'_le T i (mem_filter.mpr ⟨mem_univ _,hv⟩))
    have hmem : j ∈ J := mem_filter.mpr ⟨mem_univ _, exceptional hm (hzero x) (hzero y) hdiff hsame⟩
    exact hdiff (congrFun he ⟨j,hmem⟩)
  · exact ⟨∅,by simp,fun x _ _ => False.elim (hc ⟨x.val,x.property⟩)⟩

theorem candidate_card [Fintype F] {γ : F}
    (hγ : Function.Injective (fun i : Fin (W*N) => γ^i.val))
    (hk : K ≤ W*N) (hw : 0 < w) {A : Coeff F w D} (ha : A ≠ 0) :
    (candidates γ A K).card ≤ Fintype.card F^(w-1) := by
  obtain ⟨J,hj,hi⟩ := projection hγ hk hw ha
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc.trans (Nat.pow_le_pow_right Fintype.card_pos hj)

open Lean in
run_cmd do
  for n in #[``projection, ``candidate_card] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
end
