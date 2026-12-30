import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Channel

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}

abbrev Word (G : Type) (n : ℕ) := Fin n → G

def observed (x z t : Word G n) : Word (G × G × G) n :=
  fun i => (t i + z i, t i, x i + z i)

/-- Push the product transition sum through the coordinatewise sampling
map. This allows arbitrary tests of the two complete observation words. -/
theorem block_expectation (ν : ProbDist G) (x : Word G n) (f : Word (G × G × G) n → ℝ) :
    (∑ y, (∏ i, (km ν).trans (x i) (y i)) * f y) =
      ∑ z, ∑ t, (iidDist ν n).pmf z *
        (ProbDist.uniform : ProbDist (Word G n)).pmf t * f (observed x z t) := by
  let P := ν.prod (ProbDist.uniform : ProbDist G)
  let out (i : Fin n) (zt : G × G) := (zt.2 + zt.1, zt.2, x i + zt.1)
  let T (w : Word (G × G) n) := fun i => out i (w i)
  have hm (y : Word (G × G × G) n) : (∏ i, (km ν).trans (x i) (y i)) =
      ∑ w, if T w = y then ∏ i, P.pmf (w i) else 0 := by
    change (∏ i, ∑ zt, @ite ℝ (out i zt = y i) (Classical.propDecidable _) (P.pmf zt) 0) = _
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : T w = y
    · subst y
      simp [T]
    rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simp_rw [hm, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs (w : Word (G × G) n) :
      (∑ y, (if T w = y then ∏ i, P.pmf (w i) else 0) * f y) =
      (∏ i, P.pmf (w i)) * f (T w) := by simp [ite_mul]
  simp_rw [hs]
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => G) (fun _ => G)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  change (∏ i, ν.pmf (z i) * (1 / (Fintype.card G : ℝ))) * f (observed x z t) = _
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, iidDist, ProbDist.uniform, Word, Fintype.card_fun, Nat.cast_pow,
    one_div, inv_pow]

open Lean in
run_cmd do
  for n in #[``block_expectation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
