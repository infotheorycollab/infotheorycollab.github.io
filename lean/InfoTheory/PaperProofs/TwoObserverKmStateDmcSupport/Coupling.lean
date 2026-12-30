import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.CouplingSplit

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Coupling
open ShearerGibbsStability InfoTheory.Known.Operational
variable {G B : Type} [Fintype G] [Fintype B] {n : ℕ}

lemma zero_product (ν : ProbDist G) (P : ProbDist (Input G B 0)) :
    (iidDist ν 0).prod P.snd = P := by
  refine probDist_eq_of_pmf fun z => ?_
  change (∏ i : Fin 0, ν.pmf (z.1 i)) * (∑ x, P.pmf (x,z.2)) = _
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique]
  rw [Subsingleton.elim (default : Fin 0 → G) z.1]

/-- Keep the side variable exactly fixed while replacing the entire noise
word by an independent copy. No independence from the side variable is
assumed on the input. -/
theorem transport (ν : ProbDist G) (P : ProbDist (Input G B n))
    (hp : P.fst = iidDist ν n) :
    ∃ J : ProbDist (Input G B n × Input G B n),
      J.fst = P ∧ J.snd = (iidDist ν n).prod P.snd ∧
      (∀ x y, J.pmf (x,y) ≠ 0 → x.2 = y.2) ∧
      mean J (fun p => hammingCount p.1.1 p.2.1) ≤
        Real.sqrt (n * (Real.log 2 * mutualInfo P / 2)) := by
  induction n with
  | zero =>
    rw [zero_product]
    refine ⟨P.map (fun x => (x,x)),?_,?_,?_,?_⟩
    · rw [← map_fst_eq_fst,map_comp_eq]
      exact probDist_eq_of_pmf (map_equiv_pmf P (Equiv.refl _))
    · rw [← map_snd_eq_snd,map_comp_eq]
      exact probDist_eq_of_pmf (map_equiv_pmf P (Equiv.refl _))
    · intro x y h
      by_contra hn
      apply h
      apply Finset.sum_eq_zero
      intro t _
      exact ite_eq_right (by intro e; cases e; exact hn rfl)
    simp [hammingCount, mean]
  | succ k ih =>
    let Q := P.map split
    obtain ⟨h1,h2,h3,h4⟩ := split_facts ν P hp
    obtain ⟨R, hRf, hRs, hfix, hR⟩ := ih Q.snd h2
    let L := liftCoupling Q R
    let E := Equiv.prodCongr (@split G B k).symm (@split G B k).symm
    have hf : (L.map E).fst = P := by
      rw [← map_fst_eq_fst, map_comp_eq]
      change L.map (split.symm ∘ Prod.fst) = P
      rw [← map_comp_eq, map_fst_eq_fst, liftCoupling_fst Q R hRf]
      simp only [Q, map_comp_eq, Function.comp_def, Equiv.symm_apply_apply]
      exact (map_equiv_pmf P (Equiv.refl _) ·) |> probDist_eq_of_pmf
    have hs : (L.map E).snd = (iidDist ν (k+1)).prod P.snd := by
      rw [← map_snd_eq_snd, map_comp_eq]
      change L.map (split.symm ∘ Prod.snd) = _
      change Q.fst = ν at h1
      change Q.snd.snd = P.snd at h3
      rw [← map_comp_eq, map_snd_eq_snd, liftCoupling_snd, hRs, h1, h3, ← split_ref]
      simp only [map_comp_eq, Function.comp_def, Equiv.symm_apply_apply]
      exact (map_equiv_pmf _ (Equiv.refl _) ·) |> probDist_eq_of_pmf
    refine ⟨L.map E,hf,hs,?_,?_⟩
    · intro x y h
      rw [map_equiv_pmf] at h
      exact lift_fixed Q R Prod.snd hfix (split x) (split y) h
    rw [mean_map]
    have he (z : (G × Input G B k) × (G × Input G B k)) :
        hammingCount (E z).1.1 (E z).2.1 =
          mismatch z.1.1 z.2.1 + hammingCount z.1.2.1 z.2.2.1 := by
      unfold hammingCount
      rw [Fin.sum_univ_succ]
      simp [E, split, first]
    simp_rw [Function.comp_def, he]
    rw [liftCoupling_mean Q R (fun p => hammingCount p.1.1 p.2.1) hRf,h4]
    have ht := mutualInfo_nonneg Q.snd
    have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    calc
      _ ≤ Real.sqrt (Real.log 2 * mutualInfo Q / 2) +
          Real.sqrt (k * (Real.log 2 * mutualInfo Q.snd / 2)) :=
        add_le_add (mean_conditional_tv_le Q) hR
      _ ≤ Real.sqrt ((k + 1) * ((Real.log 2 * mutualInfo Q / 2) +
          (Real.log 2 * mutualInfo Q.snd / 2))) :=
        sqrt_join k _ _ (Nat.cast_nonneg _) (by have := mutualInfo_nonneg Q; positivity)
          (by positivity)
      _ = _ := by unfold Q; push_cast; congr 1; ring

end Coupling

open Lean in
run_cmd do
  for n in #[``Coupling.transport] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
