import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessSelect

/-! Theorem 2(2). Reindex surviving messages and count the lost mass
relative to the size of the original book, allowing repeated words. -/
open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n w M : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]


theorem keyless_prune (B : DMC Bool Y) (W : DMC Bool Z)
    {ε a : ℝ} {F : ProbDist (Fin n → Z)} (hM : 0 < M) {X : Fin M → ShellWord n w}
    (h : MLGood B ε X) (htv : finiteTV (keylessEmpirical W X) F.pmf ≤ a) :
    ∃ m : ℕ, (M:ℝ) - √M ≤ m ∧ m ≤ M ∧
      KeylessMeasure B W ε n (fun R => finiteTV R.pmf F.pmf ≤ a + 1/√M) m := by
  obtain ⟨K,hK,hs,d,_,herr⟩ := h
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe K)
  let i : Fin K.card ↪ Fin M := ⟨fun j => (e.symm j).val,
    fun _ _ hh => e.symm.injective (Subtype.ext hh)⟩
  let enc := fun j k => decide (k ∈ (X (i j)).val)
  let dec := fun y => e (d y)
  letI : Nonempty (Fin K.card) := ⟨⟨0,hK.card_pos⟩⟩
  refine ⟨K.card,hs,by simpa using card_le_univ K,hK.card_pos,enc,dec,?_,?_⟩
  · intro j
    simp only [dec,Ne,Equiv.apply_eq_iff_eq_symm_apply]
    exact herr (e.symm j)
  let Q := fun j => dmcRow (W.power n) (fun k => decide (k ∈ (X j).val))
  let R := codebookWardenLaw W ProbDist.uniform enc
  have hR : R.pmf = fun z => (∑ j, (Q (i j)).pmf z) / Fintype.card (Fin K.card) := by
    funext z
    simp only [R,codebookWardenLaw,mixtureDist,ProbDist.uniform]
    rw [← mul_sum,one_div,inv_mul_eq_div]
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hcost : finiteTV R.pmf (keylessEmpirical W X) ≤ 1 / √M := by
    have hu := embeddedWarden_tv Q i
    rw [hR]
    simp only [Fintype.card_fin] at hu ⊢
    refine hu.trans ?_
    have hl := div_le_div_of_nonneg_right (show (M:ℝ)-√M ≤ K.card from hs) hp.le
    rw [sub_div,div_self hp.ne'] at hl
    have he : √M / (M:ℝ) = 1 / √M := by
      rw [div_eq_div_iff hp.ne' (Real.sqrt_pos.mpr hp).ne',Real.mul_self_sqrt hp.le,one_mul]
    rw [he] at hl
    linarith only [hl]
  change finiteTV R.pmf F.pmf ≤ _
  refine le_trans ?_ (add_le_add htv hcost)
  unfold finiteTV
  rw [← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (by norm_num)
  rw [add_comm]
  exact abs_sub_le _ _ _

end
open Lean in
run_cmd do
  for decl in [``keyless_prune] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

