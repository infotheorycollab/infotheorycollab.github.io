import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FixedKeyBook

/-! Pruning at a common message count for all keys under maximal error. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

variable {w : ℕ}

theorem fixedKey_prune (B : DMC Bool Y) (W : DMC Bool Z)
    {ε a : ℝ} {F : ProbDist (Fin n → Z)} (hM : 0 < M) (hK : 0 < K)
    {X : Fin K → Fin M → ShellWord n w}
    (h : ∀ k, MLGood B ε (X k)) (htv : finiteTV (fixedKeyEmpirical W X) F.pmf ≤ a) :
    ∃ m : ℕ, (M:ℝ) - √M ≤ m ∧ m ≤ M ∧
      fixedKeyMeasure B W ε n (fun R => finiteTV R.pmf F.pmf ≤ a + 1/√M) m K := by
  have hh (k : Fin K) : ∃ S : Finset (Fin M), S.Nonempty ∧ (M:ℝ)-√M ≤ S.card ∧
      ∃ d : (Fin n → Y) → ↥S,
        ∀ m : ↥S, (∑ z, if d z ≠ m then shellMLLaw B (X k m.val) z else 0) ≤ ε := by
    obtain ⟨S,h₁,h₂,d,_,he⟩ := h k
    exact ⟨S,h₁,h₂,d,he⟩
  choose S hS hs d hd using hh
  letI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  obtain ⟨k,_,hk⟩ := exists_min_image univ (fun j => (S j).card) univ_nonempty
  let m := (S k).card
  have hm : 0 < m := (hS k).card_pos
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let e (j : Fin K) : Fin m ↪ ↥(S j) :=
    (Fin.castLEEmb (hk j (mem_univ _))).trans (S j).equivFin.symm.toEmbedding
  let i : Fin K × Fin m ↪ Fin K × Fin M := ⟨fun p => (p.1,(e p.1 p.2).val),by
    rintro ⟨k,r⟩ ⟨l,s⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((e _).injective (Subtype.ext he))⟩
  let enc := fun j r t => decide (t ∈ (X j (e j r).val).val)
  let dec := fun j z => Function.invFun (e j) (d j z)
  refine ⟨m,hs k,by simpa [m] using card_le_univ (S k),hm,hK,enc,dec,?_,?_⟩
  · intro j r
    refine le_trans ?_ (hd j (e j r))
    refine sum_le_sum fun z _ => ?_
    by_cases he : d j z = e j r
    · simp only [dec,he,Function.leftInverse_invFun (e j).injective r,ne_eq,not_true_eq_false,ite_false,le_refl]
    rw [ite_eq_left he]
    split
    · exact le_rfl
    · exact (B.power n).nonneg _ _
  let Q := fun p : Fin K × Fin M =>
    dmcRow (W.power n) (fun t => decide (t ∈ (X p.1 p.2).val))
  let R := codebookWardenLaw W ProbDist.uniform (Function.uncurry enc)
  have hR : R.pmf = fun z => (∑ j, (Q (i j)).pmf z) / Fintype.card (Fin K × Fin m) := by
    funext z
    simp only [R,codebookWardenLaw,mixtureDist,ProbDist.uniform]
    rw [← mul_sum,one_div,inv_mul_eq_div]
    rfl
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hcost : finiteTV R.pmf (fixedKeyEmpirical W X) ≤ 1 / √M := by
    have hu := embeddedWarden_tv Q i
    rw [hR]
    simp only [Fintype.card_prod,Fintype.card_fin] at hu ⊢
    refine hu.trans ?_
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_pos.mpr hK).ne']
    have hl := div_le_div_of_nonneg_right (show (M:ℝ)-√M ≤ m from hs k) hp.le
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
  for decl in [``fixedKey_prune] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
