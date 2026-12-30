import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookShell
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FixedKeyPrune

/-! Joint selection with a general nonnegative cost. A single rectangular
book is used for all keys and the empirical warden law. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

variable {w : ℕ}

theorem fixedKey_cost_select (B : DMC Bool Y) (W : DMC Bool Z)
    (hM : 0 < M) (hK : 0 < K) {ε T : ℝ} (hT : 0 < T)
    (hw : w ≤ n) (g : ProbDist (Fin n → Z) → ℝ) (hg : ∀ R, 0 ≤ g R)
    (hcost : (∑ X : Fin (K*M) → ShellWord n w, g (klBook_raw W (Nat.mul_pos hK hM) X)) /
      Fintype.card (Fin (K*M) → ShellWord n w) + T*(K * shellMLFailure B ε n w M) < T) :
    ∃ X : Fin K → Fin M → ShellWord n w, (∀ k, MLGood B ε (X k)) ∧
      ∃ R : ProbDist (Fin n → Z), R.pmf = fixedKeyEmpirical W X ∧ g R ≤ T := by
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr
    (show w ≤ (univ : Finset (Fin n)).card by simpa using hw)
  let A := Fin M → ShellWord n w
  let U := Fin K → A
  letI : Nonempty A := ⟨fun _ => ⟨S,hS⟩⟩
  let e := (Equiv.curry (Fin K) (Fin M) (ShellWord n w)).symm.trans
    (finProdFinEquiv.arrowCongr (Equiv.refl _))
  let R := fun X : U => klBook_raw W (Nat.mul_pos hK hM) (e X)
  let bad := fun X : A => if ¬ MLGood B ε X then (1:ℝ) else 0
  have hmean (k : Fin K) : (∑ X : U, bad (X k)) / Fintype.card U = shellMLFailure B ε n w M := by
    have hu (X : U) : (iidDist ProbDist.uniform K).pmf X =
        1 / (Fintype.card U:ℝ) := by simp [U,iidDist, ProbDist.uniform]
    have h := iidDist_sum_coord ProbDist.uniform bad k
    simp_rw [hu] at h
    have hh : (∑ X : U, bad (X k)) / Fintype.card U = (∑ a, bad a) / Fintype.card A := by
      simpa only [ProbDist.uniform,one_div,inv_mul_eq_div,← sum_div] using h
    rw [hh]
    simp only [bad,← sum_filter,sum_const,nsmul_eq_mul,mul_one,shellMLFailure,A]
  have hfail : (∑ X : U, ∑ k, bad (X k)) / Fintype.card U = K * shellMLFailure B ε n w M := by
    rw [sum_comm,sum_div]
    simp only [hmean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh : (∑ X : U, (g (R X) + T*(∑ k, bad (X k)))) < ∑ _ : U, T := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm _ T,← div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
      sum_add_distrib,← mul_sum,add_div,mul_div_assoc,hfail,Fintype.card_congr e]
    rw [← Equiv.sum_comp e (fun X => g (klBook_raw W (Nat.mul_pos hK hM) X))] at hcost
    exact hcost
  obtain ⟨X,_,hX⟩ := exists_lt_of_sum_lt hh
  have hn (k) : 0 ≤ bad (X k) := by unfold bad; split <;> norm_num
  refine ⟨X,?_,R X,?_,(le_add_of_nonneg_right
    (mul_nonneg hT.le (sum_nonneg fun k _ => hn k))).trans hX.le⟩
  · intro k
    by_contra hk
    have h1 : 1 ≤ ∑ i, bad (X i) :=
      (show bad (X k) = 1 from ite_eq_left hk).symm.le.trans
        (single_le_sum (fun i _ => hn i) (mem_univ k))
    linarith only [hg (R X),hX,mul_le_mul_of_nonneg_left h1 hT.le]
  · funext z
    simp only [R,klBook_raw,mixtureDist,ProbDist.uniform,Fintype.card_fin,fixedKeyEmpirical]
    rw [← mul_sum,one_div,inv_mul_eq_div]
    congr 1
    symm
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    have he : e X (finProdFinEquiv p) = X p.1 p.2 := by
      change Function.uncurry X (finProdFinEquiv.symm (finProdFinEquiv p)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [he]
    rfl

theorem klBook_prune (B : DMC Bool Y) (W : DMC Bool Z)
    (hw : ∀ z, 0 < W.trans false z) (hM : 0 < M) (hK : 0 < K)
    {ε T : ℝ} (hT : 0 < T) (hwn : w ≤ n)
    (hcost : (∑ X : Fin (K*M) → ShellWord n w, klNats
        (klBook_raw W (Nat.mul_pos hK hM) X) (iidDist (dmcRow W false) n)) /
      Fintype.card (Fin (K*M) → ShellWord n w) + T*(K * shellMLFailure B ε n w M) < T) :
    ∃ m : ℕ, (M:ℝ)-√M ≤ m ∧ m ≤ M ∧
      fixedKeyMeasure B W ε n (fun P => ∃ R : ProbDist (Fin n → Z),
        klNats R (iidDist (dmcRow W false) n) ≤ T ∧ finiteTV P.pmf R.pmf ≤ 1/√M) m K := by
  let N := iidDist (dmcRow W false) n
  have hN (z) : 0 < N.pmf z := prod_pos (s := univ) fun i _ => hw (z i)
  have hg (R : ProbDist (Fin n → Z)) : 0 ≤ klNats R N :=
    mul_nonneg (Real.log_nonneg (by norm_num))
      (klDivergence_nonneg _ _ (fun z hz => ((hN z).ne' hz).elim))
  obtain ⟨X,hg',R,hR,hr⟩ := fixedKey_cost_select B W hM hK hT hwn _ hg hcost
  have htv : finiteTV (fixedKeyEmpirical W X) R.pmf ≤ 0 := by simp [hR,finiteTV]
  obtain ⟨m,hm,hm',h1,h2,enc,dec,herr,htv'⟩ := fixedKey_prune B W hM hK hg' htv
  exact ⟨m,hm,hm',h1,h2,enc,dec,herr,R,hr,by simpa only [zero_add] using htv'⟩

end
open Lean in
run_cmd do
  for decl in [``fixedKey_cost_select,
      ``klBook_prune] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
