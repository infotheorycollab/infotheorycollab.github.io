import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroUnion

/-! Theorem 3(2). Joint selection of a rectangular key by message book.
A union bound pays for receiver success at every key before pruning. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

variable {w : ℕ}

def fixedKeyEmpirical (W : DMC Bool Z) (X : Fin K → Fin M → ShellWord n w)
    (z : Fin n → Z) :=
  (∑ i : Fin K × Fin M, shellMLLaw W (X i.1 i.2) z) / (K*M : ℕ)

theorem fixedKey_select (B : DMC Bool Y) (W : DMC Bool Z)
    (hw : w ≤ n) (S : ShellWord n w) (hW : ∀ z, 0 < W.trans false z)
    (hM : 0 < M) (hK : 0 < K) {ε : ℝ} (hfail : K * shellMLFailure B ε n w M ≤ 1/2) (T : ℝ) :
    ∃ X : Fin K → Fin M → ShellWord n w, (∀ k, MLGood B ε (X k)) ∧
      finiteTV (fixedKeyEmpirical W X) (binaryShell (dmcRow W false) (dmcRow W true) hw).pmf ≤
      3 * (multiDeletedMass (dmcRow W false) (keylessRows W S) T + √(exp T / (K*M : ℕ)) / 2) := by
  let A := Fin M → ShellWord n w
  let U := Fin K → A
  letI : Nonempty A := ⟨fun _ => S⟩
  let F := binaryShell (dmcRow W false) (dmcRow W true) hw
  let L := multiDeletedMass (dmcRow W false) (keylessRows W S) T + √(exp T / (K*M : ℕ)) / 2
  let g := fun X : U => finiteTV (fixedKeyEmpirical W X) F.pmf
  let b := fun X : A => if ¬ MLGood B ε X then (1:ℝ) else 0
  have hl : 0 < L := by
    apply add_pos_of_nonneg_of_pos _ (by positivity)
    refine sum_nonneg fun z _ => ?_
    split <;> first | exact ProbDist.nonneg _ _ | exact le_rfl
  have hmean (k : Fin K) : (∑ X : U, b (X k)) / Fintype.card U = shellMLFailure B ε n w M := by
    have hu (X : U) : (iidDist ProbDist.uniform K).pmf X =
        1 / (Fintype.card U:ℝ) := by simp [U,iidDist, ProbDist.uniform]
    have h := iidDist_sum_coord ProbDist.uniform b k
    simp_rw [hu] at h
    have hh : (∑ X : U, b (X k)) / Fintype.card U = (∑ a, b a) / Fintype.card A := by
      simpa only [ProbDist.uniform,one_div,inv_mul_eq_div,← sum_div] using h
    rw [hh]
    simp only [b,← sum_filter,sum_const,nsmul_eq_mul,mul_one,shellMLFailure,A]
  have hb : (∑ X : U, ∑ k, b (X k)) / Fintype.card U ≤ 1/2 := by
    rw [sum_comm,sum_div]
    simpa only [hmean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (show (∑ _ : Fin K, shellMLFailure B ε n w M) ≤ 1/2 by simpa using hfail)
  have hg : (∑ X, g X) / Fintype.card U ≤ L := by
    let e := (Equiv.curry (Fin K) (Fin M) (ShellWord n w)).symm.trans
      (finProdFinEquiv.arrowCongr (Equiv.refl _))
    apply le_trans _ (keylessBook_covering W hw S hW T (Nat.mul_pos hK hM))
    apply le_of_eq
    rw [Fintype.card_congr e]
    congr 1
    refine Fintype.sum_equiv e _ _ fun X => ?_
    have h : fixedKeyEmpirical W X = keylessEmpirical W (e X) := by
      funext z
      unfold fixedKeyEmpirical keylessEmpirical
      congr 1
      refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
      have he : e X (finProdFinEquiv p) = X p.1 p.2 := by
        change Function.uncurry X (finProdFinEquiv.symm (finProdFinEquiv p)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      rw [he]
    unfold g
    rw [h]
  by_contra! hc
  have h (X : U) : 3*L ≤ g X + 3*L*(∑ k, b (X k)) := by
    have hn (k) : 0 ≤ b (X k) := by unfold b; split <;> norm_num
    by_cases hh : ∀ k, MLGood B ε (X k)
    · exact (hc X hh).le.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (sum_nonneg fun k _ => hn k)))
    push Not at hh
    obtain ⟨k,hk⟩ := hh
    have h0 : 0 ≤ g X := by unfold g finiteTV; positivity
    have h1 : 1 ≤ ∑ i, b (X i) :=
      (show b (X k) = 1 from ite_eq_left hk).symm.le.trans
        (single_le_sum (fun i _ => hn i) (mem_univ k))
    linarith only [h0,mul_le_mul_of_nonneg_left h1 hl.le]
  have hs := sum_le_sum (s := univ) (fun X _ => h X)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hs
  have hA : 0 < (Fintype.card U:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := (div_le_iff₀ hA).mp hb
  have h2 := (div_le_iff₀ hA).mp hg
  linarith only [hs,h2,mul_le_mul_of_nonneg_left h1 hl.le,mul_pos hA hl]

end
open Lean in
run_cmd do
  for decl in [``fixedKeyEmpirical,
      ``fixedKey_select] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
