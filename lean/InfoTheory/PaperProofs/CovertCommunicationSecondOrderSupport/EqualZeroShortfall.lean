import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroUnion

/-! Theorem 3(2). A nonvanishing miss probability for a single union test
forces a finite lower bound on the key size. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem fixedKey_mass {I Ω : Type*} [Fintype I] [Nonempty I] [Fintype Ω]
    (Q : I → ProbDist Ω) (S : Finset Ω) :
    eventMass (mixtureDist ProbDist.uniform Q) S =
      (∑ i, eventMass (Q i) S) / Fintype.card I := by
  unfold eventMass
  simp only [mixtureDist,ProbDist.uniform]
  rw [sum_comm]
  simp_rw [← mul_sum,one_div,inv_mul_eq_div]

theorem equalZero_shortfall (B : DMC Bool Y) (W : DMC Bool Z)
    (hw : ∀ z, 0 < W.trans false z) (hv : binaryVariance W = 0)
    (he : klNats (dmcRow W true) (dmcRow W false) = klNats (dmcRow B true) (dmcRow B false))
    {ε d p : ℝ} (hb : WeightShortfallConverse B ε) (hp : 0 < p) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    ∃ C : ℝ, ∀ {n M K : ℕ} {cover : ProbDist (Fin n → Z) → Prop},
      fixedKeyMeasure B W ε n cover M K →
      (∀ R, cover R → ∀ S, eventMass (iidDist (dmcRow W false) n) S ≤ exp (-d) →
        p ≤ 1 - eventMass R S) →
      ∀ x : ℝ, 1 ≤ x → log M = binaryRate D (binaryVariance B) ε x →
        D * x ≤ log K + log M + C := by
  intro D
  obtain ⟨hD,c,hc,hs⟩ := hb
  have hpos : 0 < D := by change 0 < D / 2 at hD; linarith
  refine ⟨d + (D * (c / (D / 2))) / p, ?_⟩
  rintro n M K cover ⟨hM,hK,enc,dec,herr,hcov⟩ ht x hx hlog
  let : Nonempty (Fin K × Fin M) := ⟨⟨⟨0,hK⟩,⟨0,hM⟩⟩⟩
  let I := Fin K × Fin M
  let X : I → Fin n → Bool := fun i => enc i.1 i.2
  let Q := fun i => dmcRow (W.power n) (X i)
  let N := iidDist (dmcRow W false) n
  let S := likelihoodUnion Q N d
  let L := log K + log M + d
  have hkm : 0 < (K:ℝ)*M := by positivity
  have hl : log (Fintype.card I) + d = L := by
    simp [I,L,Real.log_mul (Nat.cast_pos.mpr hK).ne' (Nat.cast_pos.mpr hM).ne']
  have hs' := (hs hM hK enc dec herr x hx hlog).2
  have hmiss := ht _ hcov S (likelihoodUnion_null_bound Q N d)
  change p ≤ 1 - eventMass (mixtureDist ProbDist.uniform Q) S at hmiss
  rw [fixedKey_mass] at hmiss
  simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hmiss
  have hpoint (i : I) : (D*x-L) * (1-eventMass (Q i) S) ≤
      D * max (x - (binaryWeight (X i):ℝ)) 0 := by
    by_cases hi : L < D * (binaryWeight (X i):ℝ)
    · have ha : eventMass (Q i) S = 1 :=
        equalZero_union W hw hv X d i (by rw [hl,he]; exact hi)
      rw [ha,sub_self,mul_zero]
      exact mul_nonneg hpos.le (le_max_right _ _)
    have ha : 0 ≤ eventMass (Q i) S := sum_nonneg fun z _ => (Q i).nonneg z
    have h1 : eventMass (Q i) S ≤ 1 := by
      rw [← (Q i).sum_one]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => (Q i).nonneg z)
    apply le_trans (b := D * max (x - (binaryWeight (X i):ℝ)) 0 * (1-eventMass (Q i) S))
    · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h1)
      linarith only [not_lt.mp hi,mul_le_mul_of_nonneg_left
        (le_max_left (x - (binaryWeight (X i):ℝ)) 0) hpos.le]
    exact mul_le_of_le_one_right (mul_nonneg hpos.le (le_max_right _ _)) (by linarith)
  have hall := sum_le_sum (s := univ) fun i _ => hpoint i
  rw [← mul_sum,← mul_sum,sum_sub_distrib] at hall
  simp only [sum_const,card_univ,I,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,mul_one,Fintype.sum_prod_type,X] at hall
  rw [show (∑ i : I, eventMass (Q i) S) = ∑ s, ∑ m, eventMass (Q (s,m)) S
    from Fintype.sum_prod_type _] at hmiss
  have hco : 0 ≤ D * (c / (D / 2)) / p := by positivity
  suffices D*x - L ≤ D * (c / (D / 2)) / p by unfold L at this; linarith
  by_cases hn : D*x - L ≤ 0
  · exact hn.trans hco
  apply (le_div_iff₀ hp).mpr
  apply (mul_le_mul_of_nonneg_left hmiss (le_of_not_ge hn)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs' hpos.le)
  rw [← mul_div_assoc,le_div_iff₀ hkm,mul_assoc,sub_mul (1:ℝ),one_mul,div_mul_cancel₀ _ hkm.ne']
  exact hall

end
open Lean in
run_cmd do
  for decl in [``fixedKey_mass,
      ``equalZero_shortfall] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
