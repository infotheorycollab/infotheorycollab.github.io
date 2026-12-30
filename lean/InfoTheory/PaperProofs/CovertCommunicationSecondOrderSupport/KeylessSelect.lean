import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessDeleted
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedTransfer
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PrunedWardenTV

/-! Theorem 2(2). Joint selection followed by ML restriction on at
least M - √M indices. The encoder law uses the retained indices exactly. -/
open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n w M : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]


theorem keyless_select (B : DMC Bool Y) (W : DMC Bool Z)
    (hw : w ≤ n) (S : ShellWord n w) (hW : ∀ z, 0 < W.trans false z)
    (hM : 0 < M) {ε : ℝ} (hfail : shellMLFailure B ε n w M ≤ 1/2) (T : ℝ) :
    ∃ X : Fin M → ShellWord n w, MLGood B ε X ∧
      finiteTV (keylessEmpirical W X) (binaryShell (dmcRow W false) (dmcRow W true) hw).pmf ≤
      3 * (multiDeletedMass (dmcRow W false) (keylessRows W S) T + √(exp T / M) / 2) := by
  let A := Fin M → ShellWord n w
  letI : Nonempty A := ⟨fun _ => S⟩
  let F := binaryShell (dmcRow W false) (dmcRow W true) hw
  let L := multiDeletedMass (dmcRow W false) (keylessRows W S) T + √(exp T / M) / 2
  let g := fun X : A => finiteTV (keylessEmpirical W X) F.pmf
  let b := fun X : A => if ¬ MLGood B ε X then (1:ℝ) else 0
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hl : 0 < L := by
    apply add_pos_of_nonneg_of_pos _ (by positivity)
    refine sum_nonneg fun z _ => ?_
    split <;> first | exact ProbDist.nonneg _ _ | exact le_rfl
  have hb : (∑ X, b X) / Fintype.card A ≤ 1/2 := by
    simpa only [b,← sum_filter,sum_const,nsmul_eq_mul,mul_one,shellMLFailure,A] using hfail
  have hg : (∑ X, g X) / Fintype.card A ≤ L := keylessBook_covering W hw S hW T hM
  by_contra! hc
  have h (X : A) : 3*L ≤ g X + 3*L*b X := by
    by_cases hh : MLGood B ε X
    · simp only [b,not_true_eq_false,hh,ite_false,mul_zero,add_zero]
      exact (hc X hh).le
    have h0 : 0 ≤ g X := by unfold g finiteTV; positivity
    rw [show b X = 1 from ite_eq_left hh,mul_one]
    exact le_add_of_nonneg_left h0
  have hs := sum_le_sum (s := univ) (fun X _ => h X)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hs
  have hA : 0 < (Fintype.card A:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := (div_le_iff₀ hA).mp hb
  have h2 := (div_le_iff₀ hA).mp hg
  linarith only [hs,h2,mul_le_mul_of_nonneg_left h1 hl.le,mul_pos hA hl]

/-- Operational message count for a single key. -/
def KeylessMeasure (B : DMC Bool Y) (W : DMC Bool Z) (ε : ℝ) (n : ℕ)
    (cover : ProbDist (Fin n → Z) → Prop) (M : ℕ) : Prop :=
  ∃ (hM : 0 < M) (enc : Fin M → Fin n → Bool) (dec : (Fin n → Y) → Fin M),
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    (∀ m, (∑ y, if dec y ≠ m then (B.power n).trans (enc m) y else 0) ≤ ε) ∧
    cover (codebookWardenLaw W ProbDist.uniform enc)

theorem KeylessMeasure.keyed {B : DMC Bool Y} {W : DMC Bool Z} {ε : ℝ}
    {cover : ProbDist (Fin n → Z) → Prop} (h : KeylessMeasure B W ε n cover M) :
    KeyedMeasure B W ε n cover M := by
  obtain ⟨hM,enc,dec,herr,hcov⟩ := h
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  refine ⟨hM,1,by decide,fun _ => enc,fun _ => dec,fun _ => herr,?_⟩
  have he : codebookWardenLaw W ProbDist.uniform (fun p : Fin 1 × Fin M => enc p.2) =
      codebookWardenLaw W ProbDist.uniform enc := by
    have hext (P Q : ProbDist (Fin n → Z)) (h : P.pmf = Q.pmf) : P = Q := by
      cases P; cases Q; congr
    apply hext
    funext z
    simp [codebookWardenLaw,mixtureDist,ProbDist.uniform,Fintype.sum_prod_type]
  exact he.symm ▸ hcov


end
open Lean in
run_cmd do
  for decl in [``keyless_select,
      ``KeylessMeasure,
      ``KeylessMeasure.keyed] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

