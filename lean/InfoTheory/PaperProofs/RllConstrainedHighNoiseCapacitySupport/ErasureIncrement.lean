import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PastObservation

/-! A new output contributes t times the conditional input entropy to
block information. All finite entropies here are in bits. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known Finset
noncomputable section

variable (S : StationaryInput)

theorem output_snoc {B : Type} [Fintype B] (W : DMC Bool B)
    (n : ℕ) (y : Fin n → B) (z : B) :
    ((W.power (n+1)).joint (S.law (n+1))).snd.pmf (Fin.snoc y z) =
      ∑ b, (inputPast W S n).pmf (b,y) * W.trans b z := by
  classical
  have h := inputPast_test W S n
    (fun p => if p.2 = y then W.trans p.1 z else 0)
  unfold av at h
  rw [Fintype.sum_prod_type] at h
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at h
  rw [h]
  change (∑ x, (S.law (n+1)).pmf x * ∏ i, W.trans (x i) ((Fin.snoc y z : Fin (n+1) → B) i)) = _
  refine sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, dmcRow, DMC.power, front]

variable (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)

lemma scaled_entropy {A : Type} [Fintype A] (Q : ProbDist A) (a : ℝ) (ha : 0 ≤ a) :
    (∑ y, negPLogP (a*Q.pmf y)) = a * shannonEntropy Q + negPLogP a := by
  simp only [negPLogP_mul ha (Q.nonneg _), sum_add_distrib, ← mul_sum, ← sum_mul,
    Q.sum_one, one_mul, shannonEntropy]

theorem erasure_entropy_step (n : ℕ) :
    let W := erasureDmc t ht hu
    let Q := inputPast W S n
    shannonEntropy ((W.power (n+1)).joint (S.law (n+1))).snd =
      binaryEntropy t + (1-t)*shannonEntropy Q.snd + t*shannonEntropy Q := by
  intro W Q
  let Y := ((W.power (n+1)).joint (S.law (n+1))).snd
  have h0 (y : Fin n → Option Bool) :
      Y.pmf (Fin.snoc y none) = (1-t)*Q.snd.pmf y := by
    rw [output_snoc S W]
    change (∑ b, Q.pmf (b,y) * (1-t)) = (1-t)*∑ b, Q.pmf (b,y)
    rw [← sum_mul, mul_comm]
  have h1 (b : Bool) (y : Fin n → Option Bool) :
      Y.pmf (Fin.snoc y (some b)) = t*Q.pmf (b,y) := by
    rw [output_snoc S W, sum_eq_single b]
    · simp [W, erasureDmc, InfoTheory.bec, Q, mul_comm]
    · intro c _ hc
      simp [W, erasureDmc, InfoTheory.bec, hc]
    · simp
  change (∑ y, negPLogP (Y.pmf y)) = _
  rw [← (Fin.snocEquiv fun _ : Fin (n+1) => Option Bool).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fin.snocEquiv_apply, h0, h1]
  have he := scaled_entropy Q t ht
  rw [Fintype.sum_prod_type] at he
  rw [he, scaled_entropy Q.snd _ (sub_nonneg.mpr hu)]
  unfold binaryEntropy
  ring

lemma erasure_block_info (n : ℕ) :
    let W := erasureDmc t ht hu
    (W.power n).mutualInfo (S.law n) =
      shannonEntropy ((W.power n).joint (S.law n)).snd - n*binaryEntropy t := by
  intro W
  have hrow (b : Bool) : shannonEntropy (dmcRow W b) = binaryEntropy t := by
    unfold shannonEntropy
    rw [Fintype.sum_option]
    cases b <;> simp [dmcRow,W,erasureDmc,InfoTheory.bec,binaryEntropy,negPLogP_zero,add_comm]
  have hpow (x : Words n) : shannonEntropy (dmcRow (W.power n) x) = n*binaryEntropy t := by
    change shannonEntropy (piProdDist (fun i => dmcRow W (x i))) = _
    rw [shannonEntropy_piProdDist]
    simp [hrow]
  rw [channel_info_difference]
  simp only [hpow,av_const]

theorem erasure_information_step (n : ℕ) :
    let W := erasureDmc t ht hu
    (W.power (n+1)).mutualInfo (S.law (n+1)) - (W.power n).mutualInfo (S.law n) =
      t * condEntropy (inputPast W S n) := by
  intro W
  rw [erasure_block_info S t ht hu, erasure_block_info S t ht hu,
    erasure_entropy_step S t ht hu, condEntropy, inputPast_snd, Nat.cast_succ]
  unfold W
  ring

end
run_cmd do
  for result in #[``output_snoc, ``scaled_entropy, ``erasure_entropy_step,
      ``erasure_block_info, ``erasure_information_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
