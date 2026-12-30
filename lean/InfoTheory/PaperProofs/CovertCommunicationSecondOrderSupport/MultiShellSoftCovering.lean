import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellDeletedMass
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceMoments
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SubsetExpansion
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageTV

/-! Theorem 1, Step 1. Uniform independent shell draws with replacement.
Truncation is relative to the innocent law, whereas the soft-covering
target is the permutation mixture. They need not coincide. -/

open InfoTheory InfoTheory.Bridge Finset Real

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {A Z : Type*} [Fintype A] [Nonempty A] [Fintype Z] {n L : ℕ}

/-- Finite uniform specialization of finiteVariance_iid_sum, with the
variance bounded by the uncentered second moment. -/
private theorem bookVariance (hL : 0 < L) (f : A → ℝ) :
    (∑ X : Fin L → A, ((∑ i, f (X i)) / L - (∑ a, f a) / Fintype.card A)^2) /
      Fintype.card (Fin L → A) ≤ ((∑ a, (f a)^2) / Fintype.card A) / L := by
  let P : ProbDist A := ProbDist.uniform
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have he (g : A → ℝ) : finiteMean P g = (∑ a, g a) / Fintype.card A := by
    simp only [P, finiteMean, ProbDist.uniform, one_div, inv_mul_eq_div, ← sum_div]
  have hvar : finiteVariance P f ≤ (∑ a, (f a)^2) / Fintype.card A := by
    let μ := finiteMean P f
    have hm : ∑ a, P.pmf a * f a = μ := rfl
    rw [← he (fun a => (f a)^2)]
    change (∑ a, P.pmf a * (f a - μ)^2) ≤ ∑ a, P.pmf a * (f a)^2
    have hid (a : A) : P.pmf a * (f a - μ)^2 =
        P.pmf a * (f a)^2 - 2*μ*(P.pmf a * f a) + μ^2 * P.pmf a := by ring
    simp_rw [hid]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, P.sum_one, hm]
    nlinarith only [sq_nonneg μ]
  have hu (X : Fin L → A) : (iidDist P L).pmf X = 1 / (Fintype.card (Fin L → A):ℝ) := by
    simp [P, iidDist, ProbDist.uniform]
  have hv := finiteVariance_iid_sum P f L
  change finiteMean (iidDist P L) (fun X =>
    ((∑ i, f (X i)) - finiteMean (iidDist P L) (fun Y => ∑ i, f (Y i)))^2) =
      (L:ℝ) * finiteVariance P f at hv
  rw [finiteMean_iid_sum, he f] at hv
  have hid (X : Fin L → A) :
      ((∑ i, f (X i)) / L - (∑ a, f a) / Fintype.card A)^2 =
        ((∑ i, f (X i)) - L * ((∑ a, f a) / Fintype.card A))^2 / (L:ℝ)^2 := by
    rw [← div_pow, sub_div, mul_div_cancel_left₀ _ hl.ne']
  simp_rw [hid]
  rw [← sum_div, div_right_comm]
  simp only [finiteMean, hu, one_div, inv_mul_eq_div, ← sum_div] at hv
  rw [hv, sq, mul_div_mul_left _ _ hl.ne']
  exact div_le_div_of_nonneg_right hvar hl.le

/-- Retain the likelihood ratio on the closed lower side of the threshold. -/
def multiTruncatedRatio (Q : ProbDist Z) (R : Fin n → ProbDist Z) (T : ℝ)
    (σ : Equiv.Perm (Fin n)) (z : Fin n → Z) : ℝ :=
  let N := (iidDist Q n).pmf z
  let p := (trueWordLaw (R ∘ σ)).pmf z
  if exp T * N < p then 0 else p / N

/-- The deviation of the truncated average from its own mean. -/
def multiTruncatedDeviation (Q : ProbDist Z) (R : Fin n → ProbDist Z) (T : ℝ)
    (X : Fin L → Equiv.Perm (Fin n)) (z : Fin n → Z) : ℝ :=
  (∑ i, multiTruncatedRatio Q R T (X i) z) / L -
    (∑ σ, multiTruncatedRatio Q R T σ z) / Fintype.card (Equiv.Perm (Fin n))

private theorem truncatedSecond (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (T : ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ z, (iidDist Q n).pmf z * (multiTruncatedRatio Q R T σ z)^2) ≤ exp T := by
  let P := trueWordLaw (R ∘ σ)
  calc
    _ ≤ ∑ z, exp T * P.pmf z := by
      refine sum_le_sum fun z _ => ?_
      have hn : 0 < (iidDist Q n).pmf z := prod_pos (s := univ) fun i _ => hQ (z i)
      unfold multiTruncatedRatio
      dsimp only
      split
      · simpa using mul_nonneg (exp_pos T).le (P.nonneg z)
      · next h =>
        change (iidDist Q n).pmf z * (P.pmf z / (iidDist Q n).pmf z)^2 ≤ _
        rw [sq, ← mul_assoc, mul_div_cancel₀ _ hn.ne', mul_comm]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mpr (le_of_not_gt h)) (P.nonneg z)
    _ = _ := by rw [← mul_sum, P.sum_one, mul_one]

/-- Expected squared L²(N) norm of the centered truncated density. -/
theorem multiTruncatedL2 (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (T : ℝ) (hL : 0 < L) :
    (∑ X : Fin L → Equiv.Perm (Fin n),
      (nullNorm (iidDist Q n) (multiTruncatedDeviation Q R T X))^2) /
        Fintype.card (Fin L → Equiv.Perm (Fin n)) ≤ exp T / L := by
  let N := iidDist Q n
  let f := multiTruncatedRatio Q R T
  have hsq (X : Fin L → Equiv.Perm (Fin n)) :
      (nullNorm (iidDist Q n) (multiTruncatedDeviation Q R T X))^2 =
      ∑ z, N.pmf z * (multiTruncatedDeviation Q R T X z)^2 :=
    Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (N.nonneg _) (sq_nonneg _))
  simp_rw [hsq]
  rw [sum_comm, sum_div]
  calc
    _ ≤ ∑ z, N.pmf z * (((∑ σ, (f σ z)^2) / Fintype.card (Equiv.Perm (Fin n))) / L) := by
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (bookVariance hL (fun σ => f σ z)) (N.nonneg z)
    _ ≤ _ := by
      simp only [← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hA : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
      rw [div_le_iff₀ hA]
      exact (sum_le_sum (fun σ _ => truncatedSecond Q R hQ T σ)).trans_eq
        (by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm])

/-- Empirical output of a permutation book. Repeated indices count with
their full multiplicity. -/
def multiEmpirical (R : Fin n → ProbDist Z) (X : A → Equiv.Perm (Fin n))
    (z : Fin n → Z) := (∑ i, (trueWordLaw (R ∘ X i)).pmf z) / Fintype.card A

private def lostPart (Q : ProbDist Z) (R : Fin n → ProbDist Z) (T : ℝ)
    (X : A → Equiv.Perm (Fin n)) (z : Fin n → Z) :=
  multiEmpirical R X z - (iidDist Q n).pmf z *
    ((∑ i, multiTruncatedRatio Q R T (X i) z) / Fintype.card A)

private theorem lostPart_props (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (T : ℝ) (X : A → Equiv.Perm (Fin n)) :
    (∀ z, 0 ≤ lostPart Q R T X z) ∧ (∑ z, lostPart Q R T X z) = multiDeletedMass Q R T := by
  let g (i : A) (z : Fin n → Z) :=
    if exp T * (iidDist Q n).pmf z < (trueWordLaw (R ∘ X i)).pmf z
    then (trueWordLaw (R ∘ X i)).pmf z else 0
  have he (z : Fin n → Z) : lostPart Q R T X z = (∑ i, g i z) / Fintype.card A := by
    have hn : 0 < (iidDist Q n).pmf z := prod_pos (s := univ) fun i _ => hQ (z i)
    unfold lostPart multiEmpirical
    rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [g, multiTruncatedRatio]
    split <;> simp [mul_div_cancel₀ _ hn.ne']
  constructor
  · intro z
    rw [he]
    refine div_nonneg (sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
    unfold g
    split <;> first | exact le_rfl | exact ProbDist.nonneg _ _
  · have h (i : A) : ∑ z, g i z = multiDeletedMass Q R T := multiDeletedMass_perm Q R T (X i)
    simp_rw [he]
    rw [← sum_div, sum_comm]
    simp_rw [h]
    have hA : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hA]

private theorem bookTV_aux (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (T : ℝ) {r : ℝ} (hr : 0 < r)
    (X : A → Equiv.Perm (Fin n)) :
    let d := fun z => (∑ i, multiTruncatedRatio Q R T (X i) z) / Fintype.card A -
      (∑ σ, multiTruncatedRatio Q R T σ z) / Fintype.card (Equiv.Perm (Fin n))
    4*r * finiteTV (multiEmpirical R X) (permutedRows R).pmf ≤
      (nullNorm (iidDist Q n) d)^2 + r^2 + 4*r*multiDeletedMass Q R T := by
  intro d
  let N := iidDist Q n
  let F := permutedRows R
  let U := multiEmpirical R X
  let a := lostPart Q R T X
  let b := lostPart Q R T (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
  obtain ⟨ha,ha'⟩ := lostPart_props Q R hQ T X
  obtain ⟨hb,hb'⟩ := lostPart_props Q R hQ T (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
  have h (z : Fin n → Z) :
      2*r*|U z - F.pmf z| ≤ N.pmf z * (d z)^2 + N.pmf z * r^2 + 2*r*(a z + b z) := by
    have he : U z - F.pmf z = N.pmf z * d z + a z - b z := by
      change U z - F.pmf z = N.pmf z * d z +
        (U z - N.pmf z * ((∑ i, multiTruncatedRatio Q R T (X i) z) / Fintype.card A)) -
        (F.pmf z - N.pmf z * ((∑ σ, multiTruncatedRatio Q R T σ z) /
          Fintype.card (Equiv.Perm (Fin n))))
      unfold d
      ring
    have he' : |U z - F.pmf z| ≤ N.pmf z * |d z| + a z + b z := by
      rw [he]
      refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
      rw [abs_mul, abs_of_nonneg (N.nonneg z), abs_of_nonneg (ha z), abs_of_nonneg (hb z)]
    have hs := sq_nonneg (|d z| - r)
    rw [sub_sq, sq_abs] at hs
    linarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ 2*r by positivity),
      mul_nonneg (N.nonneg z) hs]
  have hh := sum_le_sum (s := univ) (fun z _ => h z)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, N.sum_one, one_mul,
    ← mul_sum, sum_add_distrib] at hh
  have hsq : (nullNorm N d)^2 = ∑ z, N.pmf z * (d z)^2 :=
    Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (N.nonneg z) (sq_nonneg _))
  change 4*r*((∑ z, |U z - F.pmf z|)/2) ≤ (nullNorm N d)^2 + _ + _
  rw [hsq]
  change (∑ z, a z) = _ at ha'
  change (∑ z, b z) = _ at hb'
  rw [ha',hb'] at hh
  linarith only [hh]

/-- Total variation from the fixed-composition mixture, averaged over the
actual uniform product of permutation choices. -/
theorem multiSoftCovering (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (T : ℝ) (hL : 0 < L) :
    (∑ X : Fin L → Equiv.Perm (Fin n), finiteTV (multiEmpirical R X) (permutedRows R).pmf) /
      Fintype.card (Fin L → Equiv.Perm (Fin n)) ≤
      multiDeletedMass Q R T + √(exp T / L) / 2 := by
  let r := √(exp T / L)
  have hr : 0 < r := by unfold r; positivity
  have hsq : r^2 = exp T / L := Real.sq_sqrt (by positivity)
  let S := Fin L → Equiv.Perm (Fin n)
  have hS : (Fintype.card S:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h (X : S) : 4*r * finiteTV (multiEmpirical R X) (permutedRows R).pmf ≤
      (nullNorm (iidDist Q n) (multiTruncatedDeviation Q R T X))^2 + r^2 +
        4*r*multiDeletedMass Q R T := by
    let : NeZero L := ⟨hL.ne'⟩
    have hh := bookTV_aux Q R hQ T hr X
    simp only [Fintype.card_fin] at hh
    exact hh
  have hv := div_le_div_of_nonneg_right (sum_le_sum (s := univ) (fun X _ => h X))
    (Nat.cast_nonneg (Fintype.card S) : (0:ℝ) ≤ _)
  rw [← mul_sum, mul_div_assoc, sum_add_distrib, sum_add_distrib, add_div, add_div,
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hS, mul_div_cancel_left₀ _ hS] at hv
  have hh := multiTruncatedL2 Q R hQ T hL
  rw [← hsq] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 4*r by positivity)
  change 4*r * ((_ : ℝ) / Fintype.card S) ≤ 4*r * (multiDeletedMass Q R T + r/2)
  linarith only [hv, hh]

/-- Printed warden threshold and total number L of independent draws
across all keys. Both exponential terms are explicit. -/
theorem multiSoftCovering_sparse {I : Type*} [Fintype I] [DecidableEq I]
    (P : Option I → ProbDist Z) (hQ : ∀ z, 0 < (P none).pmf z) {C : ℝ} (hc : 0 ≤ C) :
    ∃ c > 0, ∀ n : ℕ, 0 < n → ∀ x : Fin n → Option I,
      let m := fun i : I => (univ.filter fun j => x j = some i).card
      let μ := ∑ i, (m i:ℝ) * trueRowMean (P none) (P (some i))
      let s := (n:ℝ)^(3/8:ℝ)
      (∑ i, (m i:ℝ)) ≤ C * √n → ∀ L : ℕ, 0 < L → μ + 2*s ≤ log L →
        (∑ X : Fin L → Equiv.Perm (Fin n),
          finiteTV (multiEmpirical (P ∘ x) X) (permutedRows (P ∘ x)).pmf) /
          Fintype.card (Fin L → Equiv.Perm (Fin n)) ≤
          exp (-c * (n:ℝ)^(1/4:ℝ)) + exp (-s/2) / 2 := by
  obtain ⟨c,hc',hd⟩ := multiDeletedMass_sparse P hQ hc
  refine ⟨c,hc',?_⟩
  intro n hn x m μ s hw L hL hsize
  refine (multiSoftCovering (P none) (P ∘ x) hQ (μ+s) hL).trans (add_le_add ?_ ?_)
  · have h := hd n hn x hw (Equiv.refl _)
    rw [multiDeletedMass_perm] at h
    exact h
  · have hl : (0:ℝ) < L := by exact_mod_cast hL
    rw [Real.exp_half]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.sqrt_le_sqrt
    rw [show exp (μ+s) / (L:ℝ) = exp (μ+s-log L) by rw [Real.exp_sub,Real.exp_log hl]]
    exact Real.exp_le_exp.mpr (by linarith)

end

open Lean in
run_cmd do
  for decl in [``bookVariance, ``truncatedSecond, ``multiTruncatedL2,
      ``lostPart_props, ``bookTV_aux, ``multiSoftCovering, ``multiSoftCovering_sparse] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
