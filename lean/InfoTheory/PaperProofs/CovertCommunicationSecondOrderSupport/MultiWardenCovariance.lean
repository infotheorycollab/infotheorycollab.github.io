import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenMoments

/-! Theorem 1, Step 3. Conditional covariance of the normalized warden score. -/

open InfoTheory Finset Real
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I : Type*} [Fintype Z] {n : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Covariance bilinear form about the actual mean. -/
def multiWardenCov (P : ProbDist Z) (G : Z → H) (u v : H) : ℝ :=
  let m := ∑ a, P.pmf a • G a
  ∑ z, P.pmf z * (⟪u,G z - m⟫_ℝ * ⟪v,G z - m⟫_ℝ)

private theorem wardenPair (R : Fin n → ProbDist Z) (i j : Fin n) (f g : Z → ℝ)
    (hf : ∑ a, (R i).pmf a * f a = 0) :
    (∑ y, (trueWordLaw R).pmf y * (f (y i) * g (y j))) =
      if j = i then ∑ a, (R i).pmf a * (f a * g a) else 0 := by
  let F (k : Fin n) (a : Z) := (R k).pmf a *
    ((if k = i then f a else 1) * (if k = j then g a else 1))
  have he (y : Fin n → Z) :
      (trueWordLaw R).pmf y * (f (y i) * g (y j)) = ∏ k, F k (y k) := by
    simp only [F, prod_mul_distrib, Fintype.prod_ite_eq']
    rfl
  simp_rw [he]
  rw [← Fintype.prod_sum F]
  split
  · subst j
    rw [prod_eq_single_of_mem i (mem_univ i)]
    · simp [F]
    · intro k _ hki
      simp [F,hki,ProbDist.sum_one]
  · next h =>
    have hne : i ≠ j := fun hij => h hij.symm
    exact prod_eq_zero (mem_univ i) (by simpa [F,hne] using hf)

theorem multiWardenScore_cov (R : Fin n → ProbDist Z) (G : Z → H)
    (hn : 0 < n) (u v : H) :
    multiWardenCov (trueWordLaw R) (multiWardenScore G) u v =
      (∑ i, multiWardenCov (R i) G u v) / (n:ℝ) := by
  let μ := fun i => ∑ z, (R i).pmf z • G z
  let f := fun (t : H) i z => ⟪t,G z - μ i⟫_ℝ
  let P := trueWordLaw R
  have hz (i) : ∑ z, (R i).pmf z * f u i z = 0 := by
    simp only [f, ← real_inner_smul_right, ← inner_sum, smul_sub, sum_sub_distrib,
      ← sum_smul, ProbDist.sum_one, one_smul, μ, sub_self, inner_zero_right]
  have hm : (∑ x, P.pmf x • multiWardenScore G x) = (√(n:ℝ))⁻¹ • ∑ i, μ i :=
    (multiWardenScore_moments R G hn (B := ∑ a, ‖G a‖^2)
      (fun z => single_le_sum (f := fun a => ‖G a‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ z))).1
  have hp (t : H) (x : Fin n → Z) :
      ⟪t,multiWardenScore G x - ∑ y, P.pmf y • multiWardenScore G y⟫_ℝ =
        (√(n:ℝ))⁻¹ * ∑ i, f t i (x i) := by
    rw [hm,multiWardenScore,← smul_sub,← sum_sub_distrib,real_inner_smul_right,inner_sum]
  have he (x : Fin n → Z) :
      P.pmf x * (((√(n:ℝ))⁻¹ * ∑ i, f u i (x i)) *
        ((√(n:ℝ))⁻¹ * ∑ j, f v j (x j))) =
      (∑ i, ∑ j, P.pmf x * (f u i (x i) * f v j (x j))) / (n:ℝ) := by
    rw [mul_mul_mul_comm (√(n:ℝ))⁻¹ _ (√(n:ℝ))⁻¹, ← sq, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), sum_mul_sum]
    simp only [← mul_sum]
    ring
  change (∑ x, P.pmf x * (⟪u,multiWardenScore G x - ∑ y, P.pmf y • multiWardenScore G y⟫_ℝ *
    ⟪v,multiWardenScore G x - ∑ y, P.pmf y • multiWardenScore G y⟫_ℝ)) = _
  simp_rw [hp,he]
  rw [← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have h (j) := wardenPair R i j (f u i) (f v j) (hz i)
  unfold P
  simp_rw [h]
  rw [sum_ite_eq', ite_eq_left (mem_univ i)]
  rfl

private theorem wardenCov_le (P : ProbDist Z) (G : Z → H)
    {u v : H} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |multiWardenCov P G u v| ≤ ∑ z, P.pmf z * ‖G z - ∑ a, P.pmf a • G a‖^2 := by
  have hb (t b : H) (ht : ‖t‖ ≤ 1) : |⟪t,b⟫_ℝ| ≤ ‖b‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm t b).trans (mul_le_of_le_one_left (norm_nonneg _) ht)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (P.nonneg z), abs_mul, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hb u _ hu) (hb v _ hv) (abs_nonneg _) (norm_nonneg _)) (P.nonneg z)

variable [DecidableEq Z]

/-- The covariance under the innocent law acts as identity on centered directions. -/
theorem multiWardenEval_cov (Q : ProbDist Z) (hQ : ∀ z, 0 < Q.pmf z)
    (f g : Z → ℝ) (hf : ∑ z, Q.pmf z * f z = 0) (hg : ∑ z, Q.pmf z * g z = 0) :
    multiWardenCov Q (multiWardenEval Q)
      (WithLp.toLp 2 (fun z => √(Q.pmf z)*f z))
      (WithLp.toLp 2 (fun z => √(Q.pmf z)*g z)) = ∑ z, Q.pmf z * f z * g z := by
  have hzero : multiWardenU Q Q = 0 := by
    apply PiLp.ext
    intro z
    change (Q.pmf z - Q.pmf z) / √(Q.pmf z) = 0
    simp
  simp only [multiWardenCov, multiWardenEval_mean, hzero, sub_zero,
    multiWardenEval_inner Q hQ, hf, hg, mul_assoc]

/-- One constant controls every word and every pair of unit-ball directions.
On the centered subspace the comparison form is identity by multiWardenEval_cov. -/
theorem multiWarden_covariance [Fintype I] (P : Option I → ProbDist Z) :
    let Q := P none
    let G := multiWardenEval Q
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ x : Fin n → Option I,
      ∀ u v : EuclideanSpace ℝ Z, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |multiWardenCov (trueWordLaw (P ∘ x)) (multiWardenScore G) u v -
        multiWardenCov Q G u v| ≤ C * ((univ.filter fun j => (x j).isSome).card:ℝ) / n := by
  intro Q G
  let V := fun i => ∑ z, (P i).pmf z * ‖G z - ∑ a, (P i).pmf a • G a‖^2
  have hV (i) : 0 ≤ V i :=
    sum_nonneg fun z _ => mul_nonneg ((P i).nonneg z) (sq_nonneg _)
  let B := ∑ i, V i
  have hB : 0 ≤ B := sum_nonneg fun i _ => hV i
  refine ⟨B + B,add_nonneg hB hB,?_⟩
  intro n hn x u v hu hv
  let D := fun i => multiWardenCov (P i) G u v
  have hb (i) : |D i| ≤ B :=
    (wardenCov_le (P i) G hu hv).trans
      (single_le_sum (f := V) (fun j _ => hV j) (mem_univ i))
  let A := univ.filter fun j => (x j).isSome
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : (∑ j, D (x j)) / (n:ℝ) - D none =
      (∑ j ∈ A, (D (x j) - D none)) / (n:ℝ) := by
    have hs : (∑ j ∈ A, (D (x j) - D none)) = ∑ j, (D (x j) - D none) := by
      refine sum_subset (subset_univ A) fun j hj h => ?_
      cases hx : x j with
      | none => exact sub_self _
      | some i => exact False.elim (h (mem_filter.mpr ⟨hj,by simp [hx]⟩))
    rw [hs,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sub_div,mul_div_cancel_left₀ _ hp.ne']
  rw [multiWardenScore_cov _ _ hn]
  change |(∑ j, D (x j)) / (n:ℝ) - D none| ≤ (B+B) * (A.card:ℝ) / n
  rw [he,abs_div,abs_of_pos hp]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) hp.le
  calc
    _ ≤ ∑ _j ∈ A, (B+B) :=
      sum_le_sum fun j _ => (abs_sub _ _).trans (add_le_add (hb _) (hb _))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

end

open Lean in
run_cmd do
  for decl in [``wardenPair, ``multiWardenScore_cov, ``wardenCov_le,
      ``multiWardenEval_cov, ``multiWarden_covariance] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
