import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenCovariance

/-! Theorem 1, Step 3. A finite characteristic-function bound for the
centered product score, with an explicit cubic remainder for each row. -/

open InfoTheory Finset Real
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z : Type*} [Fintype Z] {n : ℕ}

private theorem wardenTaylor {x b : ℝ} (hx : |x| ≤ b) (hb : b ≤ 1) :
    ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - ((x^2 : ℝ) : ℂ) / 2)‖ ≤ b^3 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (hn.trans_le (hx.trans hb))
    (n := 3) (by decide)
  have he : (∑ m ∈ range 3, ((x : ℂ) * Complex.I)^m / m.factorial) =
      1 + x * Complex.I - ((x^2 : ℝ) : ℂ) / 2 := by
    norm_num [sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq]
    ring
  rw [he,hn] at h
  refine h.trans (le_trans ?_ (pow_le_pow_left₀ (abs_nonneg x) hx 3))
  refine mul_le_of_le_one_right (by positivity) ?_
  norm_num [Nat.factorial]

private theorem wardenAverageNorm (P : ProbDist Z) (f : Z → ℂ) {b : ℝ}
    (h : ∀ z, ‖f z‖ ≤ b) : ‖∑ z, (P.pmf z : ℂ) * f z‖ ≤ b := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z, P.pmf z * b := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nonneg z)]
      exact mul_le_mul_of_nonneg_left (h z) (P.nonneg z)
    _ = b := by rw [← sum_mul,P.sum_one,one_mul]

private theorem wardenRowChar (P : ProbDist Z) (f : Z → ℝ) {b : ℝ}
    (h0 : 0 ≤ b) (hb : b ≤ 1) (hf : ∀ z, |f z| ≤ b) (hm : ∑ z, P.pmf z * f z = 0) :
    let V := ∑ z, P.pmf z * (f z)^2
    ‖(∑ z, (P.pmf z : ℂ) * Complex.exp (f z * Complex.I)) -
      Complex.exp ((-(V/2) : ℝ) : ℂ)‖ ≤ 2 * b^3 := by
  intro V
  have hv : 0 ≤ V := sum_nonneg fun z _ => mul_nonneg (P.nonneg z) (sq_nonneg _)
  have hvb : V ≤ b^2 := by
    calc
      _ ≤ ∑ z, P.pmf z * b^2 := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg z)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
      _ = _ := by rw [← sum_mul,P.sum_one,one_mul]
  let p := fun z => 1 + f z * Complex.I - (((f z)^2 : ℝ) : ℂ) / 2
  have he : (∑ z, (P.pmf z : ℂ) * p z) = 1 + ((-(V/2) : ℝ) : ℂ) := by
    have h (z) : (P.pmf z : ℂ) * p z =
        (P.pmf z : ℂ) + ((P.pmf z * f z : ℝ) : ℂ) * Complex.I -
        ((P.pmf z * (f z)^2 : ℝ) : ℂ) / 2 := by
      unfold p
      push_cast
      ring
    simp_rw [h]
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_div,← Complex.ofReal_sum,
      ← Complex.ofReal_sum,← Complex.ofReal_sum,P.sum_one,hm]
    unfold V
    push_cast
    ring
  have ha := wardenAverageNorm P (fun z => Complex.exp (f z * Complex.I) - p z)
    (fun z => wardenTaylor (hf z) hb)
  simp only [mul_sub,sum_sub_distrib,he] at ha
  have hn : ‖((-(V/2) : ℝ) : ℂ)‖ = V/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
  have hc : V/2 ≤ b^2 := by linarith
  have hd : b^2 ≤ 1 := by nlinarith
  have hh := Complex.norm_exp_sub_one_sub_id_le (hn.trans_le (hc.trans hd))
  rw [hn,← sub_add_eq_sub_sub] at hh
  have hh' : (V/2)^2 ≤ b^3 := by
    refine (pow_le_pow_left₀ (by positivity) hc 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one h0 hb (by decide)
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 + ((-(V/2) : ℝ) : ℂ)) _).trans
    (add_le_add ha (by rw [norm_sub_rev]; exact hh.trans hh'))

private theorem wardenProductNorm (f g : Fin n → ℂ) {d : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hd : ∀ i, ‖f i - g i‖ ≤ d) (s : Finset (Fin n)) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    have hprod : ‖∏ j ∈ s, g j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hg j)
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i - g i) * ∏ j ∈ s, g j by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans ih
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans (hd i)

/-- The rows can differ and their supports can contain zeros. The scalar
summands include the blocklength normalization. -/
theorem multiWardenProduct_char (R : Fin n → ProbDist Z) (f : Fin n → Z → ℝ)
    {b : ℝ} (h0 : 0 ≤ b) (hb : b ≤ 1) (hf : ∀ i z, |f i z| ≤ b)
    (hm : ∀ i, ∑ z, (R i).pmf z * f i z = 0) :
    let V := ∑ i, ∑ z, (R i).pmf z * (f i z)^2
    ‖(∑ x, ((trueWordLaw R).pmf x : ℂ) * Complex.exp (((∑ i, f i (x i) : ℝ) : ℂ) * Complex.I)) -
      Complex.exp ((-(V/2) : ℝ) : ℂ)‖ ≤ (n:ℝ) * (2 * b^3) := by
  intro V
  let F := fun i z => ((R i).pmf z : ℂ) * Complex.exp (f i z * Complex.I)
  let v := fun i => ∑ z, (R i).pmf z * (f i z)^2
  let g := fun i => Complex.exp ((-(v i / 2) : ℝ) : ℂ)
  have he (x : Fin n → Z) :
      ((trueWordLaw R).pmf x : ℂ) * Complex.exp (((∑ i, f i (x i) : ℝ) : ℂ) * Complex.I) =
      ∏ i, F i (x i) := by
    simp only [F,trueWordLaw,Complex.ofReal_prod,Complex.ofReal_sum,sum_mul,
      Complex.exp_sum,prod_mul_distrib]
  have hv : Complex.exp ((-(V/2) : ℝ) : ℂ) = ∏ i, g i := by
    unfold V g v
    rw [sum_div,← sum_neg_distrib,Complex.ofReal_sum,Complex.exp_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum F,hv]
  have h1 (i) : ‖∑ z, F i z‖ ≤ 1 :=
    wardenAverageNorm (R i) (fun z => Complex.exp (f i z * Complex.I))
      (fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have h2 (i) : ‖g i‖ ≤ 1 := by
    have hi : 0 ≤ v i := sum_nonneg fun z _ => mul_nonneg ((R i).nonneg z) (sq_nonneg _)
    unfold g
    rw [Complex.norm_exp,Complex.ofReal_re,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  simpa only [card_univ,Fintype.card_fin] using
    wardenProductNorm (fun i => ∑ z, F i z) g h1 h2
      (fun i => wardenRowChar (R i) (f i) h0 hb (hf i) (hm i)) univ

end

open Lean in
run_cmd do
  for decl in [``wardenTaylor, ``wardenAverageNorm, ``wardenRowChar, ``wardenProductNorm,
      ``multiWardenProduct_char] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
