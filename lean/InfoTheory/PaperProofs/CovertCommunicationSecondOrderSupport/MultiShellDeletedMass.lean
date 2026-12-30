import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellDecoder

/-! Theorem 1, Step 1. A direct finite-product exponential moment bound
for the removed warden mass. The strict upper tail excludes ties. -/

open InfoTheory InfoTheory.Bridge Finset Real

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I : Type*} [Fintype Z] [Fintype I] {n : ℕ}

/-- Mass of the outputs removed by truncating a word at e^T times the
innocent law. The definition uses no log on a zero-density output. -/
def multiDeletedMass (Q : ProbDist Z) (R : Fin n → ProbDist Z) (T : ℝ) :=
  ∑ y, if exp T * (iidDist Q n).pmf y < (trueWordLaw R).pmf y
    then (trueWordLaw R).pmf y else 0

theorem multiDeletedMass_eq (Q : ProbDist Z) (R : Fin n → ProbDist Z) (T : ℝ) :
    multiDeletedMass Q R T = 1 - multiTrueMiss Q R T := by
  rw [eq_sub_iff_add_eq]
  unfold multiDeletedMass multiTrueMiss
  rw [← sum_add_distrib, ← (trueWordLaw R).sum_one]
  refine sum_congr rfl fun y _ => ?_
  split
  · next h => rw [ite_eq_right (not_le.mpr h), add_zero]
  · next h => rw [ite_eq_left (le_of_not_gt h), zero_add]

theorem multiDeletedMass_perm (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (T : ℝ) (σ : Equiv.Perm (Fin n)) :
    multiDeletedMass Q (R ∘ σ) T = multiDeletedMass Q R T := by
  rw [multiDeletedMass_eq, multiDeletedMass_eq, multiTrueMiss_perm]

private theorem rowExpBound (P : ProbDist Z) (g : Z → ℝ) {b : ℝ}
    (hzero : ∑ z, P.pmf z * g z = 0) (hg : ∀ z, |g z| ≤ b) (hb : b ≤ 1) :
    (∑ z, P.pmf z * exp (g z)) ≤ exp (b^2) := by
  calc
    _ ≤ ∑ z, P.pmf z * (b^2 + 1 + g z) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg z)
      have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ((hg z).trans hb))
      have hs := pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
      rw [sq_abs] at hs
      linarith only [h,hs]
    _ = b^2 + 1 := by
      simp only [mul_add, sum_add_distrib, hzero, ← sum_mul, P.sum_one, one_mul, mul_one, add_zero]
    _ ≤ _ := Real.add_one_le_exp _

/-- Finite independent rows with per-row centered score bounds. Rows of
zero dispersion can have b i = 0 if their scores vanish everywhere. -/
theorem multiDeletedMass_chernoff (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (b : Fin n → ℝ)
    (hb : ∀ i z, |trueRowLog Q (R i) z - trueRowMean Q (R i)| ≤ b i)
    {t : ℝ} (ht : 0 ≤ t) (htb : ∀ i, t * b i ≤ 1) (s : ℝ) :
    multiDeletedMass Q R ((∑ i, trueRowMean Q (R i)) + s) ≤
      exp ((∑ i, (t * b i)^2) - t*s) := by
  let g := fun i z => t * (trueRowLog Q (R i) z - trueRowMean Q (R i))
  let F := fun i z => (R i).pmf z * exp (g i z)
  have hm (i : Fin n) : (∑ z, F i z) ≤ exp ((t * b i)^2) := by
    refine rowExpBound (R i) (g i) ?_ ?_ (htb i)
    · have hz : ∑ z, (R i).pmf z * (trueRowLog Q (R i) z - trueRowMean Q (R i)) = 0 := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, ProbDist.sum_one, one_mul,
          trueRowMean, sub_self]
      simp only [g, mul_left_comm _ t, ← mul_sum, hz, mul_zero]
    · intro z
      unfold g
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (hb i z) ht
  rw [Real.exp_sub, le_div_iff₀ (exp_pos _)]
  unfold multiDeletedMass
  rw [sum_mul]
  calc
    _ ≤ ∑ y : Fin n → Z, ∏ i, F i (y i) := by
      refine sum_le_sum fun y _ => ?_
      have hn : 0 < (iidDist Q n).pmf y := prod_pos (s := univ) fun i _ => hQ (y i)
      have he : (∏ i, F i (y i)) = (trueWordLaw R).pmf y * exp (∑ i, g i (y i)) := by
        simp only [F, prod_mul_distrib, Real.exp_sum]
        rfl
      rw [he]
      split
      · next h =>
        have hp := (mul_pos (exp_pos _) hn).trans h
        have hl := (Real.lt_log_iff_exp_lt (div_pos hp hn)).mpr ((lt_div_iff₀ hn).mpr h)
        rw [trueWord_log Q R hQ y hp.ne'] at hl
        apply mul_le_mul_of_nonneg_left _ hp.le
        apply Real.exp_le_exp.mpr
        simp only [g, ← mul_sum, sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left (by linarith only [hl]) ht
      · rw [zero_mul]
        exact mul_nonneg ((trueWordLaw R).nonneg y) (exp_pos _).le
    _ ≤ _ := by
      rw [← Fintype.prod_sum F, Real.exp_sum]
      exact prod_le_prod₀ (fun i _ => sum_nonneg fun z _ =>
        mul_nonneg ((R i).nonneg z) (exp_pos _).le) fun i _ => hm i

/-- A single exponential tilt works uniformly over the sparse shell.
The argument does not divide by the number of active coordinates. -/
private theorem sparseTilt {C B : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B) :
    ∃ c > 0, ∀ n : ℕ, 0 < n → ∃ t : ℝ, 0 ≤ t ∧ t * B ≤ 1 ∧
      C * √n * (t * B)^2 - t * (n:ℝ)^(3/8:ℝ) ≤ -c * (n:ℝ)^(1/4:ℝ) := by
  let D := 1 + B + 2*C*B^2
  have hD : 0 < D := by unfold D; positivity
  let a := 1 / D
  have ha : 0 < a := by unfold a; positivity
  have haB : a * B ≤ 1 := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    unfold D
    nlinarith only [hb, mul_nonneg hc (sq_nonneg B)]
  have hca : C * (a * B)^2 ≤ a / 2 := by
    have h : 2*C*B^2*a ≤ 1 := by
      unfold a
      rw [← mul_div_assoc, div_le_iff₀ hD]
      unfold D
      linarith only [hb]
    nlinarith only [mul_le_mul_of_nonneg_right h ha.le]
  refine ⟨a/2,half_pos ha,?_⟩
  intro n hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  let x := (n:ℝ)^(-(1/8:ℝ))
  have hx : 0 < x := by unfold x; positivity
  have hx₁ : x ≤ 1 := by
    unfold x
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  have he : √(n:ℝ) * x^2 = (n:ℝ)^(1/4:ℝ) := by
    unfold x
    rw [Real.sqrt_eq_rpow, sq, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    norm_num
  have he' : x * (n:ℝ)^(3/8:ℝ) = (n:ℝ)^(1/4:ℝ) := by
    unfold x
    rw [← Real.rpow_add hn₀]
    norm_num
  refine ⟨a*x, (mul_pos ha hx).le,
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le hx₁) hb).trans haB, ?_⟩
  calc
    _ = C * (a*B)^2 * (√(n:ℝ) * x^2) - a * (x * (n:ℝ)^(3/8:ℝ)) := by ring
    _ ≤ _ := by
      rw [he,he']
      linarith only [mul_le_mul_of_nonneg_right hca
        (show (0:ℝ) ≤ (n:ℝ)^(1/4:ℝ) by positivity)]

/-- Theorem 1, Step 1. The exponent constant depends only on the finite
channel and sparsity constant C. The threshold is precisely e·m+n^(3/8)
in nats. Only the innocent row needs full support. -/
theorem multiDeletedMass_sparse [DecidableEq I] (P : Option I → ProbDist Z)
    (hQ : ∀ z, 0 < (P none).pmf z) {C : ℝ} (hc : 0 ≤ C) :
    ∃ c > 0, ∀ n : ℕ, 0 < n → ∀ x : Fin n → Option I,
      let m := fun i : I => (univ.filter fun j => x j = some i).card
      let e := fun i => trueRowMean (P none) (P (some i))
      (∑ i, (m i:ℝ)) ≤ C * √n → ∀ σ : Equiv.Perm (Fin n),
        multiDeletedMass (P none) ((P ∘ x) ∘ σ)
          ((∑ i, (m i:ℝ) * e i) + (n:ℝ)^(3/8:ℝ)) ≤ exp (-c * (n:ℝ)^(1/4:ℝ)) := by
  obtain ⟨L,hL⟩ := trueRow_bound (P none) P
  let B := |L|
  have hb : 0 ≤ B := abs_nonneg _
  obtain ⟨c,hc',htilt⟩ := sparseTilt hc hb
  refine ⟨c,hc',?_⟩
  intro n hn x m e hw σ
  obtain ⟨t,ht,htb,hexp⟩ := htilt n hn
  let b := fun i : Option I => if i = none then (0:ℝ) else B
  have hlog (z : Z) : trueRowLog (P none) (P none) z = 0 := by
    unfold trueRowLog
    rw [div_self (hQ z).ne', log_one]
  have hmean : trueRowMean (P none) (P none) = 0 := by simp [trueRowMean, hlog]
  have hbound (j : Fin n) (z : Z) :
      |trueRowLog (P none) ((P ∘ x) j) z - trueRowMean (P none) ((P ∘ x) j)| ≤ b (x j) := by
    by_cases h : x j = none
    · simp [b,h,hlog,hmean]
    · rw [show b (x j) = B by simp [b,h]]
      exact (hL (x j) z).trans (le_abs_self _)
  have htrow (j : Fin n) : t * b (x j) ≤ 1 := by
    unfold b
    split
    · simp
    · exact htb
  have hs : (∑ j, (t * b (x j))^2) = (∑ i, (m i:ℝ)) * (t * B)^2 := by
    rw [← sum_fiberwise' univ x (fun i => (t * b i)^2), Fintype.sum_option, sum_mul]
    simp [b,m,nsmul_eq_mul]
  have hμ : (∑ j, trueRowMean (P none) ((P ∘ x) j)) = ∑ i, (m i:ℝ) * e i :=
    (trueWord_composition P x hQ).1
  rw [multiDeletedMass_perm, ← hμ]
  refine (multiDeletedMass_chernoff (P none) (P ∘ x) hQ (b ∘ x) hbound ht htrow
    ((n:ℝ)^(3/8:ℝ))).trans (Real.exp_le_exp.mpr ?_)
  simp only [Function.comp_apply]
  rw [hs]
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) le_rfl).trans hexp

end

open Lean in
run_cmd do
  for decl in [``multiDeletedMass_eq, ``multiDeletedMass_perm, ``rowExpBound,
      ``multiDeletedMass_chernoff, ``sparseTilt, ``multiDeletedMass_sparse] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
