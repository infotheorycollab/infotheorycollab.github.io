import InfoTheory.Bridge.CoverThomas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import InfoTheory.Problems.CovertCommunicationSecondOrder

/-! Theorem 1, Step 1. Independent rows need not be identical. All logs are
natural. Compare likelihoods before taking logs so off-support atoms and
ties have precisely the decoder convention used in MultiShellRival. -/

open InfoTheory InfoTheory.Bridge Real Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {n : ℕ}

def trueWordLaw (R : Fin n → ProbDist Y) : ProbDist (Fin n → Y) where
  pmf y := ∏ i, (R i).pmf (y i)
  nonneg y := prod_nonneg fun _ _ => ProbDist.nonneg _ _
  sum_one := by
    rw [← Fintype.prod_sum (fun i y => (R i).pmf y)]
    simp [ProbDist.sum_one]

def trueRowLog (Q P : ProbDist Y) (y : Y) := log (P.pmf y / Q.pmf y)

def trueRowMean (Q P : ProbDist Y) := ∑ y, P.pmf y * trueRowLog Q P y

def trueRowVar (Q P : ProbDist Y) :=
  ∑ y, P.pmf y * (trueRowLog Q P y - trueRowMean Q P)^2

theorem trueRowMean_kl (Q P : ProbDist Y) :
    trueRowMean Q P = Real.log 2 * InfoTheory.klDivergence P Q := by
  unfold trueRowMean trueRowLog InfoTheory.klDivergence
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split
  · next h => simp [le_antisymm h (P.nonneg y)]
  · unfold InfoTheory.log2
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem trueRowVar_nonneg (Q P : ProbDist Y) : 0 ≤ trueRowVar Q P :=
  sum_nonneg fun y _ => mul_nonneg (P.nonneg y) (sq_nonneg _)

def multiTrueMiss (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ : ℝ) :=
  ∑ y, if (trueWordLaw R).pmf y ≤ exp γ * (iidDist Q n).pmf y
    then (trueWordLaw R).pmf y else 0

private theorem rowCoord (R : Fin n → ProbDist Y) (i : Fin n) (f : Y → ℝ) :
    (∑ y, (trueWordLaw R).pmf y * f (y i)) = ∑ a, (R i).pmf a * f a := by
  let F (j : Fin n) (a : Y) := (R j).pmf a * if j = i then f a else 1
  have he (y : Fin n → Y) : (trueWordLaw R).pmf y * f (y i) = ∏ j, F j (y j) := by
    simp only [F, prod_mul_distrib, Fintype.prod_ite_eq']
    rfl
  simp_rw [he]
  rw [← Fintype.prod_sum F, prod_eq_single_of_mem i (mem_univ i)]
  · simp [F]
  · intro j _ hji
    simp [F, hji, ProbDist.sum_one]

private theorem rowCross (R : Fin n → ProbDist Y) (i j : Fin n) (h : j ≠ i)
    (f g : Y → ℝ) (hf : ∑ a, (R i).pmf a * f a = 0) :
    (∑ y, (trueWordLaw R).pmf y * (f (y i) * g (y j))) = 0 := by
  let F (k : Fin n) (a : Y) := (R k).pmf a *
    ((if k = i then f a else 1) * (if k = j then g a else 1))
  have he (y : Fin n → Y) :
      (trueWordLaw R).pmf y * (f (y i) * g (y j)) = ∏ k, F k (y k) := by
    simp only [F, prod_mul_distrib, Fintype.prod_ite_eq']
    rfl
  simp_rw [he]
  rw [← Fintype.prod_sum F]
  exact prod_eq_zero (mem_univ i) (by simpa [F, h.symm] using hf)

/-- The true score agrees with the log likelihood on the whole true support. -/
theorem trueWord_log (Q : ProbDist Y) (R : Fin n → ProbDist Y)
    (hQ : ∀ y, 0 < Q.pmf y) (y : Fin n → Y) (hy : (trueWordLaw R).pmf y ≠ 0) :
    log ((trueWordLaw R).pmf y / (iidDist Q n).pmf y) =
      ∑ i, trueRowLog Q (R i) (y i) := by
  change log ((∏ i, (R i).pmf (y i)) / ∏ i, Q.pmf (y i)) = _
  rw [← prod_div_distrib, Real.log_prod]
  · rfl
  · intro i _
    exact div_ne_zero (fun h => hy (prod_eq_zero (mem_univ i) h)) (hQ _).ne'

theorem multiTrueMiss_cdf (Q : ProbDist Y) (R : Fin n → ProbDist Y)
    (hQ : ∀ y, 0 < Q.pmf y) (γ : ℝ) :
    multiTrueMiss Q R γ =
      ∑ y : Fin n → Y, if (∑ i, trueRowLog Q (R i) (y i)) ≤ γ
        then (trueWordLaw R).pmf y else 0 := by
  refine sum_congr rfl fun y _ => ?_
  by_cases h : (trueWordLaw R).pmf y = 0
  · simp [h]
  have hn : 0 < (iidDist Q n).pmf y := prod_pos (s := univ) fun i _ => hQ (y i)
  have hp := lt_of_le_of_ne ((trueWordLaw R).nonneg y) (Ne.symm h)
  simp only [← trueWord_log Q R hQ y h, Real.log_le_iff_le_exp (div_pos hp hn), div_le_iff₀ hn]

theorem trueWord_moments (Q : ProbDist Y) (R : Fin n → ProbDist Y) :
    let L := fun y : Fin n → Y => ∑ i, trueRowLog Q (R i) (y i)
    let μ := ∑ i, trueRowMean Q (R i)
    (∑ y, (trueWordLaw R).pmf y * L y) = μ ∧
    (∑ y, (trueWordLaw R).pmf y * (L y - μ)^2) = ∑ i, trueRowVar Q (R i) := by
  intro L μ
  constructor
  · simp only [L, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => rowCoord R i (trueRowLog Q (R i))
  let g (i : Fin n) (a : Y) := trueRowLog Q (R i) a - trueRowMean Q (R i)
  have hz (i : Fin n) : ∑ a, (R i).pmf a * g i a = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, ProbDist.sum_one, one_mul,
      trueRowMean, sub_self]
  have hs (y : Fin n → Y) : (trueWordLaw R).pmf y * (L y - μ)^2 =
      ∑ i, ∑ j, (trueWordLaw R).pmf y * (g i (y i) * g j (y j)) := by
    dsimp only [L, μ]
    rw [← sum_sub_distrib, sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single_of_mem i (mem_univ i)]
  · simpa only [← sq, g, trueRowVar] using rowCoord R i (fun a => g i a * g i a)
  · exact fun j _ h => rowCross R i j h (g i) (g j) (hz i)

/-- Includes the all-innocent and zero-length words. -/
theorem multiTrueMiss_zero (Q : ProbDist Y) (R : Fin n → ProbDist Y)
    (hQ : ∀ y, 0 < Q.pmf y) (hv : ∑ i, trueRowVar Q (R i) = 0) :
    multiTrueMiss Q R ((∑ i, trueRowMean Q (R i)) - 1) = 0 := by
  rw [multiTrueMiss_cdf Q R hQ]
  let L := fun y : Fin n → Y => ∑ i, trueRowLog Q (R i) (y i)
  let μ := ∑ i, trueRowMean Q (R i)
  have hs : (∑ y, (trueWordLaw R).pmf y * (L y - μ)^2) = 0 :=
    (trueWord_moments Q R).2.trans hv
  refine sum_eq_zero fun y _ => ?_
  split
  · next h =>
    have ht := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun z => (trueWordLaw R).pmf z * (L z - μ)^2) (fun z _ =>
      mul_nonneg ((trueWordLaw R).nonneg z) (sq_nonneg _))).mp hs y (mem_univ y)
    exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ (show L y - μ ≠ 0 by
      change L y ≤ μ - 1 at h
      linarith))
  · rfl

/-- Petrov, Sums of Independent Random Variables (Springer, 1975),
Ch. V, Theorem 3, p. 111, specialized to finite independent rows and
translated by the means. The closed-CDF form follows by taking right
limits in the strict-CDF form, since the normal CDF is continuous. -/
def PetrovIndependentRows (C : ℝ) : Prop :=
  ∀ {A : Type u} [Fintype A] {k : ℕ} (P : Fin k → ProbDist A) (f : Fin k → A → ℝ),
    let d := fun i => ∑ a, (P i).pmf a * f i a
    let V := ∑ i, ∑ a, (P i).pmf a * (f i a - d i)^2
    let T := ∑ i, ∑ a, (P i).pmf a * |f i a - d i|^3
    0 < V → ∀ t : ℝ,
      |(∑ y : Fin k → A, if (∑ i, f i (y i)) ≤ (∑ i, d i) + √V * t
        then (trueWordLaw P).pmf y else 0) - stdNormalCDF t| ≤ C * T / (√V)^3

/-- Uniform two-sided estimate, also usable at converse thresholds. -/
theorem multiTrueMiss_berry {C B : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{u} C)
    (Q : ProbDist Y) (R : Fin n → ProbDist Y) (hQ : ∀ y, 0 < Q.pmf y)
    (hb : ∀ i y, |trueRowLog Q (R i) y - trueRowMean Q (R i)| ≤ B)
    (hv : 0 < ∑ i, trueRowVar Q (R i)) (t : ℝ) :
    let σ := √(∑ i, trueRowVar Q (R i))
    |multiTrueMiss Q R ((∑ i, trueRowMean Q (R i)) + σ * t) - stdNormalCDF t| ≤ C * B / σ := by
  intro σ
  rw [multiTrueMiss_cdf Q R hQ]
  refine (hBE R (fun i => trueRowLog Q (R i)) hv t).trans ?_
  let V := ∑ i, trueRowVar Q (R i)
  have hs : 0 < σ := Real.sqrt_pos.2 hv
  have he : σ^2 = V := Real.sq_sqrt hv.le
  have ht : (∑ i, ∑ y, (R i).pmf y * |trueRowLog Q (R i) y - trueRowMean Q (R i)|^3)
      ≤ B * V := by
    unfold V trueRowVar
    simp_rw [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun y _ => ?_
    rw [pow_succ, sq_abs, mul_left_comm B, mul_comm B]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb i y) (sq_nonneg _)) ((R i).nonneg _)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc.le)
    (pow_nonneg hs.le 3)).trans_eq ?_
  rw [← he]
  field_simp

theorem multiTrueMiss_positive {C B : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{u} C)
    (Q : ProbDist Y) (R : Fin n → ProbDist Y) (hQ : ∀ y, 0 < Q.pmf y)
    (hb : ∀ i y, |trueRowLog Q (R i) y - trueRowMean Q (R i)| ≤ B)
    (hv : 0 < ∑ i, trueRowVar Q (R i)) {ε τ t : ℝ}
    (ht : stdNormalCDF t = ε - 2 * τ) (hτ : C * B ≤ τ * √(∑ i, trueRowVar Q (R i))) :
    multiTrueMiss Q R ((∑ i, trueRowMean Q (R i)) + √(∑ i, trueRowVar Q (R i)) * t) ≤
      ε - τ := by
  have h := (abs_le.mp (multiTrueMiss_berry hc hBE Q R hQ hb hv t)).2
  have h' := (div_le_iff₀ (Real.sqrt_pos.2 hv)).2 hτ
  linarith only [h, h', ht]

/-- One bound for the entire fixed alphabet, independent of the composition. -/
theorem trueRow_bound {I : Type*} [Fintype I] (Q : ProbDist Y) (P : I → ProbDist Y) :
    ∃ B : ℝ, ∀ i y, |trueRowLog Q (P i) y - trueRowMean Q (P i)| ≤ B := by
  let f (i : I) (y : Y) := |trueRowLog Q (P i) y - trueRowMean Q (P i)|
  refine ⟨∑ i, ∑ y, f i y, fun i y => ?_⟩
  have hp (j : I) (a : Y) : 0 ≤ f j a := abs_nonneg _
  exact (single_le_sum (f := f i) (fun a _ => hp i a) (mem_univ y)).trans
    (single_le_sum (f := fun j => ∑ a, f j a)
      (fun j _ => sum_nonneg fun a _ => hp j a) (mem_univ i))

/-- The innocent row is indexed by none. Both sums use precisely the
active counts, including when several inputs have identical output laws. -/
theorem trueWord_composition {I : Type*} [Fintype I] [DecidableEq I]
    (P : Option I → ProbDist Y) (x : Fin n → Option I)
    (hQ : ∀ y, 0 < (P none).pmf y) :
    let Q := P none
    let m := fun i : I => (univ.filter fun j => x j = some i).card
    (∑ j, trueRowMean Q (P (x j))) = ∑ i, (m i : ℝ) * trueRowMean Q (P (some i)) ∧
    (∑ j, trueRowVar Q (P (x j))) = ∑ i, (m i : ℝ) * trueRowVar Q (P (some i)) := by
  intro Q m
  have hz (y : Y) : trueRowLog Q Q y = 0 := by
    unfold trueRowLog
    rw [div_self (show Q.pmf y ≠ 0 from (hQ y).ne'), log_one]
  have hd : trueRowMean Q Q = 0 := by simp [trueRowMean, hz]
  have hv : trueRowVar Q Q = 0 := by simp [trueRowVar, hz, hd]
  have hg (f : ProbDist Y → ℝ) (h : f (P none) = 0) :
      (∑ j, f (P (x j))) = ∑ i, (m i : ℝ) * f (P (some i)) := by
    rw [← sum_fiberwise' univ x (fun i => f (P i)), Fintype.sum_option]
    simp [h, nsmul_eq_mul, m]
  exact ⟨hg _ hd, hg _ hv⟩

/-- Zero variance at the real target persists under the exact floors. -/
theorem trueWord_floor_zero {I : Type*} [Fintype I] (b v : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hv : ∀ i, 0 ≤ v i) (h : ∑ i, b i * v i = 0) (r : ℝ) :
    ∑ i, (⌊r * b i⌋₊ : ℝ) * v i = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have he := (sum_eq_zero_iff_of_nonneg (f := fun j => b j * v j)
    (fun j _ => mul_nonneg (hb j) (hv j))).mp h i hi
  rcases mul_eq_zero.mp he with h | h <;> simp [h]

open Filter in
/-- Apply to the bounded rounding error from multiShell_round with
V = v · b, W = v · m and D = C B. -/
theorem trueWord_variance_budget {V : ℝ} (hv : 0 < V) (D E : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℝ,
      |W - (√(n:ℝ) - (n:ℝ)^(3/16:ℝ)) * V| ≤ E →
      0 < W ∧ D ≤ (n:ℝ)^(-(1/8:ℝ)) * √W := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop ((D^2 + |E| + 1) / V + 1))] with n hn hx
  intro W hw
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  let x := (n:ℝ)^(1/4:ℝ)
  have hx₁ : 1 ≤ x := Real.one_le_rpow hn' (by norm_num)
  have hs : x^2 = √(n:ℝ) := by
    unfold x
    rw [sq, ← Real.rpow_add hn₀, Real.sqrt_eq_rpow]
    norm_num
  have hr : (n:ℝ)^(3/16:ℝ) ≤ x := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have h₁ : D^2 + |E| + 1 ≤ (x - 1) * V := (div_le_iff₀ hv).mp (by
    change _ ≤ x at hx
    linarith)
  have h₂ : D^2 * x < W := by
    rw [← hs] at hw
    nlinarith only [(abs_le.mp hw).1, mul_le_mul_of_nonneg_right hr hv.le,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ x by positivity),
      mul_le_mul_of_nonneg_left hx₁ (abs_nonneg E), le_abs_self E, hx₁]
  refine ⟨lt_of_le_of_lt (by positivity) h₂, ?_⟩
  rw [Real.rpow_neg hn₀.le, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq ((n:ℝ)^(1/8:ℝ)), ← Real.rpow_add hn₀,
    show (1/8:ℝ) + 1/8 = 1/4 by norm_num]
  exact h₂.le

end

open Lean in
run_cmd do
  for decl in [``trueRowMean_kl, ``trueRowVar_nonneg, ``trueWord_log, ``multiTrueMiss_cdf, ``trueWord_moments,
      ``multiTrueMiss_zero, ``multiTrueMiss_berry, ``multiTrueMiss_positive,
      ``trueRow_bound, ``trueWord_composition, ``trueWord_floor_zero, ``trueWord_variance_budget] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
