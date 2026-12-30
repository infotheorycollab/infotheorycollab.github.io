import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CoupledTesting
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PlotkinBalance

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

noncomputable section

variable {m n : ℕ}

def disagreement (x : Fin m → ℝ) (i j : Fin m) : ℝ := (1 - x i * x j)/2

def pairWeight (u : Fin m → ℝ) (T : ℝ) (ij : Fin m × Fin m) : ℝ :=
  (if ij.1 = ij.2 then 0 else u ij.1 * u ij.2) / T

theorem weight_sum (u : Fin m → ℝ) (T : ℝ)
    (h : (∑ i, ∑ j, if i = j then (0 : ℝ) else u i * u j) = T) (ht : 0 < T) :
    ∑ ij, pairWeight u T ij = 1 := by
  simp only [pairWeight, Fintype.sum_prod_type, ← Finset.sum_div, h, div_self ht.ne']

theorem weight_error (u e : Fin m → ℝ) (T : ℝ) :
    (∑ ij, pairWeight u T ij * (e ij.1 + e ij.2)) =
      2 * (∑ i, u i * ((∑ j, u j) - u i) * e i) / T := by
  have row (i : Fin m) : (∑ j, if i = j then (0 : ℝ) else u i * u j) =
      u i * ((∑ j, u j) - u i) := by
    have h (j : Fin m) : (if i = j then (0 : ℝ) else u i * u j) =
        u i * u j - (if i = j then u i * u i else 0) := by
      by_cases he : i = j <;> simp [he]
    simp_rw [h]
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
  have he (i j : Fin m) : pairWeight u T (i,j) = pairWeight u T (j,i) := by
    simp [pairWeight, eq_comm, mul_comm]
  simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  have h₂ : (∑ i, ∑ j, pairWeight u T (i,j) * e j) =
      ∑ i, ∑ j, pairWeight u T (i,j) * e i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [he]
  rw [h₂]
  simp only [pairWeight, ← Finset.sum_mul, ← Finset.sum_div, row, div_mul_eq_mul_div]
  ring

theorem pair_average (u e : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (T c d f b : ℝ) (hu : ∀ i, 0 ≤ u i) (ht : 0 < T)
    (h : (∑ i, ∑ j, if i = j then (0 : ℝ) else u i * u j) = T)
    (hx : ∀ t i, -1 ≤ x t i ∧ x t i ≤ 1)
    (hf : ∀ t, (∑ i, ∑ j, if i = j then (0 : ℝ) else
      u i * u j * disagreement (x t) i j) / T ≤ f)
    (he : ∀ i j, i ≠ j → Real.exp (-(∑ t, (c + (d-c) * disagreement (x t) i j)) - b)
      ≤ e i + e j) :
    Real.exp (-(n : ℝ) * max c ((1-f)*c + f*d) - b) ≤
      2 * (∑ i, u i * ((∑ j, u j) - u i) * e i) / T := by
  let w := pairWeight u T
  have h₀ (ij : Fin m × Fin m) : 0 ≤ w ij := by
    unfold w pairWeight
    split <;> exact div_nonneg (by first | exact le_rfl | exact mul_nonneg (hu _) (hu _)) ht.le
  have hw : ∑ ij, w ij = 1 := weight_sum u T h ht
  let δ := fun t (ij : Fin m × Fin m) => disagreement (x t) ij.1 ij.2
  have hδ (t : Fin n) : 0 ≤ (∑ ij, w ij * δ t ij) ∧ (∑ ij, w ij * δ t ij) ≤ f := by
    constructor
    · refine Finset.sum_nonneg fun ij _ => mul_nonneg (h₀ ij) ?_
      unfold δ disagreement
      have h₁ := hx t ij.1
      have h₂ := hx t ij.2
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁.2) (by linarith : 0 ≤ 1 + x t ij.2),
        mul_nonneg (sub_nonneg.mpr h₂.2) (by linarith : 0 ≤ 1 + x t ij.1)]
    · simp only [w, δ, pairWeight, Fintype.sum_prod_type, div_mul_eq_mul_div, ite_mul,
        zero_mul, ← Finset.sum_div]
      exact hf t
  let F := fun ij => -(∑ t, (c + (d-c) * δ t ij)) - b
  have hd := coupled_drift w hw δ c d f hδ
  have hmean : -(n : ℝ) * max c ((1-f)*c + f*d) - b ≤ ∑ ij, w ij * F ij := by
    simp only [F, mul_sub (w _) _ b, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hw]
    linarith only [hd]
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (p := F)
    (fun i _ => h₀ i) hw (fun i _ => Set.mem_univ (F i))
  simp only [smul_eq_mul] at hj
  rw [← weight_error]
  refine (Real.exp_le_exp.mpr hmean).trans (hj.trans (Finset.sum_le_sum ?_))
  intro ij _
  by_cases hij : ij.1 = ij.2
  · simp [w, pairWeight, hij]
  · exact mul_le_mul_of_nonneg_left (he _ _ hij) (h₀ ij)

def plotkinFraction (m : ℕ) : ℝ :=
  2 * (↑(m/2 : ℕ) : ℝ) * ↑(m-m/2 : ℕ) / ((m : ℝ) * (m-1))

theorem uniform_pair_average (e : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (c d b : ℝ) (hm : 2 ≤ m) (hx : ∀ t i, -1 ≤ x t i ∧ x t i ≤ 1)
    (he : ∀ i j, i ≠ j → Real.exp (-(∑ t, (c + (d-c) * disagreement (x t) i j)) - b)
      ≤ e i + e j) :
    -Real.log (2 * (1 / (m : ℝ) * ∑ i, e i)) ≤
      (n : ℝ) * max c ((1-plotkinFraction m)*c + plotkinFraction m*d) + b := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have ht : 0 < (m : ℝ) * (m-1) := mul_pos (by linarith) (by linarith)
  have h : (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else 1 * 1) =
      (m : ℝ) * (m-1) := by
    have hi (i j : Fin m) : (if i = j then (0 : ℝ) else 1 * 1) =
        1 - if i = j then (1 : ℝ) else 0 := by split <;> norm_num
    simp_rw [hi]
    simp [Finset.sum_sub_distrib]
    ring
  have hf (t : Fin n) : (∑ i, ∑ j, if i = j then (0 : ℝ) else
      1 * 1 * disagreement (x t) i j) / ((m : ℝ) * (m-1)) ≤ plotkinFraction m := by
    simp only [one_mul, plotkinFraction]
    exact div_le_div_of_nonneg_right (plotkin_disagreement_sum (x t) (hx t)) ht.le
  have H := pair_average (fun _ => 1) e x _ c d _ b (fun _ => zero_le_one) ht h hx hf he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul, ← Finset.mul_sum] at H
  have heq : 2 * (((m : ℝ)-1) * ∑ i, e i) / ((m : ℝ) * (m-1)) =
      2 * (1 / (m : ℝ) * ∑ i, e i) := by
    have h₁ : (m : ℝ) ≠ 0 := by linarith
    have h₂ : (m : ℝ)-1 ≠ 0 := by linarith
    field_simp
  rw [heq] at H
  have hl := Real.log_le_log (Real.exp_pos _) H
  rw [Real.log_exp] at hl
  linarith only [hl]

theorem prior_pair_average (π e : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (c d b : ℝ) (hcd : c ≤ d) (hp : ∀ i, 0 ≤ π i) (he₀ : ∀ i, 0 ≤ e i)
    (hπ : ∑ i, π i = 1) (hs : ∑ i, π i ^ 2 < 1)
    (hx : ∀ t i, -1 ≤ x t i ∧ x t i ≤ 1)
    (he : ∀ i j, i ≠ j → Real.exp (-(∑ t, (c + (d-c) * disagreement (x t) i j)) - b)
      ≤ e i + e j) :
    let T := 1 - ∑ i, π i ^ 2
    T / 2 * Real.exp (-(n : ℝ) * (c + (d-c)/(2*T)) - b) ≤ ∑ i, π i * e i := by
  intro T
  have ht : 0 < T := sub_pos.mpr hs
  have H := pair_average π e x T c d (1/(2*T)) b hp ht (prior_distinct_mass π hπ)
    hx (fun t => prior_disagreement π (x t) hπ hs (hx t)) he
  have hmax : max c ((1 - 1/(2*T))*c + 1/(2*T)*d) = c + (d-c)/(2*T) := by
    rw [show (1 - 1/(2*T))*c + 1/(2*T)*d = c + (d-c)/(2*T) by ring]
    exact max_eq_right (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hcd) (by positivity)))
  rw [hmax, hπ] at H
  have hbound : (∑ i, π i * (1 - π i) * e i) ≤ ∑ i, π i * e i := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (he₀ i)
    nlinarith [sq_nonneg (π i)]
  linarith only [(le_div_iff₀ ht).mp H, hbound]

end
open Lean Elab Command in
run_cmd do
  for result in #[``weight_sum, ``weight_error, ``pair_average, ``uniform_pair_average, ``prior_pair_average] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
