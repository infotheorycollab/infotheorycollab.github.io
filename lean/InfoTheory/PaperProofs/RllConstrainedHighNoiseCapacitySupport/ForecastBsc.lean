import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BscSignal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastBec

/-! The posterior denominator is bounded below by Bernoulli's
inequality. There is no need for a uniform bound on input probabilities. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

lemma posterior_quartic {b s m c a : ℝ} (hb : |b| ≤ 1/2) (hs : |s| ≤ m)
    (hm : 0 ≤ m) (hc : 0 < c) (ha : 0 < a) (h : c ≤ a*m) :
    m*deficit (b*s/m) ≤ (b^2/(2*c))*(a*s^2)+m*(b^2)^2 := by
  have hp : 0 < m := by
    by_contra! hn
    exact hc.not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos ha.le hn))
  have hu : |b*s/m| ≤ |b| := by
    rw [abs_div,abs_mul,abs_of_pos hp,div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have he := (deficit_sign le_rfl (show |b*s/m| ≤ 1 by linarith)).trans
    (deficit_quartic (abs_nonneg _) (hu.trans hb))
  apply (mul_le_mul_of_nonneg_left he hm).trans
  rw [mul_add,sq_abs]
  apply add_le_add
  · have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ b^2*s^2 by positivity)
    field_simp
    nlinarith only [hh]
  apply mul_le_mul_of_nonneg_left _ hm
  exact (pow_le_pow_left₀ (abs_nonneg _) hu 4).trans_eq (by rw [show 4 = 2*2 by decide,
    pow_mul,sq_abs])

variable {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
local notation "W" => bsc p hp hu

lemma forecast_floor (P : ProbDist (Words (n+1))) (y : Words n) :
    1-n*|1-2*p| ≤ (2:ℝ)^n*massAt W P y := by
  rw [massAt,← av_scale]
  conv => lhs; rw [← av_const P (1-n*|1-2*p|)]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (bsc_floor p hp hu (front n x) y) (P.nonneg x)

lemma posterior_signal (P : ProbDist (Words (n+1))) (hs : |1-2*p| ≤ 1/2)
    (hc : n*|1-2*p| < 1) :
    forecastGap W (dmcRow W) P ≤
      ((1-2*p)^2/(2*(1-n*|1-2*p|))) *
        (∑ y, (2:ℝ)^n*(signAt W P y)^2) + ((1-2*p)^2)^2 := by
  have he (b : Bool) : av (dmcRow W b) spin = (1-2*p)*spin b := by
    cases b <;> simp [av,dmcRow,bsc,spin] <;> ring
  rw [forecast_deficit W (dmcRow W) P he]
  have hh (y : Words n) := posterior_quartic hs (sign_at_bound W P y)
    (mass_pos W P y) (sub_pos.mpr hc) (show 0 < (2:ℝ)^n by positivity) (forecast_floor p hp hu P y)
  apply (sum_le_sum (s := univ) (fun y _ => hh y)).trans_eq
  rw [sum_add_distrib,← mul_sum,← sum_mul,mass_total,one_mul]

theorem WindowControl.bsc {P : ProbDist (Words (n+1))} {d : ℝ} {u : ℕ → ℝ}
    (h : WindowControl P d u) (hs : |1-2*p| ≤ 1/2)
    (hc : n*|1-2*p| < 1) :
    forecastGap W (dmcRow W) P ≤
      ((1-2*p)^2/(2*(1-n*|1-2*p|))) *
        (d^2+(1-2*p)^2*(∑ i ∈ range n, (u (i+1))^2)+(n:ℝ)^2*((1-2*p)^2)^2) +
        ((1-2*p)^2)^2 := by
  have ht : n*(1-2*p)^2 ≤ 1 := by
    apply le_trans _ hc.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_abs (1-2*p),abs_nonneg (1-2*p)]
  apply (posterior_signal p hp hu P hs hc).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (sub_pos.mpr hc).le))) le_rfl
  apply (signal_energy P p hp hu ht).trans
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) le_rfl
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h.mean 2
  rw [← sum_lag_reverse (fun j => (u j)^2) n]
  refine sum_le_sum fun i _ => ?_
  have hi : ∀ x : Words (n+1), bitAt i.val x = front n x i := by
    intro x; simp [bitAt,front,show i.val < n+1 by omega]; rfl
  have hh := (h.single i).corr
  simp only [hi] at hh
  have hx := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hx
  exact hx

end
run_cmd do
  for result in #[``posterior_quartic, ``forecast_floor, ``posterior_signal, ``WindowControl.bsc] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
