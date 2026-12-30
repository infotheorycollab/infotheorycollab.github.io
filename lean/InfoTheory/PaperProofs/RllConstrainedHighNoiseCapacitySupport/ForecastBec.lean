import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastProxy

/-! Finite erasure-channel upper bound for every controlled window. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {n : ℕ} {P : ProbDist (Words (n+1))} {d : ℝ} {u : ℕ → ℝ}
  (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
local notation "E" => erasureDmc t ht hu

lemma sum_lag_reverse (f : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, f (n-i.val)) = ∑ j ∈ range n, f (j+1) := by
  rw [← Equiv.sum_comp (Fin.revPerm (n := n)),← Fin.sum_univ_eq_sum_range (fun j => f (j+1))]
  exact sum_congr rfl fun i _ => congrArg f (by simp [Fin.val_rev]; omega)

theorem WindowControl.bec (h : WindowControl P d u) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hv : ∀ k, 0 ≤ u k ∧ u k ≤ 1) :
    forecastGap E diracDist P ≤
      d^2/2+d^4 + t*(∑ j ∈ range n, deficit (u (j+1)))+(n:ℝ)^2*t^2 := by
  have he (b : Bool) : av (diracDist b) spin = (1:ℝ)*spin b := by simp [av,diracDist]
  rw [forecast_deficit E diracDist P he]
  simp only [one_mul]
  let f := fun y => deficit (signAt E P y/massAt E P y)
  rw [forecast_marginal E P f]
  have hy (x : Words n) :
      av (dmcRow ((E).power n) x) f ≤ av (revealLaw t ht hu n) (revealProxy d u) := by
    rw [reveal_row]
    unfold av
    rw [← sum_pmf_mul_comp]
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (proxy_bound t ht hu h hd (by linarith) hv x m) ((revealLaw t ht hu n).nonneg _)
  have hh := proxy_average (n := n) t ht hu d u
  rw [sum_lag_reverse (fun j => deficit (u j))] at hh
  refine le_trans ?_ (hh.trans (add_le_add (add_le_add (deficit_quartic hd hd')
    le_rfl) le_rfl))
  conv => rhs; rw [← av_const P (av _ _)]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hy (front n x)) (P.nonneg x)

end
run_cmd do
  for result in #[``sum_lag_reverse, ``WindowControl.bec] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
