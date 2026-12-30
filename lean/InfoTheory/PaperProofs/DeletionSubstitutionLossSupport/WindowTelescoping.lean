import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WindowDecay
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}
open ScalarIntegral
variable {m h k : ℕ} [NeZero b] {δ s : ℝ}

theorem telescoping_sum (N h : ℕ) (F : ℕ → ℝ) (hF : ∀ j, F j ≤ 0) :
    (h:ℝ)*F N ≤ ∑ k ∈ Finset.range N, (F (min (k+h) N)-F (min k N)) := by
  let g := fun k => F (min k N)
  have he := Finset.sum_range_add g h N
  rw [Nat.add_comm h N,Finset.sum_range_add] at he
  have ht : (∑ j ∈ Finset.range h, g (N+j)) = h*F N := by
    have hmin (j : ℕ) : min (N+j) N = N := min_eq_right (by omega)
    simp [g,hmin]
  rw [ht] at he
  have h₀ : (∑ j ∈ Finset.range h, g j) ≤ 0 := Finset.sum_nonpos fun j _ => hF _
  have hr : (∑ k ∈ Finset.range N, g (k+h)) = ∑ k ∈ Finset.range N, g (h+k) :=
    Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]
  change _ ≤ ∑ k ∈ Finset.range N, (g (k+h)-g k)
  rw [Finset.sum_sub_distrib,hr]
  linarith

theorem exp_sum_mean (N : ℕ) (hN : 0 < N) (a : ℕ → ℝ) :
    exp ((∑ k ∈ Finset.range N, a k)/(N:ℝ)) ≤
      (∑ k ∈ Finset.range N, exp (a k))/(N:ℝ) := by
  have hw : (∑ _j ∈ Finset.range N, (N:ℝ)⁻¹) = 1 := by simp [hN.ne']
  have he := convexOn_exp.map_sum_le
    (fun _ _ => by positivity : ∀ j ∈ Finset.range N, 0 ≤ (N:ℝ)⁻¹) hw
    (fun j _ => Set.mem_univ (a j))
  simpa only [smul_eq_mul,Finset.sum_div,inv_mul_eq_div] using he

theorem window_telescoping (N h : ℕ) (hN : 0 < N) (hh : 1 ≤ h) (ha : h ≤ N)
    (A : ℕ → ℝ) (hA : ∀ n, 0 < A n) (hA' : Antitone A) (h0 : A 0 = 1)
    (Z : ℕ → ℝ) (hz : ∀ k, k+h ≤ N → A (k+h) ≤ A k * (1-Z k)) :
    exp ((h:ℝ)*log (A N)/N) ≤
      1-(∑ k ∈ Finset.range (N-h+1), Z k)/(N:ℝ) := by
  let F := fun k => log (A k)
  have hf : ∀ k, F k ≤ 0 := fun k => log_nonpos (hA k).le ((hA' (Nat.zero_le k)).trans_eq h0)
  let d := fun k => F (min (k+h) N)-F (min k N)
  refine le_trans (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (telescoping_sum N h F hf) (by positivity : 0 ≤ (N:ℝ))))
    ((exp_sum_mean N hN d).trans ?_)
  have he (k : ℕ) (hk : k < N) :
      exp (d k) ≤ 1-(if k < N-h+1 then Z k else 0) := by
    unfold d F
    rw [exp_sub,exp_log (hA _),exp_log (hA _),min_eq_left hk.le,div_le_iff₀ (hA _)]
    split
    · rw [min_eq_left (show k+h ≤ N by omega),mul_comm]
      exact hz k (by omega)
    rw [sub_zero,one_mul]
    exact hA' (le_min (by omega) hk.le)
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  refine le_trans (Finset.sum_le_sum fun k hk => he k (Finset.mem_range.mp hk)) ?_
  have hi : (Finset.range N).filter (fun k => k < N-h+1) = Finset.range (N-h+1) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp only [Finset.sum_sub_distrib,← Finset.sum_filter,hi,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,sub_mul,one_mul,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),le_refl]

run_cmd do
  for result in #[``telescoping_sum, ``exp_sum_mean, ``window_telescoping] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
