import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PairCost

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open Filter Topology

theorem halfVariance_weak (p : ProbDist ι) (x : ι → E) (n : ℕ) :
    halfVariance p (weakSignal n x) = halfVariance p x / (n+1:ℝ) := by
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [← pair_identity,← mul_div_assoc,← pair_identity,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [weakSignal,weakSignal,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    inv_pow,Real.sq_sqrt (by positivity)]
  ring

theorem weak_bound (p : ProbDist ι) (x : ι → E) (n : ℕ)
    {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hn : R/√(n+1:ℝ) ≤ 1/2) :
    |info (gaussian (weakSignal n x)) p - halfVariance p x/(n+1:ℝ)| ≤
      16*R^4/(n+1:ℝ)^2 := by
  have hb (i : ι) : ‖weakSignal n x i‖ ≤ R / √(n+1:ℝ) := by
    rw [weakSignal,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_comm,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hx i) (by positivity)
  have he : 16*(R/√(n+1:ℝ))^4 = 16*R^4/(n+1:ℝ)^2 := by
    rw [div_pow,show (√(n+1:ℝ))^4 = (n+1:ℝ)^2 by rw [show 4=2*2 by decide,pow_mul,
      Real.sq_sqrt (by positivity)],mul_div_assoc]
  rw [gaussian_info,← halfVariance_weak,← he]
  exact small_information p _ (by positivity) hn hb

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem compare_finite_error (p : ProbDist ι) (x : ι → E) (z : ι → F)
    {e : ι → ℝ} {u : ℝ} (h : ∀ i j, ‖x i-x j‖^2 ≤ ‖z i-z j‖^2 + u + e i + e j)
    {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hz : ∀ i, ‖z i‖ ≤ R)
    (n : ℕ) (hn : R/√(n+1:ℝ) ≤ 1/2) :
    information p x ≤ information p z + cost p (fun i => u/4+e i/2) + 32*R^4/(n+1:ℝ) := by
  let N := (n+1:ℝ)
  have hN : 0 < N := by unfold N; positivity
  let a := fun i => u/4+e i/2
  let b := fun i => a i/N+32*R^4/N^2
  have hb (q : ProbDist ι) : cost q b = cost q a/N + 32*R^4/N^2 := by
    simp only [cost,b,mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div,
      ← Finset.sum_mul,q.sum_one,one_mul]
  have hc : Compares (gaussian (weakSignal n x)) (gaussian (weakSignal n z)) b := by
    intro q
    have hv : halfVariance q x/N ≤ (halfVariance q z + cost q a)/N :=
      div_le_div_of_nonneg_right (variance_compare q x z h) hN.le
    rw [add_div] at hv
    rw [hb]
    unfold N at *
    rw [show 32*R^4/(n+1:ℝ)^2 = 2*(16*R^4/(n+1:ℝ)^2) by ring]
    linarith [(abs_le.mp (weak_bound q x n hR hx hn)).2,(abs_le.mp (weak_bound q z n hR hz hn)).1]
  have hg := hc.copies n p
  rw [copies_info,copies_info] at hg
  have he : cost p (fun i => (n+1:ℝ)*b i) = cost p a + 32*R^4/N := by
    have he' : cost p (fun i => (n+1:ℝ)*b i) = N*cost p b := by
      unfold cost N
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he',hb]
    field_simp
  rw [he,← add_assoc] at hg
  exact hg

/-- Finite prior, arbitrary finite-dimensional signals. Splitting the signal
into independent weak copies avoids a differentiation under the integral. -/
theorem compare_finite (p : ProbDist ι) (x : ι → E) (z : ι → F)
    {e : ι → ℝ} {u : ℝ} (h : ∀ i j, ‖x i-x j‖^2 ≤ ‖z i-z j‖^2 + u + e i + e j) :
    information p x ≤ information p z + cost p (fun i => u/4+e i/2) := by
  let R := (∑ i, ‖x i‖) + ∑ i, ‖z i‖
  have hR : 0 ≤ R := by unfold R; positivity
  have hx (i : ι) : ‖x i‖ ≤ R := le_add_of_le_of_nonneg
    (Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)) (by positivity)
  have hz (i : ι) : ‖z i‖ ≤ R := le_add_of_nonneg_of_le (by positivity)
    (Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i))
  have hn : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by simp) tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := R)).div_atTop (tendsto_sqrt_atTop.comp hn)
  have hl := (tendsto_const_nhds (x := information p z + cost p (fun i => u/4+e i/2))).add
    ((tendsto_const_nhds (x := 32*R^4)).div_atTop hn)
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hh
  exact compare_finite_error p x z h hR hx hz n (le_of_lt hh)

run_cmd do
  for result in #[``halfVariance_weak, ``weak_bound, ``compare_finite_error, ``compare_finite] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
