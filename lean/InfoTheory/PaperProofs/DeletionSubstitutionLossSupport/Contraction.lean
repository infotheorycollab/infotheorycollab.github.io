import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WeakComparison

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open Filter Topology

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem variance_order_error (p : ProbDist ι) (x : ι → E) (z : ι → F)
    {a : ι → ℝ} (h : ∀ q, halfVariance q x ≤ halfVariance q z + cost q a)
    {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hz : ∀ i, ‖z i‖ ≤ R)
    (n : ℕ) (hn : R/√(n+1:ℝ) ≤ 1/2) :
    information p x ≤ information p z + cost p a + 32*R^4/(n+1:ℝ) := by
  let N := (n+1:ℝ)
  have hN : 0 < N := by unfold N; positivity
  let b := fun i => a i/N+32*R^4/N^2
  have hb (q : ProbDist ι) : cost q b = cost q a/N + 32*R^4/N^2 := by
    simp only [cost,b,mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div,
      ← Finset.sum_mul,q.sum_one,one_mul]
  have hc : Compares (gaussian (weakSignal n x)) (gaussian (weakSignal n z)) b := by
    intro q
    have hv : halfVariance q x/N ≤ (halfVariance q z + cost q a)/N :=
      div_le_div_of_nonneg_right (h q) hN.le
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
theorem variance_order (p : ProbDist ι) (x : ι → E) (z : ι → F)
    {a : ι → ℝ} (h : ∀ q, halfVariance q x ≤ halfVariance q z + cost q a) :
    information p x ≤ information p z + cost p a := by
  let R := (∑ i, ‖x i‖) + ∑ i, ‖z i‖
  have hR : 0 ≤ R := by unfold R; positivity
  have hx (i : ι) : ‖x i‖ ≤ R := le_add_of_le_of_nonneg
    (Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)) (by positivity)
  have hz (i : ι) : ‖z i‖ ≤ R := le_add_of_nonneg_of_le (by positivity)
    (Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i))
  have hn : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by simp) tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := R)).div_atTop (tendsto_sqrt_atTop.comp hn)
  have hl := (tendsto_const_nhds (x := information p z + cost p a)).add
    ((tendsto_const_nhds (x := 32*R^4)).div_atTop hn)
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hh
  exact variance_order_error p x z h hR hx hz n (le_of_lt hh)


theorem mean_energy (p : ProbDist ι) (x : ι → E) :
    halfVariance p x = cost p (fun i => ‖x i‖^2/2) - ‖mean p x‖^2/2 := by
  have hi : (∑ i, p.pmf i * ⟪x i,mean p x⟫) = ‖mean p x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; unfold mean
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have he (i : ι) : p.pmf i * (‖center p x i‖^2/2) =
      p.pmf i * (‖x i‖^2/2) - p.pmf i * ⟪x i,mean p x⟫ +
        p.pmf i * (‖mean p x‖^2/2) := by
    rw [center,norm_sub_sq_real]
    ring
  simp only [halfVariance,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    hi,← Finset.sum_mul,p.sum_one,cost]
  ring

theorem contracted_divergence (p : ProbDist ι) (x : ι → E) (z : ι → F)
    (h : ∀ q, ‖mean q z‖ ≤ ‖mean q x‖) : divergence p z ≤ divergence p x := by
  let a i := ‖x i‖^2/2 - ‖z i‖^2/2
  have ha (q) : cost q a = cost q (fun i => ‖x i‖^2/2) - cost q (fun i => ‖z i‖^2/2) := by
    simp only [cost,a,mul_sub,Finset.sum_sub_distrib]
  have hv (q) : halfVariance q x ≤ halfVariance q z + cost q a := by
    rw [mean_energy,mean_energy,ha]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (h q) 2]
  have he := variance_order p x z hv
  rw [information_eq,information_eq,ha] at he
  unfold cost at he
  linarith


run_cmd do
  for result in #[``variance_order_error, ``variance_order, ``mean_energy, ``contracted_divergence] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
