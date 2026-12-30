import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTTaylor
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalTelescoping
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Constructing normalized DST data from the Poisson equations

The summed marks equal the Poisson mean, so the normalized marks are
probability rows. A first derivative at the origin establishes the
centered left limit needed for the renewal representation.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstConst_eq_linear {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (c : ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (hzero : ∀ i, F i 0 = 0)
    (hrec : ∀ i x, deriv (F i) x + F i x = c + ∑ j, F j (M.P i j * x))
    (i : Fin s) {x : ℝ} (hx : 0 ≤ x) :
    F i x = c * x := by
  let q := fun j => deriv (F j)
  let q' := fun j => iteratedDeriv 2 (F j)
  have hq (j : Fin s) (y : ℝ) : HasDerivAt (q j) (q' j y) y := by
    have h2 : ContDiff ℝ (1 + 1) (F j) := (hF j).of_le le_top
    have h := (h2.differentiable_iteratedDeriv' 1 y).hasDerivAt
    simpa only [q, q', iteratedDeriv_succ (n := 1), iteratedDeriv_one] using h
  have hdiff (j : Fin s) : Differentiable ℝ (F j) := (hF j).differentiable (by simp)
  have hqrec (j : Fin s) (z : ℝ) :
      q' j z + q j z = ∑ k, M.P j k * q k (M.P j k * z) := by
    have hleft := (hq j z).add (hdiff j z).hasDerivAt
    have hright (k : Fin s) :
        HasDerivAt (fun y => F k (M.P j k * y)) (M.P j k * q k (M.P j k * z)) z := by
      have hd := (hdiff k (M.P j k * z)).hasDerivAt.comp z (hasDerivAt_const_mul (M.P j k))
      change HasDerivAt (fun y => F k (M.P j k * y))
        (q k (M.P j k * z) * M.P j k) z at hd
      rwa [mul_comm] at hd
    have hsum := (hasDerivAt_const z c).add
      (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hright k))
    have heq : (fun y => q j y + F j y) = fun y => c + ∑ k, F k (M.P j k * y) :=
      funext (hrec j)
    change HasDerivAt (fun y => q j y + F j y) (q' j z + q j z) z at hleft
    rw [heq] at hleft
    simpa only [zero_add] using hleft.unique hsum
  have hq0 (j : Fin s) : q j 0 = c := by
    simpa only [q, mul_zero, hzero, add_zero, Finset.sum_const_zero] using hrec j 0
  have hpos (j : Fin s) (z : ℝ) (hz : 0 ≤ z) : c ≤ q j z :=
    stochastic_rescaling_preserves_lower_bound M q q' c (fun k => (hq0 k).ge) hq
      (fun k y _ => hqrec k y) j hz
  have hneg (j : Fin s) (z : ℝ) (hz : 0 ≤ z) : -c ≤ -q j z := by
    apply stochastic_rescaling_preserves_lower_bound M
      (fun k y => -q k y) (fun k y => -q' k y) (-c) _ _ _ j hz
    · intro k; rw [hq0]
    · exact fun k y => (hq k y).neg
    · intro k y _
      simp only [mul_neg, ← Finset.sum_neg_distrib, ← neg_add, hqrec]
  have hconst (j : Fin s) (z : ℝ) (hz : 0 ≤ z) : q j z = c :=
    le_antisymm (neg_le_neg_iff.mp (hneg j z hz)) (hpos j z hz)
  apply eq_of_has_deriv_right_eq (f := F i) (g := fun y => c * y)
    (f' := fun _ => c) (a := 0) (b := x) _ _ (hdiff i).continuous.continuousOn
    (continuous_const.mul continuous_id).continuousOn _ x ⟨hx, le_rfl⟩
  · intro y hy
    simpa only [← hconst i y hy.1] using (hdiff i y).hasDerivAt.hasDerivWithinAt
  · exact fun y _ => (hasDerivAt_const_mul c).hasDerivWithinAt
  · simp [hzero i]

/-- Summing all scalar mark equations gives exactly one marked node per
Poisson insertion. -/
theorem dstMark_sum_eq_mean {s : ℕ} (M : PosMarkov s)
    (G : Fin s → Fin s → ℝ → ℝ)
    (hG : ∀ i j, ContDiff ℝ ⊤ (G i j)) (hzero : ∀ i j, G i j 0 = 0)
    (hrec : ∀ i j x, deriv (G i j) x + G i j x =
      M.P i j + ∑ k, G k j (M.P i k * x))
    (i : Fin s) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j, G i j x = x := by
  let S := fun i x => ∑ j, G i j x
  have hs (i : Fin s) : ContDiff ℝ ⊤ (S i) := ContDiff.sum fun j _ => hG i j
  have hs0 (i : Fin s) : S i 0 = 0 := by simp [S, hzero]
  have hsumDiff (i : Fin s) (x : ℝ) : deriv (S i) x = ∑ j, deriv (G i j) x :=
    (HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => ((hG i j).differentiable (by simp) x).hasDerivAt)).deriv
  have hsrec (i : Fin s) (x : ℝ) :
      deriv (S i) x + S i x = 1 + ∑ k, S k (M.P i k * x) := by
    rw [hsumDiff]
    simp only [S, ← Finset.sum_add_distrib, hrec]
    rw [Finset.sum_add_distrib, M.row_sum, Finset.sum_comm]
  simpa only [S, one_mul] using dstConst_eq_linear M S 1 hs hs0 hsrec i hx

private theorem normalized_centered_left_limit
    (F : ℝ → ℝ) (a : ℝ) (hzero : F 0 = 0) (hder : HasDerivAt F a 0) :
    Tendsto (fun x => F (Real.exp x) / Real.exp x - a) atBot (𝓝 0) := by
  have h := (hder.tendsto_slope_zero_right.comp Real.tendsto_exp_atBot_nhdsGT).sub_const a
  simpa only [Function.comp_apply, zero_add, hzero, sub_zero, sub_self, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using h

/-- The affine Poisson equations and decay of the centered rewards give the
renewal data. The series identities, simplex condition, and increment
bounds follow from the equations. -/
def poissonDSTData_of_equations {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (G : Fin s → Fin s → ℝ → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (hG : ∀ i j, ContDiff ℝ ⊤ (G i j))
    (hFzero : ∀ i, F i 0 = 0) (hGzero : ∀ i j, G i j 0 = 0)
    (hFrec : ∀ i x, deriv (F i) x + F i x = 1 + x + ∑ j, F j (M.P i j * x))
    (hGrec : ∀ i j x, deriv (G i j) x + G i j x =
      M.P i j + ∑ k, G k j (M.P i k * x))
    (hFdecay : IsExpDecayReward (rewardF M (fun i x => F i (Real.exp x) / Real.exp x)))
    (hGdecay : ∀ j, IsExpDecayReward (rewardG M
      (fun i j x => G i j (Real.exp x) / Real.exp x) j)) :
    PoissonDSTData M := by
  let uF := fun i x => F i (Real.exp x) / Real.exp x
  let uG := fun i j x => G i j (Real.exp x) / Real.exp x
  have hFfirst (i : Fin s) : HasDerivAt (F i) 1 0 := by
    have hf := ((hF i).differentiable (by simp) 0).hasDerivAt
    have h := hFrec i 0
    simp only [hFzero, mul_zero, add_zero, Finset.sum_const_zero] at h
    rwa [h] at hf
  have hGfirst (i j : Fin s) : HasDerivAt (G i j) (M.P i j) 0 := by
    have hg := ((hG i j).differentiable (by simp) 0).hasDerivAt
    have h := hGrec i j 0
    simp only [hGzero, mul_zero, add_zero, Finset.sum_const_zero] at h
    rwa [h] at hg
  have hGinc (i j : Fin s) (x u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
      M.eps * (v - u) ≤
        (if v = 0 then 0 else v * uG i j (x + Real.log v)) -
          (if u = 0 then 0 else u * uG i j (x + Real.log u)) :=
    dstMark_log_scaled_increment_ge M (fun k => G k j) j M.eps
      (fun k => hG k j) (fun k => hGzero k j) (fun k y => hGrec k j y)
      (fun k => M.eps_le k j) i x hu huv
  refine ⟨uF, uG, hFdecay, hGdecay, ?_, ?_, ?_, ?_, hGinc⟩
  · intro i x
    apply eq_renewalSeries_of_left_limit M (fun k y => uF k y - baselineF M k y) _ hFdecay
    intro k
    have h := normalized_centered_left_limit (F k) 1 (hFzero k) (hFfirst k)
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    have hη : etaRamp y = 0 := by
      unfold etaRamp
      rw [min_eq_left (hy.trans zero_le_one), max_eq_left hy]
    simp [uF, baselineF, hη]
  · intro i j x
    apply eq_renewalSeries_of_left_limit M (fun k y => uG k j y - baselineG M k j y) _ (hGdecay j)
    intro k
    have h := normalized_centered_left_limit (G k j) (M.P k j) (hGzero k j) (hGfirst k j)
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    have hη : etaRamp y = 0 := by
      unfold etaRamp
      rw [min_eq_left (hy.trans zero_le_one), max_eq_left hy]
    simp [uG, baselineG, hη]
  · intro i x
    simp only [uG, ← Finset.sum_div]
    rw [dstMark_sum_eq_mean M G hG hGzero hGrec i (Real.exp_pos x).le,
      div_self (Real.exp_pos x).ne']
  · intro i j x
    have h := hGinc i j x 0 1 le_rfl zero_lt_one
    have hm : M.eps ≤ uG i j x := by simpa using h
    exact M.eps_pos.le.trans hm

end InfoTheory.PaperProofs.MarkovLz78Oscillations
