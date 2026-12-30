import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathMoments
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RewardDecay
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalTelescoping
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The actual Poisson derivatives give a continuous exponentially decaying
Markov renewal reward, expressed with the same signed path coefficients. -/

noncomputable section

open Filter Set
open scoped Topology Matrix

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

set_option maxHeartbeats 500000 in
private theorem hasDerivAt_weighted_exp {ι : Type*} (r w : ι → ℝ)
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) (hw : Summable fun i => |w i|) (x : ℝ) :
    HasDerivAt (fun z => ∑' i, w i * Real.exp (-(r i * z)))
      (∑' i, w i * (-r i * Real.exp (-(r i * x)))) x := by
  let A := |x| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let f := fun i y => w i * Real.exp (-(r i * y))
  let f₁ := fun i y => w i * (-r i * Real.exp (-(r i * y)))
  have hder (i : ι) (y : ℝ) : HasDerivAt (f i) (f₁ i y) y := by
    have he := (((hasDerivAt_id y).const_mul (r i)).neg.exp).const_mul (w i)
    simpa only [f, f₁, Pi.neg_apply, id_eq, mul_one, mul_comm (Real.exp _)] using he
  have hbound (i : ι) (y : ℝ) (hy : y ∈ Ioo (-A) A) : ‖f₁ i y‖ ≤ |w i| * Real.exp A := by
    have hj : -(r i * y) ≤ A := calc
      _ ≤ |r i * y| := neg_le_abs _
      _ = r i * |y| := by rw [abs_mul, abs_of_nonneg (hr i).1]
      _ ≤ |y| := mul_le_of_le_one_left (abs_nonneg _) (hr i).2
      _ ≤ A := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    change ‖w i * (-r i * Real.exp (-(r i * y)))‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_eq_abs (w i), Real.norm_eq_abs (-r i), abs_neg,
      abs_of_nonneg (hr i).1, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_pos _).le (hr i).2 |>.trans (Real.exp_le_exp.mpr hj))
      (abs_nonneg _)
  have hx : x ∈ Ioo (-A) A := by
    exact ⟨by dsimp [A]; linarith [neg_abs_le x], by dsimp [A]; linarith [le_abs_self x]⟩
  have hw' : Summable w := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hw)
  have h0 : Summable (fun i => f i 0) := by
    simpa only [f, mul_zero, neg_zero, Real.exp_zero, mul_one] using hw'
  have hMajor : Summable (fun i => |w i| * Real.exp A) := hw.mul_right (Real.exp A)
  exact hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f₁) hMajor isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun i y _ => hder i y) hbound
    (show (0 : ℝ) ∈ Ioo (-A) A from ⟨neg_lt_zero.mpr hA, hA⟩) h0 hx

/-- The actual rescaled derivative reward, before periodization. -/
def dstDerivativeReward {s : ℕ} (F : Fin s → ℝ → ℝ) (i : Fin s) (x : ℝ) : ℝ :=
  -(Real.exp x * deriv (iteratedDeriv 2 (F i)) (Real.exp x))

/-- The reward is the exponential mixture with ordinary rates multiplied
by Poisson count, so its Fourier transform is a gamma transform. -/
theorem dstDerivativeReward_eq_path_series {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ)
    (hrec : ∀ i z, deriv (F i) z + F i z = a i + b i * z + ∑ j, F j (M.P i j * z))
    (i : Fin s) (x : ℝ) :
    let V := M.prodUInv *ᵥ fun j => iteratedDeriv 2 (F j) 0
    let W := dstPathAtomWeight M V i
    let r := dstPathAtomRate M i
    dstDerivativeReward F i x =
      ∑' p : DSTPathAtom s, W p * (r p * Real.exp x * Real.exp (-(r p * Real.exp x))) := by
  intro V W r
  have hr (p : DSTPathAtom s) : r p ∈ Icc (0 : ℝ) 1 :=
    ⟨(dstPathRate_pos_le_one M i p.2).1.le, (dstPathRate_pos_le_one M i p.2).2⟩
  have hw : Summable fun p => |W p| := by
    simpa only [W, Real.rpow_zero, mul_one] using summable_dstPathAtomWeight_shift M V i (a := 0) (by norm_num)
  have hFn : iteratedDeriv 2 (F i) = fun z => ∑' p, W p * Real.exp (-(r p * z)) :=
    funext fun z => dstAffine_second_deriv_eq_path_exp M F a b hF hrec i z
  rw [dstDerivativeReward, hFn, (hasDerivAt_weighted_exp r W hr hw (Real.exp x)).deriv,
    ← neg_mul, ← tsum_mul_left]
  exact tsum_congr fun p => by ring

/-- The path estimate at shift `-1/2` proves the exponential envelope
required for the key renewal theorem. -/
theorem dstDerivativeReward_exp_decay {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ)
    (hrec : ∀ i z, deriv (F i) z + F i z = a i + b i * z + ∑ j, F j (M.P i j * z)) :
    IsExpDecayReward (dstDerivativeReward F) := by
  let V := M.prodUInv *ᵥ fun j => iteratedDeriv 2 (F j) 0
  have hEach (i : Fin s) : Continuous (dstDerivativeReward F i) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |dstDerivativeReward F i x| ≤ C * Real.exp (-|x| / 2) := by
    let W := dstPathAtomWeight M V i
    let r := dstPathAtomRate M i
    have hr (p : DSTPathAtom s) : 0 < r p := (dstPathRate_pos_le_one M i p.2).1
    have hr1 (p : DSTPathAtom s) : r p ≤ 1 := (dstPathRate_pos_le_one M i p.2).2
    have hw : Summable fun p => |W p| / Real.sqrt (r p) := by
      have hs := summable_dstPathAtomWeight_shift M V i (a := -(1 / 2)) (by norm_num)
      refine hs.congr fun p => ?_
      change |W p| * r p ^ (-(1 / 2)) = |W p| / Real.sqrt (r p)
      rw [Real.rpow_neg (hr p).le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have heq := funext (dstDerivativeReward_eq_path_series M F a b hF hrec i)
    rw [heq]
    exact continuous_and_exp_decay_reward_series r W hr hr1 hw
  choose C hC hBound using fun i => (hEach i).2
  refine ⟨fun i => (hEach i).1, ∑ i, C i, 1 / 2, Finset.sum_nonneg (fun i _ => hC i), by norm_num,
    fun i x => (hBound i x).trans ?_⟩
  rw [show -|x| / 2 = -(1 / 2 : ℝ) * |x| by ring]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (Real.exp_nonneg _)

/-- The second derivative rescaled by the Poisson count in log coordinates. -/
def dstLogSecondDeriv {s : ℕ} (F : Fin s → ℝ → ℝ) (i : Fin s) (x : ℝ) : ℝ :=
  Real.exp x * iteratedDeriv 2 (F i) (Real.exp x)

/-- The affine second-derivative equation makes `-zC′` the exact renewal
residual of `zC`. -/
theorem dstLogSecondDeriv_sub_renewalOp {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ) (hF : ∀ i, ContDiff ℝ ⊤ (F i))
    (hrec : ∀ i z, deriv (F i) z + F i z = a i + b i * z + ∑ j, F j (M.P i j * z))
    (i : Fin s) (x : ℝ) :
    dstLogSecondDeriv F i x - renewalOp M (dstLogSecondDeriv F) i x = dstDerivativeReward F i x := by
  have harg (j : Fin s) : Real.exp (x - M.cost i j) = M.P i j * Real.exp x := by
    rw [PosMarkov.cost, sub_neg_eq_add, Real.exp_add, Real.exp_log (M.pos i j), mul_comm]
  have hsum : renewalOp M (dstLogSecondDeriv F) i x = Real.exp x *
      ∑ j, M.P i j ^ 2 * iteratedDeriv 2 (F j) (M.P i j * Real.exp x) := by
    simp only [renewalOp, dstLogSecondDeriv, harg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [dstDerivativeReward, dstLogSecondDeriv, hsum,
    ← dstAffine_second_derivative_ode M F a b hF hrec i (Real.exp x)]
  ring

/-- For a lattice source, the renewal limit of the actual rescaled
derivative exists in the same phase as the other DST profiles. -/
theorem dstLogSecondDeriv_tendsto_lattice {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ)
    (hrec : ∀ i z, deriv (F i) z + F i z = a i + b i * z + ∑ j, F j (M.P i j * z))
    (hJ : JansonRenewalInput) {d : ℝ} (hd : M.IsLattice d) (i : Fin s) :
    Tendsto (fun x => dstLogSecondDeriv F i x - latticeRenewalLimit M d (dstDerivativeReward F) i x)
      atTop (𝓝 0) := by
  have hLeft (j : Fin s) : Tendsto (dstLogSecondDeriv F j) atBot (𝓝 0) := by
    have ha := (hF j).iterated_deriv 2 0 (mem_univ _)
    have hc : ContinuousAt (iteratedDeriv 2 (F j)) 0 := by
      rw [iteratedDeriv_eq_iterate]
      exact ha.continuousAt
    change Tendsto (fun x : ℝ => Real.exp x * iteratedDeriv 2 (F j) (Real.exp x)) atBot (𝓝 (0 : ℝ))
    simpa only [Function.comp_apply, zero_mul] using
      Real.tendsto_exp_atBot.mul (hc.tendsto.comp Real.tendsto_exp_atBot)
  have hRes : (fun i x => dstLogSecondDeriv F i x - renewalOp M (dstLogSecondDeriv F) i x) =
      dstDerivativeReward F := funext fun j => funext fun x =>
    dstLogSecondDeriv_sub_renewalOp M F a b (fun t => (hF t).contDiff) hrec j x
  have hDecay := dstDerivativeReward_exp_decay M F a b hF hrec
  have hSeries (x : ℝ) : dstLogSecondDeriv F i x = renewalSeries M (dstDerivativeReward F) i x := by
    have he := eq_renewalSeries_of_left_limit M (dstLogSecondDeriv F) hLeft (by rwa [hRes]) i x
    simpa only [hRes] using he
  simpa only [hSeries] using ((hJ M (dstDerivativeReward F) hDecay).2 d hd).2 i

end InfoTheory.PaperProofs.MarkovLz78Oscillations
