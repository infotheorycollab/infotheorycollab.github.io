import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.TowerAsymptotics
import Lean.Util.CollectAxioms

/-! Rational logarithmic tilt bound and the rounded even moment order. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The rational upper bound on the logarithmic tilt used to select the moment order. -/
noncomputable def thetaUpper (s : ℝ) : ℝ := 2 * s + 2 * s ^ 3 / (3 * (1 - s ^ 2))

theorem thetaParam_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    2 * s ≤ thetaParam s ∧ thetaParam s ≤ thetaUpper s := by
  let f (k : ℕ) := (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * s ^ (2 * k + 1)
  have hlog : thetaParam s = Real.log (1 + s) - Real.log (1 - s) := by
    rw [thetaParam, zParam, one_div_div, Real.log_div (by linarith) (by linarith)]
  have hf : HasSum f (thetaParam s) := by
    rw [hlog]
    exact Real.hasSum_log_sub_log_of_abs_lt_one (by simpa [abs_of_pos hs0] using hs1)
  have hsq : s ^ 2 < 1 := by nlinarith [mul_pos hs0 (sub_pos.mpr hs1)]
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg s) hsq).mul_left (2 * s ^ 3 / 3)
  have htail : Summable (fun k : ℕ => f (k + 1)) :=
    hf.summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hterm (k : ℕ) : f (k + 1) ≤ (2 * s ^ 3 / 3) * (s ^ 2) ^ k := by
    have hpow : s ^ (2 * (k + 1) + 1) = s ^ 3 * (s ^ 2) ^ k := by
      rw [show 2 * (k + 1) + 1 = 3 + 2 * k by omega, pow_add, pow_mul]
    have hfrac : 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ (1 : ℝ) / 3 := by
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    unfold f
    rw [hpow]
    calc
      _ ≤ (2 * (1 / 3)) * (s ^ 3 * (s ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfrac (by norm_num)) (by positivity)
      _ = _ := by ring
  have hbound := htail.tsum_le_tsum hterm hg.summable
  rw [hg.tsum_eq] at hbound
  have hsplit := hf.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hf.tsum_eq] at hsplit
  have hf0 : f 0 = 2 * s := by simp [f]
  rw [hf0] at hsplit
  constructor
  · have hnonneg : 0 ≤ ∑' k, f (k + 1) := tsum_nonneg (by intro k; dsimp [f]; positivity)
    linarith
  · rw [thetaUpper]
    calc
      thetaParam s = 2 * s + ∑' k, f (k + 1) := hsplit.symm
      _ ≤ 2 * s + (2 * s ^ 3 / 3) * (1 - s ^ 2)⁻¹ := add_le_add le_rfl hbound
      _ = _ := by
        field_simp [(sub_pos.mpr hsq).ne']
        <;> ring

/-- Round an upper bound on the tilted deviation up to the next even integer. -/
noncomputable def evenMomentOrder (v : ℝ) : ℕ := 2 * ⌈v / 2⌉₊

theorem evenMomentOrder_even (v : ℝ) : Even (evenMomentOrder v) :=
  ⟨⌈v / 2⌉₊, by simp [evenMomentOrder, two_mul]⟩

theorem le_evenMomentOrder (v : ℝ) : v ≤ (evenMomentOrder v : ℝ) := by
  have h := Nat.le_ceil (v / 2)
  unfold evenMomentOrder
  push_cast
  linarith

theorem evenMomentOrder_lt_add_two {v : ℝ} (hv : 0 ≤ v) :
    (evenMomentOrder v : ℝ) < v + 2 := by
  have h := Nat.ceil_lt_add_one (div_nonneg hv (by norm_num : (0 : ℝ) ≤ 2))
  unfold evenMomentOrder
  push_cast
  linarith

/-- The selected two-sided moment order bounds both tilted deviations of every
outer word with at most the designed number of zeros. -/
theorem lowRate_twoSided_momentOrder_range {n m μ w : ℕ} (hμn : μ ≤ n)
    (hwlo : n - μ ≤ w) (hwhi : w ≤ n) {δ s bPlus : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hbPlus : 1 - 2 * δ ≤ bPlus)
    (hμ : (μ : ℝ) ≤ (1 - 2 * δ) * (n : ℝ) / 2)
    (hlarge : 2 ≤ thetaParam s * ((1 - 2 * δ) * ((n : ℝ) * (m : ℝ)) / 4)) :
    let N := (n : ℝ) * (m : ℝ)
    let t := evenMomentOrder (thetaUpper s * (bPlus * N / 2 + (μ : ℝ) * (m : ℝ) / 2))
    2 ≤ thetaParam s * ((w : ℝ) * (m : ℝ) / 2 - δ * N) ∧
      thetaParam s * ((w : ℝ) * (m : ℝ) / 2 - δ * N) ≤ (t : ℝ) ∧
      2 ≤ thetaParam s * ((1 - δ) * N - (w : ℝ) * (m : ℝ) / 2) ∧
      thetaParam s * ((1 - δ) * N - (w : ℝ) * (m : ℝ) / 2) ≤ (t : ℝ) := by
  dsimp only
  have hθ : 0 < thetaParam s := by
    rw [thetaParam, zParam, one_div_div]
    apply Real.log_pos
    rw [one_lt_div (by linarith)]
    linarith
  have hupper := (thetaParam_bounds hs0 hs1).2
  have hwlo' : ((n : ℝ) - (μ : ℝ)) ≤ (w : ℝ) := by
    rw [← Nat.cast_sub hμn]
    exact_mod_cast hwlo
  have hwhi' : (w : ℝ) ≤ n := by exact_mod_cast hwhi
  let N := (n : ℝ) * (m : ℝ)
  let b := 1 - 2 * δ
  let T := (w : ℝ) * (m : ℝ) / 2 - δ * N
  let Tbar := (1 - δ) * N - (w : ℝ) * (m : ℝ) / 2
  let R := bPlus * N / 2 + (μ : ℝ) * (m : ℝ) / 2
  let t := evenMomentOrder (thetaUpper s * R)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hμm := mul_le_mul_of_nonneg_right hμ hm
  have hwlowM := mul_le_mul_of_nonneg_right hwlo' hm
  have hwhighM := mul_le_mul_of_nonneg_right hwhi' hm
  have hbPlusN := mul_le_mul_of_nonneg_right hbPlus hN
  dsimp [N] at hbPlusN
  have hT : b * N / 4 ≤ T := by dsimp [b, N, T]; nlinarith only [hμm, hwlowM]
  have hTTbar : T ≤ Tbar := by dsimp [T, Tbar, N]; linarith only [hwhighM]
  have hTbar : Tbar ≤ R := by dsimp [Tbar, R, N]; nlinarith only [hwlowM, hbPlusN]
  have hTlo : 2 ≤ thetaParam s * T :=
    hlarge.trans (mul_le_mul_of_nonneg_left hT hθ.le)
  have hTTbarTilt := mul_le_mul_of_nonneg_left hTTbar hθ.le
  have hRpos : 0 ≤ R := by
    by_contra! hneg
    have hTneg : T < 0 := (hTTbar.trans hTbar).trans_lt hneg
    linarith only [hTlo, mul_neg_of_pos_of_neg hθ hTneg]
  have hTbarHi : thetaParam s * Tbar ≤ (t : ℝ) :=
    (mul_le_mul_of_nonneg_left hTbar hθ.le).trans
      ((mul_le_mul_of_nonneg_right hupper hRpos).trans (le_evenMomentOrder _))
  exact ⟨hTlo, hTTbarTilt.trans hTbarHi, hTlo.trans hTTbarTilt, hTbarHi⟩

/-- Even rounding changes the normalized moment order by less than two
over the tower length. -/
theorem evenMomentOrder_div_tendsto {n : ℕ → ℕ} {v : ℕ → ℝ} {a : ℝ}
    (hn : Tendsto (fun i => (n i : ℝ)) atTop atTop)
    (hv : ∀ᶠ i in atTop, 0 ≤ v i)
    (hscale : Tendsto (fun i => v i / (n i : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun i => (evenMomentOrder (v i) : ℝ) / (n i : ℝ)) atTop (𝓝 a) := by
  have h2inv : Tendsto (fun i => 2 / (n i : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hn).const_mul (2 : ℝ)
  have hhigh := hscale.add h2inv
  rw [add_zero] at hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hscale hhigh ?_ ?_
  · filter_upwards with i
    exact div_le_div_of_nonneg_right (le_evenMomentOrder _) (Nat.cast_nonneg _)
  · filter_upwards [hv] with i hvi
    rw [← add_div]
    exact div_le_div_of_nonneg_right (evenMomentOrder_lt_add_two hvi).le (Nat.cast_nonneg _)

/-- Fixed-inner-parameter limit of the upper or lower-tail moment-order template.
Take `μ = 0` for the lower tail and the outer pole degree for two-sided balance. -/
theorem multiplierOrder_div_tendsto {n μ : ℕ → ℕ} {u bPlus θPlus : ℝ} (m : ℕ)
    (hθ : 0 ≤ θPlus) (hb : 0 ≤ bPlus)
    (hn : Tendsto (fun i => (n i : ℝ)) atTop atTop)
    (hμ : Tendsto (fun i => (μ i : ℝ) / (n i : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun i => (evenMomentOrder
      (θPlus * (bPlus * ((n i : ℝ) * (m : ℝ)) / 2 + (μ i : ℝ) * (m : ℝ) / 2)) : ℝ) / (n i : ℝ))
      atTop (𝓝 (θPlus * (bPlus * (m : ℝ) / 2 + u * (m : ℝ) / 2))) := by
  have hlimit : Tendsto (fun i => θPlus *
      (bPlus * (m : ℝ) / 2 + ((μ i : ℝ) / (n i : ℝ)) * (m : ℝ) / 2))
      atTop (𝓝 (θPlus * (bPlus * (m : ℝ) / 2 + u * (m : ℝ) / 2))) :=
    (tendsto_const_nhds.add ((hμ.mul_const (m : ℝ)).div_const 2)).const_mul θPlus
  apply evenMomentOrder_div_tendsto hn
  · exact Filter.Eventually.of_forall fun i => by positivity
  · refine hlimit.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hni
    field_simp [hni.ne']
    <;> ring

/-- The normalized seed length is the inner rate times the normalized multiplier
dimension. This limit applies to either selected moment order at fixed parameters. -/
theorem multiplierSeedRate_tendsto {n t g : ℕ → ℕ} {a γ : ℝ} (k m : ℕ)
    (horder : Tendsto (fun i => (t i : ℝ) / (n i : ℝ)) atTop (𝓝 a))
    (hgenus : Tendsto (fun i => (g i : ℝ) / (n i : ℝ)) atTop (𝓝 γ)) :
    Tendsto (fun i => ((k * (t i + g i) : ℕ) : ℝ) / ((m * n i : ℕ) : ℝ))
      atTop (𝓝 (((k : ℝ) / m) * (a + γ))) := by
  have hlimit := (horder.add hgenus).const_mul ((k : ℝ) / (m : ℝ))
  convert hlimit using 1
  funext i
  push_cast
  rw [← add_div, div_mul_div_comm]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``thetaUpper, ``thetaParam_bounds, ``evenMomentOrder, ``evenMomentOrder_even,
      ``le_evenMomentOrder, ``evenMomentOrder_lt_add_two, ``lowRate_twoSided_momentOrder_range,
      ``evenMomentOrder_div_tendsto, ``multiplierOrder_div_tendsto, ``multiplierSeedRate_tendsto] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
