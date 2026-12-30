import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.TowerAsymptotics
import Lean.Util.CollectAxioms

/-! A strict normalized first-moment margin implies the stated eventual exponential rate. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The independent and even-moment prefactors are subexponential once the weighted
binomial tail tends to zero and the moment order is bounded by the outer length. -/
theorem log_prefactor_div_tendsto {n : ℕ → ℕ} {P : ℕ → ℝ} {A : ℝ}
    (hn : Tendsto (fun i => (n i : ℝ)) atTop atTop) (hA : 0 < A)
    (hP : ∀ᶠ i in atTop, 1 ≤ P i ∧ P i ≤ A * (n i : ℝ)) :
    Tendsto (fun i => Real.log (P i) / (n i : ℝ)) atTop (𝓝 0) := by
  have hlogN : Tendsto (fun i => Real.log (n i : ℝ) / (n i : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hlogA : Tendsto (fun i => Real.log A / (n i : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hn).const_mul (Real.log A)
  have hupper := hlogA.add hlogN
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hP] with i hPi
    exact div_nonneg (Real.log_nonneg hPi.1) (Nat.cast_nonneg _)
  · filter_upwards [hn.eventually_gt_atTop 0, hP] with i hni hPi
    rw [← add_div, ← Real.log_mul hA.ne' hni.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith [hPi.1]) hPi.2) hni.le

/-- In the even-moment bound the square-root factor and the genus-weighted
tail leave no contribution to the normalized logarithmic rate. -/
theorem evenMoment_log_prefactor_div_tendsto {n t : ℕ → ℕ} {R : ℕ → ℝ}
    (hn : Tendsto (fun i => (n i : ℝ)) atTop atTop)
    (ht : ∀ᶠ i in atTop, 2 ≤ t i ∧ t i ≤ n i)
    (hR0 : ∀ᶠ i in atTop, 0 ≤ R i) (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun i => Real.log (2 * Real.exp 3 * Real.sqrt (t i : ℝ) * (1 + R i)) / (n i : ℝ))
      atTop (𝓝 0) := by
  let P (i : ℕ) := 2 * Real.exp 3 * Real.sqrt (t i : ℝ) * (1 + R i)
  have hR1 := (tendsto_order.1 hR).2 1 zero_lt_one
  have hP : ∀ᶠ i in atTop, 1 ≤ P i ∧ P i ≤ (4 * Real.exp 3) * (n i : ℝ) := by
    filter_upwards [ht, hR0, hR1] with i hti hRi hRi'
    have ht2 : (2 : ℝ) ≤ t i := by exact_mod_cast hti.1
    have hn1 : (1 : ℝ) ≤ n i := by exact_mod_cast (by omega : 1 ≤ n i)
    have htn : (t i : ℝ) ≤ n i := by exact_mod_cast hti.2
    have hSqrtLo : 1 ≤ Real.sqrt (t i : ℝ) := Real.one_le_sqrt.mpr (one_le_two.trans ht2)
    have hSqrtHi : Real.sqrt (t i : ℝ) ≤ n i := by
      have hn0 : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
      apply (Real.sqrt_le_iff).mpr
      exact ⟨(zero_le_one.trans hn1), htn.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hn0])⟩
    have he : 1 ≤ Real.exp 3 := by simpa using Real.exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 3)
    constructor
    · dsimp [P]
      have hBase : 1 ≤ 2 * Real.exp 3 * Real.sqrt (t i : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) he) hSqrtLo
      exact one_le_mul_of_one_le_of_one_le hBase (by linarith only [hRi])
    · dsimp [P]
      have hupper : 2 * Real.exp 3 * Real.sqrt (t i : ℝ) ≤ 2 * Real.exp 3 * (n i : ℝ) :=
        mul_le_mul_of_nonneg_left hSqrtHi (by positivity)
      calc
        _ ≤ (2 * Real.exp 3 * (n i : ℝ)) * 2 :=
          mul_le_mul hupper (by linarith only [hRi']) (by linarith only [hRi]) (by positivity)
        _ = _ := by ring
  exact log_prefactor_div_tendsto hn (by positivity) hP

/-- At fixed inner parameters, a strict margin in the limiting logarithmic estimate
gives the `2 ^ (-ε N)` bound for every sufficiently large tower level. -/
theorem agTower_eventually_failure_exponent {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (tower : AbstractAGTower F) {u : ℝ} (hu : 0 ≤ u) (m : ℕ)
    {δ z Z ε : ℝ} (hz : 0 < z) (hZ : 0 < Z)
    {P : ℕ → ℝ} (hPpos : ∀ᶠ i in atTop, 0 < P i)
    (hlogP : Tendsto (fun i => Real.log (P i) / (tower.n i : ℝ)) atTop (𝓝 0))
    (hmargin : -(δ * (m : ℝ)) * Real.log z + u * Real.log (Fintype.card F : ℝ) + Real.log Z <
      -(ε * (m : ℝ)) * Real.log 2) :
    ∀ᶠ i in atTop,
      P i * z ^ (-(δ * ((tower.n i : ℝ) * (m : ℝ)))) *
          (Fintype.card F : ℝ) ^ (⌊u * (tower.n i : ℝ)⌋₊ : ℕ) * Z ^ tower.n i ≤
        (2 : ℝ) ^ (-(ε * ((tower.n i : ℝ) * (m : ℝ)))) := by
  let Q : ℝ := Fintype.card F
  let K (i : ℕ) := ⌊u * (tower.n i : ℝ)⌋₊
  let L := -(δ * (m : ℝ)) * Real.log z
  have hQnat : 0 < Fintype.card F := Fintype.card_pos
  have hQ : 0 < Q := by
    dsimp [Q]
    exact_mod_cast hQnat
  have hK : Tendsto (fun i => (K i : ℝ) / tower.n i) atTop (𝓝 u) :=
    agTower_floorDimension_tendsto tower hu
  have hnormalized :
      Tendsto (fun i => Real.log (P i) / (tower.n i : ℝ) + L +
        (K i : ℝ) / (tower.n i : ℝ) * Real.log Q + Real.log Z)
        atTop (𝓝 (L + u * Real.log Q + Real.log Z)) := by
    simpa only [zero_add] using
      ((hlogP.add tendsto_const_nhds).add (hK.mul tendsto_const_nhds)).add tendsto_const_nhds
  have hlate := (tendsto_order.1 hnormalized).2 _ hmargin
  filter_upwards [tower.n_tendsto.eventually_gt_atTop 0, hPpos, hlate] with i hni hPi hi
  let N := (tower.n i : ℝ) * (m : ℝ)
  change P i * z ^ (-(δ * N)) * Q ^ K i * Z ^ tower.n i ≤ (2 : ℝ) ^ (-(ε * N))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul hPi.ne' (by positivity),
      Real.log_rpow hz, Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num : 0 < (2 : ℝ))]
  have hmul := mul_le_mul_of_nonneg_left hi.le hni.le
  dsimp [L] at hmul
  have hPcancel : (tower.n i : ℝ) * (Real.log (P i) / tower.n i) = Real.log (P i) :=
    mul_div_cancel₀ _ hni.ne'
  have hKcancel : (tower.n i : ℝ) * ((K i : ℝ) / tower.n i) = K i :=
    mul_div_cancel₀ _ hni.ne'
  simp only [mul_add, ← mul_assoc, hPcancel, hKcancel] at hmul
  dsimp [N]
  nlinarith only [hmul]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``log_prefactor_div_tendsto, ``evenMoment_log_prefactor_div_tendsto,
      ``agTower_eventually_failure_exponent] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
