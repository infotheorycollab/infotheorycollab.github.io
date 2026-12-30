import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.InnerCodeExistence
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.TowerAsymptotics
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateScales
import Lean.Util.CollectAxioms

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Exponential decay of the genus-weighted binomial remainder under an explicit
strict contraction of the limiting geometric base. -/
theorem genusWeighted_binTailGe_tendsto {Q : ℕ} {n g j : ℕ → ℕ} {q γ a : ℝ}
    (hQ : 0 < Q)
    (hn : Tendsto (fun i => (n i : ℝ)) atTop atTop)
    (hg : Tendsto (fun i => (g i : ℝ) / n i) atTop (𝓝 γ))
    (hj : Tendsto (fun i => (j i : ℝ) / n i) atTop (𝓝 a))
    (hj_le : ∀ᶠ i in atTop, j i ≤ n i)
    (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hcontract : (Q : ℝ) ^ γ * (Real.exp 1 * q / a) ^ a < 1) :
    Tendsto (fun i => (Q : ℝ) ^ g i * binTailGe (n i) q (j i)) atTop (𝓝 0) := by
  let c := Real.exp 1 * q
  let base (i : ℕ) := (Q : ℝ) ^ ((g i : ℝ) / n i) *
    (c / ((j i : ℝ) / n i)) ^ ((j i : ℝ) / n i)
  let L := (Q : ℝ) ^ γ * (c / a) ^ a
  have hL0 : 0 < L := by dsimp [L, c]; positivity
  have hL1 : L < 1 := hcontract
  obtain ⟨ρ, hLρ, hρ1⟩ := exists_between hL1
  have hρ0 : 0 < ρ := hL0.trans hLρ
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hca : 0 < c / a := by dsimp [c]; positivity
  have hbase : Tendsto base atTop (𝓝 L) :=
    (tendsto_const_nhds.rpow hg (Or.inl hQpos.ne')).mul
      ((tendsto_const_nhds.div hj ha.ne').rpow hj (Or.inl hca.ne'))
  have hgeo : Tendsto (fun i => ρ ^ n i) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp
      ((tendsto_natCast_atTop_iff (R := ℝ)).mp hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo ?_ ?_
  · filter_upwards with i
    apply mul_nonneg (by positivity)
    unfold binTailGe
    apply Finset.sum_nonneg
    intro s _
    unfold binProb
    positivity
  · filter_upwards [hn.eventually_gt_atTop 0, (tendsto_order.1 hj).1 0 ha,
      hj_le, (tendsto_order.1 hbase).2 ρ hLρ] with i hni hji hjn hbasei
    have hjpos : (0 : ℝ) < j i := (div_pos_iff_of_pos_right hni).mp hji
    have hjone : 1 ≤ j i := Nat.succ_le_of_lt (by exact_mod_cast hjpos)
    have hbase_eq : (base i) ^ n i =
        (Q : ℝ) ^ g i * (Real.exp 1 * (n i : ℝ) * q / j i) ^ j i := by
      have hquot : c / ((j i : ℝ) / n i) = Real.exp 1 * (n i : ℝ) * q / j i := by
        dsimp [c]
        field_simp [hni.ne', hjpos.ne']
        <;> ring
      have hgcast : (g i : ℝ) / n i * n i = g i := div_mul_cancel₀ _ hni.ne'
      have hjcast : (j i : ℝ) / n i * n i = j i := div_mul_cancel₀ _ hni.ne'
      dsimp only [base]
      rw [mul_pow, ← Real.rpow_mul_natCast hQpos.le, hgcast, Real.rpow_natCast,
        ← Real.rpow_mul_natCast (show 0 ≤ c / ((j i : ℝ) / n i) by
          exact div_nonneg (by dsimp [c]; positivity) hji.le), hjcast, Real.rpow_natCast, hquot]
    have hbasenn : 0 ≤ base i := by dsimp [base, c]; positivity
    calc
      _ ≤ (Q : ℝ) ^ g i * (Real.exp 1 * (n i : ℝ) * q / j i) ^ j i :=
        mul_le_mul_of_nonneg_left (binTailGe_le_pow hjone hjn hq0 hq1) (by positivity)
      _ = (base i) ^ n i := hbase_eq.symm
      _ ≤ ρ ^ n i := pow_le_pow_left₀ hbasenn hbasei.le _


/-- Specialization to the strict upper tail in the AG zero-set bound. -/
theorem agTower_genusWeighted_tail_tendsto {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (tower : AbstractAGTower F) {u q : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (hgap : (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < u)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hcontract :
      let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
      (Fintype.card F : ℝ) ^ γ * (Real.exp 1 * q / (u - γ)) ^ (u - γ) < 1) :
    Tendsto (fun i => (Fintype.card F : ℝ) ^ tower.g i *
      binTailGt (tower.n i) q (⌊u * (tower.n i : ℝ)⌋₊ - tower.g i)) atTop (𝓝 0) := by
  have hQ : 0 < Fintype.card F := Fintype.card_pos
  have hcutoff : ∀ᶠ i in atTop, ⌊u * (tower.n i : ℝ)⌋₊ - tower.g i + 1 ≤ tower.n i := by
    filter_upwards [tower.n_tendsto.eventually_gt_atTop 0] with i hni
    have hfloor : (⌊u * (tower.n i : ℝ)⌋₊ : ℝ) ≤ u * tower.n i :=
      Nat.floor_le (mul_nonneg hu (Nat.cast_nonneg _))
    have hK : ⌊u * (tower.n i : ℝ)⌋₊ < tower.n i := by
      exact_mod_cast hfloor.trans_lt (mul_lt_of_lt_one_left hni hu1)
    omega
  exact genusWeighted_binTailGe_tendsto hQ tower.n_tendsto tower.g_ratio
    (agTower_zeroSetCutoff_tendsto tower hu hgap) hcutoff hq0 hq1 (sub_pos.mpr hgap) hcontract

/-- Explicit sufficient inequalities for the contraction used at low rate.
The binomial base is at most `x`, and the genus growth has a strictly smaller
logarithmic exponent than the tail cutoff. -/
theorem lowRate_genusTail_contraction {x c q C γ a Q p : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hc : 0 < c) (hQ : 0 < Q)
    (hγ : 0 ≤ γ) (hq : 0 < q) (hqBound : q ≤ C * x ^ 3)
    (ha : x / (2 * c) ≤ a)
    (hscale : Real.exp 1 * C * x ≤ 1 / (2 * c))
    (hlogQ : Real.log Q ≤ (p + 2) * (-Real.log x))
    (hgap : γ * (p + 2) < a) :
    Q ^ γ * (Real.exp 1 * q / a) ^ a < 1 := by
  have haPos : 0 < a := (div_pos hx0 (by positivity)).trans_le ha
  have hratio : Real.exp 1 * q / a ≤ x := by
    apply (div_le_iff₀ haPos).mpr
    calc
      Real.exp 1 * q ≤ Real.exp 1 * (C * x ^ 3) :=
        mul_le_mul_of_nonneg_left hqBound (Real.exp_nonneg _)
      _ = (Real.exp 1 * C * x) * x ^ 2 := by ring
      _ ≤ (1 / (2 * c)) * x ^ 2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg x)
      _ = x * (x / (2 * c)) := by ring
      _ ≤ x * a := mul_le_mul_of_nonneg_left ha hx0.le
  have hbase : 0 < Real.exp 1 * q / a := by positivity
  have hmul :
      Q ^ γ * (Real.exp 1 * q / a) ^ a ≤ Q ^ γ * x ^ a :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase.le hratio haPos.le)
      (Real.rpow_nonneg hQ.le _)
  refine hmul.trans_lt ?_
  have hqPow : 0 < Q ^ γ := Real.rpow_pos_of_pos hQ _
  have hxPow : 0 < x ^ a := Real.rpow_pos_of_pos hx0 _
  apply (Real.log_lt_log_iff (mul_pos hqPow hxPow) zero_lt_one).mp
  rw [Real.log_mul hqPow.ne' hxPow.ne', Real.log_rpow hQ, Real.log_rpow hx0, Real.log_one]
  calc
    γ * Real.log Q + a * Real.log x ≤ γ * ((p + 2) * (-Real.log x)) + a * Real.log x :=
      add_le_add (mul_le_mul_of_nonneg_left hlogQ hγ) le_rfl
    _ = (a - γ * (p + 2)) * Real.log x := by ring
    _ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hgap) (Real.log_neg hx0 hx1)

/-- The low-rate rounded parameters give strict contraction uniformly over every
positive binomial parameter bounded by `C x³`. -/
theorem lowRate_exists_genusTail_contraction {p c C : ℝ}
    (hp : 2 < p) (hc : 0 < c) (hC : 0 < C) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x q : ℝ}, 0 < x → x ≤ x₀ → 0 < q → q ≤ C * x ^ 3 →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let Q := (2 : ℝ) ^ k
      let γ := (Real.sqrt Q - 1)⁻¹
      let a := x ^ 2 / ((k : ℝ) / (m : ℝ)) - γ
      0 < a ∧ Q ^ γ * (Real.exp 1 * q / a) ^ a < 1 := by
  let ε := min (1 / (2 * c)) (1 / (4 * c * (p + 2)))
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hpp : 0 < p + 2 := by positivity
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨y, hy, hcutoff⟩ := lowRate_exists_scale_cutoff hp hc hε 2
  let x₀ := min y (min (1 / 2 : ℝ) ((1 / (2 * c)) / (Real.exp 1 * C)))
  refine ⟨x₀, lt_min hy (lt_min (by norm_num) (by positivity)), ?_⟩
  intro x q hx0 hx hq hqBound k m Q γ a
  have hyx : x ≤ y := hx.trans (min_le_left _ _)
  have hcap : x ≤ min (1 / 2 : ℝ) ((1 / (2 * c)) / (Real.exp 1 * C)) :=
    hx.trans (min_le_right _ _)
  have hxhalf : x ≤ 1 / 2 := hcap.trans (min_le_left _ _)
  have hxUnit : x < 1 := hxhalf.trans_lt (by norm_num)
  have ⟨hk, _, hγ, _⟩ := hcutoff hx0 hyx
  have hk0 : 0 < k := by omega
  have hQ0 : 0 < Q := by dsimp only [Q]; positivity
  have hQ4 : (4 : ℝ) ≤ Q := by
    simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  have hγ0 : 0 ≤ γ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith only [hQ4])))
  have hu := (lowRateOuterRate_bounds hc hx0 hk0).1
  have hγc : γ < x / (2 * c) := by
    calc
      γ < ε * x := hγ
      _ ≤ (1 / (2 * c)) * x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le
      _ = x / (2 * c) := by ring
  have ha : x / (2 * c) ≤ a := by
    change x / (2 * c) ≤ x ^ 2 / ((k : ℝ) / (m : ℝ)) - γ
    have hsum : x / (2 * c) + x / (2 * c) = x / c := by field_simp [hc.ne'] <;> ring
    linarith only [hsum, hγc, hu]
  have hgap : γ * (p + 2) < a := by
    calc
      γ * (p + 2) < (ε * x) * (p + 2) := mul_lt_mul_of_pos_right hγ hpp
      _ ≤ ((1 / (4 * c * (p + 2))) * x) * (p + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le) hpp.le
      _ = x / (4 * c) := by field_simp [hc.ne', hpp.ne'] <;> ring
      _ ≤ x / (2 * c) := div_le_div_of_nonneg_left hx0.le (by positivity) (by linarith only [hc])
      _ ≤ a := ha
  have hscale : Real.exp 1 * C * x ≤ 1 / (2 * c) := by
    have h := (le_div_iff₀ (mul_pos (Real.exp_pos _) hC)).mp (hcap.trans (min_le_right _ _))
    simpa only [mul_comm x (Real.exp 1 * C)] using h
  exact ⟨(div_pos hx0 (by positivity)).trans_le ha,
    lowRate_genusTail_contraction hx0 hxUnit hc hQ0 hγ0 hq hqBound ha hscale
      (lowRateAlphabet_log_upper hp0 hx0 hxhalf) hgap⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``genusWeighted_binTailGe_tendsto, ``agTower_genusWeighted_tail_tendsto,
      ``lowRate_genusTail_contraction, ``lowRate_exists_genusTail_contraction] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
