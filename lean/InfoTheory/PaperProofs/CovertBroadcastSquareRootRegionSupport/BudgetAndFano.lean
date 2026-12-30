import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.OperationalModel
import InfoTheory.Bridge.Coding
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Covert Broadcast Square-Root Region — Lemma 3 (Asymptotic Budget & Fano Bounds)

Formalizes Lemma 3:
1. Uniform `ℓ₁` bound on `b_n` and `G(b_n) ≤ 2 + O(n^{-1/2})` via coordinate-average KL,
   Pinsker's inequality, non-redundancy, and second-order Taylor lower bound.
2. Conditional-divergence identity `F_j = I(T; Y_j^n) + D(P_{Y_j^n} ‖ W_{j,0}^{⊗ n})`,
   Fano lower bounds `F_2 ≥ m_2 - o(s)` and `m_1 - o(s) ≤ s(d_1 · b_n) - F_1`,
   and warden upper bound `F_Z ≤ m_2 + H(S_n) + δ`.
3. Deterministic encoder total-resolvability bound `s(d_Z · b_n) ≤ m_1 + m_2 + H(S_n) + δ`.
-/

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Set

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section CoordinateAverageAndTaylor

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]

/-- Coordinate-average single-letter marginal `Q̄_n := (1/n) ∑_{i=1}^n P_{Z_i}`. -/
noncomputable def coordAvgDist {n : ℕ} (hn : 0 < n) (R : ProbDist (Fin n → Z)) : ProbDist Z where
  pmf z := (∑ i : Fin n, (R.map fun w => w i).pmf z) / (n : ℝ)
  nonneg z := div_nonneg (Finset.sum_nonneg fun i _ => (R.map fun w => w i).nonneg z) (Nat.cast_nonneg n)
  sum_one := by
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [ProbDist.sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_pos.mpr hn).ne'

lemma coordAvgDist_expectation {n : ℕ} (hn : 0 < n) (R : ProbDist (Fin n → Z)) (f : Z → ℝ) :
    (n : ℝ) * (∑ z : Z, (coordAvgDist hn R).pmf z * f z) =
      ∑ w : Fin n → Z, R.pmf w * ∑ i : Fin n, f (w i) := by
  classical
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [Finset.mul_sum]
  simp only [coordAvgDist]
  simp_rw [← mul_assoc, mul_div_cancel₀ _ hn', Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ z : Z, (R.map fun w => w i).pmf z * f z) = ∑ w : Fin n → Z, R.pmf w * f (w i) := by
    intro i
    simp only [ProbDist.map, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (w i)]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcoord, Finset.mul_sum]
  exact Finset.sum_comm

private lemma coordAvgDist_pos {n : ℕ} (hn : 0 < n) (R : ProbDist (Fin n → Z))
    {w : Fin n → Z} (hw : 0 < R.pmf w) (i : Fin n) :
    0 < (coordAvgDist hn R).pmf (w i) := by
  classical
  have h1 : R.pmf w ≤ (R.map fun u => u i).pmf (w i) := by
    change R.pmf w ≤ ∑ u : Fin n → Z, if u i = w i then R.pmf u else 0
    simpa using Finset.single_le_sum (f := fun u : Fin n → Z => if u i = w i then R.pmf u else 0)
      (fun u _ => by split_ifs; exact R.nonneg u; exact le_rfl) (Finset.mem_univ w)
  apply div_pos _ (Nat.cast_pos.mpr hn)
  exact hw.trans_le (h1.trans (Finset.single_le_sum
    (fun j _ => (R.map fun u => u j).nonneg (w i)) (Finset.mem_univ i)))

/-- Coordinate-average KL lower bound (eq. (13)):
    `n · D(Q̄_n ‖ Q_0) ≤ D(R ‖ Q_0^{⊗ n})`, valid whenever `R ≪ Q_0^{⊗ n}` (even if `Q_0` has zero atoms). -/
theorem coordAvg_klNats_le {n : ℕ} (hn : 0 < n) (R : ProbDist (Fin n → Z))
    (Q0 : ProbDist Z) (hac : AbsCont R (Bridge.iidDist Q0 n)) :
    (n : ℝ) * klNats (coordAvgDist hn R) Q0 ≤ klNats R (Bridge.iidDist Q0 n) := by
  let Qbar := coordAvgDist hn R
  have hsplit : klNats R (Bridge.iidDist Q0 n) =
      (n : ℝ) * klNats Qbar Q0 + klNats R (Bridge.iidDist Qbar n) := by
    simp_rw [klNats_eq_uncond_sum]
    rw [coordAvgDist_expectation hn R (fun z => Real.log (Qbar.pmf z / Q0.pmf z)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : R.pmf w = 0
    · simp [hw]
    have hR : 0 < R.pmf w := lt_of_le_of_ne (R.nonneg w) (Ne.symm hw)
    have hQbar : ∀ i : Fin n, 0 < Qbar.pmf (w i) := fun i => coordAvgDist_pos hn R hR i
    have hQ0_prod_pos : 0 < (Bridge.iidDist Q0 n).pmf w := by
      by_contra h0
      have hz : (Bridge.iidDist Q0 n).pmf w = 0 :=
        le_antisymm (not_lt.mp h0) ((Bridge.iidDist Q0 n).nonneg w)
      exact hw (hac w hz)
    have hQ0_pos : ∀ i : Fin n, 0 < Q0.pmf (w i) := by
      intro i
      by_contra h0
      have hz : Q0.pmf (w i) = 0 := le_antisymm (not_lt.mp h0) (Q0.nonneg (w i))
      have hprod0 : (Bridge.iidDist Q0 n).pmf w = 0 := by
        change (∏ j : Fin n, Q0.pmf (w j)) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ i) hz
      linarith
    have hP_pos : 0 < (Bridge.iidDist Qbar n).pmf w := by
      change 0 < ∏ i : Fin n, Qbar.pmf (w i)
      exact Finset.prod_pos fun i _ => hQbar i
    have he : Real.log ((Bridge.iidDist Qbar n).pmf w / (Bridge.iidDist Q0 n).pmf w) =
        ∑ i : Fin n, Real.log (Qbar.pmf (w i) / Q0.pmf (w i)) := by
      change Real.log ((∏ i : Fin n, Qbar.pmf (w i)) / ∏ i : Fin n, Q0.pmf (w i)) = _
      rw [← Finset.prod_div_distrib, Real.log_prod]
      exact fun i _ => div_ne_zero (hQbar i).ne' (hQ0_pos i).ne'
    rw [← he, Real.log_div hP_pos.ne' hQ0_prod_pos.ne', Real.log_div hw hP_pos.ne',
      Real.log_div hw hQ0_prod_pos.ne']
    ring
  rw [hsplit]
  have hnn : 0 ≤ klNats R (Bridge.iidDist Qbar n) := by
    apply klNats_nonneg
    intro w h0
    by_contra hw
    have hR : 0 < R.pmf w := lt_of_le_of_ne (R.nonneg w) (Ne.symm hw)
    have hpos : 0 < (Bridge.iidDist Qbar n).pmf w := by
      change 0 < ∏ i : Fin n, Qbar.pmf (w i)
      exact Finset.prod_pos fun i _ => coordAvgDist_pos hn R hR i
    linarith
  linarith

/-- Elementary second-order Taylor lower bound:
    for all `u ∈ [-1/2, 1/2]`, `(1 + u) log(1 + u) - u ≥ u^2 / 2 - |u|^3`. -/
lemma one_add_mul_log_sub_ge_quad_sub_cube {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u ^ 2 / 2 - |u| ^ 3 ≤ (1 + u) * Real.log (1 + u) - u := by
  have hlo : -(1 : ℝ) / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hhi : u ≤ 1 / 2 := (abs_le.mp hu).2
  by_cases hu0 : 0 ≤ u
  · rw [abs_of_nonneg hu0]
    let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2 + t ^ 3
    let g' : ℝ → ℝ := fun t => Real.log (1 + t) - t + 3 * t ^ 2
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
      intro t ht
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have h1 : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using h1.log hpos.ne'
      have h3 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s))
          (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := h1.mul h2
      have h4 : HasDerivAt (fun s => s ^ 2 / 2) (2 * t / 2) t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have h5 : HasDerivAt (fun s => s ^ 3) (3 * t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t)
      have hall := ((h3.sub (hasDerivAt_id t)).sub h4).add h5
      refine hall.congr_deriv ?_
      dsimp only [g']; field_simp [hpos.ne']; ring
    have hg'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g' t := by
      intro t ht
      have hderiv' : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
          HasDerivAt g' (1 / (1 + s) - 1 + 6 * s) s := by
        intro s hs
        have hps : 0 < 1 + s := by linarith [hs.1]
        have h1 : HasDerivAt (fun r => Real.log (1 + r)) (1 / (1 + s)) s := by
          simpa using ((hasDerivAt_id s).const_add 1).log hps.ne'
        have h2 : HasDerivAt (fun r => 3 * r ^ 2) (6 * s) s := by
          convert (hasDerivAt_pow 2 s).const_mul 3 using 1; ring
        exact (h1.sub (hasDerivAt_id s)).add h2
      have hmono : MonotoneOn g' (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · exact fun s hs => (hderiv' s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hderiv' s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm : s ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hs
          rw [(hderiv' s hsm).deriv]
          have hps : 0 < 1 + s := by linarith [hsm.1]
          rw [show 1 / (1 + s) - 1 + 6 * s = s * (5 + 6 * s) / (1 + s) by field_simp [hps.ne']; ring]
          exact div_nonneg (mul_nonneg hsm.1 (by linarith [hsm.1])) hps.le
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]
      exact hmono ⟨le_rfl, by norm_num⟩ ht ht.1
    have hmono_g : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
        rw [(hg_deriv t htm).deriv]
        exact hg'_nonneg t htm
    have h0 : g 0 = 0 := by simp [g]
    have hge := hmono_g ⟨le_rfl, by norm_num⟩ ⟨hu0, hhi⟩ hu0
    rw [h0] at hge
    dsimp only [g] at hge
    linarith
  · push Not at hu0
    rw [abs_of_neg hu0]
    let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2 - t ^ 3
    let g' : ℝ → ℝ := fun t => Real.log (1 + t) - t - 3 * t ^ 2
    have hg_deriv : ∀ t ∈ Set.Icc (-(1 : ℝ) / 2) 0, HasDerivAt g (g' t) t := by
      intro t ht
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have h1 : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using h1.log hpos.ne'
      have h3 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s))
          (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := h1.mul h2
      have h4 : HasDerivAt (fun s => s ^ 2 / 2) (2 * t / 2) t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have h5 : HasDerivAt (fun s => s ^ 3) (3 * t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t)
      have hall := ((h3.sub (hasDerivAt_id t)).sub h4).sub h5
      refine hall.congr_deriv ?_
      dsimp only [g']; field_simp [hpos.ne']; ring
    have hg'_nonpos : ∀ t ∈ Set.Icc (-(1 : ℝ) / 2) 0, g' t ≤ 0 := by
      intro t ht
      have hderiv' : ∀ s ∈ Set.Icc (-(1 : ℝ) / 2) 0,
          HasDerivAt g' (1 / (1 + s) - 1 - 6 * s) s := by
        intro s hs
        have hps : 0 < 1 + s := by linarith [hs.1]
        have h1 : HasDerivAt (fun r => Real.log (1 + r)) (1 / (1 + s)) s := by
          simpa using ((hasDerivAt_id s).const_add 1).log hps.ne'
        have h2 : HasDerivAt (fun r => 3 * r ^ 2) (6 * s) s := by
          convert (hasDerivAt_pow 2 s).const_mul 3 using 1; ring
        exact (h1.sub (hasDerivAt_id s)).sub h2
      have hmono : MonotoneOn g' (Set.Icc (-(1 : ℝ) / 2) 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (-(1 : ℝ) / 2) 0)
        · exact fun s hs => (hderiv' s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hderiv' s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm : s ∈ Set.Icc (-(1 : ℝ) / 2) 0 := interior_subset hs
          rw [(hderiv' s hsm).deriv]
          have hps : 0 < 1 + s := by linarith [hsm.1]
          rw [show 1 / (1 + s) - 1 - 6 * s = (-s) * (7 + 6 * s) / (1 + s) by field_simp [hps.ne']; ring]
          exact div_nonneg (mul_nonneg (by linarith [hsm.2]) (by linarith [hsm.1])) hps.le
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]
      exact hmono ht ⟨by norm_num, le_rfl⟩ ht.2
    have hanti_g : AntitoneOn g (Set.Icc (-(1 : ℝ) / 2) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-(1 : ℝ) / 2) 0)
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm : t ∈ Set.Icc (-(1 : ℝ) / 2) 0 := interior_subset ht
        rw [(hg_deriv t htm).deriv]
        exact hg'_nonpos t htm
    have h0 : g 0 = 0 := by simp [g]
    have hge := hanti_g ⟨hlo, hu0.le⟩ ⟨by norm_num, le_rfl⟩ hu0.le
    rw [h0] at hge
    dsimp only [g] at hge
    have hcube : (-u) ^ 3 = -(u ^ 3) := by ring
    rw [hcube]; linarith

/-- **Lemma 3, Part 1 (Uniform `ℓ₁` bound and asymptotic quadratic budget):**
    Under warden absolute continuity and non-redundancy, there exist constants `B_norm > 0`
    and `C_G > 0` (depending only on `W_Z, x_0, δ`) such that for every `n ≥ 1` and every
    length-`n` code `c` satisfying `D(P_{Z^n} ‖ Q_0^{⊗ n}) ≤ δ`, letting `s = √(n δ)` and
    `b_n = c.empActiveVec x0 s`:
    1. `∑_{x ∈ 𝒳₊} b_{n,x} ≤ B_norm`, and
    2. `G(b_n) ≤ 2 + C_G / √n`. -/
theorem lemma3_budget {Y1 Y2 : Type*} [Fintype Y1] [Fintype Y2]
    (WZ : DMC X Z) (x0 : X)
    (hact : Nonempty (Active X x0))
    (hac : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    (hnon : (dmcRow WZ x0).pmf ∉ convexHull ℝ (Set.range fun x : Active X x0 => (dmcRow WZ x.1).pmf))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B_norm > 0, ∃ C_G > 0, ∀ (n : ℕ) (hn : 0 < n) (c : StochBCCode X Y1 Y2 n),
      klNats (c.outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) n) ≤ δ →
      let s := Real.sqrt ((n : ℝ) * δ)
      let bn := c.empActiveVec x0 s
      (∑ x : Active X x0, bn x) ≤ B_norm ∧
      GForm WZ x0 bn ≤ 2 + C_G / Real.sqrt (n : ℝ) := by
  -- Step 1: Compactness of simplex gives `c1 := min_{r ∈ Δ(𝒳₊)} TV(r W_Z, Q_0) > 0`.
  have hne : (Simplex (Active X x0)).Nonempty := by
    obtain ⟨x_star⟩ := hact
    exact ⟨fun x => if x = x_star then 1 else 0, fun x => by dsimp; split_ifs <;> norm_num, by simp⟩
  let tvFun : (Active X x0 → ℝ) → ℝ := fun r =>
    (1 / 2 : ℝ) * ∑ z : Z, |(∑ x : Active X x0, r x * (WZ.trans x.1 z - WZ.trans x0 z))|
  have htv_cont : Continuous tvFun := by
    apply Continuous.mul continuous_const
    refine continuous_finset_sum' Finset.univ fun z _ => ?_
    exact continuous_abs.comp (continuous_finset_sum' Finset.univ fun x _ =>
      (continuous_apply x).mul continuous_const)
  obtain ⟨r0, hr0_mem, hr0_min⟩ := (isCompact_simplex (Active X x0)).exists_isMinOn hne htv_cont.continuousOn
  set c1 : ℝ := tvFun r0
  have hc1_pos : 0 < c1 := by
    have hnn : 0 ≤ c1 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => abs_nonneg _)
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hnon ?_)
    have hsum0 : ∑ z : Z, |∑ x : Active X x0, r0 x * (WZ.trans x.1 z - WZ.trans x0 z)| = 0 := by
      dsimp only [c1, tvFun] at h0; linarith
    have hz : ∀ z : Z, ∑ x : Active X x0, r0 x * WZ.trans x.1 z = WZ.trans x0 z := by
      intro z
      have habs : |∑ x : Active X x0, r0 x * (WZ.trans x.1 z - WZ.trans x0 z)| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => abs_nonneg _).mp hsum0 z (Finset.mem_univ z)
      have hdiff := abs_eq_zero.mp habs
      have hsub : (∑ x : Active X x0, r0 x * (WZ.trans x.1 z - WZ.trans x0 z)) =
          (∑ x : Active X x0, r0 x * WZ.trans x.1 z) - WZ.trans x0 z := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr0_mem.2, one_mul]
      linarith
    rw [convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, r0, fun x _ => hr0_mem.1 x, hr0_mem.2, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hr0_mem.2]
    funext z
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dmcRow] using hz z
  -- Step 2: Minimum positive entry `m_Z > 0` of `Q_0`.
  let suppZ : Finset Z := Finset.univ.filter fun z => 0 < WZ.trans x0 z
  have hsupp_ne : suppZ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum : ∑ z : Z, WZ.trans x0 z = 0 := by
      apply Finset.sum_eq_zero; intro z _
      have hz : z ∉ suppZ := hemp ▸ Finset.notMem_empty z
      simp only [suppZ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
      exact le_antisymm hz (WZ.nonneg x0 z)
    linarith [WZ.sum_one x0]
  obtain ⟨z_min, hz_min_mem, hz_min_le⟩ := suppZ.exists_min_image (fun z => WZ.trans x0 z) hsupp_ne
  set mZ : ℝ := WZ.trans x0 z_min
  have hmZ_pos : 0 < mZ := (Finset.mem_filter.mp hz_min_mem).2
  set B_norm : ℝ := Real.sqrt (1 / 2) / c1
  have hB_pos : 0 < B_norm := div_pos (Real.sqrt_pos.mpr (by norm_num)) hc1_pos
  -- Upper bound on `G(b)` when `∑ b_x ≤ B_norm` for small `n` where `|u| > 1/2`.
  set G_max : ℝ := (Fintype.card Z : ℝ) * B_norm ^ 2 / mZ
  set N0_sqrt : ℝ := 2 * Real.sqrt δ * B_norm / mZ
  set C_cube : ℝ := 2 * (Fintype.card Z : ℝ) * Real.sqrt δ * B_norm ^ 3 / mZ ^ 2
  set C_G : ℝ := max (C_cube + 1) (G_max * N0_sqrt + 1)
  have hCG_pos : 0 < C_G := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨B_norm, hB_pos, C_G, hCG_pos, fun n hn c hkl => ?_⟩
  intro s bn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hn_pos hδ)
  have hs_sq : s ^ 2 = (n : ℝ) * δ := Real.sq_sqrt (mul_pos hn_pos hδ).le
  -- Coordinate average `Qbar` equals `Q_0 + (s/n) ∑ b_{n,x} (Q_x - Q_0)`.
  let Qbar := coordAvgDist hn (c.outputDist WZ)
  have hQbar_eq : ∀ z : Z,
      Qbar.pmf z - WZ.trans x0 z =
        (s / (n : ℝ)) * ∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z) := by
    intro z
    have hcoord_out : ∀ i : Fin n,
        ((c.outputDist WZ).map fun w => w i).pmf z =
          ∑ x : X, (c.inputDist.map fun w => w i).pmf x * WZ.trans x z := by
      intro i
      classical
      simp only [StochBCCode.outputDist, outDist_pmf, ProbDist.map, DMC.power]
      -- Swap sums and use marginalization of product channel `W_Z^{⊗ n}` on coordinate `i`.
      have hmarg : ∀ u : Fin n → X,
          (∑ y : Fin n → Z, if y i = z then ∏ j : Fin n, WZ.trans (u j) (y j) else 0) =
            WZ.trans (u i) z := by
        intro u
        have h1 : (∑ y : Fin n → Z, if y i = z then ∏ j : Fin n, WZ.trans (u j) (y j) else 0) =
            ∏ j : Fin n, ∑ z' : Z, if j = i then (if z' = z then WZ.trans (u j) z' else 0)
              else WZ.trans (u j) z' := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y i = z
          · simp only [hy, ↓reduceIte]
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hji : j = i
            · subst hji; simp [hy]
            · simp [hji]
          · simp only [hy, ↓reduceIte]
            symm
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            simp [hy]
        rw [h1]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hi_val : (∑ z' : Z, if i = i then (if z' = z then WZ.trans (u i) z' else 0)
            else WZ.trans (u i) z') = WZ.trans (u i) z := by simp
        have hother : (∏ j ∈ Finset.univ.erase i,
            ∑ z' : Z, if j = i then (if z' = z then WZ.trans (u j) z' else 0)
              else WZ.trans (u j) z') = 1 := by
          apply Finset.prod_eq_one; intro j hj
          have hne' : j ≠ i := Finset.ne_of_mem_erase hj
          simp [hne', WZ.sum_one]
        rw [hi_val, hother, mul_one]
      have hLHS : (∑ y : Fin n → Z, if y i = z then ∑ u : Fin n → X, c.inputDist.pmf u * ∏ j : Fin n, WZ.trans (u j) (y j) else 0) =
          ∑ u : Fin n → X, c.inputDist.pmf u * WZ.trans (u i) z := by
        have hswap : (∑ y : Fin n → Z, if y i = z then ∑ u : Fin n → X, c.inputDist.pmf u * ∏ j : Fin n, WZ.trans (u j) (y j) else 0) =
            ∑ u : Fin n → X, ∑ y : Fin n → Z, if y i = z then c.inputDist.pmf u * ∏ j : Fin n, WZ.trans (u j) (y j) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs
          · rfl
          · simp
        rw [hswap]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hif : (∑ y : Fin n → Z,
            if y i = z then c.inputDist.pmf u * ∏ j : Fin n, WZ.trans (u j) (y j) else 0) =
            c.inputDist.pmf u * ∑ y : Fin n → Z, if y i = z then ∏ j : Fin n, WZ.trans (u j) (y j) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        rw [hif, hmarg u]
      have hRHS : (∑ x : X, (∑ u : Fin n → X, if u i = x then c.inputDist.pmf u else 0) * WZ.trans x z) =
          ∑ u : Fin n → X, c.inputDist.pmf u * WZ.trans (u i) z := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (u i)]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      convert hLHS.trans hRHS.symm
    have hQbar_z : Qbar.pmf z - WZ.trans x0 z =
        ((∑ i : Fin n, ∑ x : X, (c.inputDist.map fun w => w i).pmf x * (WZ.trans x z - WZ.trans x0 z))) / (n : ℝ) := by
      simp only [Qbar, coordAvgDist, hcoord_out]
      have h1 : ∀ i : Fin n,
          (∑ x : X, (c.inputDist.map fun w => w i).pmf x * (WZ.trans x z - WZ.trans x0 z)) =
            (∑ x : X, (c.inputDist.map fun w => w i).pmf x * WZ.trans x z) - WZ.trans x0 z := fun i => by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hQbar_z, Finset.sum_comm]
    -- Drop `x = x0` since `WZ.trans x0 z - WZ.trans x0 z = 0`.
    have hdrop : (∑ x : X, ∑ i : Fin n, (c.inputDist.map fun w => w i).pmf x * (WZ.trans x z - WZ.trans x0 z)) =
        ∑ x : Active X x0, ∑ i : Fin n, (c.inputDist.map fun w => w i).pmf x.1 * (WZ.trans x.1 z - WZ.trans x0 z) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ x0)]
      have hz0 : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ≠ x0),
          ∑ i : Fin n, (c.inputDist.map fun w => w i).pmf x * (WZ.trans x z - WZ.trans x0 z)) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        simp [hx]
      rw [hz0, add_zero]
      symm
      refine Finset.sum_bij (fun x _ => x.1)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun x1 _ x2 _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hdrop]
    simp only [bn, StochBCCode.empActiveVec]
    have hfactor : (∑ x : Active X x0, ∑ i : Fin n,
          (c.inputDist.map fun w => w i).pmf x.1 * (WZ.trans x.1 z - WZ.trans x0 z)) =
        s * ∑ x : Active X x0, ((1 / s) * ∑ i : Fin n, (c.inputDist.map fun w => w i).pmf x.1) *
          (WZ.trans x.1 z - WZ.trans x0 z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul]
      field_simp [hs_pos.ne']
    rw [hfactor, mul_div_right_comm]
  -- Absolute continuity of `c.outputDist WZ` wrt `iidDist (dmcRow WZ x0) n`.
  have hac_out : AbsCont (c.outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) n) := by
    intro y hy
    change (∏ i : Fin n, WZ.trans x0 (y i)) = 0 at hy
    obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hy
    simp only [StochBCCode.outputDist, outDist_pmf, DMC.power]
    apply Finset.sum_eq_zero; intro u _
    have h0 : WZ.trans (u i0) (y i0) = 0 := hac (u i0) (y i0) hi0
    have hp0 : (∏ j : Fin n, WZ.trans (u j) (y j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) h0
    rw [hp0, mul_zero]
  have hac_Qbar : AbsCont Qbar (dmcRow WZ x0) := by
    intro z hz
    simp only [Qbar, coordAvgDist]
    apply div_eq_zero_iff.mpr; left
    apply Finset.sum_eq_zero; intro i _
    have hsum := hQbar_eq z
    -- Direct from `hac_out`: any `w` with `w i = z` has `(outputDist WZ).pmf w = 0`.
    simp only [ProbDist.map]
    apply Finset.sum_eq_zero; intro w _
    split_ifs with hwi
    · apply hac_out w
      change (∏ j : Fin n, WZ.trans x0 (w j)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hwi.symm ▸ hz)
    · rfl
  -- Step 3: Coordinate-average KL bound `n * D(Qbar ‖ Q_0) ≤ δ`.
  have hQbar_kl : (n : ℝ) * klNats Qbar (dmcRow WZ x0) ≤ δ :=
    (coordAvg_klNats_le hn (c.outputDist WZ) (dmcRow WZ x0) hac_out).trans hkl
  -- Step 4: Pinsker gives `‖b_n‖_1 ≤ B_norm`.
  have hbn_nn : ∀ x : Active X x0, 0 ≤ bn x := fun x =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (c.inputDist.map fun w => w i).nonneg x.1)
  have hbn_sum_le : (∑ x : Active X x0, bn x) ≤ B_norm := by
    set S : ℝ := ∑ x : Active X x0, bn x
    by_cases hS : S = 0
    · rw [hS]; exact hB_pos.le
    have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hbn_nn x) (Ne.symm hS)
    let r : Active X x0 → ℝ := fun x => bn x / S
    have hr_mem : r ∈ Simplex (Active X x0) :=
      ⟨fun x => div_nonneg (hbn_nn x) hS_pos.le, by simp only [r, ← Finset.sum_div]; exact div_self hS_pos.ne'⟩
    have htv_eq : tvDistance Qbar (dmcRow WZ x0) = (s / (n : ℝ)) * S * tvFun r := by
      unfold tvDistance tvFun
      have hsub : ∀ z : Z, Qbar.pmf z - (dmcRow WZ x0).pmf z =
          (s / (n : ℝ)) * ∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z) := hQbar_eq
      simp_rw [hsub]
      have hpull : ∀ z : Z,
          |(s / (n : ℝ)) * ∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)| =
            ((s / (n : ℝ)) * S) * |∑ x : Active X x0, r x * (WZ.trans x.1 z - WZ.trans x0 z)| := by
        intro z
        have h1 : (s / (n : ℝ)) * ∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z) =
            ((s / (n : ℝ)) * S) * ∑ x : Active X x0, r x * (WZ.trans x.1 z - WZ.trans x0 z) := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [r]; field_simp [hS_pos.ne']
        rw [h1, abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg hs_pos.le hn_pos.le) hS_pos.le)]
      simp_rw [hpull]
      rw [← Finset.mul_sum]
      ring
    have hpinsker : 2 * (tvDistance Qbar (dmcRow WZ x0)) ^ 2 ≤ klNats Qbar (dmcRow WZ x0) :=
      Bridge.pinsker_inequality Qbar (dmcRow WZ x0) hac_Qbar
    have hkl_div : klNats Qbar (dmcRow WZ x0) ≤ δ / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; linarith
    have htv_ge : (s / (n : ℝ)) * S * c1 ≤ tvDistance Qbar (dmcRow WZ x0) := by
      rw [htv_eq]
      exact mul_le_mul_of_nonneg_left (hr0_min hr_mem) (mul_nonneg (div_nonneg hs_pos.le hn_pos.le) hS_pos.le)
    have hsq_le : 2 * ((s / (n : ℝ)) * S * c1) ^ 2 ≤ δ / (n : ℝ) := by
      have h1 : ((s / (n : ℝ)) * S * c1) ^ 2 ≤ (tvDistance Qbar (dmcRow WZ x0)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (mul_nonneg (div_nonneg hs_pos.le hn_pos.le) hS_pos.le) hc1_pos.le) htv_ge 2
      linarith
    have hsimp : ((s / (n : ℝ)) * S * c1) ^ 2 = (δ / (n : ℝ)) * (S * c1) ^ 2 := by
      have : (s / (n : ℝ)) ^ 2 = δ / (n : ℝ) := by
        rw [div_pow, hs_sq]; field_simp [hn_pos.ne']
      calc ((s / (n : ℝ)) * S * c1) ^ 2 = (s / (n : ℝ)) ^ 2 * (S * c1) ^ 2 := by ring
        _ = (δ / (n : ℝ)) * (S * c1) ^ 2 := by rw [this]
    rw [hsimp] at hsq_le
    have hSc1_sq : (S * c1) ^ 2 ≤ 1 / 2 := by
      have hpos_dn : 0 < δ / (n : ℝ) := div_pos hδ hn_pos
      nlinarith
    have hSc1 : S * c1 ≤ Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_sq (mul_nonneg hS_pos.le hc1_pos.le)]
      exact Real.sqrt_le_sqrt hSc1_sq
    exact (le_div_iff₀ hc1_pos).mpr hSc1
  refine ⟨hbn_sum_le, ?_⟩
  -- Step 5: Second-order Taylor lower bound gives `G(b_n) ≤ 2 + C_G / √n`.
  by_cases hsmall : Real.sqrt (n : ℝ) ≤ N0_sqrt
  · -- For small `n`, `G(b_n) ≤ G_max ≤ G_max * N0_sqrt / √n ≤ C_G / √n`.
    have hG_le : GForm WZ x0 bn ≤ G_max := by
      unfold GForm
      calc ∑ z : Z, (if WZ.trans x0 z ≤ 0 then 0 else
              (∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)) ^ 2 / WZ.trans x0 z)
          ≤ ∑ _z : Z, (B_norm ^ 2 / mZ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            split_ifs with hz
            · positivity
            · have hz_pos : 0 < WZ.trans x0 z := lt_of_not_ge hz
              have hz_ge : mZ ≤ WZ.trans x0 z := hz_min_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_pos⟩)
              have habs : |∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)| ≤ B_norm := by
                calc |∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)|
                    ≤ ∑ x : Active X x0, |bn x * (WZ.trans x.1 z - WZ.trans x0 z)| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ x : Active X x0, bn x := by
                      refine Finset.sum_le_sum fun x _ => ?_
                      rw [abs_mul, abs_of_nonneg (hbn_nn x)]
                      have hdiff : |WZ.trans x.1 z - WZ.trans x0 z| ≤ 1 := by
                        have h1 : WZ.trans x.1 z ≤ 1 := by
                          have := Finset.single_le_sum (f := WZ.trans x.1) (fun z' _ => WZ.nonneg x.1 z') (Finset.mem_univ z)
                          linarith [WZ.sum_one x.1]
                        have h2 : WZ.trans x0 z ≤ 1 := by
                          have := Finset.single_le_sum (f := WZ.trans x0) (fun z' _ => WZ.nonneg x0 z') (Finset.mem_univ z)
                          linarith [WZ.sum_one x0]
                        rw [abs_le]; constructor <;> linarith [WZ.nonneg x.1 z, WZ.nonneg x0 z]
                      nlinarith [hbn_nn x]
                  _ ≤ B_norm := hbn_sum_le
              have hsq : (∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)) ^ 2 ≤ B_norm ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              calc (∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)) ^ 2 / WZ.trans x0 z
                  ≤ B_norm ^ 2 / WZ.trans x0 z := div_le_div_of_nonneg_right hsq hz_pos.le
                _ ≤ B_norm ^ 2 / mZ := div_le_div_of_nonneg_left (sq_nonneg _) hmZ_pos hz_ge
        _ = G_max := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G_max]; ring
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h1 : G_max ≤ (G_max * N0_sqrt + 1) / Real.sqrt (n : ℝ) := by
      rw [le_div_iff₀ hsqrt_pos]
      have : G_max * Real.sqrt (n : ℝ) ≤ G_max * N0_sqrt :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      linarith
    have h2 : (G_max * N0_sqrt + 1) / Real.sqrt (n : ℝ) ≤ C_G / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right (le_max_right _ _) hsqrt_pos.le
    linarith
  · push Not at hsmall
    -- For large `n` (`√n > N0_sqrt`), every `|u_z| ≤ 1/2`, so apply `one_add_mul_log_sub_ge_quad_sub_cube`.
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hs_eq : s / (n : ℝ) = Real.sqrt δ / Real.sqrt (n : ℝ) := by
      dsimp only [s]
      rw [Real.sqrt_mul hn_pos.le]
      have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
      calc Real.sqrt (n : ℝ) * Real.sqrt δ / (n : ℝ)
          = Real.sqrt (n : ℝ) * Real.sqrt δ / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [← hn_eq]
        _ = Real.sqrt δ / Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
    have hsub0 : ∑ z : Z, (Qbar.pmf z - WZ.trans x0 z) = 0 := by
      rw [Finset.sum_sub_distrib, Qbar.sum_one, WZ.sum_one, sub_self]
    have hkl_lower : (δ / 2) * GForm WZ x0 bn - (δ / 2) * (C_cube / Real.sqrt (n : ℝ)) ≤
        (n : ℝ) * klNats Qbar (dmcRow WZ x0) := by
      rw [klNats_eq_sum]
      change _ ≤ (n : ℝ) * ∑ z : Z, if Qbar.pmf z ≤ 0 then 0 else Qbar.pmf z * Real.log (Qbar.pmf z / WZ.trans x0 z)
      have hkl_shift : (∑ z : Z, if Qbar.pmf z ≤ 0 then 0 else Qbar.pmf z * Real.log (Qbar.pmf z / WZ.trans x0 z)) =
          ∑ z : Z, ((if Qbar.pmf z ≤ 0 then 0 else Qbar.pmf z * Real.log (Qbar.pmf z / WZ.trans x0 z)) -
            (Qbar.pmf z - WZ.trans x0 z)) := by
        rw [Finset.sum_sub_distrib, hsub0, sub_zero]
      rw [hkl_shift, Finset.mul_sum]
      have hterm_ge : ∀ z : Z,
          (if WZ.trans x0 z ≤ 0 then (0 : ℝ) else
            (δ / 2) * ((∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)) ^ 2 / WZ.trans x0 z) -
              (δ * Real.sqrt δ * B_norm ^ 3 / (mZ ^ 2 * Real.sqrt (n : ℝ)))) ≤
          (n : ℝ) * ((if Qbar.pmf z ≤ 0 then 0 else Qbar.pmf z * Real.log (Qbar.pmf z / WZ.trans x0 z)) -
            (Qbar.pmf z - WZ.trans x0 z)) := by
        intro z
        by_cases hQz : WZ.trans x0 z ≤ 0
        · have hQ0 : WZ.trans x0 z = 0 := le_antisymm hQz (WZ.nonneg x0 z)
          have hQb0 : Qbar.pmf z = 0 := hac_Qbar z hQ0
          simp [hQz, hQ0, hQb0]
        · have hQz_pos : 0 < WZ.trans x0 z := lt_of_not_ge hQz
          have hQz_ge : mZ ≤ WZ.trans x0 z := hz_min_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQz_pos⟩)
          simp only [hQz, ↓reduceIte]
          set Δz : ℝ := ∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)
          set uz : ℝ := (s / (n : ℝ)) * Δz / WZ.trans x0 z
          have hΔ_abs : |Δz| ≤ B_norm := by
            calc |Δz| ≤ ∑ x : Active X x0, |bn x * (WZ.trans x.1 z - WZ.trans x0 z)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ x : Active X x0, bn x := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  rw [abs_mul, abs_of_nonneg (hbn_nn x)]
                  have h1 : WZ.trans x.1 z ≤ 1 := by
                    have := Finset.single_le_sum (f := WZ.trans x.1) (fun z' _ => WZ.nonneg x.1 z') (Finset.mem_univ z)
                    linarith [WZ.sum_one x.1]
                  have h2 : WZ.trans x0 z ≤ 1 := by
                    have := Finset.single_le_sum (f := WZ.trans x0) (fun z' _ => WZ.nonneg x0 z') (Finset.mem_univ z)
                    linarith [WZ.sum_one x0]
                  have hd : |WZ.trans x.1 z - WZ.trans x0 z| ≤ 1 := by
                    rw [abs_le]; constructor <;> linarith [WZ.nonneg x.1 z, WZ.nonneg x0 z]
                  nlinarith [hbn_nn x]
              _ ≤ B_norm := hbn_sum_le
          have huz_abs : |uz| ≤ 1 / 2 := by
            have h1 : |uz| = (Real.sqrt δ / Real.sqrt (n : ℝ)) * |Δz| / WZ.trans x0 z := by
              dsimp only [uz]; rw [hs_eq, abs_div, abs_mul, abs_of_pos (div_pos (Real.sqrt_pos.mpr hδ) hsqrt_pos),
                abs_of_pos hQz_pos]
            rw [h1]
            calc (Real.sqrt δ / Real.sqrt (n : ℝ)) * |Δz| / WZ.trans x0 z
                ≤ (Real.sqrt δ / Real.sqrt (n : ℝ)) * B_norm / WZ.trans x0 z := by
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hΔ_abs (div_nonneg (Real.sqrt_nonneg _) hsqrt_pos.le))
                    hQz_pos.le
              _ ≤ (Real.sqrt δ / Real.sqrt (n : ℝ)) * B_norm / mZ := by
                  exact div_le_div_of_nonneg_left
                    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hsqrt_pos.le) hB_pos.le)
                    hmZ_pos hQz_ge
              _ ≤ 1 / 2 := by
                  have hlt : 2 * Real.sqrt δ * B_norm / mZ < Real.sqrt (n : ℝ) := hsmall
                  have hmul1 : 2 * Real.sqrt δ * B_norm < Real.sqrt (n : ℝ) * mZ :=
                    (div_lt_iff₀ hmZ_pos).mp hlt
                  rw [div_le_iff₀ hmZ_pos]
                  have hmul2 : (Real.sqrt δ / Real.sqrt (n : ℝ)) * B_norm =
                      (Real.sqrt δ * B_norm) / Real.sqrt (n : ℝ) := by ring
                  rw [hmul2, div_le_iff₀ hsqrt_pos]
                  linarith
          have hQbar_z : Qbar.pmf z = WZ.trans x0 z * (1 + uz) := by
            calc Qbar.pmf z
                = WZ.trans x0 z + (Qbar.pmf z - WZ.trans x0 z) := by ring
              _ = WZ.trans x0 z + (s / (n : ℝ)) * Δz := by rw [hQbar_eq z]
              _ = WZ.trans x0 z * (1 + uz) := by dsimp only [uz]; field_simp [hQz_pos.ne']
          have hQbar_pos : 0 < Qbar.pmf z := by
            rw [hQbar_z]
            have h1 : (1 : ℝ) / 2 ≤ 1 + uz := by linarith [(abs_le.mp huz_abs).1]
            exact mul_pos hQz_pos (by linarith)
          have hnotle : ¬ Qbar.pmf z ≤ 0 := not_le.mpr hQbar_pos
          simp only [hnotle, ↓reduceIte]
          have hratio : Qbar.pmf z / WZ.trans x0 z = 1 + uz := by
            rw [hQbar_z]; field_simp [hQz_pos.ne']
          rw [hratio, hQbar_z]
          have htaylor := one_add_mul_log_sub_ge_quad_sub_cube huz_abs
          have hmul := mul_le_mul_of_nonneg_left htaylor (mul_nonneg hn_pos.le hQz_pos.le)
          have hquad : (n : ℝ) * WZ.trans x0 z * (uz ^ 2 / 2) = (δ / 2) * (Δz ^ 2 / WZ.trans x0 z) := by
            dsimp only [uz]
            rw [div_pow, mul_pow, div_pow, hs_sq]
            field_simp [hn_pos.ne', hQz_pos.ne']
          have hcube : (n : ℝ) * WZ.trans x0 z * |uz| ^ 3 ≤
              δ * Real.sqrt δ * B_norm ^ 3 / (mZ ^ 2 * Real.sqrt (n : ℝ)) := by
            have h1 : |uz| = (Real.sqrt δ / Real.sqrt (n : ℝ)) * |Δz| / WZ.trans x0 z := by
              dsimp only [uz]; rw [hs_eq, abs_div, abs_mul, abs_of_pos (div_pos (Real.sqrt_pos.mpr hδ) hsqrt_pos),
                abs_of_pos hQz_pos]
            rw [h1]
            have hcube_eq : (n : ℝ) * WZ.trans x0 z * ((Real.sqrt δ / Real.sqrt (n : ℝ)) * |Δz| / WZ.trans x0 z) ^ 3 =
                δ * Real.sqrt δ * |Δz| ^ 3 / (WZ.trans x0 z ^ 2 * Real.sqrt (n : ℝ)) := by
              have hsqd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
              have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              have hcubed : Real.sqrt δ ^ 3 = δ * Real.sqrt δ := by rw [pow_succ, hsqd]
              have hcuben : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by rw [pow_succ, hsqn]
              rw [div_pow, mul_pow, div_pow, hcubed, hcuben]
              field_simp [hn_pos.ne', hQz_pos.ne', hsqrt_pos.ne']
            rw [hcube_eq]
            have hΔ3 : |Δz| ^ 3 ≤ B_norm ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hΔ_abs 3
            have hQ2 : mZ ^ 2 ≤ WZ.trans x0 z ^ 2 := pow_le_pow_left₀ hmZ_pos.le hQz_ge 2
            calc δ * Real.sqrt δ * |Δz| ^ 3 / (WZ.trans x0 z ^ 2 * Real.sqrt (n : ℝ))
                ≤ δ * Real.sqrt δ * B_norm ^ 3 / (WZ.trans x0 z ^ 2 * Real.sqrt (n : ℝ)) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ3 (by positivity)) (by positivity)
              _ ≤ δ * Real.sqrt δ * B_norm ^ 3 / (mZ ^ 2 * Real.sqrt (n : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_right hQ2 hsqrt_pos.le)
          have hrew : (n : ℝ) * (WZ.trans x0 z * (1 + uz) * Real.log (1 + uz) - (WZ.trans x0 z * (1 + uz) - WZ.trans x0 z)) =
              (n : ℝ) * WZ.trans x0 z * ((1 + uz) * Real.log (1 + uz) - uz) := by ring
          rw [hrew]
          linarith
      have hsum_le := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hterm_ge z
      have hLHS_le : (δ / 2) * GForm WZ x0 bn - (δ / 2) * (C_cube / Real.sqrt (n : ℝ)) ≤
          ∑ z : Z, (if WZ.trans x0 z ≤ 0 then (0 : ℝ) else
            (δ / 2) * ((∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)) ^ 2 / WZ.trans x0 z) -
              (δ * Real.sqrt δ * B_norm ^ 3 / (mZ ^ 2 * Real.sqrt (n : ℝ)))) := by
        have hsplit_sum : (∑ z : Z, if WZ.trans x0 z ≤ 0 then (0 : ℝ) else
            (δ / 2) * ((∑ x : Active X x0, bn x * (WZ.trans x.1 z - WZ.trans x0 z)) ^ 2 / WZ.trans x0 z) -
              (δ * Real.sqrt δ * B_norm ^ 3 / (mZ ^ 2 * Real.sqrt (n : ℝ)))) ≥
            (δ / 2) * GForm WZ x0 bn - ∑ _z : Z, (δ * Real.sqrt δ * B_norm ^ 3 / (mZ ^ 2 * Real.sqrt (n : ℝ))) := by
          unfold GForm
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun z _ => ?_
          split_ifs
          · simp only [mul_zero, zero_sub, neg_nonpos]; positivity
          · exact le_rfl
        have hconst : (∑ _z : Z, (δ * Real.sqrt δ * B_norm ^ 3 / (mZ ^ 2 * Real.sqrt (n : ℝ)))) =
            (δ / 2) * (C_cube / Real.sqrt (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [C_cube]; ring
        linarith
      exact hLHS_le.trans hsum_le
    have hG_bound : GForm WZ x0 bn ≤ 2 + C_cube / Real.sqrt (n : ℝ) := by
      have h1 : (δ / 2) * GForm WZ x0 bn ≤ δ + (δ / 2) * (C_cube / Real.sqrt (n : ℝ)) := by linarith
      have hδ2 : 0 < δ / 2 := by positivity
      have h2 : (δ / 2) * GForm WZ x0 bn ≤ (δ / 2) * (2 + C_cube / Real.sqrt (n : ℝ)) := by linarith
      exact le_of_mul_le_mul_left h2 hδ2
    have hCG_ge : C_cube / Real.sqrt (n : ℝ) ≤ C_G / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right ((by linarith : C_cube ≤ C_cube + 1).trans (le_max_left _ _)) hsqrt_pos.le
    linarith

end CoordinateAverageAndTaylor

section FanoAndConditionalDivergence

variable {X Y Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Exact identity `F_W = I(T; Y^n) + D(P_{Y^n} ‖ W_0^{⊗ n})` for any channel `W` and code `c`. -/
theorem condDivF_eq_mi_add_kl {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) :
    let K : DMC (Fin c.M2 × Fin c.KS) (Fin n → X) :=
      { trans := fun t x => (c.condInputGivenT t).pmf x
        nonneg := fun t x => (c.condInputGivenT t).nonneg x
        sum_one := fun t => (c.condInputGivenT t).sum_one }
    c.condDivF W x0 =
      miNats ((dmcComp K (W.power n)).joint c.tDist) +
        klNats (c.outputDist W) (Bridge.iidDist (dmcRow W x0) n) := by
  intro K
  have houtK : outDist K c.tDist = c.inputDist := by
    apply probDist_ext; intro x
    simp only [outDist_pmf, K, StochBCCode.condInputGivenT, StochBCCode.tDist,
      StochBCCode.inputDist, StochBCCode.msgKeyDist, ProbDist.prod, ProbDist.uniform]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hM1 : (Fintype.card (Fin c.M1) : ℝ) = (c.M1 : ℝ) := by simp
    have hM2 : (Fintype.card (Fin c.M2) : ℝ) = (c.M2 : ℝ) := by simp
    simp only [hM1, hM2]
    have hswap : (∑ m2 : Fin c.M2, ∑ s : Fin c.KS,
        1 / (c.M2 : ℝ) * c.keyDist.pmf s * (1 / (c.M1 : ℝ) * ∑ m1 : Fin c.M1, c.enc.trans (m1, m2, s) x)) =
        ∑ m1 : Fin c.M1, ∑ m2 : Fin c.M2, ∑ s : Fin c.KS,
          (1 / (c.M1 : ℝ) * (1 / (c.M2 : ℝ) * c.keyDist.pmf s)) * c.enc.trans (m1, m2, s) x := by
      calc (∑ m2 : Fin c.M2, ∑ s : Fin c.KS,
              1 / (c.M2 : ℝ) * c.keyDist.pmf s * (1 / (c.M1 : ℝ) * ∑ m1 : Fin c.M1, c.enc.trans (m1, m2, s) x))
          = ∑ m2 : Fin c.M2, ∑ s : Fin c.KS, ∑ m1 : Fin c.M1,
              (1 / (c.M1 : ℝ) * (1 / (c.M2 : ℝ) * c.keyDist.pmf s)) * c.enc.trans (m1, m2, s) x := by
            refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ => ?_
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m1 _ => by ring
        _ = ∑ m2 : Fin c.M2, ∑ m1 : Fin c.M1, ∑ s : Fin c.KS,
              (1 / (c.M1 : ℝ) * (1 / (c.M2 : ℝ) * c.keyDist.pmf s)) * c.enc.trans (m1, m2, s) x := by
            refine Finset.sum_congr rfl fun m2 _ => Finset.sum_comm
        _ = ∑ m1 : Fin c.M1, ∑ m2 : Fin c.M2, ∑ s : Fin c.KS,
              (1 / (c.M1 : ℝ) * (1 / (c.M2 : ℝ) * c.keyDist.pmf s)) * c.enc.trans (m1, m2, s) x :=
            Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Fintype.sum_prod_type]
  have hac_pow : ∀ u : Fin n → X, AbsCont (dmcRow (W.power n) u) (dmcRow (W.power n) (fun _ => x0)) := by
    intro u y hy
    change (∏ i : Fin n, W.trans x0 (y i)) = 0 at hy
    obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hy
    change (∏ i : Fin n, W.trans (u i) (y i)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (hac (u i0) (y i0) hi0)
  have hmi := miNats_markov_eq_exp_divFunc_sub (W.power n) (fun _ => x0) hac_pow c.tDist K
  have hiid : dmcRow (W.power n) (fun _ => x0) = Bridge.iidDist (dmcRow W x0) n := by
    apply probDist_ext; intro y; rfl
  have hdiv_sum : (∑ t : Fin c.M2 × Fin c.KS, c.tDist.pmf t * divFunc (W.power n) (fun _ => x0) (dmcRow K t)) =
      c.condDivF W x0 := by
    unfold StochBCCode.condDivF divFunc StochBCCode.condOutGivenT
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hiid]
    congr 2
  have hdiv_out : divFunc (W.power n) (fun _ => x0) (outDist K c.tDist) =
      klNats (c.outputDist W) (Bridge.iidDist (dmcRow W x0) n) := by
    rw [divFunc, houtK, hiid]; rfl
  rw [hdiv_sum, hdiv_out] at hmi
  linarith

/-- Helper: `binaryEntropy p ≤ 1` for all `p ∈ [0, 1]`, so `log 2 * binaryEntropy p ≤ log 2`. -/
lemma log2_mul_binaryEntropy_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.log 2 * binaryEntropy p ≤ Real.log 2 := by
  have h1 : binaryEntropy p ≤ 1 := by
    have h := Bridge.shannonEntropy_le_log2_card (ProbDist.bernoulli p hp0 hp1)
    have hcard : Fintype.card Bool = 2 := by decide
    rw [hcard] at h
    have hlog2 : log2 (2 : ℝ) = 1 := by unfold log2; exact div_self (Real.log_pos (by norm_num)).ne'
    have hent : shannonEntropy (ProbDist.bernoulli p hp0 hp1) = binaryEntropy p := by
      unfold shannonEntropy binaryEntropy ProbDist.bernoulli
      simp [Fintype.sum_bool, add_comm]
    rw [hent, Nat.cast_ofNat, hlog2] at h
    exact h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- **Lemma 3, Part 2 (`F_Z` upper bound):**
    `F_Z ≤ log M_2 + H(S_n) + D(P_{Z^n} ‖ Q_0^{⊗ n})`. -/
theorem lemma3_FZ_upper {n : ℕ} (c : StochBCCode X Y1 Y2 n) (WZ : DMC X Z) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0)) :
    c.condDivF WZ x0 ≤
      Real.log (c.M2 : ℝ) + entNats c.keyDist +
        klNats (c.outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) n) := by
  rw [condDivF_eq_mi_add_kl c WZ x0 hac]
  set K : DMC (Fin c.M2 × Fin c.KS) (Fin n → X) :=
    { trans := fun t x => (c.condInputGivenT t).pmf x
      nonneg := fun t x => (c.condInputGivenT t).nonneg x
      sum_one := fun t => (c.condInputGivenT t).sum_one }
  have hmi_le_ent : miNats ((dmcComp K (WZ.power n)).joint c.tDist) ≤ entNats c.tDist := by
    unfold miNats entNats mutualInfo
    have hfst : ((dmcComp K (WZ.power n)).joint c.tDist).fst = c.tDist := by
      apply probDist_ext; intro t
      simp only [ProbDist.fst, DMC.joint, ← Finset.mul_sum, (dmcComp K (WZ.power n)).sum_one, mul_one]
    have hcond := Bridge.condEntropy_nonneg ((dmcComp K (WZ.power n)).joint c.tDist)
    unfold condEntropy at hcond
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmi_le : shannonEntropy ((dmcComp K (WZ.power n)).joint c.tDist).fst +
        shannonEntropy ((dmcComp K (WZ.power n)).joint c.tDist).snd -
        shannonEntropy ((dmcComp K (WZ.power n)).joint c.tDist) ≤ shannonEntropy c.tDist := by
      rw [hfst]; linarith
    exact mul_le_mul_of_nonneg_left hmi_le hlog2
  have hent_t : entNats c.tDist = Real.log (c.M2 : ℝ) + entNats c.keyDist := by
    let : Nonempty (Fin c.M2) := ⟨⟨0, c.hM2⟩⟩
    unfold entNats StochBCCode.tDist
    rw [Bridge.shannonEntropy_prod, mul_add]
    congr 1
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hM2_pos : (0 : ℝ) < (c.M2 : ℝ) := Nat.cast_pos.mpr c.hM2
    unfold shannonEntropy negPLogP log2 ProbDist.uniform
    simp only [Fintype.card_fin]
    have hpos : ¬ (1 : ℝ) / (c.M2 : ℝ) ≤ 0 := not_le.mpr (by positivity)
    simp only [hpos, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, Real.log_inv]
    field_simp [hlog2, hM2_pos.ne']
  linarith

/-- **Lemma 3, Part 2 (`F_2` Fano lower bound):**
    `log M_2 - (err2 * log M_2 + log 2) ≤ F_2`. -/
theorem lemma3_F2_lower {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W2 : DMC X Y2) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0)) :
    Real.log (c.M2 : ℝ) - (c.err2 W2 * Real.log (c.M2 : ℝ) + Real.log 2) ≤ c.condDivF W2 x0 := by
  haveI : Nonempty (Fin c.M2) := ⟨⟨0, c.hM2⟩⟩
  rw [condDivF_eq_mi_add_kl c W2 x0 hac]
  set K : DMC (Fin c.M2 × Fin c.KS) (Fin n → X) :=
    { trans := fun t x => (c.condInputGivenT t).pmf x
      nonneg := fun t x => (c.condInputGivenT t).nonneg x
      sum_one := fun t => (c.condInputGivenT t).sum_one }
  have hkl_nn : 0 ≤ klNats (c.outputDist W2) (Bridge.iidDist (dmcRow W2 x0) n) := by
    apply klNats_nonneg
    intro y hy
    change (∏ i : Fin n, W2.trans x0 (y i)) = 0 at hy
    obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hy
    simp only [StochBCCode.outputDist, outDist_pmf, DMC.power]
    apply Finset.sum_eq_zero; intro u _
    have h0 : W2.trans (u i0) (y i0) = 0 := hac (u i0) (y i0) hi0
    rw [Finset.prod_eq_zero (Finset.mem_univ i0) h0, mul_zero]
  -- Joint law `P_{M2, (Y2^n, S)}` = map of `((dmcComp K (W2.power n)).joint c.tDist)`
  let P_TY : ProbDist ((Fin c.M2 × Fin c.KS) × (Fin n → Y2)) := (dmcComp K (W2.power n)).joint c.tDist
  let P_MY : ProbDist (Fin c.M2 × ((Fin n → Y2) × Fin c.KS)) :=
    P_TY.map fun p => (p.1.1, (p.2, p.1.2))
  -- Apply Fano's inequality to `P_MY` with decoder `c.dec2`.
  have hfano := Bridge.fano_inequality_card P_MY c.dec2
  have herr_eq : Bridge.estErrorProb P_MY c.dec2 = c.err2 W2 := by
    classical
    unfold Bridge.estErrorProb StochBCCode.err2
    simp only [P_MY, P_TY, ProbDist.map, DMC.joint, dmcComp_trans, K,
      StochBCCode.condInputGivenT, StochBCCode.tDist, StochBCCode.msgKeyDist, ProbDist.prod, ProbDist.uniform]
    -- Both equal `∑ m2, ∑ s, ∑ y, (if dec2(y,s) ≠ m2 then P(m2, s, y) else 0)`
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    -- Collapse `ProbDist.map` indicator sum on LHS
    have hLHS : ∀ (m2 : Fin c.M2) (y : Fin n → Y2) (s : Fin c.KS),
        (∑ p : (Fin c.M2 × Fin c.KS) × (Fin n → Y2),
          if (p.1.1, (p.2, p.1.2)) = (m2, (y, s)) then
            (1 / (Fintype.card (Fin c.M2) : ℝ) * c.keyDist.pmf p.1.2) *
              ∑ x : Fin n → X, ((1 / (c.M1 : ℝ)) * ∑ m1 : Fin c.M1, c.enc.trans (m1, p.1.1, p.1.2) x) *
                (W2.power n).trans x p.2
          else 0) =
        (1 / (c.M2 : ℝ) * c.keyDist.pmf s) *
          ∑ x : Fin n → X, ((1 / (c.M1 : ℝ)) * ∑ m1 : Fin c.M1, c.enc.trans (m1, m2, s) x) *
            (W2.power n).trans x y := by
      intro m2 y s
      rw [Finset.sum_eq_single ((m2, s), y)]
      · simp
      · rintro ⟨⟨m2', s'⟩, y'⟩ _ hne
        have : ¬ (m2', (y', s')) = (m2, (y, s)) := by
          intro heq; apply hne
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          rfl
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ m2 : Fin c.M2, ∑ y : Fin n → Y2, ∑ s : Fin c.KS,
        if c.dec2 (y, s) ≠ m2 then
          (1 / (c.M2 : ℝ) * c.keyDist.pmf s) *
            ∑ x : Fin n → X, ((1 / (c.M1 : ℝ)) * ∑ m1 : Fin c.M1, c.enc.trans (m1, m2, s) x) *
              (W2.power n).trans x y
        else 0)
    · refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases h : c.dec2 (y, s) = m2
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
        have h' := hLHS m2 y s
        simp_rw [Fintype.sum_prod_type] at h'
        exact h'
    -- Rearrange RHS to match LHS
    symm
    have hM1 : (Fintype.card (Fin c.M1) : ℝ) = (c.M1 : ℝ) := by simp
    have hM2 : (Fintype.card (Fin c.M2) : ℝ) = (c.M2 : ℝ) := by simp
    simp only [hM1, hM2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m2 _ => ?_
    trans (∑ s : Fin c.KS, ∑ y : Fin n → Y2,
        if c.dec2 (y, s) ≠ m2 then
          (1 / (c.M2 : ℝ) * c.keyDist.pmf s) *
            ∑ x : Fin n → X, (1 / (c.M1 : ℝ) * ∑ m1 : Fin c.M1, c.enc.trans (m1, m2, s) x) *
              (W2.power n).trans x y
        else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : c.dec2 (y, s) = m2
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m1 _ => by ring
    · exact Finset.sum_comm
  have hpe0 : 0 ≤ c.err2 W2 := c.err2_nonneg W2
  have hpe1 : c.err2 W2 ≤ 1 := by
    rw [← herr_eq]
    unfold Bridge.estErrorProb
    refine (Finset.sum_le_sum fun xy _ => ?_).trans P_MY.sum_one.le
    split_ifs
    · exact le_rfl
    · exact P_MY.nonneg xy
  -- Marginals of `P_MY`: `P_MY.fst = uniform`, `P_MY.snd.fst = P_TY.snd`, `P_MY.snd.snd = c.keyDist`.
  have hP_MY_fst : P_MY.fst = ProbDist.uniform := by
    apply probDist_ext; intro m2
    classical
    simp only [ProbDist.fst, P_MY, ProbDist.map]
    rw [Finset.sum_comm]
    have h1 : (∑ a : (Fin c.M2 × Fin c.KS) × (Fin n → Y2),
        ∑ b : (Fin n → Y2) × Fin c.KS, if (a.1.1, (a.2, a.1.2)) = (m2, b) then P_TY.pmf a else 0) =
        ∑ a : (Fin c.M2 × Fin c.KS) × (Fin n → Y2), if a.1.1 = m2 then P_TY.pmf a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.1.1 = m2
      · subst ha
        rw [Finset.sum_eq_single (a.2, a.1.2)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [ha]
    trans (∑ a : (Fin c.M2 × Fin c.KS) × (Fin n → Y2), if a.1.1 = m2 then P_TY.pmf a else 0)
    · convert h1
    rw [Fintype.sum_prod_type]
    simp_rw [P_TY, DMC.joint]
    have h2 : (∑ t : Fin c.M2 × Fin c.KS, ∑ y : Fin n → Y2,
        if t.1 = m2 then c.tDist.pmf t * (dmcComp K (W2.power n)).trans t y else 0) =
        ∑ t : Fin c.M2 × Fin c.KS, if t.1 = m2 then c.tDist.pmf t else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.1 = m2
      · rw [if_pos ht]
        simp_rw [if_pos ht, ← Finset.mul_sum]
        rw [(dmcComp K (W2.power n)).sum_one, mul_one]
      · simp [ht]
    rw [h2, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m2]
    · simp [StochBCCode.tDist, ProbDist.prod, ← Finset.mul_sum, c.keyDist.sum_one]
    · intro m2' _ hm2'; simp [hm2']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `I(M2; Y2^n, S) ≤ I(M2, S; Y2^n)` because `M2` and `S` are independent!
  have hmi_ge : miNats P_MY ≤ miNats P_TY := by
    unfold miNats mutualInfo
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
    have hP_TY_fst : P_TY.fst = c.tDist := by
      apply probDist_ext; intro t
      simp only [ProbDist.fst, P_TY, DMC.joint, ← Finset.mul_sum, (dmcComp K (W2.power n)).sum_one, mul_one]
    let e : ((Fin c.M2 × Fin c.KS) × (Fin n → Y2)) ≃ (Fin c.M2 × ((Fin n → Y2) × Fin c.KS)) :=
      { toFun := fun p => (p.1.1, (p.2, p.1.2))
        invFun := fun q => ((q.1, q.2.2), q.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have hH_eq : shannonEntropy P_MY = shannonEntropy P_TY :=
      Bridge.shannonEntropy_map_equiv e P_TY
    have hPMY_pmf : ∀ (m2 : Fin c.M2) (y : Fin n → Y2) (s : Fin c.KS),
        P_MY.pmf (m2, (y, s)) = P_TY.pmf ((m2, s), y) := by
      intro m2 y s
      classical
      simp only [P_MY, ProbDist.map]
      rw [Finset.sum_eq_single ((m2, s), y)]
      · simp
      · rintro ⟨⟨m2', s'⟩, y'⟩ _ hne
        have : ¬ (m2', (y', s')) = (m2, (y, s)) := fun h => hne (by
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsubadd : shannonEntropy P_MY.snd ≤ shannonEntropy P_TY.snd + shannonEntropy c.keyDist := by
      have h1 := Bridge.shannonEntropy_subadd P_MY.snd
      have hfst_snd : P_MY.snd.fst = P_TY.snd := by
        apply probDist_ext; intro y
        simp only [ProbDist.fst, ProbDist.snd, hPMY_pmf]
        rw [Finset.sum_comm, Fintype.sum_prod_type]
      have hsnd_snd : P_MY.snd.snd = c.keyDist := by
        apply probDist_ext; intro s
        simp only [ProbDist.snd, hPMY_pmf]
        rw [Finset.sum_comm]
        simp_rw [P_TY, DMC.joint, ← Finset.mul_sum, (dmcComp K (W2.power n)).sum_one, mul_one,
          StochBCCode.tDist, ProbDist.prod, ← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
      rw [hfst_snd, hsnd_snd] at h1
      exact h1
    rw [hP_TY_fst, hP_MY_fst, hH_eq, StochBCCode.tDist, Bridge.shannonEntropy_prod]
    linarith
  -- Combine `hfano` with `hmi_ge` and `log2_mul_binaryEntropy_le`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_M2 : Real.log 2 * shannonEntropy P_MY.fst = Real.log (c.M2 : ℝ) := by
    rw [hP_MY_fst]
    have hM2_pos : (0 : ℝ) < (c.M2 : ℝ) := Nat.cast_pos.mpr c.hM2
    unfold shannonEntropy negPLogP log2 ProbDist.uniform
    simp only [Fintype.card_fin]
    have hpos : ¬ (1 : ℝ) / (c.M2 : ℝ) ≤ 0 := not_le.mpr (by positivity)
    simp only [hpos, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, Real.log_inv]
    field_simp [hlog2_pos.ne', hM2_pos.ne']
  have hfano_nats : Real.log 2 * condEntropy P_MY ≤
      Real.log 2 + c.err2 W2 * Real.log (c.M2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hfano hlog2_pos.le
    rw [mul_add, herr_eq] at hmul
    have h1 := log2_mul_binaryEntropy_le hpe0 hpe1
    have h2 : Real.log 2 * (c.err2 W2 * log2 (Fintype.card (Fin c.M2) : ℝ)) =
        c.err2 W2 * Real.log (c.M2 : ℝ) := by
      unfold log2; simp only [Fintype.card_fin]; field_simp [hlog2_pos.ne']
    linarith
  have hmi_MY : miNats P_MY = Real.log 2 * shannonEntropy P_MY.fst - Real.log 2 * condEntropy P_MY := by
    unfold miNats mutualInfo condEntropy; ring
  linarith

/-- Helper: `∑_{u : Fin n → X} P_{X^n}(u) * d_{W^{⊗ n}}(u) = s * (d_W · b_n)`. -/
lemma dot_dFunc_power_eq {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) {s : ℝ} (hs : 0 < s) :
    (∑ u : Fin n → X, c.inputDist.pmf u * dFunc (W.power n) (fun _ => x0) u) =
      s * ∑ x : Active X x0, c.empActiveVec x0 s x * dFunc W x0 x.1 := by
  have hd_add : ∀ u : Fin n → X,
      dFunc (W.power n) (fun _ => x0) u = ∑ i : Fin n, dFunc W x0 (u i) := by
    intro u
    unfold dFunc
    rw [klNats_eq_uncond_sum]
    simp_rw [klNats_eq_uncond_sum]
    have hterm : ∀ y : Fin n → Y,
        (dmcRow (W.power n) u).pmf y * Real.log ((dmcRow (W.power n) u).pmf y / (dmcRow (W.power n) (fun _ => x0)).pmf y) =
          (∏ j : Fin n, W.trans (u j) (y j)) * ∑ i : Fin n, Real.log (W.trans (u i) (y i) / W.trans x0 (y i)) := by
      intro y
      change (∏ j : Fin n, W.trans (u j) (y j)) *
        Real.log ((∏ j : Fin n, W.trans (u j) (y j)) / ∏ j : Fin n, W.trans x0 (y j)) = _
      by_cases hprod : (∏ j : Fin n, W.trans (u j) (y j)) = 0
      · simp [hprod]
      have hpos : ∀ j : Fin n, 0 < W.trans (u j) (y j) := fun j =>
        lt_of_le_of_ne (W.nonneg _ _) (Ne.symm fun hj => hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj))
      have hpos0 : ∀ j : Fin n, 0 < W.trans x0 (y j) := fun j => by
        by_contra h0
        have hz : W.trans x0 (y j) = 0 := le_antisymm (not_lt.mp h0) (W.nonneg _ _)
        exact (hpos j).ne' (hac (u j) (y j) hz)
      rw [← Finset.prod_div_distrib, Real.log_prod]
      exact fun j _ => div_ne_zero (hpos j).ne' (hpos0 j).ne'
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Marginalize `∏_{j ≠ i} W(y_j | u_j) = 1`.
    have hmarg : (∑ y : Fin n → Y, (∏ j : Fin n, W.trans (u j) (y j)) *
        Real.log (W.trans (u i) (y i) / W.trans x0 (y i))) =
        ∑ yi : Y, W.trans (u i) yi * Real.log (W.trans (u i) yi / W.trans x0 yi) := by
      have hprod : (∑ y : Fin n → Y, ∏ j : Fin n,
          (if j = i then W.trans (u j) (y j) * Real.log (W.trans (u j) (y j) / W.trans x0 (y j))
           else W.trans (u j) (y j))) =
          ∏ j : Fin n, ∑ yj : Y,
            if j = i then W.trans (u j) yj * Real.log (W.trans (u j) yj / W.trans x0 yj)
            else W.trans (u j) yj :=
        (Fintype.prod_sum (fun j yj =>
          if j = i then W.trans (u j) yj * Real.log (W.trans (u j) yj / W.trans x0 yj)
          else W.trans (u j) yj)).symm
      have hLHS : (∑ y : Fin n → Y, (∏ j : Fin n, W.trans (u j) (y j)) *
          Real.log (W.trans (u i) (y i) / W.trans x0 (y i))) =
          ∑ y : Fin n → Y, ∏ j : Fin n,
            if j = i then W.trans (u j) (y j) * Real.log (W.trans (u j) (y j) / W.trans x0 (y j))
            else W.trans (u j) (y j) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 : (∏ j : Fin n, W.trans (u j) (y j)) =
            W.trans (u i) (y i) * ∏ j ∈ Finset.univ.erase i, W.trans (u j) (y j) :=
          (Finset.mul_prod_erase Finset.univ (fun j => W.trans (u j) (y j)) (Finset.mem_univ i)).symm
        have h2 : (∏ j : Fin n,
              if j = i then W.trans (u j) (y j) * Real.log (W.trans (u j) (y j) / W.trans x0 (y j))
              else W.trans (u j) (y j)) =
            (W.trans (u i) (y i) * Real.log (W.trans (u i) (y i) / W.trans x0 (y i))) *
              ∏ j ∈ Finset.univ.erase i,
                if j = i then W.trans (u j) (y j) * Real.log (W.trans (u j) (y j) / W.trans x0 (y j))
                else W.trans (u j) (y j) := by
          have := (Finset.mul_prod_erase Finset.univ (fun j =>
            if j = i then W.trans (u j) (y j) * Real.log (W.trans (u j) (y j) / W.trans x0 (y j))
            else W.trans (u j) (y j)) (Finset.mem_univ i)).symm
          simpa using this
        have hother : (∏ j ∈ Finset.univ.erase i,
            if j = i then W.trans (u j) (y j) * Real.log (W.trans (u j) (y j) / W.trans x0 (y j))
            else W.trans (u j) (y j)) = ∏ j ∈ Finset.univ.erase i, W.trans (u j) (y j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [h1, h2, hother]; ring
      rw [hLHS, hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : (∏ j ∈ Finset.univ.erase i, ∑ yj : Y,
          if j = i then W.trans (u j) yj * Real.log (W.trans (u j) yj / W.trans x0 yj)
          else W.trans (u j) yj) = 1 :=
        Finset.prod_eq_one fun j hj => by simp [Finset.ne_of_mem_erase hj, W.sum_one]
      rw [hrest, mul_one]; simp
    exact hmarg
  simp_rw [hd_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ u : Fin n → X, c.inputDist.pmf u * dFunc W x0 (u i)) =
        ∑ x : X, (c.inputDist.map fun w => w i).pmf x * dFunc W x0 x := by
    intro i
    classical
    simp only [ProbDist.map, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (u i)]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  -- Drop `x0` since `dFunc W x0 x0 = 0`.
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ x0)]
  have hz : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ≠ x0),
      ∑ i : Fin n, (c.inputDist.map fun w => w i).pmf x * dFunc W x0 x) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    simp [hx, dFunc_self]
  rw [hz, add_zero]
  symm
  refine Finset.sum_bij (fun x _ => x.1)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun x1 _ x2 _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ => ?_)
  simp only [StochBCCode.empActiveVec, ← Finset.sum_mul]
  field_simp [hs.ne']

/-- **Lemma 3, Part 2 (Receiver 1 Fano + conditional-divergence bound, eq. (12)):**
    `log M_1 - (err1 * log M_1 + log 2) ≤ s * (d_1 · b_n) - F_1`. -/
theorem lemma3_m1_F1_upper {n : ℕ} (c : StochBCCode X Y1 Y2 n) (W1 : DMC X Y1) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0)) {s : ℝ} (hs : 0 < s) :
    Real.log (c.M1 : ℝ) - (c.err1 W1 * Real.log (c.M1 : ℝ) + Real.log 2) ≤
      s * (∑ x : Active X x0, c.empActiveVec x0 s x * dFunc W1 x0 x.1) - c.condDivF W1 x0 := by
  haveI : Nonempty (Fin c.M1) := ⟨⟨0, c.hM1⟩⟩
  haveI : Nonempty (Fin c.M2) := ⟨⟨0, c.hM2⟩⟩
  -- Step 1: `s * (d_1 · b_n) = I(X^n; Y_1^n) + D(P_{Y_1^n} ‖ W_{1,0}^{⊗ n})`.
  have hac_pow : ∀ u : Fin n → X, AbsCont (dmcRow (W1.power n) u) (dmcRow (W1.power n) (fun _ => x0)) := by
    intro u y hy
    change (∏ i : Fin n, W1.trans x0 (y i)) = 0 at hy
    obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hy
    change (∏ i : Fin n, W1.trans (u i) (y i)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (hac (u i0) (y i0) hi0)
  have hmiX := miNats_eq_dot_sub_divFunc (W1.power n) (fun _ => x0) hac_pow c.inputDist
  rw [dot_dFunc_power_eq c W1 x0 hac hs] at hmiX
  have hiid : dmcRow (W1.power n) (fun _ => x0) = Bridge.iidDist (dmcRow W1 x0) n := by
    apply probDist_ext; intro y; rfl
  have hdiv_eq : divFunc (W1.power n) (fun _ => x0) c.inputDist =
      klNats (c.outputDist W1) (Bridge.iidDist (dmcRow W1 x0) n) := by
    rw [divFunc, hiid]; rfl
  rw [hdiv_eq] at hmiX
  -- Step 2: `F_1 = I(T; Y_1^n) + D(P_{Y_1^n} ‖ W_{1,0}^{⊗ n})`.
  have hF1 := condDivF_eq_mi_add_kl c W1 x0 hac
  -- Step 3: Data processing `I(M_1, T; Y_1^n) ≤ I(X^n; Y_1^n)`.
  let P_MTY : ProbDist ((Fin c.M1 × Fin c.M2 × Fin c.KS) × (Fin n → Y1)) :=
    (dmcComp c.enc (W1.power n)).joint c.msgKeyDist
  have hdpi : miNats P_MTY ≤ miNats ((W1.power n).joint c.inputDist) := by
    -- `(M_1, M_2, S) → X^n → Y_1^n`, so `I(M_1, M_2, S; Y_1^n) ≤ I(X^n; Y_1^n)` via swap + `mutualInfo_channel_right_le`!
    -- Specifically, `P_{X^n, (M_1, M_2, S)}` → channel `W_1^{⊗ n}` on first coordinate, or reverse kernel `P_{M_1,M_2,S | X^n}`!
    -- Even simpler: `I(M; Y) = E_M[D(P_{Y|M} ‖ P_Y)]` and `P_{Y|M} = ∑_x P_{X|M}(x) W(·|x)`, so by convexity of `D(· ‖ P_Y)`!
    have h1 := miNats_markov_eq_exp_divFunc_sub (W1.power n) (fun _ => x0) hac_pow c.msgKeyDist c.enc
    have h2 : (∑ a : Fin c.M1 × Fin c.M2 × Fin c.KS,
        c.msgKeyDist.pmf a * divFunc (W1.power n) (fun _ => x0) (dmcRow c.enc a)) ≤
        ∑ u : Fin n → X, c.inputDist.pmf u * dFunc (W1.power n) (fun _ => x0) u := by
      have hstep : ∀ a : Fin c.M1 × Fin c.M2 × Fin c.KS,
          divFunc (W1.power n) (fun _ => x0) (dmcRow c.enc a) ≤
            ∑ u : Fin n → X, c.enc.trans a u * dFunc (W1.power n) (fun _ => x0) u := by
        intro a
        have hm := miNats_eq_dot_sub_divFunc (W1.power n) (fun _ => x0) hac_pow (dmcRow c.enc a)
        have hnn := miNats_nonneg ((W1.power n).joint (dmcRow c.enc a))
        change _ = (∑ u : Fin n → X, c.enc.trans a u * dFunc (W1.power n) (fun _ => x0) u) -
          divFunc (W1.power n) (fun _ => x0) (dmcRow c.enc a) at hm
        linarith
      calc ∑ a : Fin c.M1 × Fin c.M2 × Fin c.KS,
            c.msgKeyDist.pmf a * divFunc (W1.power n) (fun _ => x0) (dmcRow c.enc a)
          ≤ ∑ a : Fin c.M1 × Fin c.M2 × Fin c.KS,
            c.msgKeyDist.pmf a * ∑ u : Fin n → X, c.enc.trans a u * dFunc (W1.power n) (fun _ => x0) u :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (c.msgKeyDist.nonneg a)
        _ = ∑ u : Fin n → X, c.inputDist.pmf u * dFunc (W1.power n) (fun _ => x0) u := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [StochBCCode.inputDist, outDist_pmf, Finset.sum_mul, mul_assoc]
    have hmiX_raw := miNats_eq_dot_sub_divFunc (W1.power n) (fun _ => x0) hac_pow c.inputDist
    have hout_eq : outDist c.enc c.msgKeyDist = c.inputDist := rfl
    rw [hout_eq] at h1
    linarith
  -- Step 4: Chain rule + Fano on `(M_1, (Y_1^n, M_2, S))`:
  -- `m_1 - (err1 * m_1 + log 2) ≤ I(M_1; Y_1^n, M_2, S) = I(M_1, M_2, S; Y_1^n) - I(M_2, S; Y_1^n)`.
  let P_M1Y : ProbDist (Fin c.M1 × ((Fin n → Y1) × Fin c.M2 × Fin c.KS)) :=
    P_MTY.map fun p => (p.1.1, (p.2, p.1.2.1, p.1.2.2))
  let dec1' : ((Fin n → Y1) × Fin c.M2 × Fin c.KS) → Fin c.M1 := fun q => c.dec1 (q.1, q.2.2)
  have hfano := Bridge.fano_inequality_card P_M1Y dec1'
  have hP_M1Y_pmf : ∀ (m1 : Fin c.M1) (y : Fin n → Y1) (m2 : Fin c.M2) (s : Fin c.KS),
      P_M1Y.pmf (m1, (y, m2, s)) = P_MTY.pmf ((m1, m2, s), y) := by
    intro m1 y m2 s
    classical
    simp only [P_M1Y, ProbDist.map]
    rw [Finset.sum_eq_single ((m1, m2, s), y)]
    · simp
    · rintro ⟨⟨m1', m2', s'⟩, y'⟩ _ hne
      have : ¬ (m1', (y', m2', s')) = (m1, (y, m2, s)) := fun h => hne (by
        rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; rfl)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have herr_eq : Bridge.estErrorProb P_M1Y dec1' = c.err1 W1 := by
    unfold Bridge.estErrorProb StochBCCode.err1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hP_M1Y_pmf, P_MTY, DMC.joint, dec1']
    rw [Finset.sum_comm]
    trans (∑ m2 : Fin c.M2, ∑ s : Fin c.KS, ∑ y : Fin n → Y1,
        if c.dec1 (y, s) ≠ m1 then
          c.msgKeyDist.pmf (m1, m2, s) * (dmcComp c.enc (W1.power n)).trans (m1, m2, s) y else 0)
    · refine Finset.sum_congr rfl fun m2 _ => ?_
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hpe0 : 0 ≤ c.err1 W1 := c.err1_nonneg W1
  have hpe1 : c.err1 W1 ≤ 1 := by
    rw [← herr_eq]
    unfold Bridge.estErrorProb
    refine (Finset.sum_le_sum fun xy _ => ?_).trans P_M1Y.sum_one.le
    split_ifs
    · exact le_rfl
    · exact P_M1Y.nonneg xy
  -- Exact chain rule: `I(M_1; Y_1^n, T) = I(M_1, T; Y_1^n) - I(T; Y_1^n)` since `M_1 ⊥ T`.
  set K : DMC (Fin c.M2 × Fin c.KS) (Fin n → X) :=
    { trans := fun t x => (c.condInputGivenT t).pmf x
      nonneg := fun t x => (c.condInputGivenT t).nonneg x
      sum_one := fun t => (c.condInputGivenT t).sum_one }
  let P_TY1 : ProbDist ((Fin c.M2 × Fin c.KS) × (Fin n → Y1)) := (dmcComp K (W1.power n)).joint c.tDist
  have hP_M1Y_fst : P_M1Y.fst = ProbDist.uniform := by
    apply probDist_ext; intro m1
    simp only [ProbDist.fst, Fintype.sum_prod_type, hP_M1Y_pmf, P_MTY, DMC.joint]
    rw [Finset.sum_comm]
    trans (∑ m2 : Fin c.M2, ∑ s : Fin c.KS, ∑ y : Fin n → Y1,
        c.msgKeyDist.pmf (m1, m2, s) * (dmcComp c.enc (W1.power n)).trans (m1, m2, s) y)
    · refine Finset.sum_congr rfl fun m2 _ => Finset.sum_comm
    · simp_rw [← Finset.mul_sum, (dmcComp c.enc (W1.power n)).sum_one, mul_one,
        StochBCCode.msgKeyDist, ProbDist.prod, ← Finset.mul_sum, c.keyDist.sum_one, mul_one,
        ProbDist.uniform.sum_one, mul_one]
  have hchain : miNats P_M1Y = miNats P_MTY - miNats P_TY1 := by
    unfold miNats mutualInfo
    rw [← mul_sub]
    congr 1
    let e1 : ((Fin c.M1 × Fin c.M2 × Fin c.KS) × (Fin n → Y1)) ≃
        (Fin c.M1 × ((Fin n → Y1) × Fin c.M2 × Fin c.KS)) :=
      { toFun := fun p => (p.1.1, (p.2, p.1.2.1, p.1.2.2))
        invFun := fun q => ((q.1, q.2.2.1, q.2.2.2), q.2.1)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
    have hH1 : shannonEntropy P_M1Y = shannonEntropy P_MTY :=
      Bridge.shannonEntropy_map_equiv e1 P_MTY
    let e2 : ((Fin c.M2 × Fin c.KS) × (Fin n → Y1)) ≃ ((Fin n → Y1) × Fin c.M2 × Fin c.KS) :=
      Equiv.prodComm _ _
    have hP_M1Y_snd : P_M1Y.snd = P_TY1.map e2 := by
      apply probDist_ext; rintro ⟨y, m2, s⟩
      classical
      simp only [ProbDist.snd, hP_M1Y_pmf, P_MTY, ProbDist.map, e2, Equiv.prodComm_apply]
      rw [Finset.sum_eq_single ((m2, s), y)]
      · simp only [Prod.swap_prod_mk, ↓reduceIte, P_TY1, DMC.joint, dmcComp_trans, K,
          StochBCCode.condInputGivenT, StochBCCode.tDist, StochBCCode.msgKeyDist, ProbDist.prod, ProbDist.uniform]
        have hM1 : (Fintype.card (Fin c.M1) : ℝ) = (c.M1 : ℝ) := by simp
        simp only [hM1]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m1 _ => by ring
      · rintro ⟨⟨m2', s'⟩, y'⟩ _ hne
        have : ¬ (y', (m2', s')) = (y, (m2, s)) := fun h => hne (by
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hH_snd : shannonEntropy P_M1Y.snd = shannonEntropy P_TY1 := by
      rw [hP_M1Y_snd]; exact Bridge.shannonEntropy_map_equiv e2 P_TY1
    have hP_MTY_fst : P_MTY.fst = c.msgKeyDist := by
      apply probDist_ext; intro a
      simp only [ProbDist.fst, P_MTY, DMC.joint, ← Finset.mul_sum, (dmcComp c.enc (W1.power n)).sum_one, mul_one]
    have hP_TY1_fst : P_TY1.fst = c.tDist := by
      apply probDist_ext; intro t
      simp only [ProbDist.fst, P_TY1, DMC.joint, ← Finset.mul_sum, (dmcComp K (W1.power n)).sum_one, mul_one]
    have hP_MTY_snd : P_MTY.snd = P_TY1.snd := by
      apply probDist_ext; intro y
      simp only [ProbDist.snd, P_MTY, P_TY1, DMC.joint, dmcComp_trans, K,
        StochBCCode.condInputGivenT, StochBCCode.tDist, StochBCCode.msgKeyDist, ProbDist.prod, ProbDist.uniform]
      have hM1 : (Fintype.card (Fin c.M1) : ℝ) = (c.M1 : ℝ) := by simp
      simp only [hM1]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ m2 : Fin c.M2, ∑ s : Fin c.KS, ∑ m1 : Fin c.M1, ∑ u : Fin n → X,
          1 / (c.M1 : ℝ) * (1 / (Fintype.card (Fin c.M2) : ℝ) * c.keyDist.pmf s) *
            (c.enc.trans (m1, m2, s) u * (W1.power n).trans u y))
      · refine Finset.sum_congr rfl fun m2 _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m1 _ => by ring
    have hH_msg : shannonEntropy c.msgKeyDist =
        shannonEntropy (ProbDist.uniform : ProbDist (Fin c.M1)) + shannonEntropy c.tDist := by
      unfold StochBCCode.msgKeyDist StochBCCode.tDist
      exact Bridge.shannonEntropy_prod (ProbDist.uniform : ProbDist (Fin c.M1))
        ((ProbDist.uniform : ProbDist (Fin c.M2)).prod c.keyDist)
    rw [hH1, hH_snd, hP_M1Y_fst, hP_MTY_fst, hP_TY1_fst, hP_MTY_snd, hH_msg]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_M1 : Real.log 2 * shannonEntropy P_M1Y.fst = Real.log (c.M1 : ℝ) := by
    rw [hP_M1Y_fst]
    have hM1_pos : (0 : ℝ) < (c.M1 : ℝ) := Nat.cast_pos.mpr c.hM1
    unfold shannonEntropy negPLogP log2 ProbDist.uniform
    simp only [Fintype.card_fin]
    have hpos : ¬ (1 : ℝ) / (c.M1 : ℝ) ≤ 0 := not_le.mpr (by positivity)
    simp only [hpos, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, Real.log_inv]
    field_simp [hlog2_pos.ne', hM1_pos.ne']
  have hfano_nats : Real.log 2 * condEntropy P_M1Y ≤
      Real.log 2 + c.err1 W1 * Real.log (c.M1 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hfano hlog2_pos.le
    rw [mul_add, herr_eq] at hmul
    have h1 := log2_mul_binaryEntropy_le hpe0 hpe1
    have h2 : Real.log 2 * (c.err1 W1 * log2 (Fintype.card (Fin c.M1) : ℝ)) =
        c.err1 W1 * Real.log (c.M1 : ℝ) := by
      unfold log2; simp only [Fintype.card_fin]; field_simp [hlog2_pos.ne']
    linarith
  have hmi_M1Y : miNats P_M1Y = Real.log 2 * shannonEntropy P_M1Y.fst - Real.log 2 * condEntropy P_M1Y := by
    unfold miNats mutualInfo condEntropy; ring
  linarith

/-- **Lemma 3, Part 3 (Deterministic encoder total-resolvability bound, eq. (13)):**
    For any deterministic code `c`,
    `s * (d_Z · b_n) ≤ log M_1 + log M_2 + H(S_n) + D(P_{Z^n} ‖ Q_0^{⊗ n})`. -/
theorem lemma3_det_total_bound {n : ℕ} (c : DetBCCode X Y1 Y2 n) (WZ : DMC X Z) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0)) {s : ℝ} (hs : 0 < s) :
    s * (∑ x : Active X x0, c.toStoch.empActiveVec x0 s x * dFunc WZ x0 x.1) ≤
      Real.log (c.M1 : ℝ) + Real.log (c.M2 : ℝ) + entNats c.keyDist +
        klNats (c.toStoch.outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) n) := by
  haveI : Nonempty (Fin c.M1) := ⟨⟨0, c.hM1⟩⟩
  haveI : Nonempty (Fin c.M2) := ⟨⟨0, c.hM2⟩⟩
  have hac_pow : ∀ u : Fin n → X, AbsCont (dmcRow (WZ.power n) u) (dmcRow (WZ.power n) (fun _ => x0)) := by
    intro u y hy
    change (∏ i : Fin n, WZ.trans x0 (y i)) = 0 at hy
    obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hy
    change (∏ i : Fin n, WZ.trans (u i) (y i)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (hac (u i0) (y i0) hi0)
  have hmiX := miNats_eq_dot_sub_divFunc (WZ.power n) (fun _ => x0) hac_pow c.toStoch.inputDist
  rw [dot_dFunc_power_eq c.toStoch WZ x0 hac hs] at hmiX
  have hiid : dmcRow (WZ.power n) (fun _ => x0) = Bridge.iidDist (dmcRow WZ x0) n := by
    apply probDist_ext; intro y; rfl
  have hdiv_eq : divFunc (WZ.power n) (fun _ => x0) c.toStoch.inputDist =
      klNats (c.toStoch.outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) n) := by
    rw [divFunc, hiid]; rfl
  rw [hdiv_eq] at hmiX
  -- `I(X^n; Z^n) ≤ H(X^n)`
  have hmi_le_H : miNats ((WZ.power n).joint c.toStoch.inputDist) ≤ entNats c.toStoch.inputDist := by
    unfold miNats entNats mutualInfo
    have hfst : ((WZ.power n).joint c.toStoch.inputDist).fst = c.toStoch.inputDist := by
      apply probDist_ext; intro u
      simp only [ProbDist.fst, DMC.joint, ← Finset.mul_sum, (WZ.power n).sum_one, mul_one]
    have hcond := Bridge.condEntropy_nonneg ((WZ.power n).joint c.toStoch.inputDist)
    unfold condEntropy at hcond
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
    rw [hfst]; linarith
  -- `X^n = c.encFun (M_1, M_2, S_n)`, so `H(X^n) ≤ H(M_1, M_2, S_n) = log M_1 + log M_2 + H(S_n)`.
  have hin_map : c.toStoch.inputDist = c.toStoch.msgKeyDist.map c.encFun := by
    apply probDist_ext; intro u
    simp only [StochBCCode.inputDist, outDist, ProbDist.snd, DMC.joint, DetBCCode.toStoch, detEncKernel, ProbDist.map]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : c.encFun a = u
    · subst h; simp
    · have h' : u ≠ c.encFun a := Ne.symm h; simp [h, h']
  have hH_le : entNats c.toStoch.inputDist ≤ entNats c.toStoch.msgKeyDist := by
    rw [hin_map]
    unfold entNats
    exact mul_le_mul_of_nonneg_left (Bridge.shannonEntropy_map_le c.encFun _) (Real.log_nonneg (by norm_num))
  have hH_msg : entNats c.toStoch.msgKeyDist = Real.log (c.M1 : ℝ) + Real.log (c.M2 : ℝ) + entNats c.keyDist := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hunif : ∀ (M : ℕ) (hM : 0 < M),
        @shannonEntropy (Fin M) _ (@ProbDist.uniform (Fin M) _ ⟨⟨0, hM⟩⟩) * Real.log 2 = Real.log (M : ℝ) := by
      intro M hM
      have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      unfold shannonEntropy negPLogP log2 ProbDist.uniform
      simp only [Fintype.card_fin]
      have hpos : ¬ (1 : ℝ) / (M : ℝ) ≤ 0 := not_le.mpr (by positivity)
      simp only [hpos, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [one_div, Real.log_inv]
      field_simp [hlog2, hMp.ne']
    unfold entNats StochBCCode.msgKeyDist
    rw [Bridge.shannonEntropy_prod, Bridge.shannonEntropy_prod, mul_add, mul_add]
    have h1 := hunif c.M1 c.hM1
    have h2 := hunif c.M2 c.hM2
    change Real.log 2 * @shannonEntropy (Fin c.M1) _ (@ProbDist.uniform (Fin c.M1) _ ⟨⟨0, c.hM1⟩⟩) +
      (Real.log 2 * @shannonEntropy (Fin c.M2) _ (@ProbDist.uniform (Fin c.M2) _ ⟨⟨0, c.hM2⟩⟩) +
        Real.log 2 * shannonEntropy c.keyDist) = _
    linarith
  linarith

end FanoAndConditionalDivergence

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
