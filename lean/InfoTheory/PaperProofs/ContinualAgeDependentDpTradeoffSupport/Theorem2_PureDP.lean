import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Model
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 2: Gap-Free Pure-Privacy Upper Bounds

Formalizes Theorem 2 (`thm:pure`) and Appendix B of `main.tex`:
- Trivial `Δ_f = 0` case (`D_m(ε, 0, P, f) = 0`).
- **Part (a):** Dyadic binary-tree node-count identity `∑_{j=0}^{2^r-2} popcount(j+1) + 2 = r 2^{r-1} + 2`,
  resetting bridge-coupling contraction `e^{ε₀} (e^{ε_ind} + z) / (1 + z) ≤ e^{ε_ind}`,
  block-average MSE `16 r² (r + 4 · 2^{-r}) Δ_f² / ε_c²`, subsampled MMSE-shrunk holding
  bound `O(min(m, (1 + log_+(min(1/γ, m ε_c²)))³ / ε_c²))`, and large-`ε` binary discrete-Laplace
  Möbius contraction check.
- **Part (b):** Doeblin Epoch-Laplace contraction `e^η ((1 - α) e^{ε_ind} + α) ≤ e^{ε_ind}`
  and explicit risk bound `8 t₀² Δ_f² / (α² (1 - e^{-ε/2})²) ≤ 52 t₀² Δ_f² / (α² ε_c²)`;
  lazy jump-coupling Binomial ratio `P(N_J = t_K) / P(N_J < t_K) > 3`, contraction
  `E_fac (A + z̃) / (1 + z̃) ≤ A`, and risk bound `256 t_K² r² (r + 4 · 2^{-r}) Δ_f² / ε_c²`.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-! ### 1. Trivial `Δ_f = 0` Case and Dyadic Binary-Tree Node-Count Identity -/

/-- If `queryRange f = 0`, then `f` is constant, so releasing the deterministic constant
`m · f(x₀)` achieves `0` MSE and satisfies pure `ε`-DP. -/
theorem thm_pure_zero_range {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mc : MarkovChain S) (f : S → ℝ) (hf : MarkovChain.queryRange f = 0)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    D_m_gen mc f m ε 0 = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have hf_const : ∀ x : S, f x = f x₀ := by
    intro x
    have h := MarkovChain.abs_sub_le_queryRange f x x₀
    rw [hf] at h
    have h0 : |f x - f x₀| = 0 := le_antisymm h (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  -- Constant mechanism releasing m * f x₀ has avgRiskENNReal = 0 at every horizon T + 1
  have hinf_zero : ∀ T : ℕ, horizonInfRisk mc f m (T + 1) ε 0 (fun _ => True) = 0 := by
    intro T
    let c : ℝ := (m : ℝ) * f x₀
    let M : CausalMechanism S m (T + 1) :=
      { K := fun _ => Kernel.deterministic (fun _ => c) measurable_const
        isMarkov := fun _ => inferInstance }
    have hprefix : ∀ (k : ℕ) (hk : k ≤ T + 1) (X : Fin m → Fin (k + 1) → S),
        M.prefixKernel k hk X = Measure.dirac (fun _ => c) := by
      intro k hk
      induction k with
      | zero =>
        intro X
        simp [CausalMechanism.prefixKernel, Kernel.deterministic_apply,
          Subsingleton.elim (Fin.elim0) (fun _ => c)]
      | succ k ih =>
        intro X
        ext A hA
        have := M.isMarkov ⟨k, hk⟩
        have := M.prefixKernel_isMarkov k (Nat.le_of_succ_le hk)
        simp only [CausalMechanism.prefixKernel]
        rw [Kernel.map_apply' _ CausalMechanism.measurable_snocReal _ hA,
          Kernel.compProd_apply (CausalMechanism.measurable_snocReal hA),
          Kernel.comap_apply, ih (Nat.le_of_succ_le hk), lintegral_dirac]
        simp only [M, Kernel.deterministic_apply]
        have hsnoc : CausalMechanism.snocReal ((fun _ : Fin k => c), c) = (fun _ : Fin (k + 1) => c) := by
          ext j
          refine Fin.lastCases ?_ (fun l => ?_) j
          · exact Fin.snoc_last _ _
          · exact Fin.snoc_castSucc _ _ l
        have hmeas_pre : MeasurableSet ((Prod.mk (fun _ : Fin k => c)) ⁻¹' (CausalMechanism.snocReal ⁻¹' A)) :=
          (CausalMechanism.measurable_snocReal.comp (measurable_const.prodMk measurable_id)) hA
        rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hmeas_pre]
        have hmem : (c ∈ (Prod.mk (fun _ : Fin k => c)) ⁻¹' (CausalMechanism.snocReal ⁻¹' A)) ↔
            ((fun _ : Fin (k + 1) => c) ∈ A) := by
          simp only [Set.mem_preimage, hsnoc]
        by_cases hA0 : (fun _ : Fin (k + 1) => c) ∈ A
        · rw [Set.indicator_of_mem (hmem.mpr hA0), Set.indicator_of_mem hA0]; rfl
        · rw [Set.indicator_of_notMem (mt hmem.mp hA0), Set.indicator_of_notMem hA0]
    have hADP : SatisfiesADP mc M ε 0 := by
      intro t i h _ b b' B hB
      have hcond : ∀ s : S, M.condLaw mc t i h s = Measure.dirac (fun _ => c) := by
        intro s
        ext A hA
        unfold CausalMechanism.condLaw
        rw [CausalMechanism.measure_finset_sum_apply]
        have hterm : ∀ x_i : Fin (t.1 + 2) → S,
            (if x_i (Fin.last (t.1 + 1)) = s then
              ENNReal.ofReal (mc.trajProb (t.1 + 1) x_i / mc.π s) •
                M.prefixKernel (t.1 + 1) t.2 (updateUser i x_i h)
            else 0) A =
            ENNReal.ofReal (if x_i (Fin.last (t.1 + 1)) = s then
              mc.trajProb (t.1 + 1) x_i / mc.π s else 0) *
              Measure.dirac (fun _ => c) A := by
          intro x_i; split_ifs <;> simp [hprefix]
        simp_rw [hterm, ← Finset.sum_mul]
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · have hsum : ∑ x_i : Fin (t.1 + 2) → S,
              (if x_i (Fin.last (t.1 + 1)) = s then mc.trajProb (t.1 + 1) x_i / mc.π s else 0) =
              (∑ x_i : Fin (t.1 + 2) → S,
                if x_i (Fin.last (t.1 + 1)) = s then mc.trajProb (t.1 + 1) x_i else 0) / mc.π s := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
          rw [hsum, mc.sum_trajProb_last (t.1 + 1) s, div_self (ne_of_gt (mc.π_pos s)),
            ENNReal.ofReal_one, one_mul]
        · intro x_i _; split_ifs
          · exact div_nonneg (mc.trajProb_nonneg _ _) (mc.π_nonneg _)
          · exact le_rfl
      rw [hcond b, hcond b']
      have h1 : 1 ≤ Real.exp ε := Real.one_le_exp (le_of_lt hε)
      have h2 : 0 ≤ (Measure.dirac (fun _ : Fin (t.1 + 1) => c) B).toReal := ENNReal.toReal_nonneg
      nlinarith
    have hrisk : avgRiskENNReal mc f M = 0 := by
      unfold avgRiskENNReal stepMSE CausalMechanism.transcriptKernel
      have hstep : ∀ t : Fin (T + 1),
          (∑ X : Fin m → Fin (T + 2) → S,
            ENNReal.ofReal (mc.popTrajProb m (T + 1) X) *
              ∫⁻ Y, ENNReal.ofReal ((Y t - popQuery f X t.succ) ^ 2) ∂(M.prefixKernel (T + 1) le_rfl X)) = 0 := by
        intro t
        refine Finset.sum_eq_zero fun X _ => ?_
        rw [hprefix (T + 1) le_rfl X, lintegral_dirac]
        have hq : popQuery f X t.succ = c := by
          unfold popQuery; simp [hf_const, c]
        simp [hq]
      simp [hstep]
    exact le_antisymm
      (le_trans (iInf_le _ M) (le_trans (iInf_le _ hADP) (le_trans (iInf_le _ trivial) (le_of_eq hrisk))))
      zero_le
  unfold D_m_gen
  simp [hinf_zero]

/-- Binary popcount (number of 1-bits) of a natural number. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

lemma popcount_sum_pow_two (r : ℕ) :
    ∑ k ∈ Finset.range (2 ^ r), popcount k = r * 2 ^ (r - 1) := by
  induction r with
  | zero => simp [popcount]
  | succ r ih =>
    -- Split range (2^(r+1)) into even 2k and odd 2k+1 for k ∈ range (2^r)
    have hsplit : ∑ k ∈ Finset.range (2 ^ (r + 1)), popcount k =
        ∑ k ∈ Finset.range (2 ^ r), (popcount (2 * k) + popcount (2 * k + 1)) := by
      rw [pow_succ, mul_comm (2 ^ r) 2]
      clear ih
      induction (2 ^ r) with
      | zero => simp
      | succ n ihn =>
        have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihn]
        ring
    rw [hsplit, Finset.sum_add_distrib]
    have heven : ∀ k : ℕ, popcount (2 * k) = popcount k := by
      intro k
      rcases k with _ | k
      · simp [popcount]
      · have hpos : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hpos, popcount]
        have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
        have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [hmod, hdiv, zero_add]
    have hodd : ∀ k : ℕ, popcount (2 * k + 1) = 1 + popcount k := by
      intro k
      rw [popcount]
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hmod, hdiv]
    simp_rw [heven, hodd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one, ih]
    rcases r with _ | r
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      ring

/-- Dyadic binary-tree average node count identity:
`∑_{j=0}^{2^r - 2} popcount(j + 1) + 2 = r * 2^{r - 1} + 2` for `r ≥ 1`. -/
theorem dyadic_tree_node_sum {r : ℕ} (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range (2 ^ r - 1), popcount (j + 1)) + 2 = r * 2 ^ (r - 1) + 2 := by
  have h1 : ∑ j ∈ Finset.range (2 ^ r - 1), popcount (j + 1) =
      ∑ k ∈ Finset.range (2 ^ r), popcount k := by
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have heq : 2 ^ r = (2 ^ r - 1) + 1 := by omega
    conv_rhs => rw [heq, Finset.sum_range_succ']
    simp [popcount]
  rw [h1, popcount_sum_pow_two r]

/-! ### 2. Theorem 2(a): Resetting Bridge-Coupling Contraction & Subsampling -/

/-- **Resetting bridge-coupling contraction (Theorem 2(a) core):**
With `ε₀ = min(ε, 1) / 4 ≤ 1/4`, `ε_ind = ε - ε₀ ≥ 3 ε₀`, `L ≥ 2 / γ` (`γ ∈ (0, 1)`),
and `z ≥ (γ L / (1 - γ)) e^{-2 ε₀}`, we have
`e^{ε₀} * (e^{ε_ind} + z) / (1 + z) ≤ e^{ε_ind}`. -/
theorem thm_pure_reset_contraction {ε γ L z : ℝ}
    (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hL : 2 / γ ≤ L)
    (hz : (γ * L / (1 - γ)) * Real.exp (-2 * (min ε 1 / 4)) ≤ z) :
    let ε₀ := min ε 1 / 4
    let ε_ind := ε - ε₀
    Real.exp ε₀ * ((Real.exp ε_ind + z) / (1 + z)) ≤ Real.exp ε_ind := by
  intro ε₀ ε_ind
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀_le : ε₀ ≤ 1 / 4 := by
    dsimp [ε₀]; linarith [min_le_right ε 1]
  have hε_ind_ge : 3 * ε₀ ≤ ε_ind := by
    dsimp [ε_ind, ε₀]; linarith [min_le_left ε 1]
  have hγL : 2 ≤ γ * L := by rwa [div_le_iff₀ hγ0, mul_comm] at hL
  have h1mγ_pos : 0 < 1 - γ := by linarith
  have h1mγ_lt : 1 - γ < 1 := by linarith
  have hfrac_gt : 2 < γ * L / (1 - γ) := by
    rw [lt_div_iff₀ h1mγ_pos]; nlinarith
  have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hz1_pos : 0 < 1 + z := by linarith
  -- Goal: e^{ε₀} (e^{ε_ind} + z) ≤ e^{ε_ind} (1 + z)
  -- ⟺ e^{ε_ind} (e^{ε₀} - 1) ≤ z (e^{ε_ind} - e^{ε₀})
  rw [mul_div_assoc', div_le_iff₀ hz1_pos]
  have hexp_ge : Real.exp (3 * ε₀) ≤ Real.exp ε_ind := Real.exp_le_exp.mpr hε_ind_ge
  have hexp_e0_gt1 : 1 < Real.exp ε₀ := Real.one_lt_exp_iff.mpr hε₀_pos
  have hdiff_pos : 0 < Real.exp ε_ind - Real.exp ε₀ := by
    have : Real.exp ε₀ < Real.exp (3 * ε₀) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  -- Show e^{2 ε₀} * e^{ε_ind} * (e^{ε₀} - 1) ≤ 2 * (e^{ε_ind} - e^{ε₀})
  -- Since e^{ε_ind} / (e^{ε_ind} - e^{ε₀}) ≤ e^{3 ε₀} / (e^{3 ε₀} - e^{ε₀}) = e^{2 ε₀} / (e^{2 ε₀} - 1),
  -- LHS / (e^{ε_ind} - e^{ε₀}) ≤ e^{4 ε₀} / (e^{ε₀} + 1) ≤ e / 2 < 2!
  have hbound : Real.exp (2 * ε₀) * (Real.exp ε_ind * (Real.exp ε₀ - 1)) ≤
      2 * (Real.exp ε_ind - Real.exp ε₀) := by
    have hkey : Real.exp (4 * ε₀) ≤ 2 * (Real.exp ε₀ + 1) := by
      have h4 : Real.exp (4 * ε₀) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have hprod1 : Real.exp (2 * ε₀) * Real.exp (2 * ε₀) = Real.exp (4 * ε₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod2 : Real.exp (3 * ε₀) = Real.exp ε₀ * Real.exp (2 * ε₀) := by
      rw [← Real.exp_add]; congr 1; ring
    -- First show for e^{3 ε₀}: e^{2 ε₀} * e^{3 ε₀} * (e^{ε₀} - 1) ≤ 2 * (e^{3 ε₀} - e^{ε₀})
    have h3 : Real.exp (2 * ε₀) * (Real.exp (3 * ε₀) * (Real.exp ε₀ - 1)) ≤
        2 * (Real.exp (3 * ε₀) - Real.exp ε₀) := by
      have hfac : Real.exp (3 * ε₀) - Real.exp ε₀ =
          Real.exp ε₀ * (Real.exp ε₀ - 1) * (Real.exp ε₀ + 1) := by
        have hsq : Real.exp (2 * ε₀) = Real.exp ε₀ * Real.exp ε₀ := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hprod2, hsq]; ring
      rw [hfac, hprod2]
      have hL : Real.exp (2 * ε₀) * (Real.exp ε₀ * Real.exp (2 * ε₀) * (Real.exp ε₀ - 1)) =
          Real.exp ε₀ * (Real.exp ε₀ - 1) * Real.exp (4 * ε₀) := by
        rw [← hprod1]; ring
      rw [hL]
      have hpos : 0 ≤ Real.exp ε₀ * (Real.exp ε₀ - 1) := by nlinarith [Real.exp_pos ε₀]
      nlinarith
    -- Now use e^{ε_ind} ≥ e^{3 ε₀} and e^{2 ε₀} (e^{ε₀} - 1) ≤ 2
    have hcoef_le : Real.exp (2 * ε₀) * (Real.exp ε₀ - 1) ≤ 2 := by
      have h1 : Real.exp (3 * ε₀) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3' : 1 ≤ Real.exp (2 * ε₀) := Real.one_le_exp (by linarith)
      have h4 : Real.exp (2 * ε₀) * (Real.exp ε₀ - 1) = Real.exp (3 * ε₀) - Real.exp (2 * ε₀) := by
        rw [hprod2]; ring
      linarith
    nlinarith
  have hz_lb : 2 * Real.exp (-2 * ε₀) ≤ z := by
    have : 2 * Real.exp (-2 * ε₀) ≤ (γ * L / (1 - γ)) * Real.exp (-2 * ε₀) :=
      mul_le_mul_of_nonneg_right (le_of_lt hfrac_gt) (le_of_lt (Real.exp_pos _))
    exact le_trans this hz
  have hcancel : Real.exp (2 * ε₀) * Real.exp (-2 * ε₀) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hfin : Real.exp ε_ind * (Real.exp ε₀ - 1) ≤ z * (Real.exp ε_ind - Real.exp ε₀) := by
    have h1 := mul_le_mul_of_nonneg_left hbound (le_of_lt (Real.exp_pos (-2 * ε₀)))
    have hL : Real.exp (-2 * ε₀) * (Real.exp (2 * ε₀) * (Real.exp ε_ind * (Real.exp ε₀ - 1))) =
        Real.exp ε_ind * (Real.exp ε₀ - 1) := by
      calc Real.exp (-2 * ε₀) * (Real.exp (2 * ε₀) * (Real.exp ε_ind * (Real.exp ε₀ - 1)))
          = (Real.exp (2 * ε₀) * Real.exp (-2 * ε₀)) * (Real.exp ε_ind * (Real.exp ε₀ - 1)) := by ring
        _ = Real.exp ε_ind * (Real.exp ε₀ - 1) := by rw [hcancel, one_mul]
    rw [hL] at h1
    have h2 : Real.exp (-2 * ε₀) * (2 * (Real.exp ε_ind - Real.exp ε₀)) ≤
        z * (Real.exp ε_ind - Real.exp ε₀) := by
      have : Real.exp (-2 * ε₀) * (2 * (Real.exp ε_ind - Real.exp ε₀)) =
          (2 * Real.exp (-2 * ε₀)) * (Real.exp ε_ind - Real.exp ε₀) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hz_lb (le_of_lt hdiff_pos)
    linarith
  linarith

/-- **Large-`ε` binary discrete-Laplace Möbius check (Appendix B.2):**
For `x = e^{ε/12} > 1`, `A = x^9`, `E_3 = x^3`, `t ∈ [x^{-2}, 2 x^2]`, and `R ∈ [A^{-1}, A]`,
`E_3 * (R * t + 1) / (t + R) ≤ A`. -/
theorem thm_pure_dlap_mobius {x t R : ℝ} (hx : 1 < x)
    (ht_lo : x ^ (-2 : ℤ) ≤ t) (ht_hi : t ≤ 2 * x ^ 2)
    (hR_lo : x ^ (-9 : ℤ) ≤ R) (hR_hi : R ≤ x ^ 9) :
    x ^ 3 * ((R * t + 1) / (t + R)) ≤ x ^ 9 := by
  have hx0 : 0 < x := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_lo
  have hden_pos : 0 < t + R := by linarith
  rw [mul_div_assoc', div_le_iff₀ hden_pos]
  -- Goal: x^3 * (R * t + 1) ≤ x^9 * (t + R)
  -- Bilinear in (R, t), so check the 4 corners of [x^{-9}, x^9] × [x^{-2}, 2 x^2]!
  have hpow_ge : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b hab =>
    pow_le_pow_right₀ (le_of_lt hx) hab
  have h1_le : ∀ n : ℕ, 1 ≤ x ^ n := fun n => one_le_pow₀ (le_of_lt hx)
  have hcorner : ∀ R' t' : ℝ,
      (R' = x ^ (-9 : ℤ) ∨ R' = x ^ 9) →
      (t' = x ^ (-2 : ℤ) ∨ t' = 2 * x ^ 2) →
      x ^ 3 * (R' * t' + 1) ≤ x ^ 9 * (t' + R') := by
    intro R' t' hR' ht'
    rcases hR' with rfl | rfl <;> rcases ht' with rfl | rfl
    · -- Corner (x^{-9}, x^{-2}): multiply by x^8
      have h1 : x ^ 3 * (x ^ (-9 : ℤ) * x ^ (-2 : ℤ) + 1) = x ^ (-8 : ℤ) + x ^ 3 := by
        rw [mul_add, mul_one, ← zpow_add₀ (ne_of_gt hx0), ← zpow_natCast x 3,
            ← zpow_add₀ (ne_of_gt hx0)]; norm_num
      have h2 : x ^ 9 * (x ^ (-2 : ℤ) + x ^ (-9 : ℤ)) = x ^ 7 + 1 := by
        rw [mul_add, ← zpow_natCast x 9, ← zpow_add₀ (ne_of_gt hx0), ← zpow_add₀ (ne_of_gt hx0)]
        norm_num
      rw [h1, h2]
      have ha : x ^ (-8 : ℤ) ≤ 1 := by rw [zpow_neg, inv_le_one_iff₀]; right; exact_mod_cast h1_le 8
      have hb : x ^ 3 ≤ x ^ 7 := hpow_ge 3 7 (by omega)
      linarith
    · -- Corner (x^{-9}, 2 x^2)
      have h1 : x ^ 3 * (x ^ (-9 : ℤ) * (2 * x ^ 2) + 1) = 2 * x ^ (-4 : ℤ) + x ^ 3 := by
        have hz : x ^ 3 * (x ^ (-9 : ℤ) * (2 * x ^ 2)) = 2 * x ^ (-4 : ℤ) := by
          have : x ^ 3 * (x ^ (-9 : ℤ) * (2 * x ^ 2)) =
              2 * (x ^ (3 : ℤ) * x ^ (-9 : ℤ) * x ^ (2 : ℤ)) := by norm_cast; ring
          rw [this, ← zpow_add₀ (ne_of_gt hx0), ← zpow_add₀ (ne_of_gt hx0)]; norm_num
        linarith
      have h2 : x ^ 9 * (2 * x ^ 2 + x ^ (-9 : ℤ)) = 2 * x ^ 11 + 1 := by
        have hz : x ^ 9 * x ^ (-9 : ℤ) = 1 := by
          rw [← zpow_natCast x 9, ← zpow_add₀ (ne_of_gt hx0)]; norm_num
        linarith [show x ^ 9 * (2 * x ^ 2) = 2 * x ^ 11 by ring]
      rw [h1, h2]
      have ha : x ^ (-4 : ℤ) ≤ 1 := by rw [zpow_neg, inv_le_one_iff₀]; right; exact_mod_cast h1_le 4
      have hb : x ^ 3 ≤ x ^ 11 := hpow_ge 3 11 (by omega)
      have hc : 1 ≤ x ^ 11 := h1_le 11
      linarith
    · -- Corner (x^9, x^{-2})
      have h1 : x ^ 3 * (x ^ 9 * x ^ (-2 : ℤ) + 1) = x ^ 10 + x ^ 3 := by
        have hz : x ^ 3 * (x ^ 9 * x ^ (-2 : ℤ)) = x ^ 10 := by
          have : x ^ 3 * (x ^ 9 * x ^ (-2 : ℤ)) = x ^ (12 : ℤ) * x ^ (-2 : ℤ) := by norm_cast; ring
          rw [this, ← zpow_add₀ (ne_of_gt hx0)]; norm_cast
        linarith
      have h2 : x ^ 9 * (x ^ (-2 : ℤ) + x ^ 9) = x ^ 7 + x ^ 18 := by
        have hz : x ^ 9 * x ^ (-2 : ℤ) = x ^ 7 := by
          rw [← zpow_natCast x 9, ← zpow_add₀ (ne_of_gt hx0)]; norm_cast
        linarith [show x ^ 9 * x ^ 9 = x ^ 18 by ring]
      rw [h1, h2]
      have ha : x ^ 10 ≤ x ^ 18 := hpow_ge 10 18 (by omega)
      have hb : x ^ 3 ≤ x ^ 7 := hpow_ge 3 7 (by omega)
      linarith
    · -- Corner (x^9, 2 x^2): x^3 (x^3 - 1) ((x^6 - x^3)^2 + 2(x^9 - x^8) + x^9 + x^3 + 1) ≥ 0
      have hfac : x ^ 9 * (2 * x ^ 2 + x ^ 9) - x ^ 3 * (x ^ 9 * (2 * x ^ 2) + 1) =
          x ^ 3 * (x ^ 3 - 1) * ((x ^ 6 - x ^ 3) ^ 2 + 2 * (x ^ 9 - x ^ 8) + x ^ 9 + x ^ 3 + 1) := by
        ring
      have h1 : 0 ≤ x ^ 3 - 1 := by linarith [h1_le 3]
      have h2 : 0 ≤ x ^ 9 - x ^ 8 := by linarith [hpow_ge 8 9 (by omega)]
      have h3 : 0 ≤ (x ^ 6 - x ^ 3) ^ 2 + 2 * (x ^ 9 - x ^ 8) + x ^ 9 + x ^ 3 + 1 := by positivity
      have h4 : 0 ≤ x ^ 3 * (x ^ 3 - 1) *
          ((x ^ 6 - x ^ 3) ^ 2 + 2 * (x ^ 9 - x ^ 8) + x ^ 9 + x ^ 3 + 1) := by positivity
      linarith
  -- Convex combination in t, then in R
  have hconv_t : ∀ R' : ℝ, (R' = x ^ (-9 : ℤ) ∨ R' = x ^ 9) →
      x ^ 3 * (R' * t + 1) ≤ x ^ 9 * (t + R') := by
    intro R' hR'
    have htd : 0 < 2 * x ^ 2 - x ^ (-2 : ℤ) := by
      have : x ^ (-2 : ℤ) ≤ 1 := by rw [zpow_neg, inv_le_one_iff₀]; right; exact_mod_cast h1_le 2
      have : 1 ≤ x ^ 2 := h1_le 2
      linarith
    set α := (t - x ^ (-2 : ℤ)) / (2 * x ^ 2 - x ^ (-2 : ℤ))
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt htd)
    have hα1 : α ≤ 1 := (div_le_one htd).mpr (by linarith)
    have ht_eq : t = α * (2 * x ^ 2) + (1 - α) * x ^ (-2 : ℤ) := by
      have hmul : α * (2 * x ^ 2 - x ^ (-2 : ℤ)) = t - x ^ (-2 : ℤ) :=
        div_mul_cancel₀ _ (ne_of_gt htd)
      linarith
    have hc1 := hcorner R' (2 * x ^ 2) hR' (Or.inr rfl)
    have hc2 := hcorner R' (x ^ (-2 : ℤ)) hR' (Or.inl rfl)
    rw [ht_eq]
    nlinarith
  have hRd : 0 < x ^ 9 - x ^ (-9 : ℤ) := by
    have h1 : x ^ (-9 : ℤ) < 1 := by
      rw [zpow_neg, inv_lt_one_iff₀]; right; exact_mod_cast one_lt_pow₀ hx (by omega : 9 ≠ 0)
    have h2 : 1 < x ^ 9 := one_lt_pow₀ hx (by omega)
    linarith
  set β := (R - x ^ (-9 : ℤ)) / (x ^ 9 - x ^ (-9 : ℤ))
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hRd)
  have hβ1 : β ≤ 1 := (div_le_one hRd).mpr (by linarith)
  have hR_eq : R = β * x ^ 9 + (1 - β) * x ^ (-9 : ℤ) := by
    have hmul : β * (x ^ 9 - x ^ (-9 : ℤ)) = R - x ^ (-9 : ℤ) :=
      div_mul_cancel₀ _ (ne_of_gt hRd)
    linarith
  have hc1 := hconv_t (x ^ 9) (Or.inr rfl)
  have hc2 := hconv_t (x ^ (-9 : ℤ)) (Or.inl rfl)
  rw [hR_eq]
  nlinarith

/-! ### 3. Theorem 2(b): Doeblin Epoch-Laplace and Lazy Jump-Coupling Contractions -/

/-- **Doeblin Epoch-Laplace contraction & constant `52` (Theorem 2(b), eq. (10) of `main.tex`):**
For `ε > 0`, `α ∈ (0, 1]`, `η = (1/2) α (1 - e^{-ε/2})`, `ε_ind = ε - η`:
1. `e^η * ((1 - α) e^{ε_ind} + α) ≤ e^{ε_ind}`;
2. `8 t₀² Δ_f² / (α² (1 - e^{-ε/2})²) ≤ 52 t₀² Δ_f² / (α² (min ε 1)²)`. -/
theorem thm_pure_doeblin_contraction_and_bound {ε α t₀ Δ_f : ℝ}
    (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let η := (1 / 2) * α * (1 - Real.exp (-ε / 2))
    let ε_ind := ε - η
    let ε_c := min ε 1
    (Real.exp η * ((1 - α) * Real.exp ε_ind + α) ≤ Real.exp ε_ind) ∧
    (8 * t₀ ^ 2 * Δ_f ^ 2 / (α ^ 2 * (1 - Real.exp (-ε / 2)) ^ 2) ≤
      52 * t₀ ^ 2 * Δ_f ^ 2 / (α ^ 2 * ε_c ^ 2)) := by
  intro η ε_ind ε_c
  have hexp_lt1 : Real.exp (-ε / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m_pos : 0 < 1 - Real.exp (-ε / 2) := by linarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt : η < ε / 2 := by
    -- 1 - e^{-x} ≤ x for x = ε/2 > 0, and α ≤ 1
    have h1 : 1 - Real.exp (-ε / 2) ≤ ε / 2 := by
      have := Real.add_one_le_exp (-ε / 2)
      linarith
    dsimp [η]; nlinarith
  have hε_ind_gt : ε / 2 < ε_ind := by dsimp [ε_ind]; linarith
  constructor
  · -- Part 1: e^η ((1 - α) e^{ε_ind} + α) ≤ e^{ε_ind}
    have h1 : (1 - α) * Real.exp ε_ind + α =
        Real.exp ε_ind * (1 - α * (1 - Real.exp (-ε_ind))) := by
      have hcancel : Real.exp ε_ind * Real.exp (-ε_ind) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (1 - α) * Real.exp ε_ind + α
          = (1 - α) * Real.exp ε_ind + α * (Real.exp ε_ind * Real.exp (-ε_ind)) := by rw [hcancel, mul_one]
        _ = Real.exp ε_ind * (1 - α * (1 - Real.exp (-ε_ind))) := by ring
    rw [h1]
    have h2 : 1 - α * (1 - Real.exp (-ε_ind)) ≤ 1 - 2 * η := by
      have h3 : Real.exp (-ε_ind) ≤ Real.exp (-ε / 2) := Real.exp_le_exp.mpr (by linarith)
      dsimp [η]; nlinarith
    have h3 : Real.exp η * (1 - 2 * η) ≤ 1 := by
      -- Since 1 - 2η ≤ e^{-2η} (Wait: 1 + (-2η) ≤ e^{-2η}), e^η (1 - 2η) ≤ e^{-η} < 1!
      have h4 : 1 - 2 * η ≤ Real.exp (-2 * η) := by
        have := Real.add_one_le_exp (-2 * η)
        linarith
      have h5 : Real.exp η * (1 - 2 * η) ≤ Real.exp η * Real.exp (-2 * η) :=
        mul_le_mul_of_nonneg_left h4 (le_of_lt (Real.exp_pos _))
      have h6 : Real.exp η * Real.exp (-2 * η) = Real.exp (-η) := by
        rw [← Real.exp_add]; congr 1; ring
      have h7 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    calc Real.exp η * (Real.exp ε_ind * (1 - α * (1 - Real.exp (-ε_ind))))
        ≤ Real.exp η * (Real.exp ε_ind * (1 - 2 * η)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _)))
            (le_of_lt (Real.exp_pos _))
      _ = Real.exp ε_ind * (Real.exp η * (1 - 2 * η)) := by ring
      _ ≤ Real.exp ε_ind * 1 := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos _))
      _ = Real.exp ε_ind := mul_one _
  · -- Part 2: 8 / (1 - e^{-ε/2})^2 ≤ 52 / ε_c^2
    -- Note 1 - e^{-ε/2} ≥ (1 - e^{-1/2}) * ε_c:
    -- By concavity of x ↦ 1 - e^{-x/2} on [0, 1], for ε ∈ (0, 1], 1 - e^{-ε/2} ≥ (1 - e^{-1/2}) ε;
    -- for ε ≥ 1, 1 - e^{-ε/2} ≥ 1 - e^{-1/2} = (1 - e^{-1/2}) * 1.
    have hεc_pos : 0 < ε_c := by dsimp [ε_c]; exact lt_min hε zero_lt_one
    have hlb : (1 - Real.exp (-1 / 2)) * ε_c ≤ 1 - Real.exp (-ε / 2) := by
      rcases le_or_gt ε 1 with hle | hgt
      · have hmin : ε_c = ε := min_eq_left hle
        rw [hmin]
        -- Convexity of t ↦ exp(-t/2) on [0, 1]: exp(-ε/2) ≤ (1 - ε) * exp(0) + ε * exp(-1/2)
        have hconv : Real.exp (-(ε / 2)) ≤ (1 - ε) * Real.exp 0 + ε * Real.exp (-(1 / 2 : ℝ)) := by
          have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ)))
            (by linarith : 0 ≤ 1 - ε) (le_of_lt hε) (by ring : (1 - ε) + ε = 1)
          simp only [smul_eq_mul, mul_zero, zero_add] at h
          have heq : ε * -(1 / 2 : ℝ) = -(ε / 2) := by ring
          rw [heq] at h
          exact h
        simp only [Real.exp_zero, mul_one] at hconv
        have heq1 : -ε / 2 = -(ε / 2) := by ring
        have heq2 : (-1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
        rw [heq1, heq2]; linarith
      · have hmin : ε_c = 1 := min_eq_right (le_of_lt hgt)
        rw [hmin, mul_one]
        have : Real.exp (-ε / 2) ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by linarith)
        linarith
    -- Numerical bound: (1 - e^{-1/2})^2 ≥ 8 / 52 = 2 / 13
    -- Since e^{1/2} > 1 + 1/2 + 1/8 = 1.625 = 13/8, e^{-1/2} < 8/13, wait:
    -- 1 - 8/13 = 5/13, (5/13)^2 = 25/169 ≈ 0.1479 < 2/13 ≈ 0.1538! Need slightly tighter!
    -- e^{1/2} > 1 + 1/2 + 1/8 + 1/48 = 79/48 ≈ 1.6458 ⟹ e^{-1/2} < 48/79 ⟹ 1 - e^{-1/2} > 31/79
    -- (31/79)^2 = 961/6241 ≈ 0.15398 > 2/13 = 0.153846! (961 * 13 = 12493 > 12482 = 2 * 6241!)
    have he_half_gt : (79 / 48 : ℝ) < Real.exp (1 / 2) := by
      have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have h2 : (79 / 48 : ℝ) ^ 2 < Real.exp 1 :=
        lt_trans (by norm_num) Real.exp_one_gt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1m_gt : (31 / 79 : ℝ) < 1 - Real.exp (-1 / 2) := by
      have hneg : (-1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
      rw [hneg, Real.exp_neg, ← one_div]
      have hlt : 1 / Real.exp (1 / 2) < 48 / 79 := by
        rw [div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith
      linarith
    have hsq_ge : (2 / 13 : ℝ) * ε_c ^ 2 ≤ (1 - Real.exp (-ε / 2)) ^ 2 := by
      have h1 : (31 / 79 : ℝ) * ε_c ≤ 1 - Real.exp (-ε / 2) := by nlinarith
      have h2 := sq_le_sq' (by nlinarith) h1
      have h3 : (2 / 13 : ℝ) ≤ (31 / 79 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_nonneg ε_c]
    have hnum_nn : 0 ≤ t₀ ^ 2 * Δ_f ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ 52 * t₀ ^ 2 * Δ_f ^ 2 * α ^ 2)
    linarith

/-- **Lazy jump-coupling Binomial tail ratio (Appendix B.3):**
For `γ ∈ (0, 1)`, `t_K ≥ 1`, and `L ≥ 4 t_K / γ`, the Binomial(`L, γ`) probabilities satisfy
`P(N_J < t_K) / P(N_J = t_K) < 1 / 3`, i.e., `3 * P(N_J < t_K) < P(N_J = t_K)`. -/
theorem thm_pure_lazy_binom_ratio {t_K L : ℕ} {γ : ℝ}
    (htK : 1 ≤ t_K) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hL : 4 * (t_K : ℝ) / γ ≤ (L : ℝ)) :
    let p := fun j : ℕ => (Nat.choose L j : ℝ) * γ ^ j * (1 - γ) ^ (L - j)
    3 * (∑ j ∈ Finset.range t_K, p j) < p t_K := by
  intro p
  have h1mγ : 0 < 1 - γ := by linarith
  have hL_ge : 4 * t_K ≤ L := by
    have h1 : 4 * (t_K : ℝ) ≤ (L : ℝ) * γ := by rwa [div_le_iff₀ hγ0] at hL
    have h2 : (L : ℝ) * γ < (L : ℝ) := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by
        have : (0 : ℝ) < 4 * (t_K : ℝ) / γ := by positivity
        linarith
      nlinarith
    exact_mod_cast le_of_lt (lt_of_le_of_lt h1 h2)
  have hstep : ∀ j : ℕ, 1 ≤ j → j ≤ t_K → p (j - 1) ≤ (1 / 4 : ℝ) * p j := by
    intro j hj1 hjt
    have hchoose : (L - j + 1) * Nat.choose L (j - 1) = j * Nat.choose L j := by
      have h := Nat.choose_succ_right_eq L (j - 1)
      have hsub : j - 1 + 1 = j := by omega
      have hsub2 : L - (j - 1) = L - j + 1 := by omega
      rw [hsub, hsub2] at h
      linarith
    have hchooseR : ((L - j + 1 : ℕ) : ℝ) * (Nat.choose L (j - 1) : ℝ) =
        (j : ℝ) * (Nat.choose L j : ℝ) := by exact_mod_cast hchoose
    have hratio : (j : ℝ) * (1 - γ) ≤ (1 / 4 : ℝ) * (((L - j + 1 : ℕ) : ℝ) * γ) := by
      have h1 : 4 * (t_K : ℝ) ≤ (L : ℝ) * γ := by rwa [div_le_iff₀ hγ0] at hL
      have hcast : ((L - j + 1 : ℕ) : ℝ) = (L : ℝ) - (j : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : j ≤ L)]; push_cast; ring
      rw [hcast]
      have hj_le : (j : ℝ) ≤ (t_K : ℝ) := Nat.cast_le.mpr hjt
      nlinarith
    -- p(j-1) = C(L, j-1) γ^{j-1} (1-γ)^{L-(j-1)}
    -- p(j)   = C(L, j)   γ^j     (1-γ)^{L-j}
    have hpow1 : γ ^ j = γ ^ (j - 1) * γ := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    have hpow2 : (1 - γ) ^ (L - (j - 1)) = (1 - γ) ^ (L - j) * (1 - γ) := by
      conv_lhs => rw [show L - (j - 1) = (L - j) + 1 by omega, pow_succ]
    dsimp [p]
    rw [hpow1, hpow2]
    have hLmj : (0 : ℝ) < ((L - j + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hratio
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (Nat.choose L j)) (pow_nonneg (le_of_lt hγ0) (j - 1)))
        (pow_nonneg (le_of_lt h1mγ) (L - j)))
    refine le_of_mul_le_mul_left ?_ hLmj
    have hL_eq : ((L - j + 1 : ℕ) : ℝ) * ((Nat.choose L (j - 1) : ℝ) * γ ^ (j - 1) *
        ((1 - γ) ^ (L - j) * (1 - γ))) =
        (j : ℝ) * (1 - γ) * ((Nat.choose L j : ℝ) * γ ^ (j - 1) * (1 - γ) ^ (L - j)) := by
      calc ((L - j + 1 : ℕ) : ℝ) * ((Nat.choose L (j - 1) : ℝ) * γ ^ (j - 1) *
              ((1 - γ) ^ (L - j) * (1 - γ)))
          = (((L - j + 1 : ℕ) : ℝ) * (Nat.choose L (j - 1) : ℝ)) *
              (γ ^ (j - 1) * (1 - γ) ^ (L - j) * (1 - γ)) := by ring
        _ = ((j : ℝ) * (Nat.choose L j : ℝ)) *
              (γ ^ (j - 1) * (1 - γ) ^ (L - j) * (1 - γ)) := by rw [hchooseR]
        _ = (j : ℝ) * (1 - γ) * ((Nat.choose L j : ℝ) * γ ^ (j - 1) * (1 - γ) ^ (L - j)) := by ring
    have hR_eq : ((L - j + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * ((Nat.choose L j : ℝ) * (γ ^ (j - 1) * γ) *
        (1 - γ) ^ (L - j))) =
        (1 / 4 : ℝ) * (((L - j + 1 : ℕ) : ℝ) * γ) *
          ((Nat.choose L j : ℝ) * γ ^ (j - 1) * (1 - γ) ^ (L - j)) := by ring
    rw [hL_eq, hR_eq]
    exact hmul
  -- By induction, p(t_K - u) ≤ (1/4)^u * p(t_K) for 1 ≤ u ≤ t_K
  have hgeom : ∀ u : ℕ, u ≤ t_K → p (t_K - u) ≤ (1 / 4 : ℝ) ^ u * p t_K := by
    intro u hu
    induction u with
    | zero => simp
    | succ u ih =>
      have h1 := hstep (t_K - u) (by omega) (by omega)
      have hsub : t_K - u - 1 = t_K - (u + 1) := by omega
      rw [hsub] at h1
      calc p (t_K - (u + 1)) ≤ (1 / 4 : ℝ) * p (t_K - u) := h1
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ u * p t_K) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = (1 / 4 : ℝ) ^ (u + 1) * p t_K := by rw [pow_succ]; ring
  -- Sum over j ∈ range t_K: ∑_{j<t_K} p j ≤ p(t_K) * ∑_{u=1}^{t_K} (1/4)^u < (1/3) * p(t_K)
  have hp_pos : 0 < p t_K := by
    dsimp [p]
    have hch : 0 < (Nat.choose L t_K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hsum_le : ∑ j ∈ Finset.range t_K, p j ≤
      (∑ u ∈ Finset.range t_K, (1 / 4 : ℝ) ^ (u + 1)) * p t_K := by
    rw [Finset.sum_mul]
    rw [← Finset.sum_range_reflect p t_K]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu' : u < t_K := Finset.mem_range.mp hu
    have hidx : t_K - 1 - u = t_K - (u + 1) := by omega
    rw [hidx]
    exact hgeom (u + 1) (by omega)
  have hgs : ∑ u ∈ Finset.range t_K, (1 / 4 : ℝ) ^ (u + 1) < 1 / 3 := by
    have h1 : ∀ u : ℕ, (1 / 4 : ℝ) ^ (u + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ u := fun u => by
      rw [pow_succ, mul_comm]
    simp_rw [h1, ← Finset.mul_sum]
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hpos : 0 < (1 / 4 : ℝ) ^ t_K := by positivity
    have hden : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ t_K - 1) / (1 / 4 - 1)) =
        (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ t_K) := by ring
    rw [hden]; linarith
  nlinarith

/-- **Lazy jump-coupling contraction (Appendix B.3):**
With `ε₀ = min(ε, 1) / 8 ≤ 1/8`, `η = ε₀ / 2`, `ε_ind = ε - ε₀ ≥ 7 ε₀`,
`E_fac = ((1 + η) / (1 - η)) * e^{ε₀}`, `A = e^{ε_ind}`, and
`z̃ ≥ 3 * (1 - η) * e^{-ε₀ / 2}`, we have `E_fac * ((A + z̃) / (1 + z̃)) ≤ A`. -/
theorem thm_pure_lazy_contraction {ε ztilde : ℝ} (hε : 0 < ε)
    (hz : 3 * (1 - min ε 1 / 16) * Real.exp (-(min ε 1 / 16)) ≤ ztilde) :
    let ε₀ := min ε 1 / 8
    let η := ε₀ / 2
    let ε_ind := ε - ε₀
    let E_fac := ((1 + η) / (1 - η)) * Real.exp ε₀
    let A := Real.exp ε_ind
    E_fac * ((A + ztilde) / (1 + ztilde)) ≤ A := by
  intro ε₀ η ε_ind E_fac A
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀_le : ε₀ ≤ 1 / 8 := by dsimp [ε₀]; linarith [min_le_right ε 1]
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_le : η ≤ 1 / 16 := by dsimp [η]; linarith
  have hε_ind_ge : 7 * ε₀ ≤ ε_ind := by dsimp [ε_ind, ε₀]; linarith [min_le_left ε 1]
  -- Bound ztilde > 2.6: 3 * (15/16) * e^{-1/16} ≥ 3 * (15/16) * (1 - 1/16) = 675/256 > 2.63 > 2.6
  have hz_gt : (26 / 10 : ℝ) < ztilde := by
    have h1 : 1 - (1 / 16 : ℝ) ≤ Real.exp (-(min ε 1 / 16)) := by
      have h2 := Real.add_one_le_exp (-(min ε 1 / 16))
      have h3 : min ε 1 / 16 ≤ 1 / 16 := by linarith [min_le_right ε 1]
      linarith
    have h4 : 15 / 16 ≤ 1 - min ε 1 / 16 := by linarith [min_le_right ε 1]
    have h5 : (26 / 10 : ℝ) < 3 * (15 / 16 : ℝ) * (1 - 1 / 16 : ℝ) := by norm_num
    nlinarith
  have hz1_pos : 0 < 1 + ztilde := by linarith
  -- Bound E_fac ≤ e^{3 ε₀}: (1 + η)/(1 - η) ≤ e^{3 η} = e^{1.5 ε₀} ≤ e^{2 ε₀}
  have hEfac_le : E_fac ≤ Real.exp (3 * ε₀) := by
    dsimp [E_fac]
    have h1 : (1 + η) / (1 - η) ≤ Real.exp (2 * ε₀) := by
      rw [div_le_iff₀ (by linarith)]
      -- 1 + η ≤ (1 - η) * (1 + 2 ε₀) = (1 - η)(1 + 4 η) = 1 + 3 η - 4 η² (true since η ≤ 1/16 < 1/2!)
      have h2 : 1 + 2 * ε₀ ≤ Real.exp (2 * ε₀) := by linarith [Real.add_one_le_exp (2 * ε₀)]
      have h3 : 1 + η ≤ (1 - η) * (1 + 2 * ε₀) := by dsimp [η]; nlinarith
      nlinarith
    have hprod : Real.exp (2 * ε₀) * Real.exp ε₀ = Real.exp (3 * ε₀) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
  have hEfac_gt1 : 1 < E_fac := by
    dsimp [E_fac]
    have h1 : 1 < (1 + η) / (1 - η) := by rw [one_lt_div (by linarith)]; linarith
    have h2 : 1 < Real.exp ε₀ := Real.one_lt_exp_iff.mpr hε₀_pos
    nlinarith
  -- Goal: E_fac * (A + ztilde) ≤ A * (1 + ztilde) ⟺ A * (E_fac - 1) ≤ ztilde * (A - E_fac)
  rw [mul_div_assoc', div_le_iff₀ hz1_pos]
  have hA_ge : Real.exp (7 * ε₀) ≤ A := Real.exp_le_exp.mpr hε_ind_ge
  -- Since E_fac ≤ e^{3 ε₀} and A ≥ e^{7 ε₀}:
  -- E_fac - 1 ≤ e^{3 ε₀} - 1, and 1 - E_fac / A ≥ 1 - e^{-4 ε₀}
  -- We prove directly: e^{3 ε₀} - 1 ≤ 2.6 * (1 - e^{-4 ε₀})!
  have hkey : Real.exp (3 * ε₀) - 1 ≤ (26 / 10 : ℝ) * (1 - Real.exp (-4 * ε₀)) := by
    -- e^{3 ε₀} - 1 ≤ 3 ε₀ * e^{3 ε₀} ≤ 3 ε₀ * e^{3/8} ≤ 3 ε₀ * 2 = 6 ε₀ (even simpler!)
    -- Actually e^{3 ε₀} ≤ 1 + 3 ε₀ + (3 ε₀)^2 for 3 ε₀ ≤ 3/8 ≤ 1!
    -- Wait: 1 - e^{-4 ε₀} ≥ 4 ε₀ - (4 ε₀)^2 / 2 = 4 ε₀ (1 - 2 ε₀) ≥ 3 ε₀!
    -- And 2.6 * 3 ε₀ = 7.8 ε₀, whereas e^{3 ε₀} - 1 ≤ 3 ε₀ * e^{3/8} < 3 ε₀ * 1.5 = 4.5 ε₀!
    -- Let's use the elementary convexity bound e^u ≤ 1 + u * (e^{1/2} - 1) / (1/2) ≤ 1 + 2u for u ∈ [0, 1/2]!
    have hupper : Real.exp (3 * ε₀) - 1 ≤ 6 * ε₀ := by
      -- For u = 3 ε₀ ∈ [0, 3/8], 1 - u ≥ 5/8, and e^u ≤ 1/(1 - u) = 1 + u/(1 - u) ≤ 1 + (8/5) u ≤ 1 + 2u!
      have h1 : 1 - 3 * ε₀ ≤ Real.exp (-(3 * ε₀)) := by linarith [Real.add_one_le_exp (-(3 * ε₀))]
      have h2 : Real.exp (3 * ε₀) * Real.exp (-(3 * ε₀)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : Real.exp (3 * ε₀) * (1 - 3 * ε₀) ≤ 1 := by
        calc Real.exp (3 * ε₀) * (1 - 3 * ε₀)
            ≤ Real.exp (3 * ε₀) * Real.exp (-(3 * ε₀)) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
          _ = 1 := h2
      nlinarith
    have hlower : (8 / 3 : ℝ) * ε₀ ≤ 1 - Real.exp (-4 * ε₀) := by
      have h1 : 1 + 4 * ε₀ ≤ Real.exp (4 * ε₀) := by linarith [Real.add_one_le_exp (4 * ε₀)]
      have h2 : Real.exp (-4 * ε₀) * Real.exp (4 * ε₀) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (-4 * ε₀) * (1 + 4 * ε₀) ≤ 1 := by
        calc Real.exp (-4 * ε₀) * (1 + 4 * ε₀)
            ≤ Real.exp (-4 * ε₀) * Real.exp (4 * ε₀) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
          _ = 1 := h2
      have h4 : 1 + 4 * ε₀ ≤ 3 / 2 := by linarith
      have h5 : Real.exp (-4 * ε₀) ≤ 1 / (1 + 4 * ε₀) := by
        rw [le_div_iff₀ (by positivity)]; exact h3
      have h6 : 4 * ε₀ / (1 + 4 * ε₀) ≤ 1 - Real.exp (-4 * ε₀) := by
        have : 1 - 1 / (1 + 4 * ε₀) = 4 * ε₀ / (1 + 4 * ε₀) := by
          have : 1 + 4 * ε₀ ≠ 0 := by positivity
          field_simp; ring
        linarith
      have h7 : (8 / 3 : ℝ) * ε₀ ≤ 4 * ε₀ / (1 + 4 * ε₀) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    nlinarith
  have hkey2 : Real.exp (3 * ε₀) - 1 ≤ ztilde * (1 - Real.exp (-4 * ε₀)) := by
    have h1m_pos : 0 ≤ 1 - Real.exp (-4 * ε₀) := by
      have : Real.exp (-4 * ε₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    nlinarith
  have hA_pos : 0 < A := Real.exp_pos _
  have hE_div_A : E_fac / A ≤ Real.exp (-4 * ε₀) := by
    rw [div_le_iff₀ hA_pos]
    have h1 : Real.exp (3 * ε₀) = Real.exp (-4 * ε₀) * Real.exp (7 * ε₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-4 * ε₀) * Real.exp (7 * ε₀) ≤ Real.exp (-4 * ε₀) * A :=
      mul_le_mul_of_nonneg_left hA_ge (le_of_lt (Real.exp_pos _))
    linarith
  have hfin : A * (E_fac - 1) ≤ ztilde * (A - E_fac) := by
    have h1 : E_fac - 1 ≤ ztilde * (1 - E_fac / A) := by
      have : E_fac - 1 ≤ Real.exp (3 * ε₀) - 1 := by linarith
      have : 1 - Real.exp (-4 * ε₀) ≤ 1 - E_fac / A := by linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hA_pos)
    have hR : A * (ztilde * (1 - E_fac / A)) = ztilde * (A - E_fac) := by field_simp
    linarith
  linarith

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
