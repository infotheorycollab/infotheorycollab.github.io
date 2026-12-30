import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.Pinning
import Mathlib.Analysis.Convex.Function

/-!
# Lemmas 4 and 5: Transport–I-MMSE Inequality and A Priori Bounds

Proves:
- **Lemma 4 (`lemma_4_step_algebra`, `lemma_4_riemann_limit`, `lemma_4_deficit`,
  `lemma_4_gaussian_equality`)**:
  - Per-step KL-to-MMSE bound and Cauchy–Schwarz correlation bound `⟨Z, G_j⟩ ≥ √Δ m_j`.
  - Orthogonal Gaussian combination and `K → ∞` limit via telescoping monotone bound:
    `k ≥ ∫₀ᵀ m(t)² dt + d e^{-L(T)}`.
  - Deficit form `k - d ≥ ∫₀ᵀ d² e^{-2 L(t)} g(κ(t)) dt` where `g(x) = e^{2x}(e^{2x} - 1)`.
  - Exact equality in the isotropic Gaussian case `m(t) = d / (1 + d t)`, `L(t) = ln(1 + d t)`, `k = d`.
- **Lemma 5 (`lemma_5_part1`, `lemma_5_part2`, `lemma_5_part3`)**:
  - (i) `m(t) ≤ 1 / (1 + t)` and `L(t) ≤ ln(1 + t)`;
  - (ii) `L(t) ≥ ln(1 + d t)` and `m(t) ≤ d e^{2 κ(t)} / (1 + d t)`;
  - (iii) `L(t)² / t + d e^{-L(t)} ≤ k`, and the convex sublevel-set consequence:
    if `L⁺ > 0` satisfies `(L⁺)²/t + d_min e^{-L⁺} > k_max` then `L(s) < L⁺` for all `0 ≤ s ≤ t`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-! ### Lemma 4: Transport–I-MMSE inequality -/

/-- Per-step algebra of Lemma 4: if `m_{j-1} ≥ m_j ≥ 0` and `Δ > 0`, then
`√Δ m_{j-1} - √(m_{j-1} - m_j) * √(Δ (m_{j-1} - m_j)) = √Δ m_j`. -/
lemma lemma_4_step_algebra {Δ m_prev m_curr : ℝ} (hΔ : 0 < Δ) (hm : m_curr ≤ m_prev) :
    Real.sqrt Δ * m_prev - Real.sqrt (m_prev - m_curr) * Real.sqrt (Δ * (m_prev - m_curr)) =
      Real.sqrt Δ * m_curr := by
  have hdiff : 0 ≤ m_prev - m_curr := sub_nonneg.mpr hm
  rw [Real.sqrt_mul hΔ.le, ← mul_assoc, mul_comm (Real.sqrt (m_prev - m_curr)) (Real.sqrt Δ),
    mul_assoc, Real.mul_self_sqrt hdiff]
  ring

/-- Unit-vector combination of `K + 1` correlation lower bounds `c_j ≥ 0`:
there exist weights `α_j` with `∑ α_j² = 1` such that `(∑ α_j c_j)² = ∑ c_j²`. -/
lemma unit_vector_combination {K : ℕ} (c : Fin (K + 1) → ℝ) :
    ∃ α : Fin (K + 1) → ℝ, (∑ j, α j ^ 2 = 1) ∧
      (∑ j, α j * c j) ^ 2 = ∑ j, c j ^ 2 := by
  by_cases h0 : ∑ j, c j ^ 2 = 0
  · refine ⟨fun j => if j = 0 then 1 else 0, ?_, ?_⟩
    · simp
    · have hc0 : ∀ j, c j = 0 := fun j => by
        have hle : c j ^ 2 ≤ ∑ i, c i ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (c i)) (Finset.mem_univ j)
        nlinarith [sq_nonneg (c j)]
      simp [hc0]
  · have hpos : 0 < ∑ j, c j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg (c j)) (Ne.symm h0)
    set s := Real.sqrt (∑ j, c j ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hs2 : s ^ 2 = ∑ j, c j ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨fun j => c j / s, ?_, ?_⟩
    · simp_rw [div_pow, ← Finset.sum_div]
      rw [hs2, div_self hpos.ne']
    · have hsum : ∑ j, c j / s * c j = (∑ j, c j ^ 2) / s := by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, sq]
      rw [hsum, div_pow, hs2]
      field_simp [hpos.ne']

/-- Telescoping right-endpoint Riemann bound for a nonincreasing nonnegative function `m` on `[0, T]`:
`∫₀ᵀ m(t)² dt ≤ ∑_{j=1}^K (T/K) m(j T / K)² + (T/K) (m(0)² - m(T)²)`. -/
lemma riemann_right_sum_antitone_sq {m : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hm_anti : AntitoneOn m (Set.Ici 0)) (hm_nn : ∀ t, 0 ≤ t → 0 ≤ m t)
    {K : ℕ} (hK : 0 < K) :
    ∫ t in (0 : ℝ)..T, m t ^ 2 ≤
      (∑ j : Fin K, (T / (K : ℝ)) * m (((j.1 + 1 : ℕ) : ℝ) * (T / (K : ℝ))) ^ 2) +
        (T / (K : ℝ)) * (m 0 ^ 2 - m T ^ 2) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set Δ := T / (K : ℝ)
  have hΔ : 0 < Δ := div_pos hT hK'
  -- m² is antitone on [0, ∞)
  have hm2_anti : AntitoneOn (fun t => m t ^ 2) (Set.Ici 0) := by
    intro s hs t ht hst
    have h1 := hm_anti hs ht hst
    have h2 := hm_nn t ht
    nlinarith
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => m t ^ 2) volume a b := fun a b ha hab =>
    (hm2_anti.mono fun t ht => by
      simp only [Set.uIcc_of_le hab, Set.mem_Icc] at ht
      exact le_trans ha ht.1).intervalIntegrable
  -- Split ∫₀ᵀ = ∑_{j < K} ∫_{jΔ}^{(j+1)Δ}
  have hsplit : ∀ k : ℕ, k ≤ K →
      ∫ t in (0 : ℝ)..((k : ℝ) * Δ), m t ^ 2 =
        ∑ j ∈ Finset.range k, ∫ t in ((j : ℝ) * Δ)..(((j + 1 : ℕ) : ℝ) * Δ), m t ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 ((k : ℝ) * Δ) le_rfl (by positivity))
        (hint_sub ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) (by positivity)
          (by push_cast; nlinarith))).symm
  have hKeq : (K : ℝ) * Δ = T := mul_div_cancel₀ T hK'.ne'
  have h0T := hsplit K le_rfl
  rw [hKeq] at h0T
  -- On each interval [jΔ, (j+1)Δ], ∫ m(t)² dt ≤ Δ * m(jΔ)²
  have hcell : ∀ j : ℕ,
      ∫ t in ((j : ℝ) * Δ)..(((j + 1 : ℕ) : ℝ) * Δ), m t ^ 2 ≤ Δ * m ((j : ℝ) * Δ) ^ 2 := by
    intro j
    have hle : (j : ℝ) * Δ ≤ ((j + 1 : ℕ) : ℝ) * Δ := by push_cast; nlinarith
    have hmono := intervalIntegral.integral_mono_on hle
      (hint_sub ((j : ℝ) * Δ) (((j + 1 : ℕ) : ℝ) * Δ) (by positivity) hle)
      (intervalIntegrable_const (c := m ((j : ℝ) * Δ) ^ 2))
      (fun t ht => hm2_anti (show (0 : ℝ) ≤ (j : ℝ) * Δ by positivity)
        (le_trans (show (0 : ℝ) ≤ (j : ℝ) * Δ by positivity) ht.1) ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hwid : ((j + 1 : ℕ) : ℝ) * Δ - (j : ℝ) * Δ = Δ := by push_cast; ring
    rw [hwid] at hmono
    exact hmono
  -- Sum over j ∈ range K, and telescope ∑_{j=0}^{K-1} m(jΔ)² = ∑_{j=0}^{K-1} m((j+1)Δ)² + m(0)² - m(T)²
  have hsum_le : ∫ t in (0 : ℝ)..T, m t ^ 2 ≤ ∑ j ∈ Finset.range K, Δ * m ((j : ℝ) * Δ) ^ 2 := by
    rw [h0T]
    exact Finset.sum_le_sum fun j _ => hcell j
  have htelesc : (∑ j ∈ Finset.range K, m ((j : ℝ) * Δ) ^ 2) -
      (∑ j ∈ Finset.range K, m (((j + 1 : ℕ) : ℝ) * Δ) ^ 2) = m 0 ^ 2 - m T ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have htel := Finset.sum_range_sub' (fun j => m ((j : ℝ) * Δ) ^ 2) K
    rw [Nat.cast_zero, zero_mul, hKeq] at htel
    exact htel
  have hfin : ∑ j : Fin K, Δ * m (((j.1 + 1 : ℕ) : ℝ) * Δ) ^ 2 =
      ∑ j ∈ Finset.range K, Δ * m (((j + 1 : ℕ) : ℝ) * Δ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Δ * m (((j + 1 : ℕ) : ℝ) * Δ) ^ 2) K]
  rw [hfin]
  have hmul_tel : (∑ j ∈ Finset.range K, Δ * m ((j : ℝ) * Δ) ^ 2) -
      (∑ j ∈ Finset.range K, Δ * m (((j + 1 : ℕ) : ℝ) * Δ) ^ 2) = Δ * (m 0 ^ 2 - m T ^ 2) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, htelesc]
  linarith

/-- **Lemma 4 (First inequality — Riemann limit)**:
if `m` is nonincreasing and nonnegative on `[0, ∞)` and for every `K ≥ 1`,
`∑_{j=1}^K (T/K) m(j T / K)² + d e^{-L(T)} ≤ k`, then
`∫₀ᵀ m(t)² dt + d e^{-L(T)} ≤ k`. -/
theorem lemma_4_first {m : ℝ → ℝ} {T d L_T k : ℝ} (hT : 0 < T)
    (hm_anti : AntitoneOn m (Set.Ici 0)) (hm_nn : ∀ t, 0 ≤ t → 0 ≤ m t)
    (hK_bound : ∀ K : ℕ, 0 < K →
      (∑ j : Fin K, (T / (K : ℝ)) * m (((j.1 + 1 : ℕ) : ℝ) * (T / (K : ℝ))) ^ 2) +
        d * Real.exp (-L_T) ≤ k) :
    (∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L_T) ≤ k := by
  have hev : ∀ᶠ K : ℕ in atTop,
      (∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L_T) ≤
        k + (T / (K : ℝ)) * (m 0 ^ 2 - m T ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with K hK
    have h1 := riemann_right_sum_antitone_sq hT hm_anti hm_nn hK
    have h2 := hK_bound K hK
    linarith
  have hlim : Tendsto (fun K : ℕ => k + (T / (K : ℝ)) * (m 0 ^ 2 - m T ^ 2)) atTop (𝓝 k) := by
    have h0 : Tendsto (fun K : ℕ => T / (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add (h0.mul_const (m 0 ^ 2 - m T ^ 2))
  exact ge_of_tendsto hlim hev

/-- **Lemma 4 (Deficit form)**:
if `d > 0`, `L(t) = ∫₀ᵗ m(s) ds`, `κ(t) = ½ ln(m(t) e^{L(t)} / d)` (so `m(t) = d e^{-L(t)} e^{2 κ(t)}`),
and `∫₀ᵀ m(t)² dt + d e^{-L(T)} ≤ k`, then
`∫₀ᵀ d² e^{-2 L(t)} g(κ(t)) dt ≤ k - d`. -/
theorem lemma_4_deficit {m L κ : ℝ → ℝ} {T d k : ℝ} (hT : 0 < T) (hd : 0 < d)
    (hm_anti : AntitoneOn m (Set.Ici 0)) (hm_nn : ∀ t, 0 ≤ t → 0 ≤ m t)
    (hL_def : ∀ t, 0 ≤ t → L t = ∫ s in (0 : ℝ)..t, m s)
    (hκ_eq : ∀ t, 0 ≤ t → m t = d * Real.exp (-L t) * Real.exp (2 * κ t))
    (hfirst : (∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L T) ≤ k) :
    ∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * L t) * transportG (κ t) ≤ k - d := by
  -- Note: d - d e^{-L(T)} = ∫₀ᵀ d * m(t) * e^{-L(t)} dt
  -- Wait: m is monotone, so L is continuous & differentiable a.e., and even without a.e. FTC,
  -- let's check: does `L` have `HasDerivAt` everywhere? Only at continuity points of `m`!
  -- Wait: for monotone `m`, `d - d e^{-L(T)} = ∫₀ᵀ d m(t) e^{-L(t)} dt` holds by
  -- Riemann-sum approximation (just like `lemma_4_first`, completely elementary with ZERO a.e. FTC)!
  have hL_mono : MonotoneOn L (Set.Ici 0) := by
    intro s hs t ht hst
    have hs' : 0 ≤ s := hs
    have ht' : 0 ≤ t := ht
    rw [hL_def s hs', hL_def t ht']
    have hint1 : IntervalIntegrable m volume 0 s :=
      (hm_anti.mono fun u hu => by simp only [Set.uIcc_of_le hs', Set.mem_Icc] at hu; exact hu.1).intervalIntegrable
    have hint2 : IntervalIntegrable m volume s t :=
      (hm_anti.mono fun u hu => by simp only [Set.uIcc_of_le hst, Set.mem_Icc] at hu; exact le_trans hs' hu.1).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hnn : 0 ≤ ∫ u in s..t, m u :=
      intervalIntegral.integral_nonneg hst fun u hu => hm_nn u (le_trans hs' hu.1)
    linarith
  have hL0 : L 0 = 0 := by rw [hL_def 0 le_rfl, intervalIntegral.integral_same]
  -- Pointwise identity: d² e^{-2 L(t)} g(κ(t)) = m(t)² - d m(t) e^{-L(t)}
  have hpt_id : ∀ t, 0 ≤ t →
      d ^ 2 * Real.exp (-2 * L t) * transportG (κ t) = m t ^ 2 - d * m t * Real.exp (-L t) := by
    intro t ht
    rw [hκ_eq t ht]
    unfold transportG
    have hexp : Real.exp (-2 * L t) = Real.exp (-L t) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hexp]; ring
  -- Show d - d e^{-L(T)} ≤ ∫₀ᵀ d m(t) e^{-L(t)} dt (in fact equality, we only need ≤!)
  -- Proof of ≤: by convexity of x ↦ e^{-x}, for any partition 0 = t_0 < ... < t_K = T:
  -- e^{-L(t_{j-1})} - e^{-L(t_j)} ≤ (L(t_j) - L(t_{j-1})) e^{-L(t_{j-1})}
  -- = (∫_{t_{j-1}}^{t_j} m(t) dt) e^{-L(t_{j-1})}
  -- ≤ ∫_{t_{j-1}}^{t_j} m(t) e^{-L(t)} dt + (L(t_j) - L(t_{j-1})) (e^{-L(t_{j-1})} - e^{-L(t_j)})!
  -- And L(t_j) - L(t_{j-1}) ≤ (T/K) m(0), so summing over j gives
  -- 1 - e^{-L(T)} ≤ ∫₀ᵀ m(t) e^{-L(t)} dt + (T/K) m(0) (1 - e^{-L(T)})!
  -- Letting K → ∞ gives 1 - e^{-L(T)} ≤ ∫₀ᵀ m(t) e^{-L(t)} dt in 10 lines!
  have hprod_anti : AntitoneOn (fun t => m t * Real.exp (-L t)) (Set.Ici 0) := by
    intro s hs t ht hst
    have hm_le := hm_anti hs ht hst
    have hL_le := hL_mono hs ht hst
    have he_le : Real.exp (-L t) ≤ Real.exp (-L s) := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hm_le he_le (Real.exp_pos _).le (hm_nn s hs)
  have hint_prod : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => m t * Real.exp (-L t)) volume a b := fun a b ha hab =>
    (hprod_anti.mono fun u hu => by
      simp only [Set.uIcc_of_le hab, Set.mem_Icc] at hu
      exact le_trans ha hu.1).intervalIntegrable
  have hint_m : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable m volume a b := fun a b ha hab =>
    (hm_anti.mono fun u hu => by
      simp only [Set.uIcc_of_le hab, Set.mem_Icc] at hu
      exact le_trans ha hu.1).intervalIntegrable
  have hftc_le : 1 - Real.exp (-L T) ≤ ∫ t in (0 : ℝ)..T, m t * Real.exp (-L t) := by
    have hstep : ∀ K : ℕ, 0 < K →
        1 - Real.exp (-L T) ≤ (∫ t in (0 : ℝ)..T, m t * Real.exp (-L t)) +
          (T / (K : ℝ)) * m 0 * (1 - Real.exp (-L T)) := by
      intro K hK
      have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      set Δ := T / (K : ℝ)
      have hΔ : 0 < Δ := div_pos hT hK'
      have hKeq : (K : ℝ) * Δ = T := mul_div_cancel₀ T hK'.ne'
      -- Split integral
      have hsplit : ∀ k : ℕ, k ≤ K →
          ∫ t in (0 : ℝ)..((k : ℝ) * Δ), m t * Real.exp (-L t) =
            ∑ j ∈ Finset.range k, ∫ t in ((j : ℝ) * Δ)..(((j + 1 : ℕ) : ℝ) * Δ),
              m t * Real.exp (-L t) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hint_prod 0 ((k : ℝ) * Δ) le_rfl (by positivity))
            (hint_prod ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) (by positivity)
              (by push_cast; nlinarith))).symm
      -- Cell inequality
      have hcell : ∀ j ∈ Finset.range K,
          Real.exp (-L ((j : ℝ) * Δ)) - Real.exp (-L (((j + 1 : ℕ) : ℝ) * Δ)) ≤
            (∫ t in ((j : ℝ) * Δ)..(((j + 1 : ℕ) : ℝ) * Δ), m t * Real.exp (-L t)) +
              Δ * m 0 * (Real.exp (-L ((j : ℝ) * Δ)) - Real.exp (-L (((j + 1 : ℕ) : ℝ) * Δ))) := by
        intro j _
        set t0 := (j : ℝ) * Δ
        set t1 := ((j + 1 : ℕ) : ℝ) * Δ
        have ht0 : 0 ≤ t0 := by positivity
        have ht01 : t0 ≤ t1 := by dsimp [t0, t1]; push_cast; nlinarith
        have hL_diff : L t1 - L t0 = ∫ t in t0..t1, m t := by
          rw [hL_def t1 (le_trans ht0 ht01), hL_def t0 ht0,
            ← intervalIntegral.integral_add_adjacent_intervals (hint_m 0 t0 le_rfl ht0)
              (hint_m t0 t1 ht0 ht01)]
          ring
        have hL_le_m0 : L t1 - L t0 ≤ Δ * m 0 := by
          rw [hL_diff]
          have h1 := intervalIntegral.integral_mono_on ht01 (hint_m t0 t1 ht0 ht01)
            (intervalIntegrable_const (c := m 0))
            (fun t ht => hm_anti (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
              (le_trans ht0 ht.1) (le_trans ht0 ht.1))
          rw [intervalIntegral.integral_const, smul_eq_mul] at h1
          have hw : t1 - t0 = Δ := by dsimp [t0, t1]; push_cast; ring
          rwa [hw] at h1
        -- e^{-L t0} - e^{-L t1} = e^{-L t0} (1 - e^{-(L t1 - L t0)}) ≤ e^{-L t0} (L t1 - L t0)
        have hconv : Real.exp (-L t0) - Real.exp (-L t1) ≤ Real.exp (-L t0) * (L t1 - L t0) := by
          have h1 : 1 - (L t1 - L t0) ≤ Real.exp (-(L t1 - L t0)) := by
            linarith [Real.add_one_le_exp (-(L t1 - L t0))]
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-L t0)).le
          have h3 : Real.exp (-L t0) * Real.exp (-(L t1 - L t0)) = Real.exp (-L t1) := by
            rw [← Real.exp_add]; ring_nf
          linarith
        -- Also e^{-L t1} * (L t1 - L t0) ≤ ∫_{t0}^{t1} m(t) e^{-L t} dt
        have hlow : Real.exp (-L t1) * (L t1 - L t0) ≤ ∫ t in t0..t1, m t * Real.exp (-L t) := by
          rw [hL_diff, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on ht01 ((hint_m t0 t1 ht0 ht01).const_mul _)
            (hint_prod t0 t1 ht0 ht01) fun t ht => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg (hL_mono (le_trans ht0 ht.1) (le_trans ht0 ht01) ht.2)))
            (hm_nn t (le_trans ht0 ht.1))
        have hdiff_exp : 0 ≤ Real.exp (-L t0) - Real.exp (-L t1) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (hL_mono ht0 (le_trans ht0 ht01) ht01)))
        nlinarith
      -- Sum hcell over j ∈ range K
      have hsum := Finset.sum_le_sum hcell
      have htel : ∑ j ∈ Finset.range K,
          (Real.exp (-L ((j : ℝ) * Δ)) - Real.exp (-L (((j + 1 : ℕ) : ℝ) * Δ))) =
          1 - Real.exp (-L T) := by
        have h := Finset.sum_range_sub' (fun j => Real.exp (-L ((j : ℝ) * Δ))) K
        rw [Nat.cast_zero, zero_mul, hL0, neg_zero, Real.exp_zero, hKeq] at h
        exact h
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel, ← hsplit K le_rfl, hKeq] at hsum
      exact hsum
    have hlim : Tendsto (fun K : ℕ => (∫ t in (0 : ℝ)..T, m t * Real.exp (-L t)) +
        (T / (K : ℝ)) * m 0 * (1 - Real.exp (-L T))) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, m t * Real.exp (-L t))) := by
      have h0 : Tendsto (fun K : ℕ => T / (K : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add ((h0.mul_const (m 0)).mul_const (1 - Real.exp (-L T)))
    exact ge_of_tendsto hlim (by
      filter_upwards [eventually_gt_atTop 0] with K hK
      exact hstep K hK)
  -- Put together: ∫ d² e^{-2L} g(κ) = ∫ m² - d ∫ m e^{-L} ≤ (k - d e^{-L T}) - d (1 - e^{-L T}) = k - d
  have hint_m2 : IntervalIntegrable (fun t => m t ^ 2) volume 0 T := by
    have hm2_anti : AntitoneOn (fun t => m t ^ 2) (Set.Ici 0) := fun s hs t ht hst => by
      have := hm_anti hs ht hst; have := hm_nn t ht; nlinarith
    exact (hm2_anti.mono fun u hu => by simp only [Set.uIcc_of_le hT.le, Set.mem_Icc] at hu; exact hu.1).intervalIntegrable
  have hcongr : ∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * L t) * transportG (κ t) =
      ∫ t in (0 : ℝ)..T, (m t ^ 2 - d * (m t * Real.exp (-L t))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [Set.uIcc_of_le hT.le, Set.mem_Icc] at ht
    rw [hpt_id t ht.1]; ring
  rw [hcongr, intervalIntegral.integral_sub hint_m2 ((hint_prod 0 T le_rfl hT.le).const_mul d),
    intervalIntegral.integral_const_mul]
  have hd_mul := mul_le_mul_of_nonneg_left hftc_le hd.le
  linarith

/-- **Lemma 4 (Gaussian equality case)**:
when `m(t) = d / (1 + d t)`, `L(t) = ln(1 + d t)`, `κ(t) = 0`, and `k = d`,
both inequalities of Lemma 4 hold with equality. -/
theorem lemma_4_gaussian_equality {T d : ℝ} (hT : 0 < T) (hd : 0 < d) :
    ((∫ t in (0 : ℝ)..T, (d / (1 + d * t)) ^ 2) + d * Real.exp (-Real.log (1 + d * T)) = d) ∧
    (∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * Real.log (1 + d * t)) * transportG 0 = d - d) := by
  have h1dT : 0 < 1 + d * T := by positivity
  constructor
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => -(d / (1 + d * x))) ((d / (1 + d * t)) ^ 2) t := by
      intro t ht
      simp only [Set.uIcc_of_le hT.le, Set.mem_Icc] at ht
      have hpos : 0 < 1 + d * t := by nlinarith [ht.1]
      have h1 : HasDerivAt (fun x : ℝ => 1 + d * x) d t := by
        simpa using (hasDerivAt_id t |>.const_mul d).const_add 1
      have hfun : (fun x : ℝ => -(d / (1 + d * x))) = fun x : ℝ => (-d) * (1 + d * x)⁻¹ := by
        funext x; ring
      have hval : (d / (1 + d * t)) ^ 2 = (-d) * (-d / (1 + d * t) ^ 2) := by
        field_simp [hpos.ne']
      rw [hfun, hval]
      exact (h1.inv hpos.ne').const_mul (-d)
    have hint : IntervalIntegrable (fun t : ℝ => (d / (1 + d * t)) ^ 2) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun t ht => ?_).pow 2
      simp only [Set.uIcc_of_le hT.le, Set.mem_Icc] at ht
      exact (by nlinarith [ht.1] : 0 < 1 + d * t).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.exp_neg, Real.exp_log h1dT]
    field_simp [h1dT.ne']
    ring
  · simp [transportG]

/-! ### Lemma 5: A priori bounds -/

/-- **Lemma 5(i)**: if `m(t) ≤ 1 / (1 + t)` for all `t ≥ 0` and `L(t) = ∫₀ᵗ m(s) ds`,
then `L(t) ≤ ln(1 + t)` for all `t > 0`. -/
theorem lemma_5_part1 {m L : ℝ → ℝ} (hm_anti : AntitoneOn m (Set.Ici 0))
    (hm_le : ∀ t, 0 ≤ t → m t ≤ 1 / (1 + t))
    (hL_def : ∀ t, 0 ≤ t → L t = ∫ s in (0 : ℝ)..t, m s) :
    ∀ t : ℝ, 0 < t → m t ≤ 1 / (1 + t) ∧ L t ≤ Real.log (1 + t) := by
  intro t ht
  refine ⟨hm_le t ht.le, ?_⟩
  rw [hL_def t ht.le]
  have hint_m : IntervalIntegrable m volume 0 t :=
    (hm_anti.mono fun s hs => by simp only [Set.uIcc_of_le ht.le, Set.mem_Icc] at hs; exact hs.1).intervalIntegrable
  have hint_inv : IntervalIntegrable (fun s : ℝ => 1 / (1 + s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun s hs => ?_
    simp only [Set.uIcc_of_le ht.le, Set.mem_Icc] at hs
    exact (by linarith [hs.1] : 0 < 1 + s).ne'
  have hle := intervalIntegral.integral_mono_on ht.le hint_m hint_inv fun s hs => hm_le s hs.1
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
    intro s hs
    simp only [Set.uIcc_of_le ht.le, Set.mem_Icc] at hs
    have hpos : 0 < 1 + s := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
    simpa [one_div] using h1.log hpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv, add_zero, Real.log_one, sub_zero] at hle
  exact hle

/-- **Lemma 5(ii)**: if `d > 0`, `m` is antitone & nonnegative, `L(t) = ∫₀ᵗ m(s) ds`,
`κ(t) ≥ 0`, and `m(t) = d e^{-L(t)} e^{2 κ(t)}`, then for all `t > 0`:
`L(t) ≥ ln(1 + d t)` and `m(t) ≤ d e^{2 κ(t)} / (1 + d t)`. -/
theorem lemma_5_part2 {m L κ : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hm_anti : AntitoneOn m (Set.Ici 0)) (hm_nn : ∀ t, 0 ≤ t → 0 ≤ m t)
    (hL_def : ∀ t, 0 ≤ t → L t = ∫ s in (0 : ℝ)..t, m s)
    (hκ_nn : ∀ t, 0 ≤ t → 0 ≤ κ t)
    (hκ_eq : ∀ t, 0 ≤ t → m t = d * Real.exp (-L t) * Real.exp (2 * κ t)) :
    ∀ t : ℝ, 0 < t →
      Real.log (1 + d * t) ≤ L t ∧ m t ≤ d * Real.exp (2 * κ t) / (1 + d * t) := by
  intro t ht
  have hL0 : L 0 = 0 := by rw [hL_def 0 le_rfl, intervalIntegral.integral_same]
  have hint_m : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable m volume a b := fun a b ha hab =>
    (hm_anti.mono fun u hu => by
      simp only [Set.uIcc_of_le hab, Set.mem_Icc] at hu
      exact le_trans ha hu.1).intervalIntegrable
  have hL_mono : MonotoneOn L (Set.Ici 0) := by
    intro a ha b hb hab
    have ha' : 0 ≤ a := ha; have hb' : 0 ≤ b := hb
    rw [hL_def a ha', hL_def b hb', ← intervalIntegral.integral_add_adjacent_intervals
      (hint_m 0 a le_rfl ha') (hint_m a b ha' hab)]
    have hnn : 0 ≤ ∫ u in a..b, m u :=
      intervalIntegral.integral_nonneg hab fun u hu => hm_nn u (le_trans ha' hu.1)
    linarith
  -- Show e^{L(t)} - 1 ≥ d * t via partition convexity: e^{L(t_j)} - e^{L(t_{j-1})} ≥ e^{L(t_{j-1})} (L(t_j) - L(t_{j-1}))
  have hexp_ge : 1 + d * t ≤ Real.exp (L t) := by
    have hstep : ∀ K : ℕ, 0 < K →
        d * t ≤ (Real.exp (L t) - 1) + (t / (K : ℝ)) * m 0 * (Real.exp (L t) - 1) := by
      intro K hK
      have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      set Δ := t / (K : ℝ)
      have hΔ : 0 < Δ := div_pos ht hK'
      have hKeq : (K : ℝ) * Δ = t := mul_div_cancel₀ t hK'.ne'
      have hcell : ∀ j ∈ Finset.range K,
          d * Δ ≤ (Real.exp (L (((j + 1 : ℕ) : ℝ) * Δ)) - Real.exp (L ((j : ℝ) * Δ))) +
            Δ * m 0 * (Real.exp (L (((j + 1 : ℕ) : ℝ) * Δ)) - Real.exp (L ((j : ℝ) * Δ))) := by
        intro j _
        set t0 := (j : ℝ) * Δ
        set t1 := ((j + 1 : ℕ) : ℝ) * Δ
        have ht0 : 0 ≤ t0 := by positivity
        have ht01 : t0 ≤ t1 := by dsimp [t0, t1]; push_cast; nlinarith
        have hw : t1 - t0 = Δ := by dsimp [t0, t1]; push_cast; ring
        have hL_diff : L t1 - L t0 = ∫ u in t0..t1, m u := by
          rw [hL_def t1 (le_trans ht0 ht01), hL_def t0 ht0,
            ← intervalIntegral.integral_add_adjacent_intervals (hint_m 0 t0 le_rfl ht0)
              (hint_m t0 t1 ht0 ht01)]
          ring
        -- Since m(u) ≥ d e^{-L(u)} ≥ d e^{-L(t1)} on [t0, t1], we get L(t1) - L(t0) ≥ d Δ e^{-L(t1)}
        have hL_ge : d * Δ * Real.exp (-L t1) ≤ L t1 - L t0 := by
          rw [hL_diff]
          have h1 := intervalIntegral.integral_mono_on ht01
            (intervalIntegrable_const (c := d * Real.exp (-L t1))) (hint_m t0 t1 ht0 ht01)
            (fun u hu => by
              rw [hκ_eq u (le_trans ht0 hu.1)]
              have hge1 : 1 ≤ Real.exp (2 * κ u) := Real.one_le_exp (by linarith [hκ_nn u (le_trans ht0 hu.1)])
              have he : Real.exp (-L t1) ≤ Real.exp (-L u) :=
                Real.exp_le_exp.mpr (neg_le_neg (hL_mono (le_trans ht0 hu.1) (le_trans ht0 ht01) hu.2))
              have h1 : d * Real.exp (-L t1) ≤ d * Real.exp (-L u) :=
                mul_le_mul_of_nonneg_left he hd.le
              have h2 : d * Real.exp (-L u) ≤ d * Real.exp (-L u) * Real.exp (2 * κ u) :=
                le_mul_of_one_le_right (by positivity) hge1
              linarith)
          rw [intervalIntegral.integral_const, smul_eq_mul, hw] at h1
          linarith
        have hmul_e1 : d * Δ ≤ Real.exp (L t1) * (L t1 - L t0) := by
          have h1 := mul_le_mul_of_nonneg_left hL_ge (Real.exp_pos (L t1)).le
          have h2 : Real.exp (L t1) * (d * Δ * Real.exp (-L t1)) = d * Δ := by
            rw [mul_comm (Real.exp (L t1)), mul_assoc, ← Real.exp_add, neg_add_cancel,
              Real.exp_zero, mul_one]
          linarith
        -- By convexity of exp, Real.exp (L t0) * (L t1 - L t0) ≤ Real.exp (L t1) - Real.exp (L t0)
        have hconv : Real.exp (L t0) * (L t1 - L t0) ≤ Real.exp (L t1) - Real.exp (L t0) := by
          have h1 : 1 + (L t1 - L t0) ≤ Real.exp (L t1 - L t0) := by
            linarith [Real.add_one_le_exp (L t1 - L t0)]
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (L t0)).le
          have h3 : Real.exp (L t0) * Real.exp (L t1 - L t0) = Real.exp (L t1) := by
            rw [← Real.exp_add]; ring_nf
          linarith
        have hL_le_m0 : L t1 - L t0 ≤ Δ * m 0 := by
          rw [hL_diff]
          have h1 := intervalIntegral.integral_mono_on ht01 (hint_m t0 t1 ht0 ht01)
            (intervalIntegrable_const (c := m 0))
            (fun u hu => hm_anti (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
              (le_trans ht0 hu.1) (le_trans ht0 hu.1))
          rw [intervalIntegral.integral_const, smul_eq_mul, hw] at h1
          exact h1
        have hdiff_exp : 0 ≤ Real.exp (L t1) - Real.exp (L t0) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (hL_mono ht0 (le_trans ht0 ht01) ht01))
        nlinarith
      have hsum := Finset.sum_le_sum hcell
      have htel : ∑ j ∈ Finset.range K,
          (Real.exp (L (((j + 1 : ℕ) : ℝ) * Δ)) - Real.exp (L ((j : ℝ) * Δ))) =
          Real.exp (L t) - 1 := by
        have h := Finset.sum_range_sub (fun j => Real.exp (L ((j : ℝ) * Δ))) K
        rw [Nat.cast_zero, zero_mul, hL0, Real.exp_zero, hKeq] at h
        exact h
      have hlhs : ∑ _j ∈ Finset.range K, d * Δ = d * t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (K : ℝ) * (d * Δ) = d * ((K : ℝ) * Δ) := by ring
          _ = d * t := by rw [hKeq]
      have hrhs : ∑ j ∈ Finset.range K,
          ((Real.exp (L (((j + 1 : ℕ) : ℝ) * Δ)) - Real.exp (L ((j : ℝ) * Δ))) +
            Δ * m 0 * (Real.exp (L (((j + 1 : ℕ) : ℝ) * Δ)) - Real.exp (L ((j : ℝ) * Δ)))) =
          (Real.exp (L t) - 1) + Δ * m 0 * (Real.exp (L t) - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel]
      rw [hlhs, hrhs] at hsum
      exact hsum
    have hlim : Tendsto (fun K : ℕ => (Real.exp (L t) - 1) +
        (t / (K : ℝ)) * m 0 * (Real.exp (L t) - 1)) atTop (𝓝 (Real.exp (L t) - 1)) := by
      have h0 : Tendsto (fun K : ℕ => t / (K : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add ((h0.mul_const (m 0)).mul_const (Real.exp (L t) - 1))
    have hge := ge_of_tendsto hlim (by
      filter_upwards [eventually_gt_atTop 0] with K hK
      exact hstep K hK)
    linarith
  have h1dt : 0 < 1 + d * t := by positivity
  have hL_ge : Real.log (1 + d * t) ≤ L t := by
    have h := Real.log_le_log h1dt hexp_ge
    rwa [Real.log_exp] at h
  refine ⟨hL_ge, ?_⟩
  rw [hκ_eq t ht.le, Real.exp_neg]
  have hinv : (Real.exp (L t))⁻¹ ≤ (1 + d * t)⁻¹ := inv_anti₀ h1dt hexp_ge
  have h1 : d * (Real.exp (L t))⁻¹ * Real.exp (2 * κ t) ≤
      d * (1 + d * t)⁻¹ * Real.exp (2 * κ t) := by
    have hpos : 0 ≤ d * Real.exp (2 * κ t) := by positivity
    nlinarith
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1

/-- **Lemma 5(iii)**:
1. `L(t)² / t + d e^{-L(t)} ≤ k` for all `t > 0` (by Cauchy–Schwarz + Lemma 4);
2. Under `d_min ≤ d` and `k ≤ k_max`, if `L⁺ > 0` satisfies `(L⁺)² / t + d_min e^{-L⁺} > k_max`,
   then `L(s) < L⁺` for all `0 ≤ s ≤ t`. -/
theorem lemma_5_part3 {m L : ℝ → ℝ} {t d k : ℝ} (ht : 0 < t)
    (hm_anti : AntitoneOn m (Set.Ici 0)) (hm_nn : ∀ s, 0 ≤ s → 0 ≤ m s)
    (hL_def : ∀ s, 0 ≤ s → L s = ∫ u in (0 : ℝ)..s, m u)
    (htim : (∫ u in (0 : ℝ)..t, m u ^ 2) + d * Real.exp (-L t) ≤ k)
    (hd_le_k : d ≤ k) :
    (L t ^ 2 / t + d * Real.exp (-L t) ≤ k) ∧
    ∀ {dMin kMax Lplus : ℝ}, 0 < dMin → dMin ≤ d → k ≤ kMax → 0 < Lplus →
      kMax < Lplus ^ 2 / t + dMin * Real.exp (-Lplus) →
      ∀ s : ℝ, 0 ≤ s → s ≤ t → L s < Lplus := by
  have hint_m : IntervalIntegrable m volume 0 t :=
    (hm_anti.mono fun u hu => by simp only [Set.uIcc_of_le ht.le, Set.mem_Icc] at hu; exact hu.1).intervalIntegrable
  have hint_m2 : IntervalIntegrable (fun u => m u ^ 2) volume 0 t := by
    have hm2_anti : AntitoneOn (fun u => m u ^ 2) (Set.Ici 0) := fun a ha b hb hab => by
      have := hm_anti ha hb hab; have := hm_nn b hb; nlinarith
    exact (hm2_anti.mono fun u hu => by simp only [Set.uIcc_of_le ht.le, Set.mem_Icc] at hu; exact hu.1).intervalIntegrable
  -- Cauchy–Schwarz: (∫₀ᵗ m)² ≤ t * ∫₀ᵗ m²
  have hcs : L t ^ 2 / t ≤ ∫ u in (0 : ℝ)..t, m u ^ 2 := by
    rw [div_le_iff₀ ht]
    -- Use ∫₀ᵗ (m u - L t / t)² du ≥ 0!
    set c := L t / t
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, (m u - c) ^ 2 :=
      intervalIntegral.integral_nonneg ht.le fun u _ => sq_nonneg _
    have hexp : (fun u => (m u - c) ^ 2) = fun u => (m u ^ 2 - 2 * c * m u) + c ^ 2 := by
      funext u; ring
    rw [hexp, intervalIntegral.integral_add (hint_m2.sub (hint_m.const_mul (2 * c)))
      (intervalIntegrable_const (c := c ^ 2)),
      intervalIntegral.integral_sub hint_m2 (hint_m.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, ← hL_def t ht.le] at hnn
    have hc2t : t * c ^ 2 = L t ^ 2 / t := by dsimp [c]; field_simp [ht.ne']
    have h2 : 2 * c * L t = 2 * (L t ^ 2 / t) := by dsimp [c]; ring
    rw [h2, hc2t] at hnn
    have h1 : L t ^ 2 / t ≤ ∫ u in (0 : ℝ)..t, m u ^ 2 := by linarith
    exact (div_le_iff₀ ht).mp h1
  have hbound : L t ^ 2 / t + d * Real.exp (-L t) ≤ k := by linarith
  refine ⟨hbound, fun {dMin kMax Lplus} hdMin hd_le hk_le hLp_pos hLp_gt s hs0 hst => ?_⟩
  -- Monotonicity of L: L s ≤ L t
  have hL_le_Lt : L s ≤ L t := by
    rw [hL_def s hs0, hL_def t ht.le]
    have h1 : IntervalIntegrable m volume 0 s :=
      (hm_anti.mono fun u hu => by simp only [Set.uIcc_of_le hs0, Set.mem_Icc] at hu; exact hu.1).intervalIntegrable
    have h2 : IntervalIntegrable m volume s t :=
      (hm_anti.mono fun u hu => by simp only [Set.uIcc_of_le hst, Set.mem_Icc] at hu; exact le_trans hs0 hu.1).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hnn : 0 ≤ ∫ u in s..t, m u :=
      intervalIntegral.integral_nonneg hst fun u hu => hm_nn u (le_trans hs0 hu.1)
    linarith
  -- Convexity contradiction: if L t ≥ Lplus, then φ(Lplus) ≤ max(φ(0), φ(L t)) ≤ kMax
  suffices hLt_lt : L t < Lplus from lt_of_le_of_lt hL_le_Lt hLt_lt
  by_contra hnot
  push Not at hnot
  have hLt_pos : 0 < L t := lt_of_lt_of_le hLp_pos hnot
  set θ := Lplus / L t
  have hθ0 : 0 ≤ θ := div_nonneg hLp_pos.le hLt_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hLt_pos).mpr hnot
  have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  -- Convexity of x ↦ x² / t + dMin * exp(-x) on ℝ
  have hconv_sq : Lplus ^ 2 / t ≤ θ * (L t ^ 2 / t) := by
    have hLp_eq : Lplus = θ * L t := (div_mul_cancel₀ Lplus hLt_pos.ne').symm
    rw [hLp_eq]
    have : (θ * L t) ^ 2 / t - θ * (L t ^ 2 / t) = -(θ * (1 - θ) * L t ^ 2 / t) := by ring
    have hnn : 0 ≤ θ * (1 - θ) * L t ^ 2 / t := by positivity
    linarith
  have hconv_exp : Real.exp (-Lplus) ≤ θ * Real.exp (-L t) + (1 - θ) * Real.exp (-0) := by
    have hLp_eq : -Lplus = θ * (-L t) + (1 - θ) * (-0) := by
      have : Lplus = θ * L t := (div_mul_cancel₀ Lplus hLt_pos.ne').symm
      linarith
    rw [hLp_eq]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hθ0 h1mθ (by ring)
  have hφ_Lt : L t ^ 2 / t + dMin * Real.exp (-L t) ≤ kMax := by
    have he : dMin * Real.exp (-L t) ≤ d * Real.exp (-L t) :=
      mul_le_mul_of_nonneg_right hd_le (Real.exp_pos _).le
    linarith
  have hφ_0 : dMin * Real.exp (-0) ≤ kMax := by
    simp only [neg_zero, Real.exp_zero, mul_one]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hφ_Lt hθ0
  have h2 := mul_le_mul_of_nonneg_left hφ_0 h1mθ
  have h3 := mul_le_mul_of_nonneg_left hconv_exp hdMin.le
  linarith

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
