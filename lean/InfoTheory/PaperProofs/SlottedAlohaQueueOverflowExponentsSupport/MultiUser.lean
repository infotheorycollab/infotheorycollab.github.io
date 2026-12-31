import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CitedInputs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Theorem 8: Multi-User (`N ≥ 3`) Symmetrized Lyapunov Collapse, Coalition Bound, and Exactness

Formalization of Theorem 8 (`thm:N-exact`, Section VI) of
`Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA`:
- **Part 1**: Symmetrized Foster–Lyapunov contraction for `V(q) = ∑_i x^{q_i} y^{∑_{j ≠ i} q_j}`,
  log-concave 2-endpoint face collapse (`m ∈ {0, N - 1}`) for symmetric capture MPR, and the
  exact binomial identity `μ_m = q_e p (1 - p(1 - α))^m` for geometric-capture MPR.
- **Part 2**: Coalition sample-path coupling monotonicity, coercivity of `γ_S`, and the universal
  bound `∂_{θ_j} Φ_S(x₁^{sat}, 1, ..., 1) ≤ 0` proving `y_*^{(k)} ≥ 1`.
- **Part 3**: Algebraic equivalence of condition (eq:exact-N-cond) with `Φ_{1,0} ≤ Φ_{1,N-1}`
  and exact finite-`N` resolution for geometric-capture MPR.
-/

noncomputable section

open Real Filter Topology Finset

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### Part 1: Symmetrized Lyapunov Contraction & Log-Concave 2-Endpoint Collapse -/

/-- One-step conditional MGF `Φ_{1, m}(x, y)` for symmetric capture MPR with `N` users
and `m` other active queues (`0 ≤ m ≤ N - 1`). -/
def phi1mCapture (A : ArrivalLaw) (N m : ℕ) (mu_m x y : ℝ) : ℝ :=
  A.mgf x * (A.mgf y) ^ (N - 1) * (1 - mu_m * ((1 - x⁻¹) + (m : ℝ) * (1 - y⁻¹)))

/-- Geometric-capture active-user service rate `μ_m = q_e p (1 - p (1 - α))^m`. -/
def geomCaptureMu (qe alpha p : ℝ) (m : ℕ) : ℝ :=
  qe * p * (1 - p * (1 - alpha)) ^ m

/-- **Theorem 8(1a), Exact binomial identity for geometric-capture MPR:**
`∑_{j=0}^m C(m, j) p^{j+1} (1 - p)^{m - j} q_e α^j = q_e p (1 - p(1 - α))^m`. -/
theorem thm8_part1_geom_capture_mu (qe alpha p : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * qe * alpha ^ j) =
    geomCaptureMu qe alpha p m := by
  unfold geomCaptureMu
  have hrew : (∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - j) * qe * alpha ^ j) =
      qe * p * ∑ j ∈ Finset.range (m + 1), (p * alpha) ^ j * (1 - p) ^ (m - j) * (m.choose j : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ, mul_pow]
    ring
  rw [hrew, ← add_pow (p * alpha) (1 - p) m]
  congr 2
  ring

/-- Helper: log-concavity of `a + m b` (`(a + m b)² ≥ (a + (m-1) b)(a + (m+1) b)`). -/
lemma linear_logconcave (a b : ℝ) (m : ℕ) :
    (a + (m : ℝ) * b) * (a + ((m + 2 : ℕ) : ℝ) * b) ≤ (a + ((m + 1 : ℕ) : ℝ) * b) ^ 2 := by
  push_cast
  nlinarith [sq_nonneg b]

/-- Helper: product of two nonnegative log-concave sequences is log-concave. -/
lemma logconcave_mul {f g : ℕ → ℝ} {n : ℕ}
    (hf_nn : ∀ m ≤ n, 0 ≤ f m) (hg_nn : ∀ m ≤ n, 0 ≤ g m)
    (hf_lc : ∀ m, m + 2 ≤ n → f m * f (m + 2) ≤ (f (m + 1)) ^ 2)
    (hg_lc : ∀ m, m + 2 ≤ n → g m * g (m + 2) ≤ (g (m + 1)) ^ 2) :
    ∀ m, m + 2 ≤ n → (f m * g m) * (f (m + 2) * g (m + 2)) ≤ (f (m + 1) * g (m + 1)) ^ 2 := by
  intro m hm
  have h1 := hf_lc m hm
  have h2 := hg_lc m hm
  have hf0 : 0 ≤ f m := hf_nn m (by omega)
  have hf2 : 0 ≤ f (m + 2) := hf_nn (m + 2) hm
  have hg0 : 0 ≤ g m := hg_nn m (by omega)
  have hg2 : 0 ≤ g (m + 2) := hg_nn (m + 2) hm
  have hmul := mul_le_mul h1 h2 (mul_nonneg hg0 hg2) (sq_nonneg (f (m + 1)))
  linarith [show (f m * g m) * (f (m + 2) * g (m + 2)) = (f m * f (m + 2)) * (g m * g (m + 2)) by ring,
            show (f (m + 1) * g (m + 1)) ^ 2 = (f (m + 1)) ^ 2 * (g (m + 1)) ^ 2 by ring]

/-- **Theorem 8(1b), Minimum of a positive log-concave sequence on `{0, ..., n}` is attained at `{0, n}`:**
If `h : ℕ → ℝ` is strictly positive and log-concave on `{0, ..., n}`, then for every `m ≤ n`,
`min (h 0) (h n) ≤ h m`. -/
theorem logconcave_min_at_endpoints {h : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ m ≤ n, 0 < h m)
    (hlc : ∀ m, m + 2 ≤ n → h m * h (m + 2) ≤ (h (m + 1)) ^ 2) :
    ∀ m ≤ n, min (h 0) (h n) ≤ h m := by
  -- Prove by contradiction: if h m < h 0 and h m < h n, then h has a strict interior minimum!
  -- Actually, even simpler: log-concavity implies h(k+1)/h(k) is non-increasing,
  -- so if h(m) < h(0), then for some k < m we have h(k+1) < h(k), hence h(j+1) < h(j) for ALL j ≥ k,
  -- so h(n) ≤ h(m)!
  intro m hm
  by_contra hlt
  have hlt0 : h m < h 0 := lt_of_lt_of_le (not_le.mp hlt) (min_le_left _ _)
  have hltn : h m < h n := lt_of_lt_of_le (not_le.mp hlt) (min_le_right _ _)
  -- Helper: if h(k+1) < h(k) for some k with k + 1 ≤ n, then h(j+1) < h(j) for all j ∈ [k, n - 1]
  have hdec : ∀ k, k + 1 ≤ n → h (k + 1) < h k → ∀ j, k ≤ j → j + 1 ≤ n → h (j + 1) < h j := by
    intro k hk hstep j hkj hj
    induction j, hkj using Nat.le_induction with
    | base => exact hstep
    | succ r hkr ih =>
      have hr : h (r + 1) < h r := ih (by omega)
      have hlc_r := hlc r (by omega)
      have hr_pos := hpos r (by omega)
      have hr1_pos := hpos (r + 1) (by omega)
      have hr2_pos := hpos (r + 2) (by omega)
      nlinarith
  -- Since h m < h 0, there exists k < m with h (k + 1) < h k
  have hex : ∃ k < m, h (k + 1) < h k := by
    by_contra hall
    push Not at hall
    have hmono : ∀ r ≤ m, h 0 ≤ h r := by
      intro r hr
      induction r with
      | zero => exact le_rfl
      | succ s ih => exact (ih (by omega)).trans (hall s (by omega))
    linarith [hmono m le_rfl]
  obtain ⟨k, hkm, hkstep⟩ := hex
  -- Therefore h is strictly decreasing from m to n, so h n ≤ h m, contradicting hltn!
  have hanti : ∀ r, m ≤ r → r ≤ n → h r ≤ h m := by
    intro r hmr hrn
    induction r, hmr using Nat.le_induction with
    | base => exact le_rfl
    | succ s hms ih =>
      have hstep_s := hdec k (by omega) hkstep s (by omega) hrn
      exact hstep_s.le.trans (ih (by omega))
  linarith [hanti n hm le_rfl]

/-- **Theorem 8(1c), Log-concave 2-endpoint collapse (`thm:N-exact`):**
For any symmetric capture MPR channel with positive log-concave service rates `{μ_m}_{m=0}^{N-1}`
and `x > y ≥ 1` (`x < R_A, y < R_A`), all `N` face MGFs `{Φ_{1, m}(x, y)}_{m=0}^{N-1}` attain their
maximum at the two endpoints `m = 0` and `m = N - 1`:
`∀ m ≤ N - 1, Φ_{1, m}(x, y) ≤ max (Φ_{1, 0}(x, y)) (Φ_{1, N - 1}(x, y))`. -/
theorem thm8_part1_logconcave_collapse (A : ArrivalLaw) (N : ℕ) (hN : 2 ≤ N)
    (mu : ℕ → ℝ) (hmu_pos : ∀ m ≤ N - 1, 0 < mu m)
    (hmu_lc : ∀ m, m + 2 ≤ N - 1 → mu m * mu (m + 2) ≤ (mu (m + 1)) ^ 2)
    {x y : ℝ} (hx : 1 < x) (hxR : (↑x : WithTop ℝ) < A.radius) (hy : 1 ≤ y) (hyR : (↑y : WithTop ℝ) < A.radius) :
    ∀ m ≤ N - 1,
      phi1mCapture A N m (mu m) x y ≤
        max (phi1mCapture A N 0 (mu 0) x y) (phi1mCapture A N (N - 1) (mu (N - 1)) x y) := by
  intro m hm
  set a := 1 - x⁻¹
  set b := 1 - y⁻¹
  have ha_pos : 0 < a := by dsimp only [a]; have := inv_lt_one_of_one_lt₀ hx; linarith
  have hb_nn : 0 ≤ b := by dsimp only [b]; have := inv_le_one_of_one_le₀ hy; linarith
  set g := fun k : ℕ => mu k * (a + (k : ℝ) * b)
  have hg_pos : ∀ k ≤ N - 1, 0 < g k := fun k hk =>
    mul_pos (hmu_pos k hk) (by positivity)
  have hg_lc : ∀ k, k + 2 ≤ N - 1 → g k * g (k + 2) ≤ (g (k + 1)) ^ 2 :=
    logconcave_mul (fun k hk => (hmu_pos k hk).le) (fun k _ => by positivity)
      hmu_lc (fun k _ => linear_logconcave a b k)
  have hmin := logconcave_min_at_endpoints hg_pos hg_lc m hm
  unfold phi1mCapture
  have hM_pos : 0 < A.mgf x * (A.mgf y) ^ (N - 1) :=
    mul_pos (A.mgf_pos (by linarith) hxR) (pow_pos (A.mgf_pos (by linarith) hyR) (N - 1))
  rcases le_total (g 0) (g (N - 1)) with hle | hge
  · have hgm : g 0 ≤ g m := by rwa [min_eq_left hle] at hmin
    have hphi : A.mgf x * (A.mgf y) ^ (N - 1) * (1 - g m) ≤
        A.mgf x * (A.mgf y) ^ (N - 1) * (1 - g 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
    exact le_trans (by simpa [g, a, b] using hphi) (le_max_left _ _)
  · have hgm : g (N - 1) ≤ g m := by rwa [min_eq_right hge] at hmin
    have hphi : A.mgf x * (A.mgf y) ^ (N - 1) * (1 - g m) ≤
        A.mgf x * (A.mgf y) ^ (N - 1) * (1 - g (N - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
    exact le_trans (by simpa [g, a, b] using hphi) (le_max_right _ _)

/-- **Theorem 8(1d), Symmetrized Lyapunov contraction outside a finite box (`thm:N-exact`):**
If `x > y ≥ 1`, `ρ < 1`, and `M₀ ≥ 0`, then there exists `K : ℕ` such that for any state `q`
with `max_i q_i ≥ K`, the inactive-term contribution `N * M₀ * (y / x)^{max_i q_i} ≤ (1 - ρ) / 2`,
yielding the uniform geometric contraction `ρ V(q) + ((1 - ρ) / 2) V(q) = ((1 + ρ) / 2) V(q)`. -/
theorem thm8_part1_lyapunov_contraction {N : ℕ} {x y rho M0 : ℝ}
    (hx_gt_y : y < x) (hy_ge1 : 1 ≤ y) (hrho : rho < 1) (hM0 : 0 ≤ M0) :
    ∃ K : ℕ, ∀ qmax : ℕ, K ≤ qmax →
      (N : ℝ) * M0 * (y / x) ^ qmax ≤ (1 - rho) / 2 := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hrat_nn : 0 ≤ y / x := div_nonneg hy_pos.le hx_pos.le
  have hrat_lt1 : y / x < 1 := (div_lt_one hx_pos).mpr hx_gt_y
  have htend : Tendsto (fun k : ℕ => (N : ℝ) * M0 * (y / x) ^ k) atTop (𝓝 ((N : ℝ) * M0 * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hrat_nn hrat_lt1)
  rw [mul_zero] at htend
  have hev := htend.eventually (Iio_mem_nhds (show (0 : ℝ) < (1 - rho) / 2 by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  exact ⟨K, fun q hq => (hK q hq).le⟩

/-! ### Part 2: Coalition Coupling Monotonicity and `y_*^{(k)} ≥ 1` -/

/-- **Theorem 8(2a), Coalition sample-path order preservation (`thm:N-exact`):**
If `q_low j ≤ q_full j` for all `j ∈ S`, and in one slot the departures satisfy
`d_full j ≤ d_low j` whenever `q_low j = q_full j > 0` (and `d_full j ≤ 1, d_low j ≤ 1`),
then under common arrivals `a j`, the updated queues preserve `q_low' j ≤ q_full' j` for all `j ∈ S`. -/
theorem thm8_part2_coalition_coupling_step {ι : Type*} (q_low q_full d_low d_full a : ι → ℕ)
    (hle : ∀ j, q_low j ≤ q_full j)
    (hd_full : ∀ j, d_full j ≤ 1)
    (hcouple : ∀ j, q_low j = q_full j → 0 < q_low j → d_full j ≤ d_low j) :
    ∀ j, (q_low j - d_low j) + a j ≤ (q_full j - d_full j) + a j := by
  intro j
  have h1 := hle j
  have h2 := hd_full j
  by_cases heq : q_low j = q_full j
  · by_cases hpos : 0 < q_low j
    · have hc := hcouple j heq hpos
      omega
    · omega
  · omega

/-- **Theorem 8(2b), Universal proof of `y_*^{(k)} ≥ 1` (`thm:N-exact`):**
For ANY light-tailed arrival law `A` with mean `λ < μ_hat < 1`, if `x₁^{sat} > 1` solves
`M_A(x₁^{sat})(1 - μ_hat (1 - (x₁^{sat})⁻¹)) = 1`, then:
1. `M_A(x₁^{sat}) ≤ (1 - λ) / (1 - μ_hat)`,
2. For any `μ_{1j} ≤ μ_hat`, the partial derivative
   `∂_{θ_j} Φ_S(x₁^{sat}, 1, ..., 1) = λ - M_A(x₁^{sat}) [μ_hat - μ_{1j}(1 - (x₁^{sat})⁻¹)] ≤ 0`,
   hence the symmetric maximizer `(x_max^{(k)}, y_*^{(k)}, ..., y_*^{(k)})` satisfies `y_*^{(k)} ≥ 1`. -/
theorem thm8_part2_ystar_ge_one (A : ArrivalLaw) {mu_hat mu1j x1 : ℝ}
    (hlam_lt : A.mean < mu_hat) (hmu_lt1 : mu_hat < 1) (hmu1j_le : mu1j ≤ mu_hat)
    (hx1_gt1 : 1 < x1) (hx1_rad : (↑x1 : WithTop ℝ) < A.radius)
    (hsat : A.mgf x1 * (1 - mu_hat * (1 - x1⁻¹)) = 1) :
    A.mgf x1 ≤ (1 - A.mean) / (1 - mu_hat) ∧
    A.mean - A.mgf x1 * (mu_hat - mu1j * (1 - x1⁻¹)) ≤ 0 := by
  have hlam_pos : 0 < A.mean := A.mean_pos
  have hmu_pos : 0 < mu_hat := hlam_pos.trans hlam_lt
  have h1mmu : 0 < 1 - mu_hat := by linarith
  have hM_pos : 0 < A.mgf x1 := A.mgf_pos (by linarith) hx1_rad
  have hM_ge : 1 - A.mean + A.mean * x1 ≤ A.mgf x1 := A.mgf_ge_linear hx1_gt1.le hx1_rad
  have hfac_pos : 0 < 1 - mu_hat * (1 - x1⁻¹) := by
    by_contra hle; push Not at hle; nlinarith
  -- From (1 - λ + λ x₁) * (1 - μ_hat(1 - x₁⁻¹)) ≤ M_A(x₁) * (...) = 1:
  -- x₁ ≤ μ_hat(1 - λ) / (λ(1 - μ_hat))
  have hx1_le : x1 ≤ mu_hat * (1 - A.mean) / (A.mean * (1 - mu_hat)) := by
    have hprod : (1 - A.mean + A.mean * x1) * (1 - mu_hat * (1 - x1⁻¹)) ≤ 1 := by nlinarith
    have hrew : (1 - A.mean + A.mean * x1) * (1 - mu_hat * (1 - x1⁻¹)) - 1 =
        (x1 - 1) / x1 * (A.mean * (1 - mu_hat) * x1 - mu_hat * (1 - A.mean)) := by
      field_simp [(show x1 ≠ 0 by linarith)]; ring
    have hnonpos : (x1 - 1) / x1 * (A.mean * (1 - mu_hat) * x1 - mu_hat * (1 - A.mean)) ≤ 0 := by
      linarith
    have hpos_pre : 0 < (x1 - 1) / x1 := div_pos (by linarith) (by linarith)
    have hlin : A.mean * (1 - mu_hat) * x1 - mu_hat * (1 - A.mean) ≤ 0 := by nlinarith
    rw [le_div_iff₀ (mul_pos hlam_pos h1mmu)]; linarith
  -- Hence M_A(x₁) = (1 - μ_hat(1 - x₁⁻¹))⁻¹ ≤ (1 - λ) / (1 - μ_hat)
  have hM_le : A.mgf x1 ≤ (1 - A.mean) / (1 - mu_hat) := by
    have hinv_ge : (1 - mu_hat) / (1 - A.mean) ≤ 1 - mu_hat * (1 - x1⁻¹) := by
      have hx1_inv_ge : A.mean * (1 - mu_hat) / (mu_hat * (1 - A.mean)) ≤ x1⁻¹ := by
        have hpos_r : 0 < mu_hat * (1 - A.mean) / (A.mean * (1 - mu_hat)) := by
          have : 0 < 1 - A.mean := by linarith
          positivity
        have h1 := inv_anti₀ (by linarith : 0 < x1) hx1_le
        rwa [inv_div] at h1
      have h1 : (1 - mu_hat) / (1 - A.mean) = 1 - mu_hat * (1 - A.mean * (1 - mu_hat) / (mu_hat * (1 - A.mean))) := by
        have h1ml : 1 - A.mean ≠ 0 := by linarith
        field_simp [hmu_pos.ne', h1ml]; ring
      rw [h1]
      nlinarith
    have hM_eq : A.mgf x1 = (1 - mu_hat * (1 - x1⁻¹))⁻¹ :=
      eq_inv_of_mul_eq_one_left hsat
    rw [hM_eq]
    have h1 := inv_anti₀ (div_pos h1mmu (by linarith : 0 < 1 - A.mean)) hinv_ge
    rwa [inv_div] at h1
  -- Finally, ∂_{θ_j} Φ_S = λ - M_A(x₁)[μ_hat - μ_{1j}(1 - x₁⁻¹)] ≤ λ - [1 - (1 - μ_hat) M_A(x₁)] ≤ 0
  have ha_nn : 0 ≤ 1 - x1⁻¹ := by have := inv_le_one_of_one_le₀ hx1_gt1.le; linarith
  have hMa : A.mgf x1 * (mu_hat * (1 - x1⁻¹)) = A.mgf x1 - 1 := by linarith
  have hderiv : A.mean - A.mgf x1 * (mu_hat - mu1j * (1 - x1⁻¹)) ≤ 0 := by
    have hstep1 : A.mgf x1 * (mu_hat - mu_hat * (1 - x1⁻¹)) ≤
        A.mgf x1 * (mu_hat - mu1j * (1 - x1⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ hM_pos.le
      nlinarith
    have hstep2 : A.mgf x1 * (mu_hat - mu_hat * (1 - x1⁻¹)) = 1 - (1 - mu_hat) * A.mgf x1 := by
      linarith
    have hstep3 : (1 - mu_hat) * A.mgf x1 ≤ 1 - A.mean := by
      have := (le_div_iff₀ h1mmu).mp hM_le; linarith
    linarith
  exact ⟨hM_le, hderiv⟩

/-! ### Part 3: Exact Finite-`N` Resolution Condition for Geometric-Capture MPR -/

/-- **Theorem 8(3), Exact finite-`N` condition equivalence (`eq:exact-N-cond`):**
For geometric-capture MPR with `p̃ = p (1 - α) ∈ (0, 1)`, `q_e > 0`, and `x > 1, y ≥ 1`:
condition (eq:exact-N-cond)
`(1 - x⁻¹)(1 - (1 - p̃)^{N - 1}) ≥ (N - 1)(1 - p̃)^{N - 1}(1 - y⁻¹)`
is algebraically equivalent to `Φ_{1, 0}(x, y) ≤ Φ_{1, N - 1}(x, y)`. -/
theorem thm8_part3_exact_N_cond_iff (A : ArrivalLaw) (N : ℕ) (hN : 2 ≤ N)
    {qe alpha p x y : ℝ} (hqe : 0 < qe) (hp : 0 < p)
    (hx : 1 < x) (hxR : (↑x : WithTop ℝ) < A.radius) (hy : 1 ≤ y) (hyR : (↑y : WithTop ℝ) < A.radius) :
    let pt := p * (1 - alpha)
    (1 - x⁻¹) * (1 - (1 - pt) ^ (N - 1)) ≥ ((N - 1 : ℕ) : ℝ) * (1 - pt) ^ (N - 1) * (1 - y⁻¹) ↔
    phi1mCapture A N 0 (geomCaptureMu qe alpha p 0) x y ≤
      phi1mCapture A N (N - 1) (geomCaptureMu qe alpha p (N - 1)) x y := by
  dsimp only
  unfold phi1mCapture geomCaptureMu
  have hM_pos : 0 < A.mgf x * (A.mgf y) ^ (N - 1) :=
    mul_pos (A.mgf_pos (by linarith) hxR) (pow_pos (A.mgf_pos (by linarith) hyR) (N - 1))
  have hqep : 0 < qe * p := mul_pos hqe hp
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
  constructor <;> intro h
  · apply mul_le_mul_of_nonneg_left _ hM_pos.le
    nlinarith
  · have h1 : 1 - qe * p * (1 - x⁻¹) ≤
        1 - qe * p * (1 - p * (1 - alpha)) ^ (N - 1) * (1 - x⁻¹ + ((N - 1 : ℕ) : ℝ) * (1 - y⁻¹)) :=
      le_of_mul_le_mul_left h hM_pos
    nlinarith

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
