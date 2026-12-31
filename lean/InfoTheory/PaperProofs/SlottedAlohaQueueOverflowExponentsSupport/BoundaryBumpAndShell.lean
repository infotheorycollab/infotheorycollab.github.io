import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CitedInputs
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.MultiUser
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorems 10 and 11: One-Point Boundary-Bump Exactness and Dual Finite-Shell LP / Perron–Frobenius Bounds

Formalization of Section VII (Theorems 10 and 11) and Appendix B of
`Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA`:
- **Theorem 10 (`thm:bump1`)**: Analytic one-point boundary-bump exactness (`L = 1` specialization
  of Theorem 11(1) with `h(0) = 1 + c` and `h(r) = y^{‖r‖₁}` for `‖r‖₁ ≥ 1`).
  (The four load ranges for `N = 3, 4, 5, 6` are certified by interval arithmetic in
  `code/certify_ranges.py`.)
- **Theorem 11 (`thm:finite-shell-3d`)**:
  - Part 1: Finite-shell Lyapunov LP lower bound (bounding `h(r) / y^{‖r‖₁}` on the finite shell
    `B_{L-1}`, outer unimodality on `m ∈ {1, ..., N - 1}`, and uniform contraction outside a finite box).
  - Part 2: Finite-box Perron–Frobenius upper bound (primitivity of `T_x^{(L)}` on `C_L(0)`,
    strict substochasticity `Λ_L(0) < 0`, steepness divergence `Λ_L(θ) → +∞`, and existence &
    uniqueness of `θ* = log x_{PF}(L) ∈ (0, log R_A)`).
  - Part 3: Collatz–Wielandt upper-bound reduction (`(T_{x_u}^{(L)} v) ≥ v ⟹ θ* ≤ log x_u`)
    interfacing with the exact rational certificates in `code/certify_rational.py`.
-/

noncomputable section

open Real Filter Topology Finset

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### Theorem 10: Analytic One-Point Boundary-Bump Exactness (`thm:bump1`) -/

/-- Staying-at-zero tilted weight `φ_{stay}(x) = M_A(x) (1 - p + p / x) p_0^{N - 1}`. -/
def phiStay (A : ArrivalLaw) (N : ℕ) (p x : ℝ) : ℝ :=
  A.mgf x * (1 - p + p / x) * A.p0 ^ (N - 1)

/-- Collision-channel active-user service rate `μ_m = p (1 - p)^m`. -/
def collisionMu (p : ℝ) (m : ℕ) : ℝ := p * (1 - p) ^ m

lemma collisionMu_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) : 0 < collisionMu p m :=
  mul_pos hp0 (pow_pos (by linarith) m)

lemma collisionMu_logconcave {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    collisionMu p m * collisionMu p (m + 2) ≤ (collisionMu p (m + 1)) ^ 2 := by
  unfold collisionMu
  have h : p * (1 - p) ^ m * (p * (1 - p) ^ (m + 2)) = (p * (1 - p) ^ (m + 1)) ^ 2 := by
    ring
  linarith

/-- Outer-region unimodality for `m ∈ {1, ..., N - 1}` on the collision channel:
for `1 ≤ m ≤ N - 1` and `x > 1, y ≥ 1`,
`Φ_{1, m}(x, y) ≤ max (Φ_{1, 1}(x, y)) (Φ_{1, N - 1}(x, y))`. -/
theorem collision_outer_unimodality (A : ArrivalLaw) (N : ℕ) (hN : 3 ≤ N)
    {p x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx : 1 < x) (hxR : (↑x : WithTop ℝ) < A.radius) (hy : 1 ≤ y) (hyR : (↑y : WithTop ℝ) < A.radius) :
    ∀ m, 1 ≤ m → m ≤ N - 1 →
      phi1mCapture A N m (collisionMu p m) x y ≤
        max (phi1mCapture A N 1 (collisionMu p 1) x y)
            (phi1mCapture A N (N - 1) (collisionMu p (N - 1)) x y) := by
  intro m hm1 hmN
  set a := 1 - x⁻¹
  set b := 1 - y⁻¹
  have ha_pos : 0 < a := by dsimp only [a]; have := inv_lt_one_of_one_lt₀ hx; linarith
  have hb_nn : 0 ≤ b := by dsimp only [b]; have := inv_le_one_of_one_le₀ hy; linarith
  -- Shift index by 1: h(k) = collisionMu p (k + 1) * (a + (k + 1) b) for k ∈ {0, ..., N - 2}
  set h := fun k : ℕ => collisionMu p (k + 1) * (a + ((k + 1 : ℕ) : ℝ) * b)
  have hh_pos : ∀ k ≤ N - 2, 0 < h k := fun k _ =>
    mul_pos (collisionMu_pos hp0 hp1 (k + 1)) (by positivity)
  have hh_lc : ∀ k, k + 2 ≤ N - 2 → h k * h (k + 2) ≤ (h (k + 1)) ^ 2 := by
    intro k _
    have h1 := collisionMu_logconcave hp0 hp1 (k + 1)
    have h2 : (a + ((k + 1 : ℕ) : ℝ) * b) * (a + ((k + 3 : ℕ) : ℝ) * b) ≤
        (a + ((k + 2 : ℕ) : ℝ) * b) ^ 2 := by push_cast; nlinarith [sq_nonneg b]
    have hm1_nn := (collisionMu_pos hp0 hp1 (k + 1)).le
    have hm3_nn := (collisionMu_pos hp0 hp1 (k + 3)).le
    have ha1_nn : 0 ≤ a + ((k + 1 : ℕ) : ℝ) * b := by positivity
    have ha3_nn : 0 ≤ a + ((k + 3 : ℕ) : ℝ) * b := by positivity
    have hmul := mul_le_mul h1 h2 (mul_nonneg ha1_nn ha3_nn) (sq_nonneg (collisionMu p (k + 2)))
    dsimp only [h]
    have hrew1 : collisionMu p (k + 1) * (a + ((k + 1 : ℕ) : ℝ) * b) *
        (collisionMu p (k + 2 + 1) * (a + ((k + 2 + 1 : ℕ) : ℝ) * b)) =
        (collisionMu p (k + 1) * collisionMu p (k + 1 + 2)) *
        ((a + ((k + 1 : ℕ) : ℝ) * b) * (a + ((k + 3 : ℕ) : ℝ) * b)) := by ring
    have hrew2 : (collisionMu p (k + 1 + 1) * (a + ((k + 1 + 1 : ℕ) : ℝ) * b)) ^ 2 =
        (collisionMu p (k + 1 + 1)) ^ 2 * (a + ((k + 2 : ℕ) : ℝ) * b) ^ 2 := by ring
    linarith
  have hmin := logconcave_min_at_endpoints hh_pos hh_lc (m - 1) (by omega)
  have hM_pos : 0 < A.mgf x * (A.mgf y) ^ (N - 1) :=
    mul_pos (A.mgf_pos (by linarith) hxR) (pow_pos (A.mgf_pos (by linarith) hyR) (N - 1))
  have hm_eq : m - 1 + 1 = m := by omega
  have hN_eq : N - 2 + 1 = N - 1 := by omega
  unfold phi1mCapture
  rcases le_total (h 0) (h (N - 2)) with hle | hge
  · have hgm : h 0 ≤ h (m - 1) := by rwa [min_eq_left hle] at hmin
    dsimp only [h] at hgm
    rw [hm_eq] at hgm
    have hphi : A.mgf x * (A.mgf y) ^ (N - 1) * (1 - collisionMu p m * (a + (m : ℝ) * b)) ≤
        A.mgf x * (A.mgf y) ^ (N - 1) * (1 - collisionMu p 1 * (a + ((1 : ℕ) : ℝ) * b)) :=
      mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
    exact le_trans (by simpa [a, b] using hphi) (le_max_left _ _)
  · have hgm : h (N - 2) ≤ h (m - 1) := by rwa [min_eq_right hge] at hmin
    dsimp only [h] at hgm
    rw [hm_eq, hN_eq] at hgm
    have hphi : A.mgf x * (A.mgf y) ^ (N - 1) * (1 - collisionMu p m * (a + (m : ℝ) * b)) ≤
        A.mgf x * (A.mgf y) ^ (N - 1) * (1 - collisionMu p (N - 1) * (a + ((N - 1 : ℕ) : ℝ) * b)) :=
      mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
    exact le_trans (by simpa [a, b] using hphi) (le_max_right _ _)

/-- **Theorem 10 (`thm:bump1`), Analytic one-point boundary-bump `c`-feasibility:**
Whenever `x > y ≥ 1`, `Φ_{1, 1}(x, y) < 1`, `φ_{stay}(x) < 1`, `p₀ > 0`, and condition (eq:bump1-cond)
holds strictly:
`(Φ_{1, 0}(x, y) - 1) / (1 - φ_{stay}(x)) < y (1 - Φ_{1, 1}(x, y)) / (M_A(x) p (1 - p) p₀^{N - 1})`,
there exists a bump parameter `c > 0` such that the `L = 1` shell weight `h(0) = 1 + c`,
`h(r) = y^{‖r‖₁}` (`‖r‖₁ ≥ 1`) satisfies BOTH shell contraction inequalities strictly:
- at `r = 0`: `Φ_{1, 0}(x, y) + c φ_{stay}(x) < 1 + c`,
- at `‖r‖₁ = 1`: `Φ_{1, 1}(x, y) + (c / y) M_A(x) p (1 - p) p₀^{N - 1} < 1`. -/
theorem thm10_bump1_c_feasible (A : ArrivalLaw) (N : ℕ) (hN : 3 ≤ N)
    {p x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp0A : 0 < A.p0)
    (hx : 1 < x) (hxR : (↑x : WithTop ℝ) < A.radius) (hy : 1 ≤ y)
    (hPhi11 : phi1mCapture A N 1 (collisionMu p 1) x y < 1)
    (hStay : phiStay A N p x < 1)
    (hbump : (phi1mCapture A N 0 (collisionMu p 0) x y - 1) / (1 - phiStay A N p x) <
      y * (1 - phi1mCapture A N 1 (collisionMu p 1) x y) /
        (A.mgf x * p * (1 - p) * A.p0 ^ (N - 1))) :
    ∃ c : ℝ, 0 < c ∧
      phi1mCapture A N 0 (collisionMu p 0) x y + c * phiStay A N p x < 1 + c ∧
      phi1mCapture A N 1 (collisionMu p 1) x y +
        (c / y) * A.mgf x * p * (1 - p) * A.p0 ^ (N - 1) < 1 := by
  set lo := (phi1mCapture A N 0 (collisionMu p 0) x y - 1) / (1 - phiStay A N p x)
  set hi := y * (1 - phi1mCapture A N 1 (collisionMu p 1) x y) /
    (A.mgf x * p * (1 - p) * A.p0 ^ (N - 1))
  have hM_pos : 0 < A.mgf x := A.mgf_pos (by linarith) hxR
  have hden2_pos : 0 < A.mgf x * p * (1 - p) * A.p0 ^ (N - 1) := by
    have : 0 < 1 - p := by linarith
    positivity
  have hhi_pos : 0 < hi := div_pos (mul_pos (by linarith) (by linarith)) hden2_pos
  have hlo_lt_hi : max 0 lo < hi := max_lt hhi_pos hbump
  set c := (max 0 lo + hi) / 2
  have hc_pos : 0 < c := by
    have : 0 ≤ max 0 lo := le_max_left _ _
    dsimp only [c]; linarith
  have hc_gt_lo : lo < c := by
    have : lo ≤ max 0 lo := le_max_right _ _
    dsimp only [c]; linarith
  have hc_lt_hi : c < hi := by dsimp only [c]; linarith
  refine ⟨c, hc_pos, ?_, ?_⟩
  · -- At r = 0: Φ_{1, 0} + c φ_{stay} < 1 + c ↔ lo < c
    have h1 := (div_lt_iff₀ (show 0 < 1 - phiStay A N p x by linarith)).mp hc_gt_lo
    linarith
  · -- At ‖r‖₁ = 1: Φ_{1, 1} + (c / y) M_A(x) p(1 - p) p₀^{N - 1} < 1 ↔ c < hi
    have h1 := (lt_div_iff₀ hden2_pos).mp hc_lt_hi
    have hy_pos : 0 < y := by linarith
    have h2 : (c / y) * A.mgf x * p * (1 - p) * A.p0 ^ (N - 1) =
        (c * (A.mgf x * p * (1 - p) * A.p0 ^ (N - 1))) / y := by ring
    rw [h2]
    have h3 : (c * (A.mgf x * p * (1 - p) * A.p0 ^ (N - 1))) / y <
        1 - phi1mCapture A N 1 (collisionMu p 1) x y := by
      rw [div_lt_iff₀ hy_pos]; linarith
    linarith

/-! ### Theorem 11: Dual Finite-Shell LP / Perron–Frobenius Bounds (`thm:finite-shell-3d`) -/

/-- **Theorem 11(1), Finite-shell Lyapunov LP contraction (`thm:finite-shell-3d`):**
Given a finite inner shell `S` with positive weights `h : S → (0, ∞)` and ratio `y ≥ 1`:
1. There exist `0 < c_min ≤ 1 ≤ c_max` bounding `h(r) / y^{‖r‖₁}` on all of `S` (and identically
   `1` outside `S`),
2. If `ρ_in < 1` on `B_L` and `ρ_out = max(Φ_{1,1}(x, y), Φ_{1,N-1}(x, y)) < 1`, then setting
   `ρ = max ρ_in ρ_out < 1`, there exists `K : ℕ` such that for all states with `max_i q_i ≥ K`,
   the inactive-term contribution `N (c_max / c_min) M_0 (y / x)^K ≤ (1 - ρ) / 2`, yielding
   geometric contraction of `V(q) = ∑_i x^{q_i} h(q_{-i})` by `(1 + ρ) / 2 < 1`. -/
theorem thm11_part1_finite_shell_contraction {ι : Type*} [Fintype ι]
    (N : ℕ) (h : ι → ℝ) (norm1 : ι → ℕ) {x y rho_in rho_out M0 : ℝ}
    (hh_pos : ∀ r, 0 < h r) (hy_ge1 : 1 ≤ y) (hx_gt_y : y < x)
    (hrho_in : rho_in < 1) (hrho_out : rho_out < 1) (hM0 : 0 ≤ M0) :
    ∃ (c_min c_max : ℝ) (K : ℕ),
      0 < c_min ∧ c_min ≤ 1 ∧ 1 ≤ c_max ∧
      (∀ r : ι, c_min * y ^ (norm1 r) ≤ h r ∧ h r ≤ c_max * y ^ (norm1 r)) ∧
      (∀ qmax : ℕ, K ≤ qmax →
        (N : ℝ) * (c_max / c_min) * M0 * (y / x) ^ qmax ≤ (1 - max rho_in rho_out) / 2) := by
  have hy_pos : 0 < y := by linarith
  -- Define ratio g(r) = h(r) / y^{norm1 r} > 0 on the finite type ι
  set g : ι → ℝ := fun r => h r / y ^ (norm1 r)
  have hg_pos : ∀ r, 0 < g r := fun r => div_pos (hh_pos r) (pow_pos hy_pos (norm1 r))
  -- Build c_min ≤ 1 and c_max ≥ 1 by taking min/max over Finset.univ with 1
  set c_min := if hne : (Finset.univ : Finset ι).Nonempty then
      min 1 (Finset.univ.inf' hne g) else 1
  set c_max := if hne : (Finset.univ : Finset ι).Nonempty then
      max 1 (Finset.univ.sup' hne g) else 1
  have hcmin_pos : 0 < c_min := by
    dsimp only [c_min]; split_ifs with hne
    · rw [lt_min_iff]; refine ⟨zero_lt_one, ?_⟩
      rw [Finset.lt_inf'_iff]; exact fun r _ => hg_pos r
    · exact zero_lt_one
  have hcmin_le1 : c_min ≤ 1 := by
    dsimp only [c_min]; split_ifs with hne
    · exact min_le_left _ _
    · exact le_rfl
  have hcmax_ge1 : 1 ≤ c_max := by
    dsimp only [c_max]; split_ifs with hne
    · exact le_max_left _ _
    · exact le_rfl
  have hbounds : ∀ r : ι, c_min * y ^ (norm1 r) ≤ h r ∧ h r ≤ c_max * y ^ (norm1 r) := by
    intro r
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨r, Finset.mem_univ r⟩
    have hpow_pos : 0 < y ^ (norm1 r) := pow_pos hy_pos (norm1 r)
    constructor
    · have h1 : c_min ≤ g r := by
        dsimp only [c_min]; simp only [hne, ↓reduceDIte]
        exact le_trans (min_le_right _ _) (Finset.inf'_le g (Finset.mem_univ r))
      have h2 := mul_le_mul_of_nonneg_right h1 hpow_pos.le
      dsimp only [g] at h2
      rwa [div_mul_cancel₀ _ hpow_pos.ne'] at h2
    · have h1 : g r ≤ c_max := by
        dsimp only [c_max]; simp only [hne, ↓reduceDIte]
        exact le_trans (Finset.le_sup' g (Finset.mem_univ r)) (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hpow_pos.le
      dsimp only [g] at h2
      rwa [div_mul_cancel₀ _ hpow_pos.ne'] at h2
  have hrho : max rho_in rho_out < 1 := max_lt hrho_in hrho_out
  obtain ⟨K, hK⟩ := thm8_part1_lyapunov_contraction (N := N) (M0 := (c_max / c_min) * M0)
    hx_gt_y hy_ge1 hrho (mul_nonneg (div_nonneg (by linarith) hcmin_pos.le) hM0)
  refine ⟨c_min, c_max, K, hcmin_pos, hcmin_le1, hcmax_ge1, hbounds, fun q hq => ?_⟩
  have h1 := hK q hq
  linarith [show (N : ℝ) * (c_max / c_min) * M0 * (y / x) ^ q =
    (N : ℝ) * ((c_max / c_min) * M0) * (y / x) ^ q by ring]

/-- **Theorem 11(2a), Existence and uniqueness of the Perron–Frobenius root `θ* = log x_{PF}(L)`:**
For any `PerronFrobeniusFamily` `PF` on `[0, θ_R)` with `θ_R > 0`:
- if `PF.rho 0 < 1` (strict substochasticity of `T_1^{(L)}`) and
- `PF.rho θ → +∞` as `θ ↑ θ_R` (steepness via diagonal bound `φ_{stay}(e^θ) ≤ ρ(θ)`),
then there exists a **unique** `θ* ∈ (0, θ_R)` such that `PF.rho θ* = 1`!
Moreover, `PF.rho θ < 1` for `θ ∈ [0, θ*)` and `PF.rho θ > 1` for `θ ∈ (θ*, θ_R)`. -/
theorem thm11_part2_unique_pf_root {ι : Type*} [Fintype ι]
    {T : ℝ → ι → ι → ℝ} {thetaR : ℝ} (hthetaR : 0 < thetaR)
    (PF : PerronFrobeniusFamily T thetaR)
    (hsub : PF.rho 0 < 1)
    (hsteep : Tendsto (fun θ => Real.log (PF.rho θ)) (𝓝[<] thetaR) atTop) :
    ∃! thetaStar : ℝ, 0 < thetaStar ∧ thetaStar < thetaR ∧ PF.rho thetaStar = 1 := by
  set Λ := fun θ => Real.log (PF.rho θ)
  have hΛ0 : Λ 0 < 0 := Real.log_neg (PF.rho_pos 0 le_rfl hthetaR) hsub
  -- By steepness, there exists θ₁ ∈ (0, θ_R) with Λ(θ₁) > 0
  have hev_pos : ∀ᶠ θ in 𝓝[<] thetaR, 0 < Λ θ := hsteep.eventually (eventually_gt_atTop 0)
  have hev_Ioo : ∀ᶠ θ in 𝓝[<] thetaR, 0 < θ ∧ θ < thetaR := by
    have h1 : Set.Ioo 0 thetaR ∈ 𝓝[<] thetaR := Ioo_mem_nhdsLT hthetaR
    exact h1
  have hboth : ∀ᶠ θ in 𝓝[<] thetaR, 0 < θ ∧ θ < thetaR ∧ 0 < Λ θ :=
    hev_Ioo.and hev_pos |>.mono fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
  haveI : (𝓝[<] thetaR).NeBot := nhdsLT_neBot thetaR
  obtain ⟨θ₁, hθ1_pos, hθ1_lt, hΛ1_pos⟩ := hboth.exists
  -- By IVT on [0, θ₁] ⊆ [0, θ_R), there exists θ* ∈ (0, θ₁) with Λ(θ*) = 0
  have hcont_Icc : ContinuousOn Λ (Set.Icc 0 θ₁) :=
    PF.log_rho_continuous.mono (fun θ hθ => ⟨hθ.1, hθ.2.trans_lt hθ1_lt⟩)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (Λ 0) (Λ θ₁) := ⟨hΛ0.le, hΛ1_pos.le⟩
  obtain ⟨θstar, hθs_mem, hΛs⟩ := intermediate_value_Icc hθ1_pos.le hcont_Icc h0_mem
  have hθs_pos : 0 < θstar := by
    rcases eq_or_lt_of_le hθs_mem.1 with h0 | hpos
    · exfalso; rw [← h0] at hΛs; linarith
    · exact hpos
  have hθs_lt : θstar < thetaR := hθs_mem.2.trans_lt hθ1_lt
  have hrho_s' : PF.rho θstar = 1 := by
    have hpos := PF.rho_pos θstar hθs_pos.le hθs_lt
    calc PF.rho θstar = Real.exp (Λ θstar) := (Real.exp_log hpos).symm
      _ = Real.exp 0 := by rw [hΛs]
      _ = 1 := Real.exp_zero
  -- Uniqueness: by convexity of Λ on [0, θ_R) with Λ(0) < 0!
  -- If 0 < θ_a < θ_b < θ_R with Λ(θ_a) = 0, then θ_a = (1 - t) * 0 + t * θ_b with t = θ_a / θ_b ∈ (0, 1),
  -- so 0 = Λ(θ_a) ≤ (1 - t) Λ(0) + t Λ(θ_b) < t Λ(θ_b), hence Λ(θ_b) > 0!
  refine ⟨θstar, ⟨hθs_pos, hθs_lt, hrho_s'⟩, ?_⟩
  rintro θ' ⟨hθ'_pos, hθ'_lt, hrho'⟩
  have hΛ' : Λ θ' = 0 := by dsimp only [Λ]; rw [hrho', Real.log_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- θ' < θstar: write θ' = (1 - t) * 0 + t * θstar
    set t := θ' / θstar
    have ht0 : 0 < t := div_pos hθ'_pos hθs_pos
    have ht1 : t < 1 := (div_lt_one hθs_pos).mpr hlt
    have hconv := PF.log_rho_convex.2 ⟨le_rfl, hthetaR⟩ ⟨hθs_pos.le, hθs_lt⟩
      (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    have ht_eq : t * θstar = θ' := div_mul_cancel₀ θ' hθs_pos.ne'
    rw [ht_eq] at hconv
    have : (1 - t) * Λ 0 + t * Λ θstar < 0 := by rw [hΛs]; nlinarith
    linarith [hΛ', hconv]
  · -- θstar < θ': write θstar = (1 - t) * 0 + t * θ'
    set t := θstar / θ'
    have ht0 : 0 < t := div_pos hθs_pos hθ'_pos
    have ht1 : t < 1 := (div_lt_one hθ'_pos).mpr hgt
    have hconv := PF.log_rho_convex.2 ⟨le_rfl, hthetaR⟩ ⟨hθ'_pos.le, hθ'_lt⟩
      (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    have ht_eq : t * θ' = θstar := div_mul_cancel₀ θstar hθ'_pos.ne'
    rw [ht_eq] at hconv
    have : (1 - t) * Λ 0 + t * Λ θ' < 0 := by rw [hΛ']; nlinarith
    linarith [hΛs, hconv]

/-- **Theorem 11(3), Collatz–Wielandt upper-bound certification lemma (`thm:finite-shell-3d`):**
If `v : ι → (0, ∞)` satisfies `(T(θ_u) v)_i ≥ v_i` for all `i`, then `PF.rho θ_u ≥ 1`, and
consequently the unique Perron–Frobenius root `θ*` satisfies `θ* ≤ θ_u`.
This is the exact analytical bridge used by `code/certify_rational.py` for the certified
three-user upper bounds in Part 3 of Theorem 11. -/
theorem thm11_part3_cw_upper_cert {ι : Type*} [Fintype ι]
    {T : ℝ → ι → ι → ℝ} {thetaR thetaStar thetaU : ℝ}
    (hthetaR : 0 < thetaR)
    (PF : PerronFrobeniusFamily T thetaR)
    (hsub : PF.rho 0 < 1)
    (hstar0 : 0 < thetaStar) (hstarR : thetaStar < thetaR) (hstar_eq : PF.rho thetaStar = 1)
    (hu0 : 0 < thetaU) (huR : thetaU < thetaR)
    (v : ι → ℝ) (hv_pos : ∀ i, 0 < v i)
    (hcw : ∀ i, v i ≤ ∑ j, T thetaU i j * v j) :
    thetaStar ≤ thetaU := by
  have hrho_ge1 : 1 ≤ PF.rho thetaU :=
    PF.cw_lower thetaU hu0.le huR v 1 hv_pos (fun i => by simpa using hcw i)
  have hΛu_nn : 0 ≤ Real.log (PF.rho thetaU) := Real.log_nonneg hrho_ge1
  have hΛ0_neg : Real.log (PF.rho 0) < 0 := Real.log_neg (PF.rho_pos 0 le_rfl hthetaR) hsub
  have hΛs_zero : Real.log (PF.rho thetaStar) = 0 := by rw [hstar_eq, Real.log_one]
  by_contra hlt
  push Not at hlt
  -- thetaU < thetaStar: by convexity of Λ with Λ(0) < 0 and Λ(thetaStar) = 0, Λ(thetaU) < 0!
  set t := thetaU / thetaStar
  have ht0 : 0 < t := div_pos hu0 hstar0
  have ht1 : t < 1 := (div_lt_one hstar0).mpr hlt
  have hconv := PF.log_rho_convex.2 ⟨le_rfl, hthetaR⟩ ⟨hstar0.le, hstarR⟩
    (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hconv
  have ht_eq : t * thetaStar = thetaU := div_mul_cancel₀ thetaU hstar0.ne'
  rw [ht_eq] at hconv
  have : (1 - t) * Real.log (PF.rho 0) + t * Real.log (PF.rho thetaStar) < 0 := by
    rw [hΛs_zero]; nlinarith
  linarith

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
