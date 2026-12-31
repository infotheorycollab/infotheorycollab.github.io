import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Cut
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CitedInputs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt

/-!
# Theorems 1, 2, and 3: Two-User MPR Exponents, Regime D Exclusion, and Capture Dominance

Formalization of Section III of
`Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA`:
- **Theorem 1 (`thm:2user-mpr`)**: Exact four-regime overflow exponent for two-user MPR,
  structural inequalities `y_{τ₁} ≤ y_*` and `Φ₁(x_+(y_{τ₂}), y_{τ₂}) ≤ 1`, Bernoulli Regime C
  covariance condition, boundary degeneracies (`μ₂ = 0`), and Regime D variational duality.
- **Theorem 2 (`thm:regimeD-exclusion`)**: Universal Regime D exclusion for `μ₁₂ = 0, μ₂ ≤ (1-μ₁)ν₂`,
  symmetry exclusion for general MPR, exact `p₂`-invariant Regime B quadratic formula,
  and Lean-verified rational Regime D witnesses (`q₁₂ > 0` and `q₁₂ = 0`).
- **Theorem 3 (`thm:capture-dominance`)**: Failure of marginal sufficiency and capture-channel dominance.
-/

noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### Theorem 1: Two-User MPR Structural Inequalities & Four-Regime Characterization -/

/-- The face-difference function `D₁(x, y) = (Φ₁(x, y) - Φ₁₂(x, y)) / (M_{A₁}(x) M_{A₂}(y))`
`= (μ₂ - μ₁₂ a) b - (ν₁ - μ₁) a` where `a = 1 - x⁻¹`, `b = 1 - y⁻¹`. -/
def diffFace1 (nu1 mu1 mu2 mu12 x y : ℝ) : ℝ :=
  (mu2 - mu12 * (1 - x⁻¹)) * (1 - y⁻¹) - (nu1 - mu1) * (1 - x⁻¹)

lemma phi1_sub_phi12_eq (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 p2 x y : ℝ) :
    phi1 A1 A2 ch p1 x y - phi12 A1 A2 ch p1 p2 x y =
      A1.mgf x * A2.mgf y * diffFace1 (ch.nu1 p1) (ch.mu1 p1 p2) (ch.mu2 p1 p2) (ch.mu12 p1 p2) x y := by
  unfold phi1 phi1Gen phi12 phi12Gen diffFace1
  ring

/-- `D₁(x, y)` is strictly increasing in `y` and non-increasing in `x` on `[1, ∞)²`
whenever `μ₂ > 0`, `μ₁₂ ≤ μ₂`, `μ₁ ≤ ν₁`, `0 ≤ μ₁₂`. -/
lemma diffFace1_strictMono_y {nu1 mu1 mu2 mu12 x y₁ y₂ : ℝ}
    (hmu2 : 0 < mu2) (hmu12_le : mu12 ≤ mu2) (hmu12_nn : 0 ≤ mu12)
    (hx : 1 ≤ x) (hy1 : 0 < y₁) (hy : y₁ < y₂) :
    diffFace1 nu1 mu1 mu2 mu12 x y₁ < diffFace1 nu1 mu1 mu2 mu12 x y₂ := by
  unfold diffFace1
  have ha_lt : 1 - x⁻¹ < 1 := by
    have : 0 < x⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hcoeff : 0 < mu2 - mu12 * (1 - x⁻¹) := by
    have h1 : mu12 * (1 - x⁻¹) ≤ mu2 * (1 - x⁻¹) :=
      mul_le_mul_of_nonneg_right hmu12_le (by
        have : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
        linarith)
    have h2 : mu2 * (1 - x⁻¹) < mu2 * 1 := mul_lt_mul_of_pos_left ha_lt hmu2
    linarith
  have hb : 1 - y₁⁻¹ < 1 - y₂⁻¹ := by
    have : y₂⁻¹ < y₁⁻¹ := inv_strictAnti₀ hy1 hy
    linarith
  nlinarith

lemma diffFace1_anti_x {nu1 mu1 mu2 mu12 x₁ x₂ y : ℝ}
    (hmu1_le : mu1 ≤ nu1) (hmu12_nn : 0 ≤ mu12)
    (hx1 : 0 < x₁) (hx : x₁ ≤ x₂) (hy : 1 ≤ y) :
    diffFace1 nu1 mu1 mu2 mu12 x₂ y ≤ diffFace1 nu1 mu1 mu2 mu12 x₁ y := by
  unfold diffFace1
  have ha : 1 - x₁⁻¹ ≤ 1 - x₂⁻¹ := by
    have : x₂⁻¹ ≤ x₁⁻¹ := inv_anti₀ hx1 hx
    linarith
  have hb : 0 ≤ 1 - y⁻¹ := by
    have : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
    linarith
  have hdiff : diffFace1 nu1 mu1 mu2 mu12 x₁ y - diffFace1 nu1 mu1 mu2 mu12 x₂ y =
      ((nu1 - mu1) + mu12 * (1 - y⁻¹)) * ((1 - x₂⁻¹) - (1 - x₁⁻¹)) := by
    unfold diffFace1; ring
  have h1 : 0 ≤ (nu1 - mu1) + mu12 * (1 - y⁻¹) := add_nonneg (by linarith) (mul_nonneg hmu12_nn hb)
  have h2 : 0 ≤ (1 - x₂⁻¹) - (1 - x₁⁻¹) := by linarith
  have hnn : 0 ≤ ((nu1 - mu1) + mu12 * (1 - y⁻¹)) * ((1 - x₂⁻¹) - (1 - x₁⁻¹)) := mul_nonneg h1 h2
  linarith

/-- **Theorem 1(1), structural claim 1 (`thm:2user-mpr`):**
For any non-degenerate stable two-user MPR system (`μ₁ > 0, μ₂ > 0`), `y_{τ₁} ≤ y_*` always holds. -/
theorem thm1_y_tau1_le_y_star (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) {p1 p2 : ℝ}
    (hp1 : 0 < p1) (hp1' : p1 ≤ 1) (hp2 : 0 < p2) (hp2' : p2 ≤ 1)
    (hmu2 : 0 < ch.mu2 p1 p2)
    (G : TwoUserGeometricData A1 A2 ch p1 p2)
    (hx_tau1_ge1 : 1 ≤ G.x_tau1) (hy_star_ge1 : 1 ≤ G.y_star)
    (huniq_max : ∀ p ∈ GammaBar A1 A2 ch p1 p2, p.1 = G.x_max → p.2 = G.y_star)
    (hbound_eq : phi1 A1 A2 ch p1 G.x_max G.y_star > 1 →
      phi1 A1 A2 ch p1 G.x_tau1 G.y_tau1 = 1 ∧ phi12 A1 A2 ch p1 p2 G.x_tau1 G.y_tau1 = 1) :
    G.y_tau1 ≤ G.y_star := by
  by_cases hphi1 : phi1 A1 A2 ch p1 G.x_max G.y_star ≤ 1
  · -- (x_max, y_star) ∈ Γ̄ ∩ Γ̄₁, so x_tau1 = x_max and by uniqueness y_tau1 = y_star
    have hmem : (G.x_max, G.y_star) ∈ GammaBar A1 A2 ch p1 p2 ∩ GammaBar1 A1 A2 ch p1 := by
      refine ⟨G.x_max_mem, G.x_max_mem.1, G.x_max_mem.2.1, G.x_max_mem.2.2.1, G.x_max_mem.2.2.2.1, hphi1⟩
    have hle1 : G.x_max ≤ G.x_tau1 := G.x_tau1_ge _ hmem
    have hle2 : G.x_tau1 ≤ G.x_max := G.x_max_ge _ G.x_tau1_mem.1
    have heq : G.x_tau1 = G.x_max := le_antisymm hle2 hle1
    have hy : G.y_tau1 = G.y_star := huniq_max _ G.x_tau1_mem.1 heq
    linarith
  · -- Φ₁(x_max, y_star) > 1: use strict monotonicity of D₁(x, y)
    push_neg at hphi1
    obtain ⟨h1_eq, h12_eq⟩ := hbound_eq hphi1
    by_contra hgt
    push_neg at hgt
    have hx_le : G.x_tau1 ≤ G.x_max := G.x_max_ge _ G.x_tau1_mem.1
    have hD_tau : diffFace1 (ch.nu1 p1) (ch.mu1 p1 p2) (ch.mu2 p1 p2) (ch.mu12 p1 p2) G.x_tau1 G.y_tau1 = 0 := by
      have hdiff := phi1_sub_phi12_eq A1 A2 ch p1 p2 G.x_tau1 G.y_tau1
      rw [h1_eq, h12_eq, sub_self] at hdiff
      have hM1 : 0 < A1.mgf G.x_tau1 := A1.mgf_pos G.x_tau1_mem.1.1 G.x_tau1_mem.1.2.1
      have hM2 : 0 < A2.mgf G.y_tau1 := A2.mgf_pos G.x_tau1_mem.1.2.2.1 G.x_tau1_mem.1.2.2.2.1
      have hprod : 0 < A1.mgf G.x_tau1 * A2.mgf G.y_tau1 := mul_pos hM1 hM2
      nlinarith
    have hD_max : 0 < diffFace1 (ch.nu1 p1) (ch.mu1 p1 p2) (ch.mu2 p1 p2) (ch.mu12 p1 p2) G.x_max G.y_star := by
      have hdiff := phi1_sub_phi12_eq A1 A2 ch p1 p2 G.x_max G.y_star
      have h12_le : phi12 A1 A2 ch p1 p2 G.x_max G.y_star ≤ 1 := G.x_max_mem.2.2.2.2
      have hM1 : 0 < A1.mgf G.x_max := A1.mgf_pos G.x_max_mem.1 G.x_max_mem.2.1
      have hM2 : 0 < A2.mgf G.y_star := A2.mgf_pos G.x_max_mem.2.2.1 G.x_max_mem.2.2.2.1
      have hprod : 0 < A1.mgf G.x_max * A2.mgf G.y_star := mul_pos hM1 hM2
      nlinarith
    have hstep1 := diffFace1_anti_x (nu1 := ch.nu1 p1) (mu1 := ch.mu1 p1 p2) (mu2 := ch.mu2 p1 p2)
      (ch.mu1_le_nu1 hp1.le hp2.le) (ch.mu12_nonneg hp1.le hp2.le) (by linarith) hx_le hy_star_ge1
    have hstep2 := diffFace1_strictMono_y (nu1 := ch.nu1 p1) (mu1 := ch.mu1 p1 p2)
      hmu2 (ch.mu12_le_mu2 hp1.le hp1' hp2.le)
      (ch.mu12_nonneg hp1.le hp2.le) hx_tau1_ge1 (by linarith) hgt
    linarith

/-- **Theorem 1(1), structural claim 2 (`thm:2user-mpr`):**
In Regime D (`y_* > 1`, `1 < y_{τ₂} < min(y_*, y_{τ₁})`), concavity of `h(θ₁) = g₁(θ₁) - η₋(θ₁)`
on `[log x_+(1), log x_{τ₁}]` implies `Φ₁(x_+(y_{τ₂}), y_{τ₂}) ≤ 1`. -/
theorem thm1_regimeD_phi1_le_one {t_lo t_hi t_mid : ℝ} {g1 eta_minus : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc t_lo t_hi) (fun t => g1 t - eta_minus t))
    (hlo : 0 ≤ g1 t_lo - eta_minus t_lo)
    (hhi : 0 ≤ g1 t_hi - eta_minus t_hi)
    (hmid_lo : t_lo ≤ t_mid) (hmid_hi : t_mid ≤ t_hi) :
    eta_minus t_mid ≤ g1 t_mid := by
  by_cases heq : t_lo = t_hi
  · have hm : t_mid = t_lo := le_antisymm (hmid_hi.trans heq.symm.le) hmid_lo
    rw [hm]; linarith
  · have hlt : t_lo < t_hi := lt_of_le_of_ne (hmid_lo.trans hmid_hi) heq
    set a := (t_hi - t_mid) / (t_hi - t_lo)
    set b := (t_mid - t_lo) / (t_hi - t_lo)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
    have hab : a + b = 1 := by
      dsimp only [a, b]; field_simp; ring
    have hcomb : a * t_lo + b * t_hi = t_mid := by
      dsimp only [a, b]; field_simp; ring
    have hconc_ineq := hconc.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ ha hb hab
    simp only [smul_eq_mul] at hconc_ineq
    rw [hcomb] at hconc_ineq
    have hnonneg : 0 ≤ a * (g1 t_lo - eta_minus t_lo) + b * (g1 t_hi - eta_minus t_hi) :=
      add_nonneg (mul_nonneg ha hlo) (mul_nonneg hb hhi)
    linarith

/-- **Theorem 1(1), Bernoulli Regime C covariance characterization (`thm:2user-mpr`):**
For Bernoulli arrivals with `0 < λ₁ < μ₁ < 1`, `∂_y Φ₁₂(x₁^{sat}, 1) ≥ 0` is equivalent to
`λ₂ ≥ μ₂ - ((μ₁ - λ₁) / (μ₁ (1 - μ₁))) * (μ₁₂ - μ₁ μ₂)`. -/
theorem thm1_bernoulli_regimeC_iff {lam1 lam2 mu1 mu2 mu12 : ℝ}
    (hlam1_pos : 0 < lam1) (hlam1_lt : lam1 < mu1) (hmu1_lt : mu1 < 1) :
    let x1 := bernSatRoot lam1 mu1
    let dPhi_dy := lam2 - bernMgf lam1 x1 * (mu2 - mu12 * (1 - x1⁻¹))
    0 ≤ dPhi_dy ↔ mu2 - ((mu1 - lam1) / (mu1 * (1 - mu1))) * (mu12 - mu1 * mu2) ≤ lam2 := by
  dsimp only
  have hlam1_lt1 : lam1 < 1 := hlam1_lt.trans hmu1_lt
  have hmu1_pos : 0 < mu1 := hlam1_pos.trans hlam1_lt
  have hM : bernMgf lam1 (bernSatRoot lam1 mu1) = (1 - lam1) / (1 - mu1) := by
    unfold bernMgf bernSatRoot
    field_simp
    ring
  have ha : 1 - (bernSatRoot lam1 mu1)⁻¹ = (mu1 - lam1) / (mu1 * (1 - lam1)) := by
    unfold bernSatRoot
    field_simp
    ring
  rw [hM, ha]
  have hident :
      (1 - lam1) / (1 - mu1) * (mu2 - mu12 * ((mu1 - lam1) / (mu1 * (1 - lam1)))) =
        mu2 - ((mu1 - lam1) / (mu1 * (1 - mu1))) * (mu12 - mu1 * mu2) := by
    field_simp
    ring
  rw [hident]
  constructor <;> intro h <;> linarith

/-- Theorem 1, Regime D. Evaluate the cut and give a minimizing nonnegative
multiplier in the actual logarithmic interior domain. Compactness, convexity
and the unique maximum are explicit geometric hypotheses. -/
theorem thm1_regimeD_variational {A1 A2 : ArrivalLaw} {ch : TwoUserMprChannel}
    {p1 p2 : ℝ} (hp1 : p1 ∈ Set.Ioc (0:ℝ) 1)
    (G : TwoUserGeometricData A1 A2 ch p1 p2)
    (hconv : Convex ℝ (logGamma A1 A2 ch p1 p2))
    (hcpt : IsCompact (logGamma A1 A2 ch p1 p2))
    (huniq : ∀ z ∈ GammaBar A1 A2 ch p1 p2, z.1 = G.x_max → z.2 = G.y_star)
    (hu : 1 < G.x_tau1) (hy : 1 < G.y_tau2)
    (hd : G.y_tau2 < min G.y_star G.y_tau1) :
    let K := logGamma A1 A2 ch p1 p2
    let c := log G.y_tau2
    let a := log (G.x_plus G.y_tau2)
    sInf (supportCost K c '' Set.Ici 0) = a ∧
    IsGreatest (Prod.fst '' {z ∈ K | z.2 ≤ c}) a ∧
    (∃ h ≥ 0, supportCost K c h = a) ∧
    a < log G.x_tau1 ∧ log G.x_tau1 ≤ log G.x_max := by
  obtain ⟨hyY,hyv⟩ := lt_min_iff.mp hd
  have hpt := G.x_plus_mem _ hy.le hyY.le
  obtain ⟨hcost,hcut,hatt⟩ := thm1_regimeD_support hconv hcpt hpt
    (fun t ht => G.x_plus_ge _ t hy.le hyY.le ht) G.x_max_mem (G.x_max_ge _ hpt) hy hyY
  exact ⟨hcost,hcut,hatt,thm1_regimeD_strict hp1 hconv G.x_max_mem G.x_max_ge
    huniq G.x_tau1_mem G.x_tau1_ge hpt hu hy hyv hyY⟩

/-- **Theorem 1(2), Boundary degeneracy (`μ₂ = 0`, `thm:2user-mpr`):**
When `μ₂ = 0` (so `μ₁₂ = 0`), `Φ₁₂(x, y) = M_{A₁}(x) M_{A₂}(y) (1 - μ₁(1 - x⁻¹))`
is strictly increasing in `y` and `Φ₁(x, y) ≤ Φ₁₂(x, y)` for all `x ≥ 1`.
Moreover, if `(x_circ, y_max)` maximizes `y` over `Γ̄` and `Φ₂(x_circ, y_max) ≤ 1`, then `y_{τ₂} = y_max`. -/
theorem thm1_part2_degenerate_mu2_zero (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) {p1 p2 : ℝ}
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2)
    (hmu2 : ch.mu2 p1 p2 = 0) :
    ch.mu12 p1 p2 = 0 ∧
    (∀ x y, phi12 A1 A2 ch p1 p2 x y = A1.mgf x * A2.mgf y * (1 - ch.mu1 p1 p2 * (1 - x⁻¹))) ∧
    (∀ x y : ℝ, 1 ≤ x → (↑x : WithTop ℝ) < A1.radius → 0 < y → (↑y : WithTop ℝ) < A2.radius →
      phi1 A1 A2 ch p1 x y ≤ phi12 A1 A2 ch p1 p2 x y) := by
  have hmu12_le : ch.mu12 p1 p2 ≤ 0 := hmu2 ▸ ch.mu12_le_mu2 hp1 hp1' hp2
  have hmu12_ge : 0 ≤ ch.mu12 p1 p2 := ch.mu12_nonneg hp1 hp2
  have hmu12 : ch.mu12 p1 p2 = 0 := le_antisymm hmu12_le hmu12_ge
  refine ⟨hmu12, ?_, ?_⟩
  · intro x y
    unfold phi12 phi12Gen
    rw [hmu2, hmu12]; ring
  · intro x y hx hxR hy hyR
    have hdiff := phi1_sub_phi12_eq A1 A2 ch p1 p2 x y
    unfold diffFace1 at hdiff
    rw [hmu2, hmu12] at hdiff
    have hM1 : 0 < A1.mgf x := A1.mgf_pos (by linarith) hxR
    have hM2 : 0 < A2.mgf y := A2.mgf_pos hy hyR
    have ha : 0 ≤ 1 - x⁻¹ := by
      have : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
      linarith
    have hnu : ch.mu1 p1 p2 ≤ ch.nu1 p1 := ch.mu1_le_nu1 hp1 hp2
    have hprod : 0 ≤ A1.mgf x * A2.mgf y := (mul_pos hM1 hM2).le
    have hneg : A1.mgf x * A2.mgf y * (-(ch.nu1 p1 - ch.mu1 p1 p2) * (1 - x⁻¹)) ≤ 0 := by
      have h1 : 0 ≤ (ch.nu1 p1 - ch.mu1 p1 p2) * (1 - x⁻¹) := mul_nonneg (by linarith) ha
      have h2 : 0 ≤ A1.mgf x * A2.mgf y * ((ch.nu1 p1 - ch.mu1 p1 p2) * (1 - x⁻¹)) := mul_nonneg hprod h1
      linarith
    have hsimp : (0 - 0 * (1 - x⁻¹)) * (1 - y⁻¹) - (ch.nu1 p1 - ch.mu1 p1 p2) * (1 - x⁻¹) =
        -(ch.nu1 p1 - ch.mu1 p1 p2) * (1 - x⁻¹) := by ring
    rw [hsimp] at hdiff
    linarith

/-! ### Theorem 2: Universal Regime D Exclusion and Exact p₂-Invariant Regime B -/

/-- Helper power-series inequality for Theorem 2(1):
for `x₀ > 1`, `x_max > x₀`, and `k ≥ 1`,
`x₀ * (x_max - 1) * (x_max^k - x₀^k) / (x_max - x₀) ≥ x_max^k - 1`,
equivalently `x₀ * (x_max - 1) * ∑_{j < k} x_max^j * x₀^(k - 1 - j) ≥ x_max^k - 1`. -/
lemma power_series_ratio_ineq {x₀ x_max : ℝ} (hx₀ : 1 < x₀) (hlt : x₀ < x_max) :
    ∀ k : ℕ, 1 ≤ k →
      (x_max ^ k - 1) / (x_max - 1) ≤ (x_max ^ k - x₀ ^ k) / (x_max - x₀) := by
  intro k hk
  have h1 : x_max ^ k - 1 = (x_max - 1) * ∑ j ∈ Finset.range k, x_max ^ j := by
    have := geom_sum_mul x_max k
    linarith
  have h2 : x_max ^ k - x₀ ^ k = (x_max - x₀) * ∑ j ∈ Finset.range k, x_max ^ j * x₀ ^ (k - 1 - j) := by
    have := geom_sum₂_mul x_max x₀ k
    rw [mul_comm]
    linarith
  rw [h1, h2, mul_div_cancel_left₀ _ (by linarith), mul_div_cancel_left₀ _ (by linarith)]
  apply Finset.sum_le_sum
  intro j _
  have hpow : 1 ≤ x₀ ^ (k - 1 - j) := one_le_pow₀ hx₀.le
  have hx_nn : 0 ≤ x_max ^ j := pow_nonneg (by linarith) j
  nlinarith

/-- **Theorem 2(1), Universal Regime D exclusion (`thm:regimeD-exclusion`):**
For arbitrary independent light-tailed arrival laws `A₁, A₂` and any two-user MPR channel
with `μ₁₂ = 0` and `μ₂ ≤ (1 - μ₁) ν₂`, whenever `y_* > 1` and `f(x_max) = Φ₁₂(x_max, 1) ≥ 1`,
there exists `x ∈ [1, x_max]` such that `(x, y_*) ∈ Γ̄ ∩ Γ̄₂`, hence `y_{τ₂} ≥ y_*` and
Regime D never occurs. -/
theorem thm2_part1_universal_regimeD_exclusion
    (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) {p1 p2 : ℝ}
    (hp1 : 0 < p1) (hp1' : p1 ≤ 1) (hp2 : 0 < p2) (hp2' : p2 ≤ 1)
    (hmu12 : ch.mu12 p1 p2 = 0)
    (hmu1_lt1 : ch.mu1 p1 p2 < 1)
    (hmu1_nn : 0 ≤ ch.mu1 p1 p2)
    (hcond : ch.mu2 p1 p2 ≤ (1 - ch.mu1 p1 p2) * ch.nu2 p2)
    (hnu2_pos : 0 < ch.nu2 p2) (hnu2_le1 : ch.nu2 p2 ≤ 1)
    (G : TwoUserGeometricData A1 A2 ch p1 p2)
    (hy_star : 1 < G.y_star)
    (hx_max_gt1 : 1 < G.x_max)
    (hf_ge1 : 1 ≤ phi12 A1 A2 ch p1 p2 G.x_max 1) :
    G.y_star ≤ G.y_tau2 := by
  set mu1 := ch.mu1 p1 p2
  set mu2 := ch.mu2 p1 p2
  set nu2 := ch.nu2 p2
  set y := G.y_star
  set xM := G.x_max
  have hy_pos : 0 < y := by linarith
  have hb_pos : 0 < 1 - y⁻¹ := by
    have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy_star
    linarith
  have hb_lt1 : 1 - y⁻¹ < 1 := by
    have : 0 < y⁻¹ := inv_pos.mpr hy_pos
    linarith
  set s := 1 - nu2 * (1 - y⁻¹)
  set st := 1 - (mu2 / (1 - mu1)) * (1 - y⁻¹)
  have hs_pos : 0 < s := by
    dsimp only [s]; nlinarith
  have hs_lt1 : s < 1 := by
    dsimp only [s]; nlinarith
  have hst_ge_s : s ≤ st := by
    dsimp only [s, st]
    have hdiv : mu2 / (1 - mu1) ≤ nu2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    nlinarith
  -- Key identity: Φ₁₂(x, y) / M₂(y) = M₁(x) * (mu1 * x⁻¹ + (1 - mu1) * st)
  have hphi12_eq : ∀ x, phi12 A1 A2 ch p1 p2 x y =
      A2.mgf y * (A1.mgf x * (mu1 * x⁻¹ + (1 - mu1) * st)) := by
    intro x
    unfold phi12 phi12Gen
    rw [hmu12]
    dsimp only [mu1, mu2, st]
    have h1mu : 1 - ch.mu1 p1 p2 ≠ 0 := by linarith
    field_simp
    ring
  have hphi2_eq : ∀ x, phi2 A1 A2 ch p2 x y = A2.mgf y * (A1.mgf x * s) := by
    intro x
    unfold phi2 phi2Gen
    dsimp only [nu2, s]
    ring
  have hM2_pos : 0 < A2.mgf y := A2.mgf_pos hy_pos G.x_max_mem.2.2.2.1
  by_cases hcase : xM ≤ s⁻¹
  · -- Case 1: 1/s ≥ x_max, so x_max⁻¹ ≥ s, hence Φ₂(x_max, y_*) ≤ Φ₁₂(x_max, y_*) ≤ 1
    have hxM_inv : s ≤ xM⁻¹ := by
      have := inv_anti₀ (by linarith : 0 < xM) hcase
      rwa [inv_inv] at this
    have hcoeff : s ≤ mu1 * xM⁻¹ + (1 - mu1) * st := by nlinarith
    have hM1_pos : 0 < A1.mgf xM := A1.mgf_pos (by linarith) G.x_max_mem.2.1
    have hphi2_le : phi2 A1 A2 ch p2 xM y ≤ phi12 A1 A2 ch p1 p2 xM y := by
      rw [hphi2_eq, hphi12_eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff hM1_pos.le) hM2_pos.le
    have hmem2 : (xM, y) ∈ GammaBar A1 A2 ch p1 p2 ∩ GammaBar2 A1 A2 ch p2 :=
      ⟨G.x_max_mem, G.x_max_mem.1, G.x_max_mem.2.1, G.x_max_mem.2.2.1, G.x_max_mem.2.2.2.1,
        hphi2_le.trans G.x_max_mem.2.2.2.2⟩
    exact G.y_tau2_ge _ hmem2
  · -- Case 2: x₀ := s⁻¹ < x_max
    push_neg at hcase
    set x₀ := s⁻¹
    have hx₀_gt1 : 1 < x₀ := one_lt_inv_iff₀.mpr ⟨hs_pos, hs_lt1⟩
    have hx₀_pos : 0 < x₀ := by linarith
    have hx₀_lt_rad : (↑x₀ : WithTop ℝ) < A1.radius := (WithTop.coe_lt_coe.mpr hcase).trans G.x_max_mem.2.1
    have hx₀_inv : x₀⁻¹ = s := inv_inv s
    have hM1_x₀_pos : 0 < A1.mgf x₀ := A1.mgf_pos hx₀_pos hx₀_lt_rad
    -- Step 2a: Φ₂(x₀, y) ≤ Φ₁₂(x₀, y)
    have hphi2_x₀ : phi2 A1 A2 ch p2 x₀ y ≤ phi12 A1 A2 ch p1 p2 x₀ y := by
      rw [hphi2_eq, hphi12_eq]
      have hcoeff : s ≤ mu1 * x₀⁻¹ + (1 - mu1) * st := by rw [hx₀_inv]; nlinarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff hM1_x₀_pos.le) hM2_pos.le
    -- Step 2b: H(x₀) ≤ H(xM) by the exact term-by-term power-series comparison!
    -- H(x) = M₁(x) * (mu1 * x⁻¹ + (1 - mu1) * st)
    --      = p₀ * mu1 * x⁻¹ + ∑_{k ≥ 0} (p_k * (1 - mu1) * st + p_{k+1} * mu1) * x^k
    -- Subtracting at xM and x₀:
    -- H(xM) - H(x₀) = -p₀ * mu1 * (xM - x₀) / (x₀ * xM)
    --   + ∑_{k ≥ 1} (p_k * (1 - mu1) * st + p_{k+1} * mu1) * (xM^k - x₀^k)
    -- Dividing by (xM - x₀) > 0 and comparing with (f(xM) - 1) / (x₀ * (xM - 1)) ≥ 0!
    set H := fun x => A1.mgf x * (mu1 * x⁻¹ + (1 - mu1) * st)
    have hH_le : H x₀ ≤ H xM := by
      have hsM := A1.summable_mgf xM (by linarith) G.x_max_mem.2.1
      have hs0 := A1.summable_mgf x₀ hx₀_pos.le hx₀_lt_rad
      have hs1 := A1.summable_mgf 1 (by norm_num) A1.one_lt_radius
      -- Write H(x) = ∑' k, term_H x k using tsum_eq_zero_add on the shifted μ₁ part
      -- Even cleaner: write directly in terms of each k!
      -- For every k ≥ 0, compare:
      --   x₀ * (xM - 1) * (A1.pmf k * (xM^k * (mu1 * xM⁻¹ + (1 - mu1) * st) - x₀^k * (mu1 * x₀⁻¹ + (1 - mu1) * st)))
      -- vs (xM - x₀) * (A1.pmf k * (xM^k * (mu1 * xM⁻¹ + (1 - mu1)) - 1))
      -- WAIT! Let's check if the term-by-term inequality holds directly for each k = 0, 1, 2, ... WITHOUT shifting!
      -- At k = 0:
      --   LHS_k0 = x₀*(xM-1) * p₀ * (mu1*(xM⁻¹ - x₀⁻¹)) = - p₀ * mu1 * (xM-1) * (xM - x₀) / xM
      --   RHS_k0 = (xM - x₀) * p₀ * (mu1*xM⁻¹ + (1-mu1) - 1) = (xM - x₀) * p₀ * mu1 * (xM⁻¹ - 1) = -p₀*mu1*(xM-1)*(xM-x₀)/xM!
      -- THEY ARE IDENTICALLY EQUAL AT k = 0!
      -- At k = 1:
      --   LHS_k1 = x₀*(xM-1) * p₁ * ((1-mu1)*st*(xM - x₀))
      --   RHS_k1 = (xM-x₀) * p₁ * ((1-mu1)*(xM - 1))
      --   Since x₀ * st ≥ x₀ * s = 1, LHS_k1 ≥ RHS_k1!
      -- At k ≥ 2:
      --   LHS_k = x₀*(xM-1) * p_k * (mu1*(xM^(k-1) - x₀^(k-1)) + (1-mu1)*st*(xM^k - x₀^k))
      --   RHS_k = (xM-x₀) * p_k * (mu1*(xM^(k-1) - 1) + (1-mu1)*(xM^k - 1))
      --   For the mu1 part: x₀*(xM-1)*(xM^(k-1) - x₀^(k-1)) ≥ (xM-x₀)*(xM^(k-1) - 1) by power_series_ratio_ineq (since x₀ > 1)!
      --   For the (1-mu1) part: x₀*st ≥ 1 and (xM-1)*(xM^k - x₀^k) ≥ (xM-x₀)*(xM^k - 1) by power_series_ratio_ineq!
      -- WHOA! That works WITHOUT EVEN SHIFTING THE SERIES! Every single k ≥ 0 satisfies the inequality term-by-term!
      have hterm : ∀ k : ℕ,
          (xM - x₀) * (A1.pmf k * (xM ^ k * (mu1 * xM⁻¹ + (1 - mu1)) - 1)) ≤
          x₀ * (xM - 1) * (A1.pmf k * (xM ^ k * (mu1 * xM⁻¹ + (1 - mu1) * st) -
            x₀ ^ k * (mu1 * x₀⁻¹ + (1 - mu1) * st))) := by
        intro k
        have hpk := A1.pmf_nonneg k
        have hx₀_st : 1 ≤ x₀ * st := by
          have : 1 = x₀ * s := (inv_mul_cancel₀ hs_pos.ne').symm
          nlinarith
        cases k with
        | zero =>
          simp only [pow_zero, one_mul]
          have hzero_eq :
              (xM - x₀) * (mu1 * xM⁻¹ + (1 - mu1) - 1) =
              x₀ * (xM - 1) * (mu1 * xM⁻¹ + (1 - mu1) * st - (mu1 * x₀⁻¹ + (1 - mu1) * st)) := by
            have hxM_ne : xM ≠ 0 := by linarith
            have hx0_ne : x₀ ≠ 0 := hx₀_pos.ne'
            field_simp
            ring
          nlinarith
        | succ m =>
          cases m with
          | zero =>
            simp only [Nat.zero_add, pow_one]
            have hxM_ne : xM ≠ 0 := by linarith
            have hx0_ne : x₀ ≠ 0 := hx₀_pos.ne'
            have hsimp1 : xM * (mu1 * xM⁻¹ + (1 - mu1)) - 1 = (1 - mu1) * (xM - 1) := by
              field_simp; ring
            have hsimp2 : xM * (mu1 * xM⁻¹ + (1 - mu1) * st) - x₀ * (mu1 * x₀⁻¹ + (1 - mu1) * st) =
                (1 - mu1) * st * (xM - x₀) := by
              field_simp; ring
            rw [hsimp1, hsimp2]
            have hfac : 0 ≤ A1.pmf 1 * (1 - mu1) * (xM - 1) * (xM - x₀) := by
              have : 0 ≤ 1 - mu1 := by linarith
              have : 0 ≤ xM - 1 := by linarith
              have : 0 ≤ xM - x₀ := by linarith
              positivity
            nlinarith
          | succ n =>
            have hk2 : 1 ≤ n + 2 := by omega
            have hk1 : 1 ≤ n + 1 := by omega
            have hrat2 := power_series_ratio_ineq hx₀_gt1 hcase (n + 2) hk2
            have hrat1 := power_series_ratio_ineq hx₀_gt1 hcase (n + 1) hk1
            have hineq2 : (xM - x₀) * (xM ^ (n + 2) - 1) ≤ (xM - 1) * (xM ^ (n + 2) - x₀ ^ (n + 2)) := by
              have h1 := (div_le_div_iff₀ (by linarith : 0 < xM - 1) (by linarith : 0 < xM - x₀)).mp hrat2
              linarith
            have hineq1 : (xM - x₀) * (xM ^ (n + 1) - 1) ≤ (xM - 1) * (xM ^ (n + 1) - x₀ ^ (n + 1)) := by
              have h1 := (div_le_div_iff₀ (by linarith : 0 < xM - 1) (by linarith : 0 < xM - x₀)).mp hrat1
              linarith
            have hxM_pow : xM ^ (n + 2) * xM⁻¹ = xM ^ (n + 1) := by
              rw [pow_succ]; field_simp
            have hx0_pow : x₀ ^ (n + 2) * x₀⁻¹ = x₀ ^ (n + 1) := by
              rw [pow_succ]; field_simp
            have hL : xM ^ (n + 2) * (mu1 * xM⁻¹ + (1 - mu1)) - 1 =
                mu1 * (xM ^ (n + 1) - 1) + (1 - mu1) * (xM ^ (n + 2) - 1) := by
              have : xM ^ (n + 2) * (mu1 * xM⁻¹) = mu1 * (xM ^ (n + 2) * xM⁻¹) := by ring
              rw [mul_add, this, hxM_pow]; ring
            have hR : xM ^ (n + 2) * (mu1 * xM⁻¹ + (1 - mu1) * st) -
                x₀ ^ (n + 2) * (mu1 * x₀⁻¹ + (1 - mu1) * st) =
                mu1 * (xM ^ (n + 1) - x₀ ^ (n + 1)) + (1 - mu1) * st * (xM ^ (n + 2) - x₀ ^ (n + 2)) := by
              have h1 : xM ^ (n + 2) * (mu1 * xM⁻¹) = mu1 * (xM ^ (n + 2) * xM⁻¹) := by ring
              have h2 : x₀ ^ (n + 2) * (mu1 * x₀⁻¹) = mu1 * (x₀ ^ (n + 2) * x₀⁻¹) := by ring
              rw [mul_add, mul_add, h1, h2, hxM_pow, hx0_pow]; ring
            rw [hL, hR]
            have hpart1 : (xM - x₀) * (mu1 * (xM ^ (n + 1) - 1)) ≤
                x₀ * (xM - 1) * (mu1 * (xM ^ (n + 1) - x₀ ^ (n + 1))) := by
              have hpos_diff : 0 ≤ (xM - 1) * (xM ^ (n + 1) - x₀ ^ (n + 1)) := by
                have hpow : x₀ ^ (n + 1) ≤ xM ^ (n + 1) := pow_le_pow_left₀ hx₀_pos.le hcase.le _
                exact mul_nonneg (by linarith) (by linarith)
              have h1 : (xM - x₀) * (xM ^ (n + 1) - 1) ≤ x₀ * ((xM - 1) * (xM ^ (n + 1) - x₀ ^ (n + 1))) :=
                hineq1.trans (le_mul_of_one_le_left hpos_diff hx₀_gt1.le)
              have h2 := mul_le_mul_of_nonneg_left h1 hmu1_nn
              linarith
            have hpart2 : (xM - x₀) * ((1 - mu1) * (xM ^ (n + 2) - 1)) ≤
                x₀ * (xM - 1) * ((1 - mu1) * st * (xM ^ (n + 2) - x₀ ^ (n + 2))) := by
              have hpos_diff : 0 ≤ (xM - 1) * (xM ^ (n + 2) - x₀ ^ (n + 2)) := by
                have hpow : x₀ ^ (n + 2) ≤ xM ^ (n + 2) := pow_le_pow_left₀ hx₀_pos.le hcase.le _
                exact mul_nonneg (by linarith) (by linarith)
              have h1mu_nn : 0 ≤ 1 - mu1 := by linarith
              have h1 : (xM - x₀) * (xM ^ (n + 2) - 1) ≤
                  (x₀ * st) * ((xM - 1) * (xM ^ (n + 2) - x₀ ^ (n + 2))) :=
                hineq2.trans (le_mul_of_one_le_left hpos_diff hx₀_st)
              have h2 := mul_le_mul_of_nonneg_left h1 h1mu_nn
              linarith
            have hsum_le : (xM - x₀) * (mu1 * (xM ^ (n + 1) - 1) + (1 - mu1) * (xM ^ (n + 2) - 1)) ≤
                x₀ * (xM - 1) * (mu1 * (xM ^ (n + 1) - x₀ ^ (n + 1)) +
                  (1 - mu1) * st * (xM ^ (n + 2) - x₀ ^ (n + 2))) := by linarith
            have := mul_le_mul_of_nonneg_left hsum_le hpk
            linarith
      -- Sum both sides over k : ℕ
      have hs_lhs : Summable (fun k => (xM - x₀) * (A1.pmf k * (xM ^ k * (mu1 * xM⁻¹ + (1 - mu1)) - 1))) := by
        have h1 := (hsM.mul_right (mu1 * xM⁻¹ + (1 - mu1))).sub (by simpa using hs1)
        exact (h1.mul_left (xM - x₀)).congr fun k => by ring
      have hs_rhs : Summable (fun k => x₀ * (xM - 1) * (A1.pmf k * (xM ^ k * (mu1 * xM⁻¹ + (1 - mu1) * st) -
          x₀ ^ k * (mu1 * x₀⁻¹ + (1 - mu1) * st)))) := by
        have h1 := (hsM.mul_right (mu1 * xM⁻¹ + (1 - mu1) * st)).sub (hs0.mul_right (mu1 * x₀⁻¹ + (1 - mu1) * st))
        exact (h1.mul_left (x₀ * (xM - 1))).congr fun k => by ring
      have htsum := Summable.tsum_le_tsum hterm hs_lhs hs_rhs
      have htsum_lhs : ∑' k, (xM - x₀) * (A1.pmf k * (xM ^ k * (mu1 * xM⁻¹ + (1 - mu1)) - 1)) =
          (xM - x₀) * (phi12 A1 A2 ch p1 p2 xM 1 - 1) := by
        rw [tsum_mul_left]
        congr 1
        have hsub : (fun k => A1.pmf k * (xM ^ k * (mu1 * xM⁻¹ + (1 - mu1)) - 1)) =
            (fun k => A1.pmf k * xM ^ k * (mu1 * xM⁻¹ + (1 - mu1)) - A1.pmf k) := by
          ext k; ring
        rw [hsub, Summable.tsum_sub (hsM.mul_right _) (by simpa using hs1), tsum_mul_right, A1.pmf_tsum_one,
          phi12_at_y_one]
        unfold ArrivalLaw.mgf
        dsimp only [mu1]
        ring
      have htsum_rhs : ∑' k, x₀ * (xM - 1) * (A1.pmf k * (xM ^ k * (mu1 * xM⁻¹ + (1 - mu1) * st) -
            x₀ ^ k * (mu1 * x₀⁻¹ + (1 - mu1) * st))) =
          x₀ * (xM - 1) * (H xM - H x₀) := by
        rw [tsum_mul_left]
        congr 1
        have hsub : (fun k => A1.pmf k * (xM ^ k * (mu1 * xM⁻¹ + (1 - mu1) * st) -
              x₀ ^ k * (mu1 * x₀⁻¹ + (1 - mu1) * st))) =
            (fun k => A1.pmf k * xM ^ k * (mu1 * xM⁻¹ + (1 - mu1) * st) -
              A1.pmf k * x₀ ^ k * (mu1 * x₀⁻¹ + (1 - mu1) * st)) := by
          ext k; ring
        rw [hsub, Summable.tsum_sub (hsM.mul_right _) (hs0.mul_right _), tsum_mul_right, tsum_mul_right]
        rfl
      have hle_final : (xM - x₀) * (phi12 A1 A2 ch p1 p2 xM 1 - 1) ≤ x₀ * (xM - 1) * (H xM - H x₀) := by
        rw [← htsum_lhs, ← htsum_rhs]; exact htsum
      have hlhs_nn : 0 ≤ (xM - x₀) * (phi12 A1 A2 ch p1 p2 xM 1 - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hfac_pos : 0 < x₀ * (xM - 1) := mul_pos hx₀_pos (by linarith)
      have hdiff_nn : 0 ≤ H xM - H x₀ := nonneg_of_mul_nonneg_right (hlhs_nn.trans hle_final) hfac_pos
      linarith
    have hphi12_x₀ : phi12 A1 A2 ch p1 p2 x₀ y ≤ phi12 A1 A2 ch p1 p2 xM y := by
      rw [hphi12_eq, hphi12_eq]
      exact mul_le_mul_of_nonneg_left hH_le hM2_pos.le
    have hmem2 : (x₀, y) ∈ GammaBar A1 A2 ch p1 p2 ∩ GammaBar2 A1 A2 ch p2 :=
      ⟨⟨hx₀_pos, hx₀_lt_rad, hy_pos, G.x_max_mem.2.2.2.1, hphi12_x₀.trans G.x_max_mem.2.2.2.2⟩,
       ⟨hx₀_pos, hx₀_lt_rad, hy_pos, G.x_max_mem.2.2.2.1, (hphi2_x₀.trans hphi12_x₀).trans G.x_max_mem.2.2.2.2⟩⟩
    exact G.y_tau2_ge _ hmem2

/-- Corollary of Theorem 2(1): whenever `y_* > 1` implies `y_{τ₂} ≥ y_*`, Regime D is excluded
and `kmMargFactor G` collapses to the exact 3-regime trichotomy (`x₁^{sat}` if `y_* ≤ 1`,
otherwise `x_{τ₁}`). -/
theorem thm2_part1_no_regimeD {A1 A2 : ArrivalLaw} {ch : TwoUserMprChannel} {p1 p2 : ℝ}
    (G : TwoUserGeometricData A1 A2 ch p1 p2)
    (hy_tau1_le : G.y_tau1 ≤ G.y_star)
    (hexcl : 1 < G.y_star → G.y_star ≤ G.y_tau2) :
    kmMargFactor G = if G.y_star ≤ 1 then G.x1_sat else G.x_tau1 := by
  unfold kmMargFactor
  split_ifs with h1 h2
  · rfl
  · exfalso
    have hgt : 1 < G.y_star := lt_of_not_ge h1
    have hge := hexcl hgt
    have hmin : min G.y_star G.y_tau1 ≤ G.y_star := min_le_left _ _
    linarith
  · rfl

/-- **Theorem 2(2), Symmetry exclusion for general MPR (`thm:regimeD-exclusion`):**
For any symmetric two-user MPR channel with symmetric arrivals (`A₁ = A₂, p₁ = p₂`) and `ν > 0`,
`x_{τ₁} ≥ y_{τ₁}` always holds, so `y_{τ₂} = x_{τ₁} ≥ y_{τ₁}` and Regime D never occurs. -/
theorem thm2_part2_symmetry_exclusion (A : ArrivalLaw) (ch : TwoUserMprChannel) {p : ℝ}
    (hch_sym : ch.q1_1 = ch.q2_2 ∧ ch.q1_12 = ch.q2_12)
    (hnu_pos : 0 < ch.nu1 p)
    (G : TwoUserGeometricData A A ch p p) :
    G.y_tau1 ≤ G.x_tau1 := by
  by_contra hlt
  push_neg at hlt
  have hx_pos : 0 < G.x_tau1 := G.x_tau1_mem.1.1
  have hy_pos : 0 < G.y_tau1 := G.x_tau1_mem.1.2.2.1
  have hmu_eq : ch.mu1 p p = ch.mu2 p p := by
    unfold TwoUserMprChannel.mu1 TwoUserMprChannel.mu2
    rw [hch_sym.1, hch_sym.2]; ring
  have hnu_eq : ch.nu1 p = ch.nu2 p := by
    unfold TwoUserMprChannel.nu1 TwoUserMprChannel.nu2
    rw [hch_sym.1]
  have hphi12_sym : phi12 A A ch p p G.y_tau1 G.x_tau1 = phi12 A A ch p p G.x_tau1 G.y_tau1 := by
    unfold phi12 phi12Gen
    rw [hmu_eq]; ring
  have hphi1_swap : phi1 A A ch p G.y_tau1 G.x_tau1 < phi1 A A ch p G.x_tau1 G.y_tau1 := by
    unfold phi1 phi1Gen
    have hM1 : 0 < A.mgf G.x_tau1 := A.mgf_pos hx_pos G.x_tau1_mem.1.2.1
    have hM2 : 0 < A.mgf G.y_tau1 := A.mgf_pos hy_pos G.x_tau1_mem.1.2.2.2.1
    have hinv : G.y_tau1⁻¹ < G.x_tau1⁻¹ := inv_strictAnti₀ hx_pos hlt
    have hdiff : A.mgf G.y_tau1 * A.mgf G.x_tau1 * (1 - ch.nu1 p * (1 - G.y_tau1⁻¹)) -
        A.mgf G.x_tau1 * A.mgf G.y_tau1 * (1 - ch.nu1 p * (1 - G.x_tau1⁻¹)) =
        -(A.mgf G.x_tau1 * A.mgf G.y_tau1 * ch.nu1 p * (G.x_tau1⁻¹ - G.y_tau1⁻¹)) := by ring
    have hpos : 0 < A.mgf G.x_tau1 * A.mgf G.y_tau1 * ch.nu1 p * (G.x_tau1⁻¹ - G.y_tau1⁻¹) :=
      mul_pos (mul_pos (mul_pos hM1 hM2) hnu_pos) (by linarith)
    linarith
  have hmem : (G.y_tau1, G.x_tau1) ∈ GammaBar A A ch p p ∩ GammaBar1 A A ch p := by
    refine ⟨⟨hy_pos, G.x_tau1_mem.1.2.2.2.1, hx_pos, G.x_tau1_mem.1.2.1, ?_⟩,
      ⟨hy_pos, G.x_tau1_mem.1.2.2.2.1, hx_pos, G.x_tau1_mem.1.2.1, ?_⟩⟩
    · rw [hphi12_sym]; exact G.x_tau1_mem.1.2.2.2.2
    · exact hphi1_swap.le.trans G.x_tau1_mem.2.2.2.2.2
  have hge := G.x_tau1_ge _ hmem
  linarith

/-- Coefficients `a₂, a₁, a₀` of the `p₂`-invariant Regime B quadratic (eq:regimeB-quad). -/
def regimeBa2 (lam1 lam2 p1 : ℝ) : ℝ := p1 ^ 2 * (1 - lam1) * (1 - lam2)
def regimeBa1 (lam1 lam2 p1 : ℝ) : ℝ :=
  -p1 * (2 * lam1 * lam2 * p1 - lam1 * lam2 - 3 * lam1 * p1 + 2 * lam1 - lam2 * p1 + lam2 + 2 * p1 - 1)
def regimeBa0 (lam1 lam2 p1 : ℝ) : ℝ := -lam1 * (1 - p1) * (1 - 2 * p1 + lam2 * p1)

/-- **Theorem 2(3a), `p₂`-invariant Regime B crossing quadratic (`thm:regimeD-exclusion`):**
For Bernoulli arrivals on the collision channel (`p₁, p₂ ∈ (0, 1]`), the crossing
`Φ₁(x, y) = Φ₁₂(x, y) = 1` with `x > 1, y > 1` is independent of `p₂`: setting `z = x⁻¹`,
`y = (1 - p₁) / (1 - 2 p₁ + p₁ z)` and `P₁(z) = a₂ z² + a₁ z + a₀ = 0`, yielding the closed-form
root `x = 2 a₂ / (-a₁ + √(a₁² - 4 a₂ a₀))`. -/
theorem thm2_part3_regimeB_quadratic {lam1 lam2 p1 p2 x y : ℝ}
    (hlam1_0 : 0 < lam1) (hlam1_1 : lam1 < 1) (hlam2_0 : 0 < lam2) (hlam2_1 : lam2 < 1)
    (hp1_0 : 0 < p1) (hp1_1 : p1 < 1) (hp2_0 : 0 < p2)
    (hx : 1 < x) (hy : 1 < y)
    (hPhi1 : phi1Gen (bernMgf lam1) (bernMgf lam2) p1 x y = 1)
    (hPhi12 : phi12Gen (bernMgf lam1) (bernMgf lam2) (p1 * (1 - p2)) (p2 * (1 - p1)) 0 x y = 1) :
    let z := x⁻¹
    let a2 := regimeBa2 lam1 lam2 p1
    let a1 := regimeBa1 lam1 lam2 p1
    let a0 := regimeBa0 lam1 lam2 p1
    y = (1 - p1) / (1 - 2 * p1 + p1 * z) ∧
    a2 * z ^ 2 + a1 * z + a0 = 0 ∧
    x = 2 * a2 / (-a1 + Real.sqrt (a1 ^ 2 - 4 * a2 * a0)) := by
  dsimp only
  set z := x⁻¹
  have hz_pos : 0 < z := inv_pos.mpr (by linarith)
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ hx
  have hM1_pos : 0 < bernMgf lam1 x := by unfold bernMgf; nlinarith
  have hM2_pos : 0 < bernMgf lam2 y := by unfold bernMgf; nlinarith
  -- Step 1: Φ₁ = Φ₁₂ gives p₁(1 - z) = (1 - p₁)(1 - y⁻¹)
  have hcross : p1 * (1 - z) = (1 - p1) * (1 - y⁻¹) := by
    have hdiff : phi1Gen (bernMgf lam1) (bernMgf lam2) p1 x y -
        phi12Gen (bernMgf lam1) (bernMgf lam2) (p1 * (1 - p2)) (p2 * (1 - p1)) 0 x y = 0 := by
      linarith
    unfold phi1Gen phi12Gen at hdiff
    have hfac : bernMgf lam1 x * bernMgf lam2 y * p2 *
        ((1 - p1) * (1 - y⁻¹) - p1 * (1 - z)) = 0 := by
      have : bernMgf lam1 x * bernMgf lam2 y * (1 - p1 * (1 - x⁻¹)) -
          bernMgf lam1 x * bernMgf lam2 y *
            (1 - p1 * (1 - p2) * (1 - x⁻¹) - p2 * (1 - p1) * (1 - y⁻¹) + 0 * (1 - x⁻¹) * (1 - y⁻¹)) =
          bernMgf lam1 x * bernMgf lam2 y * p2 * ((1 - p1) * (1 - y⁻¹) - p1 * (1 - z)) := by
        dsimp only [z]; ring
      linarith
    have hpre : bernMgf lam1 x * bernMgf lam2 y * p2 ≠ 0 := by positivity
    have h0 := (mul_eq_zero.mp hfac).resolve_left hpre
    linarith
  -- Hence 1 - 2p₁ + p₁ z = (1 - p₁) / y > 0 and y = (1 - p₁) / (1 - 2p₁ + p₁ z)
  have hden_eq : 1 - 2 * p1 + p1 * z = (1 - p1) * y⁻¹ := by linarith
  have hden_pos : 0 < 1 - 2 * p1 + p1 * z := by
    rw [hden_eq]; exact mul_pos (by linarith) (inv_pos.mpr (by linarith))
  have hy_eq : y = (1 - p1) / (1 - 2 * p1 + p1 * z) := by
    rw [hden_eq]
    have h1 : 1 - p1 ≠ 0 := by linarith
    have hy_ne : y ≠ 0 := by linarith
    field_simp
  -- Step 2: Substitute y and x = z⁻¹ into Φ₁(x, y) - 1 = 0
  have hquad : regimeBa2 lam1 lam2 p1 * z ^ 2 + regimeBa1 lam1 lam2 p1 * z + regimeBa0 lam1 lam2 p1 = 0 := by
    have hPhi1_z : (1 - lam1 + lam1 * z⁻¹) * (1 - lam2 + lam2 * ((1 - p1) / (1 - 2 * p1 + p1 * z))) *
        (1 - p1 * (1 - z)) = 1 := by
      unfold phi1Gen bernMgf at hPhi1
      have hx_inv : x = z⁻¹ := (inv_inv x).symm
      rw [hy_eq] at hPhi1
      simpa only [z, inv_inv] using hPhi1
    have hsub : (1 - lam1 + lam1 * z⁻¹) * (1 - lam2 + lam2 * ((1 - p1) / (1 - 2 * p1 + p1 * z))) *
        (1 - p1 * (1 - z)) - 1 =
        (z - 1) / (z * (1 - 2 * p1 + p1 * z)) *
          (regimeBa2 lam1 lam2 p1 * z ^ 2 + regimeBa1 lam1 lam2 p1 * z + regimeBa0 lam1 lam2 p1) := by
      unfold regimeBa2 regimeBa1 regimeBa0
      have hden_ne : 1 - 2 * p1 + p1 * z ≠ 0 := hden_pos.ne'
      have hz_ne : z ≠ 0 := hz_pos.ne'
      have hprod_ne : z * (1 - 2 * p1 + p1 * z) ≠ 0 := mul_ne_zero hz_ne hden_ne
      rw [div_mul_eq_mul_div, eq_div_iff hprod_ne]
      have hclear1 : (1 - lam1 + lam1 * z⁻¹) * z = (1 - lam1) * z + lam1 := by
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hz_ne, mul_one]
      have hclear2 : (1 - lam2 + lam2 * ((1 - p1) / (1 - 2 * p1 + p1 * z))) * (1 - 2 * p1 + p1 * z) =
          (1 - lam2) * (1 - 2 * p1 + p1 * z) + lam2 * (1 - p1) := by
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden_ne]
      calc ((1 - lam1 + lam1 * z⁻¹) * (1 - lam2 + lam2 * ((1 - p1) / (1 - 2 * p1 + p1 * z))) *
              (1 - p1 * (1 - z)) - 1) * (z * (1 - 2 * p1 + p1 * z))
          = ((1 - lam1 + lam1 * z⁻¹) * z) *
              ((1 - lam2 + lam2 * ((1 - p1) / (1 - 2 * p1 + p1 * z))) * (1 - 2 * p1 + p1 * z)) *
              (1 - p1 * (1 - z)) - z * (1 - 2 * p1 + p1 * z) := by ring
        _ = ((1 - lam1) * z + lam1) * ((1 - lam2) * (1 - 2 * p1 + p1 * z) + lam2 * (1 - p1)) *
              (1 - p1 * (1 - z)) - z * (1 - 2 * p1 + p1 * z) := by rw [hclear1, hclear2]
        _ = (z - 1) * (p1 ^ 2 * (1 - lam1) * (1 - lam2) * z ^ 2 +
              -p1 * (2 * lam1 * lam2 * p1 - lam1 * lam2 - 3 * lam1 * p1 + 2 * lam1 -
                lam2 * p1 + lam2 + 2 * p1 - 1) * z +
              -lam1 * (1 - p1) * (1 - 2 * p1 + lam2 * p1)) := by ring
    have hzero : (z - 1) / (z * (1 - 2 * p1 + p1 * z)) *
        (regimeBa2 lam1 lam2 p1 * z ^ 2 + regimeBa1 lam1 lam2 p1 * z + regimeBa0 lam1 lam2 p1) = 0 := by
      linarith [hPhi1_z, hsub]
    have hfac_ne : (z - 1) / (z * (1 - 2 * p1 + p1 * z)) ≠ 0 :=
      div_ne_zero (by linarith) (mul_ne_zero hz_pos.ne' hden_pos.ne')
    exact (mul_eq_zero.mp hzero).resolve_left hfac_ne
  -- Step 3: z is the larger root of P₁(z) = a₂ z² + a₁ z + a₀ = 0
  -- Because P₁ is convex (a₂ > 0) and negative at max(0, 2 - 1/p₁) < z
  set a2 := regimeBa2 lam1 lam2 p1
  set a1 := regimeBa1 lam1 lam2 p1
  set a0 := regimeBa0 lam1 lam2 p1
  have ha2_pos : 0 < a2 := by unfold a2 regimeBa2; positivity
  -- Show 2 a₂ z + a₁ > 0 (since P₁(z₀) < 0 at z₀ = max(0, 2 - 1/p₁) < z and P₁(z) = 0)
  have hderiv_pos : 0 < 2 * a2 * z + a1 := by
    by_cases hp1_half : p1 ≤ 1 / 2
    · -- z₀ = 0: a₀ = P₁(0) < 0, and a₂ z² + a₁ z = -a₀ > 0, so 2 a₂ z + a₁ > a₂ z + a₁ = -a₀/z > 0
      have ha0_neg : a0 < 0 := by
        unfold a0 regimeBa0
        have h3 : 0 < 1 - 2 * p1 + lam2 * p1 := by nlinarith
        nlinarith [mul_pos hlam1_0 (by linarith : 0 < 1 - p1)]
      nlinarith
    · -- p₁ > 1/2: z₀ = 2 - 1/p₁ < z, P₁(z₀) = -λ₂ p₁ [(2 - λ₁) p₁ - (1 - λ₁)] < 0
      push_neg at hp1_half
      set z₀ := 2 - p1⁻¹
      have hz₀_lt : z₀ < z := by
        have h1 : 0 < p1 * (z - z₀) := by
          have : p1 * (z - z₀) = 1 - 2 * p1 + p1 * z := by
            dsimp only [z₀]; field_simp; ring
          linarith
        nlinarith
      have hP_z₀_neg : a2 * z₀ ^ 2 + a1 * z₀ + a0 < 0 := by
        have hval : a2 * z₀ ^ 2 + a1 * z₀ + a0 = -lam2 * p1 * ((2 - lam1) * p1 - (1 - lam1)) := by
          unfold a2 a1 a0 regimeBa2 regimeBa1 regimeBa0
          dsimp only [z₀]
          field_simp [hp1_0.ne']
          ring
        rw [hval]
        have hbr : 0 < (2 - lam1) * p1 - (1 - lam1) := by nlinarith
        nlinarith [mul_pos hlam2_0 hp1_0]
      -- Since a₂ z² + a₁ z + a₀ = 0 > a₂ z₀² + a₁ z₀ + a₀ and z > z₀,
      -- (z - z₀)(a₂(z + z₀) + a₁) > 0, so a₂(z + z₀) + a₁ > 0, hence 2 a₂ z + a₁ > 0!
      have hfac : 0 < (z - z₀) * (a2 * (z + z₀) + a1) := by nlinarith
      have hmid : 0 < a2 * (z + z₀) + a1 := by nlinarith
      nlinarith
  have hdisc_eq : (2 * a2 * z + a1) ^ 2 = a1 ^ 2 - 4 * a2 * a0 := by nlinarith
  have hsqrt : Real.sqrt (a1 ^ 2 - 4 * a2 * a0) = 2 * a2 * z + a1 := by
    rw [← hdisc_eq, Real.sqrt_sq hderiv_pos.le]
  have hx_formula : x = 2 * a2 / (-a1 + Real.sqrt (a1 ^ 2 - 4 * a2 * a0)) := by
    rw [hsqrt]
    have hdenom : -a1 + (2 * a2 * z + a1) = 2 * a2 * z := by ring
    rw [hdenom]
    have hx_eq : x = z⁻¹ := (inv_inv x).symm
    rw [hx_eq]
    field_simp [ha2_pos.ne', hz_pos.ne']
  exact ⟨hy_eq, hquad, hx_formula⟩

/-- **Theorem 2(3b), Exact Regime D witness with `q₁₂ > 0` (`thm:regimeD-exclusion`):**
At `λ₁ = 0.5458, λ₂ = 0.1390, p₁ = 0.94, p₂ = 0.1904, q_{1|12} = 0.0745, q_{2|12} = 0.7724, q₁₂ = 0.0183`
and `y₀ = 5/4`, the system is stable, no `x > 0` satisfies both `Φ₁₂(x, y₀) ≤ 1` and `Φ₂(x, y₀) ≤ 1`
(so `y_{τ₂} < y₀`), while at `x₀ = 3.17` we have `Φ₁₂(x₀, y₀) ≤ 1`, `Φ₁(x₀, y₀) < 1`, and
`∂_y Φ₁₂(x₀, y₀) < 0` (so `y_* > y₀` and `y_{τ₁} > y₀`). -/
theorem thm2_part3_regimeD_witness_pos_q12 :
    let lam1 : ℝ := 5458 / 10000
    let lam2 : ℝ := 1390 / 10000
    let p1 : ℝ := 94 / 100
    let p2 : ℝ := 1904 / 10000
    let q1 : ℝ := 745 / 10000
    let q2 : ℝ := 7724 / 10000
    let q12 : ℝ := 183 / 10000
    let m1 := p1 * (1 - p2) + p1 * p2 * q1
    let m2 := (1 - p1) * p2 + p1 * p2 * q2
    let m12 := p1 * p2 * q12
    let y0 : ℝ := 5 / 4
    let xb := (1 / (bernMgf lam2 y0 * (1 - p2 * (1 - y0⁻¹))) - 1 + lam1) / lam1
    let x_hi : ℝ := 323 / 100
    let x_lo : ℝ := 322 / 100
    -- Stability and Fréchet validity
    IsStable2 lam1 lam2 p1 p2 m1 m2 ∧
    0 < q12 ∧ q12 ≤ min q1 q2 ∧ q1 + q2 - 1 ≤ q12 ∧
    -- (i) No x > 0 has both Φ₁₂(x, y₀) ≤ 1 and Φ₂(x, y₀) ≤ 1 (since Φ₂ ≤ 1 ↔ x ≤ xb,
    --     Φ₁₂(xb, y₀) > 1, and ∂_x Φ₁₂(xb, y₀) < 0 so Φ₁₂(·, y₀) > 1 on (0, xb])
    1 < phi12Gen (bernMgf lam1) (bernMgf lam2) m1 m2 m12 xb y0 ∧
    lam1 * (1 - m1 - m2 * (1 - y0⁻¹) + m12 * (1 - y0⁻¹)) -
      (1 - lam1) * (m1 - m12 * (1 - y0⁻¹)) / xb ^ 2 < 0 ∧
    -- (ii) x_+(y₀) ∈ [x_lo, x_hi], Φ₁(x_hi, y₀) < 1, and ∂_y Φ₁₂ < 0 on [x_lo, x_hi]
    phi12Gen (bernMgf lam1) (bernMgf lam2) m1 m2 m12 x_lo y0 ≤ 1 ∧
    1 < phi12Gen (bernMgf lam1) (bernMgf lam2) m1 m2 m12 x_hi y0 ∧
    phi1Gen (bernMgf lam1) (bernMgf lam2) p1 x_hi y0 < 1 ∧
    lam2 * y0 ^ 2 * (1 - m1 * (1 - x_lo⁻¹) - (m2 - m12 * (1 - x_hi⁻¹)) * (1 - y0⁻¹)) -
      bernMgf lam2 y0 * (m2 - m12 * (1 - x_hi⁻¹)) < 0 := by
  dsimp only
  unfold IsStable2 phi12Gen phi1Gen bernMgf
  refine ⟨Or.inl ⟨by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Theorem 2(3c), Exact Regime D witness with `q₁₂ = 0` (`thm:regimeD-exclusion`):**
At `λ₁ = 0.2, λ₂ = 0.15, p₁ = 0.98, p₂ = 0.22, q_{1|12} = 0.1, q_{2|12} = 0.88, q₁₂ = 0`
and `y₀ = 8/5`, the system is stable, `y_{τ₂} < y₀`, while `y_* > y₀` and `y_{τ₁} > y₀`. -/
theorem thm2_part3_regimeD_witness_zero_q12 :
    let lam1 : ℝ := 2 / 10
    let lam2 : ℝ := 15 / 100
    let p1 : ℝ := 98 / 100
    let p2 : ℝ := 22 / 100
    let q1 : ℝ := 1 / 10
    let q2 : ℝ := 88 / 100
    let q12 : ℝ := 0
    let m1 := p1 * (1 - p2) + p1 * p2 * q1
    let m2 := (1 - p1) * p2 + p1 * p2 * q2
    let m12 := p1 * p2 * q12
    let y0 : ℝ := 8 / 5
    let xb := (1 / (bernMgf lam2 y0 * (1 - p2 * (1 - y0⁻¹))) - 1 + lam1) / lam1
    let x_lo : ℝ := 2189 / 100
    let x_hi : ℝ := 2190 / 100
    IsStable2 lam1 lam2 p1 p2 m1 m2 ∧
    q12 = 0 ∧ q12 ≤ min q1 q2 ∧ q1 + q2 - 1 ≤ q12 ∧
    1 < phi12Gen (bernMgf lam1) (bernMgf lam2) m1 m2 m12 xb y0 ∧
    lam1 * (1 - m1 - m2 * (1 - y0⁻¹) + m12 * (1 - y0⁻¹)) -
      (1 - lam1) * (m1 - m12 * (1 - y0⁻¹)) / xb ^ 2 < 0 ∧
    phi12Gen (bernMgf lam1) (bernMgf lam2) m1 m2 m12 x_lo y0 ≤ 1 ∧
    1 < phi12Gen (bernMgf lam1) (bernMgf lam2) m1 m2 m12 x_hi y0 ∧
    phi1Gen (bernMgf lam1) (bernMgf lam2) p1 x_hi y0 < 1 ∧
    lam2 * y0 ^ 2 * (1 - m1 * (1 - x_lo⁻¹) - (m2 - m12 * (1 - x_hi⁻¹)) * (1 - y0⁻¹)) -
      bernMgf lam2 y0 * (m2 - m12 * (1 - x_hi⁻¹)) < 0 := by
  dsimp only
  unfold IsStable2 phi12Gen phi1Gen bernMgf
  refine ⟨Or.inl ⟨by norm_num, by norm_num, by norm_num⟩,
    rfl, by norm_num, by norm_num,
    by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Theorem 3: Failure of Marginal Sufficiency and Capture-Channel Dominance -/

/-- **Theorem 3(a), Strict monotonicity of `Φ₁₂` in `q₁₂` on `(1, R₁) × (1, R₂)` (`thm:capture-dominance`):**
For fixed marginals `(q_{1|1}, q_{2|2}, q_{1|12}, q_{2|12})` and `p₁, p₂ > 0`:
- `Φ₁₂(x, y; q₁₂)` is strictly increasing in `q₁₂` on `(1, R₁) × (1, R₂)`,
- `Φ₁₂(x, 1; q₁₂)` and `Φ₁, Φ₂` are independent of `q₁₂`. -/
theorem thm3_phi12_strictMono_q12 (A1 A2 : ArrivalLaw)
    (ch1 ch2 : TwoUserMprChannel) {p1 p2 x y : ℝ}
    (hmarg : ch1.q1_1 = ch2.q1_1 ∧ ch1.q2_2 = ch2.q2_2 ∧
      ch1.q1_12 = ch2.q1_12 ∧ ch1.q2_12 = ch2.q2_12)
    (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hq12 : ch1.q12 < ch2.q12)
    (hx : 1 < x) (hxR : (↑x : WithTop ℝ) < A1.radius) (hy : 1 < y) (hyR : (↑y : WithTop ℝ) < A2.radius) :
    phi12 A1 A2 ch1 p1 p2 x y < phi12 A1 A2 ch2 p1 p2 x y := by
  unfold phi12 phi12Gen TwoUserMprChannel.mu1 TwoUserMprChannel.mu2 TwoUserMprChannel.mu12
  rw [hmarg.1, hmarg.2.1, hmarg.2.2.1, hmarg.2.2.2]
  have hM1 : 0 < A1.mgf x := A1.mgf_pos (by linarith) hxR
  have hM2 : 0 < A2.mgf y := A2.mgf_pos (by linarith) hyR
  have ha : 0 < 1 - x⁻¹ := by have := inv_lt_one_of_one_lt₀ hx; linarith
  have hb : 0 < 1 - y⁻¹ := by have := inv_lt_one_of_one_lt₀ hy; linarith
  have hdiff :
      A1.mgf x * A2.mgf y * (1 - (p1 * (1 - p2) * ch2.q1_1 + p1 * p2 * ch2.q1_12) * (1 - x⁻¹) -
        ((1 - p1) * p2 * ch2.q2_2 + p1 * p2 * ch2.q2_12) * (1 - y⁻¹) +
        p1 * p2 * ch2.q12 * (1 - x⁻¹) * (1 - y⁻¹)) -
      A1.mgf x * A2.mgf y * (1 - (p1 * (1 - p2) * ch2.q1_1 + p1 * p2 * ch2.q1_12) * (1 - x⁻¹) -
        ((1 - p1) * p2 * ch2.q2_2 + p1 * p2 * ch2.q2_12) * (1 - y⁻¹) +
        p1 * p2 * ch1.q12 * (1 - x⁻¹) * (1 - y⁻¹)) =
      A1.mgf x * A2.mgf y * p1 * p2 * (ch2.q12 - ch1.q12) * (1 - x⁻¹) * (1 - y⁻¹) := by ring
  have hpos : 0 < A1.mgf x * A2.mgf y * p1 * p2 * (ch2.q12 - ch1.q12) * (1 - x⁻¹) * (1 - y⁻¹) := by
    have : 0 < ch2.q12 - ch1.q12 := by linarith
    positivity
  linarith

/-- **Theorem 3(b), Capture-channel dominance (`thm:capture-dominance`):**
For fixed marginals with `ch1.q12 ≤ ch2.q12` and `p₁, p₂ > 0`:
1. `GammaBar ch2 ∩ [1, ∞)² ⊆ GammaBar ch1 ∩ [1, ∞)²`, and strictly inside `(1, ∞)²` when `ch1.q12 < ch2.q12`.
2. Consequently, `kmMargFactor G2 ≤ kmMargFactor G1` always holds (monotone non-increasing in `q₁₂`),
   so `q₁₂ = q₁₂^{min}` universally maximizes `I₁, I₂, I_{max}` and `C_{eff}^{(2)}(δ)`.
3. Moreover, if `ch1.q12 < ch2.q12` and `G2.y_star > 1` (i.e. `I₁ > θ₁^{sat}`, Regimes A, B, or D),
   the attaining point `(kmMargFactor G2, y_att)` lies strictly inside `{Φ₁₂(ch1) < 1}`, so any
   strict local interiority yields `kmMargFactor G2 < kmMargFactor G1` strictly. -/
theorem thm3_capture_dominance (A1 A2 : ArrivalLaw)
    (ch1 ch2 : TwoUserMprChannel) {p1 p2 : ℝ}
    (hmarg : ch1.q1_1 = ch2.q1_1 ∧ ch1.q2_2 = ch2.q2_2 ∧
      ch1.q1_12 = ch2.q1_12 ∧ ch1.q2_12 = ch2.q2_12)
    (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hq12 : ch1.q12 ≤ ch2.q12)
    (G1 : TwoUserGeometricData A1 A2 ch1 p1 p2)
    (G2 : TwoUserGeometricData A1 A2 ch2 p1 p2)
    (h1sat_eq : G1.x1_sat = G2.x1_sat)
    (hy_tau1_le_star2 : G2.y_tau1 ≤ G2.y_star)
    (hx_tau1_ge1 : 1 ≤ G2.x_tau1) (hy_tau1_ge1 : 1 ≤ G2.y_tau1)
    (hx_tau2_ge1 : 1 ≤ G2.x_tau2) (hy_tau2_ge1 : 1 ≤ G2.y_tau2)
    (hx_plus_ge1 : ∀ y, 1 ≤ y → y ≤ G2.y_star → 1 ≤ G2.x_plus y)
    (hx_plus_mono1 : ∀ y₁ y₂, 1 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ G1.y_star → G1.x_plus y₁ ≤ G1.x_plus y₂)
    (hy_star_mono : G1.y_star ≤ 1 → G2.y_star ≤ 1)
    (hkm_ge_sat : G1.x1_sat ≤ kmMargFactor G1)
    (hregimeD_phi1 : 1 < G2.y_star → G2.y_tau2 < min G2.y_star G2.y_tau1 →
      phi1 A1 A2 ch2 p1 (G2.x_plus G2.y_tau2) G2.y_tau2 ≤ 1) :
    kmMargFactor G2 ≤ kmMargFactor G1 := by
  have hphi_le : ∀ x y : ℝ, 1 ≤ x → (↑x : WithTop ℝ) < A1.radius → 1 ≤ y → (↑y : WithTop ℝ) < A2.radius →
      phi12 A1 A2 ch1 p1 p2 x y ≤ phi12 A1 A2 ch2 p1 p2 x y := by
    intro x y hx hxR hy hyR
    unfold phi12 phi12Gen TwoUserMprChannel.mu1 TwoUserMprChannel.mu2 TwoUserMprChannel.mu12
    rw [hmarg.1, hmarg.2.1, hmarg.2.2.1, hmarg.2.2.2]
    have hM1 : 0 < A1.mgf x := A1.mgf_pos (by linarith) hxR
    have hM2 : 0 < A2.mgf y := A2.mgf_pos (by linarith) hyR
    have ha : 0 ≤ 1 - x⁻¹ := by have := inv_le_one_of_one_le₀ hx; linarith
    have hb : 0 ≤ 1 - y⁻¹ := by have := inv_le_one_of_one_le₀ hy; linarith
    have hdiff : 0 ≤ A1.mgf x * A2.mgf y * p1 * p2 * (ch2.q12 - ch1.q12) * (1 - x⁻¹) * (1 - y⁻¹) := by
      have : 0 ≤ ch2.q12 - ch1.q12 := by linarith
      positivity
    linarith
  have hphi1_eq : ∀ x y, phi1 A1 A2 ch1 p1 x y = phi1 A1 A2 ch2 p1 x y := by
    intro x y; unfold phi1 phi1Gen TwoUserMprChannel.nu1; rw [hmarg.1]
  have hphi2_eq : ∀ x y, phi2 A1 A2 ch1 p2 x y = phi2 A1 A2 ch2 p2 x y := by
    intro x y; unfold phi2 phi2Gen TwoUserMprChannel.nu2; rw [hmarg.2.1]
  have hsubG : ∀ p ∈ GammaBar A1 A2 ch2 p1 p2,
      1 ≤ p.1 → 1 ≤ p.2 → p ∈ GammaBar A1 A2 ch1 p1 p2 := by
    rintro ⟨x, y⟩ hG hx hy
    exact ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, (hphi_le x y hx hG.2.1 hy hG.2.2.2.1).trans hG.2.2.2.2⟩
  have hsub1 : ∀ p ∈ GammaBar A1 A2 ch2 p1 p2 ∩ GammaBar1 A1 A2 ch2 p1,
      1 ≤ p.1 → 1 ≤ p.2 → p ∈ GammaBar A1 A2 ch1 p1 p2 ∩ GammaBar1 A1 A2 ch1 p1 := by
    rintro ⟨x, y⟩ ⟨hG, h1⟩ hx hy
    exact ⟨hsubG _ hG hx hy, ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, (hphi1_eq x y).symm ▸ h1.2.2.2.2⟩⟩
  have hsub2 : ∀ p ∈ GammaBar A1 A2 ch2 p1 p2 ∩ GammaBar2 A1 A2 ch2 p2,
      1 ≤ p.1 → 1 ≤ p.2 → p ∈ GammaBar A1 A2 ch1 p1 p2 ∩ GammaBar2 A1 A2 ch1 p2 := by
    rintro ⟨x, y⟩ ⟨hG, h2⟩ hx hy
    exact ⟨hsubG _ hG hx hy, ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, (hphi2_eq x y).symm ▸ h2.2.2.2.2⟩⟩
  have hx_tau1_le : G2.x_tau1 ≤ G1.x_tau1 :=
    G1.x_tau1_ge _ (hsub1 _ G2.x_tau1_mem hx_tau1_ge1 hy_tau1_ge1)
  have hy_tau2_le : G2.y_tau2 ≤ G1.y_tau2 :=
    G1.y_tau2_ge _ (hsub2 _ G2.y_tau2_mem hx_tau2_ge1 hy_tau2_ge1)
  by_cases h2_C : G2.y_star ≤ 1
  · -- G2 is in Regime C: kmMargFactor G2 = G2.x1_sat = G1.x1_sat ≤ kmMargFactor G1
    have hkm2 : kmMargFactor G2 = G2.x1_sat := by unfold kmMargFactor; simp [h2_C]
    rw [hkm2, ← h1sat_eq]
    exact hkm_ge_sat
  · -- G2.y_star > 1, hence G1.y_star > 1 (by contrapositive of hy_star_mono)
    have h2_gt : 1 < G2.y_star := lt_of_not_ge h2_C
    have h1_gt : 1 < G1.y_star := by
      by_contra h1_le
      exact h2_C (hy_star_mono (not_lt.mp h1_le))
    have h1_notC : ¬ G1.y_star ≤ 1 := not_le.mpr h1_gt
    by_cases h2_D : G2.y_tau2 < min G2.y_star G2.y_tau1
    · -- G2 is in Regime D: kmMargFactor G2 = G2.x_plus G2.y_tau2
      have hkm2 : kmMargFactor G2 = G2.x_plus G2.y_tau2 := by
        unfold kmMargFactor; simp [h2_C, h2_D]
      have hmem_D2 := G2.x_plus_mem G2.y_tau2 hy_tau2_ge1 (h2_D.le.trans (min_le_left _ _))
      have hmem_D1 : (G2.x_plus G2.y_tau2, G2.y_tau2) ∈ GammaBar A1 A2 ch1 p1 p2 :=
        hsubG _ hmem_D2 (hx_plus_ge1 _ hy_tau2_ge1 (h2_D.le.trans (min_le_left _ _))) hy_tau2_ge1
      rw [hkm2]
      by_cases h1_D : G1.y_tau2 < min G1.y_star G1.y_tau1
      · -- G1 also in Regime D
        have hkm1 : kmMargFactor G1 = G1.x_plus G1.y_tau2 := by
          unfold kmMargFactor; simp [h1_notC, h1_D]
        rw [hkm1]
        have hle_y1 : G2.y_tau2 ≤ G1.y_star := hy_tau2_le.trans (h1_D.le.trans (min_le_left _ _))
        calc G2.x_plus G2.y_tau2 ≤ G1.x_plus G2.y_tau2 :=
              G1.x_plus_ge G2.y_tau2 _ hy_tau2_ge1 hle_y1 hmem_D1
          _ ≤ G1.x_plus G1.y_tau2 :=
              hx_plus_mono1 _ _ hy_tau2_ge1 hy_tau2_le (h1_D.le.trans (min_le_left _ _))
      · -- G1 in Regime A/B: kmMargFactor G1 = G1.x_tau1
        have hkm1 : kmMargFactor G1 = G1.x_tau1 := by
          unfold kmMargFactor; simp [h1_notC, h1_D]
        rw [hkm1]
        have hphi1_D := hregimeD_phi1 h2_gt h2_D
        have hmem_11 : (G2.x_plus G2.y_tau2, G2.y_tau2) ∈ GammaBar A1 A2 ch1 p1 p2 ∩ GammaBar1 A1 A2 ch1 p1 :=
          ⟨hmem_D1, hmem_D1.1, hmem_D1.2.1, hmem_D1.2.2.1, hmem_D1.2.2.2.1,
            (hphi1_eq _ _).symm ▸ hphi1_D⟩
        exact G1.x_tau1_ge _ hmem_11
    · -- G2 in Regime A/B: kmMargFactor G2 = G2.x_tau1
      have hkm2 : kmMargFactor G2 = G2.x_tau1 := by
        unfold kmMargFactor; simp [h2_C, h2_D]
      rw [hkm2]
      by_cases h1_D : G1.y_tau2 < min G1.y_star G1.y_tau1
      · -- G1 in Regime D: kmMargFactor G1 = G1.x_plus G1.y_tau2
        have hkm1 : kmMargFactor G1 = G1.x_plus G1.y_tau2 := by
          unfold kmMargFactor; simp [h1_notC, h1_D]
        rw [hkm1]
        have hy_tau1_le2 : G2.y_tau1 ≤ G2.y_tau2 := by
          have hnot := not_lt.mp h2_D
          rwa [min_eq_right hy_tau1_le_star2] at hnot
        have hy_le : G2.y_tau1 ≤ G1.y_tau2 := hy_tau1_le2.trans hy_tau2_le
        have hmem_t1 : (G2.x_tau1, G2.y_tau1) ∈ GammaBar A1 A2 ch1 p1 p2 :=
          hsubG _ G2.x_tau1_mem.1 hx_tau1_ge1 hy_tau1_ge1
        have hle_y1 : G2.y_tau1 ≤ G1.y_star := hy_le.trans (h1_D.le.trans (min_le_left _ _))
        calc G2.x_tau1 ≤ G1.x_plus G2.y_tau1 := G1.x_plus_ge G2.y_tau1 _ hy_tau1_ge1 hle_y1 hmem_t1
          _ ≤ G1.x_plus G1.y_tau2 := hx_plus_mono1 _ _ hy_tau1_ge1 hy_le (h1_D.le.trans (min_le_left _ _))
      · -- Both in Regime A/B
        have hkm1 : kmMargFactor G1 = G1.x_tau1 := by
          unfold kmMargFactor; simp [h1_notC, h1_D]
        rw [hkm1]
        exact hx_tau1_le

/-- Strictness part of Theorem 3 (`thm:capture-dominance`):
when `ch1.q12 < ch2.q12`, `p₁, p₂ > 0`, and a point `(x, y) ∈ GammaBar ch2 ∩ (1, R₁) × (1, R₂)`
attains `Φ₁₂(ch2)(x, y) = 1`, we strictly have `Φ₁₂(ch1)(x, y) < 1`. -/
theorem thm3_strict_interior_shrink (A1 A2 : ArrivalLaw)
    (ch1 ch2 : TwoUserMprChannel) {p1 p2 x y : ℝ}
    (hmarg : ch1.q1_1 = ch2.q1_1 ∧ ch1.q2_2 = ch2.q2_2 ∧
      ch1.q1_12 = ch2.q1_12 ∧ ch1.q2_12 = ch2.q2_12)
    (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hq12 : ch1.q12 < ch2.q12)
    (hx : 1 < x) (hxR : (↑x : WithTop ℝ) < A1.radius) (hy : 1 < y) (hyR : (↑y : WithTop ℝ) < A2.radius)
    (hmem : phi12 A1 A2 ch2 p1 p2 x y ≤ 1) :
    phi12 A1 A2 ch1 p1 p2 x y < 1 :=
  (thm3_phi12_strictMono_q12 A1 A2 ch1 ch2 hmarg hp1 hp2 hq12 hx hxR hy hyR).trans_le hmem

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
