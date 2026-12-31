module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Stationary queue laws and external inputs

The stationary balance equations define the marginal tail. The cited
random-walk reduction is a target, not a verified result. The abstract
spectral hypotheses below do not by themselves establish their
applicability. The logarithmic tail deduction assumes a geometric bound.
-/

@[expose] public section
noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### 1. Kobayashi–Miyazawa (2014) / Miyazawa (2009) 2D Reflected Random Walk Theorem -/

/-- The geometric parameters of a non-degenerate stable 2D reflected random walk
(`μ₁ > 0, μ₂ > 0`) arising from two-user slotted ALOHA:
- `(x_max, y_star)` maximizes `x` over `Γ̄`,
- `(x_tau1, y_tau1)` maximizes `x` over `Γ̄ ∩ Γ̄₁`,
- `(x_tau2, y_tau2)` maximizes `y` over `Γ̄ ∩ Γ̄₂`,
- `x1_sat > 1` in Regime C solves `Φ₁₂(x1_sat, 1) = 1`,
- `x_plus(y)` is the larger `x`-root of `Φ₁₂(x, y) = 1`. -/
structure TwoUserGeometricData (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 p2 : ℝ) where
  x_max : ℝ
  y_star : ℝ
  x_tau1 : ℝ
  y_tau1 : ℝ
  x_tau2 : ℝ
  y_tau2 : ℝ
  x1_sat : ℝ
  x_plus : ℝ → ℝ
  x_max_mem : (x_max, y_star) ∈ GammaBar A1 A2 ch p1 p2
  x_max_ge : ∀ p ∈ GammaBar A1 A2 ch p1 p2, p.1 ≤ x_max
  x_tau1_mem : (x_tau1, y_tau1) ∈ GammaBar A1 A2 ch p1 p2 ∩ GammaBar1 A1 A2 ch p1
  x_tau1_ge : ∀ p ∈ GammaBar A1 A2 ch p1 p2 ∩ GammaBar1 A1 A2 ch p1, p.1 ≤ x_tau1
  y_tau2_mem : (x_tau2, y_tau2) ∈ GammaBar A1 A2 ch p1 p2 ∩ GammaBar2 A1 A2 ch p2
  y_tau2_ge : ∀ p ∈ GammaBar A1 A2 ch p1 p2 ∩ GammaBar2 A1 A2 ch p2, p.2 ≤ y_tau2
  x1_sat_gt_one : y_star ≤ 1 → 1 < x1_sat
  x1_sat_lt_rad : y_star ≤ 1 → (↑x1_sat : WithTop ℝ) < A1.radius
  x1_sat_eq : y_star ≤ 1 → phi12 A1 A2 ch p1 p2 x1_sat 1 = 1
  x_plus_mem : ∀ y, 1 ≤ y → y ≤ y_star → (x_plus y, y) ∈ GammaBar A1 A2 ch p1 p2
  x_plus_eq : ∀ y, 1 ≤ y → y ≤ y_star → phi12 A1 A2 ch p1 p2 (x_plus y) y = 1
  x_plus_ge : ∀ y x, 1 ≤ y → y ≤ y_star → (x, y) ∈ GammaBar A1 A2 ch p1 p2 → x ≤ x_plus y

/-- The four-regime Kobayashi–Miyazawa (2014) marginal decay factor `x_{marg,1}`:
- Regime C (`y_* ≤ 1`): `x_1^{sat}`
- Regime B (`y_* > 1, y_{τ₁} < y_*, y_{τ₁} ≤ y_{τ₂}`): `x_{τ₁}` (= `x_{c1}`)
- Regime A (`y_* > 1, y_{τ₁} = y_* ≤ y_{τ₂}`): `x_max`
- Regime D (`y_* > 1, y_{τ₂} < min(y_*, y_{τ₁})`): `x_+(y_{τ₂})`. -/
def kmMargFactor {A1 A2 : ArrivalLaw} {ch : TwoUserMprChannel} {p1 p2 : ℝ}
    (G : TwoUserGeometricData A1 A2 ch p1 p2) : ℝ :=
  if G.y_star ≤ 1 then G.x1_sat
  else if G.y_tau2 < min G.y_star G.y_tau1 then G.x_plus G.y_tau2
  else G.x_tau1

/-- Probability of a single queue reaching 'next' from its post-departure length. -/
def arrivalTransition (A : ArrivalLaw) (post next : ℕ) : ℝ :=
  if post ≤ next then A.pmf (next - post) else 0

/-- Two-user kernel. At the origin both departures are zero. On an axis only
the active queue can depart. In the interior the four weights are determined
by the two unconditional success probabilities and the joint probability. -/
def queueKernel (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 p2 : ℝ)
    (q r : ℕ × ℕ) : ℝ :=
  let a := if q.1 = 0 then 0 else if q.2 = 0 then ch.nu1 p1 else ch.mu1 p1 p2
  let b := if q.2 = 0 then 0 else if q.1 = 0 then ch.nu2 p2 else ch.mu2 p1 p2
  let c := if q.1 = 0 ∨ q.2 = 0 then 0 else ch.mu12 p1 p2
  let K := fun d e : ℕ =>
    arrivalTransition A1 (q.1-d) r.1 * arrivalTransition A2 (q.2-e) r.2
  (1-a-b+c)*K 0 0 + (a-c)*K 1 0 + (b-c)*K 0 1 + c*K 1 1

/-- Probability mass and exact countable stationarity equations. -/
structure StationaryQueues (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 p2 : ℝ) where
  hp1 : p1 ∈ Set.Ioc (0:ℝ) 1
  hp2 : p2 ∈ Set.Ioc (0:ℝ) 1
  mass : ℕ × ℕ → ℝ
  nonneg : ∀ q, 0 ≤ mass q
  total : HasSum mass 1
  invariant : ∀ r, HasSum (fun q => mass q * queueKernel A1 A2 ch p1 p2 q r) (mass r)

namespace StationaryQueues
variable {A1 A2 : ArrivalLaw} {ch : TwoUserMprChannel} {p1 p2 : ℝ}
    (law : StationaryQueues A1 A2 ch p1 p2)

def tail1 (B : ℕ) : ℝ := ∑' q : ℕ × ℕ, if B ≤ q.1 then law.mass q else 0

theorem hasSum_tail1 (B : ℕ) :
    HasSum (fun q : ℕ × ℕ => if B ≤ q.1 then law.mass q else 0) (law.tail1 B) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le
    (fun q => by split <;> simp [law.nonneg])
    (fun q => by split <;> simp [law.nonneg]) law.total.summable

theorem tail1_zero : law.tail1 0 = 1 := by
  simpa [tail1] using law.total.tsum_eq

end StationaryQueues

/-- Target application of Kobayashi–Miyazawa (2014), published Theorem 3 and (8).
This predicate states a paper-specific conclusion for the actual stationary
queue law. No application to the ALOHA chain is proved or assumed here. -/
def KobayashiMiyazawa2D {A1 A2 : ArrivalLaw} {ch : TwoUserMprChannel} {p1 p2 : ℝ}
    (law : StationaryQueues A1 A2 ch p1 p2)
    (G : TwoUserGeometricData A1 A2 ch p1 p2) : Prop :=
  Tendsto (fun B : ℕ => -((B : ℝ)⁻¹ * Real.log (law.tail1 B))) atTop (𝓝 (Real.log (kmMargFactor G)))

/-! ### 2. Foster–Lyapunov Geometric Drift & Stationary Tail Bound -/

/-- Cited standard Markov-chain tool (Foster–Lyapunov drift + Fatou's lemma + Markov's inequality):
if a nonnegative Lyapunov function `V` on `ℕ^N` satisfies `V(q) ≥ c_min * x^{q_1}` and contracts
outside a finite set (`E[V(Q') | q] ≤ ρ V(q) + B_K` with `ρ < 1`), then the stationary tail obeys
`liminf_{B → ∞} -(1/B) log P(Q_1(∞) ≥ B) ≥ log x`. -/
def FosterLyapunovTailBound (N : ℕ) (tailProb1 : ℕ → ℝ) (x : ℝ) : Prop :=
  (∃ (c_min M : ℝ), 0 < c_min ∧ 0 ≤ M ∧ ∀ B : ℕ, 0 ≤ tailProb1 B ∧ tailProb1 B ≤ (M / c_min) * x ^ (-(B : ℝ))) →
  1 < x →
  ∀ ε > 0, ∀ᶠ B : ℕ in atTop, Real.log x - ε ≤ -((B : ℝ)⁻¹ * Real.log (tailProb1 B))

/-- We actually PROVE `FosterLyapunovTailBound` directly from Markov's inequality bound!
No external axiom is needed for the tail-decay deduction from `P(Q₁ ≥ B) ≤ C x^{-B}`. -/
theorem fosterLyapunovTailBound_proved (N : ℕ) (tailProb1 : ℕ → ℝ) (x : ℝ)
    (hpos_tail : ∀ B, 0 < tailProb1 B) :
    FosterLyapunovTailBound N tailProb1 x := by
  rintro ⟨c_min, M, hc, hM, hbound⟩ hx ε hε
  have hxpos : 0 < x := by linarith
  have hC : 0 < max 1 (M / c_min) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlogC : 0 ≤ Real.log (max 1 (M / c_min)) := Real.log_nonneg (le_max_left _ _)
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (Real.log (max 1 (M / c_min)) / ε)
  filter_upwards [eventually_ge_atTop (max B₀ 1)] with B hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (le_trans (le_max_right B₀ 1) hB)
  have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
  have hB_gt : Real.log (max 1 (M / c_min)) / ε < (B : ℝ) :=
    lt_of_lt_of_le hB₀ (by exact_mod_cast (le_trans (le_max_left B₀ 1) hB))
  have hle1 : tailProb1 B ≤ max 1 (M / c_min) * x ^ (-(B : ℝ)) := by
    calc tailProb1 B ≤ (M / c_min) * x ^ (-(B : ℝ)) := (hbound B).2
    _ ≤ max 1 (M / c_min) * x ^ (-(B : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hxpos.le _)
  have hlog_le : Real.log (tailProb1 B) ≤ Real.log (max 1 (M / c_min)) - (B : ℝ) * Real.log x := by
    have h1 := Real.log_le_log (hpos_tail B) hle1
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hxpos _).ne', Real.log_rpow hxpos] at h1
    linarith
  have hdiv : (B : ℝ)⁻¹ * Real.log (tailProb1 B) ≤ (B : ℝ)⁻¹ * Real.log (max 1 (M / c_min)) - Real.log x := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hBpos.le)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul] at h1
    exact h1
  have hsmall : (B : ℝ)⁻¹ * Real.log (max 1 (M / c_min)) < ε := by
    rw [inv_mul_lt_iff₀ hBpos]
    have := (div_lt_iff₀ hε).mp hB_gt
    linarith
  linarith

/-! ### 3. Perron–Frobenius & Collatz–Wielandt for Finite Primitive Nonnegative Matrices -/

/-- Cited theorem: Perron–Frobenius & Collatz–Wielandt (Horn & Johnson 2013; Dembo & Zeitouni 1998, Ch. 3.1.1)
for a finite family of primitive nonnegative matrices `T(θ)` parametrized by `θ ∈ [0, θ_R)`.
Encapsulates:
- spectral radius `ρ(θ) > 0`,
- Collatz–Wielandt lower bound: if `v > 0` and `(T(θ) v)_i ≥ c v_i` for all `i`, then `ρ(θ) ≥ c`,
- Collatz–Wielandt upper bound: if `v > 0` and `(T(θ) v)_i ≤ c v_i` for all `i`, then `ρ(θ) ≤ c`,
- strict substochasticity: if `T(0)` is irreducible and strictly substochastic, `ρ(0) < 1`,
- continuity and convexity of `θ ↦ log ρ(θ)` on `[0, θ_R)`,
- diagonal lower bound `T(θ)_{0,0} ≤ ρ(θ)`. -/
structure PerronFrobeniusFamily {ι : Type*} [Fintype ι] (T : ℝ → ι → ι → ℝ) (thetaR : ℝ) where
  rho : ℝ → ℝ
  rho_pos : ∀ θ, 0 ≤ θ → θ < thetaR → 0 < rho θ
  cw_lower : ∀ θ, 0 ≤ θ → θ < thetaR → ∀ (v : ι → ℝ) (c : ℝ),
    (∀ i, 0 < v i) → (∀ i, c * v i ≤ ∑ j, T θ i j * v j) → c ≤ rho θ
  cw_upper : ∀ θ, 0 ≤ θ → θ < thetaR → ∀ (v : ι → ℝ) (c : ℝ),
    (∀ i, 0 < v i) → (∀ i, ∑ j, T θ i j * v j ≤ c * v i) → rho θ ≤ c
  strict_substoch_lt_one :
    (∀ i, ∑ j, T 0 i j ≤ 1) → (∃ i, ∑ j, T 0 i j < 1) → rho 0 < 1
  log_rho_continuous : ContinuousOn (fun θ => Real.log (rho θ)) (Set.Ico 0 thetaR)
  log_rho_convex : ConvexOn ℝ (Set.Ico 0 thetaR) (fun θ => Real.log (rho θ))
  diag_le_rho : ∀ θ, 0 ≤ θ → θ < thetaR → ∀ i, T θ i i ≤ rho θ

/-- Non-vacuity witness for `PerronFrobeniusFamily`: a `1 × 1` matrix `T(θ) = [[(1/2) e^θ]]`. -/
theorem perronFrobeniusFamily_nonvacuous :
    Nonempty (PerronFrobeniusFamily (ι := Fin 1) (fun θ _ _ => (1 / 2 : ℝ) * Real.exp θ) 1) := by
  refine ⟨{
    rho := fun θ => (1 / 2 : ℝ) * Real.exp θ
    rho_pos := fun θ _ _ => by positivity
    cw_lower := fun θ _ _ v c hv hle => by
      have h0 := hle 0
      simp only [Fin.sum_univ_one] at h0
      have hv0 := hv 0
      nlinarith
    cw_upper := fun θ _ _ v c hv hle => by
      have h0 := hle 0
      simp only [Fin.sum_univ_one] at h0
      have hv0 := hv 0
      nlinarith
    strict_substoch_lt_one := fun _ _ => by norm_num
    log_rho_continuous := by
      have hfun : (fun θ => Real.log ((1 / 2 : ℝ) * Real.exp θ)) =
          (fun θ => Real.log (1 / 2 : ℝ) + θ) := by
        ext θ
        rw [Real.log_mul (by norm_num) (Real.exp_pos θ).ne', Real.log_exp]
      rw [hfun]
      exact (continuous_const.add continuous_id).continuousOn
    log_rho_convex := by
      have hfun : (fun θ => Real.log ((1 / 2 : ℝ) * Real.exp θ)) =
          (fun θ => Real.log (1 / 2 : ℝ) + θ) := by
        ext θ
        rw [Real.log_mul (by norm_num) (Real.exp_pos θ).ne', Real.log_exp]
      rw [hfun]
      exact (convexOn_const _ (convex_Ico 0 1)).add (convexOn_id (convex_Ico 0 1))
    diag_le_rho := fun θ _ _ _ => le_rfl
  }⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
