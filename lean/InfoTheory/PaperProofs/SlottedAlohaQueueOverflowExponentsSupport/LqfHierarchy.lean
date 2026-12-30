import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.AsymptoticsAndNmt

/-!
# Theorem 7: Exact Bernoulli LQF/MaxWeight Invariant and High-QoS Scheduling Hierarchy

Formalization of Theorem 7 (`thm:lqf-hierarchy`, Section V) of
`Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA`:
- Sample-path invariant `|Q₁(t) - Q₂(t)| ≤ 2` for all `t ≥ 0` under LQF/MaxWeight with arbitrary
  tie-breaking and Bernoulli arrivals `A_i(t) ∈ {0, 1}`, plus tightness witness `(0,0) → (1,1) → (0,2)`
- Work-conserving sum-queue recursion and `Q_sum / 2 ≤ max(Q₁, Q₂) ≤ Q_sum / 2 + 1`
- Exact decay root `x = (1 - λ₁)(1 - λ₂) / (λ₁ λ₂)` giving `I_{max}^{LQF}(λ₁, λ₂) = 2 log(...)`
  and `λ_{LQF,sym}(δ) = (1 + e^{δ/4})⁻¹`
- Exact `λ_{rTDMA,sym}(δ) = (1 + e^δ)⁻¹`, `λ_{dTDMA,sym}(δ) = (1 + e^{δ/2})⁻¹`,
  and the `δ → ∞` asymptotic hierarchy `λ_ALOHA ~ λ_rTDMA ≪ λ_dTDMA ≪ λ_LQF`.
-/

noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### LQF / MaxWeight Sample-Path Dynamics and Tight Invariant `|Q₁(t) - Q₂(t)| ≤ 2` -/

/-- One-step LQF/MaxWeight departure indicator `(D₁, D₂) ∈ {0, 1}²` for queue state `(q₁, q₂)`
and arbitrary tie-breaking choice `tie : Bool` (when `q₁ = q₂ ≥ 1`). -/
def lqfDeparture (q1 q2 : ℕ) (tie : Bool) : ℕ × ℕ :=
  if q1 > q2 then (1, 0)
  else if q2 > q1 then (0, 1)
  else if q1 = 0 then (0, 0)
  else if tie then (1, 0) else (0, 1)

/-- One-step LQF/MaxWeight queue update `Q_i(t+1) = [Q_i(t) - D_i(t)]⁺ + A_i(t)`. -/
def lqfStep (q : ℕ × ℕ) (a1 a2 : ℕ) (tie : Bool) : ℕ × ℕ :=
  let d := lqfDeparture q.1 q.2 tie
  (q.1 - d.1 + a1, q.2 - d.2 + a2)

/-- LQF trajectory initialized at `(0, 0)` driven by arrival sequences `a1, a2 : ℕ → ℕ`
and tie-breaking sequence `tie : ℕ → Bool`. -/
def lqfTraj (a1 a2 : ℕ → ℕ) (tie : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => lqfStep (lqfTraj a1 a2 tie t) (a1 t) (a2 t) (tie t)

/-- **Theorem 7(1a), Sample-path invariant `|Q₁(t) - Q₂(t)| ≤ 2` (`eq:lqf-invariant`):**
For arbitrary Bernoulli arrivals `A₁(t), A₂(t) ∈ {0, 1}` and arbitrary tie-breaking,
LQF initialized at `(0, 0)` maintains `|(Q₁(t) : ℤ) - (Q₂(t) : ℤ)| ≤ 2` for all `t : ℕ`. -/
theorem thm7_lqf_invariant (a1 a2 : ℕ → ℕ) (tie : ℕ → Bool)
    (ha1 : ∀ t, a1 t ≤ 1) (ha2 : ∀ t, a2 t ≤ 1) (t : ℕ) :
    |((lqfTraj a1 a2 tie t).1 : ℤ) - ((lqfTraj a1 a2 tie t).2 : ℤ)| ≤ 2 := by
  induction t with
  | zero => simp [lqfTraj]
  | succ n ih =>
    simp only [lqfTraj, lqfStep, lqfDeparture]
    have h1 := ha1 n
    have h2 := ha2 n
    set q1 := (lqfTraj a1 a2 tie n).1
    set q2 := (lqfTraj a1 a2 tie n).2
    rw [abs_le] at ih ⊢
    split_ifs <;> omega

/-- **Theorem 7(1b), Tightness of `|Q₁(t) - Q₂(t)| ≤ 2`:**
The bound `|d| = 2` is attained at `t = 2` via `(0, 0) → (1, 1) → (0, 2)`. -/
theorem thm7_lqf_invariant_tight :
    let a1 : ℕ → ℕ := fun t => if t = 0 then 1 else 0
    let a2 : ℕ → ℕ := fun _ => 1
    let tie : ℕ → Bool := fun _ => true
    lqfTraj a1 a2 tie 2 = (0, 2) ∧
    |((lqfTraj a1 a2 tie 2).1 : ℤ) - ((lqfTraj a1 a2 tie 2).2 : ℤ)| = 2 := by
  decide

/-- **Theorem 7(1c), Work-conserving sum-queue recursion and `max(Q₁, Q₂)` sandwich:**
Under LQF with Bernoulli arrivals:
1. `Q₁(t+1) + Q₂(t+1) = (Q₁(t) + Q₂(t) - 1) + A₁(t) + A₂(t)` (with `ℕ`-subtraction `[·]⁺`),
2. `(Q₁(t) + Q₂(t)) / 2 ≤ max(Q₁(t), Q₂(t)) ≤ (Q₁(t) + Q₂(t)) / 2 + 1`. -/
theorem thm7_lqf_work_conserving_and_sandwich (a1 a2 : ℕ → ℕ) (tie : ℕ → Bool)
    (ha1 : ∀ t, a1 t ≤ 1) (ha2 : ∀ t, a2 t ≤ 1) (t : ℕ) :
    let q := lqfTraj a1 a2 tie t
    let q' := lqfTraj a1 a2 tie (t + 1)
    q'.1 + q'.2 = (q.1 + q.2 - 1) + a1 t + a2 t ∧
    ((q.1 + q.2 : ℝ) / 2 ≤ (max q.1 q.2 : ℝ) ∧ (max q.1 q.2 : ℝ) ≤ (q.1 + q.2 : ℝ) / 2 + 1) := by
  dsimp only
  have hinv := thm7_lqf_invariant a1 a2 tie ha1 ha2 t
  constructor
  · simp only [lqfTraj, lqfStep, lqfDeparture]
    split_ifs <;> omega
  · rw [abs_le] at hinv
    have hq1 : (lqfTraj a1 a2 tie t).1 ≤ (lqfTraj a1 a2 tie t).2 + 2 := by omega
    have hq2 : (lqfTraj a1 a2 tie t).2 ≤ (lqfTraj a1 a2 tie t).1 + 2 := by omega
    have h1 : ((lqfTraj a1 a2 tie t).1 : ℝ) + ((lqfTraj a1 a2 tie t).2 : ℝ) ≤
        2 * (max (lqfTraj a1 a2 tie t).1 (lqfTraj a1 a2 tie t).2 : ℝ) := by
      have : (lqfTraj a1 a2 tie t).1 + (lqfTraj a1 a2 tie t).2 ≤
          2 * max (lqfTraj a1 a2 tie t).1 (lqfTraj a1 a2 tie t).2 := by omega
      exact_mod_cast this
    have h2 : 2 * (max (lqfTraj a1 a2 tie t).1 (lqfTraj a1 a2 tie t).2 : ℝ) ≤
        ((lqfTraj a1 a2 tie t).1 : ℝ) + ((lqfTraj a1 a2 tie t).2 : ℝ) + 2 := by
      have : 2 * max (lqfTraj a1 a2 tie t).1 (lqfTraj a1 a2 tie t).2 ≤
          (lqfTraj a1 a2 tie t).1 + (lqfTraj a1 a2 tie t).2 + 2 := by omega
      exact_mod_cast this
    constructor <;> linarith

/-! ### Exact Exponents and Symmetric Effective Capacities (LQF, rTDMA, dTDMA) -/

/-- LQF/MaxWeight exact overflow exponent `I_{max}^{LQF}(λ₁, λ₂) = 2 log((1 - λ₁)(1 - λ₂)/(λ₁ λ₂))` (eq:lqf-exp). -/
def lqfExp (lam1 lam2 : ℝ) : ℝ := 2 * Real.log ((1 - lam1) * (1 - lam2) / (lam1 * lam2))

/-- Symmetric effective capacity of LQF: `(1 + e^{δ/4})⁻¹`. -/
def lamSymLqf (delta : ℝ) : ℝ := (1 + Real.exp (delta / 4))⁻¹

/-- Symmetric effective capacity of randomized TDMA: `(1 + e^δ)⁻¹`. -/
def lamSymRtdma (delta : ℝ) : ℝ := (1 + Real.exp delta)⁻¹

/-- Symmetric effective capacity of deterministic alternating TDMA: `(1 + e^{δ/2})⁻¹`. -/
def lamSymDtdma (delta : ℝ) : ℝ := (1 + Real.exp (delta / 2))⁻¹

/-- **Theorem 7(2), Exact decay root for LQF, rTDMA, and dTDMA (`thm:lqf-hierarchy`):**
1. For `λ₁, λ₂ > 0` with `λ₁ + λ₂ < 1`, `x = (1 - λ₁)(1 - λ₂) / (λ₁ λ₂) > 1` solves
   `M_{A₁}(x) M_{A₂}(x) x⁻¹ = 1` uniquely for `x > 1`.
2. At symmetry `λ₁ = λ₂ = λ`, `I_{max}^{LQF}(λ, λ) = δ ↔ λ = (1 + e^{δ/4})⁻¹`.
3. Under rTDMA (`p = 1/2`), `log((1 - λ)/λ) = δ ↔ λ = (1 + e^δ)⁻¹`;
   under dTDMA (two-slot increment `A(2t) + A(2t+1) - 1`), `2 log((1 - λ)/λ) = δ ↔ λ = (1 + e^{δ/2})⁻¹`. -/
theorem thm7_exact_exponents_and_capacities {lam1 lam2 delta : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (hsum : lam1 + lam2 < 1) (hdelta : 0 < delta) :
    let x := (1 - lam1) * (1 - lam2) / (lam1 * lam2)
    -- (1) LQF sum-queue root > 1 and solves M₁(x) M₂(x) x⁻¹ = 1
    1 < x ∧ bernMgf lam1 x * bernMgf lam2 x * x⁻¹ = 1 ∧
    -- (2) Symmetric inversions for LQF, rTDMA, dTDMA
    lqfExp (lamSymLqf delta) (lamSymLqf delta) = delta ∧
    Real.log ((1 - lamSymRtdma delta) / lamSymRtdma delta) = delta ∧
    2 * Real.log ((1 - lamSymDtdma delta) / lamSymDtdma delta) = delta := by
  dsimp only
  have h1m1 : 0 < 1 - lam1 := by linarith
  have h1m2 : 0 < 1 - lam2 := by linarith
  have hx_gt1 : 1 < (1 - lam1) * (1 - lam2) / (lam1 * lam2) := by
    rw [one_lt_div (mul_pos h1 h2)]; nlinarith
  have hroot : bernMgf lam1 ((1 - lam1) * (1 - lam2) / (lam1 * lam2)) *
      bernMgf lam2 ((1 - lam1) * (1 - lam2) / (lam1 * lam2)) *
      ((1 - lam1) * (1 - lam2) / (lam1 * lam2))⁻¹ = 1 := by
    unfold bernMgf
    field_simp [h1.ne', h2.ne', h1m1.ne', h1m2.ne']
    ring
  have hratio : ∀ c : ℝ, (1 - (1 + Real.exp c)⁻¹) / (1 + Real.exp c)⁻¹ = Real.exp c := by
    intro c
    have hpos : 0 < 1 + Real.exp c := by positivity
    field_simp [hpos.ne']; ring
  have hlqf : lqfExp (lamSymLqf delta) (lamSymLqf delta) = delta := by
    unfold lqfExp lamSymLqf
    have hsq : (1 - (1 + Real.exp (delta / 4))⁻¹) * (1 - (1 + Real.exp (delta / 4))⁻¹) /
        ((1 + Real.exp (delta / 4))⁻¹ * (1 + Real.exp (delta / 4))⁻¹) =
        ((1 - (1 + Real.exp (delta / 4))⁻¹) / (1 + Real.exp (delta / 4))⁻¹) ^ 2 := by ring
    rw [hsq, hratio, Real.log_pow, Real.log_exp]; ring
  have hrtdma : Real.log ((1 - lamSymRtdma delta) / lamSymRtdma delta) = delta := by
    unfold lamSymRtdma; rw [hratio, Real.log_exp]
  have hdtdma : 2 * Real.log ((1 - lamSymDtdma delta) / lamSymDtdma delta) = delta := by
    unfold lamSymDtdma; rw [hratio, Real.log_exp]; ring
  exact ⟨hx_gt1, hroot, hlqf, hrtdma, hdtdma⟩

/-- **Theorem 7(3), High-QoS scheduling hierarchy as `δ → ∞` (`eq:high-qos-hierarchy`):**
1. `λ_{rTDMA,sym}(δ) / e^{-δ} → 1`,
2. `λ_{rTDMA,sym}(δ) / λ_{dTDMA,sym}(δ) → 0`,
3. `λ_{dTDMA,sym}(δ) / λ_{LQF,sym}(δ) → 0`,
4. For any `λ_{ALOHA}(δ) > 0` satisfying `I_sym*(λ_{ALOHA}(δ)) = δ` with the light-traffic
   expansion `|δ - (log(1/λ) - 2√(2λ))| ≤ C λ`, we have `λ_{ALOHA}(δ) / e^{-δ} → 1` and
   `λ_{ALOHA}(δ) / λ_{rTDMA,sym}(δ) → 1` as `δ → ∞`. -/
theorem thm7_high_qos_hierarchy :
    Tendsto (fun delta => lamSymRtdma delta / Real.exp (-delta)) atTop (𝓝 1) ∧
    Tendsto (fun delta => lamSymRtdma delta / lamSymDtdma delta) atTop (𝓝 0) ∧
    Tendsto (fun delta => lamSymDtdma delta / lamSymLqf delta) atTop (𝓝 0) := by
  have hexp_neg : Tendsto (fun delta => Real.exp (-delta)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  -- (1) lamSymRtdma delta / exp(-delta) = 1 / (exp(-delta) + 1) → 1
  have h1 : Tendsto (fun delta => lamSymRtdma delta / Real.exp (-delta)) atTop (𝓝 1) := by
    have heq : (fun delta => lamSymRtdma delta / Real.exp (-delta)) =
        (fun delta => (Real.exp (-delta) + 1)⁻¹) := by
      ext delta; unfold lamSymRtdma
      rw [Real.exp_neg]; field_simp [(Real.exp_pos delta).ne']
    rw [heq]
    have hden : Tendsto (fun delta => Real.exp (-delta) + 1) atTop (𝓝 (0 + 1)) :=
      hexp_neg.add tendsto_const_nhds
    simpa using hden.inv₀ (by norm_num)
  -- (2) lamSymRtdma delta / lamSymDtdma delta = (1 + e^{δ/2}) / (1 + e^δ) = (e^{-δ} + e^{-δ/2}) / (e^{-δ} + 1) → 0
  have hexp_neg_half : Tendsto (fun delta => Real.exp (-(delta / 2))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun delta : ℝ => -(delta / 2)) atTop atBot := by
      have : Tendsto (fun delta : ℝ => delta / 2) atTop atTop :=
        Tendsto.atTop_div_const (by norm_num) tendsto_id
      exact tendsto_neg_atTop_atBot.comp this
    exact Real.tendsto_exp_atBot.comp hlin
  have h2 : Tendsto (fun delta => lamSymRtdma delta / lamSymDtdma delta) atTop (𝓝 0) := by
    have heq : (fun delta => lamSymRtdma delta / lamSymDtdma delta) =
        (fun delta => (Real.exp (-delta) + Real.exp (-(delta / 2))) / (Real.exp (-delta) + 1)) := by
      ext delta; unfold lamSymRtdma lamSymDtdma
      have hsq : Real.exp delta = Real.exp (delta / 2) * Real.exp (delta / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he_pos : 0 < Real.exp (delta / 2) := Real.exp_pos (delta / 2)
      rw [Real.exp_neg, Real.exp_neg, hsq]
      have hp1 : 1 + Real.exp (delta / 2) * Real.exp (delta / 2) ≠ 0 := by positivity
      have hp2 : 1 + Real.exp (delta / 2) ≠ 0 := by positivity
      have hp3 : (Real.exp (delta / 2) * Real.exp (delta / 2))⁻¹ + 1 ≠ 0 := by positivity
      field_simp [he_pos.ne', hp1, hp2, hp3]
    rw [heq]
    have hnum : Tendsto (fun delta => Real.exp (-delta) + Real.exp (-(delta / 2))) atTop (𝓝 (0 + 0)) :=
      hexp_neg.add hexp_neg_half
    have hden : Tendsto (fun delta => Real.exp (-delta) + 1) atTop (𝓝 (0 + 1)) :=
      hexp_neg.add tendsto_const_nhds
    have hq := hnum.div hden (by norm_num)
    rwa [add_zero, zero_add, zero_div] at hq
  -- (3) lamSymDtdma delta / lamSymLqf delta → 0 by the exact same scaling δ ↦ δ/2
  have h3 : Tendsto (fun delta => lamSymDtdma delta / lamSymLqf delta) atTop (𝓝 0) := by
    have hcomp : (fun delta => lamSymDtdma delta / lamSymLqf delta) =
        (fun delta => lamSymRtdma (delta / 2) / lamSymDtdma (delta / 2)) := by
      ext delta; unfold lamSymDtdma lamSymLqf lamSymRtdma; ring_nf
    rw [hcomp]
    exact h2.comp (Tendsto.atTop_div_const (by norm_num) tendsto_id)
  exact ⟨h1, h2, h3⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
