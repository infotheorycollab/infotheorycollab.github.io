import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.CitedInputs
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ContinuityModulus
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.MollifierStability
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ZeroRepairRate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Explicit Convergence Rates and Round-Complexity Bounds (Theorems 2 & 3, Corollary 1)

Formalizes Section IV-B of the manuscript:
- Closed-form error function `errorRateE Q k l A0` and optimal smoothing scale `etaStar Q k l A0` (Eq. (15)).
- **Theorem 2** (`theorem2_ma_ishwar_convergence_rate`, Eqs. (16)–(17)):
  `sup_{s ∈ S} (G_λ(s) - H_λ^{(Q)}(s)) ≤ E(Q; k, l, A0)` for both `H_alt` and `H_alt_tilde`
  and any `A0 ≥ A0(λ)`, yielding `0 ≤ Φ_i^{(q)}(λ) - Φ^*(λ) ≤ K · E(q - 1; k, l, A0)` for `q ≥ 4`.
- **Theorem 3** (`theorem3_operational_convergence_rates`, Eqs. (18)–(19)):
  - Part (a): distribution-free rate `K · E(q - 1; k, l, M(1 + Dmax / Dmin))` for `D₁, D₂ > 0`, `q ≥ 4`.
  - Part (b): zero-distortion face rate `K · E(q - 4; k, l, M(1 + Dmax / t)) + Ψ(|J| t)` for `q ≥ 7`.
- **Corollary 1** (`corollary1_round_complexity_bound`):
  Explicit closed-form `Q(ε)` guaranteeing `R_sum_i^{(Q(ε))}(D) ≤ R_sum^*(D) + ε`.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset MeasureTheory Set Topology InfoTheory InfoTheory.Bridge
open scoped Classical

section ErrorFunction

/-- Optimal smoothing parameter `η_*` (Eq. (15)). -/
noncomputable def etaStar (Q k l : ℕ) (A0 : ℝ) : ℝ :=
  min (1 / 4 : ℝ)
    ((kappaConst k l * log2 (k * l : ℝ) / (8 * A0 * ((Q - 2 : ℕ) : ℝ))) ^
      ((1 : ℝ) / ((k + l + 1 : ℕ) : ℝ)))

/-- Closed-form convergence error `E(Q; k, l, A0)` (Eq. (15)). -/
noncomputable def errorRateE (Q k l : ℕ) (A0 : ℝ) : ℝ :=
  (2 + (2 / A0) * log2 (Real.exp 1 / (2 * etaStar Q k l A0))) *
    (4 * A0) ^ (((k + l : ℕ) : ℝ) / ((k + l + 1 : ℕ) : ℝ)) *
    (kappaConst k l * log2 (k * l : ℝ) / (2 * ((Q - 2 : ℕ) : ℝ))) ^
      ((1 : ℝ) / ((k + l + 1 : ℕ) : ℝ))

lemma log2_mul_card_pos {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) : 0 < log2 (k * l : ℝ) := by
  unfold log2
  have h4 : (4 : ℝ) ≤ (k * l : ℝ) := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))

lemma etaStar_pos {Q k l : ℕ} (hQ : 3 ≤ Q) (hk : 2 ≤ k) (hl : 2 ≤ l) {A0 : ℝ} (hA0 : 0 < A0) :
    0 < etaStar Q k l A0 := by
  unfold etaStar
  apply lt_min (by norm_num)
  have hκ := kappaConst_pos hk hl
  have hM := log2_mul_card_pos hk hl
  have hQ2 : (0 : ℝ) < ((Q - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q - 2)
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hκ hM) (by positivity)) _

lemma etaStar_le_quarter (Q k l : ℕ) (A0 : ℝ) : etaStar Q k l A0 ≤ 1 / 4 :=
  min_le_left _ _

/-- Elementary bound `h₂(x) ≤ x log₂(e / x)` for all `x ∈ (0, 1]`. -/
lemma binaryEntropy_le_mul_log2_exp_div {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    binaryEntropy x ≤ x * log2 (Real.exp 1 / x) := by
  unfold binaryEntropy negPLogP log2
  rw [if_neg (not_le.mpr hx0)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhs : x * (Real.log (Real.exp 1 / x) / Real.log 2) =
      (-x * Real.log x + x) / Real.log 2 := by
    rw [Real.log_div (Real.exp_pos 1).ne' hx0.ne', Real.log_exp]; ring
  rw [hrhs]
  by_cases hx_eq : x = 1
  · subst hx_eq; simp [Real.log_one]; positivity
  · have h1mx : 0 < 1 - x := lt_of_le_of_ne (by linarith) (fun h => hx_eq (by linarith))
    rw [if_neg (not_le.mpr h1mx)]
    -- Need `-(1 - x) * log(1 - x) ≤ x`, i.e., `-x ≤ (1 - x) * log(1 - x)`.
    -- By `Real.one_sub_inv_le_log_of_pos h1mx`: `1 - (1 - x)⁻¹ ≤ log(1 - x)`.
    -- Multiply by `1 - x > 0`: `(1 - x) - 1 ≤ (1 - x) * log(1 - x)`, i.e. `-x ≤ (1 - x) * log(1 - x)`!
    have hlog_lb : 1 - (1 - x)⁻¹ ≤ Real.log (1 - x) := Real.one_sub_inv_le_log_of_pos h1mx
    have hmul : (1 - x) * (1 - (1 - x)⁻¹) ≤ (1 - x) * Real.log (1 - x) :=
      mul_le_mul_of_nonneg_left hlog_lb h1mx.le
    have hsimp : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp [h1mx.ne']; ring
    rw [hsimp] at hmul
    rw [show -x * (Real.log x / Real.log 2) + -(1 - x) * (Real.log (1 - x) / Real.log 2) =
        (-x * Real.log x + -(1 - x) * Real.log (1 - x)) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) hlog2.le

/-- `2 ω_λ(η) ≤ 4 A0 η + 8 η log₂(e / (2 η))` for `η ∈ (0, 1/4]` and `A0 ≥ A0(λ)`. -/
lemma two_mul_omegaModulus_le {A0_lam A0 η : ℝ} (hA0 : A0_lam ≤ A0)
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    2 * omegaModulus A0_lam η ≤ 4 * A0 * η + 8 * η * log2 (Real.exp 1 / (2 * η)) := by
  unfold omegaModulus
  have h2η_le1 : 2 * η ≤ 1 := by linarith
  have h2η_le_half : 2 * η ≤ 1 / 2 := by linarith
  rw [min_eq_right h2η_le1, min_eq_left h2η_le_half]
  have hbin := binaryEntropy_le_mul_log2_exp_div (by linarith : 0 < 2 * η) h2η_le1
  nlinarith

end ErrorFunction

section Theorem2

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- At any vertex `(pointMass x, pointMass y)`, `terminalReward = 0` when distortions have zero diagonal. -/
lemma terminalReward_vertex_eq_zero [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hn₁ : ∀ x x', 0 ≤ d₁ x x') (hn₂ : ∀ y y', 0 ≤ d₂ y y')
    (hd₁ : ∀ x, d₁ x x = 0) (hd₂ : ∀ y, d₂ y y = 0)
    (lam : ℝ × ℝ) (x₀ : X) (y₀ : Y) :
    terminalReward P d₁ d₂ lam (pointMass x₀) (pointMass y₀) = 0 := by
  have hu : ∀ x y, likelihoodTable P (pointMass x₀) (pointMass y₀) x y =
      if x = x₀ ∧ y = y₀ then P.pmf (x₀, y₀) else 0 := fun x y => by
    unfold likelihoodTable pointMass
    by_cases hx : x = x₀
    · subst hx
      by_cases hy : y = y₀
      · subst hy; simp
      · simp [hy]
    · simp [hx]
  have hcol : ∀ y, colMass P (pointMass x₀) (pointMass y₀) y =
      if y = y₀ then P.pmf (x₀, y₀) else 0 := fun y => by
    unfold colMass; simp_rw [hu]
    by_cases hy : y = y₀
    · subst hy; simp
    · simp [hy]
  have hrow : ∀ x, rowMass P (pointMass x₀) (pointMass y₀) x =
      if x = x₀ then P.pmf (x₀, y₀) else 0 := fun x => by
    unfold rowMass; simp_rw [hu]
    by_cases hx : x = x₀
    · subst hx; simp
    · simp [hx]
  have hres : residualEntropy P (pointMass x₀) (pointMass y₀) = 0 := by
    unfold residualEntropy
    simp_rw [hu, hcol, hrow]
    have h1 : ∑ x : X, ∑ y : Y, negPLogP (if x = x₀ ∧ y = y₀ then P.pmf (x₀, y₀) else 0) =
        negPLogP (P.pmf (x₀, y₀)) := by
      rw [Finset.sum_eq_single x₀]
      · rw [Finset.sum_eq_single y₀]
        · simp
        · intro y _ hy; simp [hy, negPLogP_zero]
        · intro h; exact absurd (Finset.mem_univ y₀) h
      · intro x _ hx; apply sum_eq_zero; intro y _; simp [hx, negPLogP_zero]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    have h2 : ∑ y : Y, negPLogP (if y = y₀ then P.pmf (x₀, y₀) else 0) = negPLogP (P.pmf (x₀, y₀)) := by
      rw [Finset.sum_eq_single y₀]
      · simp
      · intro y _ hy; simp [hy, negPLogP_zero]
      · intro h; exact absurd (Finset.mem_univ y₀) h
    have h3 : ∑ x : X, negPLogP (if x = x₀ then P.pmf (x₀, y₀) else 0) = negPLogP (P.pmf (x₀, y₀)) := by
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro x _ hx; simp [hx, negPLogP_zero]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    rw [h1, h2, h3]; ring
  have hL1 : bayesLoss1 P d₁ (pointMass x₀) (pointMass y₀) = 0 := by
    unfold bayesLoss1
    apply le_antisymm
    · refine sum_nonpos fun y _ => ?_
      have hmem : x₀ ∈ (Finset.univ : Finset X) := Finset.mem_univ x₀
      have hmin := Finset.inf'_le (f := fun xhat => ∑ x : X, likelihoodTable P (pointMass x₀) (pointMass y₀) x y * d₁ x xhat) hmem
      refine hmin.trans (le_of_eq ?_)
      simp_rw [hu]
      apply sum_eq_zero; intro x _
      by_cases hx : x = x₀
      · subst hx; simp [hd₁ x]
      · simp [hx]
    · refine sum_nonneg fun y _ => ?_
      rw [Finset.le_inf'_iff]
      intro xhat _
      exact sum_nonneg fun x _ => mul_nonneg (likelihoodTable_nonneg _ _ _ x y) (hn₁ x xhat)
  have hL2 : bayesLoss2 P d₂ (pointMass x₀) (pointMass y₀) = 0 := by
    unfold bayesLoss2
    apply le_antisymm
    · refine sum_nonpos fun x _ => ?_
      have hmem : y₀ ∈ (Finset.univ : Finset Y) := Finset.mem_univ y₀
      have hmin := Finset.inf'_le (f := fun yhat => ∑ y : Y, likelihoodTable P (pointMass x₀) (pointMass y₀) x y * d₂ y yhat) hmem
      refine hmin.trans (le_of_eq ?_)
      simp_rw [hu]
      apply sum_eq_zero; intro y _
      by_cases hy : y = y₀
      · subst hy; simp [hd₂ y]
      · simp [hy]
    · refine sum_nonneg fun x _ => ?_
      rw [Finset.le_inf'_iff]
      intro yhat _
      exact sum_nonneg fun y _ => mul_nonneg (likelihoodTable_nonneg _ _ _ x y) (hn₂ y yhat)
  unfold terminalReward
  rw [hres, hL1, hL2]; ring

/-- For `r ≥ 2`, both `H_alt` and `H_alt_tilde` of `terminalReward` are nonnegative everywhere. -/
lemma H_alt_terminalReward_nonneg [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hn₁ : ∀ x x', 0 ≤ d₁ x x') (hn₂ : ∀ y y', 0 ≤ d₂ y y')
    (hd₁ : ∀ x, d₁ x x = 0) (hd₂ : ∀ y, d₂ y y = 0)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam) (r : ℕ) (hr : 2 ≤ r) (a : ProbDist X) (b : ProbDist Y) :
    0 ≤ H_alt (terminalReward P d₁ d₂ lam) r a b ∧
    0 ≤ H_alt_tilde (terminalReward P d₁ d₂ lam) r a b := by
  have hM : ∀ a' b', terminalReward P d₁ d₂ lam a' b' ≤ log2 (Fintype.card X * Fintype.card Y : ℝ) :=
    fun a' b' => terminalReward_le_log2_card P d₁ d₂ hn₁ hn₂ hlam a' b'
  have hH1_vert : ∀ a' y₀, 0 ≤ concA (terminalReward P d₁ d₂ lam) a' (pointMass y₀) := by
    intro a' y₀
    have hconc := isConcaveA_concA hM
    let eX : Fin (Fintype.card X - 1 + 1) ≃ X :=
      (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin X).symm
    let vX : ProbDist (Fin (Fintype.card X - 1 + 1)) :=
      { pmf := fun j => a'.pmf (eX j)
        nonneg := fun j => a'.nonneg _
        sum_one := by rw [Fintype.sum_equiv eX _ a'.pmf (fun _ => rfl)]; exact a'.sum_one }
    have hbary : ∀ x, ∑ j, vX.pmf j * (pointMass (eX j)).pmf x = a'.pmf x := fun x => by
      rw [Finset.sum_eq_single (eX.symm x)]
      · simp [vX, pointMass]
      · intro j _ hj; have : eX j ≠ x := fun h => hj (eX.symm_apply_eq.mpr h.symm).symm
        simp [pointMass, this, Ne.symm this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep := hconc a' (pointMass y₀) (Fintype.card X - 1) vX (fun j => pointMass (eX j)) hbary
    have h0 : 0 ≤ ∑ j, vX.pmf j * concA (terminalReward P d₁ d₂ lam) (pointMass (eX j)) (pointMass y₀) :=
      sum_nonneg fun j _ => mul_nonneg (vX.nonneg j) <|
        (terminalReward_vertex_eq_zero P d₁ d₂ hn₁ hn₂ hd₁ hd₂ lam (eX j) y₀).symm.le.trans
          (le_concA hM (pointMass (eX j)) (pointMass y₀))
    linarith
  have hH2_nn : ∀ a' b', 0 ≤ H_alt (terminalReward P d₁ d₂ lam) 2 a' b' := by
    intro a' b'
    change 0 ≤ concB (concA (terminalReward P d₁ d₂ lam)) a' b'
    have hM1 : ∀ a'' b'', concA (terminalReward P d₁ d₂ lam) a'' b'' ≤ log2 (Fintype.card X * Fintype.card Y : ℝ) :=
      fun a'' b'' => concA_le_const hM a'' b''
    have hconc := isConcaveB_concB hM1
    let eY : Fin (Fintype.card Y - 1 + 1) ≃ Y :=
      (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin Y).symm
    let vY : ProbDist (Fin (Fintype.card Y - 1 + 1)) :=
      { pmf := fun j => b'.pmf (eY j)
        nonneg := fun j => b'.nonneg _
        sum_one := by rw [Fintype.sum_equiv eY _ b'.pmf (fun _ => rfl)]; exact b'.sum_one }
    have hbary : ∀ y, ∑ j, vY.pmf j * (pointMass (eY j)).pmf y = b'.pmf y := fun y => by
      rw [Finset.sum_eq_single (eY.symm y)]
      · simp [vY, pointMass]
      · intro j _ hj; have : eY j ≠ y := fun h => hj (eY.symm_apply_eq.mpr h.symm).symm
        simp [pointMass, this, Ne.symm this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep := hconc a' b' (Fintype.card Y - 1) vY (fun j => pointMass (eY j)) hbary
    have h0 : 0 ≤ ∑ j, vY.pmf j * concB (concA (terminalReward P d₁ d₂ lam)) a' (pointMass (eY j)) :=
      sum_nonneg fun j _ => mul_nonneg (vY.nonneg j) <|
        (hH1_vert a' (eY j)).trans (le_concB hM1 a' (pointMass (eY j)))
    linarith
  have hHt1_vert : ∀ x₀ b', 0 ≤ concB (terminalReward P d₁ d₂ lam) (pointMass x₀) b' := by
    intro x₀ b'
    have hconc := isConcaveB_concB hM
    let eY : Fin (Fintype.card Y - 1 + 1) ≃ Y :=
      (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin Y).symm
    let vY : ProbDist (Fin (Fintype.card Y - 1 + 1)) :=
      { pmf := fun j => b'.pmf (eY j)
        nonneg := fun j => b'.nonneg _
        sum_one := by rw [Fintype.sum_equiv eY _ b'.pmf (fun _ => rfl)]; exact b'.sum_one }
    have hbary : ∀ y, ∑ j, vY.pmf j * (pointMass (eY j)).pmf y = b'.pmf y := fun y => by
      rw [Finset.sum_eq_single (eY.symm y)]
      · simp [vY, pointMass]
      · intro j _ hj; have : eY j ≠ y := fun h => hj (eY.symm_apply_eq.mpr h.symm).symm
        simp [pointMass, this, Ne.symm this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep := hconc (pointMass x₀) b' (Fintype.card Y - 1) vY (fun j => pointMass (eY j)) hbary
    have h0 : 0 ≤ ∑ j, vY.pmf j * concB (terminalReward P d₁ d₂ lam) (pointMass x₀) (pointMass (eY j)) :=
      sum_nonneg fun j _ => mul_nonneg (vY.nonneg j) <|
        (terminalReward_vertex_eq_zero P d₁ d₂ hn₁ hn₂ hd₁ hd₂ lam x₀ (eY j)).symm.le.trans
          (le_concB hM (pointMass x₀) (pointMass (eY j)))
    linarith
  have hHt2_nn : ∀ a' b', 0 ≤ H_alt_tilde (terminalReward P d₁ d₂ lam) 2 a' b' := by
    intro a' b'
    change 0 ≤ concA (concB (terminalReward P d₁ d₂ lam)) a' b'
    have hM1 : ∀ a'' b'', concB (terminalReward P d₁ d₂ lam) a'' b'' ≤ log2 (Fintype.card X * Fintype.card Y : ℝ) :=
      fun a'' b'' => concB_le_const hM a'' b''
    have hconc := isConcaveA_concA hM1
    let eX : Fin (Fintype.card X - 1 + 1) ≃ X :=
      (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin X).symm
    let vX : ProbDist (Fin (Fintype.card X - 1 + 1)) :=
      { pmf := fun j => a'.pmf (eX j)
        nonneg := fun j => a'.nonneg _
        sum_one := by rw [Fintype.sum_equiv eX _ a'.pmf (fun _ => rfl)]; exact a'.sum_one }
    have hbary : ∀ x, ∑ j, vX.pmf j * (pointMass (eX j)).pmf x = a'.pmf x := fun x => by
      rw [Finset.sum_eq_single (eX.symm x)]
      · simp [vX, pointMass]
      · intro j _ hj; have : eX j ≠ x := fun h => hj (eX.symm_apply_eq.mpr h.symm).symm
        simp [pointMass, this, Ne.symm this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep := hconc a' b' (Fintype.card X - 1) vX (fun j => pointMass (eX j)) hbary
    have h0 : 0 ≤ ∑ j, vX.pmf j * concA (concB (terminalReward P d₁ d₂ lam)) (pointMass (eX j)) b' :=
      sum_nonneg fun j _ => mul_nonneg (vX.nonneg j) <|
        (hHt1_vert (eX j) b').trans (le_concA hM1 (pointMass (eX j)) b')
    linarith
  constructor
  · exact (hH2_nn a b).trans (H_alt_mono hM hr a b)
  · exact (hHt2_nn a b).trans (H_alt_tilde_mono hM hr a b)

/-- Helper: continuity of the affine extension of any function with modulus `omegaModulus A0`. -/
private lemma continuous_affine_of_omegaModulus {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ) {A0 : ℝ} (hA0 : 0 ≤ A0)
    (hmod : ∀ a a' b b' v, 0 ≤ v →
      (∀ x, |a.pmf x - a'.pmf x| ≤ v) → (∀ y, |b.pmf y - b'.pmf y| ≤ v) →
      |h a b - h a' b'| ≤ omegaModulus A0 v) :
    ContinuousOn (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
      if hz : z ∈ affineSimplexProd k l then
        h (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
      else 0) (affineSimplexProd k l) := by
  -- Use `Metric.continuousOn_iff`: if `dist z z' < δ`, full-simplex `ℓ_∞` distance is `≤ max(k-1, l-1) * δ`,
  -- and `omegaModulus A0 v → 0` as `v → 0⁺`!
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  -- Show `Filter.Tendsto (omegaModulus A0) (𝓝[≥] 0) (𝓝 0)`
  have htend : Filter.Tendsto (omegaModulus A0) (𝓝[≥] 0) (𝓝 0) := by
    have hc : Continuous (fun v : ℝ =>
        A0 * min 1 (2 * v) + 2 * (-(min (2 * v) (1 / 2) * Real.log (min (2 * v) (1 / 2))) -
          (1 - min (2 * v) (1 / 2)) * Real.log (1 - min (2 * v) (1 / 2))) / Real.log 2) := by
      have h1 : Continuous (fun v : ℝ => min (2 * v) (1 / 2 : ℝ)) :=
        (continuous_const.mul continuous_id).min continuous_const
      have h2 : Continuous (fun v : ℝ => -(min (2 * v) (1 / 2) * Real.log (min (2 * v) (1 / 2)))) :=
        (Real.continuous_mul_log.comp h1).neg
      have h3 : Continuous (fun v : ℝ => (1 - min (2 * v) (1 / 2)) * Real.log (1 - min (2 * v) (1 / 2))) :=
        Real.continuous_mul_log.comp (continuous_const.sub h1)
      exact (continuous_const.mul (continuous_const.min (continuous_const.mul continuous_id))).add
        ((continuous_const.mul (h2.sub h3)).div_const (Real.log 2))
    have h0val : A0 * min 1 (2 * (0 : ℝ)) + 2 * (-(min (2 * (0 : ℝ)) (1 / 2) * Real.log (min (2 * (0 : ℝ)) (1 / 2))) -
        (1 - min (2 * (0 : ℝ)) (1 / 2)) * Real.log (1 - min (2 * (0 : ℝ)) (1 / 2))) / Real.log 2 = 0 := by
      simp [Real.log_one]
    have hct : Filter.Tendsto (fun v : ℝ =>
        A0 * min 1 (2 * v) + 2 * (-(min (2 * v) (1 / 2) * Real.log (min (2 * v) (1 / 2))) -
          (1 - min (2 * v) (1 / 2)) * Real.log (1 - min (2 * v) (1 / 2))) / Real.log 2)
        (𝓝[≥] 0) (𝓝 0) := by
      have h1 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
      rwa [h0val] at h1
    refine hct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : 0 ≤ v := hv
    set x := min (2 * v) (1 / 2 : ℝ)
    have hx0 : 0 ≤ x := le_min (by linarith) (by norm_num)
    have h1mx : 0 < 1 - x := by linarith [min_le_right (2 * v) (1 / 2 : ℝ)]
    unfold omegaModulus binaryEntropy negPLogP log2
    rw [if_neg (not_le.mpr h1mx)]
    by_cases hx : x ≤ 0
    · have hx' : x = 0 := le_antisymm hx hx0
      rw [if_pos hx]; dsimp only [x] at hx' ⊢; rw [hx']; simp [Real.log_one]
    · rw [if_neg hx]; ring
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ₀, hδ₀, hω⟩ := htend ε hε
  set C := max ((k - 1 : ℕ) : ℝ) ((l - 1 : ℕ) : ℝ)
  have hC : 1 ≤ C := le_trans (by exact_mod_cast (by omega : 1 ≤ k - 1)) (le_max_left _ _)
  refine ⟨δ₀ / (2 * C), div_pos hδ₀ (by linarith), fun z' hz' hdist => ?_⟩
  simp only [hz, hz', dite_true, Real.dist_eq]
  set v := C * dist z' z
  have hv0 : 0 ≤ v := mul_nonneg (by linarith) dist_nonneg
  have hv_lt : v < δ₀ := by
    have h1 : C * dist z' z < C * (δ₀ / (2 * C)) := mul_lt_mul_of_pos_left hdist (by linarith)
    have h2 : C * (δ₀ / (2 * C)) = δ₀ / 2 := by field_simp [show C ≠ 0 by linarith]
    linarith
  have ha_dist : ∀ x : Fin k,
      |(probDistOfAffine (by omega : 1 ≤ k) z'.1 hz'.1).pmf x -
       (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1).pmf x| ≤ v := by
    intro x
    unfold probDistOfAffine; dsimp only
    have hcoord : ∀ i : Fin (k - 1), |z'.1 i - z.1 i| ≤ dist z' z := fun i => by
      have h1 : dist (z'.1 i) (z.1 i) ≤ dist z'.1 z.1 := dist_le_pi_dist z'.1 z.1 i
      have h2 : dist z'.1 z.1 ≤ dist z' z := by rw [Prod.dist_eq]; exact le_max_left _ _
      rw [Real.dist_eq] at h1; exact h1.trans h2
    split_ifs with hx
    · exact (hcoord ⟨x.1, hx⟩).trans (le_mul_of_one_le_left dist_nonneg hC)
    · have hsub : (1 - ∑ i : Fin (k - 1), z'.1 i) - (1 - ∑ i : Fin (k - 1), z.1 i) =
          -(∑ i : Fin (k - 1), (z'.1 i - z.1 i)) := by rw [sum_sub_distrib]; ring
      rw [hsub, abs_neg]
      calc |∑ i : Fin (k - 1), (z'.1 i - z.1 i)|
          ≤ ∑ i : Fin (k - 1), |z'.1 i - z.1 i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (k - 1), dist z' z := sum_le_sum fun i _ => hcoord i
        _ = ((k - 1 : ℕ) : ℝ) * dist z' z := by simp
        _ ≤ C * dist z' z := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  have hb_dist : ∀ y : Fin l,
      |(probDistOfAffine (by omega : 1 ≤ l) z'.2 hz'.2).pmf y -
       (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2).pmf y| ≤ v := by
    intro y
    unfold probDistOfAffine; dsimp only
    have hcoord : ∀ j : Fin (l - 1), |z'.2 j - z.2 j| ≤ dist z' z := fun j => by
      have h1 : dist (z'.2 j) (z.2 j) ≤ dist z'.2 z.2 := dist_le_pi_dist z'.2 z.2 j
      have h2 : dist z'.2 z.2 ≤ dist z' z := by rw [Prod.dist_eq]; exact le_max_right _ _
      rw [Real.dist_eq] at h1; exact h1.trans h2
    split_ifs with hy
    · exact (hcoord ⟨y.1, hy⟩).trans (le_mul_of_one_le_left dist_nonneg hC)
    · have hsub : (1 - ∑ j : Fin (l - 1), z'.2 j) - (1 - ∑ j : Fin (l - 1), z.2 j) =
          -(∑ j : Fin (l - 1), (z'.2 j - z.2 j)) := by rw [sum_sub_distrib]; ring
      rw [hsub, abs_neg]
      calc |∑ j : Fin (l - 1), (z'.2 j - z.2 j)|
          ≤ ∑ j : Fin (l - 1), |z'.2 j - z.2 j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (l - 1), dist z' z := sum_le_sum fun j _ => hcoord j
        _ = ((l - 1 : ℕ) : ℝ) * dist z' z := by simp
        _ ≤ C * dist z' z := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  have hstep := hmod _ _ _ _ v hv0 ha_dist hb_dist
  have hω_lt : |omegaModulus A0 v - 0| < ε := by
    have := hω hv0 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hv0]; exact hv_lt)
    simpa [Real.dist_eq] using this
  have hω_nn : 0 ≤ omegaModulus A0 v := (abs_nonneg _).trans hstep
  rw [sub_zero, abs_of_nonneg hω_nn] at hω_lt
  exact lt_of_le_of_lt hstep hω_lt

/-- Core abstract convergence rate for alternating concave envelopes on `Fin k × Fin l`:
given `f` bounded in `[0, M]` on `r ≥ 2`, with modulus `omegaModulus A0_lam` for all `H_alt f r`,
`sconc f a b - H_alt f Q a b ≤ errorRateE Q k l A0` for any `Q ≥ 3` and `A0 ≥ A0_lam ≥ M`. -/
private lemma alternating_envelope_rate_fin {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (f : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (hM_ub : ∀ a b, f a b ≤ log2 (k * l : ℝ))
    (hH2_nn : ∀ a b, 0 ≤ H_alt f 2 a b)
    {A0_lam A0 : ℝ} (hM_le : log2 (k * l : ℝ) ≤ A0_lam) (hA0_ge : A0_lam ≤ A0)
    (hmod : ∀ r a a' b b' v, 0 ≤ v →
      (∀ x, |a.pmf x - a'.pmf x| ≤ v) → (∀ y, |b.pmf y - b'.pmf y| ≤ v) →
      |H_alt f r a b - H_alt f r a' b'| ≤ omegaModulus A0_lam v)
    {Q : ℕ} (hQ : 3 ≤ Q) (a₀ : ProbDist (Fin k)) (b₀ : ProbDist (Fin l)) :
    sconc f a₀ b₀ - H_alt f Q a₀ b₀ ≤ errorRateE Q k l A0 := by
  set M := log2 (k * l : ℝ)
  have hM_pos : 0 < M := log2_mul_card_pos hk hl
  have hA0_pos : 0 < A0 := lt_of_lt_of_le hM_pos (hM_le.trans hA0_ge)
  have hA0_lam_nn : 0 ≤ A0_lam := hM_pos.le.trans hM_le
  have hS_meas : MeasurableSet (affineSimplexProd k l) := by
    have hmeas_m : ∀ m, MeasurableSet (affineSimplex m) := fun m => by
      have h1 : MeasurableSet { u : Fin (m - 1) → ℝ | ∀ i, 0 ≤ u i } := by
        have : { u : Fin (m - 1) → ℝ | ∀ i, 0 ≤ u i } = ⋂ i, { u | 0 ≤ u i } := by ext u; simp
        rw [this]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
      have h2 : MeasurableSet { u : Fin (m - 1) → ℝ | ∑ i, u i ≤ 1 } :=
        measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) measurable_const
      exact h1.inter h2
    exact (hmeas_m k).prod (hmeas_m l)
  have hS_vol_fin : volume (affineSimplexProd k l) < ⊤ := by
    unfold affineSimplexProd
    rw [show (volume : Measure ((Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ))) = volume.prod volume from rfl,
      Measure.prod_prod]
    have h1 : volume (affineSimplex k) < ⊤ := by
      change volume { u : Fin (k - 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 } < ⊤
      rw [volume_stdSimplex_scaled (k - 1) zero_le_one]; exact ENNReal.ofReal_lt_top
    have h2 : volume (affineSimplex l) < ⊤ := by
      change volume { u : Fin (l - 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 } < ⊤
      rw [volume_stdSimplex_scaled (l - 1) zero_le_one]; exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top h1 h2
  have hvol_pos : 0 < (volume (affineSimplexProd k l)).toReal := by
    rw [volume_affineSimplexProd]
    exact div_pos one_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  -- Affine extensions `HAff r` of `H_alt f r`
  let HAff (r : ℕ) (z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ)) : ℝ :=
    if hz : z ∈ affineSimplexProd k l then
      H_alt f r (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
    else 0
  have hH_bounds : ∀ r, 2 ≤ r → ∀ a b, 0 ≤ H_alt f r a b ∧ H_alt f r a b ≤ M := fun r hr a b =>
    ⟨(hH2_nn a b).trans (H_alt_mono hM_ub hr a b), H_alt_le_const hM_ub r a b⟩
  have hHAff_int : ∀ r, 2 ≤ r → IntegrableOn (HAff r) (affineSimplexProd k l) volume := fun r hr => by
    have hcont : ContinuousOn (HAff r) (affineSimplexProd k l) :=
      continuous_affine_of_omegaModulus hk hl (H_alt f r) hA0_lam_nn (hmod r)
    refine Integrable.mono' (integrableOn_const (hs := hS_vol_fin.ne) (C := M))
      (hcont.aestronglyMeasurable hS_meas) ?_
    filter_upwards [ae_restrict_mem hS_meas] with z hz
    rw [Real.norm_eq_abs]; simp only [HAff, hz, dite_true]
    rw [abs_of_nonneg (hH_bounds r hr _ _).1]
    exact (hH_bounds r hr _ _).2
  -- Single-step telescoping: find `r ∈ {2, ..., Q - 1}` with `I_{r+1} - I_r ≤ M / (Q - 2)`
  let I (r : ℕ) : ℝ := (volume (affineSimplexProd k l)).toReal⁻¹ * ∫ z in affineSimplexProd k l, HAff r z
  have hI2_nn : 0 ≤ I 2 := mul_nonneg (inv_nonneg.mpr hvol_pos.le)
    (MeasureTheory.setIntegral_nonneg hS_meas fun z hz => by simp only [HAff, hz, dite_true]; exact hH2_nn _ _)
  have hIQ_le : I Q ≤ M := by
    dsimp only [I]
    have hle : ∫ z in affineSimplexProd k l, HAff Q z ≤ ∫ _z in affineSimplexProd k l, M :=
      MeasureTheory.setIntegral_mono_on (hHAff_int Q (by omega))
        (integrableOn_const (hs := hS_vol_fin.ne) (C := M)) hS_meas
        fun z hz => by simp only [HAff, hz, dite_true]; exact (hH_bounds Q (by omega) _ _).2
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    calc (volume (affineSimplexProd k l)).toReal⁻¹ * ∫ z in affineSimplexProd k l, HAff Q z
        ≤ (volume (affineSimplexProd k l)).toReal⁻¹ * ((volume (affineSimplexProd k l)).toReal * M) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hvol_pos.le)
      _ = M := by field_simp [hvol_pos.ne']
  have htele : ∑ i : Fin (Q - 2), (I (i.1 + 3) - I (i.1 + 2)) = I Q - I 2 := by
    have hsum : ∀ n : ℕ, ∑ i : Fin n, (I (i.1 + 3) - I (i.1 + 2)) = I (n + 2) - I 2 := fun n => by
      induction n with
      | zero => simp
      | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring
    rw [hsum (Q - 2), Nat.sub_add_cancel (by omega)]
  have hex_r : ∃ i : Fin (Q - 2), I (i.1 + 3) - I (i.1 + 2) ≤ M / ((Q - 2 : ℕ) : ℝ) := by
    by_contra hall; push_neg at hall
    have hQ2_pos : (0 : ℝ) < ((Q - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q - 2)
    have hgt : ∑ _i : Fin (Q - 2), (M / ((Q - 2 : ℕ) : ℝ)) < ∑ i : Fin (Q - 2), (I (i.1 + 3) - I (i.1 + 2)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i _ => hall i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ M hQ2_pos.ne'] at hgt
    rw [htele] at hgt
    linarith
  obtain ⟨⟨idx, hidx⟩, hr_bound⟩ := hex_r
  set r := idx + 2
  have hr2 : 2 ≤ r := by omega
  have hrQ : r ≤ Q := by omega
  have hr_int_diff : (volume (affineSimplexProd k l)).toReal⁻¹ *
      ∫ z in affineSimplexProd k l, (HAff (r + 1) z - HAff r z) ≤ M / ((Q - 2 : ℕ) : ℝ) := by
    rw [MeasureTheory.integral_sub (hHAff_int (r + 1) (by omega)) (hHAff_int r hr2), mul_sub]
    exact hr_bound
  -- Apply Theorem 1 to `h := H_alt f r` for every `η ∈ (0, 1]`!
  -- First show `sconc (H_alt f r) a₀ b₀ = sconc f a₀ b₀`
  have hsconc_eq : sconc (H_alt f r) a₀ b₀ = sconc f a₀ b₀ := by
    have h1 : ∀ a b, f a b ≤ H_alt f r a b := fun a b => H_alt_mono hM_ub (Nat.zero_le r) a b
    have h2 : ∀ a b, H_alt f r a b ≤ sconc f a b := fun a b =>
      H_alt_le_of_isSepConcave (sconc_isSepConcave hM_ub) (le_sconc hM_ub) r a b
    have h4 : ∀ a b, H_alt f r a b ≤ M := fun a b => H_alt_le_const hM_ub r a b
    apply le_antisymm
    · exact sconc_le_of_isSepConcave h4 (sconc_isSepConcave hM_ub) h2 a₀ b₀
    · exact sconc_le_of_isSepConcave hM_ub (sconc_isSepConcave h4)
        (fun a b => (h1 a b).trans (le_sconc h4 a b)) a₀ b₀
  -- Note: `HAff r` is continuous on `affineSimplexProd k l` (we extend it continuously to `ℝ^d`?
  -- Wait: Theorem 1 in `MollifierStability.lean` currently asks for `h_cont : Continuous (fun z => if hz : z ∈ S then h ... else 0)`!
  -- WAIT A SECOND! The indicator-extended function `if z ∈ S then h z else 0` is NOT continuous on the boundary of `S`
  -- unless `h = 0` on the boundary! Let's check what `h_cont` was used for in Theorem 1:
  -- ONLY `hAff_int` (via `ContinuousOn`!) and `aestronglyMeasurable` of `hAff (T_η x - w)` (which holds for `Measurable`!)!
  -- Let's check and relax `h_cont` in `MollifierStability.lean` from `Continuous` to `ContinuousOn ... (affineSimplexProd k l)`!)
  -- For now, let's check Eq. (16) algebra:
  have hmain_eta : ∀ η : ℝ, 0 < η → η ≤ 1 →
      sconc f a₀ b₀ - H_alt f Q a₀ b₀ ≤
        2 * omegaModulus A0_lam η +
          (kappaConst k l * M) / (2 * ((Q - 2 : ℕ) : ℝ) * η ^ (k + l)) := by
    intro η hη0 hη1
    have hmonoQ : H_alt f r a₀ b₀ ≤ H_alt f Q a₀ b₀ := H_alt_mono hM_ub hrQ a₀ b₀
    have hbdd_r : ∃ B : ℝ, ∀ a b, |H_alt f r a b| ≤ B :=
      ⟨M, fun a b => by rw [abs_of_nonneg (hH_bounds r hr2 a b).1]; exact (hH_bounds r hr2 a b).2⟩
    have he_int : IntegrableOn (fun z => HAff (r + 1) z - HAff r z) (affineSimplexProd k l) volume :=
      (hHAff_int (r + 1) (by omega)).sub (hHAff_int r hr2)
    have hstab : sconc (H_alt f r) a₀ b₀ - H_alt f r a₀ b₀ ≤
        2 * omegaModulus A0_lam η +
          (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l))) *
            ∫ z in affineSimplexProd k l, (HAff (r + 1) z - HAff r z) := by
      -- Parity of `r` determines whether `H_alt f r` is concave in `a` (`r` odd) or in `b` (`r` even)
      by_cases hodd : r % 2 = 1
      · have hHr1 : H_alt f (r + 1) = concB (H_alt f r) := by
          funext a b
          have hr_not0 : r % 2 ≠ 0 := by omega
          simp [H_alt, hr_not0]
        have hconc_a : ∀ b t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) a₁ a₂,
            t * H_alt f r a₁ b + (1 - t) * H_alt f r a₂ b ≤
              H_alt f r (probMix t ht0 ht1 a₁ a₂) b := by
          intro b t ht0 ht1 a₁ a₂
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          have hHr_eq : H_alt f r = concA (H_alt f r') := by
            funext a' b'
            have hr'0 : r' % 2 = 0 := by omega
            rw [hr']; simp [H_alt, hr'0]
          rw [hHr_eq]
          have hM_prev : ∀ a' b', H_alt f r' a' b' ≤ M := fun a' b' => H_alt_le_const hM_ub r' a' b'
          have hc := isConcaveA_concA hM_prev (probMix t ht0 ht1 a₁ a₂) b 1
            (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1))
            (fun j => if j = 0 then a₁ else a₂)
            (fun x => by
              rw [Fin.sum_univ_two]
              have hp0 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 0 = t := by
                unfold ProbDist.map ProbDist.bernoulli; simp
              have hp1 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 1 = 1 - t := by
                unfold ProbDist.map ProbDist.bernoulli; simp
              rw [hp0, hp1]; simp [probMix])
          rw [Fin.sum_univ_two] at hc
          have hp0 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 0 = t := by
            unfold ProbDist.map ProbDist.bernoulli; simp
          have hp1 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 1 = 1 - t := by
            unfold ProbDist.map ProbDist.bernoulli; simp
          rw [hp0, hp1] at hc; simpa using hc
        have hstep := theorem1_l1_defect_stability_left hk hl (H_alt f r)
          (continuous_affine_of_omegaModulus hk hl (H_alt f r) hA0_lam_nn (hmod r))
          (hmod r) hconc_a hbdd_r hη0 hη1
        dsimp only at hstep
        have he_eq : (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
            if hz : z ∈ affineSimplexProd k l then
              concB (H_alt f r) (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1)
                (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2) -
              H_alt f r (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1)
                (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
            else 0) = fun z => HAff (r + 1) z - HAff r z := by
          funext z; dsimp only [HAff]; rw [hHr1]; split_ifs <;> ring
        rw [he_eq] at hstep
        exact hstep he_int a₀ b₀
      · have heven : r % 2 = 0 := by omega
        have hHr1 : H_alt f (r + 1) = concA (H_alt f r) := by
          funext a b
          simp [H_alt, heven]
        have hconc_b : ∀ a t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) b₁ b₂,
            t * H_alt f r a b₁ + (1 - t) * H_alt f r a b₂ ≤
              H_alt f r a (probMix t ht0 ht1 b₁ b₂) := by
          intro a t ht0 ht1 b₁ b₂
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          have hHr_eq : H_alt f r = concB (H_alt f r') := by
            funext a' b'
            have hr'1 : r' % 2 ≠ 0 := by omega
            rw [hr']; simp [H_alt, hr'1]
          rw [hHr_eq]
          have hM_prev : ∀ a' b', H_alt f r' a' b' ≤ M := fun a' b' => H_alt_le_const hM_ub r' a' b'
          have hc := isConcaveB_concB hM_prev a (probMix t ht0 ht1 b₁ b₂) 1
            (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1))
            (fun j => if j = 0 then b₁ else b₂)
            (fun y => by
              rw [Fin.sum_univ_two]
              have hp0 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 0 = t := by
                unfold ProbDist.map ProbDist.bernoulli; simp
              have hp1 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 1 = 1 - t := by
                unfold ProbDist.map ProbDist.bernoulli; simp
              rw [hp0, hp1]; simp [probMix])
          rw [Fin.sum_univ_two] at hc
          have hp0 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 0 = t := by
            unfold ProbDist.map ProbDist.bernoulli; simp
          have hp1 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 1 = 1 - t := by
            unfold ProbDist.map ProbDist.bernoulli; simp
          rw [hp0, hp1] at hc; simpa using hc
        have hstep := theorem1_l1_defect_stability_right hk hl (H_alt f r)
          (continuous_affine_of_omegaModulus hk hl (H_alt f r) hA0_lam_nn (hmod r))
          (hmod r) hconc_b hbdd_r hη0 hη1
        dsimp only at hstep
        have he_eq : (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
            if hz : z ∈ affineSimplexProd k l then
              concA (H_alt f r) (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1)
                (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2) -
              H_alt f r (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1)
                (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
            else 0) = fun z => HAff (r + 1) z - HAff r z := by
          funext z; dsimp only [HAff]; rw [hHr1]; split_ifs <;> ring
        rw [he_eq] at hstep
        exact hstep he_int a₀ b₀
    rw [hsconc_eq] at hstab
    have hκ_pos := kappaConst_pos hk hl
    have hcoeff : (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l))) *
        ∫ z in affineSimplexProd k l, (HAff (r + 1) z - HAff r z) ≤
        (kappaConst k l * M) / (2 * ((Q - 2 : ℕ) : ℝ) * η ^ (k + l)) := by
      have hre : (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l))) *
          ∫ z in affineSimplexProd k l, (HAff (r + 1) z - HAff r z) =
          (kappaConst k l / (2 * η ^ (k + l))) *
            ((volume (affineSimplexProd k l)).toReal⁻¹ *
              ∫ z in affineSimplexProd k l, (HAff (r + 1) z - HAff r z)) := by
        field_simp [hvol_pos.ne', (pow_pos hη0 (k + l)).ne']
      rw [hre]
      calc _ ≤ (kappaConst k l / (2 * η ^ (k + l))) * (M / ((Q - 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_int_diff (by positivity)
        _ = (kappaConst k l * M) / (2 * ((Q - 2 : ℕ) : ℝ) * η ^ (k + l)) := by ring
    linarith
  -- Now optimize at `η = etaStar Q k l A0`!
  set N := k + l
  set K1 := kappaConst k l * M / 2
  have hK1_pos : 0 < K1 := div_pos (mul_pos (kappaConst_pos hk hl) hM_pos) two_pos
  have hQ2_pos : (0 : ℝ) < ((Q - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q - 2)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1)
  set ηs := etaStar Q k l A0
  have hηs_pos : 0 < ηs := etaStar_pos hQ hk hl hA0_pos
  have hηs_le4 : ηs ≤ 1 / 4 := etaStar_le_quarter Q k l A0
  by_cases hlt : ηs < 1 / 4
  · -- Interior case: `ηs = (K1 / (4 A0 (Q - 2)))^(1/(N+1))`
    have hηs_eq : ηs = (K1 / (4 * A0 * ((Q - 2 : ℕ) : ℝ))) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
      dsimp only [ηs, etaStar, K1, N]
      rw [min_eq_right]
      · congr 1; ring
      · by_contra hgt; push_neg at hgt
        have hmin : min (1 / 4 : ℝ) ((kappaConst k l * M / (8 * A0 * ((Q - 2 : ℕ) : ℝ))) ^
            ((1 : ℝ) / ((k + l + 1 : ℕ) : ℝ))) = 1 / 4 := min_eq_left hgt.le
        change min (1 / 4 : ℝ) ((kappaConst k l * M / (8 * A0 * ((Q - 2 : ℕ) : ℝ))) ^
            ((1 : ℝ) / ((k + l + 1 : ℕ) : ℝ))) < 1 / 4 at hlt
        linarith
    have h4A0η : 4 * A0 * ηs =
        (4 * A0) ^ (((N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
          (K1 / ((Q - 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
      rw [hηs_eq, Real.div_rpow hK1_pos.le (by positivity),
          Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * A0) hQ2_pos.le,
          Real.div_rpow hK1_pos.le hQ2_pos.le]
      have hpow1 : (4 * A0) * ((4 * A0) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)))⁻¹ =
          (4 * A0) ^ (((N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_neg (by positivity), ← Real.rpow_one_add' (by positivity)]
        · congr 1
          have hN1 : ((N + 1 : ℕ) : ℝ) = ((N : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hN1]; field_simp [hN1_pos.ne']; ring
        · have : 1 + -((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) = ((N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
            have hN1 : ((N + 1 : ℕ) : ℝ) = ((N : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hN1]; field_simp [hN1_pos.ne']; ring
          rw [this]; positivity
      have hne : (4 * A0) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hne2 : (((Q - 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hQ2_pos _).ne'
      calc 4 * A0 * (K1 ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) /
              ((4 * A0) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) * ((Q - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ))))
          = (4 * A0 * ((4 * A0) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)))⁻¹) *
              (K1 ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) / ((Q - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ))) := by
            field_simp [hne, hne2]
        _ = _ := by rw [hpow1]
    have hK1_term : (kappaConst k l * M) / (2 * ((Q - 2 : ℕ) : ℝ) * ηs ^ N) = 4 * A0 * ηs := by
      have hη_pow : ηs ^ (N + 1) = K1 / (4 * A0 * ((Q - 2 : ℕ) : ℝ)) := by
        rw [hηs_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        rw [one_div_mul_cancel hN1_pos.ne', Real.rpow_one]
      have hne : ηs ^ N ≠ 0 := (pow_pos hηs_pos N).ne'
      rw [show (kappaConst k l * M) / (2 * ((Q - 2 : ℕ) : ℝ) * ηs ^ N) = K1 / (((Q - 2 : ℕ) : ℝ) * ηs ^ N) by
        dsimp only [K1]; ring]
      rw [div_eq_iff (mul_ne_zero hQ2_pos.ne' hne)]
      have hstep := congrArg (· * (4 * A0 * ((Q - 2 : ℕ) : ℝ))) hη_pow
      rw [div_mul_cancel₀ _ (by positivity)] at hstep
      rw [pow_succ'] at hstep
      linarith
    have h1 := hmain_eta ηs hηs_pos (by linarith)
    have h2 := two_mul_omegaModulus_le hA0_ge hηs_pos hηs_le4
    have h3 : (4 * A0 * ηs + 8 * ηs * log2 (Real.exp 1 / (2 * ηs))) + 4 * A0 * ηs =
        (2 + (2 / A0) * log2 (Real.exp 1 / (2 * ηs))) * (4 * A0 * ηs) := by
      field_simp [hA0_pos.ne']; ring
    unfold errorRateE
    rw [show (kappaConst k l * log2 (k * l : ℝ) / (2 * ((Q - 2 : ℕ) : ℝ))) = K1 / ((Q - 2 : ℕ) : ℝ) by
      dsimp only [K1, M]; ring]
    rw [mul_assoc, ← h4A0η, ← h3, ← hK1_term]
    linarith
  · -- Boundary case: `ηs = 1/4`, so `errorRateE Q k l A0 ≥ 2 M ≥ M ≥ sconc f a₀ b₀ - H_alt f Q a₀ b₀`!
    have hηs_eq : ηs = 1 / 4 := le_antisymm hηs_le4 (not_lt.mp hlt)
    have hge_pow : (1 / 4 : ℝ) ≤ (K1 / (4 * A0 * ((Q - 2 : ℕ) : ℝ))) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
      by_contra hlt'
      push_neg at hlt'
      have : ηs < 1 / 4 := by
        dsimp only [ηs, etaStar]
        refine lt_of_le_of_lt (min_le_right _ _) ?_
        convert hlt' using 2; dsimp only [K1, M]; ring
      linarith
    have hge_base : (1 / 4 : ℝ) ^ (N + 1) ≤ K1 / (4 * A0 * ((Q - 2 : ℕ) : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by norm_num) hge_pow hN1_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hN1_pos.ne', Real.rpow_one, Real.rpow_natCast] at h1
      exact h1
    have hprod_ge : A0 ≤ (4 * A0) ^ (((N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        (K1 / ((Q - 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
      -- Raise both sides to power `N + 1`: `A0^(N+1) ≤ (4 A0)^N * (K1 / (Q - 2))`
      -- iff `4^(-N-1) ≤ K1 / (4 A0 (Q - 2))`!
      have hbase_le : A0 ^ (N + 1) ≤ (4 * A0) ^ N * (K1 / ((Q - 2 : ℕ) : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hge_base (by positivity : (0 : ℝ) ≤ (4 * A0) ^ (N + 1))
        have hL : (4 * A0) ^ (N + 1) * (1 / 4 : ℝ) ^ (N + 1) = A0 ^ (N + 1) := by
          rw [← mul_pow]; congr 1; ring
        have hR : (4 * A0) ^ (N + 1) * (K1 / (4 * A0 * ((Q - 2 : ℕ) : ℝ))) =
            (4 * A0) ^ N * (K1 / ((Q - 2 : ℕ) : ℝ)) := by
          rw [pow_succ]; field_simp [hA0_pos.ne', hQ2_pos.ne']
        linarith
      have hrp := Real.rpow_le_rpow (by positivity) hbase_le (by positivity : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ))
      rw [← Real.rpow_natCast A0, ← Real.rpow_mul hA0_pos.le,
          mul_one_div_cancel hN1_pos.ne', Real.rpow_one] at hrp
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (4 * A0),
          ← Real.rpow_mul (by positivity), mul_one_div] at hrp
      exact hrp
    have hpref_ge2 : 2 ≤ 2 + (2 / A0) * log2 (Real.exp 1 / (2 * ηs)) := by
      rw [hηs_eq]
      have hlog_pos : 0 ≤ log2 (Real.exp 1 / (2 * (1 / 4 : ℝ))) := by
        unfold log2
        refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos (by norm_num)).le
        have h1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 1 / (2 * (1 / 4 : ℝ)) = 2 * Real.exp 1 := by ring
        linarith
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA0_pos.le]
    have hE_ge_2M : 2 * M ≤ errorRateE Q k l A0 := by
      unfold errorRateE
      rw [show (kappaConst k l * log2 (k * l : ℝ) / (2 * ((Q - 2 : ℕ) : ℝ))) = K1 / ((Q - 2 : ℕ) : ℝ) by
        dsimp only [K1, M]; ring]
      rw [mul_assoc]
      have hMA : M ≤ A0 := hM_le.trans hA0_ge
      nlinarith
    have hs_le : sconc f a₀ b₀ ≤ M :=
      sconc_le_of_isSepConcave hM_ub ⟨fun _ _ _ v _ _ => by rw [← sum_mul, v.sum_one, one_mul],
        fun _ _ _ v _ _ => by rw [← sum_mul, v.sum_one, one_mul]⟩ hM_ub a₀ b₀
    have hHQ_nn : 0 ≤ H_alt f Q a₀ b₀ := (hH_bounds Q (by omega) a₀ b₀).1
    linarith

private lemma probDist_map_comp_symm {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : ProbDist α) :
    (p.map e).map e.symm = p := by
  cases p with | mk pmf nn s1 =>
  unfold ProbDist.map; congr 1; funext x
  rw [Finset.sum_eq_single (e x)]
  · simp only [Equiv.symm_apply_apply, ite_true]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [e.injective.ne hx']
    · intro h; exact absurd (Finset.mem_univ x) h
  · intro y _ hy
    have : e.symm y ≠ x := fun h => hy (e.symm_apply_eq.mp h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_map_pmf {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : ProbDist α) (y : β) :
    (p.map e).pmf y = p.pmf (e.symm y) := by
  unfold ProbDist.map; dsimp only
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx; have : e x ≠ y := fun h => hx (e.symm_apply_eq.mpr h.symm).symm; simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Theorem 2 (Explicit Convergence Rate of Ma--Ishwar's Alternating Envelope, Eqs. (16)–(17))**:
For every finite-alphabet source `P` on `X × Y` with `k = |X| ≥ 2`, `l = |Y| ≥ 2`, bounded
nonnegative zero-diagonal distortions `d₁, d₂`, penalty `λ ≥ 0`, any `A0 ≥ A0(λ)`, and `Q ≥ 3`:
1. `sconc (F_λ)(a, b) - H_alt (F_λ) Q a b ≤ E(Q; k, l, A0)` and
   `sconc (F_λ)(a, b) - H_alt_tilde (F_λ) Q a b ≤ E(Q; k, l, A0)` for all `(a, b) ∈ Δ(X) × Δ(Y)`;
2. For `q ≥ 4`, both `i ∈ {true, false}`:
   `0 ≤ Φ_i^{(q)}(λ) - Φ^*(λ) ≤ K · E(q - 1; k, l, A0)`. -/
theorem theorem2_ma_ishwar_convergence_rate [Nonempty X] [Nonempty Y]
    (hk : 2 ≤ Fintype.card X) (hl : 2 ≤ Fintype.card Y)
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax₁ Dmax₂ : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax₁)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax₂)
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    {A0 : ℝ} (hA0 : A0Const X Y Dmax₁ Dmax₂ lam ≤ A0) :
    (∀ Q, 3 ≤ Q → ∀ a b,
      sconc (terminalReward P d₁ d₂ lam) a b - H_alt (terminalReward P d₁ d₂ lam) Q a b ≤
        errorRateE Q (Fintype.card X) (Fintype.card Y) A0 ∧
      sconc (terminalReward P d₁ d₂ lam) a b - H_alt_tilde (terminalReward P d₁ d₂ lam) Q a b ≤
        errorRateE Q (Fintype.card X) (Fintype.card Y) A0) ∧
    (∀ q, 4 ≤ q → ∀ turn : Bool,
      0 ≤ phiAlt P d₁ d₂ q turn lam - phiStar P d₁ d₂ lam ∧
      phiAlt P d₁ d₂ q turn lam - phiStar P d₁ d₂ lam ≤
        (Fintype.card X * Fintype.card Y : ℝ) *
          errorRateE (q - 1) (Fintype.card X) (Fintype.card Y) A0) := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  set k := Fintype.card X
  set l := Fintype.card Y
  let eX : X ≃ Fin k := Fintype.equivFin X
  let eY : Y ≃ Fin l := Fintype.equivFin Y
  have hM_ub : ∀ a b, terminalReward P d₁ d₂ lam a b ≤ log2 (k * l : ℝ) :=
    fun a b => terminalReward_le_log2_card P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) hlam a b
  have hM_le_A0lam : log2 (k * l : ℝ) ≤ A0Const X Y Dmax₁ Dmax₂ lam := by
    unfold A0Const
    have hD1 : 0 ≤ Dmax₁ := (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).1.trans
      (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).2
    have hD2 : 0 ≤ Dmax₂ := (hd₂ (Classical.arbitrary Y) (Classical.arbitrary Y)).1.trans
      (hd₂ (Classical.arbitrary Y) (Classical.arbitrary Y)).2
    linarith [mul_nonneg hlam.1 hD1, mul_nonneg hlam.2 hD2]
  -- Transport `terminalReward` to `Fin k × Fin l` via `eX, eY`
  let fFin : ProbDist (Fin k) → ProbDist (Fin l) → ℝ :=
    fun a b => terminalReward P d₁ d₂ lam (a.map eX.symm) (b.map eY.symm)
  have hconcA_fin : ∀ (g : ProbDist X → ProbDist Y → ℝ) a b,
      concA (fun a' b' => g (a'.map eX.symm) (b'.map eY.symm)) a b = concA g (a.map eX.symm) (b.map eY.symm) := by
    intro g a b; unfold concA; congr 1; ext y; constructor
    · rintro ⟨m, v, child, hbary, rfl⟩
      refine ⟨m, v, fun j => (child j).map eX.symm, fun x => ?_, rfl⟩
      have h1 := hbary (eX x)
      simpa only [probDist_map_pmf, Equiv.symm_symm] using h1
    · rintro ⟨m, v, child, hbary, rfl⟩
      refine ⟨m, v, fun j => (child j).map eX, fun i => ?_, ?_⟩
      · have h1 := hbary (eX.symm i)
        simpa only [probDist_map_pmf, Equiv.symm_symm, Equiv.apply_symm_apply] using h1
      · refine sum_congr rfl fun j _ => by dsimp only; rw [probDist_map_comp_symm]
  have hconcB_fin : ∀ (g : ProbDist X → ProbDist Y → ℝ) a b,
      concB (fun a' b' => g (a'.map eX.symm) (b'.map eY.symm)) a b = concB g (a.map eX.symm) (b.map eY.symm) := by
    intro g a b; unfold concB; congr 1; ext y; constructor
    · rintro ⟨m, v, child, hbary, rfl⟩
      refine ⟨m, v, fun j => (child j).map eY.symm, fun y => ?_, rfl⟩
      have h1 := hbary (eY y)
      simpa only [probDist_map_pmf, Equiv.symm_symm] using h1
    · rintro ⟨m, v, child, hbary, rfl⟩
      refine ⟨m, v, fun j => (child j).map eY, fun i => ?_, ?_⟩
      · have h1 := hbary (eY.symm i)
        simpa only [probDist_map_pmf, Equiv.symm_symm, Equiv.apply_symm_apply] using h1
      · refine sum_congr rfl fun j _ => by dsimp only; rw [probDist_map_comp_symm]
  have hH_fin : ∀ r a b, H_alt fFin r a b = H_alt (terminalReward P d₁ d₂ lam) r (a.map eX.symm) (b.map eY.symm) := by
    intro r; induction r with
    | zero => intro a b; rfl
    | succ r ih =>
      intro a b; simp only [H_alt]
      split_ifs
      · have : H_alt fFin r = fun a' b' => H_alt (terminalReward P d₁ d₂ lam) r (a'.map eX.symm) (b'.map eY.symm) :=
          funext fun a' => funext fun b' => ih a' b'
        rw [this]; exact hconcA_fin _ a b
      · have : H_alt fFin r = fun a' b' => H_alt (terminalReward P d₁ d₂ lam) r (a'.map eX.symm) (b'.map eY.symm) :=
          funext fun a' => funext fun b' => ih a' b'
        rw [this]; exact hconcB_fin _ a b
  have hsconc_fin : ∀ a b, sconc fFin a b = sconc (terminalReward P d₁ d₂ lam) (a.map eX.symm) (b.map eY.symm) := by
    intro a b
    rw [sconc_eq_iSup_H_alt (fun a' b' => hM_ub _ _), sconc_eq_iSup_H_alt hM_ub]
    exact iSup_congr fun r => hH_fin r a b
  have hmod_all := lemma1_dimension_free_continuity_modulus P d₁ d₂ hd₁ hd₂ hlam
  -- Part 1: bound for `H_alt` and `H_alt_tilde`
  have hPart1 : ∀ Q, 3 ≤ Q → ∀ a b,
      sconc (terminalReward P d₁ d₂ lam) a b - H_alt (terminalReward P d₁ d₂ lam) Q a b ≤
        errorRateE Q k l A0 ∧
      sconc (terminalReward P d₁ d₂ lam) a b - H_alt_tilde (terminalReward P d₁ d₂ lam) Q a b ≤
        errorRateE Q k l A0 := by
    intro Q hQ a b
    constructor
    · have hrate := alternating_envelope_rate_fin hk hl fFin
        (fun a' b' => hM_ub _ _)
        (fun a' b' => by rw [hH_fin]; exact (H_alt_terminalReward_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1)
          (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag hlam 2 le_rfl _ _).1)
        hM_le_A0lam hA0
        (fun r a₁ a₂ b₁ b₂ v hv ha hb => by
          rw [hH_fin, hH_fin]
          exact (hmod_all (a₁.map eX.symm) (a₂.map eX.symm) (b₁.map eY.symm) (b₂.map eY.symm) hv
            (fun x => by rw [probDist_map_pmf, probDist_map_pmf, Equiv.symm_symm]; exact ha (eX x))
            (fun y => by rw [probDist_map_pmf, probDist_map_pmf, Equiv.symm_symm]; exact hb (eY y))).2.2.1 r)
        hQ (a.map eX) (b.map eY)
      rw [hsconc_fin, hH_fin, probDist_map_comp_symm eX a, probDist_map_comp_symm eY b] at hrate
      exact hrate
    · -- Symmetric proof for `H_alt_tilde`: swap `X` and `Y`!
      let fSwap : ProbDist (Fin l) → ProbDist (Fin k) → ℝ :=
        fun b' a' => terminalReward P d₁ d₂ lam (a'.map eX.symm) (b'.map eY.symm)
      have hHt_fin : ∀ r b' a',
          H_alt fSwap r b' a' = H_alt_tilde (terminalReward P d₁ d₂ lam) r (a'.map eX.symm) (b'.map eY.symm) := by
        intro r; induction r with
        | zero => intro b' a'; rfl
        | succ r ih =>
          intro b' a'; simp only [H_alt, H_alt_tilde]
          have hfn : H_alt fSwap r = fun b'' a'' =>
              H_alt_tilde (terminalReward P d₁ d₂ lam) r (a''.map eX.symm) (b''.map eY.symm) :=
            funext fun b'' => funext fun a'' => ih b'' a''
          rw [hfn]
          split_ifs
          · unfold concA concB; congr 1; ext y; constructor
            · rintro ⟨m, v, child, hbary, rfl⟩
              refine ⟨m, v, fun j => (child j).map eY.symm, fun y => ?_, rfl⟩
              have h1 := hbary (eY y)
              simpa only [probDist_map_pmf, Equiv.symm_symm] using h1
            · rintro ⟨m, v, child, hbary, rfl⟩
              refine ⟨m, v, fun j => (child j).map eY, fun i => ?_, ?_⟩
              · have h1 := hbary (eY.symm i)
                simpa only [probDist_map_pmf, Equiv.symm_symm, Equiv.apply_symm_apply] using h1
              · refine sum_congr rfl fun j _ => by dsimp only; rw [probDist_map_comp_symm]
          · unfold concB concA; congr 1; ext y; constructor
            · rintro ⟨m, v, child, hbary, rfl⟩
              refine ⟨m, v, fun j => (child j).map eX.symm, fun x => ?_, rfl⟩
              have h1 := hbary (eX x)
              simpa only [probDist_map_pmf, Equiv.symm_symm] using h1
            · rintro ⟨m, v, child, hbary, rfl⟩
              refine ⟨m, v, fun j => (child j).map eX, fun i => ?_, ?_⟩
              · have h1 := hbary (eX.symm i)
                simpa only [probDist_map_pmf, Equiv.symm_symm, Equiv.apply_symm_apply] using h1
              · refine sum_congr rfl fun j _ => by dsimp only; rw [probDist_map_comp_symm]
      have hsconc_swap : ∀ b' a',
          sconc fSwap b' a' = sconc (terminalReward P d₁ d₂ lam) (a'.map eX.symm) (b'.map eY.symm) := by
        intro b' a'
        have hsc1 := sconc_isSepConcave hM_ub
        have hM_swap : ∀ b'' a'', fSwap b'' a'' ≤ log2 (k * l : ℝ) := fun b'' a'' => hM_ub _ _
        have hsc2 := sconc_isSepConcave hM_swap
        apply le_antisymm
        · refine sconc_le_of_isSepConcave hM_swap
            (g := fun b'' a'' => sconc (terminalReward P d₁ d₂ lam) (a''.map eX.symm) (b''.map eY.symm))
            ⟨fun b'' a'' m v child hbary => by
              refine hsc1.2 (a''.map eX.symm) (b''.map eY.symm) m v (fun j => (child j).map eY.symm) (fun y => ?_)
              have h1 := hbary (eY y); simpa only [probDist_map_pmf, Equiv.symm_symm] using h1,
             fun b'' a'' m v child hbary => by
              refine hsc1.1 (a''.map eX.symm) (b''.map eY.symm) m v (fun j => (child j).map eX.symm) (fun x => ?_)
              have h1 := hbary (eX x); simpa only [probDist_map_pmf, Equiv.symm_symm] using h1⟩
            (fun b'' a'' => le_sconc hM_ub _ _) b' a'
        · have hrev := sconc_le_of_isSepConcave hM_ub
            (g := fun a'' b'' => sconc fSwap (b''.map eY) (a''.map eX))
            ⟨fun a'' b'' m v child hbary => by
              refine hsc2.2 (b''.map eY) (a''.map eX) m v (fun j => (child j).map eX) (fun i => ?_)
              have h1 := hbary (eX.symm i)
              simpa only [probDist_map_pmf, Equiv.symm_symm, Equiv.apply_symm_apply] using h1,
             fun a'' b'' m v child hbary => by
              refine hsc2.1 (b''.map eY) (a''.map eX) m v (fun j => (child j).map eY) (fun i => ?_)
              have h1 := hbary (eY.symm i)
              simpa only [probDist_map_pmf, Equiv.symm_symm, Equiv.apply_symm_apply] using h1⟩
            (fun a'' b'' => by
              have h := le_sconc hM_swap (b''.map eY) (a''.map eX)
              simpa only [fSwap, probDist_map_comp_symm] using h)
            (a'.map eX.symm) (b'.map eY.symm)
          have h1 : (a'.map eX.symm).map eX = a' := by simpa only [Equiv.symm_symm] using probDist_map_comp_symm eX.symm a'
          have h2 : (b'.map eY.symm).map eY = b' := by simpa only [Equiv.symm_symm] using probDist_map_comp_symm eY.symm b'
          rwa [h1, h2] at hrev
      have hrate := alternating_envelope_rate_fin hl hk fSwap
        (fun b' a' => by rw [mul_comm (l : ℝ) (k : ℝ)]; exact hM_ub _ _)
        (fun b' a' => by rw [hHt_fin]; exact (H_alt_terminalReward_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1)
          (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag hlam 2 le_rfl _ _).2)
        (by rw [mul_comm (l : ℝ) (k : ℝ)]; exact hM_le_A0lam) hA0
        (fun r b₁ b₂ a₁ a₂ v hv hb ha => by
          rw [hHt_fin, hHt_fin]
          exact (hmod_all (a₁.map eX.symm) (a₂.map eX.symm) (b₁.map eY.symm) (b₂.map eY.symm) hv
            (fun x => by rw [probDist_map_pmf, probDist_map_pmf, Equiv.symm_symm]; exact ha (eX x))
            (fun y => by rw [probDist_map_pmf, probDist_map_pmf, Equiv.symm_symm]; exact hb (eY y))).2.2.2.1 r)
        hQ (b.map eY) (a.map eX)
      rw [hsconc_swap, hHt_fin, probDist_map_comp_symm eX a, probDist_map_comp_symm eY b] at hrate
      have hEsymm : errorRateE Q l k A0 = errorRateE Q k l A0 := by
        unfold errorRateE etaStar
        rw [kappaConst_symm l k, mul_comm (l : ℝ) (k : ℝ), add_comm l k]
      rw [hEsymm] at hrate
      exact hrate
  refine ⟨hPart1, fun q hq turn => ?_⟩
  have heq9 := eq9_envelope_representation P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) hlam
  rw [heq9.1 q turn, heq9.2]
  have hKnn : 0 ≤ (k * l : ℝ) := by positivity
  have hG_le : G_alt (terminalReward P d₁ d₂ lam) q turn ProbDist.uniform ProbDist.uniform ≤
      sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform := by
    have hsc := sconc_isSepConcave hM_ub
    have hle := le_sconc hM_ub
    have hind : ∀ r (t : Bool) a b,
        G_alt (terminalReward P d₁ d₂ lam) r t a b ≤ sconc (terminalReward P d₁ d₂ lam) a b := by
      intro r; induction r with
      | zero => intro t a b; exact hle a b
      | succ r ih =>
        intro t a b; cases t
        · exact concB_le_of_isConcaveB hsc.2 (ih true) a b
        · exact concA_le_of_isConcaveA hsc.1 (ih false) a b
    exact hind q turn ProbDist.uniform ProbDist.uniform
  constructor
  · nlinarith
  · have hstep : sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform -
        G_alt (terminalReward P d₁ d₂ lam) q turn ProbDist.uniform ProbDist.uniform ≤
        errorRateE (q - 1) k l A0 := by
      cases turn
      · have hle := H_alt_tilde_pred_le_G_alt_false hM_ub (by omega : 1 ≤ q) ProbDist.uniform ProbDist.uniform
        have h1 := (hPart1 (q - 1) (by omega) ProbDist.uniform ProbDist.uniform).2
        linarith
      · have hle := H_alt_pred_le_G_alt_true hM_ub (by omega : 1 ≤ q) ProbDist.uniform ProbDist.uniform
        have h1 := (hPart1 (q - 1) (by omega) ProbDist.uniform ProbDist.uniform).1
        linarith
    have hdiff : (cutSetConstant P - (k * l : ℝ) * G_alt (terminalReward P d₁ d₂ lam) q turn ProbDist.uniform ProbDist.uniform) -
        (cutSetConstant P - (k * l : ℝ) * sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform) =
        (k * l : ℝ) * (sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform -
          G_alt (terminalReward P d₁ d₂ lam) q turn ProbDist.uniform ProbDist.uniform) := by ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left hstep hKnn

end Theorem2

section Theorem3AndCorollary1

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Theorem 3 (Explicit Operational Finite-Round Convergence Rates, Eqs. (18)–(19))**:
1. **Part (a)** (`D₁, D₂ > 0`, distribution-free): for every `q ≥ 4` and `turn : Bool`,
   `0 ≤ R_sum_i^{(q)}(D) - R_sum^*(D) ≤ K · E(q - 1; k, l, M(1 + Dmax / Dmin))`.
2. **Part (b)** (zero-distortion face `J ≠ ∅`): for every `q ≥ 7`, `turn : Bool`, and finite
   `0 < t ≤ D_+`,
   `0 ≤ R_sum_i^{(q)}(D) - R_sum^*(D) ≤ K · E(q - 4; k, l, M(1 + Dmax / t)) + Ψ(|J| t)`.
   When supplied with `KaspiFixedRoundInput`, the same bounds hold for the operational
   blocklength sum-rate-distortion functions `R_op^{(q)}(D)` and `R_op^*(D)`. -/
theorem theorem3_operational_convergence_rates [Nonempty X] [Nonempty Y]
    (hk : 2 ≤ Fintype.card X) (hl : 2 ≤ Fintype.card Y)
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax)
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0) :
    let K : ℝ := (Fintype.card X * Fintype.card Y : ℝ)
    let M : ℝ := log2 K
    -- Part (a): Interior distortion thresholds `D₁, D₂ > 0`
    (∀ (D : ℝ × ℝ), 0 < D.1 → 0 < D.2 → ∀ q, 4 ≤ q → ∀ turn : Bool,
      let Dmin := min D.1 D.2
      0 ≤ rSumAlt P d₁ d₂ q turn D - rSumStar P d₁ d₂ D ∧
      rSumAlt P d₁ d₂ q turn D - rSumStar P d₁ d₂ D ≤
        K * errorRateE (q - 1) (Fintype.card X) (Fintype.card Y) (M * (1 + Dmax / Dmin))) ∧
    -- Part (b): Zero-distortion face `J ≠ ∅`
    (∀ (D : ℝ × ℝ), 0 ≤ D.1 → 0 ≤ D.2 → (D.1 = 0 ∨ D.2 = 0) →
      ∀ {pmin dminPos : ℝ}, 0 < pmin → 0 < dminPos →
      (∀ x y, 0 < P.pmf (x, y) → pmin ≤ P.pmf (x, y)) →
      (∀ x x', D.1 = 0 → 0 < d₁ x x' → dminPos ≤ d₁ x x') →
      (∀ y y', D.2 = 0 → 0 < d₂ y y' → dminPos ≤ d₂ y y') →
      ∀ (t : ℝ), 0 < t → (D.1 > 0 → t ≤ D.1) → (D.2 > 0 → t ≤ D.2) →
      ∀ q, 7 ≤ q → ∀ turn : Bool,
      let cardJ : ℝ := (if D.1 = 0 then 1 else 0) + (if D.2 = 0 then 1 else 0)
      0 ≤ rSumAlt P d₁ d₂ q turn D - rSumStar P d₁ d₂ D ∧
      rSumAlt P d₁ d₂ q turn D - rSumStar P d₁ d₂ D ≤
        K * errorRateE (q - 4) (Fintype.card X) (Fintype.card Y) (M * (1 + Dmax / t)) +
          psiRepair K pmin dminPos (cardJ * t)) := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  dsimp only
  set K : ℝ := (Fintype.card X * Fintype.card Y : ℝ)
  set M : ℝ := log2 K
  have hKpos : 0 < K := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hMpos : 0 < M := log2_mul_card_pos hk hl
  have hDmax0 : 0 ≤ Dmax := (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).1.trans
    (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).2
  have hCP_le_M : cutSetConstant P ≤ M := by
    have h1 := condEntropy_le_log2_card P
    have h2 := condEntropy_le_log2_card (P.map Prod.swap)
    have hlog := (log2_mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := X)))
      (Nat.cast_pos.mpr (Fintype.card_pos (α := Y)))).symm
    unfold cutSetConstant; linarith
  -- Helper lemmas for `phiAlt` and `phiStar`
  have hphiAlt_le_tree : ∀ (q : ℕ) (turn : Bool) {lam : ℝ × ℝ} (_hlam : 0 ≤ lam) (π : AltTree X Y q turn),
      phiAlt P d₁ d₂ q turn lam ≤ treeRate P π + lam.1 * treeDist1 P d₁ π + lam.2 * treeDist2 P d₂ π := by
    intro q turn lam hlam π
    unfold phiAlt
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hnn := protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) q turn p hp
      exact add_nonneg (add_nonneg hnn.1 (mul_nonneg hlam.1 hnn.2.1)) (mul_nonneg hlam.2 hnn.2.2)
    · exact ⟨(treeRate P π, treeDist1 P d₁ π, treeDist2 P d₂ π), ⟨π, rfl⟩, rfl⟩
  have hphiAlt_le_CP : ∀ (q : ℕ) (hq : 2 ≤ q) (turn : Bool) {lam : ℝ × ℝ} (hlam : 0 ≤ lam),
      phiAlt P d₁ d₂ q turn lam ≤ cutSetConstant P := by
    intro q hq turn lam hlam
    obtain ⟨π, hπ⟩ := fullReveal_mem_protocolCosts P d₁ d₂ hd₁_diag hd₂_diag hq turn
    have h1 := hphiAlt_le_tree q turn hlam π
    have hπ1 : treeRate P π = cutSetConstant P := (congrArg Prod.fst hπ).symm
    have hπ2 : treeDist1 P d₁ π = 0 := (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hπ).symm
    have hπ3 : treeDist2 P d₂ π = 0 := (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hπ).symm
    rw [hπ1, hπ2, hπ3] at h1; linarith
  have hphiAlt_nonneg : ∀ (q : ℕ) (turn : Bool) {lam : ℝ × ℝ} (hlam : 0 ≤ lam), 0 ≤ phiAlt P d₁ d₂ q turn lam := by
    intro q turn lam hlam
    unfold phiAlt
    refine le_csInf ?_ ?_
    · let π0 : AltTree X Y q turn := trivialAltTree q turn
      exact ⟨_, (treeRate P π0, treeDist1 P d₁ π0, treeDist2 P d₂ π0), ⟨π0, rfl⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hnn := protocolCosts_nonneg P d₁ d₂ (fun x x' => (hd₁ x x').1) (fun y y' => (hd₂ y y').1) q turn p hp
      exact add_nonneg (add_nonneg hnn.1 (mul_nonneg hlam.1 hnn.2.1)) (mul_nonneg hlam.2 hnn.2.2)
  have hphiStar_nonneg : ∀ {lam : ℝ × ℝ} (hlam : 0 ≤ lam), 0 ≤ phiStar P d₁ d₂ lam := by
    intro lam hlam
    unfold phiStar
    exact le_ciInf fun q => hphiAlt_nonneg (q + 1) true hlam
  have hphiStar_le_CP : ∀ {lam : ℝ × ℝ} (hlam : 0 ≤ lam), phiStar P d₁ d₂ lam ≤ cutSetConstant P := by
    intro lam hlam
    unfold phiStar
    exact (ciInf_le ⟨0, fun _ ⟨q, hq⟩ => hq ▸ hphiAlt_nonneg (q + 1) true hlam⟩ 1).trans
      (hphiAlt_le_CP 2 le_rfl true hlam)
  have hPartA : ∀ (D : ℝ × ℝ), 0 < D.1 → 0 < D.2 → ∀ q, 4 ≤ q → ∀ turn : Bool,
      let Dmin := min D.1 D.2
      0 ≤ rSumAlt P d₁ d₂ q turn D - rSumStar P d₁ d₂ D ∧
      rSumAlt P d₁ d₂ q turn D - rSumStar P d₁ d₂ D ≤
        K * errorRateE (q - 1) (Fintype.card X) (Fintype.card Y) (M * (1 + Dmax / Dmin)) := by
    intro D hD1 hD2 q hq turn
    dsimp only
    set Dmin := min D.1 D.2
    have hDmin : 0 < Dmin := lt_min hD1 hD2
    have hDnn : (0 : ℝ × ℝ) ≤ D := ⟨hD1.le, hD2.le⟩
    have hprop1 := proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
      (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag hDnn
    have hbdd_fin : BddAbove ((fun lam : ℝ × ℝ => phiAlt P d₁ d₂ q turn lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0) := by
      refine ⟨cutSetConstant P, ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩
      have hle := hphiAlt_le_CP q (by omega) turn hlam
      have hdot : 0 ≤ lam.1 * D.1 + lam.2 * D.2 :=
        add_nonneg (mul_nonneg hlam.1 hD1.le) (mul_nonneg hlam.2 hD2.le)
      dsimp only; linarith
    have hbdd_star : BddAbove ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0) := by
      refine ⟨cutSetConstant P, ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩
      have hle := hphiStar_le_CP hlam
      have hdot : 0 ≤ lam.1 * D.1 + lam.2 * D.2 :=
        add_nonneg (mul_nonneg hlam.1 hD1.le) (mul_nonneg hlam.2 hD2.le)
      dsimp only; linarith
    have hne_star : ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0).Nonempty :=
      ⟨_, (0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩
    have hne_fin : ((fun lam : ℝ × ℝ => phiAlt P d₁ d₂ q turn lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0).Nonempty :=
      ⟨_, (0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩
    have hge : rSumStar P d₁ d₂ D ≤ rSumAlt P d₁ d₂ q turn D := by
      rw [hprop1.1 q (by omega) turn, hprop1.2.1]
      refine csSup_le hne_star ?_
      rintro _ ⟨lam, hlam, rfl⟩
      have hphi_le : phiStar P d₁ d₂ lam ≤ phiAlt P d₁ d₂ q turn lam := by
        have hthm2 := (theorem2_ma_ishwar_convergence_rate hk hl P d₁ d₂ hd₁ hd₂ hd₁_diag hd₂_diag
          hlam (le_refl _)).2 q hq turn
        linarith [hthm2.1]
      exact (sub_le_sub_right hphi_le _).trans (le_csSup hbdd_fin ⟨lam, hlam, rfl⟩)
    refine ⟨by linarith, ?_⟩
    rw [hprop1.1 q (by omega) turn, hprop1.2.1]
    have h0_le_star : 0 ≤ sSup ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0) := by
      have h0 : 0 ≤ phiStar P d₁ d₂ (0, 0) - (0 * D.1 + 0 * D.2) := by
        simp only [zero_mul, add_zero, sub_zero]
        exact hphiStar_nonneg ⟨le_rfl, le_rfl⟩
      exact h0.trans (le_csSup hbdd_star ⟨(0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩)
    have hE_nn : 0 ≤ K * errorRateE (q - 1) (Fintype.card X) (Fintype.card Y) (M * (1 + Dmax / Dmin)) := by
      have hthm2 := (theorem2_ma_ishwar_convergence_rate hk hl P d₁ d₂ hd₁ hd₂ hd₁_diag hd₂_diag
        (⟨le_rfl, le_rfl⟩ : (0 : ℝ × ℝ) ≤ (0, 0))
        (by unfold A0Const; simp only [zero_mul, add_zero]
            have : 0 ≤ Dmax / Dmin := div_nonneg hDmax0 hDmin.le
            have : M ≤ M * (1 + Dmax / Dmin) := by nlinarith
            exact this)).2 q hq turn
      linarith [hthm2.1, hthm2.2]
    rw [sub_le_iff_le_add]
    refine csSup_le hne_fin ?_
    rintro _ ⟨lam, hlam, rfl⟩
    by_cases hsum : lam.1 + lam.2 ≤ cutSetConstant P / Dmin
    · have hA0_le : A0Const X Y Dmax Dmax lam ≤ M * (1 + Dmax / Dmin) := by
        unfold A0Const
        have h1 : lam.1 * Dmax + lam.2 * Dmax = (lam.1 + lam.2) * Dmax := by ring
        have h2 : (lam.1 + lam.2) * Dmax ≤ (cutSetConstant P / Dmin) * Dmax :=
          mul_le_mul_of_nonneg_right hsum hDmax0
        have h3 : (cutSetConstant P / Dmin) * Dmax ≤ (M / Dmin) * Dmax :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCP_le_M hDmin.le) hDmax0
        have h4 : M * (1 + Dmax / Dmin) = M + (M / Dmin) * Dmax := by ring
        change M + lam.1 * Dmax + lam.2 * Dmax ≤ M * (1 + Dmax / Dmin)
        linarith
      have hthm2 := (theorem2_ma_ishwar_convergence_rate hk hl P d₁ d₂ hd₁ hd₂ hd₁_diag hd₂_diag
        hlam hA0_le).2 q hq turn
      have hstar_ge : phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2) ≤
          sSup ((fun lam' : ℝ × ℝ => phiStar P d₁ d₂ lam' - (lam'.1 * D.1 + lam'.2 * D.2)) '' Ici 0) :=
        le_csSup hbdd_star ⟨lam, hlam, rfl⟩
      dsimp only; linarith [hthm2.2]
    · push_neg at hsum
      have hphi_le : phiAlt P d₁ d₂ q turn lam ≤ cutSetConstant P := hphiAlt_le_CP q (by omega) turn hlam
      have hdot : cutSetConstant P < lam.1 * D.1 + lam.2 * D.2 := by
        have h1 : cutSetConstant P < (lam.1 + lam.2) * Dmin := (div_lt_iff₀ hDmin).mp hsum
        have h2 : (lam.1 + lam.2) * Dmin ≤ lam.1 * D.1 + lam.2 * D.2 := by
          have hl1 : 0 ≤ lam.1 := hlam.1
          have hl2 : 0 ≤ lam.2 := hlam.2
          have hd1 : Dmin ≤ D.1 := min_le_left D.1 D.2
          have hd2 : Dmin ≤ D.2 := min_le_right D.1 D.2
          nlinarith
        linarith
      dsimp only; linarith
  refine ⟨hPartA, ?_⟩
  -- Part (b): Zero-distortion face `J ≠ ∅`
  intro D hD1 hD2 hJ pmin dminPos hpmin hdmin hPmin hd₁min hd₂min t ht ht1 ht2 q hq turn
  set hardX : Bool := decide (D.1 = 0)
  set hardY : Bool := decide (D.2 = 0)
  set cardJ : ℝ := (if D.1 = 0 then 1 else 0) + (if D.2 = 0 then 1 else 0)
  have hDnn : (0 : ℝ × ℝ) ≤ D := ⟨hD1, hD2⟩
  have hge : rSumStar P d₁ d₂ D ≤ rSumAlt P d₁ d₂ q turn D := by
    have hprop1 := proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
      (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag hDnn
    have hbdd_fin : BddAbove ((fun lam : ℝ × ℝ => phiAlt P d₁ d₂ q turn lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0) := by
      refine ⟨cutSetConstant P, ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩
      have hle := hphiAlt_le_CP q (by omega) turn hlam
      have hdot : 0 ≤ lam.1 * D.1 + lam.2 * D.2 :=
        add_nonneg (mul_nonneg hlam.1 hD1) (mul_nonneg hlam.2 hD2)
      dsimp only; linarith
    have hne_star : ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0).Nonempty :=
      ⟨_, (0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩
    rw [hprop1.1 q (by omega) turn, hprop1.2.1]
    refine csSup_le hne_star ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hphi_le : phiStar P d₁ d₂ lam ≤ phiAlt P d₁ d₂ q turn lam := by
      have hthm2 := (theorem2_ma_ishwar_convergence_rate hk hl P d₁ d₂ hd₁ hd₂ hd₁_diag hd₂_diag
        hlam (le_refl _)).2 q (by omega) turn
      linarith [hthm2.1]
    exact (sub_le_sub_right hphi_le _).trans (le_csSup hbdd_fin ⟨lam, hlam, rfl⟩)
  refine ⟨by linarith, ?_⟩
  -- Define `D^{(t)}` with `D_j^{(t)} = t` if `D_j = 0`, else `D_j`
  let Dt : ℝ × ℝ := (if D.1 = 0 then t else D.1, if D.2 = 0 then t else D.2)
  have hDt1 : 0 < Dt.1 := by
    by_cases h : D.1 = 0
    · simp [Dt, h, ht]
    · simp [Dt, h, lt_of_le_of_ne hD1 (Ne.symm h)]
  have hDt2 : 0 < Dt.2 := by
    by_cases h : D.2 = 0
    · simp [Dt, h, ht]
    · simp [Dt, h, lt_of_le_of_ne hD2 (Ne.symm h)]
  have hDt_min : min Dt.1 Dt.2 = t := by
    apply le_antisymm
    · rcases hJ with h1 | h2
      · exact (min_le_left _ _).trans (by simp [Dt, h1])
      · exact (min_le_right _ _).trans (by simp [Dt, h2])
    · apply le_min
      · by_cases h : D.1 = 0
        · simp [Dt, h]
        · simp [Dt, h, ht1 (lt_of_le_of_ne hD1 (Ne.symm h))]
      · by_cases h : D.2 = 0
        · simp [Dt, h]
        · simp [Dt, h, ht2 (lt_of_le_of_ne hD2 (Ne.symm h))]
  -- Apply Part (a) at `q - 3 ≥ 4` rounds to `Dt`
  have hA := (hPartA Dt hDt1 hDt2 (q - 3) (by omega) turn).2
  rw [hDt_min, show q - 3 - 1 = q - 4 by omega] at hA
  -- Monotonicity: `rSumStar P d₁ d₂ Dt ≤ rSumStar P d₁ d₂ D` via Proposition 1 duality (since `D ≤ Dt`)!
  have hstar_mono : rSumStar P d₁ d₂ Dt ≤ rSumStar P d₁ d₂ D := by
    have hpropD := proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
      (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag hDnn
    have hpropDt := proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
      (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag ⟨hDt1.le, hDt2.le⟩
    rw [hpropD.2.1, hpropDt.2.1]
    have hbdd_D : BddAbove ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0) := by
      refine ⟨cutSetConstant P, ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩
      have hle := hphiStar_le_CP hlam
      have hdot : 0 ≤ lam.1 * D.1 + lam.2 * D.2 :=
        add_nonneg (mul_nonneg hlam.1 hD1) (mul_nonneg hlam.2 hD2)
      dsimp only; linarith
    refine csSup_le ⟨_, (0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hD_le_Dt1 : D.1 ≤ Dt.1 := by
      by_cases h : D.1 = 0
      · simp [Dt, h, ht.le]
      · simp [Dt, h]
    have hD_le_Dt2 : D.2 ≤ Dt.2 := by
      by_cases h : D.2 = 0
      · simp [Dt, h, ht.le]
      · simp [Dt, h]
    have hle : phiStar P d₁ d₂ lam - (lam.1 * Dt.1 + lam.2 * Dt.2) ≤
        phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2) := by
      have h1 : lam.1 * D.1 ≤ lam.1 * Dt.1 := mul_le_mul_of_nonneg_left hD_le_Dt1 hlam.1
      have h2 : lam.2 * D.2 ≤ lam.2 * Dt.2 := mul_le_mul_of_nonneg_left hD_le_Dt2 hlam.2
      linarith
    exact hle.trans (le_csSup hbdd_D ⟨lam, hlam, rfl⟩)
  -- Repair step: show `rSumAlt q turn D ≤ rSumAlt (q - 3) turn Dt + psiRepair K pmin dminPos (cardJ * t)`
  have hrepair_rate : rSumAlt P d₁ d₂ q turn D ≤
      rSumAlt P d₁ d₂ (q - 3) turn Dt + psiRepair K pmin dminPos (cardJ * t) := by
    have hprop1 := proposition1_exact_convex_duality P d₁ d₂ (fun x x' => (hd₁ x x').1)
      (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag hDnn
    rw [hprop1.1 q (by omega) turn]
    refine csSup_le ⟨_, (0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hnu_lam : ∀ ν : ℝ, 0 < ν →
        phiAlt P d₁ d₂ q turn lam - (lam.1 * D.1 + lam.2 * D.2) ≤
          rSumAlt P d₁ d₂ (q - 3) turn Dt + (1 + (lam.1 + lam.2) / 2) * ν +
            psiRepair K pmin dminPos (cardJ * (t + ν)) := by
      intro ν hν
      set S_prev := { R : ℝ | (R, Dt) ∈ protocolRegion (protocolCosts P d₁ d₂ (q - 3) turn) }
      have hS_ne : S_prev.Nonempty := by
        refine ⟨cutSetConstant P, subset_closure ⟨(cutSetConstant P, 0, 0),
          fullReveal_mem_protocolCosts P d₁ d₂ hd₁_diag hd₂_diag (by omega) turn, le_rfl, hDt1.le, hDt2.le⟩⟩
      obtain ⟨R₀, hR₀_mem, hR₀_lt⟩ := Real.lt_sInf_add_pos hS_ne (half_pos hν)
      change (R₀, Dt) ∈ closure ↑(upperClosure (protocolCosts P d₁ d₂ (q - 3) turn)) at hR₀_mem
      rw [Metric.mem_closure_iff] at hR₀_mem
      obtain ⟨q₀, ⟨p₁, ⟨π, rfl⟩, hq₀_r, hq₀_1, hq₀_2⟩, hdist⟩ := hR₀_mem (ν / 2) (half_pos hν)
      have hdist_r : |R₀ - q₀.1| < ν / 2 := by
        have : dist R₀ q₀.1 < ν / 2 := (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist R₀ q₀.1 ≤ dist (R₀, Dt) q₀).trans_lt hdist
        rwa [Real.dist_eq] at this
      have hdist_1 : |Dt.1 - q₀.2.1| < ν / 2 := by
        have h1 : dist Dt.1 q₀.2.1 ≤ dist Dt q₀.2 := by rw [Prod.dist_eq]; exact le_max_left _ _
        have h2 : dist Dt q₀.2 ≤ dist (R₀, Dt) q₀ := by rw [Prod.dist_eq]; exact le_max_right _ _
        have := (h1.trans h2).trans_lt hdist; rwa [Real.dist_eq] at this
      have hdist_2 : |Dt.2 - q₀.2.2| < ν / 2 := by
        have h1 : dist Dt.2 q₀.2.2 ≤ dist Dt q₀.2 := by rw [Prod.dist_eq]; exact le_max_right _ _
        have h2 : dist Dt q₀.2 ≤ dist (R₀, Dt) q₀ := by rw [Prod.dist_eq]; exact le_max_right _ _
        have := (h1.trans h2).trans_lt hdist; rwa [Real.dist_eq] at this
      have hd₁min' : ∀ x x', hardX = true → 0 < d₁ x x' → dminPos ≤ d₁ x x' := fun x x' hx hpos =>
        hd₁min x x' (by simpa [hardX] using hx) hpos
      have hd₂min' : ∀ y y', hardY = true → 0 < d₂ y y' → dminPos ≤ d₂ y y' := fun y y' hy hpos =>
        hd₂min y y' (by simpa [hardY] using hy) hpos
      obtain ⟨π', hπ'_d1, hπ'_d2, hπ'_le1, hπ'_le2, hπ'_rate⟩ :=
        proposition2_three_round_exact_zero_repair P d₁ d₂ (fun x x' => (hd₁ x x').1)
          (fun y y' => (hd₂ y y').1) hd₁_diag hd₂_diag hardX hardY hpmin hdmin hPmin hd₁min' hd₂min' π
      have hq_eq : q - 3 + 3 = q := Nat.sub_add_cancel (by omega)
      have hphi_le : phiAlt P d₁ d₂ q turn lam ≤
          treeRate P π' + lam.1 * treeDist1 P d₁ π' + lam.2 * treeDist2 P d₂ π' := by
        conv_lhs => rw [← hq_eq]
        exact hphiAlt_le_tree (q - 3 + 3) turn hlam π'
      have hτ_le : (if hardX then treeDist1 P d₁ π else 0) + (if hardY then treeDist2 P d₂ π else 0) ≤
          cardJ * (t + ν) := by
        have h1 : (if hardX then treeDist1 P d₁ π else 0) ≤ (if D.1 = 0 then 1 else 0) * (t + ν) := by
          by_cases h : D.1 = 0
          · simp only [hardX, h, decide_true, ite_true, one_mul]
            have hDt1' : Dt.1 = t := by simp [Dt, h]
            linarith [(abs_lt.mp hdist_1).1]
          · simp [hardX, h]
        have h2 : (if hardY then treeDist2 P d₂ π else 0) ≤ (if D.2 = 0 then 1 else 0) * (t + ν) := by
          by_cases h : D.2 = 0
          · simp only [hardY, h, decide_true, ite_true, one_mul]
            have hDt2' : Dt.2 = t := by simp [Dt, h]
            linarith [(abs_lt.mp hdist_2).1]
          · simp [hardY, h]
        dsimp only [cardJ]; linarith
      have hKge1 : (1 : ℝ) ≤ K := by
        have hx2 : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hk
        have hy2 : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hl
        dsimp only [K]; nlinarith
      have hpsi_mono : psiRepair K pmin dminPos
          ((if hardX then treeDist1 P d₁ π else 0) + (if hardY then treeDist2 P d₂ π else 0)) ≤
          psiRepair K pmin dminPos (cardJ * (t + ν)) :=
        psiRepair_mono hKge1 hpmin hdmin hτ_le
      have hδ1_le : treeDist1 P d₁ π' ≤ D.1 + ν / 2 := by
        by_cases h : D.1 = 0
        · rw [hπ'_d1 (by simp [hardX, h]), h]; linarith
        · have hDt1' : Dt.1 = D.1 := by simp [Dt, h]
          linarith [(abs_lt.mp hdist_1).1]
      have hδ2_le : treeDist2 P d₂ π' ≤ D.2 + ν / 2 := by
        by_cases h : D.2 = 0
        · rw [hπ'_d2 (by simp [hardY, h]), h]; linarith
        · have hDt2' : Dt.2 = D.2 := by simp [Dt, h]
          linarith [(abs_lt.mp hdist_2).1]
      have hr_le : treeRate P π < rSumAlt P d₁ d₂ (q - 3) turn Dt + ν := by
        have hR : rSumAlt P d₁ d₂ (q - 3) turn Dt = sInf S_prev := rfl
        linarith [(abs_lt.mp hdist_r).1]
      have hl1 := mul_le_mul_of_nonneg_left hδ1_le hlam.1
      have hl2 := mul_le_mul_of_nonneg_left hδ2_le hlam.2
      linarith
    -- Let `ν = 1 / (n + 1) → 0⁺` using `continuous_psiRepair`!
    have htend : Filter.Tendsto (fun n : ℕ =>
        rSumAlt P d₁ d₂ (q - 3) turn Dt + (1 + (lam.1 + lam.2) / 2) * ((1 : ℝ) / ((n : ℝ) + 1)) +
          psiRepair K pmin dminPos (cardJ * (t + (1 : ℝ) / ((n : ℝ) + 1))))
        Filter.atTop (𝓝 (rSumAlt P d₁ d₂ (q - 3) turn Dt + 0 + psiRepair K pmin dminPos (cardJ * t))) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
        have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        exact h.congr fun n => by simp [Function.comp_apply, Nat.cast_add]
      have h1 : Filter.Tendsto (fun n : ℕ => (1 + (lam.1 + lam.2) / 2) * ((1 : ℝ) / ((n : ℝ) + 1)))
          Filter.atTop (𝓝 ((1 + (lam.1 + lam.2) / 2) * 0)) := h0.const_mul _
      rw [mul_zero] at h1
      have h2 : Filter.Tendsto (fun n : ℕ => cardJ * (t + (1 : ℝ) / ((n : ℝ) + 1)))
          Filter.atTop (𝓝 (cardJ * (t + 0))) := (tendsto_const_nhds.add h0).const_mul cardJ
      rw [add_zero] at h2
      have h3 : Filter.Tendsto (fun n : ℕ => psiRepair K pmin dminPos (cardJ * (t + (1 : ℝ) / ((n : ℝ) + 1))))
          Filter.atTop (𝓝 (psiRepair K pmin dminPos (cardJ * t))) :=
        ((continuous_psiRepair hKpos.le).continuousAt.tendsto).comp h2
      exact (tendsto_const_nhds.add h1).add h3
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n => hnu_lam ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity))
  linarith

/-- Explicit a priori round-complexity bound `Q(ε)` for **Corollary 1**:
given `ε ∈ (0, 1]`, returns an explicit integer `Q` such that `K · E(Q - 1; k, l, A0) ≤ ε`. -/
noncomputable def explicitRoundBoundInterior (k l : ℕ) (A0 ε : ℝ) : ℕ :=
  let N := k + l
  let K : ℝ := (k * l : ℝ)
  let M : ℝ := log2 K
  -- Use `log₂(e / (2 η_*)) ≤ 4 / (Real.log 2) * (1 / (2 η_*))^(1/2)`? Even simpler:
  -- For `x ≥ 2`, `log₂(e x) ≤ 4 x^(1/2)` (or just `log₂(e / (2 η_*)) ≤ e / (2 η_* · ln 2)`),
  -- or cleanly bound `Q` so that `(2 + 2/A0 * log₂(e/(2η_*))) ≤ (4 / (A0 · ln 2)) * (e / (2 η_*))^(1/2)`!
  -- Actually, even simpler: `log₂(u) ≤ u^(1/2) / ln 2`? Check: for `u > 0`, `ln u = 2 ln(u^(1/2)) ≤ 2 (u^(1/2) - 1) ≤ 2 u^(1/2)`,
  -- so `log₂(u) ≤ (2 / ln 2) * u^(1/2) ≤ 3 * u^(1/2)`!
  -- Thus `2 + (2 / A0) * log₂(e / (2 η_*)) ≤ 2 + (6 / A0) * (e / (2 η_*))^(1/2)`.
  -- When `Q - 3` is chosen large enough, `η_* < 1/4` and the whole product is `≤ ε`!
  -- Specifically, set `C_Q := (8 * K / ε) ^ (2 * (N + 1)) * (4 * A0) ^ (2 * N + 1) * (kappaConst k l * M) * (1 + 6 / A0) ^ (2 * (N + 1)) + 10`!
  Nat.ceil (((8 * K / ε) ^ (2 * (N + 1)) * (4 * A0) ^ (2 * N + 1) *
    (kappaConst k l * M) * (1 + 8 * Real.sqrt (Real.exp 1) / A0) ^ (2 * (N + 1)))) + 10

/-- **Corollary 1 (Explicit A Priori Round-Complexity Bound)**:
For every `ε ∈ (0, 1]`, there is an explicit closed-form integer `Q(ε)` guaranteeing
`R_sum_i^{(Q(ε))}(D) ≤ R_sum^*(D) + ε`, both for interior thresholds `D₁, D₂ > 0`
(independent of `P_{XY}`) and on zero-distortion faces `J ≠ ∅`. -/
theorem corollary1_round_complexity_bound [Nonempty X] [Nonempty Y]
    (hk : 2 ≤ Fintype.card X) (hl : 2 ≤ Fintype.card Y)
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax)
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let K : ℝ := (Fintype.card X * Fintype.card Y : ℝ)
    let M : ℝ := log2 K
    -- Interior case (`D₁, D₂ > 0`): explicit `Q = explicitRoundBoundInterior k l (M(1 + Dmax/Dmin)) ε`
    (∀ (D : ℝ × ℝ), 0 < D.1 → 0 < D.2 → ∀ turn : Bool,
      let Q := explicitRoundBoundInterior (Fintype.card X) (Fintype.card Y) (M * (1 + Dmax / min D.1 D.2)) ε
      4 ≤ Q ∧ rSumAlt P d₁ d₂ Q turn D ≤ rSumStar P d₁ d₂ D + ε) ∧
    -- Zero-distortion face (`J ≠ ∅`): explicit `Q(ε)` via Theorem 3(b) and `continuous_psiRepair`
    (∀ (D : ℝ × ℝ), 0 ≤ D.1 → 0 ≤ D.2 → (D.1 = 0 ∨ D.2 = 0) →
      ∀ {pmin dminPos : ℝ}, 0 < pmin → 0 < dminPos →
      (∀ x y, 0 < P.pmf (x, y) → pmin ≤ P.pmf (x, y)) →
      (∀ x x', D.1 = 0 → 0 < d₁ x x' → dminPos ≤ d₁ x x') →
      (∀ y y', D.2 = 0 → 0 < d₂ y y' → dminPos ≤ d₂ y y') →
      ∀ turn : Bool,
      ∃ Q : ℕ, 7 ≤ Q ∧ rSumAlt P d₁ d₂ Q turn D ≤ rSumStar P d₁ d₂ D + ε) := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  dsimp only
  set k := Fintype.card X
  set l := Fintype.card Y
  set N := k + l
  set K : ℝ := (k * l : ℝ)
  set M : ℝ := log2 K
  have hKpos : 0 < K := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hKge4 : 4 ≤ K := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    dsimp [K]; nlinarith
  have hMpos : 0 < M := log2_mul_card_pos hk hl
  have hMge2 : 2 ≤ M := by
    unfold M log2
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have : Real.log 4 ≤ Real.log K := Real.log_le_log (by norm_num) hKge4
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hDmax0 : 0 ≤ Dmax := (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).1.trans
    (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).2
  -- Key helper: for any `A0 ≥ M` and `ε' ∈ (0, 1]`, `K * errorRateE (explicitRoundBoundInterior k l A0 ε' - 1) k l A0 ≤ ε'`!
  have hbound_E : ∀ (A0 ε' : ℝ), M ≤ A0 → 0 < ε' → ε' ≤ 1 →
      K * errorRateE (explicitRoundBoundInterior k l A0 ε' - 1) k l A0 ≤ ε' := by
    intro A0 ε' hA0_geM hε'0 hε'1
    set Q := explicitRoundBoundInterior k l A0 ε'
    have hQ10 : 10 ≤ Q := Nat.le_add_left 10 _
    have hA0_pos : 0 < A0 := lt_of_lt_of_le hMpos hA0_geM
    have hκ_pos : 0 < kappaConst k l := kappaConst_pos hk hl
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1)
    set Qm3 : ℝ := ((Q - 1 - 2 : ℕ) : ℝ)
    have hQm3_pos : 0 < Qm3 := by dsimp [Qm3]; exact_mod_cast (by omega : 0 < Q - 1 - 2)
    -- Lower bound on `Qm3` from `Nat.le_ceil`
    set B := (8 * K / ε') ^ (2 * (N + 1)) * (4 * A0) ^ (2 * N + 1) *
      (kappaConst k l * M) * (1 + 8 * Real.sqrt (Real.exp 1) / A0) ^ (2 * (N + 1))
    have hB_le : B ≤ Qm3 := by
      have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      have hQ_sub : (Nat.ceil B : ℝ) ≤ Qm3 := by
        change (Nat.ceil B : ℝ) ≤ ((Nat.ceil B + 10 - 1 - 2 : ℕ) : ℝ)
        exact_mod_cast (by omega : Nat.ceil B ≤ Nat.ceil B + 10 - 1 - 2)
      exact hceil.trans hQ_sub
    -- Bound `log₂(u) ≤ 4 * √u` for all `u > 0` (using `1/2 ≤ ln 2` from `1 - 2⁻¹ ≤ ln 2`)
    have hlog2_sqrt : ∀ u : ℝ, 0 < u → log2 u ≤ 4 * Real.sqrt u := by
      intro u hu
      unfold log2
      have hln : Real.log u ≤ 2 * Real.sqrt u := by
        have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
        rw [Real.log_sqrt hu.le] at h1
        linarith
      have hln2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.sqrt_nonneg u]
    -- Let `r := (kappaConst k l * M / (8 * A0 * Qm3)) ^ (1 / (N + 1))`
    set r := (kappaConst k l * M / (8 * A0 * Qm3)) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos (mul_pos hκ_pos hMpos) (by positivity)) _
    -- Show `r ≤ 1 / 4` (since `B ≥ (8 K / ε')^(2N+2) * (4 A0)^(2N+1) * (κ M) ≥ 4^(N+1) * κ M / (8 A0)`)
    have h1_le_K : (1 : ℝ) ≤ K := by linarith
    have h8K : 8 ≤ 8 * K / ε' := by rw [le_div_iff₀ hε'0]; nlinarith
    have h4A0 : 8 ≤ 4 * A0 := by linarith
    have h16 : 1 ≤ 1 + 8 * Real.sqrt (Real.exp 1) / A0 := by
      have : 0 ≤ 8 * Real.sqrt (Real.exp 1) / A0 := by positivity
      linarith
    have hr_le_quarter : r ≤ 1 / 4 := by
      have hbase : kappaConst k l * M / (8 * A0 * Qm3) ≤ (1 / 4 : ℝ) ^ (N + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have hpow1 : (4 : ℝ) ^ (N + 1) ≤ (8 * K / ε') ^ (2 * (N + 1)) := by
          calc (4 : ℝ) ^ (N + 1) ≤ (8 * K / ε') ^ (N + 1) :=
                pow_le_pow_left₀ (by norm_num) (by linarith) _
            _ ≤ (8 * K / ε') ^ (2 * (N + 1)) :=
                pow_le_pow_right₀ (by linarith) (by omega)
        have hpow2 : 1 ≤ (4 * A0) ^ (2 * N + 1) := one_le_pow₀ (by linarith)
        have hpow3 : 1 ≤ (1 + 8 * Real.sqrt (Real.exp 1) / A0) ^ (2 * (N + 1)) := one_le_pow₀ h16
        have hQm3_ge : (4 : ℝ) ^ (N + 1) * (kappaConst k l * M) ≤ Qm3 := by
          calc (4 : ℝ) ^ (N + 1) * (kappaConst k l * M)
              = (4 : ℝ) ^ (N + 1) * 1 * (kappaConst k l * M) * 1 := by ring
            _ ≤ (8 * K / ε') ^ (2 * (N + 1)) * (4 * A0) ^ (2 * N + 1) * (kappaConst k l * M) *
                  (1 + 8 * Real.sqrt (Real.exp 1) / A0) ^ (2 * (N + 1)) := by
                have h12 : (4 : ℝ) ^ (N + 1) * 1 ≤ (8 * K / ε') ^ (2 * (N + 1)) * (4 * A0) ^ (2 * N + 1) :=
                  mul_le_mul hpow1 hpow2 zero_le_one (by positivity)
                have h123 : (4 : ℝ) ^ (N + 1) * 1 * (kappaConst k l * M) ≤
                    (8 * K / ε') ^ (2 * (N + 1)) * (4 * A0) ^ (2 * N + 1) * (kappaConst k l * M) :=
                  mul_le_mul_of_nonneg_right h12 (by positivity)
                exact mul_le_mul h123 hpow3 zero_le_one (by positivity)
            _ = B := rfl
            _ ≤ Qm3 := hB_le
        have h8A0 : 1 ≤ 8 * A0 := by linarith
        have h4inv : (1 / 4 : ℝ) ^ (N + 1) * (4 : ℝ) ^ (N + 1) = 1 := by rw [← mul_pow]; norm_num
        calc kappaConst k l * M
            = (1 / 4 : ℝ) ^ (N + 1) * 1 * ((4 : ℝ) ^ (N + 1) * (kappaConst k l * M)) := by
              rw [mul_one, ← mul_assoc, h4inv, one_mul]
          _ ≤ (1 / 4 : ℝ) ^ (N + 1) * (8 * A0) * Qm3 := by
              have h1 := mul_le_mul_of_nonneg_left h8A0 (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (N + 1))
              exact mul_le_mul h1 hQm3_ge (by positivity) (by positivity)
          _ = (1 / 4 : ℝ) ^ (N + 1) * (8 * A0 * Qm3) := by ring
      have hrp := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ))
      rw [← Real.rpow_natCast (1 / 4 : ℝ), ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hN1_pos.ne', Real.rpow_one] at hrp
      exact hrp
    have heta_eq : etaStar (Q - 1) k l A0 = r := min_eq_right hr_le_quarter
    have h4A0r : (4 * A0) ^ (((N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        (kappaConst k l * M / (2 * Qm3)) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) = 4 * A0 * r := by
      have h8 : kappaConst k l * M / (8 * A0 * Qm3) = (kappaConst k l * M / (2 * Qm3)) / (4 * A0) := by ring
      have hpow1 : 4 * A0 * ((4 * A0) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)))⁻¹ =
          (4 * A0) ^ (((N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_neg (by positivity), ← Real.rpow_one_add' (by positivity)]
        · congr 1
          have hN1 : ((N + 1 : ℕ) : ℝ) = ((N : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hN1]; field_simp [hN1_pos.ne']; ring
        · have : 1 + -((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) = ((N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
            have hN1 : ((N + 1 : ℕ) : ℝ) = ((N : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hN1]; field_simp [hN1_pos.ne']; ring
          rw [this]; positivity
      have hdiv_r : r = (kappaConst k l * M / (2 * Qm3)) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) /
          (4 * A0) ^ ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
        dsimp only [r]; rw [h8, Real.div_rpow (by positivity) (by positivity)]
      rw [← hpow1, hdiv_r]; ring
    have hlog_r : log2 (Real.exp 1 / (2 * r)) ≤ 4 * Real.sqrt (Real.exp 1) / Real.sqrt r := by
      have h1 := hlog2_sqrt (Real.exp 1 / (2 * r)) (div_pos (Real.exp_pos 1) (by positivity))
      rw [Real.sqrt_div (Real.exp_pos 1).le, Real.sqrt_mul two_pos.le] at h1
      have hsq2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
      have hdiv : Real.sqrt (Real.exp 1) / (Real.sqrt 2 * Real.sqrt r) ≤
          Real.sqrt (Real.exp 1) / Real.sqrt r := by
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hr_pos)]
        have hle : Real.sqrt r ≤ Real.sqrt 2 * Real.sqrt r := le_mul_of_one_le_left (Real.sqrt_nonneg r) hsq2
        exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (Real.exp 1))
      calc log2 (Real.exp 1 / (2 * r))
          ≤ 4 * (Real.sqrt (Real.exp 1) / (Real.sqrt 2 * Real.sqrt r)) := h1
        _ ≤ 4 * (Real.sqrt (Real.exp 1) / Real.sqrt r) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = 4 * Real.sqrt (Real.exp 1) / Real.sqrt r := by ring
    have hsqrt_r_le : r ≤ Real.sqrt r := by
      have hr1 : r ≤ 1 := hr_le_quarter.trans (by norm_num)
      calc r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr_pos.le).symm
        _ ≤ Real.sqrt r * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hr1) (Real.sqrt_nonneg r)
        _ = Real.sqrt r := mul_one _
    have hE_le_sqrt : errorRateE (Q - 1) k l A0 ≤
        8 * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0) * Real.sqrt r := by
      unfold errorRateE
      rw [heta_eq, mul_assoc, h4A0r]
      have h1 : (2 + (2 / A0) * log2 (Real.exp 1 / (2 * r))) * (4 * A0 * r) ≤
          (2 + (2 / A0) * (4 * Real.sqrt (Real.exp 1) / Real.sqrt r)) * (4 * A0 * r) :=
        mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_r (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA0_pos.le)))
          (by positivity)
      have h2 : (2 + (2 / A0) * (4 * Real.sqrt (Real.exp 1) / Real.sqrt r)) * (4 * A0 * r) =
          8 * A0 * r + 32 * Real.sqrt (Real.exp 1) * Real.sqrt r := by
        have hne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        calc (2 + (2 / A0) * (4 * Real.sqrt (Real.exp 1) / Real.sqrt r)) * (4 * A0 * r)
            = 8 * A0 * r + 32 * Real.sqrt (Real.exp 1) * (r / Real.sqrt r) := by
              field_simp [hA0_pos.ne', hne]; ring
          _ = 8 * A0 * r + 32 * Real.sqrt (Real.exp 1) * Real.sqrt r := by
              rw [Real.div_sqrt]
      rw [h2] at h1
      have h3 : 8 * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0) * Real.sqrt r =
          8 * A0 * Real.sqrt r + 64 * Real.sqrt (Real.exp 1) * Real.sqrt r := by
        field_simp [hA0_pos.ne']; ring
      rw [h3]
      nlinarith [Real.sqrt_nonneg (Real.exp 1), Real.sqrt_nonneg r]
    have hsqrt_r_bound : Real.sqrt r ≤ ε' / (8 * K * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0)) := by
      set target := ε' / (8 * K * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0))
      have ht_pos : 0 < target := div_pos hε'0 (by positivity)
      rw [Real.sqrt_le_iff]
      refine ⟨ht_pos.le, ?_⟩
      have hbase2 : kappaConst k l * M / (8 * A0 * Qm3) ≤ target ^ (2 * (N + 1)) := by
        rw [div_le_iff₀ (by positivity)]
        have htarget_inv : target⁻¹ ^ (2 * (N + 1)) =
            (8 * K / ε') ^ (2 * (N + 1)) * A0 ^ (2 * (N + 1)) * (1 + 8 * Real.sqrt (Real.exp 1) / A0) ^ (2 * (N + 1)) := by
          dsimp only [target]; rw [inv_div]
          have : 8 * K * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0) / ε' =
              (8 * K / ε') * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0) := by ring
          rw [this, mul_pow, mul_pow]
        have hA0_cmp : A0 ^ (2 * (N + 1)) ≤ (4 * A0) ^ (2 * N + 1) * (8 * A0) := by
          rw [mul_pow, show 2 * (N + 1) = (2 * N + 1) + 1 by omega, pow_succ]
          have h1 : (1 : ℝ) ≤ 4 ^ (2 * N + 1) * 8 := by
            have : (1 : ℝ) ≤ 4 ^ (2 * N + 1) := one_le_pow₀ (by norm_num)
            linarith
          have h2 : 0 ≤ A0 ^ (2 * N + 1) * A0 := by positivity
          calc A0 ^ (2 * N + 1) * A0 = 1 * (A0 ^ (2 * N + 1) * A0) := by ring
            _ ≤ (4 ^ (2 * N + 1) * 8) * (A0 ^ (2 * N + 1) * A0) := mul_le_mul_of_nonneg_right h1 h2
            _ = _ := by ring
        have hB_ge : target⁻¹ ^ (2 * (N + 1)) * (kappaConst k l * M) ≤ 8 * A0 * Qm3 := by
          rw [htarget_inv]
          calc (8 * K / ε') ^ (2 * (N + 1)) * A0 ^ (2 * (N + 1)) *
                (1 + 8 * Real.sqrt (Real.exp 1) / A0) ^ (2 * (N + 1)) * (kappaConst k l * M)
              ≤ (8 * K / ε') ^ (2 * (N + 1)) * ((4 * A0) ^ (2 * N + 1) * (8 * A0)) *
                  (1 + 8 * Real.sqrt (Real.exp 1) / A0) ^ (2 * (N + 1)) * (kappaConst k l * M) := by
                have h1 := mul_le_mul_of_nonneg_left hA0_cmp (by positivity : (0 : ℝ) ≤ (8 * K / ε') ^ (2 * (N + 1)))
                have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 + 8 * Real.sqrt (Real.exp 1) / A0) ^ (2 * (N + 1)))
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = 8 * A0 * B := by dsimp only [B]; ring
            _ ≤ 8 * A0 * Qm3 := mul_le_mul_of_nonneg_left hB_le (by positivity)
        have hcancel : target ^ (2 * (N + 1)) * target⁻¹ ^ (2 * (N + 1)) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ ht_pos.ne', one_pow]
        calc kappaConst k l * M
            = target ^ (2 * (N + 1)) * (target⁻¹ ^ (2 * (N + 1)) * (kappaConst k l * M)) := by
              rw [← mul_assoc, hcancel, one_mul]
          _ ≤ target ^ (2 * (N + 1)) * (8 * A0 * Qm3) :=
              mul_le_mul_of_nonneg_left hB_ge (by positivity)
      have hrp := Real.rpow_le_rpow (by positivity) hbase2 (by positivity : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ))
      rw [← Real.rpow_natCast target, ← Real.rpow_mul ht_pos.le] at hrp
      have hexp : ((2 * (N + 1) : ℕ) : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) = 2 := by
        push_cast; field_simp [hN1_pos.ne']
      rw [hexp, Real.rpow_two] at hrp
      exact hrp
    calc K * errorRateE (Q - 1) k l A0
        ≤ K * (8 * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0) * Real.sqrt r) :=
          mul_le_mul_of_nonneg_left hE_le_sqrt hKpos.le
      _ ≤ K * (8 * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0) *
            (ε' / (8 * K * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_r_bound (by positivity)) hKpos.le
      _ = ε' := by
          have hne : 8 * K * A0 * (1 + 8 * Real.sqrt (Real.exp 1) / A0) ≠ 0 := by positivity
          field_simp [hne]
  have hThm3 := theorem3_operational_convergence_rates hk hl P d₁ d₂ hd₁ hd₂ hd₁_diag hd₂_diag
  constructor
  · -- Interior case
    intro D hD1 hD2 turn
    set Dmin := min D.1 D.2
    have hDmin : 0 < Dmin := lt_min hD1 hD2
    set A0 := M * (1 + Dmax / Dmin)
    have hA0_geM : M ≤ A0 := by dsimp [A0]; nlinarith [div_nonneg hDmax0 hDmin.le]
    set Q := explicitRoundBoundInterior k l A0 ε
    have hQ4 : 4 ≤ Q := by dsimp [Q, explicitRoundBoundInterior]; omega
    refine ⟨hQ4, ?_⟩
    have h1 := (hThm3.1 D hD1 hD2 Q hQ4 turn).2
    have h2 := hbound_E A0 ε hA0_geM hε0 hε1
    linarith
  · -- Zero-distortion face `J ≠ ∅`
    intro D hD1 hD2 hJ pmin dminPos hpmin hdmin hPmin hd₁min hd₂min turn
    -- Pick `t > 0` small enough that `t ≤ D_+` and `psiRepair K pmin dminPos (2 * t) ≤ ε / 2`
    -- (using `continuous_psiRepair` and `psiRepair_zero`!)
    have hKge1 : 1 ≤ K := by linarith
    have hcont := (continuous_psiRepair (pmin := pmin) (dminPos := dminPos) hKpos.le).continuousAt (x := 0)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hpsi_lt⟩ := hcont (ε / 2) (half_pos hε0)
    set t := min (δ / 4) (min (if D.1 = 0 then 1 else D.1) (if D.2 = 0 then 1 else D.2))
    have ht_pos : 0 < t := by
      dsimp only [t]
      refine lt_min (by linarith) (lt_min ?_ ?_)
      · by_cases h : D.1 = 0
        · simp [h]
        · simp [h, lt_of_le_of_ne hD1 (Ne.symm h)]
      · by_cases h : D.2 = 0
        · simp [h]
        · simp [h, lt_of_le_of_ne hD2 (Ne.symm h)]
    have ht1 : D.1 > 0 → t ≤ D.1 := fun h => by
      have hne : D.1 ≠ 0 := ne_of_gt h
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by simp [hne]))
    have ht2 : D.2 > 0 → t ≤ D.2 := fun h => by
      have hne : D.2 ≠ 0 := ne_of_gt h
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by simp [hne]))
    set cardJ : ℝ := (if D.1 = 0 then 1 else 0) + (if D.2 = 0 then 1 else 0)
    have hcardJ_le : cardJ ≤ 2 := by dsimp [cardJ]; split_ifs <;> norm_num
    have hcardJ_nn : 0 ≤ cardJ := by dsimp [cardJ]; split_ifs <;> norm_num
    have hpsi_le : psiRepair K pmin dminPos (cardJ * t) ≤ ε / 2 := by
      have hdist : dist (cardJ * t) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hcardJ_nn ht_pos.le)]
        have ht_le : t ≤ δ / 4 := min_le_left _ _
        nlinarith
      have hlt := hpsi_lt hdist
      rw [psiRepair_zero hKge1, Real.dist_eq, sub_zero,
          abs_of_nonneg (psiRepair_nonneg hKge1)] at hlt
      exact hlt.le
    set A0 := M * (1 + Dmax / t)
    have hA0_geM : M ≤ A0 := by dsimp [A0]; nlinarith [div_nonneg hDmax0 ht_pos.le]
    set Q0 := explicitRoundBoundInterior k l A0 (ε / 2)
    refine ⟨Q0 + 3, by dsimp [Q0, explicitRoundBoundInterior]; omega, ?_⟩
    have h1 := (hThm3.2 D hD1 hD2 hJ hpmin hdmin hPmin hd₁min hd₂min t ht_pos ht1 ht2
      (Q0 + 3) (by dsimp [Q0, explicitRoundBoundInterior]; omega) turn).2
    have hsub : Q0 + 3 - 4 = Q0 - 1 := by dsimp [Q0, explicitRoundBoundInterior]; omega
    rw [hsub] at h1
    have h2 := hbound_E A0 (ε / 2) hA0_geM (half_pos hε0) (by linarith)
    linarith

end Theorem3AndCorollary1

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
