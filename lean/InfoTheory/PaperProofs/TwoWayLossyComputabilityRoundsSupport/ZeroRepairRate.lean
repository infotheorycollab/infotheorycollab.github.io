import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ZeroRepair
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ContinuityModulus
import Mathlib.Tactic

/-!
# Three-Round Exact-Zero Repair: Rare-Event Probability and Rate Bound (Proposition 2)

Completes **Proposition 2** (`prop:repair`) on top of `ZeroRepair.lean` and `ContinuityModulus.lean`:
- Appends the three deterministic alternating repair rounds to any `q`-round alternating
  protocol tree `π : AltTree X Y q turn`, producing a `(q + 3)`-round tree `π'`.
- Proves exact zero distortion on every selected hard-zero coordinate (`j ∈ J`) and no
  increase on any remaining coordinate (`i ∉ J`).
- Proves the rare-event probability bound `e ≤ θ := min(1, K √(τ / (p_min d_min⁺)))`
  via disjoint witnessing bad pairs and Cauchy–Schwarz / Jensen.
- Proves the information-rate increase bound `r(π') - r(π) ≤ Ψ(τ)`.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset InfoTheory InfoTheory.Bridge Set

section ZeroRepairRate

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Rare-event probability threshold `θ = min(1, K √(τ / (p_min d_min⁺)))` (Eq. (10)/(11)). -/
noncomputable def thetaRepair (K pmin dminPos τ : ℝ) : ℝ :=
  min 1 (K * Real.sqrt (τ / (pmin * dminPos)))

/-- Three-round repair rate overhead `Ψ(τ)` (Eq. (10) / Prop. 2). -/
noncomputable def psiRepair (K pmin dminPos τ : ℝ) : ℝ :=
  let θ := thetaRepair K pmin dminPos τ
  min (log2 K) (binaryEntropy (min θ (1 / 2)) + θ * (log2 3 + log2 K))

lemma thetaRepair_nonneg {K pmin dminPos τ : ℝ} (hK : 0 ≤ K) :
    0 ≤ thetaRepair K pmin dminPos τ :=
  le_min zero_le_one (mul_nonneg hK (Real.sqrt_nonneg _))

lemma thetaRepair_le_one (K pmin dminPos τ : ℝ) :
    thetaRepair K pmin dminPos τ ≤ 1 :=
  min_le_left _ _

lemma thetaRepair_mono {K pmin dminPos τ₁ τ₂ : ℝ} (hK : 0 ≤ K) (hp : 0 < pmin)
    (hd : 0 < dminPos) (hτ : τ₁ ≤ τ₂) :
    thetaRepair K pmin dminPos τ₁ ≤ thetaRepair K pmin dminPos τ₂ := by
  unfold thetaRepair
  apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hτ (mul_pos hp hd).le)) hK

lemma psiRepair_mono {K pmin dminPos τ₁ τ₂ : ℝ} (hK : 1 ≤ K) (hp : 0 < pmin)
    (hd : 0 < dminPos) (hτ : τ₁ ≤ τ₂) :
    psiRepair K pmin dminPos τ₁ ≤ psiRepair K pmin dminPos τ₂ := by
  unfold psiRepair
  set θ₁ := thetaRepair K pmin dminPos τ₁
  set θ₂ := thetaRepair K pmin dminPos τ₂
  have hθ : θ₁ ≤ θ₂ := thetaRepair_mono (by linarith) hp hd hτ
  have hθ1_0 : 0 ≤ θ₁ := thetaRepair_nonneg (by linarith)
  have hθ1_1 : θ₁ ≤ 1 := thetaRepair_le_one K pmin dminPos τ₁
  have hbin : binaryEntropy (min θ₁ (1 / 2)) ≤ binaryEntropy (min θ₂ (1 / 2)) := by
    have hmin_le : min θ₁ (1 / 2) ≤ min θ₂ (1 / 2) := min_le_min hθ le_rfl
    have h0 : 0 ≤ min θ₁ (1 / 2) := le_min hθ1_0 (by norm_num)
    have h1 : min θ₁ (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have h := binaryEntropy_le_min_half h0 h1 hmin_le
    rwa [min_eq_left (min_le_right _ _)] at h
  have hlogK : 0 ≤ log2 K := by
    unfold log2; exact div_nonneg (Real.log_nonneg hK) (Real.log_pos (by norm_num)).le
  have hlog3 : 0 ≤ log2 3 := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num)).le
  apply min_le_min le_rfl
  nlinarith

lemma psiRepair_nonneg {K pmin dminPos τ : ℝ} (hK : 1 ≤ K) :
    0 ≤ psiRepair K pmin dminPos τ := by
  unfold psiRepair
  have hlogK : 0 ≤ log2 K := by
    unfold log2; exact div_nonneg (Real.log_nonneg hK) (Real.log_pos (by norm_num)).le
  have hlog3 : 0 ≤ log2 3 := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num)).le
  have hθ0 : 0 ≤ thetaRepair K pmin dminPos τ := thetaRepair_nonneg (by linarith)
  have hbin0 : 0 ≤ binaryEntropy (min (thetaRepair K pmin dminPos τ) (1 / 2)) := by
    unfold binaryEntropy
    exact add_nonneg (negPLogP_nonneg ((min_le_right _ _).trans (by norm_num)))
      (negPLogP_nonneg (by linarith [le_min hθ0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]))
  exact le_min hlogK (add_nonneg hbin0 (mul_nonneg hθ0 (add_nonneg hlog3 hlogK)))

lemma psiRepair_zero {K pmin dminPos : ℝ} (hK : 1 ≤ K) :
    psiRepair K pmin dminPos 0 = 0 := by
  have hlogK : 0 ≤ log2 K := by
    unfold log2; exact div_nonneg (Real.log_nonneg hK) (Real.log_pos (by norm_num)).le
  have h1 : negPLogP 1 = 0 := by unfold negPLogP log2; simp
  unfold psiRepair thetaRepair
  simp [Real.sqrt_zero, binaryEntropy, negPLogP_zero, h1, min_eq_right hlogK]

lemma continuous_psiRepair {K pmin dminPos : ℝ} (hK : 0 ≤ K) :
    Continuous (fun τ : ℝ => psiRepair K pmin dminPos τ) := by
  have hθ : Continuous (fun τ : ℝ => thetaRepair K pmin dminPos τ) := by
    unfold thetaRepair
    exact continuous_const.min (continuous_const.mul ((continuous_id.div_const _).sqrt))
  have hmin : Continuous (fun τ : ℝ => min (thetaRepair K pmin dminPos τ) (1 / 2)) :=
    hθ.min continuous_const
  have hbin : Continuous (fun τ : ℝ => binaryEntropy (min (thetaRepair K pmin dminPos τ) (1 / 2))) := by
    have hEq : (fun τ : ℝ => binaryEntropy (min (thetaRepair K pmin dminPos τ) (1 / 2))) =
        (fun τ : ℝ => let x := min (thetaRepair K pmin dminPos τ) (1 / 2)
          (-(x * Real.log x) - (1 - x) * Real.log (1 - x)) / Real.log 2) := by
      funext τ
      dsimp only
      set x := min (thetaRepair K pmin dminPos τ) (1 / 2)
      have hx0 : 0 ≤ x := le_min (thetaRepair_nonneg hK) (by norm_num)
      have hx1 : x ≤ 1 / 2 := min_le_right _ _
      have h1mx : 0 < 1 - x := by linarith
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr h1mx)]
      by_cases hx : x ≤ 0
      · have hx0' : x = 0 := le_antisymm hx hx0
        rw [if_pos hx, hx0']
        simp
      · rw [if_neg hx]; ring
    rw [hEq]
    have hc1 : Continuous (fun τ : ℝ => -(min (thetaRepair K pmin dminPos τ) (1 / 2) *
        Real.log (min (thetaRepair K pmin dminPos τ) (1 / 2)))) :=
      (Real.continuous_mul_log.comp hmin).neg
    have hc2 : Continuous (fun τ : ℝ => (1 - min (thetaRepair K pmin dminPos τ) (1 / 2)) *
        Real.log (1 - min (thetaRepair K pmin dminPos τ) (1 / 2))) :=
      Real.continuous_mul_log.comp (continuous_const.sub hmin)
    exact (hc1.sub hc2).div_const (Real.log 2)
  unfold psiRepair
  exact continuous_const.min (hbin.add (hθ.mul continuous_const))

/-! ### Construction of the Three-Round Repair Subtree at Each Leaf -/

private noncomputable def repairEquiv (α : Type*) [Fintype α] [Nonempty α] :
    α ≃ Fin (Fintype.card α - 1 + 1) :=
  (Fintype.equivFin α).trans (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)

/-- Build a deterministic 3-round repair subtree starting at `turn = true` (Terminal 1 speaks first). -/
noncomputable def leafRepairTreeTrue [DecidableEq X] [DecidableEq Y]
    (row : X → Bool) (col : Y → Bool) (φ₁ : Y → X) (φ₂ : X → Y) : AltTree X Y 3 true :=
  let m1 := Fintype.card (Option X) - 1
  let m2 := Fintype.card (Option (Y ⊕ Y)) - 1
  let e1 := repairEquiv (Option X)
  let e2 := repairEquiv (Option (Y ⊕ Y))
  .nodeA m1 (fun x => pointMass (e1 (repairFirst row x))) fun v1 =>
    .nodeB m2 (fun y => pointMass (e2 (repairSecond col y (e1.symm v1)))) fun v2 =>
      .nodeA m1 (fun x => pointMass (e1 (repairThird x (e2.symm v2)))) fun v3 =>
        .leaf false
          (fun y => repairDecodeX φ₁ y (e1.symm v1) (e1.symm v3))
          (fun x => repairDecodeY φ₂ x (e2.symm v2))

/-- Build a deterministic 3-round repair subtree starting at `turn = false` (Terminal 2 speaks first). -/
noncomputable def leafRepairTreeFalse [DecidableEq X] [DecidableEq Y]
    (row : X → Bool) (col : Y → Bool) (φ₁ : Y → X) (φ₂ : X → Y) : AltTree X Y 3 false :=
  let m1 := Fintype.card (Option Y) - 1
  let m2 := Fintype.card (Option (X ⊕ X)) - 1
  let e1 := repairEquiv (Option Y)
  let e2 := repairEquiv (Option (X ⊕ X))
  .nodeB m1 (fun y => pointMass (e1 (repairFirst col y))) fun v1 =>
    .nodeA m2 (fun x => pointMass (e2 (repairSecond row x (e1.symm v1)))) fun v2 =>
      .nodeB m1 (fun y => pointMass (e1 (repairThird y (e2.symm v2)))) fun v3 =>
        .leaf true
          (fun y => repairDecodeY φ₁ y (e2.symm v2))
          (fun x => repairDecodeX φ₂ x (e1.symm v1) (e1.symm v3))

/-- Append the 3-round deterministic exact-zero repair at every leaf of `π`. -/
noncomputable def repairAltTree [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hardX hardY : Bool) :
    ∀ {q : ℕ} {turn : Bool}, ProbDist X → ProbDist Y → AltTree X Y q turn → AltTree X Y (q + 3) turn
  | 0, true, a, b, .leaf _ φ₁ φ₂ =>
      let bad (x : X) (y : Y) :=
        0 < likelihoodTable P a b x y ∧ 0 < hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x))
      leafRepairTreeTrue (deletedRow a.pmf b.pmf bad) (deletedColumn a.pmf b.pmf bad) φ₁ φ₂
  | 0, false, a, b, .leaf _ φ₁ φ₂ =>
      let bad (x : X) (y : Y) :=
        0 < likelihoodTable P a b x y ∧ 0 < hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x))
      leafRepairTreeFalse (deletedRow a.pmf b.pmf bad) (deletedColumn a.pmf b.pmf bad) φ₁ φ₂
  | _ + 1, true, a, b, .nodeA m K next =>
      .nodeA m K (fun j => repairAltTree P d₁ d₂ hardX hardY (splitPosterior a K j) b (next j))
  | _ + 1, false, a, b, .nodeB m K next =>
      .nodeB m K (fun j => repairAltTree P d₁ d₂ hardX hardY a (splitPosterior b K j) (next j))

/-! ### Rare-Event Probability Bound (Cauchy–Schwarz + Jensen) -/

/-- At a single leaf `(a, b)`, the deleted unnormalized mass is at most `√(K L_t / (p_min d_min⁺))`. -/
lemma leaf_deleted_mass_le (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (φ₁ : Y → X) (φ₂ : X → Y)
    (hardX hardY : Bool) {pmin dminPos : ℝ} (hpmin : 0 < pmin) (hdmin : 0 < dminPos)
    (hPmin : ∀ x y, 0 < P.pmf (x, y) → pmin ≤ P.pmf (x, y))
    (hd₁0 : ∀ x x', 0 ≤ d₁ x x') (hd₂0 : ∀ y y', 0 ≤ d₂ y y')
    (hd₁min : ∀ x x', hardX = true → 0 < d₁ x x' → dminPos ≤ d₁ x x')
    (hd₂min : ∀ y y', hardY = true → 0 < d₂ y y' → dminPos ≤ d₂ y y') :
    let bad (x : X) (y : Y) :=
      0 < likelihoodTable P a b x y ∧ 0 < hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x))
    let row := deletedRow a.pmf b.pmf bad
    let col := deletedColumn a.pmf b.pmf bad
    let L := ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x))
    (∑ x : X, ∑ y : Y, if row x || col y then likelihoodTable P a b x y else 0) ≤
      Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ) * L / (pmin * dminPos)) := by
  classical
  dsimp only
  set bad : X → Y → Prop := fun x y =>
    0 < likelihoodTable P a b x y ∧ 0 < hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x))
  set row := deletedRow a.pmf b.pmf bad
  set col := deletedColumn a.pmf b.pmf bad
  set L := ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x))
  -- Step 1: Bound deleted mass by `∑_{x ∈ R} a(x) + ∑_{y ∈ C} b(y)`
  have hstep1 : (∑ x : X, ∑ y : Y, if row x || col y then likelihoodTable P a b x y else 0) ≤
      (∑ x : X, if row x then a.pmf x else 0) + (∑ y : Y, if col y then b.pmf y else 0) := by
    have hpt : ∀ x y, (if row x || col y then likelihoodTable P a b x y else 0) ≤
        (if row x then likelihoodTable P a b x y else 0) +
        (if col y then likelihoodTable P a b x y else 0) := by
      intro x y
      have hu := likelihoodTable_nonneg P a b x y
      cases row x <;> cases col y <;> simp <;> linarith
    have h1 : (∑ x : X, ∑ y : Y, if row x then likelihoodTable P a b x y else 0) ≤
        ∑ x : X, if row x then a.pmf x else 0 := by
      refine sum_le_sum fun x _ => ?_
      cases hr : row x
      · simp
      · simp only [ite_true]
        calc ∑ y : Y, likelihoodTable P a b x y
            = a.pmf x * ∑ y : Y, P.pmf (x, y) * b.pmf y := by
              unfold likelihoodTable; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
          _ ≤ a.pmf x * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (a.nonneg x)
              calc ∑ y : Y, P.pmf (x, y) * b.pmf y
                  ≤ ∑ y : Y, P.pmf (x, y) * 1 := by
                    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg (x, y))
                    rw [← b.sum_one]; exact single_le_sum (fun y' _ => b.nonneg y') (Finset.mem_univ y)
                _ ≤ ∑ x' : X, ∑ y : Y, P.pmf (x', y) := by
                    simp only [mul_one]
                    exact single_le_sum (fun x' _ => sum_nonneg fun y _ => P.nonneg (x', y)) (Finset.mem_univ x)
                _ = 1 := by rw [← Fintype.sum_prod_type, P.sum_one]
          _ = a.pmf x := mul_one _
    have h2 : (∑ x : X, ∑ y : Y, if col y then likelihoodTable P a b x y else 0) ≤
        ∑ y : Y, if col y then b.pmf y else 0 := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      cases hc : col y
      · simp
      · simp only [ite_true]
        calc ∑ x : X, likelihoodTable P a b x y
            = b.pmf y * ∑ x : X, P.pmf (x, y) * a.pmf x := by
              unfold likelihoodTable; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
          _ ≤ b.pmf y * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (b.nonneg y)
              calc ∑ x : X, P.pmf (x, y) * a.pmf x
                  ≤ ∑ x : X, P.pmf (x, y) * 1 := by
                    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg (x, y))
                    rw [← a.sum_one]; exact single_le_sum (fun x' _ => a.nonneg x') (Finset.mem_univ x)
                _ ≤ ∑ y' : Y, ∑ x : X, P.pmf (x, y') := by
                    simp only [mul_one]
                    exact single_le_sum (fun y' _ => sum_nonneg fun x _ => P.nonneg (x, y')) (Finset.mem_univ y)
                _ = 1 := by rw [sum_comm, ← Fintype.sum_prod_type, P.sum_one]
          _ = b.pmf y := mul_one _
    calc (∑ x : X, ∑ y : Y, if row x || col y then likelihoodTable P a b x y else 0)
        ≤ ∑ x : X, ∑ y : Y, ((if row x then likelihoodTable P a b x y else 0) +
            (if col y then likelihoodTable P a b x y else 0)) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y
      _ = (∑ x : X, ∑ y : Y, if row x then likelihoodTable P a b x y else 0) +
          (∑ x : X, ∑ y : Y, if col y then likelihoodTable P a b x y else 0) := by
          simp_rw [sum_add_distrib]
      _ ≤ _ := add_le_add h1 h2
  -- Step 2: Disjoint witnessing bad pairs give `∑_{R} a(x) + ∑_{C} b(y) ≤ ∑_{bad} √(a(x) b(y))`
  have hstep2 : (∑ x : X, if row x then a.pmf x else 0) + (∑ y : Y, if col y then b.pmf y else 0) ≤
      ∑ z : X × Y, if bad z.1 z.2 then Real.sqrt (a.pmf z.1 * b.pmf z.2) else 0 := by
    -- Split the RHS into `a(x) ≤ b(y)` and `b(y) < a(x)`!
    have hsplit : (∑ z : X × Y, if bad z.1 z.2 then Real.sqrt (a.pmf z.1 * b.pmf z.2) else 0) =
        (∑ x : X, ∑ y : Y, if bad x y ∧ a.pmf x ≤ b.pmf y then Real.sqrt (a.pmf x * b.pmf y) else 0) +
        (∑ y : Y, ∑ x : X, if bad x y ∧ b.pmf y < a.pmf x then Real.sqrt (a.pmf x * b.pmf y) else 0) := by
      rw [Fintype.sum_prod_type, sum_comm (f := fun y x => if bad x y ∧ b.pmf y < a.pmf x then _ else 0)]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases hb : bad x y
      · rcases le_or_gt (a.pmf x) (b.pmf y) with h | h
        · simp [hb, h, not_lt.mpr h]
        · simp [hb, h, not_le.mpr h]
      · simp [hb]
    rw [hsplit]
    apply add_le_add
    · refine sum_le_sum fun x _ => ?_
      by_cases hr : row x = true
      · rw [if_pos hr]
        have hex : ∃ y, bad x y ∧ a.pmf x ≤ b.pmf y := by
          simpa [row, deletedRow] using hr
        obtain ⟨y₀, hby₀, hle⟩ := hex
        have hsqrt : a.pmf x ≤ Real.sqrt (a.pmf x * b.pmf y₀) :=
          calc a.pmf x = Real.sqrt (a.pmf x ^ 2) := (Real.sqrt_sq (a.nonneg x)).symm
            _ ≤ Real.sqrt (a.pmf x * b.pmf y₀) :=
              Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_left hle (a.nonneg x))
        refine hsqrt.trans ?_
        have hsingle := single_le_sum (s := Finset.univ)
          (f := fun y => if bad x y ∧ a.pmf x ≤ b.pmf y then Real.sqrt (a.pmf x * b.pmf y) else 0)
          (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ y₀)
        simpa [hby₀, hle] using hsingle
      · simp only [Bool.not_eq_true] at hr; rw [hr]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact sum_nonneg fun y _ => by split_ifs <;> positivity
    · refine sum_le_sum fun y _ => ?_
      by_cases hc : col y = true
      · rw [if_pos hc]
        have hex : ∃ x, bad x y ∧ b.pmf y < a.pmf x := by
          simpa [col, deletedColumn] using hc
        obtain ⟨x₀, hbx₀, hlt⟩ := hex
        have hsqrt : b.pmf y ≤ Real.sqrt (a.pmf x₀ * b.pmf y) :=
          calc b.pmf y = Real.sqrt (b.pmf y ^ 2) := (Real.sqrt_sq (b.nonneg y)).symm
            _ ≤ Real.sqrt (a.pmf x₀ * b.pmf y) :=
              Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_right hlt.le (b.nonneg y))
        refine hsqrt.trans ?_
        have hsingle := single_le_sum (s := Finset.univ)
          (f := fun x => if bad x y ∧ b.pmf y < a.pmf x then Real.sqrt (a.pmf x * b.pmf y) else 0)
          (fun x _ => by split_ifs <;> positivity) (Finset.mem_univ x₀)
        simpa [hbx₀, hlt] using hsingle
      · simp only [Bool.not_eq_true] at hc; rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact sum_nonneg fun x _ => by split_ifs <;> positivity
  -- Step 3: Every bad pair satisfies `p_min * d_min⁺ * (a(x) b(y)) ≤ u(x,y) * hardDist`
  have hbad_sum : (∑ z : X × Y, if bad z.1 z.2 then a.pmf z.1 * b.pmf z.2 else 0) ≤
      L / (pmin * dminPos) := by
    rw [le_div_iff₀ (mul_pos hpmin hdmin)]
    rw [sum_mul]
    calc ∑ z : X × Y, (if bad z.1 z.2 then a.pmf z.1 * b.pmf z.2 else 0) * (pmin * dminPos)
        ≤ ∑ z : X × Y, likelihoodTable P a b z.1 z.2 *
            hardDistortion hardX hardY (d₁ z.1 (φ₁ z.2)) (d₂ z.2 (φ₂ z.1)) := by
          refine sum_le_sum fun ⟨x, y⟩ _ => ?_
          split_ifs with hb
          · have hPpos : 0 < P.pmf (x, y) := by
              by_contra hle; push_neg at hle
              have h0 : P.pmf (x, y) = 0 := le_antisymm hle (P.nonneg (x, y))
              have := hb.1; simp [likelihoodTable, h0] at this
            have hPge : pmin ≤ P.pmf (x, y) := hPmin x y hPpos
            have hdge : dminPos ≤ hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x)) := by
              have hb2 : 0 < hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x)) := hb.2
              unfold hardDistortion at hb2 ⊢
              cases hardX <;> cases hardY
              · simp at hb2
              · simp only [Bool.false_eq_true, ite_false, ite_true, zero_add] at hb2 ⊢
                exact hd₂min y (φ₂ x) rfl hb2
              · simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at hb2 ⊢
                exact hd₁min x (φ₁ y) rfl hb2
              · simp only [ite_true] at hb2 ⊢
                by_cases h1 : 0 < d₁ x (φ₁ y)
                · linarith [hd₁min x (φ₁ y) rfl h1, hd₂0 y (φ₂ x)]
                · have h0 : d₁ x (φ₁ y) = 0 := le_antisymm (le_of_not_gt h1) (hd₁0 x (φ₁ y))
                  have h2 : 0 < d₂ y (φ₂ x) := by linarith [hb2]
                  linarith [hd₂min y (φ₂ x) rfl h2, hd₁0 x (φ₁ y)]
            unfold likelihoodTable
            have hab : 0 ≤ a.pmf x * b.pmf y := mul_nonneg (a.nonneg x) (b.nonneg y)
            calc (a.pmf x * b.pmf y) * (pmin * dminPos)
                ≤ (a.pmf x * b.pmf y) * (P.pmf (x, y) * hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hPge hdge hdmin.le (P.nonneg (x, y))) hab
              _ = _ := by ring
          · rw [zero_mul]
            refine mul_nonneg (likelihoodTable_nonneg P a b x y) ?_
            unfold hardDistortion
            exact add_nonneg (by split <;> simp [hd₁0]) (by split <;> simp [hd₂0])
      _ = L := by rw [Fintype.sum_prod_type]
  -- Step 4: Cauchy–Schwarz `(∑_{z} f z)^2 ≤ K * ∑_{z} (f z)^2`
  have hcs : (∑ z : X × Y, if bad z.1 z.2 then Real.sqrt (a.pmf z.1 * b.pmf z.2) else 0) ≤
      Real.sqrt ((Fintype.card X * Fintype.card Y : ℝ) * L / (pmin * dminPos)) := by
    have hnn : 0 ≤ ∑ z : X × Y, if bad z.1 z.2 then Real.sqrt (a.pmf z.1 * b.pmf z.2) else 0 :=
      sum_nonneg fun z _ => by split_ifs <;> positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have hsq : (∑ z : X × Y, if bad z.1 z.2 then Real.sqrt (a.pmf z.1 * b.pmf z.2) else 0) ^ 2 ≤
        ((Finset.univ : Finset (X × Y)).card : ℝ) *
          ∑ z : X × Y, (if bad z.1 z.2 then Real.sqrt (a.pmf z.1 * b.pmf z.2) else 0) ^ 2 := by
      have hcs0 := sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (X × Y)))
        (f := fun _ => (1 : ℝ))
        (g := fun z => if bad z.1 z.2 then Real.sqrt (a.pmf z.1 * b.pmf z.2) else 0)
      simpa using hcs0
    have hcard : ((Finset.univ : Finset (X × Y)).card : ℝ) = (Fintype.card X * Fintype.card Y : ℝ) := by
      simp [Fintype.card_prod]
    have hsq_eq : ∑ z : X × Y, (if bad z.1 z.2 then Real.sqrt (a.pmf z.1 * b.pmf z.2) else 0) ^ 2 =
        ∑ z : X × Y, if bad z.1 z.2 then a.pmf z.1 * b.pmf z.2 else 0 := by
      refine sum_congr rfl fun z _ => ?_
      split_ifs
      · exact Real.sq_sqrt (mul_nonneg (a.nonneg z.1) (b.nonneg z.2))
      · norm_num
    rw [hcard, hsq_eq] at hsq
    calc _ ≤ (Fintype.card X * Fintype.card Y : ℝ) * (L / (pmin * dminPos)) :=
          hsq.trans (mul_le_mul_of_nonneg_left hbad_sum (by positivity))
      _ = _ := by ring
  exact hstep1.trans (hstep2.trans hcs)

/-! ### Distortion Guarantees and Rate Bound for `repairAltTree` -/

lemma leafRepairTreeTrue_distortions [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (row : X → Bool) (col : Y → Bool)
    (φ₁ : Y → X) (φ₂ : X → Y) :
    treeDist1Unnorm P d₁ a b (leafRepairTreeTrue row col φ₁ φ₂) =
      ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * d₁ x (repairOutputs row col φ₁ φ₂ x y).1 ∧
    treeDist2Unnorm P d₂ a b (leafRepairTreeTrue row col φ₁ φ₂) =
      ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * d₂ y (repairOutputs row col φ₁ φ₂ x y).2 := by
  rw [treeDist1Unnorm_eq_leafSum, treeDist2Unnorm_eq_leafSum]
  set π := leafRepairTreeTrue row col φ₁ φ₂
  let m1 := Fintype.card (Option X) - 1
  let m2 := Fintype.card (Option (Y ⊕ Y)) - 1
  let e1 := repairEquiv (Option X)
  let e2 := repairEquiv (Option (Y ⊕ Y))
  have hsum : ∀ (F : X → Y → LeafType π → ℝ),
      (∑ t : LeafType π, ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * (treeKernel π x y).pmf t * F x y t) =
      ∑ x : X, ∑ y : Y, likelihoodTable P a b x y *
        F x y ⟨e1 (repairFirst row x),
               ⟨e2 (repairSecond col y (repairFirst row x)),
                ⟨e1 (repairThird x (repairSecond col y (repairFirst row x))), ()⟩⟩⟩ := by
    intro F
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    change ∑ p : Σ (v1 : Fin (m1 + 1)), Σ (v2 : Fin (m2 + 1)), Σ (v3 : Fin (m1 + 1)), Unit, _ = _
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single (e1 (repairFirst row x))]
    · rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single (e2 (repairSecond col y (repairFirst row x)))]
      · rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single (e1 (repairThird x (repairSecond col y (repairFirst row x))))]
        · simp [π, leafRepairTreeTrue, treeKernel, pointMass, ProbDist.uniform, e1, e2, Fintype.card_punit]
        · intro v3 _ hv3
          simp [π, leafRepairTreeTrue, treeKernel, pointMass, e1, e2, hv3, hv3.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v2 _ hv2
        rw [Fintype.sum_sigma]; apply sum_eq_zero; intro v3 _
        simp [π, leafRepairTreeTrue, treeKernel, pointMass, e1, e2, hv2, hv2.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v1 _ hv1
      rw [Fintype.sum_sigma]; apply sum_eq_zero; intro v2 _
      rw [Fintype.sum_sigma]; apply sum_eq_zero; intro v3 _
      simp [π, leafRepairTreeTrue, treeKernel, pointMass, e1, e2, hv1, hv1.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · rw [hsum (fun x y t => d₁ x (treeDec1 π t y))]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp [π, leafRepairTreeTrue, treeDec1, repairOutputs, e1, e2]
  · rw [hsum (fun x y t => d₂ y (treeDec2 π t x))]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp [π, leafRepairTreeTrue, treeDec2, repairOutputs, e1, e2]

lemma leafRepairTreeFalse_distortions [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (row : X → Bool) (col : Y → Bool)
    (φ₁ : Y → X) (φ₂ : X → Y) :
    treeDist1Unnorm P d₁ a b (leafRepairTreeFalse row col φ₁ φ₂) =
      ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * d₁ x (repairOutputs row col φ₁ φ₂ x y).1 ∧
    treeDist2Unnorm P d₂ a b (leafRepairTreeFalse row col φ₁ φ₂) =
      ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * d₂ y (repairOutputs row col φ₁ φ₂ x y).2 := by
  rw [treeDist1Unnorm_eq_leafSum, treeDist2Unnorm_eq_leafSum]
  set π := leafRepairTreeFalse row col φ₁ φ₂
  let m1 := Fintype.card (Option Y) - 1
  let m2 := Fintype.card (Option (X ⊕ X)) - 1
  let e1 := repairEquiv (Option Y)
  let e2 := repairEquiv (Option (X ⊕ X))
  have hsum : ∀ (F : X → Y → LeafType π → ℝ),
      (∑ t : LeafType π, ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * (treeKernel π x y).pmf t * F x y t) =
      ∑ x : X, ∑ y : Y, likelihoodTable P a b x y *
        F x y ⟨e1 (repairFirst col y),
               ⟨e2 (repairSecond row x (repairFirst col y)),
                ⟨e1 (repairThird y (repairSecond row x (repairFirst col y))), ()⟩⟩⟩ := by
    intro F
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    change ∑ p : Σ (v1 : Fin (m1 + 1)), Σ (v2 : Fin (m2 + 1)), Σ (v3 : Fin (m1 + 1)), Unit, _ = _
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single (e1 (repairFirst col y))]
    · rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single (e2 (repairSecond row x (repairFirst col y)))]
      · rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single (e1 (repairThird y (repairSecond row x (repairFirst col y))))]
        · simp [π, leafRepairTreeFalse, treeKernel, pointMass, ProbDist.uniform, e1, e2, Fintype.card_punit]
        · intro v3 _ hv3
          simp [π, leafRepairTreeFalse, treeKernel, pointMass, e1, e2, hv3, hv3.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v2 _ hv2
        rw [Fintype.sum_sigma]; apply sum_eq_zero; intro v3 _
        simp [π, leafRepairTreeFalse, treeKernel, pointMass, e1, e2, hv2, hv2.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v1 _ hv1
      rw [Fintype.sum_sigma]; apply sum_eq_zero; intro v2 _
      rw [Fintype.sum_sigma]; apply sum_eq_zero; intro v3 _
      simp [π, leafRepairTreeFalse, treeKernel, pointMass, e1, e2, hv1, hv1.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hswap : ∀ x y,
      (repairDecodeY φ₁ y (repairSecond row x (repairFirst col y)),
       repairDecodeX φ₂ x (repairFirst col y) (repairThird y (repairSecond row x (repairFirst col y)))) =
      repairOutputs row col φ₁ φ₂ x y := by
    intro x y
    have h1 := repairOutputs_eq col row φ₂ φ₁ y x
    have h2 := repairOutputs_eq row col φ₁ φ₂ x y
    unfold repairOutputs at h1
    cases hr : row x <;> cases hc : col y <;> simp_all
  constructor
  · rw [hsum (fun x y t => d₁ x (treeDec1 π t y))]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have h := congrArg Prod.fst (hswap x y)
    dsimp only at h
    simp only [π, leafRepairTreeFalse, treeDec1, e1, e2, Equiv.symm_apply_apply]
    rw [h]
  · rw [hsum (fun x y t => d₂ y (treeDec2 π t x))]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have h := congrArg Prod.snd (hswap x y)
    dsimp only at h
    simp only [π, leafRepairTreeFalse, treeDec2, e1, e2, Equiv.symm_apply_apply]
    rw [h]

lemma repairAltTree_distortions [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hn₁ : ∀ x z, 0 ≤ d₁ x z) (hn₂ : ∀ y z, 0 ≤ d₂ y z)
    (hd₁ : ∀ x, d₁ x x = 0) (hd₂ : ∀ y, d₂ y y = 0)
    (hardX hardY : Bool) :
    ∀ {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) (π : AltTree X Y q turn),
      treeDist1Unnorm P d₁ a b (repairAltTree P d₁ d₂ hardX hardY a b π) ≤ treeDist1Unnorm P d₁ a b π ∧
      treeDist2Unnorm P d₂ a b (repairAltTree P d₁ d₂ hardX hardY a b π) ≤ treeDist2Unnorm P d₂ a b π ∧
      (hardX = true → treeDist1Unnorm P d₁ a b (repairAltTree P d₁ d₂ hardX hardY a b π) = 0) ∧
      (hardY = true → treeDist2Unnorm P d₂ a b (repairAltTree P d₁ d₂ hardX hardY a b π) = 0)
  | 0, true, a, b, .leaf _ φ₁ φ₂ => by
    simp only [repairAltTree, treeDist1Unnorm, treeDist2Unnorm]
    have ⟨h1, h2⟩ := leafRepairTreeTrue_distortions P a b d₁ d₂
      (deletedRow a.pmf b.pmf (fun x y => 0 < likelihoodTable P a b x y ∧
        0 < hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x))))
      (deletedColumn a.pmf b.pmf (fun x y => 0 < likelihoodTable P a b x y ∧
        0 < hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x)))) φ₁ φ₂
    rw [h1, h2]
    have hpt := fun x y => threeRoundRepair_pointwise a.pmf b.pmf (likelihoodTable P a b)
      d₁ d₂ hn₁ hn₂ hd₁ hd₂ φ₁ φ₂ hardX hardY x y
    refine ⟨sum_le_sum fun x _ => sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hpt x y).1 (likelihoodTable_nonneg P a b x y),
            sum_le_sum fun x _ => sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hpt x y).2.1 (likelihoodTable_nonneg P a b x y), ?_, ?_⟩
    · intro hX
      apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
      rcases eq_or_lt_of_le (likelihoodTable_nonneg P a b x y) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [((hpt x y).2.2 hpos).1 hX, mul_zero]
    · intro hY
      apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
      rcases eq_or_lt_of_le (likelihoodTable_nonneg P a b x y) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [((hpt x y).2.2 hpos).2 hY, mul_zero]
  | 0, false, a, b, .leaf _ φ₁ φ₂ => by
    simp only [repairAltTree, treeDist1Unnorm, treeDist2Unnorm]
    have ⟨h1, h2⟩ := leafRepairTreeFalse_distortions P a b d₁ d₂
      (deletedRow a.pmf b.pmf (fun x y => 0 < likelihoodTable P a b x y ∧
        0 < hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x))))
      (deletedColumn a.pmf b.pmf (fun x y => 0 < likelihoodTable P a b x y ∧
        0 < hardDistortion hardX hardY (d₁ x (φ₁ y)) (d₂ y (φ₂ x)))) φ₁ φ₂
    rw [h1, h2]
    have hpt := fun x y => threeRoundRepair_pointwise a.pmf b.pmf (likelihoodTable P a b)
      d₁ d₂ hn₁ hn₂ hd₁ hd₂ φ₁ φ₂ hardX hardY x y
    refine ⟨sum_le_sum fun x _ => sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hpt x y).1 (likelihoodTable_nonneg P a b x y),
            sum_le_sum fun x _ => sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hpt x y).2.1 (likelihoodTable_nonneg P a b x y), ?_, ?_⟩
    · intro hX
      apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
      rcases eq_or_lt_of_le (likelihoodTable_nonneg P a b x y) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [((hpt x y).2.2 hpos).1 hX, mul_zero]
    · intro hY
      apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
      rcases eq_or_lt_of_le (likelihoodTable_nonneg P a b x y) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [((hpt x y).2.2 hpos).2 hY, mul_zero]
  | _ + 1, true, a, b, .nodeA _ K next => by
    simp only [repairAltTree, treeDist1Unnorm, treeDist2Unnorm]
    have ih := fun j => repairAltTree_distortions P d₁ d₂ hn₁ hn₂ hd₁ hd₂ hardX hardY
      (splitPosterior a K j) b (next j)
    refine ⟨sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).1 (splitWeight_nonneg a K j),
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2.1 (splitWeight_nonneg a K j),
            fun hX => sum_eq_zero fun j _ => by rw [(ih j).2.2.1 hX, mul_zero],
            fun hY => sum_eq_zero fun j _ => by rw [(ih j).2.2.2 hY, mul_zero]⟩
  | _ + 1, false, a, b, .nodeB _ K next => by
    simp only [repairAltTree, treeDist1Unnorm, treeDist2Unnorm]
    have ih := fun j => repairAltTree_distortions P d₁ d₂ hn₁ hn₂ hd₁ hd₂ hardX hardY
      a (splitPosterior b K j) (next j)
    refine ⟨sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).1 (splitWeight_nonneg b K j),
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2.1 (splitWeight_nonneg b K j),
            fun hX => sum_eq_zero fun j _ => by rw [(ih j).2.2.1 hX, mul_zero],
            fun hY => sum_eq_zero fun j _ => by rw [(ih j).2.2.2 hY, mul_zero]⟩

/-- Information-theoretic bound for a 4-valued event `(E₁, E₂)` with `Pr[(0,0)] = 1 - e`
and remaining mass `e`: `H(E₁, E₂) ≤ h₂(e) + e · log₂ 3`. -/
lemma entropy_boolPair_le (Q : ProbDist (Bool × Bool)) :
    let e := 1 - Q.pmf (false, false)
    shannonEntropy Q ≤ binaryEntropy e + e * log2 3 := by
  dsimp only
  set p0 := Q.pmf (false, false)
  set e := 1 - p0
  have hp0_0 : 0 ≤ p0 := Q.nonneg (false, false)
  have hp0_1 : p0 ≤ 1 := by
    rw [← Q.sum_one]; exact single_le_sum (fun z _ => Q.nonneg z) (Finset.mem_univ (false, false))
  have he0 : 0 ≤ e := by linarith
  have hsum3 : Q.pmf (false, true) + Q.pmf (true, false) + Q.pmf (true, true) = e := by
    have h := Q.sum_one
    rw [Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool] at h
    linarith
  have hH : shannonEntropy Q = negPLogP p0 +
      (negPLogP (Q.pmf (false, true)) + negPLogP (Q.pmf (true, false)) + negPLogP (Q.pmf (true, true))) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  rw [hH]
  unfold binaryEntropy
  rw [show 1 - e = p0 by ring]
  rcases eq_or_lt_of_le he0 with he_zero | he_pos
  · have h1 : Q.pmf (false, true) = 0 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false), Q.nonneg (true, true)]
    have h2 : Q.pmf (true, false) = 0 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false), Q.nonneg (true, true)]
    have h3 : Q.pmf (true, true) = 0 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false), Q.nonneg (true, true)]
    rw [← he_zero, h1, h2, h3]; simp [negPLogP_zero]
  · let R : ProbDist (Fin 3) :=
      { pmf := fun i => match i with
          | ⟨0, _⟩ => Q.pmf (false, true) / e
          | ⟨1, _⟩ => Q.pmf (true, false) / e
          | ⟨2, _⟩ => Q.pmf (true, true) / e
        nonneg := fun i => by fin_cases i <;> exact div_nonneg (Q.nonneg _) he_pos.le
        sum_one := by
          rw [Fin.sum_univ_three]
          dsimp only
          rw [← add_div, ← add_div, hsum3, div_self he_pos.ne'] }
    have hR := shannonEntropy_le_log2_card R
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hR
    have hmul : e * shannonEntropy R =
        (negPLogP (Q.pmf (false, true)) + negPLogP (Q.pmf (true, false)) + negPLogP (Q.pmf (true, true))) -
          negPLogP e := by
      unfold shannonEntropy
      rw [Fin.sum_univ_three, mul_add, mul_add]
      dsimp only [R]
      rw [negPLogP_div_pos (Q.nonneg (false, true)) he_pos,
          negPLogP_div_pos (Q.nonneg (true, false)) he_pos,
          negPLogP_div_pos (Q.nonneg (true, true)) he_pos]
      have hnege : negPLogP e = -e * log2 e := by
        unfold negPLogP; rw [if_neg (not_le.mpr he_pos)]
      have hsum_log : (Q.pmf (false, true) + Q.pmf (true, false) + Q.pmf (true, true)) * log2 e = e * log2 e :=
        congrArg (· * log2 e) hsum3
      linarith
    nlinarith

/-- Subadditivity of `negPLogP`: for all `a, b ≥ 0`, `negPLogP (a + b) ≤ negPLogP a + negPLogP b`. -/
private lemma negPLogP_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a + b) ≤ negPLogP a + negPLogP b := by
  rcases eq_or_lt_of_le ha with rfl | hap
  · simp [negPLogP_zero]
  rcases eq_or_lt_of_le hb with rfl | hbp
  · simp [negPLogP_zero]
  have hab : 0 < a + b := add_pos hap hbp
  unfold negPLogP log2
  rw [if_neg (not_le.mpr hab), if_neg (not_le.mpr hap), if_neg (not_le.mpr hbp)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log a ≤ Real.log (a + b) := Real.log_le_log hap (by linarith)
  have h2 : Real.log b ≤ Real.log (a + b) := Real.log_le_log hbp (by linarith)
  have hd1 : Real.log a / Real.log 2 ≤ Real.log (a + b) / Real.log 2 :=
    div_le_div_of_nonneg_right h1 hlog2.le
  have hd2 : Real.log b / Real.log 2 ≤ Real.log (a + b) / Real.log 2 :=
    div_le_div_of_nonneg_right h2 hlog2.le
  nlinarith

/-- Unnormalized discrete entropy bound: for `f : α → ℝ` nonnegative,
`∑ x, negPLogP (f x) - negPLogP (∑ x, f x) ≤ (∑ x, f x) * log₂ |α|`. -/
private lemma sum_negPLogP_sub_le {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x : α, negPLogP (f x) - negPLogP (∑ x : α, f x) ≤
      (∑ x : α, f x) * log2 (Fintype.card α : ℝ) := by
  set S := ∑ x : α, f x
  have hS : 0 ≤ S := sum_nonneg fun x _ => hf x
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · have hf0 : ∀ x, f x = 0 := fun x => by
      have hle : f x ≤ S := single_le_sum (fun x' _ => hf x') (Finset.mem_univ x)
      linarith [hf x]
    simp [hf0, ← hS0, negPLogP_zero]
  · let q : ProbDist α :=
      { pmf := fun x => f x / S
        nonneg := fun x => div_nonneg (hf x) hSpos.le
        sum_one := by rw [← sum_div, div_self hSpos.ne'] }
    have hH := shannonEntropy_le_log2_card q
    have hmul : S * shannonEntropy q = (∑ x : α, negPLogP (f x)) - negPLogP S := by
      unfold shannonEntropy
      rw [mul_sum]
      have ht : ∀ x, S * negPLogP (q.pmf x) = negPLogP (f x) + f x * log2 S :=
        fun x => negPLogP_div_pos (hf x) hSpos
      simp_rw [ht, sum_add_distrib, ← sum_mul]
      have hnegS : negPLogP S = -S * log2 S := by
        unfold negPLogP; rw [if_neg (not_le.mpr hSpos)]
      linarith
    nlinarith

/-- Exact residual entropy of both 3-round deterministic leaf repair subtrees equals the
residual entropy restricted to the non-deleted rectangle `!row x && !col y`. -/
private lemma leafRepair_residualEntropy_eq [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (row : X → Bool) (col : Y → Bool) (φ₁ : Y → X) (φ₂ : X → Y) :
    let u := likelihoodTable P a b
    let Bkeep :=
      2 * (∑ x : X, ∑ y : Y, if !row x && !col y then negPLogP (u x y) else 0) -
      (∑ y : Y, if !col y then negPLogP (∑ x : X, if !row x then u x y else 0) else 0) -
      (∑ x : X, if !row x then negPLogP (∑ y : Y, if !col y then u x y else 0) else 0)
    treeResidualEntropy P a b (leafRepairTreeTrue row col φ₁ φ₂) = Bkeep ∧
    treeResidualEntropy P a b (leafRepairTreeFalse row col φ₁ φ₂) = Bkeep := by
  classical
  dsimp only
  set u := likelihoodTable P a b
  -- Use `treeResidualEntropy_eq_augDist` or directly `treeResidualEntropy_eq_leafSum`!
  -- Even cleaner: for any deterministic tree `π` with leaf kernel `K(t | x, y) = 1[t = g(x, y)]`,
  -- `treeResidualEntropy P a b π = ∑_t (2 ∑_{x,y : g(x,y)=t} negPLogP u(x,y) - ∑_y negPLogP (∑_{x : g(x,y)=t} u(x,y)) - ∑_x negPLogP (∑_{y : g(x,y)=t} u(x,y)))`!
  have hdet : ∀ {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) (g : X → Y → LeafType π),
      (∀ x y t, (treeKernel π x y).pmf t = if t = g x y then 1 else 0) →
      treeResidualEntropy P a b π =
        ∑ t : LeafType π,
          (2 * (∑ x : X, ∑ y : Y, if t = g x y then negPLogP (u x y) else 0) -
           (∑ y : Y, negPLogP (∑ x : X, if t = g x y then u x y else 0)) -
           (∑ x : X, negPLogP (∑ y : Y, if t = g x y then u x y else 0))) := by
    intro q turn π g hg
    rw [treeResidualEntropy_eq_leafSum]
    refine sum_congr rfl fun t _ => ?_
    set w := treeLeafWeight a b π t
    set at' := treeLeafPostA a b π t
    set bt' := treeLeafPostB a b π t
    have hw : 0 ≤ w := treeLeafWeight_nonneg a b π t
    have hfac : ∀ x y, w * likelihoodTable P at' bt' x y = if t = g x y then u x y else 0 := fun x y => by
      rw [← likelihoodTable_mul_treeKernel, hg x y t]
      split_ifs <;> simp [u]
    have hcol : ∀ y, w * colMass P at' bt' y = ∑ x : X, if t = g x y then u x y else 0 := fun y => by
      unfold colMass; rw [mul_sum]; exact sum_congr rfl fun x _ => hfac x y
    have hrow : ∀ x, w * rowMass P at' bt' x = ∑ y : Y, if t = g x y then u x y else 0 := fun x => by
      unfold rowMass; rw [mul_sum]; exact sum_congr rfl fun y _ => hfac x y
    have h1 : ∀ x y, negPLogP (w * likelihoodTable P at' bt' x y) =
        w * negPLogP (likelihoodTable P at' bt' x y) + likelihoodTable P at' bt' x y * negPLogP w := by
      intro x y
      by_cases hw0 : w = 0
      · rw [hw0]; simp [negPLogP_zero]
      · by_cases hu0 : likelihoodTable P at' bt' x y = 0
        · rw [hu0]; simp [negPLogP_zero]
        · have hwp : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
          have hup : 0 < likelihoodTable P at' bt' x y :=
            lt_of_le_of_ne (likelihoodTable_nonneg P at' bt' x y) (Ne.symm hu0)
          unfold negPLogP
          rw [if_neg (not_le.mpr (mul_pos hwp hup)), if_neg (not_le.mpr hup), if_neg (not_le.mpr hwp),
            log2_mul_pos hwp hup]
          ring
    have h2 : ∀ y, negPLogP (w * colMass P at' bt' y) =
        w * negPLogP (colMass P at' bt' y) + colMass P at' bt' y * negPLogP w := by
      intro y
      by_cases hw0 : w = 0
      · rw [hw0]; simp [negPLogP_zero]
      · by_cases hc0 : colMass P at' bt' y = 0
        · rw [hc0]; simp [negPLogP_zero]
        · have hwp : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
          have hcp : 0 < colMass P at' bt' y :=
            lt_of_le_of_ne (colMass_nonneg P at' bt' y) (Ne.symm hc0)
          unfold negPLogP
          rw [if_neg (not_le.mpr (mul_pos hwp hcp)), if_neg (not_le.mpr hcp), if_neg (not_le.mpr hwp),
            log2_mul_pos hwp hcp]
          ring
    have h3 : ∀ x, negPLogP (w * rowMass P at' bt' x) =
        w * negPLogP (rowMass P at' bt' x) + rowMass P at' bt' x * negPLogP w := by
      intro x
      by_cases hw0 : w = 0
      · rw [hw0]; simp [negPLogP_zero]
      · by_cases hr0 : rowMass P at' bt' x = 0
        · rw [hr0]; simp [negPLogP_zero]
        · have hwp : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
          have hrp : 0 < rowMass P at' bt' x :=
            lt_of_le_of_ne (rowMass_nonneg P at' bt' x) (Ne.symm hr0)
          unfold negPLogP
          rw [if_neg (not_le.mpr (mul_pos hwp hrp)), if_neg (not_le.mpr hrp), if_neg (not_le.mpr hwp),
            log2_mul_pos hwp hrp]
          ring
    have hfac_neg : ∀ x y, (if t = g x y then negPLogP (u x y) else 0) =
        negPLogP (w * likelihoodTable P at' bt' x y) := fun x y => by
      rw [hfac x y]; split_ifs <;> simp [negPLogP_zero]
    simp_rw [hfac_neg, ← hcol, ← hrow, h1, h2, h3, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [sum_colMass, sum_rowMass]
    have hZ : ∑ x : X, ∑ y : Y, likelihoodTable P at' bt' x y = totalMass P at' bt' := rfl
    rw [hZ]
    unfold residualEntropy
    ring
  -- Helper: for any `g : X → Y → T` such that `g x y = t0 ↔ !row x && !col y` and `g` is injective on `row x || col y`,
  -- the sum over `t` collapses to `Bkeep`!
  have hcollapse : ∀ {T : Type} [Fintype T] [DecidableEq T] (g : X → Y → T) (t0 : T),
      (∀ x y, g x y = t0 ↔ (!row x && !col y) = true) →
      (∀ x₁ y₁ x₂ y₂, g x₁ y₁ = g x₂ y₂ → g x₁ y₁ ≠ t0 → x₁ = x₂ ∧ y₁ = y₂) →
      (∑ t : T,
        (2 * (∑ x : X, ∑ y : Y, if t = g x y then negPLogP (u x y) else 0) -
         (∑ y : Y, negPLogP (∑ x : X, if t = g x y then u x y else 0)) -
         (∑ x : X, negPLogP (∑ y : Y, if t = g x y then u x y else 0)))) =
      2 * (∑ x : X, ∑ y : Y, if !row x && !col y then negPLogP (u x y) else 0) -
      (∑ y : Y, if !col y then negPLogP (∑ x : X, if !row x then u x y else 0) else 0) -
      (∑ x : X, if !row x then negPLogP (∑ y : Y, if !col y then u x y else 0) else 0) := by
    intro T _ _ g t0 ht0 hinj
    rw [Finset.sum_eq_single t0]
    · -- At `t = t0`:
      have hiff : ∀ x y, (t0 = g x y) ↔ (!row x && !col y) = true := fun x y => by
        rw [eq_comm, ht0 x y]
      have h1 : (∑ x : X, ∑ y : Y, if t0 = g x y then negPLogP (u x y) else 0) =
          ∑ x : X, ∑ y : Y, if !row x && !col y then negPLogP (u x y) else 0 :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [hiff x y]
      have h2 : (∑ y : Y, negPLogP (∑ x : X, if t0 = g x y then u x y else 0)) =
          ∑ y : Y, if !col y then negPLogP (∑ x : X, if !row x then u x y else 0) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        cases hc : col y
        · simp only [Bool.not_false, ite_true]
          congr 1; refine sum_congr rfl fun x _ => by simp [hiff x y, hc]
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          have hzero : ∑ x : X, (if t0 = g x y then u x y else 0) = 0 :=
            sum_eq_zero fun x _ => by simp [hiff x y, hc]
          rw [hzero, negPLogP_zero]
      have h3 : (∑ x : X, negPLogP (∑ y : Y, if t0 = g x y then u x y else 0)) =
          ∑ x : X, if !row x then negPLogP (∑ y : Y, if !col y then u x y else 0) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        cases hr : row x
        · simp only [Bool.not_false, ite_true]
          congr 1; refine sum_congr rfl fun y _ => by simp [hiff x y, hr]
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          have hzero : ∑ y : Y, (if t0 = g x y then u x y else 0) = 0 :=
            sum_eq_zero fun y _ => by simp [hiff x y, hr]
          rw [hzero, negPLogP_zero]
      rw [h1, h2, h3]
    · -- At `t ≠ t0`: at most one `(x, y)` maps to `t`, so `2 * negPLogP u - negPLogP u - negPLogP u = 0`!
      intro t _ ht
      by_cases hex : ∃ x y, g x y = t
      · obtain ⟨x₀, y₀, hxy₀⟩ := hex
        have huniq : ∀ x y, t = g x y ↔ x = x₀ ∧ y = y₀ := fun x y => by
          constructor
          · intro h; exact hinj x y x₀ y₀ (h.symm.trans hxy₀.symm) (by rw [← h]; exact ht)
          · rintro ⟨rfl, rfl⟩; exact hxy₀.symm
        have h1 : (∑ x : X, ∑ y : Y, if t = g x y then negPLogP (u x y) else 0) = negPLogP (u x₀ y₀) := by
          rw [Finset.sum_eq_single x₀]
          · rw [Finset.sum_eq_single y₀]
            · simp [hxy₀]
            · intro y _ hy; simp [huniq x₀ y, hy]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx; apply sum_eq_zero; intro y _; simp [huniq x y, hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ y : Y, negPLogP (∑ x : X, if t = g x y then u x y else 0)) = negPLogP (u x₀ y₀) := by
          rw [Finset.sum_eq_single y₀]
          · congr 1
            rw [Finset.sum_eq_single x₀]
            · simp [hxy₀]
            · intro x _ hx; simp [huniq x y₀, hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy
            have hz : ∑ x : X, (if t = g x y then u x y else 0) = 0 :=
              sum_eq_zero fun x _ => by simp [huniq x y, hy]
            rw [hz, negPLogP_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h3 : (∑ x : X, negPLogP (∑ y : Y, if t = g x y then u x y else 0)) = negPLogP (u x₀ y₀) := by
          rw [Finset.sum_eq_single x₀]
          · congr 1
            rw [Finset.sum_eq_single y₀]
            · simp [hxy₀]
            · intro y _ hy; simp [huniq x₀ y, hy]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx
            have hz : ∑ y : Y, (if t = g x y then u x y else 0) = 0 :=
              sum_eq_zero fun y _ => by simp [huniq x y, hx]
            rw [hz, negPLogP_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2, h3]; ring
      · push_neg at hex
        have hne : ∀ x y, t ≠ g x y := fun x y h => hex x y h.symm
        simp [hne, negPLogP_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · -- `leafRepairTreeTrue`
    set π := leafRepairTreeTrue row col φ₁ φ₂
    let e1 := repairEquiv (Option X)
    let e2 := repairEquiv (Option (Y ⊕ Y))
    let g : X → Y → LeafType π := fun x y =>
      ⟨e1 (repairFirst row x),
       ⟨e2 (repairSecond col y (repairFirst row x)),
        ⟨e1 (repairThird x (repairSecond col y (repairFirst row x))), ()⟩⟩⟩
    let t0 : LeafType π := ⟨e1 none, ⟨e2 none, ⟨e1 none, ()⟩⟩⟩
    have hg : ∀ x y t, (treeKernel π x y).pmf t = if t = g x y then 1 else 0 := by
      intro x y ⟨v1, v2, v3, u'⟩
      cases u'
      simp only [π, leafRepairTreeTrue, treeKernel, pointMass, ProbDist.uniform, g, e1, e2]
      by_cases h1 : v1 = repairEquiv (Option X) (repairFirst row x)
      · subst h1
        simp only [Equiv.symm_apply_apply]
        by_cases h2 : v2 = repairEquiv (Option (Y ⊕ Y)) (repairSecond col y (repairFirst row x))
        · subst h2
          simp only [Equiv.symm_apply_apply]
          by_cases h3 : v3 = repairEquiv (Option X) (repairThird x (repairSecond col y (repairFirst row x)))
          · subst h3; simp [Fintype.card_punit]
          · simp [h3, Ne.symm h3]
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    rw [hdet π g hg]
    refine hcollapse g t0 ?_ ?_
    · intro x y
      dsimp only [g, t0]
      constructor
      · intro heq
        have h1' : e1 (repairFirst row x) = e1 none := by injection heq
        have h23 : (⟨e2 (repairSecond col y (repairFirst row x)),
            ⟨e1 (repairThird x (repairSecond col y (repairFirst row x))), ()⟩⟩ :
            Σ _ : Fin (Fintype.card (Option (Y ⊕ Y)) - 1 + 1),
              Σ _ : Fin (Fintype.card (Option X) - 1 + 1), PUnit) =
            ⟨e2 none, ⟨e1 none, ()⟩⟩ := by
          injection heq with _ hrest
        have h2' : e2 (repairSecond col y (repairFirst row x)) = e2 none := by injection h23
        have h1 : repairFirst row x = none := e1.injective h1'
        have h2 : repairSecond col y (repairFirst row x) = none := e2.injective h2'
        cases hr : row x <;> cases hc : col y <;>
          simp [repairFirst, repairSecond, hr, hc] at h1 h2 ⊢
      · intro hrc
        cases hr : row x <;> cases hc : col y
        · have hf1 : repairFirst row x = none := by simp [repairFirst, hr]
          have hf2 : repairSecond col y (none : Option X) = none := by simp [repairSecond, hc]
          have hf3 : repairThird x (none : Option (Y ⊕ Y)) = none := by simp [repairThird]
          rw [hf1, hf2, hf3]
        · simp [hr, hc] at hrc
        · simp [hr, hc] at hrc
        · simp [hr, hc] at hrc
    · intro x₁ y₁ x₂ y₂ heq hne
      dsimp only [g, t0] at heq hne
      have h1' : e1 (repairFirst row x₁) = e1 (repairFirst row x₂) := by injection heq
      have h23 : (⟨e2 (repairSecond col y₁ (repairFirst row x₁)),
          ⟨e1 (repairThird x₁ (repairSecond col y₁ (repairFirst row x₁))), ()⟩⟩ :
          Σ _ : Fin (Fintype.card (Option (Y ⊕ Y)) - 1 + 1),
            Σ _ : Fin (Fintype.card (Option X) - 1 + 1), PUnit) =
          ⟨e2 (repairSecond col y₂ (repairFirst row x₂)),
           ⟨e1 (repairThird x₂ (repairSecond col y₂ (repairFirst row x₂))), ()⟩⟩ := by
        injection heq with _ hrest
      have h2' : e2 (repairSecond col y₁ (repairFirst row x₁)) =
          e2 (repairSecond col y₂ (repairFirst row x₂)) := by injection h23
      have h3' : e1 (repairThird x₁ (repairSecond col y₁ (repairFirst row x₁))) =
          e1 (repairThird x₂ (repairSecond col y₂ (repairFirst row x₂))) := by
        injection h23 with _ hrest2
        injection hrest2
      have h1 : repairFirst row x₁ = repairFirst row x₂ := e1.injective h1'
      have h2 : repairSecond col y₁ (repairFirst row x₁) = repairSecond col y₂ (repairFirst row x₂) :=
        e2.injective h2'
      have h3 : repairThird x₁ (repairSecond col y₁ (repairFirst row x₁)) =
          repairThird x₂ (repairSecond col y₂ (repairFirst row x₂)) :=
        e1.injective h3'
      cases hr1 : row x₁ <;> cases hc1 : col y₁ <;> cases hr2 : row x₂ <;> cases hc2 : col y₂
      · exfalso; apply hne
        have hf1 : repairFirst row x₁ = none := by simp [repairFirst, hr1]
        have hf2 : repairSecond col y₁ (none : Option X) = none := by simp [repairSecond, hc1]
        have hf3 : repairThird x₁ (none : Option (Y ⊕ Y)) = none := by simp [repairThird]
        rw [hf1, hf2, hf3]
      all_goals
        simp [repairFirst, repairSecond, repairThird, hr1, hc1, hr2, hc2] at h1 h2 h3 ⊢ <;>
        first | exact ⟨h1, h2⟩ | exact ⟨h3, h2⟩ | exact ⟨h2, h3⟩ | exact ⟨h2, h1⟩
  · -- `leafRepairTreeFalse`
    set π := leafRepairTreeFalse row col φ₁ φ₂
    let e1 := repairEquiv (Option Y)
    let e2 := repairEquiv (Option (X ⊕ X))
    let g : X → Y → LeafType π := fun x y =>
      ⟨e1 (repairFirst col y),
       ⟨e2 (repairSecond row x (repairFirst col y)),
        ⟨e1 (repairThird y (repairSecond row x (repairFirst col y))), ()⟩⟩⟩
    let t0 : LeafType π := ⟨e1 none, ⟨e2 none, ⟨e1 none, ()⟩⟩⟩
    have hg : ∀ x y t, (treeKernel π x y).pmf t = if t = g x y then 1 else 0 := by
      intro x y ⟨v1, v2, v3, u'⟩
      cases u'
      simp only [π, leafRepairTreeFalse, treeKernel, pointMass, ProbDist.uniform, g, e1, e2]
      by_cases h1 : v1 = repairEquiv (Option Y) (repairFirst col y)
      · subst h1
        simp only [Equiv.symm_apply_apply]
        by_cases h2 : v2 = repairEquiv (Option (X ⊕ X)) (repairSecond row x (repairFirst col y))
        · subst h2
          simp only [Equiv.symm_apply_apply]
          by_cases h3 : v3 = repairEquiv (Option Y) (repairThird y (repairSecond row x (repairFirst col y)))
          · subst h3; simp [Fintype.card_punit]
          · simp [h3, Ne.symm h3]
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    rw [hdet π g hg]
    refine hcollapse g t0 ?_ ?_
    · intro x y
      dsimp only [g, t0]
      constructor
      · intro heq
        have h1' : e1 (repairFirst col y) = e1 none := by injection heq
        have h23 : (⟨e2 (repairSecond row x (repairFirst col y)),
            ⟨e1 (repairThird y (repairSecond row x (repairFirst col y))), ()⟩⟩ :
            Σ _ : Fin (Fintype.card (Option (X ⊕ X)) - 1 + 1),
              Σ _ : Fin (Fintype.card (Option Y) - 1 + 1), PUnit) =
            ⟨e2 none, ⟨e1 none, ()⟩⟩ := by
          injection heq with _ hrest
        have h2' : e2 (repairSecond row x (repairFirst col y)) = e2 none := by injection h23
        have h1 : repairFirst col y = none := e1.injective h1'
        have h2 : repairSecond row x (repairFirst col y) = none := e2.injective h2'
        cases hr : row x <;> cases hc : col y <;>
          simp [repairFirst, repairSecond, hr, hc] at h1 h2 ⊢
      · intro hrc
        cases hr : row x <;> cases hc : col y
        · have hf1 : repairFirst col y = none := by simp [repairFirst, hc]
          have hf2 : repairSecond row x (none : Option Y) = none := by simp [repairSecond, hr]
          have hf3 : repairThird y (none : Option (X ⊕ X)) = none := by simp [repairThird]
          rw [hf1, hf2, hf3]
        · simp [hr, hc] at hrc
        · simp [hr, hc] at hrc
        · simp [hr, hc] at hrc
    · intro x₁ y₁ x₂ y₂ heq hne
      dsimp only [g, t0] at heq hne
      have h1' : e1 (repairFirst col y₁) = e1 (repairFirst col y₂) := by injection heq
      have h23 : (⟨e2 (repairSecond row x₁ (repairFirst col y₁)),
          ⟨e1 (repairThird y₁ (repairSecond row x₁ (repairFirst col y₁))), ()⟩⟩ :
          Σ _ : Fin (Fintype.card (Option (X ⊕ X)) - 1 + 1),
            Σ _ : Fin (Fintype.card (Option Y) - 1 + 1), PUnit) =
          ⟨e2 (repairSecond row x₂ (repairFirst col y₂)),
           ⟨e1 (repairThird y₂ (repairSecond row x₂ (repairFirst col y₂))), ()⟩⟩ := by
        injection heq with _ hrest
      have h2' : e2 (repairSecond row x₁ (repairFirst col y₁)) =
          e2 (repairSecond row x₂ (repairFirst col y₂)) := by injection h23
      have h3' : e1 (repairThird y₁ (repairSecond row x₁ (repairFirst col y₁))) =
          e1 (repairThird y₂ (repairSecond row x₂ (repairFirst col y₂))) := by
        injection h23 with _ hrest2
        injection hrest2
      have h1 : repairFirst col y₁ = repairFirst col y₂ := e1.injective h1'
      have h2 : repairSecond row x₁ (repairFirst col y₁) = repairSecond row x₂ (repairFirst col y₂) :=
        e2.injective h2'
      have h3 : repairThird y₁ (repairSecond row x₁ (repairFirst col y₁)) =
          repairThird y₂ (repairSecond row x₂ (repairFirst col y₂)) :=
        e1.injective h3'
      cases hr1 : row x₁ <;> cases hc1 : col y₁ <;> cases hr2 : row x₂ <;> cases hc2 : col y₂
      · exfalso; apply hne
        have hf1 : repairFirst col y₁ = none := by simp [repairFirst, hc1]
        have hf2 : repairSecond row x₁ (none : Option Y) = none := by simp [repairSecond, hr1]
        have hf3 : repairThird y₁ (none : Option (X ⊕ X)) = none := by simp [repairThird]
        rw [hf1, hf2, hf3]
      all_goals
        simp [repairFirst, repairSecond, repairThird, hr1, hc1, hr2, hc2] at h1 h2 h3 ⊢ <;>
        first | exact ⟨h1, h2⟩ | exact ⟨h3, h2⟩ | exact ⟨h2, h3⟩ | exact ⟨h2, h1⟩

/-- Single-leaf residual entropy drop of the 3-round deterministic repair is bounded by
`(negPLogP m00 + negPLogP m10 + negPLogP m01 + negPLogP m11 - negPLogP Z) + del * log₂ K`. -/
private lemma leafRepair_residualDrop_le [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (row : X → Bool) (col : Y → Bool) (φ₁ : Y → X) (φ₂ : X → Y) :
    let u := likelihoodTable P a b
    let m00 := ∑ x : X, ∑ y : Y, if !row x && !col y then u x y else 0
    let m10 := ∑ x : X, ∑ y : Y, if row x && !col y then u x y else 0
    let m01 := ∑ x : X, ∑ y : Y, if !row x && col y then u x y else 0
    let m11 := ∑ x : X, ∑ y : Y, if row x && col y then u x y else 0
    let del := m10 + m01 + m11
    let bound := (negPLogP m00 + negPLogP m10 + negPLogP m01 + negPLogP m11 - negPLogP (totalMass P a b)) +
      del * log2 (Fintype.card X * Fintype.card Y : ℝ)
    residualEntropy P a b - treeResidualEntropy P a b (leafRepairTreeTrue row col φ₁ φ₂) ≤ bound ∧
    residualEntropy P a b - treeResidualEntropy P a b (leafRepairTreeFalse row col φ₁ φ₂) ≤ bound := by
  have ⟨hT, hF⟩ := leafRepair_residualEntropy_eq P a b row col φ₁ φ₂
  dsimp only at hT hF ⊢
  rw [hT, hF]
  refine ⟨?_, ?_⟩ <;> (
    set u := likelihoodTable P a b
    set Z := totalMass P a b
    set m00 := ∑ x : X, ∑ y : Y, if !row x && !col y then u x y else 0
    set m10 := ∑ x : X, ∑ y : Y, if row x && !col y then u x y else 0
    set m01 := ∑ x : X, ∑ y : Y, if !row x && col y then u x y else 0
    set m11 := ∑ x : X, ∑ y : Y, if row x && col y then u x y else 0
    set del := m10 + m01 + m11
    have hu : ∀ x y, 0 ≤ u x y := likelihoodTable_nonneg P a b
    -- Term 1 (Y-conditioned): `≤ del * log₂ |X| + negPLogP (m00 + m01) + negPLogP (m10 + m11) - negPLogP Z`
    have hTerm1 :
        ((∑ x : X, ∑ y : Y, negPLogP (u x y)) - (∑ y : Y, negPLogP (colMass P a b y))) -
        ((∑ x : X, ∑ y : Y, if !row x && !col y then negPLogP (u x y) else 0) -
          (∑ y : Y, if !col y then negPLogP (∑ x : X, if !row x then u x y else 0) else 0)) ≤
        del * log2 (Fintype.card X : ℝ) +
          (negPLogP (m00 + m01) + negPLogP (m10 + m11) - negPLogP Z) := by
      let c0 (y : Y) := ∑ x : X, if !row x then u x y else 0
      let c1 (y : Y) := ∑ x : X, if row x then u x y else 0
      have hc_add : ∀ y, c0 y + c1 y = colMass P a b y := fun y => by
        unfold colMass; simp only [c0, c1, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => by cases row x <;> simp [u]
      have hc0_nn : ∀ y, 0 ≤ c0 y := fun y => sum_nonneg fun x _ => by split_ifs <;> simp [hu]
      have hc1_nn : ∀ y, 0 ≤ c1 y := fun y => sum_nonneg fun x _ => by split_ifs <;> simp [hu]
      have hbin_nn : ∀ y, 0 ≤ negPLogP (c0 y) + negPLogP (c1 y) - negPLogP (colMass P a b y) := fun y => by
        rw [← hc_add y]; linarith [negPLogP_add_le (hc0_nn y) (hc1_nn y)]
      have hperY : ∀ y : Y,
          ((∑ x : X, negPLogP (u x y)) - negPLogP (colMass P a b y)) -
          ((∑ x : X, if !row x && !col y then negPLogP (u x y) else 0) -
            (if !col y then negPLogP (c0 y) else 0)) ≤
          (if col y then colMass P a b y else c1 y) * log2 (Fintype.card X : ℝ) +
            (negPLogP (c0 y) + negPLogP (c1 y) - negPLogP (colMass P a b y)) := by
        intro y
        cases hcy : col y
        · simp only [Bool.not_false, Bool.and_true, ite_true, Bool.false_eq_true, ite_false]
          have hsub : (∑ x : X, negPLogP (u x y)) - (∑ x : X, if !row x then negPLogP (u x y) else 0) =
              ∑ x : X, negPLogP (if row x then u x y else 0) := by
            rw [← sum_sub_distrib]; refine sum_congr rfl fun x _ => by cases row x <;> simp [negPLogP_zero]
          have hent := sum_negPLogP_sub_le (fun x => if row x then u x y else 0)
            (fun x => by split_ifs <;> simp [hu])
          linarith
        · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, sum_const_zero, sub_zero]
          have hent := sum_negPLogP_sub_le (fun x => u x y) (fun x => hu x y)
          have hnn := hbin_nn y
          have hcol_eq : colMass P a b y = ∑ x : X, u x y := rfl
          rw [hcol_eq] at hnn ⊢
          linarith
      have hconc1 := condEntropy_unnorm_concave (ι := Y) (α := Bool)
        (fun y b => if b then c1 y else c0 y) (fun y b => by cases b <;> simp [hc0_nn, hc1_nn])
      simp only [Fintype.sum_bool] at hconc1
      have hsum_c0 : ∑ y : Y, c0 y = m00 + m01 := by
        simp only [c0, m00, m01]; rw [sum_comm, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_; rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => by cases row x <;> cases col y <;> simp
      have hsum_c1 : ∑ y : Y, c1 y = m10 + m11 := by
        simp only [c1, m10, m11]; rw [sum_comm, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_; rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => by cases row x <;> cases col y <;> simp
      have hsum_Z : ∑ y : Y, (c1 y + c0 y) = Z := by
        have : ∀ y, c1 y + c0 y = colMass P a b y := fun y => by rw [add_comm, hc_add]
        simp_rw [this]; exact sum_colMass P a b
      have hsum_del : ∑ y : Y, (if col y then colMass P a b y else c1 y) = del := by
        simp only [del, m10, m01, m11, c1, colMass]
        have hR : m10 + m01 + m11 = ∑ y : Y, ∑ x : X, if row x || col y then u x y else 0 := by
          simp only [m10, m01, m11]; rw [sum_comm (s := univ) (t := univ) (f := fun y x => if row x || col y then u x y else 0)]
          rw [← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_; rw [← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun y _ => by cases row x <;> cases col y <;> simp
        rw [hR]; refine sum_congr rfl fun y _ => by cases col y <;> simp [u]
      have hLHS_eq : ((∑ x : X, ∑ y : Y, negPLogP (u x y)) - (∑ y : Y, negPLogP (colMass P a b y))) -
          ((∑ x : X, ∑ y : Y, if !row x && !col y then negPLogP (u x y) else 0) -
            (∑ y : Y, if !col y then negPLogP (c0 y) else 0)) =
          ∑ y : Y, (((∑ x : X, negPLogP (u x y)) - negPLogP (colMass P a b y)) -
            ((∑ x : X, if !row x && !col y then negPLogP (u x y) else 0) -
              (if !col y then negPLogP (c0 y) else 0))) := by
        rw [sum_comm (f := fun x y => negPLogP (u x y)),
            sum_comm (f := fun x y => if !row x && !col y then negPLogP (u x y) else 0)]
        simp_rw [sum_sub_distrib]
      rw [hLHS_eq]
      calc _ ≤ ∑ y : Y, ((if col y then colMass P a b y else c1 y) * log2 (Fintype.card X : ℝ) +
                (negPLogP (c0 y) + negPLogP (c1 y) - negPLogP (colMass P a b y))) :=
              sum_le_sum fun y _ => hperY y
        _ = (∑ y : Y, (if col y then colMass P a b y else c1 y)) * log2 (Fintype.card X : ℝ) +
            ∑ y : Y, (negPLogP (c0 y) + negPLogP (c1 y) - negPLogP (colMass P a b y)) := by
              rw [sum_add_distrib, ← sum_mul]
        _ ≤ _ := by
              rw [hsum_del]
              have hconc1' : ∑ y : Y, (negPLogP (c0 y) + negPLogP (c1 y) - negPLogP (colMass P a b y)) ≤
                  negPLogP (m00 + m01) + negPLogP (m10 + m11) - negPLogP Z := by
                have hL : ∑ y : Y, (negPLogP (c0 y) + negPLogP (c1 y) - negPLogP (colMass P a b y)) =
                    ∑ y : Y, (negPLogP (c1 y) + negPLogP (c0 y) - negPLogP (c1 y + c0 y)) :=
                  sum_congr rfl fun y _ => by rw [add_comm (c1 y), hc_add y]; ring
                rw [hL]
                have hR' : negPLogP (∑ y : Y, c1 y) + negPLogP (∑ y : Y, c0 y) - negPLogP (∑ y : Y, (c1 y + c0 y)) =
                    negPLogP (m00 + m01) + negPLogP (m10 + m11) - negPLogP Z := by
                  rw [hsum_c0, hsum_c1, hsum_Z]; ring
                simpa [hR'] using hconc1
              linarith
    -- Term 2 (X-conditioned): `≤ del * log₂ |Y| + negPLogP m00 + negPLogP m01 - negPLogP (m00 + m01)`
    have hTerm2 :
        ((∑ x : X, ∑ y : Y, negPLogP (u x y)) - (∑ x : X, negPLogP (rowMass P a b x))) -
        ((∑ x : X, ∑ y : Y, if !row x && !col y then negPLogP (u x y) else 0) -
          (∑ x : X, if !row x then negPLogP (∑ y : Y, if !col y then u x y else 0) else 0)) ≤
        del * log2 (Fintype.card Y : ℝ) +
          (negPLogP m00 + negPLogP m01 - negPLogP (m00 + m01)) := by
      let r0 (x : X) := ∑ y : Y, if !col y then u x y else 0
      let r1 (x : X) := ∑ y : Y, if col y then u x y else 0
      have hr_add : ∀ x, r0 x + r1 x = rowMass P a b x := fun x => by
        unfold rowMass; simp only [r0, r1, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => by cases col y <;> simp [u]
      have hr0_nn : ∀ x, 0 ≤ r0 x := fun x => sum_nonneg fun y _ => by split_ifs <;> simp [hu]
      have hr1_nn : ∀ x, 0 ≤ r1 x := fun x => sum_nonneg fun y _ => by split_ifs <;> simp [hu]
      have hperX : ∀ x : X,
          ((∑ y : Y, negPLogP (u x y)) - negPLogP (rowMass P a b x)) -
          ((∑ y : Y, if !row x && !col y then negPLogP (u x y) else 0) -
            (if !row x then negPLogP (r0 x) else 0)) ≤
          (if row x then rowMass P a b x else r1 x) * log2 (Fintype.card Y : ℝ) +
            (if !row x then negPLogP (r0 x) + negPLogP (r1 x) - negPLogP (rowMass P a b x) else 0) := by
        intro x
        cases hrx : row x
        · simp only [Bool.not_false, Bool.true_and, ite_true, Bool.false_eq_true, ite_false]
          have hsub : (∑ y : Y, negPLogP (u x y)) - (∑ y : Y, if !col y then negPLogP (u x y) else 0) =
              ∑ y : Y, negPLogP (if col y then u x y else 0) := by
            rw [← sum_sub_distrib]; refine sum_congr rfl fun y _ => by cases col y <;> simp [negPLogP_zero]
          have hent := sum_negPLogP_sub_le (fun y => if col y then u x y else 0)
            (fun y => by split_ifs <;> simp [hu])
          linarith
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, sum_const_zero, sub_zero, add_zero]
          have hent := sum_negPLogP_sub_le (fun y => u x y) (fun y => hu x y)
          unfold rowMass at hent ⊢
          linarith
      have hconc2 := condEntropy_unnorm_concave (ι := X) (α := Bool)
        (fun x b => if !row x then (if b then r1 x else r0 x) else 0)
        (fun x b => by split_ifs <;> simp [hr0_nn, hr1_nn])
      simp only [Fintype.sum_bool] at hconc2
      have hsum_r0 : ∑ x : X, (if !row x then r0 x else 0) = m00 := by
        simp only [r0, m00]; refine sum_congr rfl fun x _ => by cases row x <;> simp
      have hsum_r1 : ∑ x : X, (if !row x then r1 x else 0) = m01 := by
        simp only [r1, m01]; refine sum_congr rfl fun x _ => by cases row x <;> simp
      have hsum_r01 : ∑ x : X, ((if !row x then r1 x else 0) + (if !row x then r0 x else 0)) = m00 + m01 := by
        rw [sum_add_distrib, hsum_r1, hsum_r0]; ring
      have hsum_del : ∑ x : X, (if row x then rowMass P a b x else r1 x) = del := by
        simp only [del, m10, m01, m11, r1, rowMass]
        have hR : m10 + m01 + m11 = ∑ x : X, ∑ y : Y, if row x || col y then u x y else 0 := by
          simp only [m10, m01, m11]
          rw [← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_; rw [← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun y _ => by cases row x <;> cases col y <;> simp
        rw [hR]; refine sum_congr rfl fun x _ => by cases row x <;> simp [u]
      have hLHS_eq : ((∑ x : X, ∑ y : Y, negPLogP (u x y)) - (∑ x : X, negPLogP (rowMass P a b x))) -
          ((∑ x : X, ∑ y : Y, if !row x && !col y then negPLogP (u x y) else 0) -
            (∑ x : X, if !row x then negPLogP (r0 x) else 0)) =
          ∑ x : X, (((∑ y : Y, negPLogP (u x y)) - negPLogP (rowMass P a b x)) -
            ((∑ y : Y, if !row x && !col y then negPLogP (u x y) else 0) -
              (if !row x then negPLogP (r0 x) else 0))) := by
        simp_rw [sum_sub_distrib]
      rw [hLHS_eq]
      calc _ ≤ ∑ x : X, ((if row x then rowMass P a b x else r1 x) * log2 (Fintype.card Y : ℝ) +
                (if !row x then negPLogP (r0 x) + negPLogP (r1 x) - negPLogP (rowMass P a b x) else 0)) :=
              sum_le_sum fun x _ => hperX x
        _ = (∑ x : X, (if row x then rowMass P a b x else r1 x)) * log2 (Fintype.card Y : ℝ) +
            ∑ x : X, (if !row x then negPLogP (r0 x) + negPLogP (r1 x) - negPLogP (rowMass P a b x) else 0) := by
              rw [sum_add_distrib, ← sum_mul]
        _ ≤ _ := by
              rw [hsum_del]
              have hL : ∑ x : X, (if !row x then negPLogP (r0 x) + negPLogP (r1 x) - negPLogP (rowMass P a b x) else 0) =
                  ∑ x : X, (negPLogP (if !row x then r1 x else 0) + negPLogP (if !row x then r0 x else 0) -
                    negPLogP ((if !row x then r1 x else 0) + (if !row x then r0 x else 0))) := by
                refine sum_congr rfl fun x _ => ?_
                cases row x
                · simp only [Bool.not_false, ite_true]; rw [add_comm (r1 x), hr_add x]; ring
                · simp [negPLogP_zero]
              rw [hL]
              have hR' : negPLogP (∑ x : X, if !row x then r1 x else 0) +
                  negPLogP (∑ x : X, if !row x then r0 x else 0) -
                  negPLogP (∑ x : X, ((if !row x then r1 x else 0) + (if !row x then r0 x else 0))) =
                  negPLogP m00 + negPLogP m01 - negPLogP (m00 + m01) := by
                rw [hsum_r0, hsum_r1, hsum_r01]; ring
              simp only [ite_true, Bool.false_eq_true, ite_false] at hconc2
              rw [← hR']
              linarith [hconc2]
    -- Combine Term 1 + Term 2 using `negPLogP (m10 + m11) ≤ negPLogP m10 + negPLogP m11`!
    have hm10_nn : 0 ≤ m10 := sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> simp [hu]
    have hm11_nn : 0 ≤ m11 := sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> simp [hu]
    have hsubadd := negPLogP_add_le hm10_nn hm11_nn
    have hlogK : log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) =
        log2 (Fintype.card X * Fintype.card Y : ℝ) :=
      (log2_mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)).symm
    have hres_eq : residualEntropy P a b =
        2 * (∑ x : X, ∑ y : Y, negPLogP (u x y)) -
          (∑ y : Y, negPLogP (colMass P a b y)) -
          (∑ x : X, negPLogP (rowMass P a b x)) := rfl
    rw [hres_eq]
    have hlogK_mul : del * log2 (Fintype.card X : ℝ) + del * log2 (Fintype.card Y : ℝ) =
        del * log2 (Fintype.card X * Fintype.card Y : ℝ) := by rw [← mul_add, hlogK]
    linarith)

/-- **Proposition 2 (Three-Round Exact-Zero Repair)**:
For any `q`-round alternating tree `π : AltTree X Y q turn` with total `J`-distortion `τ`,
there exists a `(q + 3)`-round alternating tree `π' : AltTree X Y (q + 3) turn` (with the same
starting terminal) satisfying:
1. `δ_j(π') = 0` for all `j ∈ J` (`hardX = true → δ₁(π') = 0`, `hardY = true → δ₂(π') = 0`),
2. `δ_i(π') ≤ δ_i(π)` for all `i ∈ {1, 2}`,
3. `r(π') - r(π) ≤ Ψ(τ)`. -/
theorem proposition2_three_round_exact_zero_repair [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hn₁ : ∀ x z, 0 ≤ d₁ x z) (hn₂ : ∀ y z, 0 ≤ d₂ y z)
    (hd₁ : ∀ x, d₁ x x = 0) (hd₂ : ∀ y, d₂ y y = 0)
    (hardX hardY : Bool) {pmin dminPos : ℝ} (hpmin : 0 < pmin) (hdmin : 0 < dminPos)
    (hPmin : ∀ x y, 0 < P.pmf (x, y) → pmin ≤ P.pmf (x, y))
    (hd₁min : ∀ x x', hardX = true → 0 < d₁ x x' → dminPos ≤ d₁ x x')
    (hd₂min : ∀ y y', hardY = true → 0 < d₂ y y' → dminPos ≤ d₂ y y')
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) :
    let τ := (if hardX then treeDist1 P d₁ π else 0) + (if hardY then treeDist2 P d₂ π else 0)
    ∃ π' : AltTree X Y (q + 3) turn,
      (hardX = true → treeDist1 P d₁ π' = 0) ∧
      (hardY = true → treeDist2 P d₂ π' = 0) ∧
      treeDist1 P d₁ π' ≤ treeDist1 P d₁ π ∧
      treeDist2 P d₂ π' ≤ treeDist2 P d₂ π ∧
      treeRate P π' - treeRate P π ≤
        psiRepair (Fintype.card X * Fintype.card Y : ℝ) pmin dminPos τ := by
  classical
  dsimp only
  set K : ℝ := (Fintype.card X * Fintype.card Y : ℝ)
  have hKpos : 0 < K := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hKge1 : 1 ≤ K := by
    change (1 : ℝ) ≤ (Fintype.card X * Fintype.card Y : ℝ)
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  let π' := repairAltTree P d₁ d₂ hardX hardY ProbDist.uniform ProbDist.uniform π
  refine ⟨π', ?_, ?_, ?_, ?_, ?_⟩
  · intro hX
    unfold treeDist1
    rw [(repairAltTree_distortions P d₁ d₂ hn₁ hn₂ hd₁ hd₂ hardX hardY _ _ π).2.2.1 hX, mul_zero]
  · intro hY
    unfold treeDist2
    rw [(repairAltTree_distortions P d₁ d₂ hn₁ hn₂ hd₁ hd₂ hardX hardY _ _ π).2.2.2 hY, mul_zero]
  · unfold treeDist1
    exact mul_le_mul_of_nonneg_left
      (repairAltTree_distortions P d₁ d₂ hn₁ hn₂ hd₁ hd₂ hardX hardY _ _ π).1 hKpos.le
  · unfold treeDist2
    exact mul_le_mul_of_nonneg_left
      (repairAltTree_distortions P d₁ d₂ hn₁ hn₂ hd₁ hd₂ hardX hardY _ _ π).2.1 hKpos.le
  · -- Rate bound `treeRate P π' - treeRate P π ≤ psiRepair K pmin dminPos τ`
    unfold psiRepair
    apply le_min
    · -- Trivial bound `r(π') - r(π) ≤ C_P ≤ log₂ K`
      have hr0 : 0 ≤ treeRate P π := treeRate_nonneg P π
      have hr' : treeRate P π' ≤ cutSetConstant P := by
        unfold treeRate
        have hres : 0 ≤ treeResidualEntropy P ProbDist.uniform ProbDist.uniform π' := by
          rw [treeResidualEntropy_eq_leafSum]
          exact sum_nonneg fun t _ => mul_nonneg (treeLeafWeight_nonneg _ _ _ t) (residualEntropy_nonneg _ _ _)
        nlinarith
      have hCP : cutSetConstant P ≤ log2 K := by
        have h1 := condEntropy_le_log2_card P
        have h2 := condEntropy_le_log2_card (P.map Prod.swap)
        have hlog := (log2_mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := X)))
          (Nat.cast_pos.mpr (Fintype.card_pos (α := Y)))).symm
        unfold cutSetConstant
        linarith
      linarith
    · -- Fine bound `r(π') - r(π) ≤ h₂(min(θ, 1/2)) + θ (log₂ 3 + log₂ K)`
      -- Express `treeResidualEntropy π - treeResidualEntropy π'` as leaf sum over `t : LeafType π`
      have hdrop_leaf : ∀ {q₀ : ℕ} {turn₀ : Bool} (a₀ : ProbDist X) (b₀ : ProbDist Y)
          (π₀ : AltTree X Y q₀ turn₀),
          treeResidualEntropy P a₀ b₀ π₀ -
            treeResidualEntropy P a₀ b₀ (repairAltTree P d₁ d₂ hardX hardY a₀ b₀ π₀) ≤
          ∑ t : LeafType π₀,
            let at' := treeLeafPostA a₀ b₀ π₀ t
            let bt' := treeLeafPostB a₀ b₀ π₀ t
            let u := likelihoodTable P at' bt'
            let bad (x : X) (y : Y) := 0 < u x y ∧
              0 < hardDistortion hardX hardY (d₁ x (treeDec1 π₀ t y)) (d₂ y (treeDec2 π₀ t x))
            let row := deletedRow at'.pmf bt'.pmf bad
            let col := deletedColumn at'.pmf bt'.pmf bad
            let m00 := ∑ x : X, ∑ y : Y, if !row x && !col y then u x y else 0
            let m10 := ∑ x : X, ∑ y : Y, if row x && !col y then u x y else 0
            let m01 := ∑ x : X, ∑ y : Y, if !row x && col y then u x y else 0
            let m11 := ∑ x : X, ∑ y : Y, if row x && col y then u x y else 0
            treeLeafWeight a₀ b₀ π₀ t *
              ((negPLogP m00 + negPLogP m10 + negPLogP m01 + negPLogP m11 - negPLogP (totalMass P at' bt')) +
                (m10 + m01 + m11) * log2 K) := by
        intro q₀ turn₀ a₀ b₀ π₀
        induction π₀ generalizing a₀ b₀ with
        | leaf turn₁ φ₁ φ₂ =>
          cases turn₁
          · simp only [LeafType, Fintype.sum_unique, treeLeafWeight, treeLeafPostA, treeLeafPostB,
              treeDec1, treeDec2, one_mul, repairAltTree, treeResidualEntropy]
            exact (leafRepair_residualDrop_le P a₀ b₀ _ _ φ₁ φ₂).2
          · simp only [LeafType, Fintype.sum_unique, treeLeafWeight, treeLeafPostA, treeLeafPostB,
              treeDec1, treeDec2, one_mul, repairAltTree, treeResidualEntropy]
            exact (leafRepair_residualDrop_le P a₀ b₀ _ _ φ₁ φ₂).1
        | nodeA m K_ker next ih =>
          simp only [repairAltTree, treeResidualEntropy, ← sum_sub_distrib, ← mul_sub]
          change _ ≤ ∑ p : Σ j, LeafType (next j), _
          rw [Fintype.sum_sigma]
          refine sum_le_sum fun j _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (ih j (splitPosterior a₀ K_ker j) b₀) (splitWeight_nonneg a₀ K_ker j)
          refine h1.trans (le_of_eq ?_)
          rw [mul_sum]
          exact sum_congr rfl fun t _ => by simp [treeLeafWeight, treeLeafPostA, treeLeafPostB, treeDec1, treeDec2, mul_assoc]
        | nodeB m K_ker next ih =>
          simp only [repairAltTree, treeResidualEntropy, ← sum_sub_distrib, ← mul_sub]
          change _ ≤ ∑ p : Σ j, LeafType (next j), _
          rw [Fintype.sum_sigma]
          refine sum_le_sum fun j _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (ih j a₀ (splitPosterior b₀ K_ker j)) (splitWeight_nonneg b₀ K_ker j)
          refine h1.trans (le_of_eq ?_)
          rw [mul_sum]
          exact sum_congr rfl fun t _ => by simp [treeLeafWeight, treeLeafPostA, treeLeafPostB, treeDec1, treeDec2, mul_assoc]
      -- Now instantiate at `a₀ = b₀ = uniform`, multiply by `K`, and apply `condEntropy_unnorm_concave` + `entropy_boolPair_le`!
      set a₀ : ProbDist X := ProbDist.uniform
      set b₀ : ProbDist Y := ProbDist.uniform
      let at_f (t : LeafType π) := treeLeafPostA a₀ b₀ π t
      let bt_f (t : LeafType π) := treeLeafPostB a₀ b₀ π t
      let u_f (t : LeafType π) := likelihoodTable P (at_f t) (bt_f t)
      let bad_f (t : LeafType π) (x : X) (y : Y) :=
        0 < u_f t x y ∧ 0 < hardDistortion hardX hardY (d₁ x (treeDec1 π t y)) (d₂ y (treeDec2 π t x))
      let row_f (t : LeafType π) := deletedRow (at_f t).pmf (bt_f t).pmf (bad_f t)
      let col_f (t : LeafType π) := deletedColumn (at_f t).pmf (bt_f t).pmf (bad_f t)
      let w_f (t : LeafType π) := K * treeLeafWeight a₀ b₀ π t
      let q_f (t : LeafType π) (b : Bool × Bool) : ℝ :=
        w_f t * (∑ x : X, ∑ y : Y, if row_f t x = b.1 ∧ col_f t y = b.2 then u_f t x y else 0)
      have hq_nn : ∀ t b, 0 ≤ q_f t b := fun t b =>
        mul_nonneg (mul_nonneg hKpos.le (treeLeafWeight_nonneg _ _ _ t))
          (sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> simp [u_f, likelihoodTable_nonneg])
      have hq_sum_b : ∀ t, ∑ b : Bool × Bool, q_f t b = w_f t * totalMass P (at_f t) (bt_f t) := fun t => by
        simp only [q_f, ← mul_sum]; congr 1
        rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
        unfold totalMass; simp_rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
          cases row_f t x <;> cases col_f t y <;> simp [u_f]
      have hq_total : ∑ t : LeafType π, ∑ b : Bool × Bool, q_f t b = 1 := by
        simp_rw [hq_sum_b, w_f, mul_assoc, ← mul_sum]
        have htot : ∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * totalMass P (at_f t) (bt_f t) =
            totalMass P a₀ b₀ := by
          unfold totalMass
          simp_rw [mul_sum]
          rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
          have ht : ∀ t, treeLeafWeight a₀ b₀ π t * likelihoodTable P (at_f t) (bt_f t) x y =
              likelihoodTable P a₀ b₀ x y * (treeKernel π x y).pmf t := fun t =>
            (likelihoodTable_mul_treeKernel P a₀ b₀ π t x y).symm
          simp_rw [ht, ← mul_sum, (treeKernel π x y).sum_one, mul_one]
        rw [htot, totalMass_uniform]
        change K * (1 / K) = 1
        field_simp [hKpos.ne']
      let Q_E : ProbDist (Bool × Bool) :=
        { pmf := fun b => ∑ t : LeafType π, q_f t b
          nonneg := fun b => sum_nonneg fun t _ => hq_nn t b
          sum_one := by rw [sum_comm]; exact hq_total }
      set e := 1 - Q_E.pmf (false, false)
      have he0 : 0 ≤ e := by
        have h1 : Q_E.pmf (false, false) ≤ 1 := by
          rw [← Q_E.sum_one]; exact single_le_sum (fun b _ => Q_E.nonneg b) (Finset.mem_univ (false, false))
        linarith
      have he1 : e ≤ 1 := by linarith [Q_E.nonneg (false, false)]
      have he_eq : e = ∑ t : LeafType π, w_f t *
          (∑ x : X, ∑ y : Y, if row_f t x || col_f t y then u_f t x y else 0) := by
        have h1 : Q_E.pmf (false, false) +
            ∑ t : LeafType π, w_f t * (∑ x : X, ∑ y : Y, if row_f t x || col_f t y then u_f t x y else 0) = 1 := by
          rw [← hq_total]
          change (∑ t, q_f t (false, false)) + _ = _
          rw [← sum_add_distrib]
          refine sum_congr rfl fun t _ => ?_
          rw [hq_sum_b t]
          simp only [q_f, ← mul_add]
          congr 1; unfold totalMass; simp_rw [← sum_add_distrib]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
            cases row_f t x <;> cases col_f t y <;> simp [u_f]
        linarith
      -- Bound `e ≤ θ`:
      have he_le_theta : e ≤ thetaRepair K pmin dminPos
          ((if hardX then treeDist1 P d₁ π else 0) + (if hardY then treeDist2 P d₂ π else 0)) := by
        unfold thetaRepair
        apply le_min he1
        set L_f : LeafType π → ℝ := fun t =>
          ∑ x : X, ∑ y : Y, u_f t x y *
            hardDistortion hardX hardY (d₁ x (treeDec1 π t y)) (d₂ y (treeDec2 π t x))
        have hL_nn : ∀ t, 0 ≤ L_f t := fun t =>
          sum_nonneg fun x _ => sum_nonneg fun y _ =>
            mul_nonneg (likelihoodTable_nonneg _ _ _ x y)
              (add_nonneg (by split <;> simp [hn₁]) (by split <;> simp [hn₂]))
        have hL_sum : K * ∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * L_f t =
            (if hardX then treeDist1 P d₁ π else 0) + (if hardY then treeDist2 P d₂ π else 0) := by
          unfold treeDist1 treeDist2
          rw [treeDist1Unnorm_eq_leafSum, treeDist2Unnorm_eq_leafSum]
          have h1 : ∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * L_f t =
              (if hardX then ∑ t : LeafType π, ∑ x : X, ∑ y : Y,
                  likelihoodTable P a₀ b₀ x y * (treeKernel π x y).pmf t * d₁ x (treeDec1 π t y) else 0) +
              (if hardY then ∑ t : LeafType π, ∑ x : X, ∑ y : Y,
                  likelihoodTable P a₀ b₀ x y * (treeKernel π x y).pmf t * d₂ y (treeDec2 π t x) else 0) := by
            simp only [L_f, hardDistortion, mul_add, sum_add_distrib]
            congr 1
            · cases hardX
              · simp
              · simp only [ite_true]; refine sum_congr rfl fun t _ => ?_
                rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
                rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
                have h := likelihoodTable_mul_treeKernel P a₀ b₀ π t x y
                dsimp only [u_f, at_f, bt_f]
                rw [← mul_assoc, ← h]
            · cases hardY
              · simp
              · simp only [ite_true]; refine sum_congr rfl fun t _ => ?_
                rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
                rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
                have h := likelihoodTable_mul_treeKernel P a₀ b₀ π t x y
                dsimp only [u_f, at_f, bt_f]
                rw [← mul_assoc, ← h]
          rw [h1, mul_add]
          cases hardX <;> cases hardY <;> simp [K, a₀, b₀]
        -- Apply `leaf_deleted_mass_le` at each leaf `t`, then Cauchy–Schwarz on `∑_t ω_t √(L_t)`!
        have hstep1 : e ≤ K * ∑ t : LeafType π, treeLeafWeight a₀ b₀ π t *
            Real.sqrt (K * L_f t / (pmin * dminPos)) := by
          rw [he_eq, mul_sum]
          refine sum_le_sum fun t _ => ?_
          simp only [w_f, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (leaf_deleted_mass_le P (at_f t) (bt_f t) d₁ d₂ (treeDec1 π t) (treeDec2 π t)
                hardX hardY hpmin hdmin hPmin hn₁ hn₂ hd₁min hd₂min)
              (treeLeafWeight_nonneg _ _ _ t))
            hKpos.le
        -- Jensen / Cauchy–Schwarz: `(∑_t ω_t √(a_t))² ≤ (∑_t ω_t) * (∑_t ω_t a_t) = ∑_t ω_t a_t`
        have hjensen : ∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * Real.sqrt (K * L_f t / (pmin * dminPos)) ≤
            Real.sqrt (∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * (K * L_f t / (pmin * dminPos))) := by
          have hnn : 0 ≤ ∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * Real.sqrt (K * L_f t / (pmin * dminPos)) :=
            sum_nonneg fun t _ => mul_nonneg (treeLeafWeight_nonneg _ _ _ t) (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq hnn]
          apply Real.sqrt_le_sqrt
          have hcs := sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (LeafType π)))
            (f := fun t => Real.sqrt (treeLeafWeight a₀ b₀ π t))
            (g := fun t => Real.sqrt (treeLeafWeight a₀ b₀ π t) * Real.sqrt (K * L_f t / (pmin * dminPos)))
          have hL' : ∑ t : LeafType π, Real.sqrt (treeLeafWeight a₀ b₀ π t) *
              (Real.sqrt (treeLeafWeight a₀ b₀ π t) * Real.sqrt (K * L_f t / (pmin * dminPos))) =
              ∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * Real.sqrt (K * L_f t / (pmin * dminPos)) :=
            sum_congr rfl fun t _ => by
              rw [← mul_assoc, Real.mul_self_sqrt (treeLeafWeight_nonneg _ _ _ t)]
          have hR1 : ∑ t : LeafType π, (Real.sqrt (treeLeafWeight a₀ b₀ π t)) ^ 2 = 1 := by
            simp_rw [Real.sq_sqrt (treeLeafWeight_nonneg _ _ _ _)]
            exact treeLeafWeight_sum_one a₀ b₀ π
          have hR2 : ∑ t : LeafType π,
              (Real.sqrt (treeLeafWeight a₀ b₀ π t) * Real.sqrt (K * L_f t / (pmin * dminPos))) ^ 2 =
              ∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * (K * L_f t / (pmin * dminPos)) :=
            sum_congr rfl fun t _ => by
              rw [mul_pow, Real.sq_sqrt (treeLeafWeight_nonneg _ _ _ t),
                  Real.sq_sqrt (div_nonneg (mul_nonneg hKpos.le (hL_nn t)) (mul_pos hpmin hdmin).le)]
          rw [hL', hR1, hR2, one_mul] at hcs
          exact hcs
        have hsum_eq : ∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * (K * L_f t / (pmin * dminPos)) =
            ((if hardX then treeDist1 P d₁ π else 0) + (if hardY then treeDist2 P d₂ π else 0)) /
              (pmin * dminPos) := by
          rw [← hL_sum, mul_sum, sum_div]
          refine sum_congr rfl fun t _ => by ring
        calc e ≤ K * Real.sqrt (∑ t : LeafType π, treeLeafWeight a₀ b₀ π t * (K * L_f t / (pmin * dminPos))) :=
              hstep1.trans (mul_le_mul_of_nonneg_left hjensen hKpos.le)
          _ = _ := by rw [hsum_eq]
      -- Now combine `hdrop_leaf` with `condEntropy_unnorm_concave` and `entropy_boolPair_le`!
      have hrate_eq : treeRate P π' - treeRate P π =
          K * (treeResidualEntropy P a₀ b₀ π - treeResidualEntropy P a₀ b₀ π') := by
        unfold treeRate; ring
      rw [hrate_eq]
      have h1 := mul_le_mul_of_nonneg_left (hdrop_leaf a₀ b₀ π) hKpos.le
      rw [mul_sum] at h1
      -- Apply `condEntropy_unnorm_concave` to `q_f`
      have hconc := condEntropy_unnorm_concave (ι := LeafType π) (α := Bool × Bool) q_f hq_nn
      have hscale_t : ∀ t : LeafType π,
          w_f t * ((negPLogP (∑ x, ∑ y, if !row_f t x && !col_f t y then u_f t x y else 0) +
                    negPLogP (∑ x, ∑ y, if row_f t x && !col_f t y then u_f t x y else 0) +
                    negPLogP (∑ x, ∑ y, if !row_f t x && col_f t y then u_f t x y else 0) +
                    negPLogP (∑ x, ∑ y, if row_f t x && col_f t y then u_f t x y else 0) -
                    negPLogP (totalMass P (at_f t) (bt_f t)))) =
          ∑ b : Bool × Bool, negPLogP (q_f t b) - negPLogP (∑ b : Bool × Bool, q_f t b) := by
        intro t
        rw [hq_sum_b t, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        have hwf : 0 ≤ w_f t := mul_nonneg hKpos.le (treeLeafWeight_nonneg _ _ _ t)
        have hmul : ∀ z : ℝ, 0 ≤ z → negPLogP (w_f t * z) = w_f t * negPLogP z + z * negPLogP (w_f t) := by
          intro z hz
          by_cases hw0 : w_f t = 0
          · rw [hw0]; simp [negPLogP_zero]
          · by_cases hz0 : z = 0
            · rw [hz0]; simp [negPLogP_zero]
            · have hwp : 0 < w_f t := lt_of_le_of_ne hwf (Ne.symm hw0)
              have hzp : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
              unfold negPLogP
              rw [if_neg (not_le.mpr (mul_pos hwp hzp)), if_neg (not_le.mpr hzp),
                  if_neg (not_le.mpr hwp), log2_mul_pos hwp hzp]
              ring
        have hq00 : q_f t (false, false) = w_f t * (∑ x, ∑ y, if !row_f t x && !col_f t y then u_f t x y else 0) := by
          simp only [q_f]; congr 1; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
            cases row_f t x <;> cases col_f t y <;> simp
        have hq10 : q_f t (true, false) = w_f t * (∑ x, ∑ y, if row_f t x && !col_f t y then u_f t x y else 0) := by
          simp only [q_f]; congr 1; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
            cases row_f t x <;> cases col_f t y <;> simp
        have hq01 : q_f t (false, true) = w_f t * (∑ x, ∑ y, if !row_f t x && col_f t y then u_f t x y else 0) := by
          simp only [q_f]; congr 1; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
            cases row_f t x <;> cases col_f t y <;> simp
        have hq11 : q_f t (true, true) = w_f t * (∑ x, ∑ y, if row_f t x && col_f t y then u_f t x y else 0) := by
          simp only [q_f]; congr 1; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
            cases row_f t x <;> cases col_f t y <;> simp
        rw [hq00, hq10, hq01, hq11]
        rw [hmul _ (sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> simp [u_f, likelihoodTable_nonneg]),
            hmul _ (sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> simp [u_f, likelihoodTable_nonneg]),
            hmul _ (sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> simp [u_f, likelihoodTable_nonneg]),
            hmul _ (sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> simp [u_f, likelihoodTable_nonneg]),
            hmul _ (totalMass_nonneg P (at_f t) (bt_f t))]
        have hZeq : (∑ x, ∑ y, if !row_f t x && !col_f t y then u_f t x y else 0) +
            (∑ x, ∑ y, if row_f t x && !col_f t y then u_f t x y else 0) +
            (∑ x, ∑ y, if !row_f t x && col_f t y then u_f t x y else 0) +
            (∑ x, ∑ y, if row_f t x && col_f t y then u_f t x y else 0) = totalMass P (at_f t) (bt_f t) := by
          unfold totalMass; simp_rw [← sum_add_distrib]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
            cases row_f t x <;> cases col_f t y <;> simp [u_f]
        have hZmul := congrArg (· * negPLogP (w_f t)) hZeq
        linarith [hZmul]
      have hH_QE : ∑ t : LeafType π, (∑ b : Bool × Bool, negPLogP (q_f t b) - negPLogP (∑ b : Bool × Bool, q_f t b)) ≤
          shannonEntropy Q_E := by
        have hneg1 : negPLogP 1 = 0 := by unfold negPLogP log2; simp
        rw [hq_total, hneg1, sub_zero] at hconc
        exact hconc
      have hQE_bound := entropy_boolPair_le Q_E
      have hdel_sum : ∑ t : LeafType π, w_f t *
          ((∑ x, ∑ y, if row_f t x && !col_f t y then u_f t x y else 0) +
           (∑ x, ∑ y, if !row_f t x && col_f t y then u_f t x y else 0) +
           (∑ x, ∑ y, if row_f t x && col_f t y then u_f t x y else 0)) = e := by
        rw [he_eq]
        refine sum_congr rfl fun t _ => ?_
        congr 1; simp_rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
          cases row_f t x <;> cases col_f t y <;> simp
      have hbin_e : binaryEntropy e ≤ binaryEntropy (min (thetaRepair K pmin dminPos
          ((if hardX then treeDist1 P d₁ π else 0) + (if hardY then treeDist2 P d₂ π else 0))) (1 / 2)) :=
        binaryEntropy_le_min_half he0 he1 he_le_theta
      have hlogK_nn : 0 ≤ log2 K := by
        unfold log2; exact div_nonneg (Real.log_nonneg hKge1) (Real.log_pos (by norm_num)).le
      have hlog3_nn : 0 ≤ log2 3 := by
        unfold log2; exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num)).le
      have hRHS_split : ∑ t : LeafType π, K * (treeLeafWeight a₀ b₀ π t *
          ((negPLogP (∑ x, ∑ y, if !row_f t x && !col_f t y then u_f t x y else 0) +
            negPLogP (∑ x, ∑ y, if row_f t x && !col_f t y then u_f t x y else 0) +
            negPLogP (∑ x, ∑ y, if !row_f t x && col_f t y then u_f t x y else 0) +
            negPLogP (∑ x, ∑ y, if row_f t x && col_f t y then u_f t x y else 0) -
            negPLogP (totalMass P (at_f t) (bt_f t))) +
            ((∑ x, ∑ y, if row_f t x && !col_f t y then u_f t x y else 0) +
             (∑ x, ∑ y, if !row_f t x && col_f t y then u_f t x y else 0) +
             (∑ x, ∑ y, if row_f t x && col_f t y then u_f t x y else 0)) * log2 K)) =
          (∑ t : LeafType π, (∑ b : Bool × Bool, negPLogP (q_f t b) - negPLogP (∑ b : Bool × Bool, q_f t b))) +
          e * log2 K := by
        rw [← hdel_sum, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        rw [← hscale_t t]
        dsimp only [w_f]
        ring
      rw [hRHS_split] at h1
      nlinarith

end ZeroRepairRate

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
