import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterExact
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.PhaseConverse

/-!
# Theorem 1 Completion: Coordinate Axes, Exact Region, Rational Ray, and Lower Semicomputability

Completes all remaining parts of Theorem 1 (`thm:multiletter`) in `main.tex`:
1. `shortF_s1_le_exists_single_letter` & `theorem1_axis1_achievable` / `theorem1_axis2_achievable`
2. `theorem1_achievability` & `theorem1_exact`: `partAsyncMacCapacityRegion W α = multiLetterRegion W α hα0 hα1`
3. `theorem1_rat_ray`: eq. (7) for rational `α = a / b ∈ (0, 1)`
4. `theorem1_lower_semicomputable`: monotone rational lower-approximating sequence converging to
   `partAsyncMacRayCapacity W (a / b) w₁ w₂`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private lemma mle2_probDist_ext {α : Type*} [Fintype α] {p q : ProbDist α}
    (h : ∀ x, p.pmf x = q.pmf x) : p = q := by
  cases p; cases q; congr 1; funext x; exact h x

private noncomputable def mle2_pointMass {α : Type*} [Fintype α] (a : α) : ProbDist α := by
  classical
  exact
    { pmf := fun x => if x = a then 1 else 0
      nonneg := fun x => by split_ifs <;> norm_num
      sum_one := by simp }

private lemma mle2_shortMinJ_S_le {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) (S : SubsetId)
    {e₁ e₂ : ℕ} (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) :
    shortMinJ_S W hd P₁ P₂ S ≤ shortJ_S W hd P₁ P₂ S e₁ e₂ he₁ he₂ := by
  let f : Fin (d_m + 1) × Fin (d_m + 1) → ℝ := fun e =>
    shortJ_S W hd P₁ P₂ S e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)
  change Finset.univ.inf' Finset.univ_nonempty f ≤ f (⟨e₁, Nat.lt_succ_of_le he₁⟩, ⟨e₂, Nat.lt_succ_of_le he₂⟩)
  exact Finset.inf'_le f (Finset.mem_univ _)

private lemma shannonEntropy_eq_neg_sum {α : Type*} [Fintype α] (p : ProbDist α) :
    shannonEntropy p = -∑ a : α, if p.pmf a = 0 then 0 else p.pmf a * log2 (p.pmf a) := by
  unfold shannonEntropy negPLogP
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : p.pmf a = 0
  · simp [h]
  · have hpos : 0 < p.pmf a := lt_of_le_of_ne (p.nonneg a) (Ne.symm h)
    rw [if_neg (not_le.mpr hpos), if_neg h]; ring

private lemma dmc_condEntropy_eq {A B : Type*} [Fintype A] [Fintype B]
    (V : DMC A B) (P : ProbDist A) :
    shannonEntropy (V.joint P) - shannonEntropy P =
    -∑ a : A, P.pmf a * ∑ b : B, if V.trans a b = 0 then 0 else V.trans a b * log2 (V.trans a b) := by
  classical
  rw [shannonEntropy_eq_neg_sum, shannonEntropy_eq_neg_sum]
  unfold DMC.joint; dsimp only
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a : A,
      (∑ b : B, if P.pmf a * V.trans a b = 0 then 0 else P.pmf a * V.trans a b * log2 (P.pmf a * V.trans a b)) -
      (if P.pmf a = 0 then 0 else P.pmf a * log2 (P.pmf a)) =
      P.pmf a * ∑ b : B, if V.trans a b = 0 then 0 else V.trans a b * log2 (V.trans a b) := fun a => by
    by_cases hP : P.pmf a = 0
    · simp [hP]
    · rw [if_neg hP, Finset.mul_sum]
      have h1 : ∀ b : B,
          (if P.pmf a * V.trans a b = 0 then 0 else P.pmf a * V.trans a b * log2 (P.pmf a * V.trans a b)) =
          P.pmf a * V.trans a b * log2 (P.pmf a) +
          P.pmf a * (if V.trans a b = 0 then 0 else V.trans a b * log2 (V.trans a b)) := fun b => by
        by_cases hV : V.trans a b = 0
        · rw [hV, mul_zero, if_pos rfl]; ring
        · rw [if_neg (mul_ne_zero hP hV), if_neg hV]; unfold log2; rw [Real.log_mul hP hV]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hsumV : ∑ b : B, P.pmf a * V.trans a b * log2 (P.pmf a) = P.pmf a * log2 (P.pmf a) := by
        have : ∑ b : B, P.pmf a * V.trans a b * log2 (P.pmf a) = (P.pmf a * log2 (P.pmf a)) * ∑ b : B, V.trans a b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, V.sum_one, mul_one]
      rw [hsumV]; ring
  have hsub : (∑ a : A, ∑ b : B, if P.pmf a * V.trans a b = 0 then 0 else P.pmf a * V.trans a b * log2 (P.pmf a * V.trans a b)) -
      (∑ a : A, if P.pmf a = 0 then 0 else P.pmf a * log2 (P.pmf a)) =
      ∑ a : A, P.pmf a * ∑ b : B, if V.trans a b = 0 then 0 else V.trans a b * log2 (V.trans a b) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => hterm a
  linarith

private def macPower {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (m : ℕ) : DMC ((Fin m → X₁) × (Fin m → X₂)) (Fin m → Y) where
  trans p z := (W.power m).trans (fun j => (p.1 j, p.2 j)) z
  nonneg p z := (W.power m).nonneg (fun j => (p.1 j, p.2 j)) z
  sum_one p := (W.power m).sum_one (fun j => (p.1 j, p.2 j))

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### 1. Coordinate-Axis Reduction `shortF_S .s1 ≤ max_{p₁, x₂} I(X₁; Y | X₂ = x₂)` -/

/-- `macF_S W .s1 p₁ p₂` is the `p₂`-weighted average of `mutualInfo ((sliceDMC1 W x₂).joint p₁)`. -/
lemma macF_S_s1_eq_avg_slice (W : MACChannel X₁ X₂ Y) (p₁ : ProbDist X₁) (p₂ : ProbDist X₂) :
    macF_S W .s1 p₁ p₂ = ∑ x₂ : X₂, p₂.pmf x₂ * mutualInfo ((sliceDMC1 W x₂).joint p₁) := by
  classical
  -- Expand both sides via `condMutualInfo` and `shannonEntropy`!
  unfold macF_S condMutualInfo mutualInfo
  let J := W.joint (p₁.prod p₂)
  -- Marginals of `J.map (fun t => (t.1.1, t.2, t.1.2))`
  have hm1 : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) = p₁.prod p₂ := by
    rw [map_comp_eq]; exact (probDist_map_fst J).trans (dmc_joint_fst W (p₁.prod p₂))
  have hm3 : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) = p₂ := by
    have : ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))).snd = p₂ := by
      rw [hm1, probDist_prod_snd]
    rw [← this, ← probDist_map_snd, map_comp_eq, map_comp_eq, map_comp_eq]; rfl
  have hH_J : shannonEntropy (J.map (fun t => (t.1.1, t.2, t.1.2))) =
      shannonEntropy p₂ + ∑ x₂ : X₂, p₂.pmf x₂ * shannonEntropy ((sliceDMC1 W x₂).joint p₁) := by
    let eJ : ((X₁ × X₂) × Y) ≃ (X₁ × Y × X₂) :=
      ⟨fun t => (t.1.1, t.2, t.1.2), fun t => ((t.1, t.2.2), t.2.1), fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
    change shannonEntropy (J.map eJ) = _
    rw [shannonEntropy_map_equiv eJ J]
    simp_rw [shannonEntropy_eq_neg_sum]
    rw [show -∑ t : (X₁ × X₂) × Y, (if J.pmf t = 0 then 0 else J.pmf t * log2 (J.pmf t)) =
        -∑ x₂ : X₂, ∑ x₁ : X₁, ∑ y : Y, (if J.pmf ((x₁, x₂), y) = 0 then 0 else J.pmf ((x₁, x₂), y) * log2 (J.pmf ((x₁, x₂), y))) by
      congr 1; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]]
    rw [show -∑ x₂ : X₂, ∑ x₁ : X₁, ∑ y : Y, (if J.pmf ((x₁, x₂), y) = 0 then 0 else J.pmf ((x₁, x₂), y) * log2 (J.pmf ((x₁, x₂), y))) =
        ∑ x₂ : X₂, -∑ x₁ : X₁, ∑ y : Y, (if J.pmf ((x₁, x₂), y) = 0 then 0 else J.pmf ((x₁, x₂), y) * log2 (J.pmf ((x₁, x₂), y))) by rw [Finset.sum_neg_distrib]]
    rw [show -(∑ x₂ : X₂, if p₂.pmf x₂ = 0 then 0 else p₂.pmf x₂ * log2 (p₂.pmf x₂)) +
        ∑ x₂ : X₂, p₂.pmf x₂ * (-∑ t : X₁ × Y, if ((sliceDMC1 W x₂).joint p₁).pmf t = 0 then 0 else ((sliceDMC1 W x₂).joint p₁).pmf t * log2 (((sliceDMC1 W x₂).joint p₁).pmf t)) =
        ∑ x₂ : X₂, (-(if p₂.pmf x₂ = 0 then 0 else p₂.pmf x₂ * log2 (p₂.pmf x₂)) +
          p₂.pmf x₂ * (-∑ t : X₁ × Y, if ((sliceDMC1 W x₂).joint p₁).pmf t = 0 then 0 else ((sliceDMC1 W x₂).joint p₁).pmf t * log2 (((sliceDMC1 W x₂).joint p₁).pmf t))) by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    by_cases hp0 : p₂.pmf x₂ = 0
    · simp [hp0, J, DMC.joint, ProbDist.prod]
    · rw [if_neg hp0, Fintype.sum_prod_type]
      have hterm : ∀ (x₁ : X₁) (y : Y),
          (if J.pmf ((x₁, x₂), y) = 0 then 0 else J.pmf ((x₁, x₂), y) * log2 (J.pmf ((x₁, x₂), y))) =
          p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).pmf (x₁, y) * log2 (p₂.pmf x₂) +
          p₂.pmf x₂ * (if ((sliceDMC1 W x₂).joint p₁).pmf (x₁, y) = 0 then 0
            else ((sliceDMC1 W x₂).joint p₁).pmf (x₁, y) * log2 (((sliceDMC1 W x₂).joint p₁).pmf (x₁, y))) := fun x₁ y => by
        have hdef : J.pmf ((x₁, x₂), y) = p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).pmf (x₁, y) := by
          unfold J sliceDMC1 DMC.joint ProbDist.prod; dsimp only; ring
        by_cases h1 : ((sliceDMC1 W x₂).joint p₁).pmf (x₁, y) = 0
        · rw [hdef, h1, mul_zero, if_pos rfl]; ring
        · have hne : J.pmf ((x₁, x₂), y) ≠ 0 := by rw [hdef]; exact mul_ne_zero hp0 h1
          rw [if_neg hne, if_neg h1, hdef]
          unfold log2; rw [Real.log_mul hp0 h1]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsum1 : ∑ x₁ : X₁, ∑ y : Y, p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).pmf (x₁, y) * log2 (p₂.pmf x₂) =
          p₂.pmf x₂ * log2 (p₂.pmf x₂) := by
        have : ∑ x₁ : X₁, ∑ y : Y, p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).pmf (x₁, y) * log2 (p₂.pmf x₂) =
            (p₂.pmf x₂ * log2 (p₂.pmf x₂)) * ∑ t : X₁ × Y, ((sliceDMC1 W x₂).joint p₁).pmf t := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [this, ((sliceDMC1 W x₂).joint p₁).sum_one, mul_one]
      rw [hsum1]; simp_rw [← Finset.mul_sum]; ring
  have hH_2 : shannonEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) =
      shannonEntropy p₂ + ∑ x₂ : X₂, p₂.pmf x₂ * shannonEntropy ((sliceDMC1 W x₂).joint p₁).snd := by
    have hpmf2 : ∀ y x₂, ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))).pmf (y, x₂) =
        p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y := fun y x₂ => by
      rw [map_comp_eq]; unfold ProbDist.map ProbDist.snd J sliceDMC1 DMC.joint ProbDist.prod; dsimp only
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x₂]
      · rw [Finset.sum_eq_single y]
        · simp [mul_comm, mul_assoc]
        · intro y' _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x₂' _ hx; exact Finset.sum_eq_zero fun y' _ => by simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [shannonEntropy_eq_neg_sum]
    rw [Fintype.sum_prod_type_right]
    simp_rw [hpmf2]
    rw [show -∑ x₂ : X₂, ∑ y : Y, (if p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y = 0 then 0 else p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y * log2 (p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y)) =
        ∑ x₂ : X₂, -∑ y : Y, (if p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y = 0 then 0 else p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y * log2 (p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y)) by rw [Finset.sum_neg_distrib]]
    rw [show -(∑ x₂ : X₂, if p₂.pmf x₂ = 0 then 0 else p₂.pmf x₂ * log2 (p₂.pmf x₂)) +
        ∑ x₂ : X₂, p₂.pmf x₂ * (-∑ y : Y, if ((sliceDMC1 W x₂).joint p₁).snd.pmf y = 0 then 0 else ((sliceDMC1 W x₂).joint p₁).snd.pmf y * log2 (((sliceDMC1 W x₂).joint p₁).snd.pmf y)) =
        ∑ x₂ : X₂, (-(if p₂.pmf x₂ = 0 then 0 else p₂.pmf x₂ * log2 (p₂.pmf x₂)) +
          p₂.pmf x₂ * (-∑ y : Y, if ((sliceDMC1 W x₂).joint p₁).snd.pmf y = 0 then 0 else ((sliceDMC1 W x₂).joint p₁).snd.pmf y * log2 (((sliceDMC1 W x₂).joint p₁).snd.pmf y))) by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    by_cases hp0 : p₂.pmf x₂ = 0
    · simp [hp0]
    · rw [if_neg hp0]
      have hterm : ∀ y : Y,
          (if p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y = 0 then 0
           else p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y * log2 (p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y)) =
          p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y * log2 (p₂.pmf x₂) +
          p₂.pmf x₂ * (if ((sliceDMC1 W x₂).joint p₁).snd.pmf y = 0 then 0
            else ((sliceDMC1 W x₂).joint p₁).snd.pmf y * log2 (((sliceDMC1 W x₂).joint p₁).snd.pmf y)) := fun y => by
        by_cases h1 : ((sliceDMC1 W x₂).joint p₁).snd.pmf y = 0
        · rw [h1, mul_zero, if_pos rfl]; ring
        · rw [if_neg (mul_ne_zero hp0 h1), if_neg h1]; unfold log2; rw [Real.log_mul hp0 h1]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsum1 : ∑ y : Y, p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y * log2 (p₂.pmf x₂) =
          p₂.pmf x₂ * log2 (p₂.pmf x₂) := by
        have : ∑ y : Y, p₂.pmf x₂ * ((sliceDMC1 W x₂).joint p₁).snd.pmf y * log2 (p₂.pmf x₂) =
            (p₂.pmf x₂ * log2 (p₂.pmf x₂)) * ∑ y : Y, ((sliceDMC1 W x₂).joint p₁).snd.pmf y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [this, ((sliceDMC1 W x₂).joint p₁).snd.sum_one, mul_one]
      rw [hsum1, ← Finset.mul_sum]; ring
  dsimp only
  rw [hm1, hm3, shannonEntropy_prod, hH_J, hH_2]
  have hfst : ∀ x₂ : X₂, ((sliceDMC1 W x₂).joint p₁).fst = p₁ := fun x₂ => dmc_joint_fst _ _
  simp_rw [hfst, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, p₂.sum_one, one_mul]
  ring

set_option maxHeartbeats 800000 in
private lemma shortBlockJoint_zero_drop (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd_m : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) :
    shortJ_S W hd_m P₁ P₂ .s1 0 0 (Nat.zero_le _) (Nat.zero_le _) =
      condMutualInfo (((macPower W m).joint (P₁.prod P₂)).map (fun t => (t.1.1, t.2, t.1.2))) := by
  classical
  let J0 := shortBlockJoint W hd_m P₁ P₂ 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have hJ0_prod : J0.map (fun t => ((t.1, t.2.1, fun j : Fin m => t.2.2 ⟨j.val, by omega⟩),
        fun j : Fin d_m => t.2.2 ⟨m + j.val, by omega⟩)) =
      (((macPower W m).joint (P₁.prod P₂)).map (fun t => (t.1.1, t.1.2, t.2))).prod
        ((macPower W d_m).joint ((P₁.map (fun u (j : Fin d_m) => u ⟨j.val, by omega⟩)).prod
          (P₂.map (fun u (j : Fin d_m) => u ⟨j.val, by omega⟩)))).snd := by
      -- Both sides have the exact same PMF because on `[0, m)` `shortShiftedSym 0` reads `u_curr`,
      -- while on `[m, m + d_m)` it reads `u_next`!
      unfold J0 shortBlockJoint
      rw [map_comp_eq]
      apply mle2_probDist_ext; rintro ⟨⟨u₁, u₂, z₁⟩, z₂⟩
      unfold shortBlockFullJoint ProbDist.map ProbDist.prod ProbDist.snd macPower DMC.joint tripleProd
      dsimp only [Function.comp]
      -- Combine `z₁` and `z₂` into `zFull : Fin (m + d_m) → Y`
      let zFull : Fin (m + d_m) → Y := fun j => if hj : j.val < m then z₁ ⟨j.val, hj⟩ else z₂ ⟨j.val - m, by omega⟩
      have hW_split : ∀ (u₁p u₁c u₁n : Fin m → X₁) (u₂p u₂c u₂n : Fin m → X₂),
          (W.power (m + d_m)).trans (fun j => (shortShiftedSym hd_m u₁p u₁c u₁n 0 (Nat.zero_le _) j,
                                               shortShiftedSym hd_m u₂p u₂c u₂n 0 (Nat.zero_le _) j)) zFull =
          (W.power m).trans (fun j => (u₁c j, u₂c j)) z₁ *
          (W.power d_m).trans (fun j => (u₁n ⟨j.val, by omega⟩, u₂n ⟨j.val, by omega⟩)) z₂ := fun u₁p u₁c u₁n u₂p u₂c u₂n => by
        simp only [DMC.power]
        let e : Fin (m + d_m) ≃ Fin m ⊕ Fin d_m := finSumFinEquiv.symm
        rw [Fintype.prod_equiv e _ (fun s => match s with
            | Sum.inl j => W.trans (u₁c j, u₂c j) (z₁ j)
            | Sum.inr j => W.trans (u₁n ⟨j.val, by omega⟩, u₂n ⟨j.val, by omega⟩) (z₂ j))]
        · rw [Fintype.prod_sum_type]
        · intro j
          rcases hj : e j with a | b
          · have hja : j = finSumFinEquiv (Sum.inl a) := by simpa [e] using congrArg finSumFinEquiv hj
            subst hja; simp [finSumFinEquiv, Fin.castAdd, shortShiftedSym, zFull, a.isLt]
          · have hjb : j = finSumFinEquiv (Sum.inr b) := by simpa [e] using congrArg finSumFinEquiv hj
            subst hjb; have hnot : ¬ m + b.val < m := by omega
            simp [finSumFinEquiv, Fin.natAdd, shortShiftedSym, zFull, hnot]
      -- Now evaluate LHS and RHS!
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      -- Collapse `t₁.2.1 = u₁`, `t₂.2.1 = u₂`, `z = zFull`
      have hlhs : ∑ a : Fin m → X₁, ∑ b : Fin m → X₁, ∑ c : Fin m → X₁,
          ∑ d : Fin m → X₂, ∑ e : Fin m → X₂, ∑ f : Fin m → X₂, ∑ z : Fin (m + d_m) → Y,
            (if ((b, e, fun j : Fin m => z ⟨j.val, by omega⟩), fun j : Fin d_m => z ⟨m + j.val, by omega⟩) = ((u₁, u₂, z₁), z₂) then
              (P₁.pmf a * (P₁.pmf b * P₁.pmf c)) * (P₂.pmf d * (P₂.pmf e * P₂.pmf f)) *
              (W.power (m + d_m)).trans (fun j => (shortShiftedSym hd_m a b c 0 (Nat.zero_le _) j,
                                                   shortShiftedSym hd_m d e f 0 (Nat.zero_le _) j)) z
             else 0) =
          (P₁.pmf u₁ * P₂.pmf u₂ * (W.power m).trans (fun j => (u₁ j, u₂ j)) z₁) *
          (∑ c : Fin m → X₁, ∑ f : Fin m → X₂, P₁.pmf c * P₂.pmf f *
            (W.power d_m).trans (fun j => (c ⟨j.val, by omega⟩, f ⟨j.val, by omega⟩)) z₂) := by
        have hz_iff : ∀ z : Fin (m + d_m) → Y,
            ((fun j : Fin m => z ⟨j.val, by omega⟩) = z₁ ∧ (fun j : Fin d_m => z ⟨m + j.val, by omega⟩) = z₂) ↔ z = zFull := fun z => by
          constructor
          · rintro ⟨h1, h2⟩; funext j; dsimp only [zFull]
            split_ifs with hj
            · exact congrFun h1 ⟨j.val, hj⟩
            · have := congrFun h2 ⟨j.val - m, by omega⟩
              have heq : (⟨m + (j.val - m), by omega⟩ : Fin (m + d_m)) = j := Fin.ext (by dsimp only; omega)
              rwa [heq] at this
          · rintro rfl; constructor <;> funext j <;> simp [zFull, j.isLt, show ¬ m + j.val < m by omega]
        -- Sum over `b = u₁`, `e = u₂`, `z = zFull`, then factor `a, d` (summing to 1) and `c, f`!
        have hstep : ∀ (a c : Fin m → X₁) (d f : Fin m → X₂),
            ∑ b : Fin m → X₁, ∑ e : Fin m → X₂, ∑ z : Fin (m + d_m) → Y,
              (if ((b, e, fun j : Fin m => z ⟨j.val, by omega⟩), fun j : Fin d_m => z ⟨m + j.val, by omega⟩) = ((u₁, u₂, z₁), z₂) then
                (P₁.pmf a * (P₁.pmf b * P₁.pmf c)) * (P₂.pmf d * (P₂.pmf e * P₂.pmf f)) *
                (W.power (m + d_m)).trans (fun j => (shortShiftedSym hd_m a b c 0 (Nat.zero_le _) j,
                                                     shortShiftedSym hd_m d e f 0 (Nat.zero_le _) j)) z
               else 0) =
            (P₁.pmf a * P₂.pmf d) * (P₁.pmf u₁ * P₂.pmf u₂ * (W.power m).trans (fun j => (u₁ j, u₂ j)) z₁) *
            (P₁.pmf c * P₂.pmf f * (W.power d_m).trans (fun j => (c ⟨j.val, by omega⟩, f ⟨j.val, by omega⟩)) z₂) := fun a c d f => by
          rw [Finset.sum_eq_single u₁]
          · rw [Finset.sum_eq_single u₂]
            · rw [Finset.sum_eq_single zFull]
              · have hcond : ((u₁, u₂, fun j : Fin m => zFull ⟨j.val, by omega⟩), fun j : Fin d_m => zFull ⟨m + j.val, by omega⟩) = ((u₁, u₂, z₁), z₂) := by
                  have := (hz_iff zFull).mpr rfl; simp [this.1, this.2]
                rw [if_pos hcond, hW_split]; ring
              · intro z _ hz; split_ifs with h
                · exfalso; apply hz; apply (hz_iff z).mp
                  rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h1 with ⟨_, h1b⟩
                  exact ⟨(Prod.mk.inj h1b).2, h2⟩
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro e _ he; exact Finset.sum_eq_zero fun z _ => by split_ifs with h <;> [exact absurd (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1 he; rfl]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun z _ => by
              split_ifs with h <;> [exact absurd (Prod.mk.inj (Prod.mk.inj h).1).1 hb; rfl]
          · intro h; exact absurd (Finset.mem_univ _) h
        -- Reorder sums to match `hstep`
        calc _ = ∑ a, ∑ c, ∑ d, ∑ f, ∑ b, ∑ e, ∑ z,
                (if ((b, e, fun j : Fin m => z ⟨j.val, by omega⟩), fun j : Fin d_m => z ⟨m + j.val, by omega⟩) = ((u₁, u₂, z₁), z₂) then
                  (P₁.pmf a * (P₁.pmf b * P₁.pmf c)) * (P₂.pmf d * (P₂.pmf e * P₂.pmf f)) *
                  (W.power (m + d_m)).trans (fun j => (shortShiftedSym hd_m a b c 0 (Nat.zero_le _) j,
                                                       shortShiftedSym hd_m d e f 0 (Nat.zero_le _) j)) z
                 else 0) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
              conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
          _ = ∑ a, ∑ c, ∑ d, ∑ f, (P₁.pmf a * P₂.pmf d) * (P₁.pmf u₁ * P₂.pmf u₂ * (W.power m).trans (fun j => (u₁ j, u₂ j)) z₁) *
                (P₁.pmf c * P₂.pmf f * (W.power d_m).trans (fun j => (c ⟨j.val, by omega⟩, f ⟨j.val, by omega⟩)) z₂) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => hstep a c d f
          _ = _ := by
              have hfactor : ∑ a : Fin m → X₁, ∑ c : Fin m → X₁, ∑ d : Fin m → X₂, ∑ f : Fin m → X₂,
                  (P₁.pmf a * P₂.pmf d) * (P₁.pmf u₁ * P₂.pmf u₂ * (W.power m).trans (fun j => (u₁ j, u₂ j)) z₁) *
                  (P₁.pmf c * P₂.pmf f * (W.power d_m).trans (fun j => (c ⟨j.val, by omega⟩, f ⟨j.val, by omega⟩)) z₂) =
                (∑ a : Fin m → X₁, P₁.pmf a) * (∑ d : Fin m → X₂, P₂.pmf d) * (P₁.pmf u₁ * P₂.pmf u₂ * (W.power m).trans (fun j => (u₁ j, u₂ j)) z₁) *
                (∑ c : Fin m → X₁, ∑ f : Fin m → X₂, P₁.pmf c * P₂.pmf f * (W.power d_m).trans (fun j => (c ⟨j.val, by omega⟩, f ⟨j.val, by omega⟩)) z₂) := by
                have hinner : ∀ (a : Fin m → X₁) (d : Fin m → X₂),
                    P₁.pmf a * P₂.pmf d * (P₁.pmf u₁ * P₂.pmf u₂ * (W.power m).trans (fun j => (u₁ j, u₂ j)) z₁) *
                    (∑ c : Fin m → X₁, ∑ f : Fin m → X₂, P₁.pmf c * P₂.pmf f * (W.power d_m).trans (fun j => (c ⟨j.val, by omega⟩, f ⟨j.val, by omega⟩)) z₂) =
                    ∑ c : Fin m → X₁, ∑ f : Fin m → X₂,
                      (P₁.pmf a * P₂.pmf d) * (P₁.pmf u₁ * P₂.pmf u₂ * (W.power m).trans (fun j => (u₁ j, u₂ j)) z₁) *
                      (P₁.pmf c * P₂.pmf f * (W.power d_m).trans (fun j => (c ⟨j.val, by omega⟩, f ⟨j.val, by omega⟩)) z₂) := fun a d => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.mul_sum]
                calc _ = ∑ a : Fin m → X₁, ∑ d : Fin m → X₂,
                        (P₁.pmf a * P₂.pmf d) * (P₁.pmf u₁ * P₂.pmf u₂ * (W.power m).trans (fun j => (u₁ j, u₂ j)) z₁) *
                        (∑ c : Fin m → X₁, ∑ f : Fin m → X₂, P₁.pmf c * P₂.pmf f * (W.power d_m).trans (fun j => (c ⟨j.val, by omega⟩, f ⟨j.val, by omega⟩)) z₂) := by
                      refine Finset.sum_congr rfl fun a _ => ?_
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => (hinner a d).symm
                  _ = _ := by
                      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun a _ => ?_
                      rw [← Finset.sum_mul, ← Finset.sum_mul]
                      have hpull : ∑ d : Fin m → X₂, P₁.pmf a * P₂.pmf d = P₁.pmf a * ∑ d : Fin m → X₂, P₂.pmf d :=
                        (Finset.mul_sum _ _ _).symm
                      rw [hpull]
              exact hfactor.trans (by rw [P₁.sum_one, P₂.sum_one, one_mul, one_mul])
      simp only [ProbDist.prod]
      rw [hlhs]
      congr 1
      · symm
        rw [Finset.sum_eq_single u₁]
        · rw [Finset.sum_eq_single u₂]
          · rw [Finset.sum_eq_single z₁]
            · simp
            · intro z' _ hz; simp [hz]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u₂' _ hu; exact Finset.sum_eq_zero fun z' _ => by simp [hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u₁' _ hu; exact Finset.sum_eq_zero fun u₂' _ => Finset.sum_eq_zero fun z' _ => by simp [hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hpush : ∑ v₁ : Fin d_m → X₁, ∑ v₂ : Fin d_m → X₂,
            ((∑ c : Fin m → X₁, if (fun j : Fin d_m => c ⟨j.val, by omega⟩) = v₁ then P₁.pmf c else 0) *
             (∑ f : Fin m → X₂, if (fun j : Fin d_m => f ⟨j.val, by omega⟩) = v₂ then P₂.pmf f else 0)) *
            (W.power d_m).trans (fun j => (v₁ j, v₂ j)) z₂ =
          ∑ c : Fin m → X₁, ∑ f : Fin m → X₂, P₁.pmf c * P₂.pmf f *
            (W.power d_m).trans (fun j => (c ⟨j.val, by omega⟩, f ⟨j.val, by omega⟩)) z₂ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext v₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp_rw [Finset.sum_mul]
          conv_lhs => arg 2; ext v₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_eq_single (fun j : Fin d_m => c ⟨j.val, by omega⟩)]
          · rw [Finset.sum_eq_single (fun j : Fin d_m => f ⟨j.val, by omega⟩)]
            · simp
            · intro v₂ _ hv; simp [Ne.symm hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v₁ _ hv; exact Finset.sum_eq_zero fun v₂ _ => by simp [Ne.symm hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        convert hpush.symm
    -- Now drop the independent suffix `z₂`, leaving `condMutualInfo` of `((W.power m).joint (P₁.prod P₂))`,
    -- which is `≤ ∑ j : Fin m, macF_S W .s1 (P₁.map (· j)) (P₂.map (· j))` by `dmc_power_condMutualInfo_le_sum`!
    -- Wait: let's prove `I(U₁; Z_0^{m-1} | U₂) ≤ ∑ j : Fin m, I(U₁_j; Z_j | U₂_j)` directly via `shannonEntropy_pi_le_sum` + `condEntropy`!
  let Jm := (macPower W m).joint (P₁.prod P₂)
  have hdrop : shortJ_S W hd_m P₁ P₂ .s1 0 0 (Nat.zero_le _) (Nat.zero_le _) =
      condMutualInfo (Jm.map (fun t => (t.1.1, t.2, t.1.2))) := by
    unfold shortJ_S condMutualInfo
    let Q2 := ((macPower W d_m).joint ((P₁.map (fun u (j : Fin d_m) => u ⟨j.val, by omega⟩)).prod
      (P₂.map (fun u (j : Fin d_m) => u ⟨j.val, by omega⟩)))).snd
    have hH_all : shannonEntropy (J0.map (fun t => (t.1, t.2.2, t.2.1))) =
        shannonEntropy (Jm.map (fun t => (t.1.1, t.2, t.1.2))) + shannonEntropy Q2 := by
      let e1 : ((Fin m → X₁) × (Fin (m + d_m) → Y) × (Fin m → X₂)) ≃
          (((Fin m → X₁) × (Fin m → X₂) × (Fin m → Y)) × (Fin d_m → Y)) :=
        { toFun := fun t => ((t.1, t.2.2, fun j => t.2.1 ⟨j.val, by omega⟩), fun j => t.2.1 ⟨m + j.val, by omega⟩)
          invFun := fun p => (p.1.1, fun j => if hj : j.val < m then p.1.2.2 ⟨j.val, hj⟩ else p.2 ⟨j.val - m, by omega⟩, p.1.2.1)
          left_inv := fun ⟨u₁, z, u₂⟩ => by
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            funext j; dsimp only; split_ifs with hj
            · rfl
            · congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨⟨u₁, u₂, z₁⟩, z₂⟩ => by
            apply Prod.ext
            · refine Prod.ext rfl (Prod.ext rfl ?_); funext j; simp [j.isLt]
            · funext j; simp [show ¬ m + j.val < m by omega] }
      rw [← shannonEntropy_map_equiv e1]
      have hmap_eq : (J0.map (fun t => (t.1, t.2.2, t.2.1))).map e1 =
          (Jm.map (fun t => (t.1.1, t.1.2, t.2))).prod Q2 := by
        rw [map_comp_eq]; exact hJ0_prod
      rw [hmap_eq, shannonEntropy_prod]
      congr 1
      exact shannonEntropy_map_equiv
        ⟨fun t => (t.1, t.2.2, t.2.1), fun t => (t.1, t.2.2, t.2.1), fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩ _ |>.symm.trans (by
          rw [map_comp_eq]; rfl)
    have hH_2 : shannonEntropy ((J0.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2))) =
        shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) + shannonEntropy Q2 := by
      let e2 : ((Fin (m + d_m) → Y) × (Fin m → X₂)) ≃ (((Fin m → Y) × (Fin m → X₂)) × (Fin d_m → Y)) :=
        { toFun := fun t => ((fun j => t.1 ⟨j.val, by omega⟩, t.2), fun j => t.1 ⟨m + j.val, by omega⟩)
          invFun := fun p => (fun j => if hj : j.val < m then p.1.1 ⟨j.val, hj⟩ else p.2 ⟨j.val - m, by omega⟩, p.1.2)
          left_inv := fun ⟨z, u₂⟩ => by
            refine Prod.ext ?_ rfl; funext j; dsimp only; split_ifs with hj
            · rfl
            · congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨⟨z₁, u₂⟩, z₂⟩ => by
            apply Prod.ext
            · refine Prod.ext ?_ rfl; funext j; simp [j.isLt]
            · funext j; simp [show ¬ m + j.val < m by omega] }
      rw [← shannonEntropy_map_equiv e2]
      have hmap_eq : ((J0.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2))).map e2 =
          ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))).prod Q2 := by
        have h1 := probDist_prod_map_prod (Jm.map (fun t => (t.1.1, t.1.2, t.2))) Q2
          (fun t : (Fin m → X₁) × (Fin m → X₂) × (Fin m → Y) => (t.2.2, t.2.1)) id
        have hid : Q2.map id = Q2 := mle2_probDist_ext fun x => by
          unfold ProbDist.map; dsimp only [id]; rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hJm2 : (Jm.map (fun t => (t.1.1, t.1.2, t.2))).map (fun t => (t.2.2, t.2.1)) =
            (Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2)) := by
          rw [map_comp_eq, map_comp_eq]; rfl
        rw [← hJ0_prod, map_comp_eq, hid, hJm2] at h1
        rw [map_comp_eq, map_comp_eq]
        exact h1
      rw [hmap_eq, shannonEntropy_prod]
    have hH_1 : (J0.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2)) =
        (Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) := by
      have h1 := probDist_prod_fst (Jm.map (fun t => (t.1.1, t.1.2, t.2))) Q2
      rw [← hJ0_prod, ← probDist_map_fst, map_comp_eq] at h1
      have h2 := congrArg (ProbDist.map (fun t : (Fin m → X₁) × (Fin m → X₂) × (Fin m → Y) => (t.1, t.2.1))) h1
      rw [map_comp_eq, map_comp_eq] at h2 ⊢
      exact h2
    have hH_3 : (J0.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2) =
        (Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) := by
      have := congrArg ProbDist.snd hH_1
      rw [← probDist_map_snd, ← probDist_map_snd, map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq] at this
      rw [map_comp_eq, map_comp_eq]
      exact this
    dsimp only
    rw [hH_all, hH_2, hH_1, hH_3]; ring
  exact hdrop

private lemma macPower_condEntropy_sum (W : MACChannel X₁ X₂ Y) {m : ℕ}
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) :
    let Jm := (macPower W m).joint (P₁.prod P₂)
    shannonEntropy (Jm.map (fun t => (t.1.1, t.2, t.1.2))) -
      shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))) =
    ∑ j : Fin m, (shannonEntropy (W.joint ((P₁.map (· j)).prod (P₂.map (· j)))) -
      shannonEntropy ((P₁.map (· j)).prod (P₂.map (· j)))) := by
  classical
  intro Jm
  have hH_cond_sum :
      shannonEntropy (Jm.map (fun t => (t.1.1, t.2, t.1.2))) -
        shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))) =
      ∑ j : Fin m, (shannonEntropy (W.joint ((P₁.map (· j)).prod (P₂.map (· j)))) -
        shannonEntropy ((P₁.map (· j)).prod (P₂.map (· j)))) := by
      -- For any memoryless DMC `W.power m` and ANY input distribution `P` on `Fin m → X₁ × X₂`,
      -- `H(X, Y) - H(X) = ∑ j, (H(X_j, Y_j) - H(X_j))` (since `W.power m` factors coordinatewise)!
      have heq1 : shannonEntropy (Jm.map (fun t => (t.1.1, t.2, t.1.2))) = shannonEntropy Jm := by
        let eJm : (((Fin m → X₁) × (Fin m → X₂)) × (Fin m → Y)) ≃ ((Fin m → X₁) × (Fin m → Y) × (Fin m → X₂)) :=
          ⟨fun t => (t.1.1, t.2, t.1.2), fun t => ((t.1, t.2.2), t.2.1), fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        change shannonEntropy (Jm.map eJm) = shannonEntropy Jm
        exact shannonEntropy_map_equiv eJm Jm
      have heq2 : (Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) = P₁.prod P₂ := by
        rw [map_comp_eq]; exact (probDist_map_fst Jm).trans (dmc_joint_fst _ _)
      rw [heq1, heq2]
      rw [dmc_condEntropy_eq (macPower W m) (P₁.prod P₂)]
      simp_rw [dmc_condEntropy_eq W]
      rw [Finset.sum_neg_distrib]
      congr 1
      -- Expand `∑ z, (∏ j, W(z_j | u₁_j, u₂_j)) * log2 (∏ j, W(z_j | u₁_j, u₂_j)) = ∑ j, ∑ y, W(y | u₁_j, u₂_j) * log2 W(y | u₁_j, u₂_j)`!
      have hpow_ent : ∀ u : (Fin m → X₁) × (Fin m → X₂),
          (∑ z : Fin m → Y, if (macPower W m).trans u z = 0 then 0
            else (macPower W m).trans u z * log2 ((macPower W m).trans u z)) =
          ∑ j : Fin m, ∑ y : Y, if W.trans (u.1 j, u.2 j) y = 0 then 0
            else W.trans (u.1 j, u.2 j) y * log2 (W.trans (u.1 j, u.2 j) y) := fun u => by
        -- For each `z`, if `∏ j, W(z_j | u_j) ≠ 0`, `log2 (∏ j, W) = ∑ j, log2 W(z_j | u_j)`!
        have hpt : ∀ z : Fin m → Y,
            (if (macPower W m).trans u z = 0 then 0
             else (macPower W m).trans u z * log2 ((macPower W m).trans u z)) =
            ∑ j : Fin m, (∏ k ∈ Finset.univ.erase j, W.trans (u.1 k, u.2 k) (z k)) *
              (if W.trans (u.1 j, u.2 j) (z j) = 0 then 0 else W.trans (u.1 j, u.2 j) (z j) * log2 (W.trans (u.1 j, u.2 j) (z j))) := fun z => by
          by_cases h0 : (macPower W m).trans u z = 0
          · rw [if_pos h0]
            simp only [macPower, DMC.power] at h0
            obtain ⟨j0, _, hj0⟩ := Finset.prod_eq_zero_iff.mp h0
            symm; refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : j = j0
            · subst hj; rw [if_pos hj0, mul_zero]
            · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j0⟩) hj0, zero_mul]
          · rw [if_neg h0]
            simp only [macPower, DMC.power] at h0 ⊢
            have hne_all : ∀ j : Fin m, W.trans (u.1 j, u.2 j) (z j) ≠ 0 := fun j hj =>
              h0 (Finset.prod_eq_zero (Finset.mem_univ j) hj)
            unfold log2; rw [Real.log_prod (fun j _ => hne_all j), Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [if_neg (hne_all j), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; ring
        simp_rw [hpt]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        -- Marginalize `z` onto coordinate `j`!
        let Compl := {k : Fin m // k ≠ j}
        let e : (Fin m → Y) ≃ Y × (Compl → Y) :=
          { toFun := fun z => (z j, fun c => z c.val)
            invFun := fun p k => if h : k = j then p.1 else p.2 ⟨k, h⟩
            left_inv := fun z => by funext k; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
            right_inv := fun ⟨y, r⟩ => by apply Prod.ext <;> [simp; (funext c; dsimp only; rw [dif_neg c.property])] }
        rw [Fintype.sum_equiv e _ (fun p =>
          (∏ c : Compl, W.trans (u.1 c.val, u.2 c.val) (p.2 c)) *
          (if W.trans (u.1 j, u.2 j) p.1 = 0 then 0 else W.trans (u.1 j, u.2 j) p.1 * log2 (W.trans (u.1 j, u.2 j) p.1)))
          (fun z => by
            congr 1; refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun c _ => ⟨c.val, Finset.mem_erase.mpr ⟨c.property, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ => rfl))]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only
        have hpull : (∑ y_1 : Compl → Y, (∏ c : Compl, W.trans (u.1 c.val, u.2 c.val) (y_1 c)) *
            (if W.trans (u.1 j, u.2 j) y = 0 then 0 else W.trans (u.1 j, u.2 j) y * log2 (W.trans (u.1 j, u.2 j) y))) =
            (∑ y_1 : Compl → Y, ∏ c : Compl, W.trans (u.1 c.val, u.2 c.val) (y_1 c)) *
            (if W.trans (u.1 j, u.2 j) y = 0 then 0 else W.trans (u.1 j, u.2 j) y * log2 (W.trans (u.1 j, u.2 j) y)) :=
          (Finset.sum_mul _ _ _).symm
        have hprod_sum : (∑ y_1 : Compl → Y, ∏ c : Compl, W.trans (u.1 c.val, u.2 c.val) (y_1 c)) =
            ∏ c : Compl, ∑ y' : Y, W.trans (u.1 c.val, u.2 c.val) y' :=
          (Fintype.prod_sum (fun (c : Compl) (y' : Y) => W.trans (u.1 c.val, u.2 c.val) y')).symm
        have h1 : (∏ c : Compl, ∑ y' : Y, W.trans (u.1 c.val, u.2 c.val) y') = 1 :=
          Finset.prod_eq_one fun _ _ => W.sum_one _
        rw [hpull, hprod_sum, h1, one_mul]
      simp_rw [hpow_ent, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]; simp_rw [ProbDist.prod, ProbDist.map]
      -- Collapse `u₁ j = x₁`, `u₂ j = x₂`!
      have hpush : ∑ x : X₁ × X₂,
          ((∑ u₁ : Fin m → X₁, if u₁ j = x.1 then P₁.pmf u₁ else 0) *
           (∑ u₂ : Fin m → X₂, if u₂ j = x.2 then P₂.pmf u₂ else 0)) *
          (∑ y : Y, if W.trans x y = 0 then 0 else W.trans x y * log2 (W.trans x y)) =
        ∑ u₁ : Fin m → X₁, ∑ u₂ : Fin m → X₂, (P₁.pmf u₁ * P₂.pmf u₂) *
          (∑ y : Y, if W.trans (u₁ j, u₂ j) y = 0 then 0 else W.trans (u₁ j, u₂ j) y * log2 (W.trans (u₁ j, u₂ j) y)) := by
        rw [Fintype.sum_prod_type]
        have hstep1 : ∀ (x₁ : X₁) (x₂ : X₂),
            ((∑ u₁ : Fin m → X₁, if u₁ j = x₁ then P₁.pmf u₁ else 0) *
             (∑ u₂ : Fin m → X₂, if u₂ j = x₂ then P₂.pmf u₂ else 0)) *
            (∑ y : Y, if W.trans (x₁, x₂) y = 0 then 0 else W.trans (x₁, x₂) y * log2 (W.trans (x₁, x₂) y)) =
            ∑ u₁ : Fin m → X₁, ∑ u₂ : Fin m → X₂,
              ((if u₁ j = x₁ then P₁.pmf u₁ else 0) * (if u₂ j = x₂ then P₂.pmf u₂ else 0)) *
              (∑ y : Y, if W.trans (x₁, x₂) y = 0 then 0 else W.trans (x₁, x₂) y * log2 (W.trans (x₁, x₂) y)) := fun x₁ x₂ => by
          generalize (∑ y : Y, if W.trans (x₁, x₂) y = 0 then 0 else W.trans (x₁, x₂) y * log2 (W.trans (x₁, x₂) y)) = C
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [hstep1]
        conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Finset.sum_eq_single (u₁ j)]
        · rw [Finset.sum_eq_single (u₂ j)]
          · simp
          · intro x₂ _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x₁ _ hx; exact Finset.sum_eq_zero fun x₂ _ => by simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [← Finset.mul_sum]
      exact hpush.symm
  exact hH_cond_sum

set_option maxHeartbeats 1600000 in
private lemma macPower_condEntropy_subadd (W : MACChannel X₁ X₂ Y) {m : ℕ}
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) :
    let Jm := (macPower W m).joint (P₁.prod P₂)
    shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) -
      shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2)) ≤
    ∑ j : Fin m, (shannonEntropy ((W.joint ((P₁.map (· j)).prod (P₂.map (· j)))).map (fun t => (t.2, t.1.2))) -
      shannonEntropy (P₂.map (· j))) := by
  classical
  intro Jm
  have hH_sub :
      shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) -
        shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2)) ≤
      ∑ j : Fin m, (shannonEntropy ((W.joint ((P₁.map (· j)).prod (P₂.map (· j)))).map (fun t => (t.2, t.1.2))) -
        shannonEntropy (P₂.map (· j))) := by
      -- `H(Z | U₂) ≤ ∑ j, H(Z_j | U₂) ≤ ∑ j, H(Z_j | U₂_j)` via `InfoTheory.Bridge.condEntropy_pi_le_sum` / `condEntropy_le_condEntropy_map`!
      -- Use `phase_converse` chain rule: `H(Z, U₂) - H(U₂) ≤ ∑ j, (H(Z_j, U₂) - H(U₂)) ≤ ∑ j, (H(Z_j, U₂_j) - H(U₂_j))`!
      have hsub1 : shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) -
          shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2)) ≤
        ∑ j : Fin m, (shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1 j, t.2.2))) -
          shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2))) := by
        -- Induction on `m` (for `B := Fin m → X₂`)!
        have hgen : ∀ {k : ℕ} (Q : ProbDist ((Fin k → Y) × (Fin m → X₂))),
            shannonEntropy Q - shannonEntropy Q.snd ≤
            ∑ j : Fin k, (shannonEntropy (Q.map (fun t => (t.1 j, t.2))) - shannonEntropy Q.snd) := by
          intro k; induction k with
          | zero =>
            intro Q
            simp only [Finset.univ_eq_empty, Finset.sum_empty]
            have hbi : shannonEntropy Q = shannonEntropy Q.snd := by
              rw [← probDist_map_snd]
              exact (shannonEntropy_map_equiv ⟨Prod.snd, fun b => (Fin.elim0, b),
                fun ⟨f, b⟩ => Prod.ext (funext fun i => i.elim0) rfl, fun _ => rfl⟩ Q).symm
            linarith
          | succ k ih =>
            intro Q
            let e : ((Fin (k + 1) → Y) × (Fin m → X₂)) ≃ (Y × ((Fin k → Y) × (Fin m → X₂))) :=
              { toFun := fun p => (p.1 0, (fun j => p.1 j.succ, p.2))
                invFun := fun q => (Fin.cons q.1 q.2.1, q.2.2)
                left_inv := fun ⟨f, b⟩ => Prod.ext (Fin.cons_self_tail f) rfl
                right_inv := fun ⟨y, g, b⟩ => Prod.ext rfl (Prod.ext (by funext j; simp) rfl) }
            let Q' := Q.map e
            -- `H(Q) - H(Q.snd) = (H(Q') - H(Q'.snd)) + (H(Q'.snd) - H(Q.snd))`
            -- `≤ (H(Y₀, B) - H(B)) + ∑ j : Fin k, (H(Y_{j+1}, B) - H(B))`!
            have hH_Q : shannonEntropy Q = shannonEntropy Q' := (shannonEntropy_map_equiv e Q).symm
            -- `H(Y₀ | Y_{>0}, B) ≤ H(Y₀ | B)` by `condMutualInfo_nonneg` on `(Y₀, Y_{>0}, B)`!
            have hdpi : shannonEntropy Q' - shannonEntropy Q'.snd ≤
                shannonEntropy (Q.map (fun t => (t.1 0, t.2))) - shannonEntropy Q.snd := by
              have hnn := InfoTheory.Bridge.condMutualInfo_nonneg (Q'.map (fun t => (t.1, t.2.1, t.2.2)))
              unfold condMutualInfo at hnn
              have hm1 : (Q'.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => (t.1, t.2.2)) = Q.map (fun t => (t.1 0, t.2)) := by
                rw [map_comp_eq, map_comp_eq]; rfl
              have hm2 : (Q'.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => (t.2.1, t.2.2)) = Q'.snd := by
                rw [map_comp_eq, ← probDist_map_snd]; rfl
              have hm3 : (Q'.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => t.2.2) = Q.snd := by
                rw [map_comp_eq, map_comp_eq, ← probDist_map_snd]; rfl
              have hm0 : shannonEntropy (Q'.map (fun t => (t.1, t.2.1, t.2.2))) = shannonEntropy Q' :=
                shannonEntropy_map_equiv ⟨fun t => (t.1, t.2.1, t.2.2), fun t => (t.1, t.2.1, t.2.2),
                  fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩ Q'
              rw [hm1, hm2, hm3, hm0] at hnn; linarith
            have hih := ih Q'.snd
            have hsnd_snd : Q'.snd.snd = Q.snd := by
              rw [← probDist_map_snd, ← probDist_map_snd, ← probDist_map_snd, map_comp_eq, map_comp_eq]; rfl
            have hmap_succ : ∀ j : Fin k, Q'.snd.map (fun t => (t.1 j, t.2)) = Q.map (fun t => (t.1 j.succ, t.2)) := fun j => by
              rw [← probDist_map_snd, map_comp_eq, map_comp_eq]; rfl
            rw [hsnd_snd] at hih; simp_rw [hmap_succ] at hih
            rw [Fin.sum_univ_succ]; linarith
        have h := hgen ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2)))
        have hsnd : ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))).snd =
            (Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) := by
          rw [← probDist_map_snd, map_comp_eq]; rfl
        rw [hsnd] at h
        refine le_trans h (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [map_comp_eq]; rfl
      refine le_trans hsub1 (Finset.sum_le_sum fun j _ => ?_)
      -- Conditioning reduces entropy: `H(Z_j | U₂) ≤ H(Z_j | U₂_j)` via `condMutualInfo_nonneg` on `(Z_j, U₂, U₂_j)`!
      let Qj := (Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1 j, t.2.2, t.2.2 j))
      have hnn := InfoTheory.Bridge.condMutualInfo_nonneg Qj
      unfold condMutualInfo at hnn
      have hm1 : Qj.map (fun t => (t.1, t.2.2)) =
          (W.joint ((P₁.map (· j)).prod (P₂.map (· j)))).map (fun t => (t.2, t.1.2)) := by
        -- Marginal of `Jm` on `(Z_j, U₂_j)` equals marginal of `W.joint (p₁_j × p₂_j)` on `(Y, X₂)`!
        rw [map_comp_eq, map_comp_eq]; apply mle2_probDist_ext; rintro ⟨y, x₂⟩
        unfold Jm ProbDist.map macPower DMC.joint ProbDist.prod; dsimp only
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        -- Marginalize `z` onto coordinate `j` using `mac_power_inj_marginal`!
        have hz_marg : ∀ (u₁ : Fin m → X₁) (u₂ : Fin m → X₂),
            (∑ z : Fin m → Y, if (z j, u₂ j) = (y, x₂) then
              (P₁.pmf u₁ * P₂.pmf u₂) * (W.power m).trans (fun i => (u₁ i, u₂ i)) z else 0) =
            (if u₂ j = x₂ then P₁.pmf u₁ * P₂.pmf u₂ * W.trans (u₁ j, u₂ j) y else 0) := fun u₁ u₂ => by
          by_cases hu₂ : u₂ j = x₂
          · rw [if_pos hu₂]
            have heq : ∑ z : Fin m → Y, (if (z j, u₂ j) = (y, x₂) then (P₁.pmf u₁ * P₂.pmf u₂) * (W.power m).trans (fun i => (u₁ i, u₂ i)) z else 0) =
                (P₁.pmf u₁ * P₂.pmf u₂) * ∑ z : Fin m → Y, (W.power m).trans (fun i => (u₁ i, u₂ i)) z * (if z j = y then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by simp [hu₂]
            rw [heq]
            have hm := mac_power_inj_marginal W (fun _ : Unit => j) (fun _ _ _ => rfl) (fun i => (u₁ i, u₂ i)) (fun f => if f () = y then (1 : ℝ) else 0)
            rw [hm]; simp only [Fintype.prod_unique]
            have hsum : (∑ y' : Unit → Y, W.trans (u₁ j, u₂ j) (y' default) * (if y' () = y then (1 : ℝ) else 0)) = W.trans (u₁ j, u₂ j) y := by
              refine (Fintype.sum_equiv (Equiv.funUnique Unit Y) _
                (fun y₀ => W.trans (u₁ j, u₂ j) y₀ * (if y₀ = y then (1 : ℝ) else 0)) (fun _ => rfl)).trans ?_
              rw [Finset.sum_eq_single y]
              · simp
              · intro y₀ _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum]
          · rw [if_neg hu₂]; exact Finset.sum_eq_zero fun z _ => by simp [hu₂]
        dsimp only [Function.comp]
        have hlhs_eq : (∑ a : Fin m → X₁, ∑ b : Fin m → X₂, ∑ c : Fin m → Y,
            if (c j, b j) = (y, x₂) then P₁.pmf a * P₂.pmf b * (W.power m).trans (fun i => (a i, b i)) c else 0) =
            ∑ u₁ : Fin m → X₁, ∑ u₂ : Fin m → X₂,
              if u₂ j = x₂ then P₁.pmf u₁ * P₂.pmf u₂ * W.trans (u₁ j, u₂ j) y else 0 :=
          Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => hz_marg u₁ u₂
        rw [hlhs_eq]
        -- Match with RHS `(W.joint ((P₁.map (· j)).prod (P₂.map (· j)))).map (fun t => (t.2, t.1.2))`!
        have hrhs : (∑ x₁ : X₁, ∑ x₂' : X₂, ∑ y' : Y,
              if (y', x₂') = (y, x₂) then
                ((P₁.map (fun u => u j)).pmf x₁ * (P₂.map (fun u => u j)).pmf x₂') * W.trans (x₁, x₂') y'
              else 0) =
            ∑ u₁ : Fin m → X₁, ∑ u₂ : Fin m → X₂,
              if u₂ j = x₂ then P₁.pmf u₁ * P₂.pmf u₂ * W.trans (u₁ j, u₂ j) y else 0 := by
          have h1 : ∀ x₁ : X₁, ∑ x₂' : X₂, ∑ y' : Y,
              (if (y', x₂') = (y, x₂) then ((P₁.map (fun u => u j)).pmf x₁ * (P₂.map (fun u => u j)).pmf x₂') * W.trans (x₁, x₂') y' else 0) =
              ((P₁.map (fun u => u j)).pmf x₁ * (P₂.map (fun u => u j)).pmf x₂) * W.trans (x₁, x₂) y := fun x₁ => by
            rw [Finset.sum_eq_single x₂]
            · rw [Finset.sum_eq_single y]
              · simp
              · intro y' _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x₂' _ hx; exact Finset.sum_eq_zero fun y' _ => by simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h1, ProbDist.map, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [Finset.sum_eq_single (u₁ j)]
          · by_cases hu2 : u₂ j = x₂
            · rw [if_pos hu2, if_pos hu2, hu2]; simp
            · rw [if_neg hu2, if_neg hu2]; simp
          · intro x₁ _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hrhs.symm
      have hm2 : Qj.map (fun t => (t.2.1, t.2.2)) = ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2)).map (fun u₂ => (u₂, u₂ j)) := by
        dsimp only [Qj]; rw [map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq]; rfl
      have hm3 : Qj.map (fun t => t.2.2) = P₂.map (fun u => u j) := by
        dsimp only [Qj]; rw [map_comp_eq, map_comp_eq]
        have h1 : Jm.map (fun t => t.1.2) = P₂ := by
          have := congrArg ProbDist.snd (dmc_joint_fst (macPower W m) (P₁.prod P₂))
          rw [← probDist_map_fst, ← probDist_map_snd, map_comp_eq, probDist_prod_snd] at this
          exact this
        rw [← h1, map_comp_eq]; rfl
      have hm0 : shannonEntropy Qj = shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1 j, t.2.2))) := by
        have : Qj = ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1 j, t.2.2))).map (fun p => (p.1, p.2, p.2 j)) := by
          dsimp only [Qj]; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
        rw [this]
        exact shannonEntropy_map_injective _ (fun a b h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (Prod.mk.inj h2).1)
      have hm2_ent : shannonEntropy (Qj.map (fun t => (t.2.1, t.2.2))) =
          shannonEntropy ((Jm.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2)) := by
        rw [hm2]
        exact shannonEntropy_map_injective _ (fun a b h => (Prod.mk.inj h).1)
      dsimp only at hnn; rw [hm1, hm2_ent, hm3, hm0] at hnn; linarith
  exact hH_sub

private lemma shortJ0_s1_le_sum_macF (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd_m : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) :
    shortJ_S W hd_m P₁ P₂ .s1 0 0 (Nat.zero_le _) (Nat.zero_le _) ≤
      ∑ j : Fin m, macF_S W .s1 (P₁.map (fun u => u j)) (P₂.map (fun u => u j)) := by
  rw [shortBlockJoint_zero_drop W hd_m P₁ P₂]
  have hH_cond_sum := macPower_condEntropy_sum W P₁ P₂
  have hH_sub := macPower_condEntropy_subadd W P₁ P₂
  dsimp only at hH_cond_sum hH_sub
  have hsum_eq : ∑ j : Fin m, macF_S W .s1 (P₁.map (· j)) (P₂.map (· j)) =
      (∑ j : Fin m, (shannonEntropy ((W.joint ((P₁.map (· j)).prod (P₂.map (· j)))).map (fun t => (t.2, t.1.2))) -
        shannonEntropy (P₂.map (· j)))) -
      (∑ j : Fin m, (shannonEntropy (W.joint ((P₁.map (· j)).prod (P₂.map (· j)))) -
        shannonEntropy ((P₁.map (· j)).prod (P₂.map (· j))))) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    unfold macF_S condMutualInfo
    let Jj := W.joint ((P₁.map (· j)).prod (P₂.map (· j)))
    have hm1 : (Jj.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) = (P₁.map (· j)).prod (P₂.map (· j)) := by
      rw [map_comp_eq]; exact (probDist_map_fst Jj).trans (dmc_joint_fst _ _)
    have hm2 : (Jj.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2)) = Jj.map (fun t => (t.2, t.1.2)) := by
      rw [map_comp_eq]; rfl
    have hm3 : (Jj.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) = P₂.map (· j) := by
      have := congrArg ProbDist.snd hm1
      rwa [← probDist_map_snd, map_comp_eq, probDist_prod_snd] at this
    have hm0 : shannonEntropy (Jj.map (fun t => (t.1.1, t.2, t.1.2))) = shannonEntropy Jj := by
      let eJj : ((X₁ × X₂) × Y) ≃ (X₁ × Y × X₂) :=
        ⟨fun t => (t.1.1, t.2, t.1.2), fun t => ((t.1, t.2.2), t.2.1), fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
      change shannonEntropy (Jj.map eJj) = shannonEntropy Jj
      exact shannonEntropy_map_equiv eJj Jj
    dsimp only
    rw [hm1, hm2, hm3, hm0]; ring
  rw [hsum_eq]; unfold condMutualInfo
  have hring : ∀ a b c d : ℝ, a + b - d - c = (b - c) - (d - a) := fun a b c d => by ring
  rw [hring]
  exact sub_le_sub hH_sub (le_of_eq hH_cond_sum.symm)

private lemma mul_shortF_S_s1_le_shortMinJ_S (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (hd_m : Nat.floor (α * (m : ℝ)) < m) :
    (m : ℝ) * shortF_S W α hα0 hα1 m hm P₁ P₂ .s1 ≤ shortMinJ_S W hd_m P₁ P₂ .s1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_nn : 0 ≤ α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ) :=
    sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hmin_nn : 0 ≤ shortMinJ_S W hd_m P₁ P₂ .s1 := by
    unfold shortMinJ_S
    refine Finset.le_inf' _ _ fun e _ => ?_
    unfold shortJ_S; exact InfoTheory.Bridge.condMutualInfo_nonneg _
  unfold shortF_S; dsimp only
  rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
  calc (1 - (α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ))) * shortMinJ_S W hd_m P₁ P₂ .s1
      ≤ 1 * shortMinJ_S W hd_m P₁ P₂ .s1 := mul_le_mul_of_nonneg_right (by linarith) hmin_nn
    _ = shortMinJ_S W hd_m P₁ P₂ .s1 := one_mul _

private lemma exists_ge_of_fin_sum_ge {m : ℕ} (hm : 1 ≤ m) {c : ℝ} {f : Fin m → ℝ}
    (h : (m : ℝ) * c ≤ ∑ j : Fin m, f j) : ∃ j : Fin m, c ≤ f j := by
  by_contra hall; push Not at hall
  have hlt : ∑ j : Fin m, f j < (m : ℝ) * c := by
    calc ∑ j : Fin m, f j < ∑ _j : Fin m, c :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j _ => hall j)
      _ = (m : ℝ) * c := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact absurd (lt_of_lt_of_le hlt h) (lt_irrefl _)

private lemma exists_ge_of_probDist_avg_ge {A : Type*} [Fintype A] (p : ProbDist A) {c : ℝ} {f : A → ℝ}
    (h : c ≤ ∑ a : A, p.pmf a * f a) : ∃ a : A, c ≤ f a := by
  by_contra hall; push Not at hall
  have hex_pos : ∃ a : A, 0 < p.pmf a := by
    by_contra h0; push Not at h0
    have : ∑ a : A, p.pmf a = 0 := Finset.sum_eq_zero fun a _ => le_antisymm (h0 a) (p.nonneg a)
    linarith [p.sum_one]
  obtain ⟨a₀, ha₀⟩ := hex_pos
  have hlt : ∑ a : A, p.pmf a * f a < c := by
    calc ∑ a : A, p.pmf a * f a < ∑ a : A, p.pmf a * c :=
          Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hall a).le (p.nonneg a))
            ⟨a₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall a₀) ha₀⟩
      _ = c := by rw [← Finset.sum_mul, p.sum_one, one_mul]
  exact absurd (lt_of_le_of_lt h hlt) (lt_irrefl _)

private lemma shortF_s1_from_j (W : MACChannel X₁ X₂ Y) {c : ℝ}
    (p₁ : ProbDist X₁) (p₂ : ProbDist X₂) (h : c ≤ macF_S W .s1 p₁ p₂) :
    ∃ (p₁' : ProbDist X₁) (x₂star : X₂), c ≤ mutualInfo ((sliceDMC1 W x₂star).joint p₁') := by
  rw [macF_S_s1_eq_avg_slice] at h
  obtain ⟨x₂star, hx2star⟩ := exists_ge_of_probDist_avg_ge p₂ (f := fun x₂ => mutualInfo ((sliceDMC1 W x₂).joint p₁)) h
  exact ⟨p₁, x₂star, hx2star⟩

private lemma shortJ0_s1_exists_j (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) :
    ∃ j : Fin m, shortF_S W α hα0 hα1 m hm P₁ P₂ .s1 ≤
      macF_S W .s1 (P₁.map (fun u => u j)) (P₂.map (fun u => u j)) := by
  have hd_m : Nat.floor (α * (m : ℝ)) < m :=
    (Nat.floor_lt (by positivity)).mpr (mul_lt_of_lt_one_left (Nat.cast_pos.mpr (by omega)) hα1)
  have hA := mul_shortF_S_s1_le_shortMinJ_S W hα0 hα1 hm P₁ P₂ hd_m
  have hB := mle2_shortMinJ_S_le W hd_m P₁ P₂ .s1 (Nat.zero_le _) (Nat.zero_le _)
  have hC := shortJ0_s1_le_sum_macF W hd_m P₁ P₂
  exact exists_ge_of_fin_sum_ge hm (le_trans hA (le_trans hB hC))

/-- Coordinate-axis achievability for `(R₁, 0)` with `0 < R₁ < shortF_S .s1`. -/
theorem theorem1_axis1_achievable (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    {R₁ : ℝ} (hR₁_pos : 0 < R₁) (hF1 : R₁ < shortF_S W α hα0 hα1 m hm P₁ P₂ .s1) :
    IsPartAsyncMacAchievable W α R₁ 0 := by
  obtain ⟨j, hj⟩ := shortJ0_s1_exists_j W hα0 hα1 hm P₁ P₂
  obtain ⟨p₁, x₂star, hle⟩ := shortF_s1_from_j W _ _ hj
  exact axis1_achievable_of_single_letter hmc W hα0 hα1 p₁ x₂star hR₁_pos (lt_of_lt_of_le hF1 hle)

set_option maxHeartbeats 600000 in
/-- Symmetric coordinate-axis achievability for `(0, R₂)` with `0 < R₂ < shortF_S .s2`. -/
theorem theorem1_axis2_achievable (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    {R₂ : ℝ} (hR₂_pos : 0 < R₂) (hF2 : R₂ < shortF_S W α hα0 hα1 m hm P₁ P₂ .s2) :
    IsPartAsyncMacAchievable W α 0 R₂ := by
  -- Swap senders 1 and 2 and apply `theorem1_axis1_achievable`!
  let Wswap : MACChannel X₂ X₁ Y :=
    { trans := fun p y => W.trans (p.2, p.1) y
      nonneg := fun p y => W.nonneg (p.2, p.1) y
      sum_one := fun p => W.sum_one (p.2, p.1) }
  have hF_swap : shortF_S Wswap α hα0 hα1 m hm P₂ P₁ .s1 = shortF_S W α hα0 hα1 m hm P₁ P₂ .s2 := by
    unfold shortF_S; dsimp only; congr 1
    -- Bijection `(e₁, e₂) ↦ (e₂, e₁)` on `Fin (d_m + 1) × Fin (d_m + 1)`
    let d_m := Nat.floor (α * (m : ℝ))
    have hd : d_m < m := (Nat.floor_lt (by positivity)).mpr (by nlinarith [show (0 : ℝ) < (m : ℝ) by exact_mod_cast (show 0 < m by omega)])
    have hJ : ∀ e₁ e₂ (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m),
        shortJ_S Wswap hd P₂ P₁ .s1 e₂ e₁ he₂ he₁ = shortJ_S W hd P₁ P₂ .s2 e₁ e₂ he₁ he₂ := fun e₁ e₂ he₁ he₂ => by
      unfold shortJ_S
      have hmap : (shortBlockJoint Wswap hd P₂ P₁ e₂ e₁ he₂ he₁).map (fun t => (t.1, t.2.2, t.2.1)) =
          (shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).map (fun t => (t.2.1, t.2.2, t.1)) := by
        unfold shortBlockJoint
        rw [map_comp_eq, map_comp_eq]
        apply mle2_probDist_ext; rintro ⟨u₂, z, u₁⟩
        unfold shortBlockFullJoint ProbDist.map; dsimp only
        let e : (((Fin m → X₂) × (Fin m → X₂) × (Fin m → X₂)) × ((Fin m → X₁) × (Fin m → X₁) × (Fin m → X₁)) × (Fin (m + d_m) → Y)) ≃
            (((Fin m → X₁) × (Fin m → X₁) × (Fin m → X₁)) × ((Fin m → X₂) × (Fin m → X₂) × (Fin m → X₂)) × (Fin (m + d_m) → Y)) :=
          { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2)
            left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
        exact Fintype.sum_equiv e _ _ (fun t => by
          dsimp only [e, Equiv.coe_fn_mk, Wswap, DMC.power, Function.comp]
          rw [mul_comm ((tripleProd P₂).pmf t.1)])
      dsimp only; rw [hmap]
    change shortMinJ_S Wswap hd P₂ P₁ .s1 = shortMinJ_S W hd P₁ P₂ .s2
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun e _ => ?_
      exact le_trans (mle2_shortMinJ_S_le Wswap hd P₂ P₁ .s1 (Nat.lt_succ_iff.mp e.2.isLt) (Nat.lt_succ_iff.mp e.1.isLt))
        (le_of_eq (hJ e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)))
    · refine Finset.le_inf' _ _ fun e _ => ?_
      exact le_trans (mle2_shortMinJ_S_le W hd P₁ P₂ .s2 (Nat.lt_succ_iff.mp e.2.isLt) (Nat.lt_succ_iff.mp e.1.isLt))
        (le_of_eq (hJ e.2.val e.1.val (Nat.lt_succ_iff.mp e.2.isLt) (Nat.lt_succ_iff.mp e.1.isLt)).symm)
  have hach := theorem1_axis1_achievable hmc Wswap hα0 hα1 hm P₂ P₁ hR₂_pos (hF_swap.symm ▸ hF2)
  refine ⟨le_rfl, hR₂_pos.le, fun ε hε => ?_⟩
  obtain ⟨N, hN1, hN⟩ := hach.2.2 ε hε
  refine ⟨N, hN1, fun n hn => ?_⟩
  obtain ⟨enc₂, enc₁, dec, herr⟩ := hN n hn
  refine ⟨enc₁, enc₂, fun y => (dec y).swap, fun d₁ d₂ hd₁ hd₂ => ?_⟩
  have hswap_err : asyncMacBlockError W (by omega : min ⌊α * (n : ℝ)⌋₊ (n - 1) < n) enc₁ enc₂ (fun y => (dec y).swap) d₁ d₂ hd₁ hd₂ =
      asyncMacBlockError Wswap (by omega : min ⌊α * (n : ℝ)⌋₊ (n - 1) < n) enc₂ enc₁ dec d₂ d₁ hd₂ hd₁ := by
    unfold asyncMacBlockError
    by_cases h0 : max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ = 0 ∨ max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊ = 0
    · have h0' : max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊ = 0 ∨ max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ = 0 := h0.symm
      rw [if_pos h0, if_pos h0']
    · have h0' : ¬ (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊ = 0 ∨ max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ = 0) :=
        fun h => h0 h.symm
      rw [if_neg h0, if_neg h0']
      have hmul : max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ * max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊ =
          max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊ * max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ := mul_comm _ _
      rw [hmul]; congr 1
      -- Swap the 3 outer sums (`m₁p, m₁c, m₁n`) with the 3 inner sums (`m₂p, m₂c, m₂n`)!
      have h6 : ∀ {A B : Type} [Fintype A] [Fintype B] (f : A → A → A → B → B → B → ℝ),
          ∑ a₁ : A, ∑ a₂ : A, ∑ a₃ : A, ∑ b₁ : B, ∑ b₂ : B, ∑ b₃ : B, f a₁ a₂ a₃ b₁ b₂ b₃ =
          ∑ b₁ : B, ∑ b₂ : B, ∑ b₃ : B, ∑ a₁ : A, ∑ a₂ : A, ∑ a₃ : A, f a₁ a₂ a₃ b₁ b₂ b₃ := by
        intro A B _ _ f
        have h13 : ∀ (g : A → A → A → B → ℝ),
            ∑ a₁, ∑ a₂, ∑ a₃, ∑ b, g a₁ a₂ a₃ b = ∑ b, ∑ a₁, ∑ a₂, ∑ a₃, g a₁ a₂ a₃ b := fun g => by
          conv_lhs => arg 2; ext a₁; arg 2; ext a₂; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [h13 (fun a₁ a₂ a₃ b₁ => ∑ b₂, ∑ b₃, f a₁ a₂ a₃ b₁ b₂ b₃)]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [h13 (fun a₁ a₂ a₃ b₂ => ∑ b₃, f a₁ a₂ a₃ b₁ b₂ b₃)]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [h13 (fun a₁ a₂ a₃ b₃ => f a₁ a₂ a₃ b₁ b₂ b₃)]
      rw [h6 (fun m₁p m₁c m₁n m₂p m₂c m₂n => ∑ y : Fin (n + min ⌊α * (n : ℝ)⌋₊ (n - 1)) → Y,
        if (dec y).swap ≠ (m₁c, m₂c) then
          (W.power (n + min ⌊α * (n : ℝ)⌋₊ (n - 1))).trans
            (fun i => (shiftedSym (by omega) enc₁ m₁p m₁c m₁n d₁ hd₁ i, shiftedSym (by omega) enc₂ m₂p m₂c m₂n d₂ hd₂ i)) y
        else 0)]
      refine Finset.sum_congr rfl fun m₂p _ => Finset.sum_congr rfl fun m₂c _ => Finset.sum_congr rfl fun m₂n _ =>
        Finset.sum_congr rfl fun m₁p _ => Finset.sum_congr rfl fun m₁c _ => Finset.sum_congr rfl fun m₁n _ =>
        Finset.sum_congr rfl fun y _ => ?_
      have hiff : (dec y).swap ≠ (m₁c, m₂c) ↔ dec y ≠ (m₂c, m₁c) := by
        rcases dec y with ⟨a, b⟩; simp [Prod.swap, ne_comm, and_comm]
      simp only [hiff, Wswap, DMC.power]
  rw [hswap_err]; exact herr d₂ d₁ hd₂ hd₁

/-- **Theorem 1 Achievability:** `multiLetterRegion W α hα0 hα1 ⊆ partAsyncMacCapacityRegion W α`. -/
theorem theorem1_achievability (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    multiLetterRegion W α hα0 hα1 ⊆ partAsyncMacCapacityRegion W α := by
  unfold multiLetterRegion partAsyncMacCapacityRegion
  refine closure_minimal ?_ isClosed_closure
  rintro ⟨R₁, R₂⟩ hmem
  rcases hmem with ⟨hR1, hR2, m, hm, P₁, P₂, hFS⟩
  have hF1 : R₁ ≤ shortF_S W α hα0 hα1 m hm P₁ P₂ .s1 := by simpa [rateSum] using hFS .s1
  have hF2 : R₂ ≤ shortF_S W α hα0 hα1 m hm P₁ P₂ .s2 := by simpa [rateSum] using hFS .s2
  have hF12 : R₁ + R₂ ≤ shortF_S W α hα0 hα1 m hm P₁ P₂ .s12 := by simpa [rateSum] using hFS .s12
  rw [Metric.mem_closure_iff]
  intro δ hδ
  -- Shrink `(R₁, R₂)` by a factor `t ∈ (0, 1)` close to `1` so every positive coordinate is strictly below `F_S`!
  let t : ℝ := max (1 / 2) (1 - δ / (2 * (R₁ + R₂ + 1)))
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by
    have : 0 < δ / (2 * (R₁ + R₂ + 1)) := by positivity
    linarith)
  refine ⟨(t * R₁, t * R₂), ?_, ?_⟩
  · by_cases h1 : R₁ = 0
    · by_cases h2 : R₂ = 0
      · -- `(0, 0)` is trivially achievable!
        rw [h1, h2, mul_zero]
        refine ⟨le_rfl, le_rfl, fun ε hε => ⟨2, by omega, fun n hn => ?_⟩⟩
        have hM : max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ = 1 := by simp
        have hMnat : Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ = 1 := by simp [Nat.max]
        have h0lt : 0 < max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ := by omega
        refine ⟨fun _ _ => Classical.arbitrary X₁, fun _ _ => Classical.arbitrary X₂,
          fun _ => (⟨0, h0lt⟩, ⟨0, h0lt⟩), fun d₁ d₂ hd₁ hd₂ => ?_⟩
        unfold asyncMacBlockError
        have hne : ¬ (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ = 0 ∨ max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))⌋₊ = 0) := by omega
        rw [if_neg hne]
        refine le_trans (le_of_eq ?_) hε.le
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun m₁c _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun m₂c _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => if_neg (fun h => h (Prod.ext
            (Fin.ext (by have h1 := m₁c.isLt; dsimp only at h1 ⊢; omega))
            (Fin.ext (by have h2 := m₂c.isLt; dsimp only at h2 ⊢; omega))))
      · -- `(0, t * R₂)` with `t * R₂ > 0`
        have hR2_pos : 0 < R₂ := lt_of_le_of_ne hR2 (Ne.symm h2)
        rw [h1, mul_zero]
        exact theorem1_axis2_achievable hmc W hα0 hα1 hm P₁ P₂ (mul_pos ht_pos hR2_pos) (by nlinarith)
    · by_cases h2 : R₂ = 0
      · -- `(t * R₁, 0)` with `t * R₁ > 0`
        have hR1_pos : 0 < R₁ := lt_of_le_of_ne hR1 (Ne.symm h1)
        rw [h2, mul_zero]
        exact theorem1_axis1_achievable hmc W hα0 hα1 hm P₁ P₂ (mul_pos ht_pos hR1_pos) (by nlinarith)
      · -- Strict interior `(t * R₁, t * R₂)`!
        have hR1_pos : 0 < R₁ := lt_of_le_of_ne hR1 (Ne.symm h1)
        have hR2_pos : 0 < R₂ := lt_of_le_of_ne hR2 (Ne.symm h2)
        exact theorem1_interior_achievable hmc W hα0 hα1 hm P₁ P₂ (mul_pos ht_pos hR1_pos) (mul_pos ht_pos hR2_pos)
          (by nlinarith) (by nlinarith) (by nlinarith)
  · rw [Prod.dist_eq, max_lt_iff]
    have h1t : 1 - t ≤ δ / (2 * (R₁ + R₂ + 1)) := by
      have : 1 - δ / (2 * (R₁ + R₂ + 1)) ≤ t := le_max_right _ _; linarith
    constructor <;> rw [Real.dist_eq, abs_of_nonneg (by nlinarith)]
    · have : (1 - t) * R₁ ≤ (δ / (2 * (R₁ + R₂ + 1))) * (R₁ + R₂ + 1) :=
        mul_le_mul h1t (by linarith) hR1 (by positivity)
      have hne : R₁ + R₂ + 1 ≠ 0 := by linarith
      have hsimp : (δ / (2 * (R₁ + R₂ + 1))) * (R₁ + R₂ + 1) = δ / 2 := by field_simp
      linarith
    · have : (1 - t) * R₂ ≤ (δ / (2 * (R₁ + R₂ + 1))) * (R₁ + R₂ + 1) :=
        mul_le_mul h1t (by linarith) hR2 (by positivity)
      have hne : R₁ + R₂ + 1 ≠ 0 := by linarith
      have hsimp : (δ / (2 * (R₁ + R₂ + 1))) * (R₁ + R₂ + 1) = δ / 2 := by field_simp
      linarith

/-- **Theorem 1 (Exact Multi-Letter Capacity Region, eq. (6)):**
    For every finite DM-MAC `W` and every `α ∈ (0, 1)`, assuming `McDiarmid1989Input`,
    `partAsyncMacCapacityRegion W α = multiLetterRegion W α hα0 hα1`. -/
theorem theorem1_exact (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    partAsyncMacCapacityRegion W α = multiLetterRegion W α hα0 hα1 :=
  Set.Subset.antisymm (theorem1_converse W hα0 hα1) (theorem1_achievability hmc W hα0 hα1)

/-- At a denominator-multiple length the fractional delay loss vanishes. -/
theorem rationalDelayFraction_eq_zero_of_dvd (a b m : ℕ) (hb : 0 < b) (hm : b ∣ m) :
    (a : ℝ) / (b : ℝ) * (m : ℝ) -
      (Nat.floor ((a : ℝ) / (b : ℝ) * (m : ℝ)) : ℝ) = 0 := by
  obtain ⟨k, rfl⟩ := hm
  have hprod : (a : ℝ) / (b : ℝ) * ((b * k : ℕ) : ℝ) = ((a * k : ℕ) : ℝ) := by
    push_cast
    field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast hb.ne'] <;> ring
  rw [hprod, Nat.floor_natCast, sub_self]

/-- Theorem 1 for rational delay: multiples of the denominator suffice for the
whole region, including both coordinate axes. -/
theorem theorem1_rat_region (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    let α := (a : ℝ) / (b : ℝ)
    have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (by omega))
    have hα1 : α < 1 := (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hab)
    partAsyncMacCapacityRegion W α =
      closure {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
        ∃ (m : ℕ) (hm : 1 ≤ m) (_ : b ∣ m)
          (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)),
          ∀ S : SubsetId, rateSum S r.1 r.2 ≤ shortF_S W α hα0 hα1 m hm P₁ P₂ S} := by
  dsimp only
  have hb : 0 < b := by omega
  have hα0 : 0 < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hα1 : (a : ℝ) / (b : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hb)).mpr (Nat.cast_lt.mpr hab)
  apply Set.Subset.antisymm
  · apply theorem1_converse_restrict_lengths W hα0 hα1 (fun m => b ∣ m)
    intro N K _ hK
    refine ⟨N * b, Nat.le_mul_of_pos_right N hb, dvd_mul_left b N, ?_⟩
    have hprod : (a : ℝ) / (b : ℝ) * ((N * b : ℕ) : ℝ) = ((N * a : ℕ) : ℝ) := by
      push_cast
      field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast hb.ne'] <;> ring
    rw [hprod, Int.fract_natCast]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  · rw [theorem1_exact hmc W hα0 hα1]
    apply closure_mono
    rintro r ⟨hr₁, hr₂, m, hm, _, P₁, P₂, hbnd⟩
    exact ⟨hr₁, hr₂, m, hm, P₁, P₂, hbnd⟩

set_option maxHeartbeats 1200000 in
/-- **Theorem 1 (Rational Ray Formula, eq. (7)):**
    For rational `α = a / b ∈ (0, 1)` and positive weights `w₁, w₂ > 0`,
    `partAsyncMacRayCapacity W (a / b) w₁ w₂ = multiLetterRay W a b ha hab w₁ w₂`. -/
theorem theorem1_rat_ray (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (a b : ℕ) (ha : 0 < a) (hab : a < b) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    partAsyncMacRayCapacity W ((a : ℝ) / (b : ℝ)) w₁ w₂ =
      multiLetterRay W a b ha hab w₁ w₂ := by
  have hα0 : 0 < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (by omega))
  have hα1 : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hab)
  -- First: `multiLetterRegion` membership implies `≤ multiLetterRay` for rational `α = a/b` via `multiletter_fano_bound`!
  have hrat_converse : ∀ {R₁' R₂' : ℝ}, IsPartAsyncMacAchievable W ((a : ℝ) / (b : ℝ)) R₁' R₂' →
      min (R₁' / w₁) (R₂' / w₂) ≤ multiLetterRay W a b ha hab w₁ w₂ := by
    intro R₁' R₂' hach
    rcases hach with ⟨hR1', hR2', hcode⟩
    by_contra hgt; push_neg at hgt
    let gap := min (R₁' / w₁) (R₂' / w₂) - multiLetterRay W a b ha hab w₁ w₂
    have hgap : 0 < gap := sub_pos.mpr hgt
    let ε := min (1 / 2) (gap * min w₁ w₂ / (4 * (R₁' + R₂' + 4)))
    have hε : 0 < ε := lt_min (by norm_num) (by have := lt_min hw₁ hw₂; positivity)
    obtain ⟨N, hN1, hN⟩ := hcode ε hε
    let k := max N (Nat.ceil (12 / (gap * min w₁ w₂)) + 2)
    have hk1 : 1 ≤ k := le_trans hN1 (le_max_left _ _)
    have hb_pos : 0 < b := by omega
    have hm_ge : N ≤ k * b := by
      have : k ≤ k * b := Nat.le_mul_of_pos_right k hb_pos
      exact le_trans (le_max_left _ _) this
    obtain ⟨enc₁, enc₂, dec, herr⟩ := hN (k * b) hm_ge
    let d := min ⌊((a : ℝ) / (b : ℝ)) * ((k * b : ℕ) : ℝ)⌋₊ (k * b - 1)
    have hd_eq : d = k * a := by
      have hmul : ((a : ℝ) / (b : ℝ)) * ((k * b : ℕ) : ℝ) = ((k * a : ℕ) : ℝ) := by
        push_cast; have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
        field_simp
      rw [show d = min ⌊((k * a : ℕ) : ℝ)⌋₊ (k * b - 1) by rw [← hmul]]
      rw [Nat.floor_natCast, min_eq_left (by have := Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < k); omega)]
    have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
    let M₁ := max 1 ⌊(2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₁')⌋₊
    let M₂ := max 1 ⌊(2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₂')⌋₊
    have hM₁ : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM₂ : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let P₁ : ProbDist (Fin (k * b) → X₁) := (@ProbDist.uniform (Fin M₁) _ ⟨⟨0, hM₁⟩⟩).map enc₁
    let P₂ : ProbDist (Fin (k * b) → X₂) := (@ProbDist.uniform (Fin M₂) _ ⟨⟨0, hM₂⟩⟩).map enc₂
    have hfano : ∀ S : SubsetId, (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
        shortMinJ_S W hd P₁ P₂ S := fun S => by
      refine Finset.le_inf' _ _ fun e _ => ?_
      have he1 : e.1.val ≤ d := by rw [hd_eq]; exact Nat.lt_succ_iff.mp e.1.isLt
      have he2 : e.2.val ≤ d := by rw [hd_eq]; exact Nat.lt_succ_iff.mp e.2.isLt
      have h1 := multiletter_fano_bound W (by omega : d < k * b) hM₁ hM₂ enc₁ enc₂ dec
        e.1.val e.2.val he1 he2 S
      dsimp only at h1
      have hpe : asyncMacBlockError W (by omega : d < k * b) enc₁ enc₂ dec e.1.val e.2.val he1 he2 ≤ ε :=
        herr e.1.val e.2.val he1 he2
      have hrate_nn : 0 ≤ rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) := by
        have h1_nn : 0 ≤ log2 (M₁ : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁)) (Real.log_pos (by norm_num)).le
        have h2_nn : 0 ≤ log2 (M₂ : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast hM₂)) (Real.log_pos (by norm_num)).le
        cases S <;> dsimp only [rateSum] <;> linarith
      have hmul : (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) ≤
          (1 - asyncMacBlockError W (by omega : d < k * b) enc₁ enc₂ dec e.1.val e.2.val he1 he2) *
            rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hrate_nn
      have hbd : (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
          shortJ_S W (by omega : d < k * b) P₁ P₂ S e.1.val e.2.val he1 he2 := by linarith
      simpa only [hd_eq] using hbd
    -- `R_cand := min_S (1 / (k * b * weightSum S w₁ w₂)) * shortMinJ_S W hd P₁ P₂ S` lies in `multiLetterRay`'s set!
    let R_cand : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      (1 / ((k * b : ℕ) * weightSum S w₁ w₂)) * shortMinJ_S W hd P₁ P₂ S)
    have hR_le_sup : R_cand ≤ multiLetterRay W a b ha hab w₁ w₂ := by
      apply le_csSup
      · -- Bounded above by `log2 |Y| / min w₁ w₂`
        refine ⟨(2 * log2 (Fintype.card Y : ℝ) + 1) / min w₁ w₂, ?_⟩
        rintro R ⟨k', hk', Q₁, Q₂, rfl⟩
        have hd' : k' * a < k' * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
        have hle1 : Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
            (1 / ((k' * b : ℕ) * weightSum S w₁ w₂)) * shortMinJ_S W hd' Q₁ Q₂ S) ≤
            (1 / ((k' * b : ℕ) * weightSum .s1 w₁ w₂)) * shortMinJ_S W hd' Q₁ Q₂ .s1 :=
          Finset.inf'_le _ (Finset.mem_univ SubsetId.s1)
        have hJ := shortJ_S_le_m_log_cardY W hd' Q₁ Q₂ .s1
        have hcardY : 1 ≤ Fintype.card Y := Fintype.card_pos
        have hlog_nn : 0 ≤ log2 (Fintype.card Y : ℝ) := by
          unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hcardY)) (Real.log_pos (by norm_num)).le
        have hkb : (0 : ℝ) < ((k' * b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsum_le : ((k' * b + k' * a : ℕ) : ℝ) ≤ 2 * ((k' * b : ℕ) : ℝ) := by exact_mod_cast (by omega : k' * b + k' * a ≤ 2 * (k' * b))
        have hmin_le : min w₁ w₂ ≤ w₁ := min_le_left _ _
        have hmin_pos : 0 < min w₁ w₂ := lt_min hw₁ hw₂
        refine le_trans hle1 ?_
        dsimp only [weightSum]
        calc (1 / (((k' * b : ℕ) : ℝ) * w₁)) * shortMinJ_S W hd' Q₁ Q₂ .s1
            ≤ (1 / (((k' * b : ℕ) : ℝ) * w₁)) * (2 * ((k' * b : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_trans hJ (mul_le_mul_of_nonneg_right hsum_le hlog_nn)) (by positivity)
          _ = 2 * log2 (Fintype.card Y : ℝ) / w₁ := by field_simp
          _ ≤ (2 * log2 (Fintype.card Y : ℝ) + 1) / min w₁ w₂ := by
              rw [div_le_div_iff₀ hw₁ hmin_pos]; nlinarith
      · exact ⟨k, hk1, P₁, P₂, rfl⟩
    -- Show `min (R₁'/w₁) (R₂'/w₂) - gap / 2 ≤ R_cand`, contradicting `hR_le_sup`!
    have hR_ge : min (R₁' / w₁) (R₂' / w₂) - gap / 2 ≤ R_cand := by
      refine Finset.le_inf' _ _ fun S _ => ?_
      have hlogM1 : ((k * b : ℕ) : ℝ) * R₁' - 1 ≤ log2 (M₁ : ℝ) := by
        by_cases h0 : R₁' = 0
        · rw [h0, mul_zero, zero_sub]; have : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
          have : 0 ≤ log2 (M₁ : ℝ) := by unfold log2; exact div_nonneg (Real.log_nonneg this) (Real.log_pos (by norm_num)).le
          linarith
        · have h1 : (2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₁') / 2 ≤ (M₁ : ℝ) := by
            have hfl := Nat.sub_one_lt_floor ((2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₁'))
            have hle : (⌊(2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₁')⌋₊ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right 1 _
            have h1_le : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
            have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₁') := Real.one_le_rpow (by norm_num) (by positivity)
            by_cases h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₁')
            · linarith
            · linarith
          have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlog := Real.log_le_log (by positivity) h1
          rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (by norm_num), Real.log_rpow (by norm_num)] at hlog
          unfold log2; rw [le_div_iff₀ hln2]; linarith
      have hlogM2 : ((k * b : ℕ) : ℝ) * R₂' - 1 ≤ log2 (M₂ : ℝ) := by
        by_cases h0 : R₂' = 0
        · rw [h0, mul_zero, zero_sub]; have : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂
          have : 0 ≤ log2 (M₂ : ℝ) := by unfold log2; exact div_nonneg (Real.log_nonneg this) (Real.log_pos (by norm_num)).le
          linarith
        · have h1 : (2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₂') / 2 ≤ (M₂ : ℝ) := by
            have hfl := Nat.sub_one_lt_floor ((2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₂'))
            have hle : (⌊(2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₂')⌋₊ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast le_max_right 1 _
            have h1_le : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂
            by_cases h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (((k * b : ℕ) : ℝ) * R₂')
            · linarith
            · linarith
          have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlog := Real.log_le_log (by positivity) h1
          rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (by norm_num), Real.log_rpow (by norm_num)] at hlog
          unfold log2; rw [le_div_iff₀ hln2]; linarith
      have hrate_ge : weightSum S w₁ w₂ * min (R₁' / w₁) (R₂' / w₂) ≤ rateSum S R₁' R₂' := by
        cases S with
        | s1 => dsimp only [weightSum, rateSum]; exact (le_div_iff₀' hw₁).mp (min_le_left _ _)
        | s2 => dsimp only [weightSum, rateSum]; exact (le_div_iff₀' hw₂).mp (min_le_right _ _)
        | s12 =>
          dsimp only [weightSum, rateSum]
          have h1 := (le_div_iff₀' hw₁).mp (min_le_left (R₁' / w₁) (R₂' / w₂))
          have h2 := (le_div_iff₀' hw₂).mp (min_le_right (R₁' / w₁) (R₂' / w₂))
          linarith
      have hwS_pos : 0 < weightSum S w₁ w₂ := by cases S <;> unfold weightSum rateSum <;> linarith
      have hwS_ge : min w₁ w₂ ≤ weightSum S w₁ w₂ := by
        cases S <;> unfold weightSum rateSum
        · exact min_le_left _ _
        · exact min_le_right _ _
        · have := min_le_left w₁ w₂; linarith
      have hkb_pos : (0 : ℝ) < ((k * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hb_pos)
      have hkb_big : 12 / (gap * min w₁ w₂) ≤ ((k * b : ℕ) : ℝ) := by
        have hk_ge : 12 / (gap * min w₁ w₂) ≤ (k : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (12 / (gap * min w₁ w₂)) ≤ k by omega))
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
        have hmul : (k : ℝ) * 1 ≤ (k : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg k)
        push_cast; linarith
      have h1 : ((k * b : ℕ) : ℝ) * rateSum S R₁' R₂' - 2 ≤ rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) := by
        cases S <;> dsimp only [rateSum] <;> linarith
      have h1ε : 0 ≤ 1 - ε := by linarith [min_le_left (1 / 2 : ℝ) (gap * min w₁ w₂ / (4 * (R₁' + R₂' + 4)))]
      have hε_bd : ε * (R₁' + R₂' + 4) ≤ gap * min w₁ w₂ / 4 := by
        have h := min_le_right (1 / 2 : ℝ) (gap * min w₁ w₂ / (4 * (R₁' + R₂' + 4)))
        have := (le_div_iff₀ (show (0 : ℝ) < 4 * (R₁' + R₂' + 4) by linarith)).mp h
        linarith
      have hrate_ub : rateSum S R₁' R₂' ≤ R₁' + R₂' + 4 := by cases S <;> dsimp only [rateSum] <;> linarith
      have hJ := hfano S
      have hlow : ((k * b : ℕ) : ℝ) * (weightSum S w₁ w₂ * (min (R₁' / w₁) (R₂' / w₂) - gap / 2)) ≤ shortMinJ_S W hd P₁ P₂ S := by
        have h3_le : 3 / ((k * b : ℕ) : ℝ) ≤ gap * min w₁ w₂ / 4 := by
          have hmin_pos : 0 < min w₁ w₂ := lt_min hw₁ hw₂
          have h1 := (div_le_iff₀ (mul_pos hgap hmin_pos)).mp hkb_big
          rw [div_le_iff₀ hkb_pos]; linarith
        have h3_mul : 3 ≤ ((k * b : ℕ) : ℝ) * (gap * min w₁ w₂ / 4) := by
          have := (div_le_iff₀ hkb_pos).mp h3_le; linarith
        have h1_mul : (1 - ε) * (((k * b : ℕ) : ℝ) * rateSum S R₁' R₂' - 2) ≤ (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 h1ε
        have hε_rate : ε * rateSum S R₁' R₂' ≤ gap * min w₁ w₂ / 4 :=
          le_trans (mul_le_mul_of_nonneg_left hrate_ub hε.le) hε_bd
        have hε_rate_n : ((k * b : ℕ) : ℝ) * (ε * rateSum S R₁' R₂') ≤ ((k * b : ℕ) : ℝ) * (gap * min w₁ w₂ / 4) :=
          mul_le_mul_of_nonneg_left hε_rate hkb_pos.le
        have hgap_w : gap * min w₁ w₂ / 2 ≤ weightSum S w₁ w₂ * (gap / 2) := by
          have := mul_le_mul_of_nonneg_right hwS_ge (show 0 ≤ gap / 2 by positivity); linarith
        have hgap_wn : ((k * b : ℕ) : ℝ) * (gap * min w₁ w₂ / 2) ≤ ((k * b : ℕ) : ℝ) * (weightSum S w₁ w₂ * (gap / 2)) :=
          mul_le_mul_of_nonneg_left hgap_w hkb_pos.le
        have hrate_n : ((k * b : ℕ) : ℝ) * (weightSum S w₁ w₂ * min (R₁' / w₁) (R₂' / w₂)) ≤ ((k * b : ℕ) : ℝ) * rateSum S R₁' R₂' :=
          mul_le_mul_of_nonneg_left hrate_ge hkb_pos.le
        have hexp : (1 - ε) * (((k * b : ℕ) : ℝ) * rateSum S R₁' R₂' - 2) - 1 =
            ((k * b : ℕ) : ℝ) * rateSum S R₁' R₂' - ((k * b : ℕ) : ℝ) * (ε * rateSum S R₁' R₂') - (3 - 2 * ε) := by ring
        have hexp2 : ((k * b : ℕ) : ℝ) * (weightSum S w₁ w₂ * (min (R₁' / w₁) (R₂' / w₂) - gap / 2)) =
            ((k * b : ℕ) : ℝ) * (weightSum S w₁ w₂ * min (R₁' / w₁) (R₂' / w₂)) - ((k * b : ℕ) : ℝ) * (weightSum S w₁ w₂ * (gap / 2)) := by ring
        linarith
      have hden_pos : 0 < ((k * b : ℕ) : ℝ) * weightSum S w₁ w₂ := mul_pos hkb_pos hwS_pos
      calc min (R₁' / w₁) (R₂' / w₂) - gap / 2
          = (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) * (((k * b : ℕ) : ℝ) * (weightSum S w₁ w₂ * (min (R₁' / w₁) (R₂' / w₂) - gap / 2))) := by
            field_simp
        _ ≤ (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) * shortMinJ_S W hd P₁ P₂ S :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    linarith
  unfold partAsyncMacRayCapacity
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, le_rfl, ?_⟩
      rw [mul_zero, mul_zero, theorem1_exact hmc W hα0 hα1]
      apply subset_closure
      refine ⟨le_rfl, le_rfl, 1, le_rfl, mle2_pointMass (fun _ => Classical.arbitrary X₁),
        mle2_pointMass (fun _ => Classical.arbitrary X₂), fun S => ?_⟩
      have h0 : rateSum S 0 0 = 0 := by cases S <;> simp [rateSum]
      rw [h0]; unfold shortF_S shortMinJ_S
      apply mul_nonneg (div_nonneg (by linarith [Nat.lt_floor_add_one ((a : ℝ) / (b : ℝ) * 1)]) (by norm_num))
      refine Finset.le_inf' _ _ fun e _ => by
        cases S <;> unfold shortJ_S
        · exact InfoTheory.Bridge.condMutualInfo_nonneg _
        · exact InfoTheory.Bridge.condMutualInfo_nonneg _
        · exact InfoTheory.Bridge.mutualInfo_nonneg _
    · rintro R ⟨hR0, hmem⟩
      by_contra hgt; push_neg at hgt
      let δ := (R - multiLetterRay W a b ha hab w₁ w₂) * min w₁ w₂ / 4
      have hδ : 0 < δ := by have := lt_min hw₁ hw₂; positivity
      obtain ⟨⟨R₁', R₂'⟩, hach, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
      rw [Prod.dist_eq, max_lt_iff] at hdist
      have hR1' : w₁ * R - δ < R₁' := by rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist.1).2]
      have hR2' : w₂ * R - δ < R₂' := by rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist.2).2]
      have hbd := hrat_converse hach
      have hle1 : R₁' / w₁ ≤ multiLetterRay W a b ha hab w₁ w₂ ∨ R₂' / w₂ ≤ multiLetterRay W a b ha hab w₁ w₂ := by
        rcases le_total (R₁' / w₁) (R₂' / w₂) with h | h
        · left; rwa [min_eq_left h] at hbd
        · right; rwa [min_eq_right h] at hbd
      have hδ1 : δ / w₁ < R - multiLetterRay W a b ha hab w₁ w₂ := by
        dsimp only [δ]; rw [div_lt_iff₀ hw₁]; nlinarith [min_le_left w₁ w₂]
      have hδ2 : δ / w₂ < R - multiLetterRay W a b ha hab w₁ w₂ := by
        dsimp only [δ]; rw [div_lt_iff₀ hw₂]; nlinarith [min_le_right w₁ w₂]
      rcases hle1 with h1 | h2
      · have : R - δ / w₁ < R₁' / w₁ := by rw [lt_div_iff₀ hw₁]; linarith [show (R - δ / w₁) * w₁ = w₁ * R - δ by field_simp]
        linarith
      · have : R - δ / w₂ < R₂' / w₂ := by rw [lt_div_iff₀ hw₂]; linarith [show (R - δ / w₂) * w₂ = w₂ * R - δ by field_simp]
        linarith
  · -- `≥`: every `(k, P₁, P₂)` in `multiLetterRay` achieves `(w₁ * R, w₂ * R) ∈ multiLetterRegion = partAsyncMacCapacityRegion`!
    unfold multiLetterRay
    apply csSup_le
    · let P₁ : ProbDist (Fin (1 * b) → X₁) := mle2_pointMass (fun _ => Classical.arbitrary X₁)
      let P₂ : ProbDist (Fin (1 * b) → X₂) := mle2_pointMass (fun _ => Classical.arbitrary X₂)
      exact ⟨_, 1, le_rfl, P₁, P₂, rfl⟩
    · rintro R ⟨k, hk, P₁, P₂, rfl⟩
      have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
      have hR_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
          (1 / ((k * b : ℕ) * weightSum S w₁ w₂)) * shortMinJ_S W hd P₁ P₂ S) := by
        have hkb_pos : (0 : ℝ) < ((k * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
        refine Finset.le_inf' _ _ fun S _ => mul_nonneg
          (div_nonneg zero_le_one (mul_nonneg hkb_pos.le (by cases S <;> unfold weightSum rateSum <;> linarith))) ?_
        refine Finset.le_inf' _ _ fun e _ => by
          cases S <;> unfold shortJ_S
          · exact InfoTheory.Bridge.condMutualInfo_nonneg _
          · exact InfoTheory.Bridge.condMutualInfo_nonneg _
          · exact InfoTheory.Bridge.mutualInfo_nonneg _
      apply le_csSup
      · -- Bounded above by `multiLetterRay` (actually by `log2 |Y| / min w₁ w₂` via `hrat_converse`!)
        refine ⟨(2 * log2 (Fintype.card Y : ℝ) + 1) / min w₁ w₂ + 1, ?_⟩
        rintro R' ⟨_, hmem'⟩
        -- Since `R'` is in closure of achievable, use `hrat_converse` + `multiLetterRay` upper bound!
        have hM_ub : multiLetterRay W a b ha hab w₁ w₂ ≤ (2 * log2 (Fintype.card Y : ℝ) + 1) / min w₁ w₂ := by
          unfold multiLetterRay; apply csSup_le
          · exact ⟨_, 1, le_rfl, mle2_pointMass (fun _ => Classical.arbitrary X₁),
              mle2_pointMass (fun _ => Classical.arbitrary X₂), rfl⟩
          · rintro r ⟨k', hk', Q₁, Q₂, rfl⟩
            have hd' : k' * a < k' * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
            have hle1 := Finset.inf'_le (fun S : SubsetId =>
              (1 / ((k' * b : ℕ) * weightSum S w₁ w₂)) * shortMinJ_S W hd' Q₁ Q₂ S) (Finset.mem_univ .s1)
            have hJ := shortJ_S_le_m_log_cardY W hd' Q₁ Q₂ .s1
            have hcardY : 1 ≤ Fintype.card Y := Fintype.card_pos
            have hlog_nn : 0 ≤ log2 (Fintype.card Y : ℝ) := by
              unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hcardY)) (Real.log_pos (by norm_num)).le
            have hkb : (0 : ℝ) < ((k' * b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hsum_le : ((k' * b + k' * a : ℕ) : ℝ) ≤ 2 * ((k' * b : ℕ) : ℝ) := by exact_mod_cast (by omega : k' * b + k' * a ≤ 2 * (k' * b))
            have hmin_pos : 0 < min w₁ w₂ := lt_min hw₁ hw₂
            refine le_trans hle1 ?_; dsimp only [weightSum]
            calc (1 / (((k' * b : ℕ) : ℝ) * w₁)) * shortMinJ_S W hd' Q₁ Q₂ .s1
                ≤ (1 / (((k' * b : ℕ) : ℝ) * w₁)) * (2 * ((k' * b : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_trans hJ (mul_le_mul_of_nonneg_right hsum_le hlog_nn)) (by positivity)
              _ = 2 * log2 (Fintype.card Y : ℝ) / w₁ := by field_simp
              _ ≤ (2 * log2 (Fintype.card Y : ℝ) + 1) / min w₁ w₂ := by rw [div_le_div_iff₀ hw₁ hmin_pos]; nlinarith [min_le_left w₁ w₂]
        -- Pick achievable `(R₁', R₂')` within `min w₁ w₂ / 2` of `(w₁ * R', w₂ * R')`
        have hmin_pos : 0 < min w₁ w₂ := lt_min hw₁ hw₂
        obtain ⟨⟨R₁', R₂'⟩, hach', hdist'⟩ := Metric.mem_closure_iff.mp hmem' (min w₁ w₂ / 2) (by positivity)
        rw [Prod.dist_eq, max_lt_iff] at hdist'
        have hR1' : w₁ * R' - min w₁ w₂ / 2 < R₁' := by rw [Real.dist_eq] at hdist'; linarith [(abs_lt.mp hdist'.1).2]
        have hR2' : w₂ * R' - min w₁ w₂ / 2 < R₂' := by rw [Real.dist_eq] at hdist'; linarith [(abs_lt.mp hdist'.2).2]
        have hbd' := hrat_converse hach'
        have h1 : R' - 1 / 2 < R₁' / w₁ := by rw [lt_div_iff₀ hw₁]; nlinarith [min_le_left w₁ w₂]
        have h2 : R' - 1 / 2 < R₂' / w₂ := by rw [lt_div_iff₀ hw₂]; nlinarith [min_le_right w₁ w₂]
        linarith [le_min h1.le h2.le]
      · refine ⟨hR_nn, ?_⟩
        rw [theorem1_exact hmc W hα0 hα1]
        apply subset_closure
        have hkb1 : 1 ≤ k * b := Nat.mul_pos (by omega) (by omega)
        refine ⟨mul_nonneg hw₁.le hR_nn, mul_nonneg hw₂.le hR_nn, k * b, hkb1, P₁, P₂, fun S => ?_⟩
        have hle := Finset.inf'_le (fun S' : SubsetId =>
          (1 / ((k * b : ℕ) * weightSum S' w₁ w₂)) * shortMinJ_S W hd P₁ P₂ S') (Finset.mem_univ S)
        have hrate_eq : ∀ x : ℝ, rateSum S (w₁ * x) (w₂ * x) = weightSum S w₁ w₂ * x := fun x => by
          cases S <;> simp [rateSum, weightSum, add_mul]
        have hF_eq : shortF_S W ((a : ℝ) / (b : ℝ)) hα0 hα1 (k * b) hkb1 P₁ P₂ S =
            (1 / ((k * b : ℕ) : ℝ)) * shortMinJ_S W hd P₁ P₂ S := by
          unfold shortF_S
          have hfl : ⌊((a : ℝ) / (b : ℝ)) * ((k * b : ℕ) : ℝ)⌋₊ = k * a := by
            have hmul : ((a : ℝ) / (b : ℝ)) * ((k * b : ℕ) : ℝ) = ((k * a : ℕ) : ℝ) := by
              push_cast; have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
            rw [hmul, Nat.floor_natCast]
          have hθ0 : ((a : ℝ) / (b : ℝ)) * ((k * b : ℕ) : ℝ) - (⌊((a : ℝ) / (b : ℝ)) * ((k * b : ℕ) : ℝ)⌋₊ : ℝ) = 0 := by
            rw [hfl]; push_cast; have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring
          dsimp only
          rw [hθ0, sub_zero]
          congr 1
          revert hd; rw [← hfl]; intro hd _ _; rfl
        rw [hrate_eq, hF_eq]
        have hwS_pos : 0 < weightSum S w₁ w₂ := by cases S <;> unfold weightSum rateSum <;> linarith
        calc weightSum S w₁ w₂ * Finset.univ.inf' Finset.univ_nonempty (fun S' : SubsetId =>
              (1 / ((k * b : ℕ) * weightSum S' w₁ w₂)) * shortMinJ_S W hd P₁ P₂ S')
            ≤ weightSum S w₁ w₂ * ((1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) * shortMinJ_S W hd P₁ P₂ S) :=
              mul_le_mul_of_nonneg_left hle hwS_pos.le
          _ = (1 / ((k * b : ℕ) : ℝ)) * shortMinJ_S W hd P₁ P₂ S := by field_simp

/-! ### 4. Genuine Finite Rational-Grid Lower Semicomputability (Theorem 1) -/

/-- The finite set of nonnegative integer count vectors on `A` summing to `2 ^ N`. -/
def dyadicCounts (A : Type) [Fintype A] [DecidableEq A] (N : ℕ) : Finset (A → ℕ) :=
  (Fintype.piFinset (fun _ : A => Finset.range (2 ^ N + 1))).filter (fun f => ∑ a : A, f a = 2 ^ N)

/-- Convert a dyadic count vector summing to `2 ^ N` into a `ProbDist A`. -/
noncomputable def dyadicProbDist {A : Type} [Fintype A] (N : ℕ) (f : A → ℕ)
    (hf : ∑ a : A, f a = 2 ^ N) : ProbDist A where
  pmf a := (f a : ℝ) / (2 : ℝ) ^ N
  nonneg a := div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := by
    rw [← Finset.sum_div]
    have hsum : (∑ a : A, (f a : ℝ)) = (2 : ℝ) ^ N := by exact_mod_cast hf
    rw [hsum, div_self (by positivity)]

/-- The finite set of dyadic rational probability distributions on `A` with denominator `2 ^ N`. -/
noncomputable def dyadicProbDists (A : Type) [Fintype A] [DecidableEq A] (N : ℕ) :
    Finset (ProbDist A) :=
  open Classical in
  (dyadicCounts A N).attach.image fun ⟨f, hf⟩ =>
    dyadicProbDist N f (Finset.mem_filter.mp hf).2

private lemma dyadicProbDists_nonempty (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (N : ℕ) :
    (dyadicProbDists A N).Nonempty := by
  classical
  let a₀ : A := Classical.arbitrary A
  let f₀ : A → ℕ := fun a => if a = a₀ then 2 ^ N else 0
  have hf₀ : f₀ ∈ dyadicCounts A N := by
    rw [dyadicCounts, Finset.mem_filter, Fintype.mem_piFinset]
    have h2pos : 0 < 2 ^ N := Nat.two_pow_pos N
    refine ⟨fun a => ?_, ?_⟩
    · dsimp only [f₀]; split_ifs <;> rw [Finset.mem_range] <;> omega
    · simp [f₀]
  refine ⟨dyadicProbDist N f₀ (Finset.mem_filter.mp hf₀).2, ?_⟩
  unfold dyadicProbDists
  exact Finset.mem_image.mpr ⟨⟨f₀, hf₀⟩, Finset.mem_attach _ _, rfl⟩

private lemma dyadicProbDists_mono (A : Type) [Fintype A] [DecidableEq A] {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    dyadicProbDists A N₁ ⊆ dyadicProbDists A N₂ := by
  classical
  intro P hP
  unfold dyadicProbDists at hP ⊢
  obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hP
  have hf_sum : ∑ a : A, f a = 2 ^ N₁ := (Finset.mem_filter.mp hf).2
  let k := N₂ - N₁
  let g : A → ℕ := fun a => f a * 2 ^ k
  have hg_sum : ∑ a : A, g a = 2 ^ N₂ := by
    dsimp only [g]; rw [← Finset.sum_mul, hf_sum, ← pow_add, Nat.add_sub_of_le hN]
  have hg_mem : g ∈ dyadicCounts A N₂ := by
    rw [dyadicCounts, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun a => Finset.mem_range.mpr ?_, hg_sum⟩
    have hle : g a ≤ ∑ x : A, g x := Finset.single_le_sum (fun x _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  refine Finset.mem_image.mpr ⟨⟨g, hg_mem⟩, Finset.mem_attach _ _, ?_⟩
  apply mle2_probDist_ext; intro a
  dsimp only [dyadicProbDist, g]
  have hpow : (2 : ℝ) ^ N₂ = (2 : ℝ) ^ N₁ * (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hN]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]

/-- Dyadic approximation of `P : ProbDist A` in `dyadicProbDists A N`. -/
private noncomputable def dyadicApprox {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (P : ProbDist A) (N : ℕ) : ProbDist A := by
  let a₀ : A := Classical.arbitrary A
  let f : A → ℕ := fun a =>
    if a = a₀ then 2 ^ N - ∑ x ∈ Finset.univ.erase a₀, Nat.floor (P.pmf x * (2 : ℝ) ^ N)
    else Nat.floor (P.pmf a * (2 : ℝ) ^ N)
  have hsum_erase : ∑ x ∈ Finset.univ.erase a₀, Nat.floor (P.pmf x * (2 : ℝ) ^ N) ≤ 2 ^ N := by
    have hreal : (∑ x ∈ Finset.univ.erase a₀, (Nat.floor (P.pmf x * (2 : ℝ) ^ N) : ℝ)) ≤ (2 : ℝ) ^ N := by
      calc ∑ x ∈ Finset.univ.erase a₀, (Nat.floor (P.pmf x * (2 : ℝ) ^ N) : ℝ)
          ≤ ∑ x ∈ Finset.univ.erase a₀, P.pmf x * (2 : ℝ) ^ N :=
            Finset.sum_le_sum fun x _ => Nat.floor_le (mul_nonneg (P.nonneg x) (by positivity))
        _ ≤ ∑ x : A, P.pmf x * (2 : ℝ) ^ N :=
            Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (P.nonneg x) (by positivity)
        _ = (∑ x : A, P.pmf x) * (2 : ℝ) ^ N := (Finset.sum_mul _ _ _).symm
        _ = (2 : ℝ) ^ N := by rw [P.sum_one, one_mul]
    exact_mod_cast hreal
  have hsum : ∑ a : A, f a = 2 ^ N := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    have h1 : f a₀ = 2 ^ N - ∑ x ∈ Finset.univ.erase a₀, Nat.floor (P.pmf x * (2 : ℝ) ^ N) := if_pos rfl
    have h2 : ∑ x ∈ Finset.univ.erase a₀, f x =
        ∑ x ∈ Finset.univ.erase a₀, Nat.floor (P.pmf x * (2 : ℝ) ^ N) :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [h1, h2]; exact Nat.sub_add_cancel hsum_erase
  exact dyadicProbDist N f hsum

private lemma dyadicApprox_mem {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (P : ProbDist A) (N : ℕ) : dyadicApprox P N ∈ dyadicProbDists A N := by
  classical
  unfold dyadicApprox dyadicProbDists
  refine Finset.mem_image.mpr ⟨⟨_, ?_⟩, Finset.mem_attach _ _, rfl⟩
  rw [dyadicCounts, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun a => Finset.mem_range.mpr ?_, ?_⟩
  · have hsum_erase : ∑ x ∈ Finset.univ.erase (Classical.arbitrary A),
        Nat.floor (P.pmf x * (2 : ℝ) ^ N) ≤ 2 ^ N := by
      have hreal : (∑ x ∈ Finset.univ.erase (Classical.arbitrary A),
          (Nat.floor (P.pmf x * (2 : ℝ) ^ N) : ℝ)) ≤ (2 : ℝ) ^ N := by
        calc _ ≤ ∑ x ∈ Finset.univ.erase (Classical.arbitrary A), P.pmf x * (2 : ℝ) ^ N :=
              Finset.sum_le_sum fun x _ => Nat.floor_le (mul_nonneg (P.nonneg x) (by positivity))
          _ ≤ ∑ x : A, P.pmf x * (2 : ℝ) ^ N :=
              Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (P.nonneg x) (by positivity)
          _ = (2 : ℝ) ^ N := by rw [← Finset.sum_mul, P.sum_one, one_mul]
      exact_mod_cast hreal
    split_ifs
    · omega
    · have hle : (Nat.floor (P.pmf a * (2 : ℝ) ^ N) : ℝ) ≤ (2 : ℝ) ^ N := by
        calc (Nat.floor (P.pmf a * (2 : ℝ) ^ N) : ℝ)
            ≤ P.pmf a * (2 : ℝ) ^ N := Nat.floor_le (mul_nonneg (P.nonneg a) (by positivity))
          _ ≤ 1 * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_right
              (le_trans (Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ a)) P.sum_one.le)
              (by positivity)
          _ = (2 : ℝ) ^ N := one_mul _
      have hnat : Nat.floor (P.pmf a * (2 : ℝ) ^ N) ≤ 2 ^ N := by exact_mod_cast hle
      omega
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Classical.arbitrary A))]
    have h1 : (if Classical.arbitrary A = Classical.arbitrary A then
        2 ^ N - ∑ x ∈ Finset.univ.erase (Classical.arbitrary A), Nat.floor (P.pmf x * (2 : ℝ) ^ N)
        else Nat.floor (P.pmf (Classical.arbitrary A) * (2 : ℝ) ^ N)) =
        2 ^ N - ∑ x ∈ Finset.univ.erase (Classical.arbitrary A), Nat.floor (P.pmf x * (2 : ℝ) ^ N) := if_pos rfl
    have h2 : ∑ x ∈ Finset.univ.erase (Classical.arbitrary A),
        (if x = Classical.arbitrary A then
          2 ^ N - ∑ y ∈ Finset.univ.erase (Classical.arbitrary A), Nat.floor (P.pmf y * (2 : ℝ) ^ N)
         else Nat.floor (P.pmf x * (2 : ℝ) ^ N)) =
        ∑ x ∈ Finset.univ.erase (Classical.arbitrary A), Nat.floor (P.pmf x * (2 : ℝ) ^ N) :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [h1, h2]
    have hsum_erase : ∑ x ∈ Finset.univ.erase (Classical.arbitrary A),
        Nat.floor (P.pmf x * (2 : ℝ) ^ N) ≤ 2 ^ N := by
      have hreal : (∑ x ∈ Finset.univ.erase (Classical.arbitrary A),
          (Nat.floor (P.pmf x * (2 : ℝ) ^ N) : ℝ)) ≤ (2 : ℝ) ^ N := by
        calc _ ≤ ∑ x ∈ Finset.univ.erase (Classical.arbitrary A), P.pmf x * (2 : ℝ) ^ N :=
              Finset.sum_le_sum fun x _ => Nat.floor_le (mul_nonneg (P.nonneg x) (by positivity))
          _ ≤ ∑ x : A, P.pmf x * (2 : ℝ) ^ N :=
              Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (P.nonneg x) (by positivity)
          _ = (2 : ℝ) ^ N := by rw [← Finset.sum_mul, P.sum_one, one_mul]
      exact_mod_cast hreal
    exact Nat.sub_add_cancel hsum_erase

private lemma mle2_tendsto_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun N => ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t hat ih =>
    have h1 : (fun N => ∑ i ∈ insert a t, f i N) = fun N => f a N + ∑ i ∈ t, f i N := by
      funext N; exact Finset.sum_insert hat
    rw [h1, Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_dyadicApprox_pmf {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (P : ProbDist A) (a : A) :
    Filter.Tendsto (fun N => (dyadicApprox P N).pmf a) Filter.atTop (nhds (P.pmf a)) := by
  let a₀ : A := Classical.arbitrary A
  have hne : ∀ x ≠ a₀, Filter.Tendsto (fun N => (dyadicApprox P N).pmf x) Filter.atTop (nhds (P.pmf x)) := by
    intro x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨N₀, fun N hN => ?_⟩
    have hpmf : (dyadicApprox P N).pmf x = (Nat.floor (P.pmf x * (2 : ℝ) ^ N) : ℝ) / (2 : ℝ) ^ N := by
      unfold dyadicApprox dyadicProbDist; simp [hx, a₀]
    rw [hpmf, Real.dist_eq]
    have hle : (Nat.floor (P.pmf x * (2 : ℝ) ^ N) : ℝ) / (2 : ℝ) ^ N ≤ P.pmf x := by
      rw [div_le_iff₀ (by positivity)]
      exact Nat.floor_le (mul_nonneg (P.nonneg x) (by positivity))
    have hgt : P.pmf x - 1 / (2 : ℝ) ^ N < (Nat.floor (P.pmf x * (2 : ℝ) ^ N) : ℝ) / (2 : ℝ) ^ N := by
      rw [lt_div_iff₀ (by positivity)]
      have := Nat.lt_floor_add_one (P.pmf x * (2 : ℝ) ^ N)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hmul : (P.pmf x - 1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ N = P.pmf x * (2 : ℝ) ^ N - 1 := by field_simp
      linarith
    rw [abs_of_nonpos (by linarith)]
    have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    have h1N : 1 / (2 : ℝ) ^ N < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
      have := (div_lt_iff₀ hε).mp hN'
      have hlt : (N : ℝ) * ε < (2 : ℝ) ^ N * ε := mul_lt_mul_of_pos_right h2N hε
      linarith
    linarith
  by_cases ha : a = a₀
  · subst ha
    have heq : ∀ N, (dyadicApprox P N).pmf a₀ = 1 - ∑ x ∈ Finset.univ.erase a₀, (dyadicApprox P N).pmf x := by
      intro N
      have h1 := (dyadicApprox P N).sum_one
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at h1; linarith
    have hlim_eq : P.pmf a₀ = 1 - ∑ x ∈ Finset.univ.erase a₀, P.pmf x := by
      have h1 := P.sum_one
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at h1; linarith
    simp_rw [heq]; rw [hlim_eq]
    exact tendsto_const_nhds.sub (mle2_tendsto_finset_sum _ _ _ fun x hx => hne x (Finset.ne_of_mem_erase hx))
  · exact hne a ha

private lemma tendsto_shannonEntropy_of_pmf {A : Type} [Fintype A]
    {P : ℕ → ProbDist A} {Q : ProbDist A}
    (hP : ∀ a, Filter.Tendsto (fun N => (P N).pmf a) Filter.atTop (nhds (Q.pmf a))) :
    Filter.Tendsto (fun N => shannonEntropy (P N)) Filter.atTop (nhds (shannonEntropy Q)) := by
  have hrewrite : ∀ R : ProbDist A, shannonEntropy R = -(∑ a : A, R.pmf a * Real.log (R.pmf a)) / Real.log 2 := by
    intro R
    unfold shannonEntropy negPLogP log2
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h0 : R.pmf a ≤ 0
    · have hzero : R.pmf a = 0 := le_antisymm h0 (R.nonneg a)
      simp [hzero]
    · simp [h0]; ring
  simp_rw [hrewrite]
  exact ((mle2_tendsto_finset_sum _ _ _ fun a _ =>
    (Real.continuous_mul_log.tendsto (Q.pmf a)).comp (hP a)).neg).div_const _

private lemma tendsto_shortJ_S_of_pmf
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) {m d : ℕ} (hd : d < m)
    {P₁n : ℕ → ProbDist (Fin m → X₁)} {P₂n : ℕ → ProbDist (Fin m → X₂)}
    {P₁ : ProbDist (Fin m → X₁)} {P₂ : ProbDist (Fin m → X₂)}
    (h1 : ∀ u, Filter.Tendsto (fun N => (P₁n N).pmf u) Filter.atTop (nhds (P₁.pmf u)))
    (h2 : ∀ v, Filter.Tendsto (fun N => (P₂n N).pmf v) Filter.atTop (nhds (P₂.pmf v)))
    (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d) (he₂ : e₂ ≤ d) :
    Filter.Tendsto (fun N => shortJ_S W hd (P₁n N) (P₂n N) S e₁ e₂ he₁ he₂) Filter.atTop
      (nhds (shortJ_S W hd P₁ P₂ S e₁ e₂ he₁ he₂)) := by
  have hfull : ∀ x, Filter.Tendsto
      (fun N => (shortBlockFullJoint W hd (P₁n N) (P₂n N) e₁ e₂ he₁ he₂).pmf x) Filter.atTop
      (nhds ((shortBlockFullJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).pmf x)) := by
    intro ⟨u₁, u₂, z⟩
    have hlaw : ∀ (Q₁ : ProbDist (Fin m → X₁)) (Q₂ : ProbDist (Fin m → X₂)),
        (shortBlockFullJoint W hd Q₁ Q₂ e₁ e₂ he₁ he₂).pmf (u₁, u₂, z) =
        (Q₁.pmf u₁.1 * (Q₁.pmf u₁.2.1 * Q₁.pmf u₁.2.2)) *
          (Q₂.pmf u₂.1 * (Q₂.pmf u₂.2.1 * Q₂.pmf u₂.2.2)) *
          (W.power (m + d)).trans
            (fun j => (shortShiftedSym hd u₁.1 u₁.2.1 u₁.2.2 e₁ he₁ j,
                       shortShiftedSym hd u₂.1 u₂.2.1 u₂.2.2 e₂ he₂ j)) z := fun Q₁ Q₂ => rfl
    simp_rw [hlaw]
    exact (((h1 _).mul ((h1 _).mul (h1 _))).mul ((h2 _).mul ((h2 _).mul (h2 _)))).mul tendsto_const_nhds
  have hjoint : ∀ t, Filter.Tendsto
      (fun N => (shortBlockJoint W hd (P₁n N) (P₂n N) e₁ e₂ he₁ he₂).pmf t) Filter.atTop
      (nhds ((shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).pmf t)) := by
    intro t
    have hpmf : ∀ (Q₁ : ProbDist (Fin m → X₁)) (Q₂ : ProbDist (Fin m → X₂)),
        (shortBlockJoint W hd Q₁ Q₂ e₁ e₂ he₁ he₂).pmf t =
        ∑ x, if (x.1.2.1, x.2.1.2.1, x.2.2) = t then
          (shortBlockFullJoint W hd Q₁ Q₂ e₁ e₂ he₁ he₂).pmf x else 0 := fun Q₁ Q₂ => by
      simp only [shortBlockJoint, ProbDist.map]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
    simp_rw [hpmf]
    refine mle2_tendsto_finset_sum _ _ _ fun x _ => ?_
    split_ifs
    · exact hfull x
    · exact tendsto_const_nhds
  have hmap : ∀ {B : Type} [Fintype B] [DecidableEq B] (g : (Fin m → X₁) × (Fin m → X₂) × (Fin (m + d) → Y) → B),
      Filter.Tendsto (fun N => shannonEntropy ((shortBlockJoint W hd (P₁n N) (P₂n N) e₁ e₂ he₁ he₂).map g))
        Filter.atTop (nhds (shannonEntropy ((shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).map g))) := by
    intro B _ _ g
    refine tendsto_shannonEntropy_of_pmf fun b => ?_
    have hpmf : ∀ R : ProbDist ((Fin m → X₁) × (Fin m → X₂) × (Fin (m + d) → Y)),
        (R.map g).pmf b = ∑ t, if g t = b then R.pmf t else 0 := fun R => by
      simp only [ProbDist.map]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
    simp_rw [hpmf]
    refine mle2_tendsto_finset_sum _ _ _ fun t _ => ?_
    split_ifs
    · exact hjoint t
    · exact tendsto_const_nhds
  unfold shortJ_S
  cases S with
  | s1 =>
    unfold condMutualInfo
    simp only [map_comp_eq]
    exact (((hmap _).add (hmap _)).sub (hmap _)).sub (hmap _)
  | s2 =>
    unfold condMutualInfo
    simp only [map_comp_eq]
    exact (((hmap _).add (hmap _)).sub (hmap _)).sub (hmap _)
  | s12 =>
    unfold mutualInfo
    simp only [← probDist_map_fst, ← probDist_map_snd, map_comp_eq]
    exact ((hmap _).add (hmap _)).sub (hmap _)

/-- The finite dyadic-grid maximum for a fixed blocklength multiple `k ≥ 1` at resolution `N`. -/
noncomputable def multiLetterGridAtK {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (a b : ℕ) (hab : a < b) (w₁ w₂ : ℝ) (N k : ℕ) (hk1 : 1 ≤ k) : ℝ :=
  open Classical in
  let hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  (((dyadicProbDists (Fin (k * b) → X₁) N) ×ˢ (dyadicProbDists (Fin (k * b) → X₂) N)).image
    fun P => Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) * shortMinJ_S W hd P.1 P.2 S)).max'
    (Finset.Nonempty.image ((dyadicProbDists_nonempty _ N).product (dyadicProbDists_nonempty _ N)) _)

/-- The explicit finite rational-grid lower bound at resolution `N`: the maximum over
    `1 ≤ k ≤ N + 1` and dyadic rational distributions `(P₁, P₂)` with denominator `2 ^ N` on
    `Fin (k * b) → X_i` of the exact multi-letter ray objective at `m = k * b`. -/
noncomputable def multiLetterGridLower {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (a b : ℕ) (hab : a < b) (w₁ w₂ : ℝ) (N : ℕ) : ℝ :=
  open Classical in
  ((Finset.Icc 1 (N + 1)).attach.image fun k =>
    multiLetterGridAtK W a b hab w₁ w₂ N k.val (Finset.mem_Icc.mp k.property).1).max'
    (Finset.Nonempty.image ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, Finset.mem_attach _ _⟩ _)

/-- **Theorem 1 (Uniform Lower Semicomputability via Finite Rational Grids):**
    For every finite DM-MAC `W`, rational `α = a / b ∈ (0, 1)`, and positive weights `w₁, w₂ > 0`,
    the explicit finite rational-grid supremum `multiLetterGridLower W a b hab w₁ w₂ N` is
    monotone non-decreasing, bounded above by `partAsyncMacRayCapacity W (a / b) w₁ w₂`, and
    converges to `partAsyncMacRayCapacity W (a / b) w₁ w₂` as `N → ∞`. Consequently, rounding
    `multiLetterGridLower` down to multiples of `2⁻ᴺ` yields a monotone sequence of rationals
    converging from below to `partAsyncMacRayCapacity W (a / b) w₁ w₂`. -/
theorem theorem1_lower_semicomputable (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (a b : ℕ) (ha : 0 < a) (hab : a < b) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    Monotone (multiLetterGridLower W a b hab w₁ w₂) ∧
    (∀ N, multiLetterGridLower W a b hab w₁ w₂ N ≤ partAsyncMacRayCapacity W ((a : ℝ) / (b : ℝ)) w₁ w₂) ∧
    Filter.Tendsto (multiLetterGridLower W a b hab w₁ w₂) Filter.atTop
      (nhds (partAsyncMacRayCapacity W ((a : ℝ) / (b : ℝ)) w₁ w₂)) ∧
    ∃ q : ℕ → ℚ, Monotone q ∧
      (∀ n, (q n : ℝ) ≤ partAsyncMacRayCapacity W ((a : ℝ) / (b : ℝ)) w₁ w₂) ∧
      Filter.Tendsto (fun n => (q n : ℝ)) Filter.atTop
        (nhds (partAsyncMacRayCapacity W ((a : ℝ) / (b : ℝ)) w₁ w₂)) := by
  classical
  let c := partAsyncMacRayCapacity W ((a : ℝ) / (b : ℝ)) w₁ w₂
  have hrat_eq : c = multiLetterRay W a b ha hab w₁ w₂ :=
    theorem1_rat_ray hmc W a b ha hab hw₁ hw₂
  unfold multiLetterRay at hrat_eq
  have hmono : Monotone (multiLetterGridLower W a b hab w₁ w₂) := by
    intro N₁ N₂ hN
    unfold multiLetterGridLower
    refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hy
    have hk2 : k ∈ Finset.Icc 1 (N₂ + 1) := by
      have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨⟨k, hk2⟩, Finset.mem_attach _ _, rfl⟩))
    unfold multiLetterGridAtK
    dsimp only
    refine Finset.max'_le _ _ _ fun z hz => ?_
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hz
    have hP2 : P ∈ dyadicProbDists (Fin (k * b) → X₁) N₂ ×ˢ dyadicProbDists (Fin (k * b) → X₂) N₂ :=
      Finset.mem_product.mpr ⟨dyadicProbDists_mono _ hN (Finset.mem_product.mp hP).1,
        dyadicProbDists_mono _ hN (Finset.mem_product.mp hP).2⟩
    let hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by have := (Finset.mem_Icc.mp hk).1; omega)
    let f : ProbDist (Fin (k * b) → X₁) × ProbDist (Fin (k * b) → X₂) → ℝ := fun Q =>
      Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) * shortMinJ_S W hd Q.1 Q.2 S)
    exact Finset.le_max' _ (f P) (Finset.mem_image.mpr ⟨P, hP2, rfl⟩)
  have hle_c : ∀ N, multiLetterGridLower W a b hab w₁ w₂ N ≤ c := by
    intro N
    unfold multiLetterGridLower
    refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hy
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    unfold multiLetterGridAtK
    refine Finset.max'_le _ _ _ fun z hz => ?_
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hz
    rw [hrat_eq]
    have hlogY_nn : 0 ≤ log2 (Fintype.card Y : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := Y))) (Real.log_pos one_lt_two).le
    have hB : ∀ (k' : ℕ) (hk' : 1 ≤ k') (Q₁ : ProbDist (Fin (k' * b) → X₁)) (Q₂ : ProbDist (Fin (k' * b) → X₂)),
        Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
          (1 / (((k' * b : ℕ) : ℝ) * weightSum S w₁ w₂)) *
            shortMinJ_S W (Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < k')) Q₁ Q₂ S) ≤
        2 * log2 (Fintype.card Y : ℝ) / min w₁ w₂ := by
      intro k' hk' Q₁ Q₂
      have hle_s1 := Finset.inf'_le (f := fun S : SubsetId =>
        (1 / (((k' * b : ℕ) : ℝ) * weightSum S w₁ w₂)) *
          shortMinJ_S W (Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < k')) Q₁ Q₂ S)
        (Finset.mem_univ SubsetId.s1)
      have hJ_le : shortMinJ_S W (Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < k')) Q₁ Q₂ .s1 ≤
          2 * ((k' * b : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ) := by
        have h0' := shortJ_S_le_m_log_cardY W (Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < k'))
          Q₁ Q₂ .s1
        have hka : ((k' * b + k' * a : ℕ) : ℝ) ≤ 2 * ((k' * b : ℕ) : ℝ) := by
          have : k' * b + k' * a ≤ 2 * (k' * b) := by
            have := Nat.mul_le_mul_left k' (le_of_lt hab); omega
          exact_mod_cast this
        exact le_trans h0' (mul_le_mul_of_nonneg_right hka hlogY_nn)
      have hm_pos : (0 : ℝ) < ((k' * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      have hw1_ge : min w₁ w₂ ≤ weightSum SubsetId.s1 w₁ w₂ := by unfold weightSum rateSum; exact min_le_left _ _
      have hmin_pos : 0 < min w₁ w₂ := lt_min hw₁ hw₂
      calc _ ≤ (1 / (((k' * b : ℕ) : ℝ) * weightSum .s1 w₁ w₂)) *
              (2 * ((k' * b : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ)) :=
            le_trans hle_s1 (mul_le_mul_of_nonneg_left hJ_le (by unfold weightSum rateSum; positivity))
        _ = 2 * log2 (Fintype.card Y : ℝ) / weightSum .s1 w₁ w₂ := by field_simp [hm_pos.ne']
        _ ≤ 2 * log2 (Fintype.card Y : ℝ) / min w₁ w₂ :=
            div_le_div_of_nonneg_left (by linarith) hmin_pos hw1_ge
    refine le_csSup ⟨2 * log2 (Fintype.card Y : ℝ) / min w₁ w₂, fun r hr => ?_⟩ ⟨k, hk1, P.1, P.2, rfl⟩
    obtain ⟨k', hk', Q₁, Q₂, rfl⟩ := hr
    exact hB k' hk' Q₁ Q₂
  have htend : Filter.Tendsto (multiLetterGridLower W a b hab w₁ w₂) Filter.atTop (nhds c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hc_lt : c - ε / 2 < c := by linarith
    -- Extract a `(k, hk1, P₁, P₂)` achieving `> c - ε / 2`!
    have hex : ∃ (k : ℕ) (hk1 : 1 ≤ k) (P₁ : ProbDist (Fin (k * b) → X₁)) (P₂ : ProbDist (Fin (k * b) → X₂)),
        c - ε / 2 < Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
          (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) *
            shortMinJ_S W (Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < k)) P₁ P₂ S) := by
      by_contra hall; push Not at hall
      have hne : {R : ℝ | ∃ (k : ℕ) (hk : 1 ≤ k)
          (P₁ : ProbDist (Fin (k * b) → X₁)) (P₂ : ProbDist (Fin (k * b) → X₂)),
            R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
              (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) *
                shortMinJ_S W (Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < k)) P₁ P₂ S)}.Nonempty :=
        ⟨_, 1, le_rfl, mle2_pointMass (fun _ => Classical.arbitrary X₁),
          mle2_pointMass (fun _ => Classical.arbitrary X₂), rfl⟩
      have hsup_le : c ≤ c - ε / 2 :=
        hrat_eq.le.trans (csSup_le hne fun r ⟨k, hk1, P₁, P₂, hr⟩ => hr ▸ hall k hk1 P₁ P₂)
      linarith
    obtain ⟨k, hk1, P₁, P₂, hval_gt⟩ := hex
    let hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
    let val : ProbDist (Fin (k * b) → X₁) → ProbDist (Fin (k * b) → X₂) → ℝ := fun Q₁ Q₂ =>
      Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) * shortMinJ_S W hd Q₁ Q₂ S)
    have hval_tend : Filter.Tendsto (fun N => val (dyadicApprox P₁ N) (dyadicApprox P₂ N))
        Filter.atTop (nhds (val P₁ P₂)) := by
      have hmin_tend : ∀ S : SubsetId, Filter.Tendsto
          (fun N => (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) *
            shortMinJ_S W hd (dyadicApprox P₁ N) (dyadicApprox P₂ N) S)
          Filter.atTop (nhds ((1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) * shortMinJ_S W hd P₁ P₂ S)) := by
        intro S
        refine tendsto_const_nhds.mul ?_
        unfold shortMinJ_S
        have hpair_tend : ∀ e : Fin (k * a + 1) × Fin (k * a + 1),
            Filter.Tendsto (fun N => shortJ_S W hd (dyadicApprox P₁ N) (dyadicApprox P₂ N) S e.1.val e.2.val
              (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)) Filter.atTop
              (nhds (shortJ_S W hd P₁ P₂ S e.1.val e.2.val
                (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt))) := fun e =>
          tendsto_shortJ_S_of_pmf W hd (tendsto_dyadicApprox_pmf P₁) (tendsto_dyadicApprox_pmf P₂) S _ _ _ _
        have hinf_tend : ∀ (s : Finset (Fin (k * a + 1) × Fin (k * a + 1))) (hs : s.Nonempty),
            Filter.Tendsto (fun N => s.inf' hs (fun e => shortJ_S W hd (dyadicApprox P₁ N) (dyadicApprox P₂ N) S
              e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)))
              Filter.atTop (nhds (s.inf' hs (fun e => shortJ_S W hd P₁ P₂ S
                e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)))) := by
          intro s hs
          induction hs using Finset.Nonempty.cons_induction with
          | singleton e => simpa using hpair_tend e
          | cons e t het ht ih =>
            simp_rw [Finset.inf'_cons ht]
            exact (hpair_tend e).min ih
        exact hinf_tend Finset.univ Finset.univ_nonempty
      have hS_tend : ∀ (s : Finset SubsetId) (hs : s.Nonempty),
          Filter.Tendsto (fun N => s.inf' hs (fun S => (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) *
              shortMinJ_S W hd (dyadicApprox P₁ N) (dyadicApprox P₂ N) S))
            Filter.atTop (nhds (s.inf' hs (fun S => (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁ w₂)) *
              shortMinJ_S W hd P₁ P₂ S))) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton S => simpa using hmin_tend S
        | cons S t hSt ht ih =>
          simp_rw [Finset.inf'_cons ht]
          exact (hmin_tend S).min ih
      exact hS_tend Finset.univ Finset.univ_nonempty
    rw [Metric.tendsto_atTop] at hval_tend
    obtain ⟨N₁, hN₁⟩ := hval_tend (ε / 2) (by linarith)
    refine ⟨max N₁ k, fun N hN => ?_⟩
    have hNk : k ≤ N + 1 := by omega
    have hge : val (dyadicApprox P₁ N) (dyadicApprox P₂ N) ≤ multiLetterGridLower W a b hab w₁ w₂ N := by
      unfold multiLetterGridLower
      have hk_mem : k ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨hk1, hNk⟩
      refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨⟨k, hk_mem⟩, Finset.mem_attach _ _, rfl⟩))
      unfold multiLetterGridAtK
      dsimp only
      have hP_mem : (dyadicApprox P₁ N, dyadicApprox P₂ N) ∈
          dyadicProbDists (Fin (k * b) → X₁) N ×ˢ dyadicProbDists (Fin (k * b) → X₂) N :=
        Finset.mem_product.mpr ⟨dyadicApprox_mem P₁ N, dyadicApprox_mem P₂ N⟩
      exact Finset.le_max' _ (val (dyadicApprox P₁ N) (dyadicApprox P₂ N))
        (Finset.mem_image.mpr ⟨(dyadicApprox P₁ N, dyadicApprox P₂ N), hP_mem, rfl⟩)
    have hdist := hN₁ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq] at hdist ⊢
    have hlow : c - ε < multiLetterGridLower W a b hab w₁ w₂ N := by
      have := (abs_lt.mp hdist).1; linarith
    rw [abs_of_nonpos (by linarith [hle_c N])]; linarith
  -- Construct the monotone rational sequence `q n` directly by rounding `multiLetterGridLower` down!
  let q : ℕ → ℚ := fun n => (Int.floor (multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n) : ℚ) / (2 : ℚ) ^ n
  refine ⟨hmono, hle_c, htend, q, ?_, ?_, ?_⟩
  · refine monotone_nat_of_le_succ fun n => ?_
    dsimp only [q]
    have h2 : 2 * Int.floor (multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n) ≤
        Int.floor (multiLetterGridLower W a b hab w₁ w₂ (n + 1) * (2 : ℝ) ^ (n + 1)) := by
      rw [Int.le_floor]
      have h1 : (Int.floor (multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n) : ℝ) ≤
          multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n := Int.floor_le _
      have hm := hmono (Nat.le_succ n)
      push_cast; rw [pow_succ]
      have hmul : multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n ≤
          multiLetterGridLower W a b hab w₁ w₂ (n + 1) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      linarith
    have h2q : (2 : ℚ) * (Int.floor (multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n) : ℚ) ≤
        (Int.floor (multiLetterGridLower W a b hab w₁ w₂ (n + 1) * (2 : ℝ) ^ (n + 1)) : ℚ) := by
      exact_mod_cast h2
    have hpow : (2 : ℚ) ^ (n + 1) = (2 : ℚ) ^ n * 2 := pow_succ 2 n
    rw [div_le_div_iff₀ (by positivity) (by positivity), hpow]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    have hmul : (Int.floor (multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n) : ℚ) * ((2 : ℚ) ^ n * 2) =
        (2 : ℚ) * (Int.floor (multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n) : ℚ) * (2 : ℚ) ^ n := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right h2q hpos.le
  · intro n; dsimp only [q]; push_cast
    have hle1 : (Int.floor (multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤
        multiLetterGridLower W a b hab w₁ w₂ n := by
      rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
    exact le_trans hle1 (hle_c n)
  · rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := htend (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hle1 : (q n : ℝ) ≤ multiLetterGridLower W a b hab w₁ w₂ n := by
      dsimp only [q]; push_cast; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
    have hgt1 : multiLetterGridLower W a b hab w₁ w₂ n - 1 / (2 : ℝ) ^ n < (q n : ℝ) := by
      dsimp only [q]; push_cast
      have h1 := Int.sub_one_lt_floor (multiLetterGridLower W a b hab w₁ w₂ n * (2 : ℝ) ^ n)
      rw [lt_div_iff₀ (by positivity)]; field_simp; linarith
    have hd1 := hN₁ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq] at hd1 ⊢
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have h1n : 1 / (2 : ℝ) ^ n < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 2 / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      have := (div_lt_iff₀ hε).mp hN'
      have hlt : (n : ℝ) * (ε / 2) < (2 : ℝ) ^ n * (ε / 2) := mul_lt_mul_of_pos_right h2n (by linarith)
      linarith
    have hlow : c - ε / 2 < multiLetterGridLower W a b hab w₁ w₂ n := by
      have := (abs_lt.mp hd1).1; linarith
    rw [abs_of_nonpos (by linarith [hle_c n])]; linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

