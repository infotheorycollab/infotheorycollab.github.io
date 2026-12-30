import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.PhaseConverse
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterConverse
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RankOneAndCrossing
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.SeparateConcavity
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.FiveIntervalMI
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.StepProfiles
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.WeakStarCompact
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.XorFormulas

/-!
# Theorem 2: Computable Phase-Profile Bound, `α Δ(W)` Sandwich, and Rank-`≤ 1` Exactness

Proves all three parts of Theorem 2 (`thm:profile-bound`):
1. `theorem2_upper_bound_rat` & `theorem2_upper_bound`: for any finite DM-MAC `W`, `α ∈ (0, 1)`,
   `w₁, w₂ > 0`, every infinite-window achievable ray rate satisfies
   `R ≤ profileUpperBound W α w₁ w₂`.
2. `theorem2_lower_bound_multiletter`: for any `R ≥ 0` with
   `R < profileUpperBound W α w₁ w₂ - α * condDepParam W / min w₁ w₂`,
   `(w₁ * R, w₂ * R) ∈ multiLetterRegion W α`.
3. `theorem2_rank_le_one_exact`: whenever every output slice `M_y` has `rank ≤ 1` (equivalently
   `condDepParam W = 0`), the lower and upper bounds coincide identically:
   `profileUpperBound W α w₁ w₂` equals the ray capacity of `multiLetterRegion W α` and of
   `IsPartAsyncMacInfAchievable W α`.
-/

open scoped BigOperators
open MeasureTheory Filter Topology
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### Helper: `five_interval_lower_any` for Arbitrary Delay Pair `(e₁, e₂)` -/

/-- Five-interval lower bound for `e₂ ≤ e₁`:
    `∑ k, f_S(p_{(k + m - s) % m}, q_k) - (e₁ - e₂) * Δ(W) ≤ shortJ_S`. -/
theorem five_interval_lower_ge [Nonempty X₁] [Nonempty X₂] (W : MACChannel X₁ X₂ Y)
    {m d_m : ℕ} (hd : d_m < m) (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂)
    (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) (hle : e₂ ≤ e₁) :
    (∑ k : Fin m, macF_S W S (p ⟨(k.val + m - (e₁ - e₂)) % m, Nat.mod_lt _ (by omega)⟩) (q k)) -
      ((e₁ - e₂ : ℕ) : ℝ) * condDepParam W ≤
    shortJ_S W hd (prodBlockDist p) (prodBlockDist q) S e₁ e₂ he₁ he₂ := by
  rw [five_interval_exact_ge W hd p q S e₁ e₂ he₁ he₂ hle]
  have hsum : ∑ k : Fin (e₁ - e₂), macCondDep W (p ⟨m - (e₁ - e₂) + k.val, by omega⟩) (q ⟨k.val, by omega⟩) ≤
      ((e₁ - e₂ : ℕ) : ℝ) * condDepParam W := by
    calc _ ≤ ∑ _k : Fin (e₁ - e₂), condDepParam W :=
            Finset.sum_le_sum fun k _ => macCondDep_le_condDepParam W _ _
      _ = ((e₁ - e₂ : ℕ) : ℝ) * condDepParam W := by simp
  linarith

private lemma intervalIntegrable_of_meas_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hC : ∀ t, ‖f t‖ ≤ C) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  (IntegrableOn.of_bound (s := Set.uIcc a b) measure_Icc_lt_top hf.aestronglyMeasurable C
    (MeasureTheory.ae_of_all _ hC)).intervalIntegrable

private lemma periodic_integral_shift {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hm : Measurable f) {C : ℝ} (hb : ∀ t, ‖f t‖ ≤ C) (δ : ℝ) :
    ∫ t in (0 : ℝ)..1, f (t + δ) = ∫ t in (0 : ℝ)..1, f t := by
  let r : ℝ := Int.fract δ
  have hr_eq : ∀ t : ℝ, f (t + δ) = f (t + r) := fun t => by
    have : t + δ = (t + r) + (Int.floor δ : ℤ) • (1 : ℝ) := by
      dsimp [r]; rw [zsmul_eq_mul, mul_one, Int.fract]; ring
    rw [this, hper.zsmul (Int.floor δ)]
  have hint_any : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v =>
    intervalIntegrable_of_meas_bounded hm hb
  calc ∫ t in (0 : ℝ)..1, f (t + δ)
      = ∫ t in (0 : ℝ)..1, f (t + r) := by simp_rw [hr_eq]
    _ = ∫ x in (0 + r)..(1 + r), f x := intervalIntegral.integral_comp_add_right f r
    _ = (∫ x in r..1, f x) + ∫ x in (1 : ℝ)..(1 + r), f x := by
        rw [zero_add]; exact (intervalIntegral.integral_add_adjacent_intervals (hint_any r 1) (hint_any 1 (1 + r))).symm
    _ = (∫ x in r..1, f x) + ∫ y in (0 : ℝ)..r, f y := by
        congr 1
        have h1 : ∫ y in (0 : ℝ)..r, f (y + 1) = ∫ x in (0 + 1)..(r + 1), f x :=
          intervalIntegral.integral_comp_add_right f 1
        have hper_fun : (fun y => f (y + 1)) = f := funext hper
        rw [hper_fun, zero_add, add_comm r 1] at h1
        exact h1.symm
    _ = (∫ y in (0 : ℝ)..r, f y) + ∫ x in r..1, f x := add_comm _ _
    _ = ∫ x in (0 : ℝ)..1, f x := intervalIntegral.integral_add_adjacent_intervals (hint_any 0 r) (hint_any r 1)

private lemma emod_toNat_lt {m : ℕ} (hm : 0 < m) (z : ℤ) : Int.toNat (z % (m : ℤ)) < m := by
  have h1 := Int.emod_lt_of_pos z (by exact_mod_cast hm : (0 : ℤ) < m)
  have h2 := Int.emod_nonneg z (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0)
  omega

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b := fun t ht => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i u hi ih =>
      have h1 : (fun x => ∑ j ∈ insert i u, f j x) = fun x => f i x + ∑ j ∈ u, f j x := by
        funext x; exact Finset.sum_insert hi
      rw [h1]
      exact (ht i (Finset.mem_insert_self i u)).add (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [hsum, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (hsum_int s (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      Finset.sum_insert hi, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Unified five-interval lower bound for ANY `(e₁, e₂) ∈ {0, ..., d_m}²` in terms of
    `profileIntegral W S (stepPhaseProfile p) (stepPhaseProfile q) ((e₁ - e₂) / m)`:
    `profileIntegral ... ((e₁ - e₂ : ℤ) / m) - (d_m / m) * Δ(W) ≤ (1 / m) * shortJ_S`. -/
theorem five_interval_lower_step [Nonempty X₁] [Nonempty X₂] (W : MACChannel X₁ X₂ Y)
    {m d_m : ℕ} (hd : d_m < m) (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂)
    (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) :
    have hm : 0 < m := by omega
    profileIntegral W S (stepPhaseProfile hm p) (stepPhaseProfile hm q)
      (((e₁ : ℤ) - (e₂ : ℤ) : ℝ) / (m : ℝ)) - ((d_m : ℝ) / (m : ℝ)) * condDepParam W ≤
    (1 / (m : ℝ)) * shortJ_S W hd (prodBlockDist p) (prodBlockDist q) S e₁ e₂ he₁ he₂ := by
  intro hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hΔ_nn : 0 ≤ condDepParam W := condDepParam_nonneg W
  have haff := stepPhaseProfile_integral_affine W S hm p q ((e₁ : ℤ) - (e₂ : ℤ)) (θ := 0) le_rfl zero_le_one
  simp only [add_zero, sub_zero, one_mul, zero_mul, Int.cast_sub, Int.cast_natCast] at haff
  simp only [Int.cast_natCast]
  rw [haff]
  by_cases hle : e₁ ≤ e₂
  · have hlow := five_interval_lower_le W hd p q S e₁ e₂ he₁ he₂ hle
    have hsum_eq : ∑ j : Fin m,
        macF_S W S (p j) (q ⟨Int.toNat (((j.val : ℤ) + ((e₁ : ℤ) - (e₂ : ℤ))) % (m : ℤ)), emod_toNat_lt hm _⟩) =
        ∑ k : Fin m, macF_S W S (p k) (q ⟨(k.val + m - (e₂ - e₁)) % m, Nat.mod_lt _ hm⟩) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; apply Fin.ext; dsimp only
      have hnn := Int.emod_nonneg ((j.val : ℤ) + ((e₁ : ℤ) - (e₂ : ℤ))) (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0)
      have hmod_eq : (((j.val : ℤ) + ((e₁ : ℤ) - (e₂ : ℤ))) % (m : ℤ)) =
          (((j.val + m - (e₂ - e₁)) % m : ℕ) : ℤ) := by
        rw [Int.natCast_emod]
        have heq : ((j.val + m - (e₂ - e₁) : ℕ) : ℤ) = (j.val : ℤ) + ((e₁ : ℤ) - (e₂ : ℤ)) + (m : ℤ) := by omega
        rw [heq, Int.add_emod_right]
      omega
    rw [hsum_eq]
    have hdm : ((e₂ - e₁ : ℕ) : ℝ) ≤ (d_m : ℝ) := by exact_mod_cast (by omega : e₂ - e₁ ≤ d_m)
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    have hdiff : ((e₂ - e₁ : ℕ) : ℝ) * condDepParam W ≤ (d_m : ℝ) * condDepParam W :=
      mul_le_mul_of_nonneg_right hdm hΔ_nn
    have h1 : (1 / (m : ℝ)) * (((e₂ - e₁ : ℕ) : ℝ) * condDepParam W) ≤ ((d_m : ℝ) / (m : ℝ)) * condDepParam W := by
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hdiff hm_pos.le
    linarith [mul_sub (1 / (m : ℝ)) (∑ k : Fin m, macF_S W S (p k) (q ⟨(k.val + m - (e₂ - e₁)) % m, Nat.mod_lt _ hm⟩))
      (((e₂ - e₁ : ℕ) : ℝ) * condDepParam W)]
  · push_neg at hle
    have hlow := five_interval_lower_ge W hd p q S e₁ e₂ he₁ he₂ (le_of_lt hle)
    -- Reindex `∑ j, f_S(p_j, q_{(j + s) mod m}) = ∑ k, f_S(p_{(k + m - s) mod m}, q_k)`!
    let s := e₁ - e₂
    have hs_lt : s < m := by dsimp [s]; omega
    let eShift : Fin m ≃ Fin m :=
      { toFun := fun j => ⟨(j.val + s) % m, Nat.mod_lt _ hm⟩
        invFun := fun k => ⟨(k.val + m - s) % m, Nat.mod_lt _ hm⟩
        left_inv := fun j => by
          apply Fin.ext; dsimp only
          have hj := j.isLt
          by_cases h1 : j.val + s < m
          · rw [Nat.mod_eq_of_lt h1]
            have : j.val + s + m - s = j.val + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have h2 : (j.val + s) % m = j.val + s - m := by
              calc (j.val + s) % m = ((j.val + s - m) + m) % m := by congr 1; omega
                _ = (j.val + s - m) % m := Nat.add_mod_right _ _
                _ = j.val + s - m := Nat.mod_eq_of_lt (by omega)
            rw [h2]; have h4 : j.val + s - m + m - s = j.val := by omega
            rw [h4, Nat.mod_eq_of_lt hj]
        right_inv := fun k => by
          apply Fin.ext; dsimp only
          have hk := k.isLt
          by_cases h1 : s ≤ k.val
          · have h2 : (k.val + m - s) % m = k.val - s := by
              calc (k.val + m - s) % m = ((k.val - s) + m) % m := by congr 1; omega
                _ = (k.val - s) % m := Nat.add_mod_right _ _
                _ = k.val - s := Nat.mod_eq_of_lt (by omega)
            rw [h2, Nat.sub_add_cancel h1, Nat.mod_eq_of_lt hk]
          · have hlt : k.val + m - s < m := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have h4 : k.val + m - s + s = k.val + m := by omega
            rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt hk] }
    have hsum_eq : ∑ j : Fin m,
        macF_S W S (p j) (q ⟨Int.toNat (((j.val : ℤ) + ((e₁ : ℤ) - (e₂ : ℤ))) % (m : ℤ)), emod_toNat_lt hm _⟩) =
        ∑ k : Fin m, macF_S W S (p ⟨(k.val + m - s) % m, Nat.mod_lt _ hm⟩) (q k) := by
      refine Fintype.sum_equiv eShift _ _ fun j => ?_
      have hidx_eq : (⟨((eShift j).val + m - s) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := eShift.left_inv j
      have hidx2 : (⟨Int.toNat (((j.val : ℤ) + ((e₁ : ℤ) - (e₂ : ℤ))) % (m : ℤ)), emod_toNat_lt hm _⟩ : Fin m) = eShift j := by
        apply Fin.ext; dsimp only [eShift, s]
        have hnn := Int.emod_nonneg ((j.val : ℤ) + ((e₁ : ℤ) - (e₂ : ℤ))) (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0)
        have hmod_eq : (((j.val : ℤ) + ((e₁ : ℤ) - (e₂ : ℤ))) % (m : ℤ)) =
            (((j.val + (e₁ - e₂)) % m : ℕ) : ℤ) := by
          rw [Int.natCast_emod]
          have : ((j.val + (e₁ - e₂) : ℕ) : ℤ) = (j.val : ℤ) + ((e₁ : ℤ) - (e₂ : ℤ)) := by omega
          rw [this]
        rw [hmod_eq, Int.toNat_natCast]; rfl
      rw [hidx_eq, hidx2]
    rw [hsum_eq]
    have hdm : ((e₁ - e₂ : ℕ) : ℝ) ≤ (d_m : ℝ) := by exact_mod_cast (by omega : e₁ - e₂ ≤ d_m)
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    have hdiff : ((e₁ - e₂ : ℕ) : ℝ) * condDepParam W ≤ (d_m : ℝ) * condDepParam W :=
      mul_le_mul_of_nonneg_right hdm hΔ_nn
    have h1 : (1 / (m : ℝ)) * (((e₁ - e₂ : ℕ) : ℝ) * condDepParam W) ≤ ((d_m : ℝ) / (m : ℝ)) * condDepParam W := by
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hdiff hm_pos.le
    linarith [mul_sub (1 / (m : ℝ)) (∑ k : Fin m, macF_S W S (p ⟨(k.val + m - s) % m, Nat.mod_lt _ hm⟩) (q k))
      (((e₁ - e₂ : ℕ) : ℝ) * condDepParam W)]

/-! ### Helper: `profileUpperBound` Bounded Above -/

lemma macF_S_le_log2_card [Nonempty Y] (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : ProbDist X₁) (q : ProbDist X₂) :
    macF_S W S p q ≤ log2 (Fintype.card Y : ℝ) := by
  let J := W.joint (p.prod q)
  have hY : shannonEntropy J.snd ≤ log2 (Fintype.card Y : ℝ) := shannonEntropy_le_log2_card J.snd
  cases S with
  | s1 =>
    dsimp only [macF_S, condMutualInfo]
    have h1 : shannonEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))) ≤
        shannonEntropy (J.map (fun t => (t.1.1, t.2, t.1.2))) := shannonEntropy_map_le _ _
    have h2 := mutualInfo_nonneg ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2)))
    unfold mutualInfo at h2
    have hfst : ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))).fst = J.snd := by
      rw [← probDist_map_fst, map_comp_eq, map_comp_eq, ← probDist_map_snd]; rfl
    have hsnd : ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))).snd =
        (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) := by
      rw [← probDist_map_snd, map_comp_eq]; rfl
    rw [hfst, hsnd] at h2; linarith
  | s2 =>
    dsimp only [macF_S, condMutualInfo]
    have h1 : shannonEntropy ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2))) ≤
        shannonEntropy (J.map (fun t => (t.1.2, t.2, t.1.1))) := shannonEntropy_map_le _ _
    have h2 := mutualInfo_nonneg ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2)))
    unfold mutualInfo at h2
    have hfst : ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2))).fst = J.snd := by
      rw [← probDist_map_fst, map_comp_eq, map_comp_eq, ← probDist_map_snd]; rfl
    have hsnd : ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2))).snd =
        (J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => t.2.2) := by
      rw [← probDist_map_snd, map_comp_eq]; rfl
    rw [hfst, hsnd] at h2; linarith
  | s12 =>
    dsimp only [macF_S, mutualInfo]
    have h1 : shannonEntropy J.fst ≤ shannonEntropy J := by
      rw [← probDist_map_fst]; exact shannonEntropy_map_le _ _
    linarith

lemma macF_S_nonneg (W : MACChannel X₁ X₂ Y) (S : SubsetId) (p : ProbDist X₁) (q : ProbDist X₂) :
    0 ≤ macF_S W S p q := by
  cases S with
  | s1 => exact condMutualInfo_nonneg _
  | s2 => exact condMutualInfo_nonneg _
  | s12 => exact mutualInfo_nonneg _

lemma profileUpperBound_bddAbove [Nonempty Y] (W : MACChannel X₁ X₂ Y) {α w₁ w₂ : ℝ}
    (hα0 : 0 < α) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    BddAbove { R : ℝ | ∃ (p : PhaseProfile X₁) (q : PhaseProfile X₂),
      R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ }) } := by
  refine ⟨log2 (Fintype.card Y : ℝ) / w₁, ?_⟩
  rintro _ ⟨p, q, rfl⟩
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s1)) ?_
  have hbdd : BddBelow { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum .s1 w₁ w₂) * profileIntegral W .s1 p q δ } := by
    refine ⟨0, ?_⟩; rintro _ ⟨δ, _, rfl⟩
    have hw : weightSum .s1 w₁ w₂ = w₁ := rfl
    rw [hw]; exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun t _ => macF_S_nonneg W .s1 _ _)
  refine le_trans (csInf_le hbdd ⟨0, by simp [hα0.le], rfl⟩) ?_
  have hw : weightSum .s1 w₁ w₂ = w₁ := rfl
  rw [hw, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hw₁.le
  unfold profileIntegral
  by_cases hint : IntervalIntegrable (fun t => macF_S W .s1 (p.val t) (q.val (t + 0))) volume 0 1
  · calc ∫ t in (0 : ℝ)..1, macF_S W .s1 (p.val t) (q.val (t + 0))
        ≤ ∫ _t in (0 : ℝ)..1, log2 (Fintype.card Y : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const fun t _ => macF_S_le_log2_card W .s1 _ _
      _ = log2 (Fintype.card Y : ℝ) := by simp
  · rw [intervalIntegral.integral_undef hint]
    unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (Real.log_pos (by norm_num)).le

/-! ### Theorem 2(1) Upper Bound (Rational `α = a / b`) -/

set_option maxHeartbeats 600000 in
/-- Theorem 2(1) upper bound for rational `α = a / b ∈ (0, 1)`:
    every infinite-window achievable ray rate `(w₁ * R, w₂ * R)` satisfies
    `R ≤ profileUpperBound W (a / b) w₁ w₂`. -/
theorem theorem2_upper_bound_rat [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {w₁ w₂ R : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hach : IsPartAsyncMacInfAchievable W ((a : ℝ) / (b : ℝ)) (w₁ * R) (w₂ * R)) :
    R ≤ profileUpperBound W ((a : ℝ) / (b : ℝ)) w₁ w₂ := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hα0 : 0 < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) hb_pos
  apply le_of_forall_pos_le_add; intro ε hε
  -- Pick small `ε₀ > 0` and large multiple `n = k * b` so `d = k * a` satisfies `d / n = a / b`!
  let wmin := min w₁ w₂
  have hwmin : 0 < wmin := lt_min hw₁ hw₂
  let Rmax := max 1 (|R|)
  have hRmax : 0 < Rmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε₀ : ℝ := min (1 / 2) (ε * wmin / (4 * (w₁ + w₂) * Rmax))
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  obtain ⟨N₀, _, hN₀⟩ := hach.2.2 ε₀ hε₀
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max (N₀ : ℝ) 1) (4 / (ε * wmin)))
  let n := (k + 1) * b
  let d := (k + 1) * a
  have hn_ge : N₀ ≤ n := by
    have h1 : (N₀ : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have h2 : N₀ < k := by exact_mod_cast h1
    have hb1 : 1 ≤ b := by omega
    calc N₀ ≤ k + 1 := by omega
      _ ≤ (k + 1) * b := Nat.le_mul_of_pos_right _ hb1
  have hn_pos : 0 < n := Nat.mul_pos (Nat.succ_pos k) (by omega)
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hd_eq : Nat.floor (((a : ℝ) / (b : ℝ)) * (n : ℝ)) = d := by
    have heq : ((a : ℝ) / (b : ℝ)) * (n : ℝ) = (d : ℝ) := by
      dsimp [n, d]; push_cast; field_simp [hb_pos.ne']
    rw [heq, Nat.floor_natCast]
  have hd_lt : d < n := Nat.mul_lt_mul_of_pos_left hab (Nat.succ_pos k)
  obtain ⟨enc₁, enc₂, hdec⟩ := hN₀ n hn_ge
  let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (w₁ * R))))
  let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (w₂ * R))))
  have hM₁ : 0 < M₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₂ : 0 < M₂ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  let p_disc : Fin n → ProbDist X₁ := fun j => (ProbDist.uniform (α := Fin M₁)).map (fun m => enc₁ m j)
  let q_disc : Fin n → ProbDist X₂ := fun j => (ProbDist.uniform (α := Fin M₂)).map (fun m => enc₂ m j)
  let p := stepPhaseProfile hn_pos p_disc
  let q := stepPhaseProfile hn_pos q_disc
  -- By Lemma 2 (`PhaseConverse.lean`), for every integer shift `|s| ≤ d` and every `S`:
  -- `(1 - ε₀) * (log2 M_S) - 1 ≤ ∑ j, f_S(p_j, q_{(j + s) mod n})`!
  -- Wait: for `s ∈ [-d, d]`, choose `(d₁, d₂) = (s, 0)` if `s ≥ 0` else `(0, -s)`, so `d₁, d₂ ≤ d` and `d₁ - d₂ = s`!
  have hdisc_bound : ∀ (S : SubsetId) (s : ℤ), -(d : ℤ) ≤ s → s ≤ (d : ℤ) →
      R - ε ≤ (1 / weightSum S w₁ w₂) * ((1 / (n : ℝ)) * ∑ j : Fin n,
        macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn_pos : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
          omega⟩)) := by
    intro S s hs1 hs2
    let d₁ : ℕ := if 0 ≤ s then Int.toNat s else 0
    let d₂ : ℕ := if 0 ≤ s then 0 else Int.toNat (-s)
    have hd₁ : d₁ ≤ d := by dsimp [d₁]; split_ifs <;> omega
    have hd₂ : d₂ ≤ d := by dsimp [d₂]; split_ifs <;> omega
    have hdiff_s : (d₁ : ℤ) - (d₂ : ℤ) = s := by dsimp [d₁, d₂]; split_ifs <;> omega
    -- Apply `lemma2_phase_converse_s1`, `_s2`, `_s12_multi` from `PhaseConverse.lean`!
    -- Wait: let's check the exact error hypothesis `hdec` gives:
    -- `∀ B ≥ 1, ∀ d₁ d₂ ≤ d, ∃ decB, multiBlockInformedAvgError W hd_lt enc₁ enc₂ decB d₁ d₂ ≤ ε₀`!
    have hlogM₁ : (n : ℝ) * (w₁ * R) - 1 ≤ log2 (M₁ : ℝ) := by
      by_cases hR1 : w₁ * R ≤ 0
      · have hM1_ge : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
        have h0 : 0 ≤ log2 (M₁ : ℝ) := by unfold log2; exact div_nonneg (Real.log_nonneg hM1_ge) (Real.log_pos (by norm_num)).le
        nlinarith
      · push_neg at hR1
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (w₁ * R)) := Real.one_le_rpow (by norm_num) (by positivity)
        have hfl_ge : (2 : ℝ) ^ ((n : ℝ) * (w₁ * R)) / 2 ≤ (M₁ : ℝ) := by
          have h1 : (2 : ℝ) ^ ((n : ℝ) * (w₁ * R)) - 1 ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (w₁ * R))) : ℝ) := by
            linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * (w₁ * R)))]
          have h2 : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (w₁ * R))) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right 1 _
          have h3 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
          by_cases h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (w₁ * R))
          · linarith
          · linarith
        have hlog := Real.log_le_log (by positivity) hfl_ge
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2
        rw [le_div_iff₀ hlog2]
        have hlhs : Real.log ((2 : ℝ) ^ ((n : ℝ) * (w₁ * R)) / 2) = ((n : ℝ) * (w₁ * R) - 1) * Real.log 2 := by
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)]; ring
        linarith
    have hlogM₂ : (n : ℝ) * (w₂ * R) - 1 ≤ log2 (M₂ : ℝ) := by
      by_cases hR2 : w₂ * R ≤ 0
      · have hM2_ge : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂
        have h0 : 0 ≤ log2 (M₂ : ℝ) := by unfold log2; exact div_nonneg (Real.log_nonneg hM2_ge) (Real.log_pos (by norm_num)).le
        nlinarith
      · push_neg at hR2
        have hfl_ge : (2 : ℝ) ^ ((n : ℝ) * (w₂ * R)) / 2 ≤ (M₂ : ℝ) := by
          have h1 : (2 : ℝ) ^ ((n : ℝ) * (w₂ * R)) - 1 ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (w₂ * R))) : ℝ) := by
            linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * (w₂ * R)))]
          have h2 : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (w₂ * R))) : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast le_max_right 1 _
          have h3 : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂
          by_cases h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (w₂ * R)) <;> linarith
        have hlog := Real.log_le_log (by positivity) hfl_ge
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2
        rw [le_div_iff₀ hlog2]
        have hlhs : Real.log ((2 : ℝ) ^ ((n : ℝ) * (w₂ * R)) / 2) = ((n : ℝ) * (w₂ * R) - 1) * Real.log 2 := by
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)]; ring
        linarith
    -- Use `B = 1` for `S = .s1, .s2` and `B → ∞` for `S = .s12` via `PhaseConverse.lean`!
    have hsum_ge : (1 - ε₀) * ((n : ℝ) * weightSum S w₁ w₂ * R - 2) - 1 ≤
        ∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), emod_toNat_lt hn_pos _⟩) := by
      have hphase_eq : ∀ j : Fin n,
          (⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), emod_toNat_lt hn_pos _⟩ : Fin n) =
          ⟨Int.toNat (((j.val : ℤ) + ((d₁ : ℤ) - (d₂ : ℤ))) % (n : ℤ)), emod_toNat_lt hn_pos _⟩ := fun j => by
        apply Fin.ext; dsimp only; rw [hdiff_s]
      -- Note: for `S = .s1, .s2`, take `B = 1` in `hdec`: `multiBlockInformedAvgError` at `B = 1`
      -- is literally `macPartAsyncAvgError` (with `dec1`), so `lemma2_phase_converse_s1`/`_s2` apply!
      -- For `S = .s12`, `lemma2_phase_converse_s12_multi` applies for every `B ≥ 1`, and letting `B → ∞`
      -- kills `d * log2 |Y| / B`!
      have hd_eq' : d₁ ≤ Nat.floor (((a : ℝ) / (b : ℝ)) * (n : ℝ)) ∧ d₂ ≤ Nat.floor (((a : ℝ) / (b : ℝ)) * (n : ℝ)) := by
        rw [hd_eq]; exact ⟨hd₁, hd₂⟩
      have hper_fano : (1 - ε₀) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
          ∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + ((d₁ : ℤ) - (d₂ : ℤ))) % (n : ℤ)), emod_toNat_lt hn_pos _⟩) := by
        have hdec_all : ∀ B : ℕ, 1 ≤ B →
            ∃ dec : Fin B → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → (Fin (B * n + d) → Y) → Fin M₁ × Fin M₂,
              ∀ blk : Fin B, multiBlockInformedAvgError W hd_lt enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ blk ≤ ε₀ := by
          intro B hB
          have hd_min : min (Nat.floor (((a : ℝ) / (b : ℝ)) * (n : ℝ))) (n - 1) = d := by
            rw [hd_eq]; omega
          have hd1_m : d₁ ≤ min (Nat.floor (((a : ℝ) / (b : ℝ)) * (n : ℝ))) (n - 1) := by rw [hd_min]; exact hd₁
          have hd2_m : d₂ ≤ min (Nat.floor (((a : ℝ) / (b : ℝ)) * (n : ℝ))) (n - 1) := by rw [hd_min]; exact hd₂
          obtain ⟨dec, hdec_err⟩ := hdec B hB d₁ d₂ hd1_m hd2_m
          have hcast : ∀ (d' : ℕ) (heq : d' = d) (hd' : d' < n) (hd1' : d₁ ≤ d') (hd2' : d₂ ≤ d'),
              (∃ dec' : Fin B → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → (Fin (B * n + d') → Y) → Fin M₁ × Fin M₂,
                ∀ blk : Fin B, multiBlockInformedAvgError W hd' enc₁ enc₂ dec' d₁ d₂ hd1' hd2' blk ≤ ε₀) →
              ∃ dec : Fin B → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → (Fin (B * n + d) → Y) → Fin M₁ × Fin M₂,
                ∀ blk : Fin B, multiBlockInformedAvgError W hd_lt enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ blk ≤ ε₀ := by
            rintro d' rfl _ _ _ h; exact h
          exact hcast _ hd_min (by omega) hd1_m hd2_m ⟨dec, hdec_err⟩
        have hinf := lemma2_phase_converse_inf W hd_lt hM₁ hM₂ enc₁ enc₂ d₁ d₂ hd₁ hd₂ hε₀.le
          (by linarith [min_le_left (1 / 2) (ε * wmin / (4 * (w₁ + w₂) * Rmax))]) hdec_all S
        refine le_trans hinf (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        have hidx : (⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨Int.toNat (((j.val : ℤ) + ((d₁ : ℤ) - (d₂ : ℤ))) % (n : ℤ)), emod_toNat_lt hn_pos _⟩ := by
          apply Fin.ext; dsimp only
          have hnn := Int.emod_nonneg ((j.val : ℤ) + ((d₁ : ℤ) - (d₂ : ℤ))) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
          have hmod_eq : (((j.val : ℤ) + ((d₁ : ℤ) - (d₂ : ℤ))) % (n : ℤ)) =
              (((j.val + d₁ + n - d₂) % n : ℕ) : ℤ) := by
            rw [Int.natCast_emod]
            have heq : ((j.val + d₁ + n - d₂ : ℕ) : ℤ) = (j.val : ℤ) + ((d₁ : ℤ) - (d₂ : ℤ)) + (n : ℤ) := by omega
            rw [heq, Int.add_emod_right]
          omega
        rw [hidx]; rfl
      have hrew : ∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), emod_toNat_lt hn_pos _⟩) =
          ∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + ((d₁ : ℤ) - (d₂ : ℤ))) % (n : ℤ)), emod_toNat_lt hn_pos _⟩) :=
        Finset.sum_congr rfl fun j _ => by rw [hphase_eq j]
      rw [hrew]
      have h1e0 : 0 ≤ 1 - ε₀ := by linarith [min_le_left (1 / 2) (ε * wmin / (4 * (w₁ + w₂) * Rmax))]
      cases S with
      | s1 =>
        dsimp only [rateSum] at hper_fano
        have hw : weightSum .s1 w₁ w₂ = w₁ := rfl; rw [hw]
        nlinarith [hper_fano, hlogM₁]
      | s2 =>
        dsimp only [rateSum] at hper_fano
        have hw : weightSum .s2 w₁ w₂ = w₂ := rfl; rw [hw]
        nlinarith [hper_fano, hlogM₂]
      | s12 =>
        dsimp only [rateSum] at hper_fano
        have hw : weightSum .s12 w₁ w₂ = w₁ + w₂ := rfl; rw [hw]
        nlinarith [hper_fano, hlogM₁, hlogM₂]
    -- Divide by `n * weightSum S w₁ w₂` and simplify using `ε₀` and `n > 4 / (ε * wmin)`!
    have hwS : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
    have hwS_ge : wmin ≤ weightSum S w₁ w₂ := by
      cases S <;> dsimp [weightSum, rateSum, wmin]
      · exact min_le_left _ _
      · exact min_le_right _ _
      · linarith [min_le_left w₁ w₂]
    have hwS_le : weightSum S w₁ w₂ ≤ w₁ + w₂ := by
      cases S <;> dsimp [weightSum, rateSum] <;> linarith
    have hε0_R : ε₀ * |R| ≤ ε / 4 := by
      have h1 : ε₀ ≤ ε * wmin / (4 * (w₁ + w₂) * Rmax) := min_le_right _ _
      have h2 : |R| ≤ Rmax := le_max_right _ _
      have h3 : wmin ≤ w₁ + w₂ := by linarith [min_le_left w₁ w₂]
      have h4 : ε₀ * Rmax ≤ ε / 4 := by
        have := mul_le_mul_of_nonneg_right h1 hRmax.le
        have hring : ε * wmin / (4 * (w₁ + w₂) * Rmax) * Rmax = (ε / 4) * (wmin / (w₁ + w₂)) := by
          field_simp [hRmax.ne', (by linarith : w₁ + w₂ ≠ 0)]
        rw [hring] at this
        have hratio : wmin / (w₁ + w₂) ≤ 1 := (div_le_one (by linarith)).mpr h3
        nlinarith
      nlinarith [abs_nonneg R]
    have h3n : 3 / ((n : ℝ) * weightSum S w₁ w₂) ≤ 3 * ε / 4 := by
      have hk_gt : 4 / (ε * wmin) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
      have hn_gt : 4 / (ε * wmin) < (n : ℝ) := by
        have h1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        have h2 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by dsimp [n]; rw [Nat.cast_mul]; exact le_mul_of_one_le_right (by positivity) hb1
        linarith
      have h4lt : 4 < (n : ℝ) * (ε * wmin) := by
        have := (div_lt_iff₀ (by positivity : 0 < ε * wmin)).mp hn_gt; linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hsum_ge (by positivity : 0 ≤ (n : ℝ) * weightSum S w₁ w₂)
    have hrhs_eq : (∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), emod_toNat_lt hn_pos _⟩)) /
        ((n : ℝ) * weightSum S w₁ w₂) =
        (1 / weightSum S w₁ w₂) * ((1 / (n : ℝ)) * ∑ j : Fin n,
          macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), emod_toNat_lt hn_pos _⟩)) := by ring
    rw [hrhs_eq] at hdiv
    have hlhs_ge : R - ε ≤ ((1 - ε₀) * ((n : ℝ) * weightSum S w₁ w₂ * R - 2) - 1) / ((n : ℝ) * weightSum S w₁ w₂) := by
      have heq : ((1 - ε₀) * ((n : ℝ) * weightSum S w₁ w₂ * R - 2) - 1) / ((n : ℝ) * weightSum S w₁ w₂) =
          (1 - ε₀) * R - (3 - 2 * ε₀) / ((n : ℝ) * weightSum S w₁ w₂) := by
        field_simp [hn_posR.ne', hwS.ne']; ring
      rw [heq]
      have h1 : -ε₀ * R ≥ -(ε / 4) := by
        have := mul_le_mul_of_nonneg_left (le_abs_self R) hε₀.le
        linarith
      have h2 : (3 - 2 * ε₀) / ((n : ℝ) * weightSum S w₁ w₂) ≤ 3 / ((n : ℝ) * weightSum S w₁ w₂) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    linarith
  -- By affine interpolation (`stepPhaseProfile_integral_affine`), for EVERY `|δ| ≤ a / b = d / n` and EVERY `S`:
  -- `R - ε ≤ (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ`!
  have hprof_ge : R - ε ≤ Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ (a : ℝ) / (b : ℝ) ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ }) := by
    apply Finset.le_inf'; intro S _
    apply le_csInf
    · exact ⟨_, 0, by simp [hα0.le], rfl⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      have hdn : (d : ℝ) / (n : ℝ) = (a : ℝ) / (b : ℝ) := by
        dsimp [d, n]; push_cast; field_simp [hb_pos.ne', (Nat.cast_pos.mpr (Nat.succ_pos k)).ne']
      rw [← hdn] at hδ
      by_cases htop : δ = (d : ℝ) / (n : ℝ)
      · rw [htop]
        have haff := stepPhaseProfile_integral_affine W S hn_pos p_disc q_disc (d : ℤ) (θ := 0) le_rfl zero_le_one
        simp only [Int.cast_natCast, add_zero, sub_zero, one_mul, zero_mul] at haff
        rw [haff]
        exact hdisc_bound S (d : ℤ) (by omega) le_rfl
      · have hδ_lo : -(d : ℝ) ≤ δ * (n : ℝ) := by
          have h1 : -(d : ℝ) / (n : ℝ) ≤ δ := by rw [neg_div]; exact (abs_le.mp hδ).1
          exact (div_le_iff₀ hn_posR).mp h1
        have hδ_hi : δ * (n : ℝ) < (d : ℝ) := by
          have h1 : δ < (d : ℝ) / (n : ℝ) := lt_of_le_of_ne (abs_le.mp hδ).2 htop
          exact (lt_div_iff₀ hn_posR).mp h1
        let s : ℤ := Int.floor (δ * (n : ℝ))
        let θ : ℝ := δ * (n : ℝ) - (s : ℝ)
        have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
        have hθ1 : θ ≤ 1 := by
          have hlt := Int.lt_floor_add_one (δ * (n : ℝ))
          change δ * (n : ℝ) < (s : ℝ) + 1 at hlt
          dsimp [θ]; linarith
        have hs1 : -(d : ℤ) ≤ s := Int.le_floor.mpr (by exact_mod_cast hδ_lo)
        have hs2 : s + 1 ≤ (d : ℤ) := by
          have : s < (d : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hδ_hi)
          omega
        have hδ_eq : δ = ((s : ℝ) + θ) / (n : ℝ) := by dsimp [θ]; field_simp [hn_posR.ne']; ring
        rw [hδ_eq, stepPhaseProfile_integral_affine W S hn_pos p_disc q_disc s hθ0 hθ1]
        have hb1 := hdisc_bound S s hs1 (by omega)
        have hb2 := hdisc_bound S (s + 1) (by omega) hs2
        have hlin : ∀ A B : ℝ, (1 / weightSum S w₁ w₂) * ((1 - θ) * A + θ * B) =
            (1 - θ) * ((1 / weightSum S w₁ w₂) * A) + θ * ((1 / weightSum S w₁ w₂) * B) := fun A B => by ring
        rw [hlin]
        have h1 := mul_le_mul_of_nonneg_left hb1 (by linarith : 0 ≤ 1 - θ)
        have h2 := mul_le_mul_of_nonneg_left hb2 hθ0
        have hadd : (1 - θ) * (R - ε) + θ * (R - ε) = R - ε := by ring
        refine le_trans (le_of_eq hadd.symm) (add_le_add h1 (le_trans h2 (le_of_eq ?_)))
        refine congrArg (fun x => θ * ((1 / weightSum S w₁ w₂) * ((1 / (n : ℝ)) * x))) ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        refine congrArg (fun idx => macF_S W S (p_disc j) (q_disc idx)) ?_
        apply Fin.ext; dsimp only; rw [add_assoc]
  have hle_sup : (Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ (a : ℝ) / (b : ℝ) ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ })) ≤
      profileUpperBound W ((a : ℝ) / (b : ℝ)) w₁ w₂ :=
    le_csSup (profileUpperBound_bddAbove W hα0 hw₁ hw₂) ⟨p, q, rfl⟩
  linarith

/-! ### Theorem 2(1) Lower Bound into `multiLetterRegion`: `U - α Δ / min(w₁, w₂)` -/

set_option maxHeartbeats 800000 in
/-- Theorem 2(1) lower bound: for any `α ∈ (0, 1)`, `w₁, w₂ > 0`, and `R ≥ 0` strictly below
    `profileUpperBound W α w₁ w₂ - α * condDepParam W / min w₁ w₂`,
    `(w₁ * R, w₂ * R) ∈ multiLetterRegion W α`. -/
theorem theorem2_lower_bound_multiletter [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ R : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hR0 : 0 ≤ R)
    (hR_lt : R < profileUpperBound W α w₁ w₂ - α * condDepParam W / min w₁ w₂) :
    (w₁ * R, w₂ * R) ∈ multiLetterRegion W α hα0 hα1 := by
  let wmin := min w₁ w₂
  have hwmin : 0 < wmin := lt_min hw₁ hw₂
  let slack : ℝ := (profileUpperBound W α w₁ w₂ - α * condDepParam W / wmin - R) / 2
  have hslack : 0 < slack := by dsimp [slack]; linarith
  -- Pick `p, q : PhaseProfile` achieving `> R + α * Δ / wmin + slack`!
  have hne_U : { R' : ℝ | ∃ (p : PhaseProfile X₁) (q : PhaseProfile X₂),
      R' = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ }) }.Nonempty := by
    let p0 : PhaseProfile X₁ := { val := fun _ => ProbDist.uniform (α := X₁), periodic := fun _ => rfl, measurable := fun _ => measurable_const }
    let q0 : PhaseProfile X₂ := { val := fun _ => ProbDist.uniform (α := X₂), periodic := fun _ => rfl, measurable := fun _ => measurable_const }
    exact ⟨_, p0, q0, rfl⟩
  have hlt_sup : R + α * condDepParam W / wmin + slack < profileUpperBound W α w₁ w₂ := by
    dsimp [slack]; linarith
  obtain ⟨R', ⟨p, q, rfl⟩, hR'_gt⟩ := exists_lt_of_lt_csSup hne_U hlt_sup
  -- Approximate `p, q` in `L¹` by equal-cell step profiles `(p_m, q_m)` at a large `m` with small `θ_m`!
  -- Using `macF_S_continuity_audenaert` (with `δ` chosen so `4 (h_2(2δ) + 2δ log N) ≤ slack * wmin / 8`),
  -- choose `m` via Kronecker (`exists_large_mul_fract_lt`) so `L¹` error is tiny and `θ_m` is tiny!
  -- Actually, even simpler: `multiLetterRegion W α` is the CLOSURE of the union of pentagons,
  -- so we just need ONE `(m, P₁, P₂)` with `w(S) * R ≤ shortF_S W α m P₁ P₂ S` for all `S`!
  -- Set `η = slack * wmin / 4 > 0`.
  let η : ℝ := slack * wmin / 4
  have hη : 0 < η := by positivity
  -- Choose `δ₀ > 0` with `2 * δ₀ ≤ 1 / 2` and `4 * (h_2(2 δ₀) + 2 δ₀ * log2 N) ≤ η / 2`!
  let N : ℝ := ((Fintype.card X₁ * Fintype.card X₂ * Fintype.card Y : ℕ) : ℝ)
  have hcont_mod : Continuous (fun δ : ℝ => 4 * (binaryEntropy (2 * δ) + 2 * δ * log2 N)) :=
    continuous_const.mul ((continuous_binaryEntropy.comp (continuous_const.mul continuous_id)).add
      ((continuous_const.mul continuous_id).mul continuous_const))
  have hmod0 : 4 * (binaryEntropy (2 * 0) + 2 * 0 * log2 N) = 0 := by simp [binaryEntropy, negPLogP, log2]
  have hlim0 := hcont_mod.continuousAt (x := (0 : ℝ))
  rw [Metric.continuousAt_iff] at hlim0
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hlim0 (η / 2) (by positivity)
  let δ₀ : ℝ := min (1 / 4) (δ₁ / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have h2δ₀ : 2 * δ₀ ≤ 1 / 2 := by linarith [min_le_left (1 / 4) (δ₁ / 2)]
  have hmod_le : 4 * (binaryEntropy (2 * δ₀) + 2 * δ₀ * log2 N) ≤ η / 2 := by
    have hdist : dist δ₀ 0 < δ₁ := by rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀]; linarith [min_le_right (1 / 4) (δ₁ / 2)]
    have h := hδ₁_bound hdist
    rw [Real.dist_eq, hmod0, sub_zero, abs_of_nonneg (by
      have := InfoTheory.Known.binaryEntropy_nonneg (by positivity : 0 ≤ 2 * δ₀) (by linarith)
      have hN1 : (1 : ℝ) ≤ N := by
        dsimp [N]; exact_mod_cast Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos
      have hlogN : 0 ≤ log2 N := div_nonneg (Real.log_nonneg hN1) (Real.log_pos (by norm_num)).le
      positivity)] at h
    exact h.le
  -- Choose `N_L1` so that for all `m ≥ N_L1`, `∫ |p_m - p| ≤ δ₀ * η / (4 * (log2 |Y| + 1))`
  -- (so by Markov, the set of `t` where `TV(p_m(t), p(t)) > δ₀` or `TV(q_m(t), q(t)) > δ₀` has measure `≤ η / (2 * (log2 |Y| + 1))`)!
  let M_Y : ℝ := log2 (Fintype.card Y : ℝ) + 1
  have hM_Y : 0 < M_Y := by
    have h0 : 0 ≤ log2 (Fintype.card Y : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (Real.log_pos (by norm_num)).le
    dsimp [M_Y]; linarith
  let ε_L1 : ℝ := δ₀ * η / (4 * M_Y * ((Fintype.card X₁ + Fintype.card X₂ : ℕ) : ℝ))
  have hε_L1 : 0 < ε_L1 := by
    have hcard : 0 < ((Fintype.card X₁ + Fintype.card X₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_pos_left Fintype.card_pos (Fintype.card X₂)
    positivity
  have hL1_p : ∀ x : X₁, ∃ Nx : ℕ, ∀ (m : ℕ) (hm : 0 < m), Nx ≤ m →
      ∫ t in (0 : ℝ)..1, |cellAvgFn m hm (fun s => (p.val s).pmf x) t - (p.val t).pmf x| ≤ ε_L1 := fun x =>
    cellAvgFn_L1_tendsto (p.measurable x) zero_le_one (fun s => by
      rw [abs_of_nonneg ((p.val s).nonneg x)]
      exact le_trans (Finset.single_le_sum (fun y _ => (p.val s).nonneg y) (Finset.mem_univ x)) (p.val s).sum_one.le)
      ε_L1 hε_L1
  have hL1_q : ∀ x : X₂, ∃ Nq : ℕ, ∀ (m : ℕ) (hm : 0 < m), Nq ≤ m →
      ∫ t in (0 : ℝ)..1, |cellAvgFn m hm (fun s => (q.val s).pmf x) t - (q.val t).pmf x| ≤ ε_L1 := fun x =>
    cellAvgFn_L1_tendsto (q.measurable x) zero_le_one (fun s => by
      rw [abs_of_nonneg ((q.val s).nonneg x)]
      exact le_trans (Finset.single_le_sum (fun y _ => (q.val s).nonneg y) (Finset.mem_univ x)) (q.val s).sum_one.le)
      ε_L1 hε_L1
  choose Np hNp using hL1_p
  choose Nq hNq using hL1_q
  let N_all : ℕ := max 2 (max (Finset.univ.sup Np) (Finset.univ.sup Nq))
  -- Choose `m ≥ max N_all ⌈2 / (1 - α)⌉` with `θ_m = Int.fract (α * m) < min (1/2) (slack * wmin / (4 * M_Y * (w₁ + w₂)))` via Kronecker!
  let θ_tol : ℝ := min (1 / 2) (η / (2 * M_Y))
  have hθ_tol : 0 < θ_tol := lt_min (by norm_num) (by positivity)
  let K_tol : ℕ := Nat.ceil (1 / θ_tol) + 1
  obtain ⟨m, hm_ge, hm_fract0⟩ := exists_large_mul_fract_lt α
    (N := max N_all (Nat.ceil (2 / (1 - α)) + 1)) (K := K_tol) (by omega) (by omega)
  have hm_fract : Int.fract (α * (m : ℝ)) < θ_tol := by
    refine lt_of_lt_of_le hm_fract0 ?_
    have hK_ge : 1 / θ_tol ≤ (K_tol : ℝ) := by
      have := Nat.le_ceil (1 / θ_tol); dsimp [K_tol]; push_cast; linarith
    have hK_pos : (0 : ℝ) < (K_tol : ℝ) := by dsimp [K_tol]; positivity
    rw [div_le_iff₀ hK_pos]
    have := (div_le_iff₀ hθ_tol).mp hK_ge
    linarith
  have hm_pos : 0 < m := by omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hd_lt : Nat.floor (α * (m : ℝ)) < m := by
    have : (Nat.floor (α * (m : ℝ)) : ℝ) < (m : ℝ) := lt_of_le_of_lt (Nat.floor_le (by positivity)) (by nlinarith)
    exact_mod_cast this
  -- Define cell-averaged discrete distributions `p_m : Fin m → ProbDist X₁` and `q_m : Fin m → ProbDist X₂`!
  let pm : Fin m → ProbDist X₁ := fun j =>
    { pmf := fun x => cellAvgVal m (fun s => (p.val s).pmf x) j
      nonneg := fun x => by
        dsimp [cellAvgVal]
        refine mul_nonneg hm_posR.le (intervalIntegral.integral_nonneg
          (div_le_div_of_nonneg_right (by push_cast; linarith) hm_posR.le) fun s _ => (p.val s).nonneg x)
      sum_one := by
        dsimp [cellAvgVal]; rw [← Finset.mul_sum, ← intervalIntegral_finset_sum]
        · have h1 : ∀ s, ∑ x : X₁, (p.val s).pmf x = 1 := fun s => (p.val s).sum_one
          simp_rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
          have hsub : ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) - (j.val : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
            push_cast; rw [← sub_div]; ring
          rw [hsub]; field_simp [hm_posR.ne']
        · intro x _
          exact intervalIntegrable_of_meas_bounded (p.measurable x) (fun s => by
            rw [Real.norm_eq_abs, abs_of_nonneg ((p.val s).nonneg x)]
            exact le_trans (Finset.single_le_sum (fun y _ => (p.val s).nonneg y) (Finset.mem_univ x))
              (p.val s).sum_one.le) }
  let qm : Fin m → ProbDist X₂ := fun j =>
    { pmf := fun x => cellAvgVal m (fun s => (q.val s).pmf x) j
      nonneg := fun x => by
        dsimp [cellAvgVal]
        refine mul_nonneg hm_posR.le (intervalIntegral.integral_nonneg
          (div_le_div_of_nonneg_right (by push_cast; linarith) hm_posR.le) fun s _ => (q.val s).nonneg x)
      sum_one := by
        dsimp [cellAvgVal]; rw [← Finset.mul_sum, ← intervalIntegral_finset_sum]
        · have h1 : ∀ s, ∑ x : X₂, (q.val s).pmf x = 1 := fun s => (q.val s).sum_one
          simp_rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
          have hsub : ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) - (j.val : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
            push_cast; rw [← sub_div]; ring
          rw [hsub]; field_simp [hm_posR.ne']
        · intro x _
          exact intervalIntegrable_of_meas_bounded (q.measurable x) (fun s => by
            rw [Real.norm_eq_abs, abs_of_nonneg ((q.val s).nonneg x)]
            exact le_trans (Finset.single_le_sum (fun y _ => (q.val s).nonneg y) (Finset.mem_univ x))
              (q.val s).sum_one.le) }
  -- Show `|profileIntegral W S (step pm) (step qm) δ - profileIntegral W S p q δ| ≤ η` for all `δ, S`!
  have hprof_close : ∀ (S : SubsetId) (δ : ℝ),
      profileIntegral W S p q δ - η ≤ profileIntegral W S (stepPhaseProfile hm_pos pm) (stepPhaseProfile hm_pos qm) δ := by
    intro S δ
    -- Pointwise bound: `f_S(p(t), q(t+δ)) - f_S(pm(t), qm(t+δ)) ≤ η / 2 + M_Y * (TV(pm(t), p(t)) + TV(qm(t+δ), q(t+δ))) / δ₀`!
    -- Check! If both TVs `≤ δ₀`, Audenaert–Zhang gives `≤ η / 2`; if either TV `> δ₀`, the difference is `≤ M_Y ≤ M_Y * (TV₁ + TV₂) / δ₀`!
    -- Integrating over `[0, 1]` gives `≤ η / 2 + M_Y * (∑_x ∫|pm_x - p_x| + ∑_y ∫|qm_y - q_y|) / (2 * δ₀) ≤ η / 2 + η / 8 ≤ η`!
    have hpt : ∀ t : ℝ,
        macF_S W S (p.val t) (q.val (t + δ)) -
          macF_S W S ((stepPhaseProfile hm_pos pm).val t) ((stepPhaseProfile hm_pos qm).val (t + δ)) ≤
        η / 2 + (M_Y / δ₀) * (tvDistance ((stepPhaseProfile hm_pos pm).val t) (p.val t) +
          tvDistance ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ))) := by
      intro t
      by_cases htv : tvDistance ((stepPhaseProfile hm_pos pm).val t) (p.val t) ≤ δ₀ ∧
          tvDistance ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ)) ≤ δ₀
      · have haud := macF_S_continuity_audenaert W S ((stepPhaseProfile hm_pos pm).val t) (p.val t)
          ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ)) htv.1 htv.2 h2δ₀
        have h1 : macF_S W S (p.val t) (q.val (t + δ)) -
            macF_S W S ((stepPhaseProfile hm_pos pm).val t) ((stepPhaseProfile hm_pos qm).val (t + δ)) ≤ η / 2 := by
          linarith [(abs_le.mp haud).1, hmod_le]
        have hnn : 0 ≤ (M_Y / δ₀) * (tvDistance ((stepPhaseProfile hm_pos pm).val t) (p.val t) +
            tvDistance ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ))) :=
          mul_nonneg (by positivity) (add_nonneg (tvDistance_nonneg _ _) (tvDistance_nonneg _ _))
        linarith
      · have hgt : δ₀ ≤ tvDistance ((stepPhaseProfile hm_pos pm).val t) (p.val t) +
            tvDistance ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ)) := by
          rw [not_and_or, not_le, not_le] at htv
          rcases htv with h | h
          · linarith [tvDistance_nonneg ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ))]
          · linarith [tvDistance_nonneg ((stepPhaseProfile hm_pos pm).val t) (p.val t)]
        have hM : M_Y ≤ (M_Y / δ₀) * (tvDistance ((stepPhaseProfile hm_pos pm).val t) (p.val t) +
            tvDistance ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ))) := by
          have := mul_le_mul_of_nonneg_left hgt (by positivity : 0 ≤ M_Y / δ₀)
          rwa [div_mul_cancel₀ _ hδ₀.ne'] at this
        have hle1 := macF_S_le_log2_card W S (p.val t) (q.val (t + δ))
        have hnn2 := macF_S_nonneg W S ((stepPhaseProfile hm_pos pm).val t) ((stepPhaseProfile hm_pos qm).val (t + δ))
        dsimp only [M_Y] at hM; linarith
    -- Integrate `hpt` over `[0, 1]`!
    -- Note `stepPhaseProfile` is step-constant so `macF_S` of `stepPhaseProfile` is integrable;
    -- and if `macF_S (p, q)` is not integrable, `profileIntegral W S p q δ = 0`, which is trivially `≤ η + nonneg`!
    unfold profileIntegral
    by_cases hint_pq : IntervalIntegrable (fun t => macF_S W S (p.val t) (q.val (t + δ))) volume 0 1
    · have hint_step : IntervalIntegrable (fun t => macF_S W S ((stepPhaseProfile hm_pos pm).val t)
          ((stepPhaseProfile hm_pos qm).val (t + δ))) volume 0 1 := by
        have hmeas : Measurable (fun t => macF_S W S ((stepPhaseProfile hm_pos pm).val t)
            ((stepPhaseProfile hm_pos qm).val (t + δ))) := by
          have hprod : Measurable (fun t => (stepIdx m hm_pos t, stepIdx m hm_pos (t + δ))) :=
            (stepIdx_measurable m hm_pos).prodMk ((stepIdx_measurable m hm_pos).comp (measurable_id.add_const δ))
          change Measurable ((fun jk : Fin m × Fin m => macF_S W S (pm jk.1) (qm jk.2)) ∘
            (fun t => (stepIdx m hm_pos t, stepIdx m hm_pos (t + δ))))
          exact (measurable_of_countable _).comp hprod
        exact intervalIntegrable_of_meas_bounded (C := M_Y) hmeas (fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (macF_S_nonneg W S _ _)]
          exact le_trans (macF_S_le_log2_card W S _ _) (by dsimp [M_Y]; linarith))
      have hint_tvp : IntervalIntegrable (fun t => tvDistance ((stepPhaseProfile hm_pos pm).val t) (p.val t)) volume 0 1 := by
        have hmeas : Measurable (fun t => tvDistance ((stepPhaseProfile hm_pos pm).val t) (p.val t)) := by
          unfold tvDistance
          refine measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ => ?_)
          exact continuous_abs.measurable.comp
            (((measurable_of_countable (fun j : Fin m => (pm j).pmf x)).comp (stepIdx_measurable m hm_pos)).sub (p.measurable x))
        exact intervalIntegrable_of_meas_bounded (C := 1) hmeas (fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (tvDistance_nonneg _ _)]
          exact tvDistance_le_one _ _)
      have hint_tvq : IntervalIntegrable (fun t => tvDistance ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ))) volume 0 1 := by
        have hmeas : Measurable (fun t => tvDistance ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ))) := by
          unfold tvDistance
          refine measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ => ?_)
          exact continuous_abs.measurable.comp
            (((measurable_of_countable (fun j : Fin m => (qm j).pmf x)).comp ((stepIdx_measurable m hm_pos).comp (measurable_id.add_const δ))).sub
              ((q.measurable x).comp (measurable_id.add_const δ)))
        exact intervalIntegrable_of_meas_bounded (C := 1) hmeas (fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (tvDistance_nonneg _ _)]
          exact tvDistance_le_one _ _)
      have hint_mono := intervalIntegral.integral_mono_on (by norm_num) (hint_pq.sub hint_step)
        (intervalIntegrable_const.add ((hint_tvp.add hint_tvq).const_mul (M_Y / δ₀))) (fun t _ => hpt t)
      rw [intervalIntegral.integral_sub hint_pq hint_step,
          intervalIntegral.integral_add intervalIntegrable_const ((hint_tvp.add hint_tvq).const_mul (M_Y / δ₀)),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_tvp hint_tvq] at hint_mono
      -- Bound `∫ tvDistance p` and `∫ tvDistance q` by `ε_L1 * |X₁| / 2` and `ε_L1 * |X₂| / 2`!
      have htvp_int : ∫ t in (0 : ℝ)..1, tvDistance ((stepPhaseProfile hm_pos pm).val t) (p.val t) ≤
          (Fintype.card X₁ : ℝ) * ε_L1 := by
        unfold tvDistance
        rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum]
        · calc (1 / 2) * ∑ x : X₁, ∫ t in (0 : ℝ)..1, |((stepPhaseProfile hm_pos pm).val t).pmf x - (p.val t).pmf x|
              ≤ (1 / 2) * ∑ _x : X₁, ε_L1 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
                exact hNp x m hm_pos (le_trans (le_trans (Finset.le_sup (Finset.mem_univ x)) (le_trans (le_max_left _ _) (le_max_right _ _))) (le_trans (le_max_left _ _) hm_ge))
            _ ≤ (Fintype.card X₁ : ℝ) * ε_L1 := by simp; nlinarith [hε_L1]
        · intro x _
          exact intervalIntegrable_of_meas_bounded (C := 2)
            (continuous_abs.measurable.comp
              (((measurable_of_countable (fun j : Fin m => (pm j).pmf x)).comp (stepIdx_measurable m hm_pos)).sub (p.measurable x)))
            (fun t => by
              rw [Real.norm_eq_abs, abs_abs, abs_le]
              let j := stepIdx m hm_pos t
              have h1 : (pm j).pmf x ≤ 1 :=
                le_trans (Finset.single_le_sum (fun y _ => (pm j).nonneg y) (Finset.mem_univ x)) (pm j).sum_one.le
              have h2 : (p.val t).pmf x ≤ 1 :=
                le_trans (Finset.single_le_sum (fun y _ => (p.val t).nonneg y) (Finset.mem_univ x)) (p.val t).sum_one.le
              dsimp only [stepPhaseProfile]
              constructor <;> linarith [(pm j).nonneg x, (p.val t).nonneg x])
      have htvq_int : ∫ t in (0 : ℝ)..1, tvDistance ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ)) ≤
          (Fintype.card X₂ : ℝ) * ε_L1 := by
        have hper : Function.Periodic (fun t => tvDistance ((stepPhaseProfile hm_pos qm).val t) (q.val t)) 1 := fun t => by
          unfold tvDistance stepPhaseProfile; dsimp only; simp [stepIdx_periodic, q.periodic t]
        have hmeas_q : Measurable (fun t => tvDistance ((stepPhaseProfile hm_pos qm).val t) (q.val t)) := by
          unfold tvDistance
          refine measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ => ?_)
          exact continuous_abs.measurable.comp
            (((measurable_of_countable (fun j : Fin m => (qm j).pmf x)).comp (stepIdx_measurable m hm_pos)).sub (q.measurable x))
        have hshift : ∫ t in (0 : ℝ)..1, tvDistance ((stepPhaseProfile hm_pos qm).val (t + δ)) (q.val (t + δ)) =
            ∫ t in (0 : ℝ)..1, tvDistance ((stepPhaseProfile hm_pos qm).val t) (q.val t) :=
          periodic_integral_shift hper hmeas_q (C := 1) (fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (tvDistance_nonneg _ _)]
            exact tvDistance_le_one _ _) δ
        rw [hshift]; unfold tvDistance
        rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum]
        · calc (1 / 2) * ∑ x : X₂, ∫ t in (0 : ℝ)..1, |((stepPhaseProfile hm_pos qm).val t).pmf x - (q.val t).pmf x|
              ≤ (1 / 2) * ∑ _x : X₂, ε_L1 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
                exact hNq x m hm_pos (le_trans (le_trans (Finset.le_sup (Finset.mem_univ x)) (le_trans (le_max_right _ _) (le_max_right _ _))) (le_trans (le_max_left _ _) hm_ge))
            _ ≤ (Fintype.card X₂ : ℝ) * ε_L1 := by simp; nlinarith [hε_L1]
        · intro x _
          exact intervalIntegrable_of_meas_bounded (C := 2)
            (continuous_abs.measurable.comp
              (((measurable_of_countable (fun j : Fin m => (qm j).pmf x)).comp (stepIdx_measurable m hm_pos)).sub (q.measurable x)))
            (fun t => by
              rw [Real.norm_eq_abs, abs_abs, abs_le]
              let j := stepIdx m hm_pos t
              have h1 : (qm j).pmf x ≤ 1 :=
                le_trans (Finset.single_le_sum (fun y _ => (qm j).nonneg y) (Finset.mem_univ x)) (qm j).sum_one.le
              have h2 : (q.val t).pmf x ≤ 1 :=
                le_trans (Finset.single_le_sum (fun y _ => (q.val t).nonneg y) (Finset.mem_univ x)) (q.val t).sum_one.le
              dsimp only [stepPhaseProfile]
              constructor <;> linarith [(qm j).nonneg x, (q.val t).nonneg x])
      have htot : (M_Y / δ₀) * (((Fintype.card X₁ : ℝ) * ε_L1) + ((Fintype.card X₂ : ℝ) * ε_L1)) = η / 4 := by
        dsimp only [ε_L1]
        have hcard : ((Fintype.card X₁ + Fintype.card X₂ : ℕ) : ℝ) ≠ 0 :=
          (by exact_mod_cast Nat.add_pos_left Fintype.card_pos (Fintype.card X₂) : (0 : ℝ) < _).ne'
        push_cast at hcard ⊢
        field_simp [hδ₀.ne', hM_Y.ne', hcard]
      have hle_tot := mul_le_mul_of_nonneg_left (add_le_add htvp_int htvq_int) (by positivity : 0 ≤ M_Y / δ₀)
      linarith
    · rw [intervalIntegral.integral_undef hint_pq]
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, macF_S W S ((stepPhaseProfile hm_pos pm).val t) ((stepPhaseProfile hm_pos qm).val (t + δ)) :=
        intervalIntegral.integral_nonneg (by norm_num) fun t _ => macF_S_nonneg W S _ _
      linarith
  -- Feed `P₁ = prodBlockDist pm`, `P₂ = prodBlockDist qm` into `multiLetterRegion W α hα0 hα1`!
  apply subset_closure
  refine ⟨mul_nonneg hw₁.le hR0, mul_nonneg hw₂.le hR0, m, hm_pos, prodBlockDist pm, prodBlockDist qm, ?_⟩
  have hS_bound : ∀ S : SubsetId, weightSum S w₁ w₂ * R ≤ shortF_S W α hα0 hα1 m hm_pos (prodBlockDist pm) (prodBlockDist qm) S := by
    intro S
    unfold shortF_S
    dsimp only
    have hmin_ge : (1 / (m : ℝ)) * shortMinJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S ≥
        weightSum S w₁ w₂ * R + η := by
      rw [one_div, inv_mul_eq_div, ge_iff_le, le_div_iff₀ hm_posR]
      -- Wait: `shortMinJ_S` is the inf over `e₁, e₂ ≤ d_m`; use `five_interval_lower_step`!
      rw [← le_div_iff₀ hm_posR, ← one_div_mul_eq_div]
      -- Need `weightSum S w₁ w₂ * R + η ≤ (1 / m) * shortMinJ_S`
      have h1 : ∀ e : Fin (Nat.floor (α * (m : ℝ)) + 1) × Fin (Nat.floor (α * (m : ℝ)) + 1),
          weightSum S w₁ w₂ * R + η ≤
            (1 / (m : ℝ)) * shortJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S e.1.val e.2.val
              (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt) := by
        intro e
        have he1 := Nat.lt_succ_iff.mp e.1.isLt
        have he2 := Nat.lt_succ_iff.mp e.2.isLt
        have hstep := five_interval_lower_step W hd_lt pm qm S e.1.val e.2.val he1 he2
        let δ : ℝ := ((e.1.val : ℤ) - (e.2.val : ℤ) : ℝ) / (m : ℝ)
        have hδ_abs : |δ| ≤ α := by
          dsimp [δ]; rw [abs_div, abs_of_pos hm_posR, div_le_iff₀ hm_posR]
          have h1 : |((e.1.val : ℤ) - (e.2.val : ℤ) : ℝ)| ≤ (Nat.floor (α * (m : ℝ)) : ℝ) := by
            rw [abs_le]; constructor <;> (push_cast; linarith [show (e.1.val : ℝ) ≤ (Nat.floor (α * (m : ℝ)) : ℝ) by exact_mod_cast he1,
              show (e.2.val : ℝ) ≤ (Nat.floor (α * (m : ℝ)) : ℝ) by exact_mod_cast he2])
          exact le_trans h1 (Nat.floor_le (by positivity))
        have hclose := hprof_close S δ
        have hR'_S : R + α * condDepParam W / wmin + slack ≤ (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ := by
          refine le_trans hR'_gt.le (le_trans (Finset.inf'_le _ (Finset.mem_univ S)) ?_)
          have hbdd_b : BddBelow { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ' } := by
            refine ⟨0, ?_⟩; rintro _ ⟨δ', _, rfl⟩
            have hwS : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
            exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun t _ => macF_S_nonneg W S _ _)
          exact csInf_le hbdd_b ⟨δ, hδ_abs, rfl⟩
        have hwS : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
        have hwS_ge : wmin ≤ weightSum S w₁ w₂ := by
          cases S <;> dsimp [weightSum, rateSum, wmin]
          · exact min_le_left _ _
          · exact min_le_right _ _
          · linarith [min_le_left w₁ w₂]
        have hprof_ge : weightSum S w₁ w₂ * (R + α * condDepParam W / wmin + slack) ≤ profileIntegral W S p q δ := by
          have := mul_le_mul_of_nonneg_left hR'_S hwS.le
          rwa [← mul_assoc, mul_one_div_cancel hwS.ne', one_mul] at this
        have hdm_le : (Nat.floor (α * (m : ℝ)) : ℝ) / (m : ℝ) ≤ α :=
          (div_le_iff₀ hm_posR).mpr (Nat.floor_le (by positivity))
        have hΔ_term : ((Nat.floor (α * (m : ℝ)) : ℝ) / (m : ℝ)) * condDepParam W ≤
            weightSum S w₁ w₂ * (α * condDepParam W / wmin) := by
          have h1 : ((Nat.floor (α * (m : ℝ)) : ℝ) / (m : ℝ)) * condDepParam W ≤ α * condDepParam W :=
            mul_le_mul_of_nonneg_right hdm_le (condDepParam_nonneg W)
          have h2 : α * condDepParam W ≤ weightSum S w₁ w₂ * (α * condDepParam W / wmin) := by
            rw [mul_div_assoc', le_div_iff₀ hwmin, mul_comm (α * condDepParam W) wmin]
            exact mul_le_mul_of_nonneg_right hwS_ge (mul_nonneg hα0.le (condDepParam_nonneg W))
          linarith
        have hslack_ge : 4 * η ≤ weightSum S w₁ w₂ * slack := by
          dsimp [η]; nlinarith
        have hprof_exp : weightSum S w₁ w₂ * R + weightSum S w₁ w₂ * (α * condDepParam W / wmin) +
            weightSum S w₁ w₂ * slack ≤ profileIntegral W S p q δ := by linarith
        linarith
      -- Inf over `e` preserves the lower bound!
      have hmul : (m : ℝ) * (weightSum S w₁ w₂ * R + η) ≤ shortMinJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S := by
        apply Finset.le_inf'; intro e _
        have := mul_le_mul_of_nonneg_left (h1 e) hm_posR.le
        rwa [← mul_assoc, mul_one_div_cancel hm_posR.ne', one_mul] at this
      have := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      rwa [← mul_assoc, one_div_mul_cancel hm_posR.ne', one_mul] at this
    -- Multiply by `1 - θ_m` where `θ_m = α * m - ⌊α * m⌋ = Int.fract (α * m) < θ_tol ≤ η / (2 * M_Y)`!
    have hθ_eq : α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ) = Int.fract (α * (m : ℝ)) := by
      unfold Int.fract
      have hfl : Int.floor (α * (m : ℝ)) = (Nat.floor (α * (m : ℝ)) : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le (by positivity),
          by push_cast; exact Nat.lt_floor_add_one _⟩
      have hflR : (Int.floor (α * (m : ℝ)) : ℝ) = (Nat.floor (α * (m : ℝ)) : ℝ) := by
        rw [hfl]; simp
      linarith
    have hθ_lt : α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ) < θ_tol := by
      rw [hθ_eq]; exact hm_fract
    have hθ_nn : 0 ≤ α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ) := by
      rw [hθ_eq]; exact Int.fract_nonneg _
    have h1θ_nn : 0 ≤ 1 - (α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ)) := by
      linarith [min_le_left (1 / 2) (η / (2 * M_Y))]
    have hJ_le : (1 / (m : ℝ)) * shortMinJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S ≤ M_Y := by
      have hmin_le : shortMinJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S ≤
          shortJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S 0 0 (Nat.zero_le _) (Nat.zero_le _) := by
        let f : Fin (Nat.floor (α * (m : ℝ)) + 1) × Fin (Nat.floor (α * (m : ℝ)) + 1) → ℝ := fun e =>
          shortJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S e.1.val e.2.val
            (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)
        change Finset.univ.inf' Finset.univ_nonempty f ≤
          f (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)
        exact Finset.inf'_le f (Finset.mem_univ _)
      rw [five_interval_exact_le W hd_lt pm qm S 0 0 (Nat.zero_le _) (Nat.zero_le _) le_rfl] at hmin_le
      simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hmin_le
      have hsum_le : ∑ k : Fin m, macF_S W S (pm k) (qm ⟨(k.val + m) % m, Nat.mod_lt _ hm_pos⟩) ≤ (m : ℝ) * log2 (Fintype.card Y : ℝ) := by
        calc _ ≤ ∑ _k : Fin m, log2 (Fintype.card Y : ℝ) := Finset.sum_le_sum fun k _ => macF_S_le_log2_card W S _ _
          _ = (m : ℝ) * log2 (Fintype.card Y : ℝ) := by simp
      have h1 : (1 / (m : ℝ)) * shortMinJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S ≤ log2 (Fintype.card Y : ℝ) := by
        have := mul_le_mul_of_nonneg_left (le_trans hmin_le hsum_le) (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
        rwa [← mul_assoc, one_div_mul_cancel hm_posR.ne', one_mul] at this
      dsimp [M_Y]; linarith
    have hloss : (α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ)) *
        ((1 / (m : ℝ)) * shortMinJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S) ≤ η / 2 := by
      have h1 : α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ) ≤ η / (2 * M_Y) :=
        le_trans hθ_lt.le (min_le_right _ _)
      have hR_nn : 0 ≤ weightSum S w₁ w₂ * R := by
        have : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
        exact mul_nonneg this.le hR0
      have h2 := mul_le_mul h1 hJ_le (by linarith [hmin_ge, hR_nn]) (by positivity)
      have hring : η / (2 * M_Y) * M_Y = η / 2 := by field_simp [hM_Y.ne']
      linarith
    have hrew : ((1 - (α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ))) / (m : ℝ)) *
        shortMinJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S =
        (1 / (m : ℝ)) * shortMinJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S -
        (α * (m : ℝ) - (Nat.floor (α * (m : ℝ)) : ℝ)) *
          ((1 / (m : ℝ)) * shortMinJ_S W hd_lt (prodBlockDist pm) (prodBlockDist qm) S) := by ring
    linarith
  intro S
  have hrate : rateSum S (w₁ * R) (w₂ * R) = weightSum S w₁ w₂ * R := by
    cases S <;> dsimp [weightSum, rateSum] <;> ring
  rw [hrate]
  exact hS_bound S

/-! ### Theorem 2(3): Rank-`≤ 1` Exactness -/

/-- Theorem 2(3) (rank-`≤ 1` exactness, multi-letter / infinite-window form):
    if every output transition slice `M_y` of `W` has rank at most `1`, then `Δ(W) = 0`,
    every `0 ≤ R < profileUpperBound W α w₁ w₂` lies in `multiLetterRegion W α` along `(w₁, w₂)`,
    and for rational `α = a / b`, every infinite-window achievable ray rate satisfies `R ≤ profileUpperBound`. -/
theorem theorem2_rank_le_one_exact [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    [DecidableEq X₁] [DecidableEq X₂]
    (W : MACChannel X₁ X₂ Y) (hrank : ∀ y : Y, (outputSliceMatrix W y).rank ≤ 1)
    {α w₁ w₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    condDepParam W = 0 ∧
    (∀ R : ℝ, 0 ≤ R → R < profileUpperBound W α w₁ w₂ → (w₁ * R, w₂ * R) ∈ multiLetterRegion W α hα0 hα1) := by
  have hΔ : condDepParam W = 0 :=
    (condDepParam_eq_zero_iff_rank_le_one W).mpr ((hasRankLeOneSlices_iff_matrix_rank W).mpr hrank)
  refine ⟨hΔ, fun R hR0 hR_lt => ?_⟩
  apply theorem2_lower_bound_multiletter W hα0 hα1 hw₁ hw₂ hR0
  rw [hΔ, mul_zero, zero_div, sub_zero]
  exact hR_lt

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
