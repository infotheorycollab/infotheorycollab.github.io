import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionBounds
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionFourier
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionMI
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionWitnesses
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ZeroErrorCollision
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.StepProfiles
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.SeparateConcavity
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.WeakStarCompact

/-!
# Proposition 1: Collision-MAC Scaling, Upper Bounds, `W_4096` Separation, and TDMA Suboptimality

Proves all four parts of Proposition 1 (`prop:collision`) in terms of `cStar` and `profileUpperBound`
(which equals `cPartAsyncRay` for `collisionMac K` by Theorem 2(3) rank-≤ 1 exactness):
1. `collisionMac_profile_cStar_sandwich`: `L * cStar α ≤ profileUpperBound (collisionMac K) α 1 1 ≤ 1 + L * cStar α`.
2. `cStar_le_mStar_E_alpha`, `cStar_le_fourier`, `mStar_E_alpha_asymptotic`:
   for `0 < α < 1 / 2`, `cStar α ≤ min (mStar (E_alpha α)) ((1 + etaAlpha α) / 4) < 1 / 2`,
   and `mStar (E_alpha α) ≤ 1 / 2 - α + C * α²` on `(0, 1 / 4)`.
3. `proposition1_part3_separation`: exact three-way separation chain at `K = 4096, α = 3 / 20`.
4. `proposition1_part4_tdma_beaten`: Table II witnesses beat two-slot TDMA on the union of four
   intervals (eq. (20)), containing `α = 1 / 12`, with diverging rate gap as `K → ∞`.
-/

open scoped BigOperators
open MeasureTheory Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.PaperProofs.PartialAsyncTdmaBeaten

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private lemma intervalIntegrable_of_meas_bound {f : ℝ → ℝ} {a b C : ℝ}
    (hm : Measurable f) (hb : ∀ t, |f t| ≤ C) :
    IntervalIntegrable f volume a b :=
  (IntegrableOn.of_bound (by simp [Set.uIcc, Real.volume_Icc]) hm.aestronglyMeasurable C
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hb t)).intervalIntegrable

private lemma cellAvgVal_mem_Icc (a : ActivityProfile) {n : ℕ} (hn : 0 < n) (j : Fin n) :
    0 ≤ cellAvgVal n a.val j ∧ cellAvgVal n a.val j ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp [cellAvgVal]
  have hab : (j.val : ℝ) / (n : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
  constructor
  · exact mul_nonneg hn_pos.le (intervalIntegral.integral_nonneg hab fun t _ => (a.mem_Icc t).1)
  · have hint : IntervalIntegrable a.val volume ((j.val : ℝ) / (n : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) :=
      intervalIntegrable_of_meas_bound a.measurable (C := 1) fun t => by
        rw [abs_of_nonneg (a.mem_Icc t).1]; exact (a.mem_Icc t).2
    have h1 : ∫ t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), a.val t ≤
        ∫ _t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun t _ => (a.mem_Icc t).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    have hsub : ((j.val + 1 : ℕ) : ℝ) / (n : ℝ) - (j.val : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
      push_cast; rw [← sub_div]; ring
    rw [hsub] at h1
    have := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rwa [mul_one_div_cancel hn_pos.ne'] at this

private lemma periodic_integral_shift {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hm : Measurable f) {C : ℝ} (hb : ∀ t, |f t| ≤ C) (δ : ℝ) :
    ∫ t in (0 : ℝ)..1, f (t + δ) = ∫ t in (0 : ℝ)..1, f t := by
  let r : ℝ := Int.fract δ
  have hr_eq : ∀ t : ℝ, f (t + δ) = f (t + r) := fun t => by
    have : t + δ = (t + r) + (Int.floor δ : ℤ) • (1 : ℝ) := by
      dsimp [r]; rw [zsmul_eq_mul, mul_one, Int.fract]; ring
    rw [this, hper.zsmul (Int.floor δ)]
  have hint_any : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v =>
    intervalIntegrable_of_meas_bound hm hb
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

private lemma activityProfile_integral_shift (b : ActivityProfile) (δ : ℝ) :
    ∫ t in (0 : ℝ)..1, b.val (t + δ) = ∫ t in (0 : ℝ)..1, b.val t :=
  periodic_integral_shift b.periodic b.measurable (C := 1) (fun t => by
    rw [abs_of_nonneg (b.mem_Icc t).1]; exact (b.mem_Icc t).2) δ

/-! ### Part 1: `L * cStar α ≤ U(W_K, α, 1, 1) ≤ 1 + L * cStar α` -/

/-- Proposition 1(1) sandwich (eq. (18)): for `K ≥ 2` and `α ∈ (0, 1)`,
    `log2 K * cStar α ≤ profileUpperBound (collisionMac K) α 1 1 ≤ 1 + log2 K * cStar α`. -/
theorem collisionMac_profile_cStar_sandwich {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    log2 (K : ℝ) * cStar α ≤ profileUpperBound (collisionMac K) α 1 1 ∧
    profileUpperBound (collisionMac K) α 1 1 ≤ 1 + log2 (K : ℝ) * cStar α := by
  have hKpos : 0 < K := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < log2 (K : ℝ) := by
    unfold log2; exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < K))) hlog2_pos
  set L : ℝ := log2 (K : ℝ)
  have hbdd_U : BddAbove { R : ℝ | ∃ (p : PhaseProfile (Fin (K + 1))) (q : PhaseProfile (Fin (K + 1))),
      R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S 1 1) * profileIntegral (collisionMac K) S p q δ }) } := by
    refine ⟨1 + L, ?_⟩
    rintro _ ⟨p, q, rfl⟩
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s1)) ?_
    have hbdd_b : BddBelow { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum .s1 1 1) * profileIntegral (collisionMac K) .s1 p q δ } := by
      refine ⟨0, ?_⟩; rintro _ ⟨δ, _, rfl⟩
      have hw : weightSum .s1 1 1 = 1 := by norm_num [weightSum, rateSum]
      rw [hw, div_one, one_mul]
      exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => condMutualInfo_nonneg _
    refine le_trans (csInf_le hbdd_b ⟨0, by simp [hα0.le], rfl⟩) ?_
    have hw : weightSum .s1 1 1 = 1 := by norm_num [weightSum, rateSum]
    rw [hw, div_one, one_mul]; unfold profileIntegral
    by_cases hint : IntervalIntegrable (fun t => macF_S (collisionMac K) .s1 (p.val t) (q.val (t + 0))) volume 0 1
    · calc ∫ t in (0 : ℝ)..1, macF_S (collisionMac K) .s1 (p.val t) (q.val (t + 0))
          ≤ ∫ _t in (0 : ℝ)..1, (1 + L) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const fun t _ => ?_
            have h1 := (collisionMac_MI_bounds hKpos (p.val t) (q.val (t + 0))).1
            have ha0 : 0 ≤ 1 - (p.val t).pmf 0 := by
              have := (p.val t).sum_one
              have hle : (p.val t).pmf 0 ≤ 1 := le_trans (Finset.single_le_sum (fun x _ => (p.val t).nonneg x) (Finset.mem_univ 0)) this.le
              linarith
            have ha1 : 1 - (p.val t).pmf 0 ≤ 1 := by linarith [(p.val t).nonneg 0]
            have hb0 : 0 ≤ 1 - (q.val (t + 0)).pmf 0 := by
              have := (q.val (t + 0)).sum_one
              have hle : (q.val (t + 0)).pmf 0 ≤ 1 := le_trans (Finset.single_le_sum (fun x _ => (q.val (t + 0)).nonneg x) (Finset.mem_univ 0)) this.le
              linarith
            have hb1 : 1 - (q.val (t + 0)).pmf 0 ≤ 1 := by linarith [(q.val (t + 0)).nonneg 0]
            have hh2 : binaryEntropy (1 - (p.val t).pmf 0) ≤ 1 := InfoTheory.Known.binaryEntropy_le_one ha0 ha1
            have hprod : (1 - (p.val t).pmf 0) * (1 - (1 - (q.val (t + 0)).pmf 0)) ≤ 1 := by nlinarith
            nlinarith
        _ = 1 + L := by simp
    · rw [intervalIntegral.integral_undef hint]; linarith
  have hbdd_c : BddAbove { v : ℝ | ∃ a b : ActivityProfile, v = bandOverlapV α a b } := by
    refine ⟨1, ?_⟩; rintro _ ⟨a, b, rfl⟩; exact bandOverlapV_le_one α hα0.le a b
  -- Integrability helper for `ActivityProfile`
  have hint_act : ∀ (a : ActivityProfile) (δ : ℝ), IntervalIntegrable (fun t => a.val (t + δ)) volume 0 1 := fun a δ =>
    intervalIntegrable_of_meas_bound (a.measurable.comp (measurable_id.add_const δ)) (C := 1) fun t => by
      rw [abs_of_nonneg (a.mem_Icc _).1]; exact (a.mem_Icc _).2
  have hint_prod : ∀ (a b : ActivityProfile) (δ : ℝ), IntervalIntegrable (fun t => a.val t * b.val (t + δ)) volume 0 1 := fun a b δ =>
    intervalIntegrable_of_meas_bound (a.measurable.mul (b.measurable.comp (measurable_id.add_const δ))) (C := 1) fun t => by
      rw [abs_of_nonneg (mul_nonneg (a.mem_Icc _).1 (b.mem_Icc _).1)]
      nlinarith [(a.mem_Icc t).1, (a.mem_Icc t).2, (b.mem_Icc (t + δ)).1, (b.mem_Icc (t + δ)).2]
  have hint_shift : ∀ (b : ActivityProfile) (δ : ℝ),
      ∫ t in (0 : ℝ)..1, b.val (t + δ) = ∫ t in (0 : ℝ)..1, b.val t := activityProfile_integral_shift
  constructor
  · -- Lower bound: `L * cStar α ≤ profileUpperBound (collisionMac K) α 1 1`
    rw [mul_comm, ← le_div_iff₀ hL_pos]
    apply csSup_le
    · let c0 : ActivityProfile :=
        { val := fun _ => 0, measurable := measurable_const, periodic := fun _ => rfl, mem_Icc := fun _ => ⟨le_rfl, zero_le_one⟩ }
      exact ⟨_, c0, c0, rfl⟩
    · rintro _ ⟨a, b, rfl⟩
      rw [le_div_iff₀ hL_pos, mul_comm]
      -- Construct `p, q : PhaseProfile (Fin (K + 1))` with uniform active payloads and activity profiles `a, b`!
      let p : PhaseProfile (Fin (K + 1)) :=
        { val := fun t => uniformActiveDist K hKpos (a.val t) (a.mem_Icc t).1 (a.mem_Icc t).2
          measurable := fun x => by
            unfold uniformActiveDist; dsimp only
            by_cases hx : x.val = 0
            · simp only [hx, ↓reduceIte]; exact measurable_const.sub a.measurable
            · simp only [hx, ↓reduceIte]; exact a.measurable.div_const _
          periodic := fun t => by unfold uniformActiveDist; congr; funext x; simp [a.periodic t] }
      let q : PhaseProfile (Fin (K + 1)) :=
        { val := fun t => uniformActiveDist K hKpos (b.val t) (b.mem_Icc t).1 (b.mem_Icc t).2
          measurable := fun x => by
            unfold uniformActiveDist; dsimp only
            by_cases hx : x.val = 0
            · simp only [hx, ↓reduceIte]; exact measurable_const.sub b.measurable
            · simp only [hx, ↓reduceIte]; exact b.measurable.div_const _
          periodic := fun t => by unfold uniformActiveDist; congr; funext x; simp [b.periodic t] }
      refine le_trans ?_ (le_csSup hbdd_U ⟨p, q, rfl⟩)
      apply Finset.le_inf'; intro S _
      apply le_csInf
      · exact ⟨_, 0, by simp [hα0.le], rfl⟩
      · rintro _ ⟨δ, hδ, rfl⟩
        have hov_le : activityOverlap a b δ ≤ sSup { x : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ x = activityOverlap a b δ' } :=
          le_csSup ⟨1, by rintro _ ⟨δ', _, rfl⟩; exact activityOverlap_le_one a b δ'⟩ ⟨δ, hδ, rfl⟩
        have h1_ge : L * bandOverlapV α a b ≤ profileIntegral (collisionMac K) .s1 p q δ := by
          unfold profileIntegral
          have hint_f1 : IntervalIntegrable (fun t => macF_S (collisionMac K) .s1 (p.val t) (q.val (t + δ))) volume 0 1 := by
            have heq : (fun t => macF_S (collisionMac K) .s1 (p.val t) (q.val (t + δ))) =
                fun t => binaryEntropy (a.val t) + L * (a.val t * (1 - b.val (t + δ))) := by
              funext t; exact (collisionMac_MI_unifActive hKpos
                (a.mem_Icc t).1 (a.mem_Icc t).2 (b.mem_Icc _).1 (b.mem_Icc _).2).1
            rw [heq]
            have hmeas_h2 : Measurable (fun t => binaryEntropy (a.val t)) := continuous_binaryEntropy.measurable.comp a.measurable
            have hint_h2 : IntervalIntegrable (fun t => binaryEntropy (a.val t)) volume 0 1 :=
              intervalIntegrable_of_meas_bound hmeas_h2 (C := 1) fun t => by
                rw [abs_of_nonneg (InfoTheory.Known.binaryEntropy_nonneg (a.mem_Icc t).1 (a.mem_Icc t).2)]
                exact InfoTheory.Known.binaryEntropy_le_one (a.mem_Icc t).1 (a.mem_Icc t).2
            have hprod_sub : IntervalIntegrable (fun t => L * (a.val t * (1 - b.val (t + δ)))) volume 0 1 := by
              have hcongr : (fun t => L * (a.val t * (1 - b.val (t + δ)))) =
                  fun t => L * (a.val (t + 0) - a.val t * b.val (t + δ)) := by funext t; rw [add_zero]; ring
              rw [hcongr]
              exact ((hint_act a 0).sub (hint_prod a b δ)).const_mul L
            exact hint_h2.add hprod_sub
          have hlow : L * (a.mean - activityOverlap a b δ) ≤
              ∫ t in (0 : ℝ)..1, macF_S (collisionMac K) .s1 (p.val t) (q.val (t + δ)) := by
            have hprod_sub : IntervalIntegrable (fun t => L * (a.val t * (1 - b.val (t + δ)))) volume 0 1 := by
              have hcongr : (fun t => L * (a.val t * (1 - b.val (t + δ)))) =
                  fun t => L * (a.val (t + 0) - a.val t * b.val (t + δ)) := by funext t; rw [add_zero]; ring
              rw [hcongr]
              exact ((hint_act a 0).sub (hint_prod a b δ)).const_mul L
            have hrhs : L * (a.mean - activityOverlap a b δ) =
                ∫ t in (0 : ℝ)..1, L * (a.val t * (1 - b.val (t + δ))) := by
              unfold ActivityProfile.mean activityOverlap
              rw [intervalIntegral.integral_const_mul]
              congr 1
              have : (fun t => a.val t * (1 - b.val (t + δ))) = fun t => a.val t - a.val t * b.val (t + δ) := by
                funext t; ring
              rw [this, intervalIntegral.integral_sub (by simpa using hint_act a 0) (hint_prod a b δ)]
            rw [hrhs]
            refine intervalIntegral.integral_mono_on (by norm_num) hprod_sub hint_f1 fun t _ => ?_
            have h := (collisionMac_MI_unifActive hKpos
              (a.mem_Icc t).1 (a.mem_Icc t).2 (b.mem_Icc (t + δ)).1 (b.mem_Icc (t + δ)).2).1
            have hh2_nn := InfoTheory.Known.binaryEntropy_nonneg (a.mem_Icc t).1 (a.mem_Icc t).2
            dsimp only [p, q, L] at h ⊢; linarith
          unfold bandOverlapV
          have hmin : min a.mean b.mean ≤ a.mean := min_le_left _ _
          nlinarith
        have h2_ge : L * bandOverlapV α a b ≤ profileIntegral (collisionMac K) .s2 p q δ := by
          unfold profileIntegral
          have hint_f2 : IntervalIntegrable (fun t => macF_S (collisionMac K) .s2 (p.val t) (q.val (t + δ))) volume 0 1 := by
            have heq : (fun t => macF_S (collisionMac K) .s2 (p.val t) (q.val (t + δ))) =
                fun t => binaryEntropy (b.val (t + δ)) + L * ((1 - a.val t) * b.val (t + δ)) := by
              funext t; exact (collisionMac_MI_unifActive hKpos
                (a.mem_Icc t).1 (a.mem_Icc t).2 (b.mem_Icc _).1 (b.mem_Icc _).2).2.1
            rw [heq]
            have hmeas_h2 : Measurable (fun t => binaryEntropy (b.val (t + δ))) :=
              continuous_binaryEntropy.measurable.comp (b.measurable.comp (measurable_id.add_const δ))
            have hint_h2 : IntervalIntegrable (fun t => binaryEntropy (b.val (t + δ))) volume 0 1 :=
              intervalIntegrable_of_meas_bound hmeas_h2 (C := 1) fun t => by
                rw [abs_of_nonneg (InfoTheory.Known.binaryEntropy_nonneg (b.mem_Icc _).1 (b.mem_Icc _).2)]
                exact InfoTheory.Known.binaryEntropy_le_one (b.mem_Icc _).1 (b.mem_Icc _).2
            have hprod_sub : IntervalIntegrable (fun t => L * ((1 - a.val t) * b.val (t + δ))) volume 0 1 := by
              have hcongr : (fun t => L * ((1 - a.val t) * b.val (t + δ))) =
                  fun t => L * (b.val (t + δ) - a.val t * b.val (t + δ)) := by funext t; ring
              rw [hcongr]
              exact ((hint_act b δ).sub (hint_prod a b δ)).const_mul L
            exact hint_h2.add hprod_sub
          have hlow : L * (b.mean - activityOverlap a b δ) ≤
              ∫ t in (0 : ℝ)..1, macF_S (collisionMac K) .s2 (p.val t) (q.val (t + δ)) := by
            have hprod_sub : IntervalIntegrable (fun t => L * ((1 - a.val t) * b.val (t + δ))) volume 0 1 := by
              have hcongr : (fun t => L * ((1 - a.val t) * b.val (t + δ))) =
                  fun t => L * (b.val (t + δ) - a.val t * b.val (t + δ)) := by funext t; ring
              rw [hcongr]
              exact ((hint_act b δ).sub (hint_prod a b δ)).const_mul L
            have hrhs : L * (b.mean - activityOverlap a b δ) =
                ∫ t in (0 : ℝ)..1, L * ((1 - a.val t) * b.val (t + δ)) := by
              unfold ActivityProfile.mean activityOverlap
              rw [← hint_shift b δ, intervalIntegral.integral_const_mul]
              congr 1
              have : (fun t => (1 - a.val t) * b.val (t + δ)) = fun t => b.val (t + δ) - a.val t * b.val (t + δ) := by
                funext t; ring
              rw [this, intervalIntegral.integral_sub (hint_act b δ) (hint_prod a b δ)]
            rw [hrhs]
            refine intervalIntegral.integral_mono_on (by norm_num) hprod_sub hint_f2 fun t _ => ?_
            have h := (collisionMac_MI_unifActive hKpos
              (a.mem_Icc t).1 (a.mem_Icc t).2 (b.mem_Icc (t + δ)).1 (b.mem_Icc (t + δ)).2).2.1
            have hh2_nn := InfoTheory.Known.binaryEntropy_nonneg (b.mem_Icc (t + δ)).1 (b.mem_Icc (t + δ)).2
            dsimp only [p, q, L] at h ⊢; linarith
          unfold bandOverlapV
          have hmin : min a.mean b.mean ≤ b.mean := min_le_right _ _
          nlinarith
        cases S with
        | s1 =>
          have hw : weightSum .s1 1 1 = 1 := by norm_num [weightSum, rateSum]
          rw [hw, div_one, one_mul]; exact h1_ge
        | s2 =>
          have hw : weightSum .s2 1 1 = 1 := by norm_num [weightSum, rateSum]
          rw [hw, div_one, one_mul]; exact h2_ge
        | s12 =>
          have hw : weightSum .s12 1 1 = 2 := by norm_num [weightSum, rateSum]
          rw [hw]
          have h12_eq : profileIntegral (collisionMac K) .s12 p q δ =
              profileIntegral (collisionMac K) .s1 p q δ + profileIntegral (collisionMac K) .s2 p q δ := by
            unfold profileIntegral
            have hpt : ∀ t, macF_S (collisionMac K) .s12 (p.val t) (q.val (t + δ)) =
                macF_S (collisionMac K) .s1 (p.val t) (q.val (t + δ)) +
                macF_S (collisionMac K) .s2 (p.val t) (q.val (t + δ)) := fun t =>
              (collisionMac_MI_unifActive hKpos
                (a.mem_Icc t).1 (a.mem_Icc t).2 (b.mem_Icc _).1 (b.mem_Icc _).2).2.2
            simp_rw [hpt]
            have hint1 : IntervalIntegrable (fun t => macF_S (collisionMac K) .s1 (p.val t) (q.val (t + δ))) volume 0 1 := by
              have heq : (fun t => macF_S (collisionMac K) .s1 (p.val t) (q.val (t + δ))) =
                  fun t => binaryEntropy (a.val t) + L * (a.val (t + 0) - a.val t * b.val (t + δ)) := by
                funext t
                have h := (collisionMac_MI_unifActive hKpos
                  (a.mem_Icc t).1 (a.mem_Icc t).2 (b.mem_Icc (t + δ)).1 (b.mem_Icc (t + δ)).2).1
                dsimp only [p, q]
                rw [h, add_zero]; dsimp only [L]; ring
              rw [heq]
              exact (intervalIntegrable_of_meas_bound (continuous_binaryEntropy.measurable.comp a.measurable) (C := 1) fun t => by
                dsimp only [Function.comp_apply]
                rw [abs_of_nonneg (InfoTheory.Known.binaryEntropy_nonneg (a.mem_Icc t).1 (a.mem_Icc t).2)]
                exact InfoTheory.Known.binaryEntropy_le_one (a.mem_Icc t).1 (a.mem_Icc t).2).add
                (((hint_act a 0).sub (hint_prod a b δ)).const_mul L)
            have hint2 : IntervalIntegrable (fun t => macF_S (collisionMac K) .s2 (p.val t) (q.val (t + δ))) volume 0 1 := by
              have heq : (fun t => macF_S (collisionMac K) .s2 (p.val t) (q.val (t + δ))) =
                  fun t => binaryEntropy (b.val (t + δ)) + L * (b.val (t + δ) - a.val t * b.val (t + δ)) := by
                funext t
                have h := (collisionMac_MI_unifActive hKpos
                  (a.mem_Icc t).1 (a.mem_Icc t).2 (b.mem_Icc (t + δ)).1 (b.mem_Icc (t + δ)).2).2.1
                dsimp only [p, q]
                rw [h]; dsimp only [L]; ring
              rw [heq]
              exact (intervalIntegrable_of_meas_bound
                (continuous_binaryEntropy.measurable.comp (b.measurable.comp (measurable_id.add_const δ))) (C := 1) fun t => by
                dsimp only [Function.comp_apply, id_eq]
                rw [abs_of_nonneg (InfoTheory.Known.binaryEntropy_nonneg (b.mem_Icc (t + δ)).1 (b.mem_Icc (t + δ)).2)]
                exact InfoTheory.Known.binaryEntropy_le_one (b.mem_Icc (t + δ)).1 (b.mem_Icc (t + δ)).2).add
                (((hint_act b δ).sub (hint_prod a b δ)).const_mul L)
            exact intervalIntegral.integral_add hint1 hint2
          rw [h12_eq]; linarith
  · -- Upper bound: `profileUpperBound (collisionMac K) α 1 1 ≤ 1 + L * cStar α`
    apply csSup_le
    · let c0 : PhaseProfile (Fin (K + 1)) :=
        { val := fun _ => uniformActiveDist K hKpos 0 le_rfl zero_le_one
          measurable := fun _ => measurable_const
          periodic := fun _ => rfl }
      exact ⟨_, c0, c0, rfl⟩
    · rintro _ ⟨p, q, rfl⟩
      let a : ActivityProfile :=
        { val := fun t => 1 - (p.val t).pmf 0
          measurable := measurable_const.sub (p.measurable 0)
          periodic := fun t => by simp [p.periodic t]
          mem_Icc := fun t => ⟨by
            have := Finset.single_le_sum (fun x _ => (p.val t).nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
            linarith [(p.val t).sum_one], by linarith [(p.val t).nonneg 0]⟩ }
      let b : ActivityProfile :=
        { val := fun t => 1 - (q.val t).pmf 0
          measurable := measurable_const.sub (q.measurable 0)
          periodic := fun t => by simp [q.periodic t]
          mem_Icc := fun t => ⟨by
            have := Finset.single_le_sum (fun x _ => (q.val t).nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
            linarith [(q.val t).sum_one], by linarith [(q.val t).nonneg 0]⟩ }
      have hc_ge : bandOverlapV α a b ≤ cStar α := le_csSup hbdd_c ⟨a, b, rfl⟩
      have hmin_le : ∀ δ : ℝ, |δ| ≤ α →
          Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
            sInf { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ v = (1 / weightSum S 1 1) * profileIntegral (collisionMac K) S p q δ' }) ≤
          1 + L * (min a.mean b.mean - activityOverlap a b δ) := by
        intro δ hδ
        have h1_le : Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
            sInf { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ v = (1 / weightSum S 1 1) * profileIntegral (collisionMac K) S p q δ' }) ≤
            1 + L * (a.mean - activityOverlap a b δ) := by
          refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s1)) ?_
          have hbdd_b : BddBelow { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ v = (1 / weightSum .s1 1 1) * profileIntegral (collisionMac K) .s1 p q δ' } := by
            refine ⟨0, ?_⟩; rintro _ ⟨δ', _, rfl⟩
            have hw : weightSum .s1 1 1 = 1 := by norm_num [weightSum, rateSum]
            rw [hw, div_one, one_mul]
            exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => condMutualInfo_nonneg _
          refine le_trans (csInf_le hbdd_b ⟨δ, hδ, rfl⟩) ?_
          have hw : weightSum .s1 1 1 = 1 := by norm_num [weightSum, rateSum]
          rw [hw, div_one, one_mul]; unfold profileIntegral
          by_cases hint : IntervalIntegrable (fun t => macF_S (collisionMac K) .s1 (p.val t) (q.val (t + δ))) volume 0 1
          · have hint_a0 : IntervalIntegrable a.val volume 0 1 := by simpa using hint_act a 0
            have hprod_int : IntervalIntegrable (fun t => 1 + L * (a.val t * (1 - b.val (t + δ)))) volume 0 1 := by
              have h1 : (fun t => 1 + L * (a.val t * (1 - b.val (t + δ)))) =
                  fun t => 1 + L * (a.val (t + 0) - a.val t * b.val (t + δ)) := by funext t; rw [add_zero]; ring
              rw [h1]; exact intervalIntegrable_const.add (((hint_act a 0).sub (hint_prod a b δ)).const_mul L)
            have hrhs : 1 + L * (a.mean - activityOverlap a b δ) =
                ∫ t in (0 : ℝ)..1, (1 + L * (a.val t * (1 - b.val (t + δ)))) := by
              unfold ActivityProfile.mean activityOverlap
              have h1 : (fun t => 1 + L * (a.val t * (1 - b.val (t + δ)))) =
                  fun t => 1 + L * (a.val t - a.val t * b.val (t + δ)) := by funext t; ring
              rw [h1, intervalIntegral.integral_add intervalIntegrable_const
                ((hint_a0.sub (hint_prod a b δ)).const_mul L),
                intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
                intervalIntegral.integral_sub hint_a0 (hint_prod a b δ)]
              simp
            rw [hrhs]
            refine intervalIntegral.integral_mono_on (by norm_num) hint hprod_int fun t _ => ?_
            have h := (collisionMac_MI_bounds hKpos (p.val t) (q.val (t + δ))).1
            have hh2 : binaryEntropy (a.val t) ≤ 1 := InfoTheory.Known.binaryEntropy_le_one (a.mem_Icc t).1 (a.mem_Icc t).2
            dsimp only [a, b, L] at h hh2 ⊢; linarith
          · rw [intervalIntegral.integral_undef hint]
            have hnn : 0 ≤ a.mean - activityOverlap a b δ := by
              unfold ActivityProfile.mean activityOverlap
              rw [← intervalIntegral.integral_sub (by simpa using hint_act a 0) (hint_prod a b δ)]
              exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
                nlinarith [(a.mem_Icc t).1, (b.mem_Icc (t + δ)).2]
            nlinarith
        have h2_le : Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
            sInf { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ v = (1 / weightSum S 1 1) * profileIntegral (collisionMac K) S p q δ' }) ≤
            1 + L * (b.mean - activityOverlap a b δ) := by
          refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s2)) ?_
          have hbdd_b : BddBelow { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ v = (1 / weightSum .s2 1 1) * profileIntegral (collisionMac K) .s2 p q δ' } := by
            refine ⟨0, ?_⟩; rintro _ ⟨δ', _, rfl⟩
            have hw : weightSum .s2 1 1 = 1 := by norm_num [weightSum, rateSum]
            rw [hw, div_one, one_mul]
            exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => condMutualInfo_nonneg _
          refine le_trans (csInf_le hbdd_b ⟨δ, hδ, rfl⟩) ?_
          have hw : weightSum .s2 1 1 = 1 := by norm_num [weightSum, rateSum]
          rw [hw, div_one, one_mul]; unfold profileIntegral
          by_cases hint : IntervalIntegrable (fun t => macF_S (collisionMac K) .s2 (p.val t) (q.val (t + δ))) volume 0 1
          · have hprod_int : IntervalIntegrable (fun t => 1 + L * ((1 - a.val t) * b.val (t + δ))) volume 0 1 := by
              have h1 : (fun t => 1 + L * ((1 - a.val t) * b.val (t + δ))) =
                  fun t => 1 + L * (b.val (t + δ) - a.val t * b.val (t + δ)) := by funext t; ring
              rw [h1]; exact intervalIntegrable_const.add (((hint_act b δ).sub (hint_prod a b δ)).const_mul L)
            have hrhs : 1 + L * (b.mean - activityOverlap a b δ) =
                ∫ t in (0 : ℝ)..1, (1 + L * ((1 - a.val t) * b.val (t + δ))) := by
              unfold ActivityProfile.mean activityOverlap
              rw [← hint_shift b δ]
              have h1 : (fun t => 1 + L * ((1 - a.val t) * b.val (t + δ))) =
                  fun t => 1 + L * (b.val (t + δ) - a.val t * b.val (t + δ)) := by funext t; ring
              rw [h1, intervalIntegral.integral_add intervalIntegrable_const
                (((hint_act b δ).sub (hint_prod a b δ)).const_mul L),
                intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
                intervalIntegral.integral_sub (hint_act b δ) (hint_prod a b δ)]
              simp
            rw [hrhs]
            refine intervalIntegral.integral_mono_on (by norm_num) hint hprod_int fun t _ => ?_
            have h := (collisionMac_MI_bounds hKpos (p.val t) (q.val (t + δ))).2.1
            have hh2 : binaryEntropy (b.val (t + δ)) ≤ 1 := InfoTheory.Known.binaryEntropy_le_one (b.mem_Icc _).1 (b.mem_Icc _).2
            dsimp only [a, b, L] at h hh2 ⊢; linarith
          · rw [intervalIntegral.integral_undef hint]
            have hnn : 0 ≤ b.mean - activityOverlap a b δ := by
              unfold ActivityProfile.mean activityOverlap
              rw [← hint_shift b δ, ← intervalIntegral.integral_sub (hint_act b δ) (hint_prod a b δ)]
              exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
                nlinarith [(a.mem_Icc t).2, (b.mem_Icc (t + δ)).1]
            nlinarith
        rcases le_total a.mean b.mean with h | h
        · rw [min_eq_left h]; exact h1_le
        · rw [min_eq_right h]; exact h2_le
      set Rval := Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        sInf { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ v = (1 / weightSum S 1 1) * profileIntegral (collisionMac K) S p q δ' })
      have hov_bound : sSup { x : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ x = activityOverlap a b δ } ≤
          min a.mean b.mean - (Rval - 1) / L := by
        apply csSup_le
        · exact ⟨_, 0, by simp [hα0.le], rfl⟩
        · rintro _ ⟨δ, hδ, rfl⟩
          have h := hmin_le δ hδ
          have : Rval - 1 ≤ L * (min a.mean b.mean - activityOverlap a b δ) := by linarith
          have := (div_le_iff₀ hL_pos).mpr (by linarith : Rval - 1 ≤ (min a.mean b.mean - activityOverlap a b δ) * L)
          linarith
      have hV_ge : (Rval - 1) / L ≤ bandOverlapV α a b := by
        unfold bandOverlapV; linarith
      have : Rval - 1 ≤ L * bandOverlapV α a b := by
        have := (div_le_iff₀ hL_pos).mp hV_ge; linarith
      nlinarith

/-! ### Part 2: Continuum Upper Bounds `cStar α ≤ min (mStar (E_alpha α)) ((1 + etaAlpha α) / 4)` -/

/-- Discrete cell-averaging upper bound: for any `a, b : ActivityProfile`, `α ∈ (0, 1)`, and `ε > 0`,
    for all sufficiently large `n`, `bandOverlapV α a b ≤ discV n ⌊α n⌋ (cellAvg a) (cellAvg b) + ε`. -/
lemma bandOverlapV_le_discV_add (a b : ActivityProfile) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
      let d := Nat.floor (α * (n : ℝ))
      bandOverlapV α a b ≤ discV n d (cellAvgVal n a.val) (cellAvgVal n b.val) + ε := by
  obtain ⟨Na, hNa⟩ := cellAvgFn_L1_tendsto a.measurable zero_le_one
    (fun t => by rw [abs_of_nonneg (a.mem_Icc t).1]; exact (a.mem_Icc t).2) (ε / 2) (by positivity)
  obtain ⟨Nb, hNb⟩ := cellAvgFn_L1_tendsto b.measurable zero_le_one
    (fun t => by rw [abs_of_nonneg (b.mem_Icc t).1]; exact (b.mem_Icc t).2) (ε / 2) (by positivity)
  refine ⟨max 1 (max Na Nb), fun n hn hnN => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let d := Nat.floor (α * (n : ℝ))
  let an : Fin n → ℝ := cellAvgVal n a.val
  let bn : Fin n → ℝ := cellAvgVal n b.val
  have han01 : ∀ j, 0 ≤ an j ∧ an j ≤ 1 := cellAvgVal_mem_Icc a hn
  have hbn01 : ∀ j, 0 ≤ bn j ∧ bn j ≤ 1 := cellAvgVal_mem_Icc b hn
  have hmean_a : (1 / (n : ℝ)) * ∑ j : Fin n, an j = a.mean := by
    unfold ActivityProfile.mean an cellAvgVal
    rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
    exact (intervalIntegral_split_cells hn a.val fun j =>
      intervalIntegrable_of_meas_bound a.measurable (C := 1) fun t => by
        rw [abs_of_nonneg (a.mem_Icc t).1]; exact (a.mem_Icc t).2).symm
  have hmean_b : (1 / (n : ℝ)) * ∑ j : Fin n, bn j = b.mean := by
    unfold ActivityProfile.mean bn cellAvgVal
    rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
    exact (intervalIntegral_split_cells hn b.val fun j =>
      intervalIntegrable_of_meas_bound b.measurable (C := 1) fun t => by
        rw [abs_of_nonneg (b.mem_Icc t).1]; exact (b.mem_Icc t).2).symm
  have hd_lt_n : d < n := by
    have h1 : (d : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : α * (n : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hmod_d : d % n = d := Nat.mod_eq_of_lt hd_lt_n
  unfold bandOverlapV discV
  dsimp only
  rw [dite_eq_right hn.ne', hmean_a, hmean_b]
  have hidx_eq : ∀ (j : Fin n) (s : Fin (2 * d + 1)),
      (⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨(j.val + s.val + (n - d)) % n, Nat.mod_lt _ hn⟩ := fun j s => by
    apply Fin.ext; dsimp only; rw [hmod_d]; congr 1; omega
  change min a.mean b.mean - sSup { x : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ x = activityOverlap a b δ } ≤
      (min a.mean b.mean - Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (2 * d + 1) =>
        (1 / (n : ℝ)) * ∑ j : Fin n, an j * bn ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩)) + ε
  simp_rw [hidx_eq]
  suffices hsup : Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (2 * d + 1) =>
      (1 / (n : ℝ)) * ∑ j : Fin n, an j * bn ⟨(j.val + s.val + (n - d)) % n, Nat.mod_lt _ hn⟩) ≤
      sSup { x : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ x = activityOverlap a b δ } + ε by linarith
  apply Finset.sup'_le; intro s _
  let sInt : ℤ := (s.val : ℤ) - (d : ℤ)
  have hs_abs : |((sInt : ℝ) / (n : ℝ))| ≤ α := by
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    have hs_le : (s.val : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : s.val ≤ 2 * d)
    have h1 : |(sInt : ℝ)| ≤ (d : ℝ) := by
      rw [abs_le]; constructor <;> (dsimp [sInt]; push_cast; linarith)
    exact le_trans h1 (Nat.floor_le (by positivity))
  have hdisc_eq : (1 / (n : ℝ)) * ∑ j : Fin n, an j * bn ⟨(j.val + s.val + (n - d)) % n, Nat.mod_lt _ hn⟩ =
      activityOverlap (stepActivityProfile hn an han01) (stepActivityProfile hn bn hbn01) ((sInt : ℝ) / (n : ℝ)) := by
    have haff := stepIdx_integral_affine hn (fun j k => an j * bn k) sInt (θ := 0) le_rfl zero_le_one
    simp only [add_zero, sub_zero, one_mul, zero_mul] at haff
    unfold activityOverlap stepActivityProfile; dsimp only
    rw [haff]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; apply Fin.ext; dsimp only [sInt]
    have hd_le_n : d ≤ n := by
      have : (d : ℝ) ≤ (n : ℝ) :=
        calc (d : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
          _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hα1.le hn_pos.le
          _ = (n : ℝ) := one_mul _
      exact_mod_cast this
    have hmod_eq : (((j.val : ℤ) + ((s.val : ℤ) - (d : ℤ))) % (n : ℤ)) =
        (((j.val + s.val + (n - d)) % n : ℕ) : ℤ) := by
      rw [Int.natCast_emod]
      have heq : ((j.val + s.val + (n - d) : ℕ) : ℤ) = (j.val : ℤ) + ((s.val : ℤ) - (d : ℤ)) + (n : ℤ) := by omega
      rw [heq, Int.add_emod_right]
    have hnn := Int.emod_nonneg ((j.val : ℤ) + ((s.val : ℤ) - (d : ℤ))) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
    omega
  rw [hdisc_eq]
  have hov_le_sup : activityOverlap a b ((sInt : ℝ) / (n : ℝ)) ≤
      sSup { x : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ x = activityOverlap a b δ } :=
    le_csSup ⟨1, by rintro _ ⟨δ', _, rfl⟩; exact activityOverlap_le_one a b δ'⟩ ⟨(sInt : ℝ) / (n : ℝ), hs_abs, rfl⟩
  -- Bound `activityOverlap (step an) (step bn) δ - activityOverlap a b δ ≤ ∫ |an - a| + ∫ |bn - b| ≤ ε`!
  set δ := (sInt : ℝ) / (n : ℝ)
  have hdiff_le : activityOverlap (stepActivityProfile hn an han01) (stepActivityProfile hn bn hbn01) δ -
      activityOverlap a b δ ≤ ε := by
    unfold activityOverlap stepActivityProfile; dsimp only
    have hint1 : IntervalIntegrable (fun t => an (stepIdx n hn t) * bn (stepIdx n hn (t + δ))) volume 0 1 :=
      intervalIntegrable_of_meas_bound
        (((measurable_of_countable an).comp (stepIdx_measurable n hn)).mul
          ((measurable_of_countable bn).comp ((stepIdx_measurable n hn).comp (measurable_id.add_const δ)))) (C := 1) fun t => by
        have h1 := han01 (stepIdx n hn t); have h2 := hbn01 (stepIdx n hn (t + δ))
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]; nlinarith
    have hint2 : IntervalIntegrable (fun t => a.val t * b.val (t + δ)) volume 0 1 :=
      intervalIntegrable_of_meas_bound
        (a.measurable.mul (b.measurable.comp (measurable_id.add_const δ))) (C := 1) fun t => by
        have h1 := a.mem_Icc t; have h2 := b.mem_Icc (t + δ)
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]; nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hint_da : IntervalIntegrable (fun t => |cellAvgFn n hn a.val t - a.val t|) volume 0 1 :=
      intervalIntegrable_of_meas_bound
        (continuous_abs.measurable.comp (((measurable_of_countable an).comp (stepIdx_measurable n hn)).sub a.measurable)) (C := 2) fun t => by
        have h1 := han01 (stepIdx n hn t); have h2 := a.mem_Icc t
        dsimp only [Function.comp_apply, cellAvgFn, an] at h1 ⊢
        rw [abs_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hint_db : IntervalIntegrable (fun t => |cellAvgFn n hn b.val (t + δ) - b.val (t + δ)|) volume 0 1 :=
      intervalIntegrable_of_meas_bound
        (continuous_abs.measurable.comp
          (((measurable_of_countable bn).comp ((stepIdx_measurable n hn).comp (measurable_id.add_const δ))).sub
            (b.measurable.comp (measurable_id.add_const δ)))) (C := 2) fun t => by
        have h1 := hbn01 (stepIdx n hn (t + δ)); have h2 := b.mem_Icc (t + δ)
        dsimp only [Function.comp_apply, cellAvgFn, bn] at h1 ⊢
        rw [abs_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hpt : ∀ t : ℝ, an (stepIdx n hn t) * bn (stepIdx n hn (t + δ)) - a.val t * b.val (t + δ) ≤
        |cellAvgFn n hn a.val t - a.val t| + |cellAvgFn n hn b.val (t + δ) - b.val (t + δ)| := fun t => by
      have heq : an (stepIdx n hn t) * bn (stepIdx n hn (t + δ)) - a.val t * b.val (t + δ) =
          (an (stepIdx n hn t) - a.val t) * bn (stepIdx n hn (t + δ)) +
          a.val t * (bn (stepIdx n hn (t + δ)) - b.val (t + δ)) := by ring
      rw [heq]
      have h1 : (an (stepIdx n hn t) - a.val t) * bn (stepIdx n hn (t + δ)) ≤ |an (stepIdx n hn t) - a.val t| := by
        calc _ ≤ |an (stepIdx n hn t) - a.val t| * bn (stepIdx n hn (t + δ)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hbn01 _).1
          _ ≤ |an (stepIdx n hn t) - a.val t| * 1 := mul_le_mul_of_nonneg_left (hbn01 _).2 (abs_nonneg _)
          _ = |an (stepIdx n hn t) - a.val t| := mul_one _
      have h2 : a.val t * (bn (stepIdx n hn (t + δ)) - b.val (t + δ)) ≤ |bn (stepIdx n hn (t + δ)) - b.val (t + δ)| := by
        calc _ ≤ a.val t * |bn (stepIdx n hn (t + δ)) - b.val (t + δ)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (a.mem_Icc t).1
          _ ≤ 1 * |bn (stepIdx n hn (t + δ)) - b.val (t + δ)| := mul_le_mul_of_nonneg_right (a.mem_Icc t).2 (abs_nonneg _)
          _ = |bn (stepIdx n hn (t + δ)) - b.val (t + δ)| := one_mul _
      dsimp only [cellAvgFn]; linarith
    have hle_int := intervalIntegral.integral_mono_on (by norm_num) (hint1.sub hint2) (hint_da.add hint_db) (fun t _ => hpt t)
    rw [intervalIntegral.integral_add hint_da hint_db] at hle_int
    have hper_b : Function.Periodic (fun t => |cellAvgFn n hn b.val t - b.val t|) 1 := fun t => by
      dsimp only [cellAvgFn]; rw [stepIdx_periodic, b.periodic t]
    have hshift_b : ∫ t in (0 : ℝ)..1, |cellAvgFn n hn b.val (t + δ) - b.val (t + δ)| =
        ∫ t in (0 : ℝ)..1, |cellAvgFn n hn b.val t - b.val t| :=
      periodic_integral_shift hper_b
        (continuous_abs.measurable.comp (((measurable_of_countable bn).comp (stepIdx_measurable n hn)).sub b.measurable))
        (C := 2) (fun t => by
          have h1 := hbn01 (stepIdx n hn t); have h2 := b.mem_Icc t
          dsimp only [Function.comp_apply, cellAvgFn, bn] at h1 ⊢
          rw [abs_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]) δ
    rw [hshift_b] at hle_int
    have ha_eps := hNa n hn (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN)
    have hb_eps := hNb n hn (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN)
    linarith
  linarith

/-- Convergence of `dirichletPhi n ⌊α n⌋ 1 → sin(2πα) / (2πα)` as `n → ∞`. -/
lemma tendsto_dirichletPhi_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ => dirichletPhi n (Nat.floor (α * (n : ℝ))) 1) atTop
      (𝓝 (Real.sin (2 * Real.pi * α) / (2 * Real.pi * α))) := by
  -- `dirichletPhi n d 1 = sin(π (2d+1)/n) / (π (2d+1)/n) * ((π/n) / sin(π/n))`!
  -- Actually `sin(π (2d+1)/n) → sin(2πα)` and `(2d+1) * sin(π/n) = ((2d+1)/n) * (n * sin(π/n)) → (2α) * π`!
  have hratio : Tendsto (fun n : ℕ => ((2 * Nat.floor (α * (n : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (2 * α)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 2 * α - 1 / (n : ℝ))
      (h := fun n : ℕ => 2 * α + 1 / (n : ℝ)) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hn_pos]; push_cast
      have := Nat.lt_floor_add_one (α * (n : ℝ))
      field_simp [hn_pos.ne']; linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hn_pos]; push_cast
      have := Nat.floor_le (by positivity : 0 ≤ α * (n : ℝ))
      field_simp [hn_pos.ne']; linarith
  have hnum : Tendsto (fun n : ℕ => Real.sin (Real.pi * (1 : ℝ) * ((2 * Nat.floor (α * (n : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 (Real.sin (2 * Real.pi * α))) := by
    have harg : Tendsto (fun n : ℕ => Real.pi * (1 : ℝ) * ((2 * Nat.floor (α * (n : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 (2 * Real.pi * α)) := by
      have := hratio.const_mul Real.pi
      simpa [mul_div_assoc, mul_comm, mul_assoc, mul_left_comm] using this
    exact Real.continuous_sin.continuousAt.tendsto.comp harg
  have hnsin : Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (Real.pi * (1 : ℝ) / (n : ℝ))) atTop (𝓝 Real.pi) := by
    have h0 : Tendsto (fun n : ℕ => Real.pi / (n : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_div_atTop_nhds_zero_nat Real.pi, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (div_pos Real.pi_pos (by exact_mod_cast hn)).ne'
    have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hslope : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      simpa [div_eq_inv_mul] using hd.tendsto_slope_zero
    have hcomp := (hslope.comp h0).const_mul Real.pi
    simp only [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (by exact_mod_cast hn : (0 : ℝ) < n).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp [Function.comp]; field_simp [hn_ne, hpi_ne]
  have hden : Tendsto (fun n : ℕ => ((2 * Nat.floor (α * (n : ℝ)) + 1 : ℕ) : ℝ) * Real.sin (Real.pi * (1 : ℝ) / (n : ℝ)))
      atTop (𝓝 (2 * Real.pi * α)) := by
    have hprod := hratio.mul hnsin
    have hlim : 2 * α * Real.pi = 2 * Real.pi * α := by ring
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (by exact_mod_cast hn : (0 : ℝ) < n).ne'
    field_simp [hn_ne]
  have hdiv := hnum.div hden (by positivity : 2 * Real.pi * α ≠ 0)
  exact hdiv.congr fun n => by unfold dirichletPhi; simp

/-- Proposition 1(2) Fourier–Dirichlet continuum bound: for `0 < α < 1 / 2`,
    `cStar α ≤ (1 + etaAlpha α) / 4`. -/
theorem cStar_le_fourier {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    cStar α ≤ (1 + etaAlpha α) / 4 := by
  apply csSup_le
  · let c0 : ActivityProfile :=
      { val := fun _ => 0, measurable := measurable_const, periodic := fun _ => rfl, mem_Icc := fun _ => ⟨le_rfl, zero_le_one⟩ }
    exact ⟨_, c0, c0, rfl⟩
  · rintro _ ⟨a, b, rfl⟩
    apply le_of_forall_pos_le_add; intro ε hε
    obtain ⟨N₁, hN₁⟩ := bandOverlapV_le_discV_add a b hα0 (by linarith) (ε := ε / 2) (by positivity)
    have hlim := tendsto_dirichletPhi_one hα0 hα1
    have hmax_lim : Tendsto (fun n : ℕ => (1 + max (1 / 2) (dirichletPhi n (Nat.floor (α * (n : ℝ))) 1)) / 4)
        atTop (𝓝 ((1 + etaAlpha α) / 4)) := by
      unfold etaAlpha
      exact (tendsto_const_nhds.add (tendsto_const_nhds.max hlim)).div_const 4
    rw [Metric.tendsto_atTop] at hmax_lim
    obtain ⟨N₂, hN₂⟩ := hmax_lim (ε / 2) (by positivity)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (max (1 / α) (1 / (1 / 2 - α)))
    let n := max (max 3 N₁) (max N₂ N₃)
    have hn_pos : 0 < n := by omega
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hd_ge1 : 1 ≤ Nat.floor (α * (n : ℝ)) := by
      apply Nat.le_floor
      have h1 : 1 / α < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN₃)
        (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
      have : 1 < (n : ℝ) * α := (div_lt_iff₀ hα0).mp h1
      push_cast; linarith
    have hm0_le : 2 * Nat.floor (α * (n : ℝ)) + 1 ≤ n := by
      have h1 : 1 / (1 / 2 - α) < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN₃)
        (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
      have h2 : 1 < (n : ℝ) * (1 / 2 - α) := (div_lt_iff₀ (by linarith)).mp h1
      have h3 : (Nat.floor (α * (n : ℝ)) : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
      have h4 : ((2 * Nat.floor (α * (n : ℝ)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast h4
    have hV_le := hN₁ n hn_pos (le_trans (le_max_right _ _) (le_max_left _ _))
    have han01 : ∀ j : Fin n, 0 ≤ cellAvgVal n a.val j ∧ cellAvgVal n a.val j ≤ 1 := cellAvgVal_mem_Icc a hn_pos
    have hbn01 : ∀ j : Fin n, 0 ≤ cellAvgVal n b.val j ∧ cellAvgVal n b.val j ≤ 1 := cellAvgVal_mem_Icc b hn_pos
    have hfour := discV_le_fourier (by omega : 3 ≤ 2 * Nat.floor (α * (n : ℝ)) + 1) hm0_le _ _ han01 hbn01
    have hdist := hN₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at hdist
    linarith

set_option maxHeartbeats 400000 in
/-- Convergence of the discrete subadditivity expectation `E_disc n ⌊α n⌋ → E_alpha α` as `n → ∞`. -/
lemma tendsto_E_disc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ => E_disc n (Nat.floor (α * (n : ℝ)))) atTop (𝓝 (E_alpha α)) := by
  -- Express `E_alpha α` via its finite step decomposition:
  -- For `K = ⌈1 / (4 α)⌉`, on `(2(k-1)α, 2kα] ∩ (0, 1/2]` the integrand `max 1 ⌈x / (2α)⌉` equals `k`!
  -- Actually, `E_alpha α = 2 * ∑_{k = 1}^{K} k * (min (1/2) (2kα) - min (1/2) (2(k-1)α))`
  -- = `2 * (1/2 * K - ∑_{k = 1}^{K - 1} 2 k α) = K - 4 α * K * (K - 1) / 2`!
  -- Wait: check that! `max 1 ⌈x / (2α)⌉ = 1 + ∑_{j = 1}^{K - 1} 1_{(2 j α, 1/2]}(x)` for `x ∈ (0, 1/2]`!
  -- OH!! THAT IDENTITY MAKES BOTH `E_alpha α` AND `E_disc n d` TRIVIAL!!
  -- Check: for ANY real `y > 0` and integer `K` with `y ≤ K`:
  -- `max 1 ⌈y⌉ = 1 + #{j ∈ {1, ..., K - 1} : j < y}`!
  -- YES!! Because `⌈y⌉ = 1 + #{j ≥ 1 : j < y}`!!
  -- Integrating over `x ∈ (0, 1/2]` (`y = x / (2α) ≤ 1 / (4α) ≤ K`):
  -- `E_alpha α = 2 * ∫_0^{1/2} (1 + ∑_{j = 1}^{K-1} 1_{2jα < x}) dx = 1 + 2 * ∑_{j = 1}^{K-1} (1/2 - 2 j α)_+`!
  -- And on `Fin n`: `max 1 ⌈leeDist n u / (2 d)⌉ = 1 + #{j ∈ {1, ..., K} : 2 j d < leeDist n u}`!
  -- Averaging over `u : Fin n`:
  -- `E_disc n d = 1 + (1 / n) ∑_{j = 1}^{K} #{u : Fin n | leeDist n u > 2 j d}`!
  -- And `(1 / n) * #{u : Fin n | leeDist n u > 2 j d} = max 0 (1 - (4 j d + 1) / n) → max 0 (1 - 4 j α) = 2 * (1/2 - 2 j α)_+`!!
  -- WHOA!! ZERO Riemann-sum machinery needed — just a FINITE sum over `j = 1, ..., K`!!
  let K : ℕ := Nat.ceil (1 / (2 * α)) + 2
  have hK_ge : 1 / (4 * α) ≤ (K : ℝ) := by
    have h1 : 1 / (4 * α) ≤ 1 / (2 * α) := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact le_trans h1 (le_trans (Nat.le_ceil _) (by dsimp [K]; push_cast; linarith))
  -- Step 1: Closed-form identity `E_alpha α = 1 + ∑ j ∈ Finset.Ico 1 K, max 0 (1 - 4 * (j : ℝ) * α)`!
  have hE_alpha_eq : E_alpha α = 1 + ∑ j ∈ Finset.Ico 1 K, max (0 : ℝ) (1 - 4 * (j : ℝ) * α) := by
    unfold E_alpha
    have hpt : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
        max (1 : ℝ) (Nat.ceil (x / (2 * α)) : ℝ) =
        1 + ∑ j ∈ Finset.Ico 1 K, if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0 := by
      intro x hx0 hx12
      have hpos : 0 < x / (2 * α) := div_pos hx0 (by positivity)
      have hleK : x / (2 * α) ≤ (K : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ (K : ℝ) * (4 * α) := (div_le_iff₀ (by positivity)).mp hK_ge
        nlinarith
      set c := Nat.ceil (x / (2 * α))
      have hc_ge1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.le_ceil (x / (2 * α)); rw [show Nat.ceil (x / (2 * α)) = 0 from h0] at this; simp at this; linarith)
      have hc_leK : c ≤ K := Nat.ceil_le.mpr hleK
      rw [max_eq_right (by exact_mod_cast hc_ge1)]
      have hfilt : (Finset.Ico 1 K).filter (fun j : ℕ => 2 * (j : ℝ) * α < x) = Finset.Ico 1 c := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hj1, _⟩, hlt⟩
          refine ⟨hj1, Nat.lt_ceil.mpr ?_⟩
          rw [lt_div_iff₀ (by positivity)]; linarith
        · rintro ⟨hj1, hjc⟩
          refine ⟨⟨hj1, by omega⟩, ?_⟩
          have := Nat.lt_ceil.mp hjc
          rw [lt_div_iff₀ (by positivity)] at this; linarith
      rw [Finset.sum_boole, hfilt, Nat.card_Ico]
      push_cast; rw [Nat.cast_sub hc_ge1, Nat.cast_one]; ring
    have hint_ind : ∀ j : ℕ, IntervalIntegrable (fun x : ℝ => if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) volume 0 (1 / 2) := fun j =>
      intervalIntegrable_of_meas_bound
        (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const) (C := 1) fun x => by
        by_cases h : 2 * (j : ℝ) * α < x <;> simp [h]
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), max (1 : ℝ) (Nat.ceil (x / (2 * α)) : ℝ) =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 + ∑ j ∈ Finset.Ico 1 K, if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.mem_Ioc] at hx
      exact hpt x hx.1 hx.2
    have hint_sum : IntervalIntegrable (fun x => ∑ j ∈ Finset.Ico 1 K, if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) volume 0 (1 / 2) := by
      have hfn : (fun x => ∑ j ∈ Finset.Ico 1 K, if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.Ico 1 K, (fun x => if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) := by
        funext x; simp [Finset.sum_apply]
      rw [hfn]; exact IntervalIntegrable.sum _ fun j _ => hint_ind j
    have hint_fsum : ∀ s : Finset ℕ,
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (∑ j ∈ s, if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) =
        ∑ j ∈ s, ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hstep : (fun x => ∑ j ∈ insert a s, if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) =
            fun x => (if 2 * (a : ℝ) * α < x then (1 : ℝ) else 0) +
              ∑ j ∈ s, if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0 := by
          funext x; exact Finset.sum_insert ha
        have hs_int : IntervalIntegrable (fun x => ∑ j ∈ s, if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) volume 0 (1 / 2) := by
          have hfn : (fun x => ∑ j ∈ s, if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) =
              ∑ j ∈ s, (fun x => if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) := by
            funext x; simp [Finset.sum_apply]
          rw [hfn]; exact IntervalIntegrable.sum _ fun j _ => hint_ind j
        rw [hstep, intervalIntegral.integral_add (hint_ind a) hs_int, ih, Finset.sum_insert ha]
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_sum,
      intervalIntegral.integral_const, hint_fsum]
    simp only [sub_zero, smul_eq_mul, mul_one, mul_add]
    congr 1; · norm_num
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    -- Compute `2 * ∫ x in 0..(1/2), if 2 j α < x then 1 else 0 = max 0 (1 - 4 j α)`!
    by_cases hj : 2 * (j : ℝ) * α ≤ 1 / 2
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := 2 * (j : ℝ) * α) (c := (1 / 2 : ℝ))
        ((hint_ind j).mono_set (by rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hj))
        ((hint_ind j).mono_set (by rw [Set.uIcc_of_le hj, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by positivity) le_rfl))
      rw [← hsplit]
      have h1 : ∫ x in (0 : ℝ)..(2 * (j : ℝ) * α), (if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) = 0 := by
        have : ∫ x in (0 : ℝ)..(2 * (j : ℝ) * α), (if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) =
            ∫ _x in (0 : ℝ)..(2 * (j : ℝ) * α), (0 : ℝ) :=
          intervalIntegral.integral_congr_ae (by
            filter_upwards with x hx
            rw [Set.uIoc_of_le (by positivity), Set.mem_Ioc] at hx
            rw [if_neg (not_lt.mpr hx.2)])
        rw [this]; simp
      have h2 : ∫ x in (2 * (j : ℝ) * α)..(1 / 2 : ℝ), (if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) =
          1 / 2 - 2 * (j : ℝ) * α := by
        have : ∫ x in (2 * (j : ℝ) * α)..(1 / 2 : ℝ), (if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) =
            ∫ _x in (2 * (j : ℝ) * α)..(1 / 2 : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_congr_ae (by
            filter_upwards with x hx
            rw [Set.uIoc_of_le hj, Set.mem_Ioc] at hx
            rw [if_pos hx.1])
        rw [this, intervalIntegral.integral_const]; simp
      rw [h1, h2, zero_add, max_eq_right (by linarith)]; ring
    · push_neg at hj
      have h0 : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) = 0 := by
        have : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (if 2 * (j : ℝ) * α < x then (1 : ℝ) else 0) =
            ∫ _x in (0 : ℝ)..(1 / 2 : ℝ), (0 : ℝ) :=
          intervalIntegral.integral_congr_ae (by
            filter_upwards with x hx
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.mem_Ioc] at hx
            rw [if_neg (by linarith [hx.2])])
        rw [this]; simp
      rw [h0, mul_zero, max_eq_left (by linarith)]
  rw [hE_alpha_eq]
  -- Step 2: For large `n` (so `d = ⌊α n⌋ ≥ 1` and `n / (4 d) ≤ K`),
  -- `E_disc n d = 1 + ∑ j ∈ Finset.Ico 1 K, ((Finset.univ.filter (fun u : Fin n => 2 * j * d < leeDist n u.val)).card : ℝ) / n`,
  -- and each term `((card) : ℝ) / n` converges to `max 0 (1 - 4 j α)`!
  have hterm_lim : ∀ j ∈ Finset.Ico 1 K,
      Tendsto (fun n : ℕ => ((Finset.univ.filter (fun u : Fin n => 2 * j * Nat.floor (α * (n : ℝ)) < leeDist n u.val)).card : ℝ) / (n : ℝ))
        atTop (𝓝 (max (0 : ℝ) (1 - 4 * (j : ℝ) * α))) := by
    intro j _
    -- Count `{u : Fin n | leeDist n u > m}` = `n - min n (2 * m + 1)`!
    have hcount : ∀ (n m : ℕ), 0 < n →
        (Finset.univ.filter (fun u : Fin n => m < leeDist n u.val)).card = n - min n (2 * m + 1) := by
      intro n m hn
      -- `leeDist n u ≤ m ↔ u ≤ m ∨ n - m ≤ u`, and `m < leeDist n u ↔ m < u ∧ u < n - m`!
      by_cases h2m : 2 * m + 1 ≤ n
      · rw [min_eq_right h2m]
        let f : Fin (n - (2 * m + 1)) → Fin n := fun i => ⟨m + 1 + i.val, by omega⟩
        have himg : Finset.univ.filter (fun u : Fin n => m < leeDist n u.val) = Finset.univ.image f := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hu
            unfold leeDist at hu
            rw [Nat.mod_eq_of_lt u.isLt] at hu
            have h1 : m < u.val := lt_of_lt_of_le hu (Nat.min_le_left _ _)
            have h2 : m < n - u.val := lt_of_lt_of_le hu (Nat.min_le_right _ _)
            exact ⟨⟨u.val - (m + 1), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
          · rintro ⟨i, rfl⟩; unfold leeDist; dsimp [f]
            rw [Nat.mod_eq_of_lt (by omega)]
            exact lt_min (by omega) (by omega)
        rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [f] at this; omega)), Finset.card_fin]
      · rw [min_eq_left (by omega), Nat.sub_self]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _; unfold leeDist; omega
    -- Now `((n - min n (4 * j * d + 1)) : ℝ) / n = max 0 (1 - (4 * j * d + 1) / n) → max 0 (1 - 4 j α)`!
    have hd_ratio : Tendsto (fun n : ℕ => ((4 * j * Nat.floor (α * (n : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 (4 * (j : ℝ) * α)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ => 4 * (j : ℝ) * α - (4 * (j : ℝ)) / (n : ℝ))
        (h := fun n : ℕ => 4 * (j : ℝ) * α + 1 / (n : ℝ)) ?_ ?_ ?_ ?_
      · simpa [div_eq_mul_inv] using tendsto_const_nhds.sub
          ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * (j : ℝ)))
      · simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [le_div_iff₀ hn_pos]; push_cast
        have := Nat.lt_floor_add_one (α * (n : ℝ))
        field_simp [hn_pos.ne']; nlinarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [div_le_iff₀ hn_pos]; push_cast
        have := Nat.floor_le (by positivity : 0 ≤ α * (n : ℝ))
        field_simp [hn_pos.ne']; nlinarith
    have hmax_lim : Tendsto (fun n : ℕ => max (0 : ℝ) (1 - ((4 * j * Nat.floor (α * (n : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (max (0 : ℝ) (1 - 4 * (j : ℝ) * α))) :=
      tendsto_const_nhds.max (tendsto_const_nhds.sub hd_ratio)
    refine hmax_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hcount n (2 * j * Nat.floor (α * (n : ℝ))) hn]
    have h4j : 2 * (2 * j * Nat.floor (α * (n : ℝ))) + 1 = 4 * j * Nat.floor (α * (n : ℝ)) + 1 := by ring
    rw [h4j]
    by_cases hle : 4 * j * Nat.floor (α * (n : ℝ)) + 1 ≤ n
    · rw [min_eq_right hle, Nat.cast_sub hle, sub_div, div_self hn_pos.ne', max_eq_right]
      have : ((4 * j * Nat.floor (α * (n : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast hle)
      linarith
    · rw [min_eq_left (by omega), Nat.sub_self, Nat.cast_zero, zero_div, max_eq_left]
      have : 1 ≤ ((4 * j * Nat.floor (α * (n : ℝ)) + 1 : ℕ) : ℝ) / (n : ℝ) :=
        (one_le_div hn_pos).mpr (by exact_mod_cast (by omega : n ≤ 4 * j * Nat.floor (α * (n : ℝ)) + 1))
      linarith
  have hsum_lim : Tendsto (fun n : ℕ => 1 + ∑ j ∈ Finset.Ico 1 K,
      ((Finset.univ.filter (fun u : Fin n => 2 * j * Nat.floor (α * (n : ℝ)) < leeDist n u.val)).card : ℝ) / (n : ℝ))
      atTop (𝓝 (1 + ∑ j ∈ Finset.Ico 1 K, max (0 : ℝ) (1 - 4 * (j : ℝ) * α))) := by
    have hfin : ∀ s : Finset ℕ, (∀ j ∈ s, Tendsto (fun n : ℕ =>
        ((Finset.univ.filter (fun u : Fin n => 2 * j * Nat.floor (α * (n : ℝ)) < leeDist n u.val)).card : ℝ) / (n : ℝ))
        atTop (𝓝 (max (0 : ℝ) (1 - 4 * (j : ℝ) * α)))) →
        Tendsto (fun n : ℕ => ∑ j ∈ s,
          ((Finset.univ.filter (fun u : Fin n => 2 * j * Nat.floor (α * (n : ℝ)) < leeDist n u.val)).card : ℝ) / (n : ℝ))
          atTop (𝓝 (∑ j ∈ s, max (0 : ℝ) (1 - 4 * (j : ℝ) * α))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using tendsto_const_nhds
      | @insert a s ha ih =>
        intro hs
        have h1 := hs a (Finset.mem_insert_self a s)
        have h2 := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
        simpa [Finset.sum_insert ha] using h1.add h2
    exact tendsto_const_nhds.add (hfin _ hterm_lim)
  refine hsum_lim.congr' ?_
  -- For `n ≥ max 1 (Nat.ceil (2 / α))`, `d = ⌊α n⌋ ≥ 1` and `n / (4 d) ≤ K`, so the two expressions are EQUAL!
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (4 / α)))] with n hn
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set d := Nat.floor (α * (n : ℝ))
  have hd_ge : 2 ≤ d := by
    apply Nat.le_floor
    have h1 : 4 / α ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have : 4 ≤ (n : ℝ) * α := (div_le_iff₀ hα0).mp h1
    push_cast; linarith
  have hmax_le_K : ∀ u : Fin n, (leeDist n u.val + 2 * d - 1) / (2 * d) ≤ K := fun u => by
    have hlee : leeDist n u.val ≤ n / 2 := by unfold leeDist; omega
    have h4 : 4 / α ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have h4' : 4 ≤ (n : ℝ) * α := (div_le_iff₀ hα0).mp h4
    have hd_ge_half : α * (n : ℝ) / 2 ≤ (d : ℝ) := by
      have := Nat.lt_floor_add_one (α * (n : ℝ)); linarith
    have hdiv_le : (((leeDist n u.val + 2 * d - 1) / (2 * d) : ℕ) : ℝ) ≤ (K : ℝ) := by
      have h1 : ((leeDist n u.val + 2 * d - 1) / (2 * d) : ℕ) * (2 * d) ≤ leeDist n u.val + 2 * d - 1 :=
        Nat.div_mul_le_self _ _
      have h2 : (((leeDist n u.val + 2 * d - 1) / (2 * d) : ℕ) : ℝ) * (2 * (d : ℝ)) ≤ (n : ℝ) / 2 + 2 * (d : ℝ) := by
        have : (((leeDist n u.val + 2 * d - 1) / (2 * d) : ℕ) * (2 * d) : ℝ) ≤ ((leeDist n u.val + 2 * d : ℕ) : ℝ) := by
          exact_mod_cast le_trans h1 (Nat.sub_le _ _)
        have hleeR : (leeDist n u.val : ℝ) ≤ (n : ℝ) / 2 := by
          have : 2 * leeDist n u.val ≤ n := by omega
          have : (2 * leeDist n u.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        push_cast at this; linarith
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h3 : (((leeDist n u.val + 2 * d - 1) / (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) / (4 * (d : ℝ)) + 1 := by
        rw [← mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
        have hring : ((n : ℝ) / (4 * (d : ℝ)) + 1) * (2 * (d : ℝ)) = (n : ℝ) / 2 + 2 * (d : ℝ) := by
          field_simp [hd_posR.ne']; ring
        linarith
      have h4d : (n : ℝ) / (4 * (d : ℝ)) ≤ 1 / (2 * α) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hceil : 1 / (2 * α) + 1 ≤ (K : ℝ) := by
        dsimp [K]; push_cast; linarith [Nat.le_ceil (1 / (2 * α))]
      linarith
    exact_mod_cast hdiv_le
  -- Now prove `1 + ∑ j ∈ Ico 1 K, card(leeDist > 2 j d) / n = E_disc n d`!
  unfold E_disc
  have hpt_u : ∀ u : Fin n,
      ((max 1 ((leeDist n u.val + 2 * d - 1) / (2 * d)) : ℕ) : ℝ) =
      1 + ∑ j ∈ Finset.Ico 1 K, if 2 * j * d < leeDist n u.val then (1 : ℝ) else 0 := fun u => by
    set c := max 1 ((leeDist n u.val + 2 * d - 1) / (2 * d))
    have hc1 : 1 ≤ c := le_max_left _ _
    have hcK : c ≤ K := max_le (by dsimp [K]; omega) (hmax_le_K u)
    have hfilt : (Finset.Ico 1 K).filter (fun j : ℕ => 2 * j * d < leeDist n u.val) = Finset.Ico 1 c := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hj1, _⟩, hlt⟩
        refine ⟨hj1, lt_of_lt_of_le ?_ (le_max_right _ _)⟩
        have hring : (j + 1) * (2 * d) = 2 * j * d + 2 * d := by ring
        have h1 : (j + 1) * (2 * d) ≤ leeDist n u.val + 2 * d - 1 := by omega
        exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr h1)
      · rintro ⟨hj1, hjc⟩
        refine ⟨⟨hj1, by omega⟩, ?_⟩
        have hj_lt : j < (leeDist n u.val + 2 * d - 1) / (2 * d) := by
          dsimp [c] at hjc; omega
        have h1 : (j + 1) * (2 * d) ≤ leeDist n u.val + 2 * d - 1 :=
          (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mp hj_lt
        have hring : (j + 1) * (2 * d) = 2 * j * d + 2 * d := by ring
        omega
    rw [Finset.sum_boole, hfilt, Nat.card_Ico]
    push_cast; rw [Nat.cast_sub hc1, Nat.cast_one]; ring
  simp_rw [hpt_u, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_boole]
  rw [mul_add, one_div_mul_cancel hn_posR.ne', Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ => by ring

/-- Proposition 1(2) subadditivity continuum bound: for `0 < α < 1 / 2`,
    `cStar α ≤ mStar (E_alpha α)`. -/
theorem cStar_le_mStar_E_alpha {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    cStar α ≤ mStar (E_alpha α) := by
  apply csSup_le
  · let c0 : ActivityProfile :=
      { val := fun _ => 0, measurable := measurable_const, periodic := fun _ => rfl, mem_Icc := fun _ => ⟨le_rfl, zero_le_one⟩ }
    exact ⟨_, c0, c0, rfl⟩
  · rintro _ ⟨a, b, rfl⟩
    apply le_of_forall_pos_le_add; intro ε hε
    obtain ⟨N₁, hN₁⟩ := bandOverlapV_le_discV_add a b hα0 (by linarith) (ε := ε / 2) (by positivity)
    have hcont_mStar : Continuous mStar := by
      unfold mStar
      exact continuous_const.mul
        (((continuous_const.mul continuous_id).add continuous_const).sub
          (Real.continuous_sqrt.comp ((continuous_const.mul (continuous_id.pow 2)).add continuous_const)))
    have hlim := (hcont_mStar.continuousAt.tendsto).comp (tendsto_E_disc hα0 hα1)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N₂, hN₂⟩ := hlim (ε / 2) (by positivity)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (1 / α)
    let n := max (max 1 N₁) (max N₂ N₃)
    have hn_pos : 0 < n := by omega
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hd_pos : 0 < Nat.floor (α * (n : ℝ)) := by
      have h1 : 1 / α < (n : ℝ) := lt_of_lt_of_le hN₃ (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
      have : 1 < (n : ℝ) * α := (div_lt_iff₀ hα0).mp h1
      exact Nat.le_floor (by push_cast; linarith)
    have hV_le := hN₁ n hn_pos (le_trans (le_max_right _ _) (le_max_left _ _))
    have han01 : ∀ j : Fin n, 0 ≤ cellAvgVal n a.val j ∧ cellAvgVal n a.val j ≤ 1 := cellAvgVal_mem_Icc a hn_pos
    have hbn01 : ∀ j : Fin n, 0 ≤ cellAvgVal n b.val j ∧ cellAvgVal n b.val j ≤ 1 := cellAvgVal_mem_Icc b hn_pos
    have hd_lt_n : Nat.floor (α * (n : ℝ)) < n := by
      have : (Nat.floor (α * (n : ℝ)) : ℝ) < (n : ℝ) :=
        calc (Nat.floor (α * (n : ℝ)) : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
          _ < (1 / 2) * (n : ℝ) := mul_lt_mul_of_pos_right hα1 hn_posR
          _ < (n : ℝ) := by linarith
      exact_mod_cast this
    have hsub := discV_le_mStar_E_disc hd_pos hd_lt_n _ _ han01 hbn01
    have hdist := hN₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
    dsimp only [Function.comp_apply] at hdist
    rw [Real.dist_eq, abs_lt] at hdist
    linarith

/-- Proposition 1(3): Explicit strict three-way separation chain at `K = 4096` (`L = 12`)
    and `α = 3 / 20` (eq. (19)):
    `4 = r_async(W_4096) < 4.2 ≤ U(W_4096, 3/20, 1, 1) ≤ 5.96072 < 6 < 6.000176 < (1/2) * log2 4097`. -/
theorem proposition1_part3_separation :
    cAsyncRay (collisionMac 4096) 1 1 = 4 ∧
    (4 : ℝ) < 42 / 10 ∧
    (42 / 10 : ℝ) ≤ profileUpperBound (collisionMac 4096) (3 / 20) 1 1 ∧
    profileUpperBound (collisionMac 4096) (3 / 20) 1 1 ≤ 596072 / 100000 ∧
    (596072 / 100000 : ℝ) < 6 ∧
    (6 : ℝ) < 6000176 / 1000000 ∧
    (6000176 / 1000000 : ℝ) < (1 / 2 : ℝ) * log2 4097 := by
  have hlog4096 : log2 ((4096 : ℕ) : ℝ) = 12 := by
    have hpow : ((4096 : ℕ) : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
    rw [hpow]; unfold log2; rw [Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    push_cast; field_simp [hlog2]
  have hrasync : cAsyncRay (collisionMac 4096) 1 1 = 4 := by
    rw [collisionMac_rAsync (by norm_num : 1 ≤ 4096), hlog4096]; norm_num
  have hsand := collisionMac_profile_cStar_sandwich (by norm_num : 2 ≤ 4096) (by norm_num : (0 : ℝ) < 3 / 20) (by norm_num)
  rw [hlog4096] at hsand
  have hlow : (42 / 10 : ℝ) ≤ profileUpperBound (collisionMac 4096) (3 / 20) 1 1 := by
    have htdma := cStar_ge_tdma (by norm_num : (0 : ℝ) < 3 / 20) (by norm_num)
    linarith [hsand.1]
  have hhi : profileUpperBound (collisionMac 4096) (3 / 20) 1 1 ≤ 596072 / 100000 := by
    have hc := cStar_le_mStar_E_alpha (by norm_num : (0 : ℝ) < 3 / 20) (by norm_num)
    rw [E_alpha_three_twentieths] at hc
    have hnum := separation_upper_bound
    linarith [hsand.2]
  exact ⟨hrasync, by norm_num, hlow, hhi, by norm_num, by norm_num, separation_sync_lower_bound⟩

/-- Proposition 1(4): All four Table II witnesses beat two-slot TDMA on `cStar`, and by
    monotonicity `cStar α' > 1 / 2 - α'` on the entire union of four intervals (eq. (20)),
    including `α' = 1 / 12`. -/
theorem proposition1_part4_tdma_beaten :
    (6 / 17 : ℝ) ≤ cStar (3 / 17) ∧
    (40499717 / 10 ^ 8 : ℝ) ≤ cStar (1 / 10) ∧
    (2274979 / 5500000 : ℝ) ≤ cStar (1 / 11) ∧
    (41749897 / 10 ^ 8 : ℝ) ≤ cStar (17 / 200) ∧
    (∀ α' : ℝ,
      ((5 / 34 < α' ∧ α' ≤ 3 / 17) ∨
       (9500283 / 10 ^ 8 < α' ∧ α' ≤ 1 / 10) ∨
       (475021 / 5500000 < α' ∧ α' ≤ 1 / 11) ∨
       (8250103 / 10 ^ 8 < α' ∧ α' ≤ 17 / 200)) →
      1 / 2 - α' < cStar α') ∧
    (1 / 2 - (1 / 12 : ℝ) < cStar (1 / 12)) := by
  have hlist01 : ∀ (n D : ℕ) (hD : 0 < D) (L : List ℕ) (hlen : L.length = n)
      (hbd : ∀ x ∈ L, x ≤ D) (j : Fin n), 0 ≤ listToProfile n D L j ∧ listToProfile n D L j ≤ 1 := by
    intro n D hD L hlen hbd j
    unfold listToProfile
    have hlt : j.val < L.length := hlen.symm ▸ j.isLt
    have hmem : L.getD j.val 0 ∈ L := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    have hle : L.getD j.val 0 ≤ D := hbd _ hmem
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    exact ⟨div_nonneg (Nat.cast_nonneg _) hDpos.le, (div_le_one hDpos).mpr (by exact_mod_cast hle)⟩
  have h1 : (6 / 17 : ℝ) ≤ cStar (3 / 17) := by
    have hs := sets_17_3
    have hle := discV_le_cStar (by norm_num : 0 < 17) (by norm_num : 3 < 17)
      (listToProfile 17 1 setS) (listToProfile 17 1 setT)
      (hlist01 17 1 (by norm_num) setS hs.1 hs.2.2.2.2.1)
      (hlist01 17 1 (by norm_num) setT hs.2.1 hs.2.2.2.2.2.1)
    norm_num at hle; linarith [discV_witness_17_3]
  have h2 : (40499717 / 10 ^ 8 : ℝ) ≤ cStar (1 / 10) := by
    have hs := profile_100_10
    have hle := discV_le_cStar (by norm_num : 0 < 100) (by norm_num : 10 < 100)
      (listToProfile 100 1000 profA_100) (listToProfile 100 1000 profB_100)
      (hlist01 100 1000 (by norm_num) profA_100 hs.1 hs.2.2.1)
      (hlist01 100 1000 (by norm_num) profB_100 hs.2.1 hs.2.2.2.1)
    norm_num at hle; linarith [discV_witness_100_10]
  have h3 : (2274979 / 5500000 : ℝ) ≤ cStar (1 / 11) := by
    have hs := profile_110_10
    have hle := discV_le_cStar (by norm_num : 0 < 110) (by norm_num : 10 < 110)
      (listToProfile 110 1000 profA_110) (listToProfile 110 1000 profB_110)
      (hlist01 110 1000 (by norm_num) profA_110 hs.1 hs.2.2.1)
      (hlist01 110 1000 (by norm_num) profB_110 hs.2.1 hs.2.2.2.1)
    norm_num at hle; linarith [discV_witness_110_10]
  have h4 : (41749897 / 10 ^ 8 : ℝ) ≤ cStar (17 / 200) := by
    have hs := profile_200_17
    have hle := discV_le_cStar (by norm_num : 0 < 200) (by norm_num : 17 < 200)
      (listToProfile 200 1000 profA) (listToProfile 200 1000 profB)
      (hlist01 200 1000 (by norm_num) profA hs.1 hs.2.2.1)
      (hlist01 200 1000 (by norm_num) profB hs.2.1 hs.2.2.2.1)
    norm_num at hle; linarith [discV_witness_200_17]
  have hunion : ∀ α' : ℝ,
      ((5 / 34 < α' ∧ α' ≤ 3 / 17) ∨
       (9500283 / 10 ^ 8 < α' ∧ α' ≤ 1 / 10) ∨
       (475021 / 5500000 < α' ∧ α' ≤ 1 / 11) ∨
       (8250103 / 10 ^ 8 < α' ∧ α' ≤ 17 / 200)) →
      1 / 2 - α' < cStar α' := by
    intro α' hmem
    rcases hmem with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hmono := cStar_antitone (by linarith) hhi
      linarith
    · have hmono := cStar_antitone (by linarith) hhi
      linarith
    · have hmono := cStar_antitone (by linarith) hhi
      linarith
    · have hmono := cStar_antitone (by linarith) hhi
      linarith
  refine ⟨h1, h2, h3, h4, hunion, hunion (1 / 12) (Or.inr (Or.inr (Or.inr (by norm_num))))⟩

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
