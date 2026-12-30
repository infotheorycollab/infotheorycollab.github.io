import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileComputability
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileSimplexGrid

/-! A uniform estimate for rounding step profiles to rational simplex meshes. -/

open MeasureTheory Filter Topology
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The continuity modulus for the single-letter rate integrand. -/
noncomputable def profileGridModulus (X₁ X₂ Y : Type*) [Fintype X₁] [Fintype X₂] [Fintype Y]
    (r : ℝ) : ℝ :=
  4 * (binaryEntropy (2 * r) + 2 * r * log2 (Fintype.card X₁ * Fintype.card X₂ * Fintype.card Y : ℕ))

lemma continuous_profileGridModulus :
    Continuous (profileGridModulus X₁ X₂ Y) :=
  continuous_const.mul ((continuous_binaryEntropy.comp (continuous_const.mul continuous_id)).add
    ((continuous_const.mul continuous_id).mul continuous_const))

@[simp] lemma profileGridModulus_zero : profileGridModulus X₁ X₂ Y 0 = 0 := by
  simp [profileGridModulus, binaryEntropy, negPLogP, log2]

lemma profileRateIntegrable (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂) (δ : ℝ) :
    IntervalIntegrable (fun x => macF_S W S (p.val x) (q.val (x + δ))) volume 0 1 :=
  (IntegrableOn.of_bound (s := Set.uIcc (0 : ℝ) 1) measure_Icc_lt_top
    (measurable_macF_S_profile W S p q δ).aestronglyMeasurable (log2 (Fintype.card Y : ℝ))
    (MeasureTheory.ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (macF_S_nonneg W S _ _)]
      exact macF_S_le_log2_card W S _ _)).intervalIntegrable

theorem profileIntegral_abs_sub_le_of_tvDistance (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p p' : PhaseProfile X₁) (q q' : PhaseProfile X₂) {r : ℝ}
    (hp : ∀ x, tvDistance (p.val x) (p'.val x) ≤ r)
    (hq : ∀ x, tvDistance (q.val x) (q'.val x) ≤ r) (hr : 2 * r ≤ 1 / 2) (δ : ℝ) :
    |profileIntegral W S p q δ - profileIntegral W S p' q' δ| ≤ profileGridModulus X₁ X₂ Y r := by
  have hi := profileRateIntegrable W S p q δ
  have hi' := profileRateIntegrable W S p' q' δ
  unfold profileIntegral
  rw [← intervalIntegral.integral_sub hi hi']
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  calc
    _ ≤ ∫ _x in (0 : ℝ)..1, profileGridModulus X₁ X₂ Y r :=
      intervalIntegral.integral_mono_on (by norm_num) (hi.sub hi').abs intervalIntegrable_const
        fun x _ => macF_S_continuity_audenaert W S _ _ _ _ (hp x) (hq (x + δ)) hr
    _ = _ := by simp

theorem binAvg_abs_sub_le_of_tvDistance (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p p' : PhaseProfile X₁) (q q' : PhaseProfile X₂) {r : ℝ}
    (hp : ∀ x, tvDistance (p.val x) (p'.val x) ≤ r)
    (hq : ∀ x, tvDistance (q.val x) (q'.val x) ≤ r) (hr : 2 * r ≤ 1 / 2) {a b : ℝ}
    (hab : a ≤ b) :
    |binAvg W S p q a b - binAvg W S p' q' a b| ≤ (b - a) * profileGridModulus X₁ X₂ Y r := by
  have hi := (continuous_profileIntegral W S p q).intervalIntegrable (μ := volume) a b
  have hi' := (continuous_profileIntegral W S p' q').intervalIntegrable (μ := volume) a b
  unfold binAvg
  rw [← intervalIntegral.integral_sub hi hi']
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  calc
    _ ≤ ∫ _δ in a..b, profileGridModulus X₁ X₂ Y r :=
      intervalIntegral.integral_mono_on hab (hi.sub hi').abs intervalIntegrable_const
        fun δ _ => profileIntegral_abs_sub_le_of_tvDistance W S p p' q q' hp hq hr δ
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Each simplex can be rounded independently at every cell, with the same uniform error. -/
theorem stepPhaseProfile_rounding_tvDistance {X : Type*} [Fintype X] [DecidableEq X] {m t : ℕ}
    (hm : 0 < m) (ht : 0 < t) (x₀ : X) (p : Fin m → ProbDist X) (x : ℝ) :
    tvDistance ((stepPhaseProfile hm p).val x)
      ((stepPhaseProfile hm (fun j => (simplexRound x₀ (p j) t).toProbDist ht)).val x) ≤
      (Fintype.card X : ℝ) / t :=
  simplexRound_tvDistance x₀ (p (stepIdx m hm x)) ht

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileIntegral_abs_sub_le_of_tvDistance,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.binAvg_abs_sub_le_of_tvDistance,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.stepPhaseProfile_rounding_tvDistance] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
