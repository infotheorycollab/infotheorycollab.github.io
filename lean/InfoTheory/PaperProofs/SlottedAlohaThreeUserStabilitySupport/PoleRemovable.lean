import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PoleFree
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Removing the singularity of the stationary-PGF quotient once the
selected branch and its ratio limits have been established. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Set Filter Topology

variable {P : Params3}

def continuedH2Quotient (P : Params3) (pi₀ : ℂ) (u v H : ℂ → ℂ) (x : ℂ) : ℂ :=
  (((P.s2 : ℂ) * u x + (P.s3 : ℂ) * v x) * pi₀ -
      ((P.c : ℂ) * v x - (P.s2 : ℂ) * u x) * H x) /
    ((P.c : ℂ) * u x - (P.s3 : ℂ) * v x)

/-- The normalized coordinates give the continuation quotient's limit
along an arbitrary filter on which the indicated normalization is valid. -/
theorem continuedH2Quotient_tendsto_of_coordinate_limits (pi₀ : ℂ) (u v H d : ℂ → ℂ)
    {F : Filter ℂ} {a b L : ℂ}
    (hH : Tendsto H F (𝓝 L)) (hd : ∀ᶠ x in F, d x ≠ 0)
    (hu : Tendsto (fun x => u x / d x) F (𝓝 a))
    (hv : Tendsto (fun x => v x / d x) F (𝓝 b))
    (hden : (P.c : ℂ) * a - (P.s3 : ℂ) * b ≠ 0) :
    Tendsto (P.continuedH2Quotient pi₀ u v H) F
      (𝓝 ((((P.s2 : ℂ) * a + (P.s3 : ℂ) * b) * pi₀ -
        ((P.c : ℂ) * b - (P.s2 : ℂ) * a) * L) / ((P.c : ℂ) * a - (P.s3 : ℂ) * b))) := by
  let N (x : ℂ) := (((P.s2 : ℂ) * (u x / d x) + (P.s3 : ℂ) * (v x / d x)) * pi₀ -
      ((P.c : ℂ) * (v x / d x) - (P.s2 : ℂ) * (u x / d x)) * H x)
  let B (x : ℂ) := (P.c : ℂ) * (u x / d x) - (P.s3 : ℂ) * (v x / d x)
  have hN : Tendsto N F (𝓝 ((((P.s2 : ℂ) * a + (P.s3 : ℂ) * b) * pi₀ -
      ((P.c : ℂ) * b - (P.s2 : ℂ) * a) * L))) :=
    (((tendsto_const_nhds.mul hu).add (tendsto_const_nhds.mul hv)).mul tendsto_const_nhds).sub
      (((tendsto_const_nhds.mul hv).sub (tendsto_const_nhds.mul hu)).mul hH)
  have hB : Tendsto B F (𝓝 ((P.c : ℂ) * a - (P.s3 : ℂ) * b)) :=
    (tendsto_const_nhds.mul hu).sub (tendsto_const_nhds.mul hv)
  refine (hN.div hB hden).congr' ?_
  filter_upwards [hd] with x hx
  have heN : N x = ((((P.s2 : ℂ) * u x + (P.s3 : ℂ) * v x) * pi₀ -
    ((P.c : ℂ) * v x - (P.s2 : ℂ) * u x) * H x) / d x) := by
    dsimp only [N]
    simp only [div_eq_mul_inv]
    ring
  have heB : B x = ((P.c : ℂ) * u x - (P.s3 : ℂ) * v x) / d x := by
    dsimp only [B]
    simp only [div_eq_mul_inv]
    ring
  change N x / B x = _
  rw [heN, heB, div_div_div_cancel_right₀ hx]
  rfl

/-- A finite limit of the normalized kernel coordinates with a nonzero
normalized denominator removes the pole of the continued PGF. -/
theorem lemma2_removable_of_coordinate_limits (pi₀ : ℂ) (u v H d : ℂ → ℂ)
    {a b L : ℂ} {S : Set ℂ} (hS : S ∈ 𝓝 (1 : ℂ))
    (hH : Tendsto H (𝓝[≠] (1 : ℂ)) (𝓝 L))
    (hd : ∀ᶠ x in 𝓝[≠] (1 : ℂ), d x ≠ 0)
    (hu : Tendsto (fun x => u x / d x) (𝓝[≠] (1 : ℂ)) (𝓝 a))
    (hv : Tendsto (fun x => v x / d x) (𝓝[≠] (1 : ℂ)) (𝓝 b))
    (hden : (P.c : ℂ) * a - (P.s3 : ℂ) * b ≠ 0)
    (hhol : DifferentiableOn ℂ (P.continuedH2Quotient pi₀ u v H) (S \ {1})) :
    let lim := (((P.s2 : ℂ) * a + (P.s3 : ℂ) * b) * pi₀ -
      ((P.c : ℂ) * b - (P.s2 : ℂ) * a) * L) / ((P.c : ℂ) * a - (P.s3 : ℂ) * b)
    DifferentiableOn ℂ (Function.update (P.continuedH2Quotient pi₀ u v H) 1 lim) S := by
  let lim := (((P.s2 : ℂ) * a + (P.s3 : ℂ) * b) * pi₀ -
        ((P.c : ℂ) * b - (P.s2 : ℂ) * a) * L) / ((P.c : ℂ) * a - (P.s3 : ℂ) * b)
  have hF : Tendsto (P.continuedH2Quotient pi₀ u v H) (𝓝[≠] (1 : ℂ)) (𝓝 lim) :=
    continuedH2Quotient_tendsto_of_coordinate_limits pi₀ u v H d hH hd hu hv hden
  change DifferentiableOn ℂ (Function.update (P.continuedH2Quotient pi₀ u v H) 1 lim) S
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hS).mp
  refine ⟨hhol.congr ?_, continuousAt_update_same.mpr hF⟩
  intro x hx
  exact Function.update_of_ne (show x ≠ (1 : ℂ) from hx.2) _ _

/-- The three printed regimes use the same removable singularity argument,
with normalization by `u` below the threshold and by `v` at or above it. -/
theorem lemma2_removable_of_regime_limits (hB1 : P.Branch1) (law : ArrivalLaw)
    (pi₀ : ℂ) (u v H : ℂ → ℂ) {L : ℂ} {S : Set ℂ} (hS : S ∈ 𝓝 (1 : ℂ))
    (hH : Tendsto H (𝓝[≠] (1 : ℂ)) (𝓝 L))
    (hhol : DifferentiableOn ℂ (P.continuedH2Quotient pi₀ u v H) (S \ {1}))
    (hsub : P.lam3 < P.s3 →
      (∀ᶠ x in 𝓝[≠] (1 : ℂ), u x ≠ 0) ∧
      Tendsto (fun x => v x / u x) (𝓝[≠] (1 : ℂ))
        (𝓝 ((-((P.s2 - P.lam2) / (P.s3 - P.lam3)) : ℝ) : ℂ)))
    (hcrit_or_super : P.s3 ≤ P.lam3 →
      (∀ᶠ x in 𝓝[≠] (1 : ℂ), v x ≠ 0) ∧
      Tendsto (fun x => u x / v x) (𝓝[≠] (1 : ℂ)) (𝓝 0)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f S ∧
      EqOn f (P.continuedH2Quotient pi₀ u v H) (S \ {1}) := by
  by_cases hlt : P.lam3 < P.s3
  · obtain ⟨hnu, hvu⟩ := hsub hlt
    have huu : Tendsto (fun x => u x / u x) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      tendsto_const_nhds.congr' (hnu.mono fun _ hx => (div_self hx).symm)
    have hd : (P.c : ℂ) * 1 - (P.s3 : ℂ) *
        ((-((P.s2 - P.lam2) / (P.s3 - P.lam3)) : ℝ) : ℂ) ≠ 0 := by
      have hp := (lemma2_part2_x1_regimes hB1 law).2.1 hlt
      have hr : 0 < P.c * 1 - P.s3 * (-((P.s2 - P.lam2) / (P.s3 - P.lam3))) := by linarith
      exact_mod_cast hr.ne'
    have h := lemma2_removable_of_coordinate_limits pi₀ u v H u hS hH hnu huu hvu hd hhol
    exact ⟨_, h, fun _ hx => Function.update_of_ne (show _ ≠ (1 : ℂ) from hx.2) _ _⟩
  · obtain ⟨hnv, huv⟩ := hcrit_or_super (le_of_not_gt hlt)
    have hvv : Tendsto (fun x => v x / v x) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      tendsto_const_nhds.congr' (hnv.mono fun _ hx => (div_self hx).symm)
    have hd : (P.c : ℂ) * 0 - (P.s3 : ℂ) * 1 ≠ 0 := by
      simp [Complex.ofReal_ne_zero.mpr P.s3_pos.ne']
    have h := lemma2_removable_of_coordinate_limits pi₀ u v H v hS hH hnv huv hvv hd hhol
    exact ⟨_, h, fun _ hx => Function.update_of_ne (show _ ≠ (1 : ℂ) from hx.2) _ _⟩

end

open Lean Elab Command in
run_cmd do
  for n in [``continuedH2Quotient_tendsto_of_coordinate_limits,
      ``lemma2_removable_of_coordinate_limits, ``lemma2_removable_of_regime_limits] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
