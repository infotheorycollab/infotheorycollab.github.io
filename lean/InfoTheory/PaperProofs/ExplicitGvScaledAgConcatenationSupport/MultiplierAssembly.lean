import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.MomentOrder
import Lean.Util.CollectAxioms

/-! The two one-point codes and the moment orders on each sufficiently large tower level. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The even order selected by the two-sided rational tilt rule. -/
noncomputable def twoSidedMomentOrder (n m μ : ℕ) (s bPlus : ℝ) : ℕ :=
  evenMomentOrder (thetaUpper s * (bPlus * ((n : ℝ) * (m : ℝ)) / 2 + (μ : ℝ) * (m : ℝ) / 2))

/-- Compute the moment order using rational arithmetic. Set the additional
pole-degree argument to zero when only the lower weight tail is needed. -/
def rationalMomentOrder (n m μ : ℕ) (s bPlus : ℚ) : ℕ :=
  let θ := 2 * s + 2 * s ^ 3 / (3 * (1 - s ^ 2))
  2 * ⌈θ * (bPlus * ((n : ℚ) * (m : ℚ)) / 2 + (μ : ℚ) * (m : ℚ) / 2) / 2⌉₊

/-- The executable order agrees with the rounded real order used in the proof. -/
theorem rationalMomentOrder_eq (n m μ : ℕ) (s bPlus : ℚ) :
    rationalMomentOrder n m μ s bPlus = twoSidedMomentOrder n m μ s bPlus := by
  let θ : ℚ := 2 * s + 2 * s ^ 3 / (3 * (1 - s ^ 2))
  let q : ℚ := θ * (bPlus * ((n : ℚ) * (m : ℚ)) / 2 + (μ : ℚ) * (m : ℚ) / 2) / 2
  have hcast : (q : ℝ) = thetaUpper s *
      ((bPlus : ℝ) * ((n : ℝ) * (m : ℝ)) / 2 + (μ : ℝ) * (m : ℝ) / 2) / 2 := by
    simp only [q, θ, thetaUpper, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub,
      Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
  change 2 * ⌈q⌉₊ = twoSidedMomentOrder n m μ s bPlus
  unfold twoSidedMomentOrder evenMomentOrder
  rw [← hcast]
  simp only [← Int.ceil_toNat, Rat.ceil_cast]

/-- Strict limiting margins for the pole degree and the total number of erasures
suffice to choose both codes and the admissible moment order on the same tower level. -/
theorem agTower_eventually_multiplier_codes (tower : AbstractAGTower F) {m : ℕ} (hm : 0 < m)
    {u δ s bPlus : ℝ} (hu : 0 < u) (hδ : δ < 1 / 2) (hs0 : 0 < s) (hs1 : s < 1)
    (hbPlus : 1 - 2 * δ ≤ bPlus) :
    let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
    let b := 1 - 2 * δ
    let τ := thetaUpper s * (bPlus * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2)
    γ < u → u + γ < b / 2 → u + γ + τ + 2 * γ < 1 →
    ∀ᶠ i in atTop,
      let n := tower.n i
      let g := tower.g i
      let K := ⌊u * (n : ℝ)⌋₊
      let μ := K + g - 1
      let t := twoSidedMomentOrder n m μ s bPlus
      Nonempty (AbstractAGCode F n K g) ∧
      Nonempty (AbstractAGCode F n (t + g) g) ∧
      2 ≤ t ∧ Even t ∧ μ + (t + 2 * g - 1) < n ∧
      ∀ w : ℕ, n - μ ≤ w → w ≤ n →
        let N := (n : ℝ) * (m : ℝ)
        2 ≤ thetaParam s * ((w : ℝ) * (m : ℝ) / 2 - δ * N) ∧
        thetaParam s * ((w : ℝ) * (m : ℝ) / 2 - δ * N) ≤ (t : ℝ) ∧
        2 ≤ thetaParam s * ((1 - δ) * N - (w : ℝ) * (m : ℝ) / 2) ∧
        thetaParam s * ((1 - δ) * N - (w : ℝ) * (m : ℝ) / 2) ≤ (t : ℝ) := by
  intro γ b τ hgap hμsmall hsumSmall
  let K (i : ℕ) := ⌊u * (tower.n i : ℝ)⌋₊
  let μ (i : ℕ) := K i + tower.g i - 1
  let t (i : ℕ) := twoSidedMomentOrder (tower.n i) m (μ i) s bPlus
  have hb : 0 < b := by dsimp [b]; linarith
  have hbPlus0 : 0 ≤ bPlus := hb.le.trans hbPlus
  have hQ : (1 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hγ : 0 ≤ γ := by
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr (Real.one_le_sqrt.mpr hQ.le)
  have hθ : 0 < thetaParam s := by linarith only [hs0, (thetaParam_bounds hs0 hs1).1]
  have hθPlus : 0 ≤ thetaUpper s := hθ.le.trans (thetaParam_bounds hs0 hs1).2
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hhm : 0 < (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < thetaParam s * b * (m : ℝ) / 4 := by positivity
  have hμ : Tendsto (fun i => (μ i : ℝ) / (tower.n i : ℝ)) atTop (𝓝 (u + γ)) :=
    agTower_poleDegree_tendsto tower hu
  have ht : Tendsto (fun i => (t i : ℝ) / (tower.n i : ℝ)) atTop (𝓝 τ) :=
    multiplierOrder_div_tendsto m hθPlus hbPlus0 tower.n_tendsto hμ
  have htotal := (hμ.add ht).add (tower.g_ratio.const_mul (2 : ℝ))
  have hlarge := tower.n_tendsto.eventually_ge_atTop (2 / (thetaParam s * b * (m : ℝ) / 4))
  have htotalEvent := (tendsto_order.1 htotal).2 1 hsumSmall
  have hμEvent := (tendsto_order.1 hμ).2 (b / 2) hμsmall
  have hC := agTower_eventually_onePointCode tower hu hgap
    (show u + γ < 1 by linarith only [hsumSmall, hγ, hτ])
  filter_upwards [hlarge, htotalEvent, hμEvent, hC,
    tower.n_tendsto.eventually_gt_atTop 0] with i hli hti hmi hCi hni
  have hCast : ((μ i : ℝ) + t i + 2 * (tower.g i : ℝ)) < tower.n i := by
    rw [← mul_div_assoc, ← add_div, ← add_div, div_lt_one hni] at hti
    exact hti
  have hSum : μ i + t i + 2 * tower.g i < tower.n i := by exact_mod_cast hCast
  have hμle : μ i ≤ tower.n i := by omega
  have hμbound : (μ i : ℝ) ≤ b * (tower.n i : ℝ) / 2 := by
    have hh := (div_lt_iff₀ hni).mp hmi
    linarith only [hh]
  have htiltLarge : 2 ≤ thetaParam s * (b * ((tower.n i : ℝ) * (m : ℝ)) / 4) := by
    have hh := (div_le_iff₀ hden).mp hli
    linarith only [hh]
  have hRange (w : ℕ) (hlo : tower.n i - μ i ≤ w) (hhi : w ≤ tower.n i) :=
    lowRate_twoSided_momentOrder_range hμle hlo hhi hs0 hs1 hbPlus hμbound htiltLarge
  have ht2 : 2 ≤ t i := by
    have h := hRange (tower.n i) (Nat.sub_le _ _) le_rfl
    dsimp only [t, twoSidedMomentOrder]
    exact_mod_cast h.1.trans h.2.1
  have htPos : 0 < t i := by omega
  have hMultLt : t i + 2 * tower.g i - 1 < tower.n i := by
    have : t i + 2 * tower.g i - 1 ≤ μ i + t i + 2 * tower.g i := by omega
    exact lt_of_le_of_lt this hSum
  have hDegLt : μ i + (t i + 2 * tower.g i - 1) < tower.n i := by
    have : μ i + (t i + 2 * tower.g i - 1) ≤ μ i + t i + 2 * tower.g i := by omega
    exact lt_of_le_of_lt this hSum
  have hMult := agTower_multiplierCode tower i (t i) htPos hMultLt
  exact ⟨hCi, ⟨hMult⟩, ht2, evenMomentOrder_even _, hDegLt, hRange⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``twoSidedMomentOrder, ``rationalMomentOrder, ``rationalMomentOrder_eq,
      ``agTower_eventually_multiplier_codes] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
