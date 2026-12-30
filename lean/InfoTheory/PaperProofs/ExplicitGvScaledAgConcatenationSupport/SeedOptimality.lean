import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateJoint
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateSeedCoefficient
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RaoAsymptotics
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.SeedComparison
import Lean.Util.CollectAxioms

/-! Identify the seed counts in the construction with the support size used by Rao's bound. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- For the uniform AG sampler the base-two log of the support is exactly
the number of binary seed coordinates, without a ceiling or a surplus bit. -/
theorem agCode_support_log_eq_seed_length
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n K g t : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (C : AbstractAGCode F n K g) (ht : t ≤ K - g) :
    log2 ((Finset.univ.filter (fun α : Fin n → F => (agCode_tWiseIndep C ht).pmf α ≠ 0)).card : ℝ) =
      (k * K : ℕ) := by
  classical
  let S := Finset.univ.filter (fun α : Fin n → F => (agCode_tWiseIndep C ht).pmf α ≠ 0)
  have hMember (α : Fin n → F) : α ∈ S ↔ α ∈ C.code := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    change (if α ∈ C.code then ((Fintype.card F : ℝ) ^ K)⁻¹ else 0) ≠ 0 ↔ α ∈ C.code
    have hQ : (0 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.card_pos (α := F))
    by_cases h : α ∈ C.code
    · simp [h, (pow_pos hQ K).ne']
    · simp [h]
  let supportEquiv : ↥S ≃ C.code :=
    { toFun := fun α => ⟨α.1, (hMember α.1).mp α.2⟩
      invFun := fun α => ⟨α.1, (hMember α.1).mpr α.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hCard : S.card = 2 ^ (k * K) := by
    rw [← Fintype.card_coe, Fintype.card_congr supportEquiv,
      ← Fintype.card_congr (agCode_binarySeedEquiv iso C), agCode_binarySeed_card]
  change log2 (S.card : ℝ) = _
  rw [hCard, Nat.cast_pow, Nat.cast_ofNat, log2, Real.log_pow]
  exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- The two limiting seed rates from the multiplier construction, after
division by the low-rate Rao expression, have the two printed ratios. -/
theorem lowRate_seedToRao_ratios_tendsto {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    {b s safety : ℝ → ℝ} (hSafety : Tendsto safety (𝓝[>] 0) (𝓝 1))
    (hchoice : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ b x ∧ b x ≤ 1 / 2 ∧
      balanceDeficit (b x) = Real.log 2 * (x ^ 2 + x ^ 4) ∧ |s x - b x| ≤ x ^ 4) :
    let a := Real.sqrt (2 * Real.log 2)
    let poleDegree := fun x : ℝ =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      x ^ 2 / ((k : ℝ) / (m : ℝ)) + (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
    let seed := fun (v : ℝ → ℝ) (x : ℝ) =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let γ := (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
      ((k : ℝ) * (thetaUpper (s x) / 2) * (s x + x ^ 4 + v x) + ((k : ℝ) / (m : ℝ)) * γ) /
        (x ^ 2 * log2 (1 / x))
    let rao := fun x : ℝ =>
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let v := lowRateRaoOrderRatio p c safety x
      ((v / (m : ℝ)) * (log2 (1 / v) + log2 ((2 : ℝ) ^ k - 1))) / (x ^ 2 * log2 (1 / x))
    Tendsto (fun x => seed (fun _ => 0) x / rao x) (𝓝[>] 0) (𝓝 (2 * p / (p + 1))) ∧
    Tendsto (fun x => seed poleDegree x / rao x) (𝓝[>] 0)
      (𝓝 ((2 * p / (p + 1)) * (1 + 1 / (c * a)))) := by
  intro a poleDegree seed rao
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hRao := (lowRate_rao_coefficient hp0 hc hSafety).1
  have hDen : (p + 1) * Real.log 2 ≠ 0 :=
    (mul_pos (by linarith only [hp0]) (Real.log_pos (by norm_num))).ne'
  obtain ⟨hLower, hBoth⟩ := lowRate_multiplierSeedCoefficients_tendsto hp hc hchoice
  obtain ⟨hLowerRatio, hBothRatio⟩ := seedComparison_ratios hp0 hc
  exact ⟨hLowerRatio ▸ hLower.div hRao hDen, hBothRatio ▸ hBoth.div hRao hDen⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``agCode_support_log_eq_seed_length, ``lowRate_seedToRao_ratios_tendsto] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
