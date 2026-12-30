import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateUniformScales
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GmdRateRadii

/-! One quarter-length decoding guarantee for each of the three multiplier laws. -/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The cited outer decoder recovers whenever twice the symbol errors plus
the number of erasures is strictly below the designed outer distance. -/
def outerGmdDecoderCorrect {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n K g : ℕ} (C : AbstractAGCode F n K g) (decode : (Fin n → Option F) → Option C.code) : Prop :=
  ∀ (f : C.code) (z : Fin n → Option F),
    (∑ i : Fin n, match z i with | none => 1 | some a => if a ≠ f.val i then 2 else 0) < n - (K + g - 1) →
    decode z = some f

/-- The scaled binary decoder recovers every word inside the proposed radius. -/
def scaledGmdRecoversThrough {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F) (inner normalizedRadius : ℝ) : Prop :=
  ∀ outerDecode : (Fin n → Option F) → Option C.code, outerGmdDecoderCorrect C outerDecode →
    ∀ (radius : ℕ), (radius : ℝ) / ((n : ℝ) * (m : ℝ)) < normalizedRadius →
      ∀ (received : Fin n × Fin m → ZMod 2) (sent : C.code),
        hammingDist (flatScaledEncoder iso G C α sent) received ≤ radius →
        scaledGmdDecode iso G C α ⌈inner⌉₊ radius received outerDecode = some sent

/-- The low-rate cutoff and constant in the decoding loss are common to the
independent, lower-tail AG, and two-sided AG multiplier constructions. -/
theorem lowRate_tower_gmd_recovers {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    ∃ x₀ C₀ E : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ 0 < E ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let r := (k : ℝ) / (m : ℝ)
      let u := x ^ 2 / r
      let inner := (m : ℝ) * (1 / 2 - Real.sqrt r)
      ∀ {b s : ℝ}, 0 ≤ s → s ≤ b → b ≤ 1 / 2 →
        balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4) →
        ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
          (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
          ∀ᶠ i in atTop,
            let n := tower.n i
            let g := tower.g i
            let K := ⌊u * (n : ℝ)⌋₊
            let μ := K + g - 1
            let tL := twoSidedMomentOrder n m 0 s (s + x ^ 4)
            let tB := twoSidedMomentOrder n m μ s (s + x ^ 4)
            ((tL + 2 * g - 1 : ℕ) : ℝ) / (n : ℝ) ≤ E * (x * log2 (1 / x)) ∧
            ((tB + 2 * g - 1 : ℕ) : ℝ) / (n : ℝ) ≤ E * (x * log2 (1 / x)) ∧
            ∀ (G : Matrix (Fin k) (Fin m) (ZMod 2)) (C : AbstractAGCode F n K g),
              (∀ a : Fin k → ZMod 2, a ≠ 0 → inner ≤ hammingWt (innerEncode G a)) →
              ∀ (erasures : ℕ),
                (erasures = 0 ∨ erasures = tL + 2 * g - 1 ∨ erasures = tB + 2 * g - 1) →
                μ + erasures ≤ n → ∀ α : Fin n → F, n - hammingWt α ≤ erasures →
                scaledGmdRecoversThrough iso G C α inner (1 / 4 - C₀ * Real.sqrt x) := by
  obtain ⟨D, E, hD, hE, hScales⟩ := lowRate_uniform_radius_scales hp hc
  obtain ⟨y, hy, hSmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hScales
  let x₀ := min y 1
  let C₀ := Real.sqrt c / 2 + (E + D) / 4
  refine ⟨x₀, C₀, E, lt_min hy zero_lt_one, by dsimp only [C₀]; positivity, hE, ?_⟩
  intro x hx0 hx k m r u inner b s hs hsb hb1 hBalance F _ _ _ iso tower
  have hx1 : x ≤ 1 := hx.trans (min_le_right _ _)
  have hTilt := hsb.trans (lowRate_balance_le_twice hx0 hx1 (hs.trans hsb) hb1 hBalance)
  have hxMem : x ∈ Set.Ioc 0 y := ⟨hx0, hx.trans (min_le_left _ _)⟩
  obtain ⟨hm, hRate, hSqrt, hTower⟩ := hSmall hxMem
  filter_upwards [hTower s hs hTilt F iso tower] with i hi
  intro n g K μ tL tB
  obtain ⟨hn, hPole, hL, hB⟩ := hi
  refine ⟨hL, hB, ?_⟩
  intro G C hInner erasures hChoice hDegree α hZeros outerDecode hDecode radius hRadius received sent hClose
  have hErase : (erasures : ℝ) / (n : ℝ) ≤ E * Real.sqrt x := by
    rcases hChoice with h | h | h
    · rw [h, Nat.cast_zero, zero_div]
      positivity
    · rw [h]; exact hL.trans hSqrt
    · rw [h]; exact hB.trans hSqrt
  have hCutoff := lowRate_gmd_integer_cutoff hm hn hDegree hc.le hRate hPole hErase hRadius
  exact scaledGmdDecode_of_real_inner_bound iso G C α hInner hZeros hCutoff
    received sent hClose outerDecode (hDecode sent)

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``lowRate_tower_gmd_recovers
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for lowRate_tower_gmd_recovers: {axioms}"
