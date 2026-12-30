import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseLowRate
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseConstDelta
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaTargetDistance
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateInnerChoice
import Lean.Util.CollectAxioms

/-! The averaged-Chernoff infimum over the printed tilt domain. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Filter InfoTheory.Bridge

universe v

/-- The set of tilt values includes zero and excludes one. -/
noncomputable def chernoffInfimum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (C : AbstractAGCode F n K g) (δ : ℝ) : ℝ :=
  sInf (chernoffSum iso G C δ '' Set.Ico (0 : ℝ) 1)

/-- A uniform lower bound on every admissible tilt also bounds the infimum. -/
theorem chernoffInfimum_ge_of_uniform {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (C : AbstractAGCode F n K g)
    (δ A : ℝ) (h : ∀ s : ℝ, 0 ≤ s → s < 1 → A ≤ chernoffSum iso G C δ s) :
    A ≤ chernoffInfimum iso G C δ := by
  unfold chernoffInfimum
  apply le_csInf
  · exact ⟨chernoffSum iso G C δ 0, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact h s hs.1 hs.2

/-- A strict Chernoff success infimum has an actual admissible witness. -/
theorem exists_tilt_of_chernoffInfimum_lt_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (C : AbstractAGCode F n K g)
    (δ : ℝ) (h : chernoffInfimum iso G C δ < 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ chernoffSum iso G C δ s < 1 := by
  by_contra! hn
  exact not_le_of_gt h (chernoffInfimum_ge_of_uniform iso G C δ 1 hn)

/-- The low-rate converse gives a strict lower bound on the actual infimum,
with the small-rate cutoff independent of the alphabet realization. -/
theorem theorem4a_lowRate_converse_infimum
    {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (hD1 : 1 < p * (1 - Real.sqrt (2 / Real.log 2) / c))
    (hD3 : p * (1 - Real.sqrt (2 / Real.log 2) / c) < 3) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
      let δ := invBinaryEntropy (1 - x ^ 2 - x ^ 4)
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
        ∀ᶠ i in atTop,
          let n := tower.n i
          let K := ⌊u * (n : ℝ)⌋₊
          ∀ (C : AbstractAGCode F n K (tower.g i)) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
            Function.Injective (innerEncode G) → 1 < chernoffInfimum iso G C δ := by
  obtain ⟨y, hy, hBound⟩ := theorem4a_lowRate_converse_tower.{v} hp hc hD1 hD3
  refine ⟨min y (1 / 2), lt_min hy (by norm_num), ?_⟩
  intro x hx0 hx k m u δ F _ _ _ iso tower
  have hx1 : x < 1 := (hx.trans (min_le_right _ _)).trans_lt (by norm_num)
  have hm : 0 < m := (lowRate_block_parameters_pos (zero_lt_two.trans hp) hc hx0 hx1).2
  obtain ⟨b, hb0, hb1, hEntropy, hUniform⟩ := hBound hx0 (hx.trans (min_le_left _ _)) F iso tower
  have hδ : δ = (1 - b) / 2 := by
    have hInv := invBinaryEntropy_one_sub_RGV (δ := (1 - b) / 2) (by linarith) (by linarith)
    have hArg : 1 - RGV ((1 - b) / 2) = 1 - x ^ 2 - x ^ 4 := by rw [hEntropy]; ring
    rwa [hArg] at hInv
  rw [hδ]
  filter_upwards [hUniform, tower.n_tendsto.eventually_gt_atTop 0] with i hi hni
  intro n K C G hInjective
  have hn0 : (0 : ℝ) < n := hni
  have hBase : 1 < (2 : ℝ) ^ (x ^ 4 * ((n : ℝ) * (m : ℝ)) / 2) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  exact hBase.trans_le (chernoffInfimum_ge_of_uniform iso G C _ _
    fun s hs₀ hs₁ => (hi C G hInjective s hs₀ hs₁).1)

/-- The constant-distance converse bounds the infimum by the same exponent
as the uniform per-tilt estimate. -/
theorem theorem4b_constDelta_converse_infimum
    {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr_lo : rCrit δ < r) (hr_hi : r < binEnt (collP1 (1 - 2 * δ))) :
    let η := r - rCrit δ
    ∃ m₀ : ℕ, ∀ {γ : ℝ}, 0 < γ → γ < 1 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {m k : ℕ}, m₀ ≤ m → (m : ℝ) ≤ ((1 - γ) / η) * log2 (1 / ε) →
          Even k → |(k : ℝ) - r * (m : ℝ)| ≤ 2 →
          let u := (RGV δ - ε) / ((k : ℝ) / (m : ℝ))
          ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
            (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
            ∀ᶠ i in atTop,
              let n := tower.n i
              let K := ⌊u * (n : ℝ)⌋₊
              ∀ (C : AbstractAGCode F n K (tower.g i)) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
                Function.Injective (innerEncode G) →
                (2 : ℝ) ^ (ε * ((n : ℝ) * (m : ℝ)) / 2) ≤ chernoffInfimum iso G C δ ∧
                1 < chernoffInfimum iso G C δ := by
  intro η
  obtain ⟨m₀, hBound⟩ := theorem4b_constDelta_converse_tower.{v} hδ0 hδ1 hr_lo hr_hi
  refine ⟨max m₀ 1, ?_⟩
  intro γ hγ0 hγ1
  obtain ⟨ε₀, hε₀, hUniform⟩ := hBound hγ0 hγ1
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεle m k hm hUpper hEven hRound u F _ _ _ iso tower
  have hm0 : 0 < m := (le_max_right _ _).trans hm
  have hEach := hUniform hε hεle ((le_max_left _ _).trans hm) hUpper hEven hRound F iso tower
  filter_upwards [hEach, tower.n_tendsto.eventually_gt_atTop 0] with i hi hni
  intro n K C G hInjective
  have hn0 : (0 : ℝ) < n := hni
  have hInf := chernoffInfimum_ge_of_uniform iso G C δ _
    fun s hs₀ hs₁ => (hi C G hInjective s hs₀ hs₁).1
  have hBase : 1 < (2 : ℝ) ^ (ε * ((n : ℝ) * (m : ℝ)) / 2) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  exact ⟨hInf, hBase.trans_le hInf⟩

/-- Success for arbitrarily large lengths is stated directly in terms of
the infimum over the full printed tilt interval. -/
theorem theorem4b_alphabet_lower_bound_from_infimum
    {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr_lo : rCrit δ < r) (hr_hi : r < binEnt (collP1 (1 - 2 * δ))) :
    let η := r - rCrit δ
    ∃ m₀ : ℕ, ∀ {γ : ℝ}, 0 < γ → γ < 1 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {m k : ℕ}, m₀ ≤ m → Even k → |(k : ℝ) - r * (m : ℝ)| ≤ 2 →
          let u := (RGV δ - ε) / ((k : ℝ) / (m : ℝ))
          ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
            (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
            (∃ᶠ i in atTop,
              ∃ (C : AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i))
                (G : Matrix (Fin k) (Fin m) (ZMod 2)),
                Function.Injective (innerEncode G) ∧ chernoffInfimum iso G C δ < 1) →
            ((1 - γ) / η) * log2 (1 / ε) < (m : ℝ) ∧
            (1 / 4 : ℝ) * ε ^ (-r * (1 - γ) / η) < (Fintype.card F : ℝ) := by
  intro η
  obtain ⟨m₀, hBound⟩ := theorem4b_alphabet_lower_bound.{v} hδ0 hδ1 hr_lo hr_hi
  refine ⟨m₀, ?_⟩
  intro γ hγ0 hγ1
  obtain ⟨ε₀, hε₀, hSuccess⟩ := hBound hγ0 hγ1
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεle m k hm hEven hRound u F _ _ _ iso tower hFreq
  apply hSuccess hε hεle hm hEven hRound F iso tower
  refine hFreq.mono ?_
  intro i hi
  obtain ⟨C, G, hInj, hInf⟩ := hi
  obtain ⟨s, hs0, hs1, hsSuccess⟩ := exists_tilt_of_chernoffInfimum_lt_one iso G C δ hInf
  exact ⟨C, G, hInj, s, hs0, hs1, hsSuccess.le⟩

/-- Use the same inner-length and gap cutoffs for the uniform converse and
for its alphabet consequence under success at arbitrarily large tower levels. -/
theorem theorem4b_constDelta_full
    {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr_lo : rCrit δ < r) (hr_hi : r < binEnt (collP1 (1 - 2 * δ))) :
    let η := r - rCrit δ
    ∃ m₀ : ℕ, ∀ {γ : ℝ}, 0 < γ → γ < 1 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {m k : ℕ}, m₀ ≤ m → Even k → |(k : ℝ) - r * (m : ℝ)| ≤ 2 →
          let u := (RGV δ - ε) / ((k : ℝ) / (m : ℝ))
          ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
            (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
            ((m : ℝ) ≤ ((1 - γ) / η) * log2 (1 / ε) →
              ∀ᶠ i in atTop,
                let n := tower.n i
                let K := ⌊u * (n : ℝ)⌋₊
                ∀ (C : AbstractAGCode F n K (tower.g i)) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
                  Function.Injective (innerEncode G) →
                  (2 : ℝ) ^ (ε * ((n : ℝ) * (m : ℝ)) / 2) ≤ chernoffInfimum iso G C δ ∧
                  1 < chernoffInfimum iso G C δ) ∧
            ((∃ᶠ i in atTop,
              ∃ (C : AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i))
                (G : Matrix (Fin k) (Fin m) (ZMod 2)),
                Function.Injective (innerEncode G) ∧ chernoffInfimum iso G C δ < 1) →
              ((1 - γ) / η) * log2 (1 / ε) < (m : ℝ) ∧
              (1 / 4 : ℝ) * ε ^ (-r * (1 - γ) / η) < (Fintype.card F : ℝ)) := by
  intro η
  obtain ⟨mConverse, hConverse⟩ := theorem4b_constDelta_converse_infimum.{v} hδ0 hδ1 hr_lo hr_hi
  obtain ⟨mSuccess, hSuccess⟩ := theorem4b_alphabet_lower_bound_from_infimum.{v} hδ0 hδ1 hr_lo hr_hi
  refine ⟨max mConverse mSuccess, ?_⟩
  intro γ hγ0 hγ1
  obtain ⟨εConverse, hεConverse, hUniform⟩ := hConverse hγ0 hγ1
  obtain ⟨εSuccess, hεSuccess, hAlphabet⟩ := hSuccess hγ0 hγ1
  refine ⟨min εConverse εSuccess, lt_min hεConverse hεSuccess, ?_⟩
  intro ε hε hεle m k hm hEven hRound u F _ _ _ iso tower
  exact ⟨fun hUpper => hUniform hε (hεle.trans (min_le_left _ _))
      ((le_max_left _ _).trans hm) hUpper hEven hRound F iso tower,
    hAlphabet hε (hεle.trans (min_le_right _ _)) ((le_max_right _ _).trans hm) hEven hRound F iso tower⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``chernoffInfimum, ``chernoffInfimum_ge_of_uniform,
      ``exists_tilt_of_chernoffInfimum_lt_one, ``theorem4a_lowRate_converse_infimum,
      ``theorem4b_constDelta_converse_infimum, ``theorem4b_alphabet_lower_bound_from_infimum,
      ``theorem4b_constDelta_full] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
