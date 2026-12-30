import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.ModelDefs
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.CitedInputs

/-!
# Cited External Classical Theorems and Non-Vacuity Witnesses

Packages ONLY genuinely cited external classical theorems from the manuscript as explicit named
`Prop` hypotheses, with proved non-vacuity witnesses:

1. `ShannonEPI` — $n$-dimensional Shannon Entropy Power Inequality
   (Shannon 1948, Stam 1959, Blachman 1965), with Gaussian witness `shannonEPI_gaussian`.
2. `GaussianT2` — $n$-dimensional Gaussian Talagrand $T_2$ transport-entropy inequality
   (Talagrand 1996, Thm. 1.1), re-exported from `TwoWayRelayStrictConverse.GaussianT2`
   with witness `gaussianT2_self`.
3. `KantorovichDuality` — Quadratic Wasserstein Kantorovich duality and optimal coupling
   existence on $\mathbb{R}^n$ (Villani 2009, Thms. 4.1 & 5.10), with witness
   `kantorovichDuality_self`.
4. `SeparateDecoding` and `NestedLatticeCF` — Published achievability lower bounds
   (Nazer & Gastpar 2007, 2011), used ONLY for the two-sided asymptotic comparison brackets
   in Theorem 2(a) and Theorem 3(c) (never for any converse bound).
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

/-- Convolution of two measures on `ℝⁿ`: law of `X₁ + X₂` for independent `X₁ ~ μ₁`, `X₂ ~ μ₂`. -/
noncomputable def convM {n : ℕ} (μ₁ μ₂ : Measure (V n)) : Measure (V n) :=
  (μ₁.prod μ₂).map (fun p => p.1 + p.2)

/-- Scaling of a measure on `ℝⁿ`: law of `a • X` for `X ~ μ`. -/
noncomputable def scaleM {n : ℕ} (a : ℝ) (μ : Measure (V n)) : Measure (V n) :=
  μ.map (fun x => a • x)

/-- Quadratic Wasserstein distance squared `W₂²(μ, ν)` on `ℝⁿ` (in `ℝ≥0∞`). -/
noncomputable def W2Sq {n : ℕ} (μ ν : Measure (V n)) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ q : Measure (V n × V n),
    q.map Prod.fst = μ ∧ q.map Prod.snd = ν ∧
      ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂q = c}

/-! ### 1. $n$-Dimensional Shannon Entropy Power Inequality -/

/-- **$n$-Dimensional Shannon Entropy Power Inequality** (Shannon 1948, Stam 1959, Blachman 1965):
for independent Gaussian-smoothed random vectors `X₁ + √v₁ Z₁` and `X₂ + √v₂ Z₂` on `ℝⁿ` (`n ≥ 1`,
`v₁, v₂ > 0`) with finite second moments, `N(X₁ + X₂ + √(v₁ + v₂) Z) ≥ N(X₁ + √v₁ Z₁) + N(X₂ + √v₂ Z₂)`. -/
def ShannonEPI : Prop :=
  ∀ (n : ℕ) (μ₁ μ₂ : Measure (V n)),
    0 < n → IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
    HasFinSecMom μ₁ → HasFinSecMom μ₂ →
    ∀ (v₁ v₂ : ℝ), 0 < v₁ → 0 < v₂ →
      entPower n μ₁ v₁ + entPower n μ₂ v₂ ≤ entPower n (convM μ₁ μ₂) (v₁ + v₂)

/-- Non-vacuity witness for `ShannonEPI`: equality holds for isotropic Gaussians `N(0, v₁ I_n)`
and `N(0, v₂ I_n)` (Dirac inputs `δ₀, δ₀`). -/
theorem shannonEPI_gaussian {n : ℕ} (hn : 0 < n) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    entPower n (Measure.dirac (0 : V n)) v₁ + entPower n (Measure.dirac (0 : V n)) v₂ ≤
      entPower n (convM (Measure.dirac (0 : V n)) (Measure.dirac (0 : V n))) (v₁ + v₂) := by
  have hconv : convM (Measure.dirac (0 : V n)) (Measure.dirac (0 : V n)) = Measure.dirac (0 : V n) := by
    unfold convM
    rw [Measure.dirac_prod_dirac, Measure.map_dirac' (by fun_prop : Measurable fun p : V n × V n => p.1 + p.2) ((0 : V n), (0 : V n))]
    simp
  rw [hconv, entPower_dirac hn 0 hv₁, entPower_dirac hn 0 hv₂, entPower_dirac hn 0 (add_pos hv₁ hv₂)]

/-! ### 2. Kantorovich Duality and Optimal Coupling Existence (Villani 2009, Thms. 4.1 & 5.10) -/

/-- **Kantorovich–Rubinstein duality and optimal coupling existence for `W₂²` on `ℝⁿ`**
(C. Villani, *Optimal Transport: Old and New*, Springer, 2009, Thms. 4.1 and 5.10):
for probability measures `μ, ν` on `ℝⁿ` with finite second moments,
(a) `W₂²(μ, ν)` is bounded above by any `C ≥ 0` bounding `∫ φ dμ + ∫ ψ dν` over all bounded
    continuous `(φ, ψ)` with `φ(x) + ψ(y) ≤ ‖x - y‖²`; and
(b) there exists an optimal coupling `π` attaining `∫⁻ ‖x - y‖² dπ = W₂²(μ, ν)`. -/
def KantorovichDuality : Prop :=
  (∀ (n : ℕ) (μ ν : Measure (V n)),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    HasFinSecMom μ → HasFinSecMom ν →
    ∀ (C : ℝ), 0 ≤ C →
      (∀ (φ ψ : V n → ℝ), Continuous φ → Continuous ψ →
        (∃ M, ∀ x, |φ x| ≤ M) → (∃ M, ∀ y, |ψ y| ≤ M) →
        (∀ x y, φ x + ψ y ≤ nsq (x - y)) →
        ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν ≤ C) →
      W2Sq μ ν ≤ ENNReal.ofReal C) ∧
  (∀ (n : ℕ) (μ ν : Measure (V n)),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    HasFinSecMom μ → HasFinSecMom ν →
    ∃ q : Measure (V n × V n),
      IsProbabilityMeasure q ∧ q.map Prod.fst = μ ∧ q.map Prod.snd = ν ∧
        ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂q = W2Sq μ ν)

/-- Non-vacuity witness for `KantorovichDuality`: for `μ = ν`, the diagonal coupling attains
`W₂²(μ, μ) = 0`. -/
theorem kantorovichDuality_self {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] :
    ∃ q : Measure (V n × V n),
      IsProbabilityMeasure q ∧ q.map Prod.fst = μ ∧ q.map Prod.snd = μ ∧
        ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂q = W2Sq μ μ ∧ W2Sq μ μ = 0 := by
  have hd : Measurable (fun x : V n => (x, x)) := by fun_prop
  let q := μ.map (fun x => (x, x))
  have hfst : q.map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hd]; exact Measure.map_id
  have hsnd : q.map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd hd]; exact Measure.map_id
  have hprob : IsProbabilityMeasure q := ⟨by rw [Measure.map_apply hd MeasurableSet.univ]; simp⟩
  have hcost : ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂q = 0 := by
    rw [lintegral_map (by fun_prop) hd]; simp [nsq]
  have hw0 : W2Sq μ μ = 0 := le_antisymm (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨q, hfst, hsnd, hcost⟩)
    zero_le
  exact ⟨q, hprob, hfst, hsnd, hcost.trans hw0.symm, hw0⟩

/-! ### 3. Published Achievability Benchmarks (Nazer & Gastpar 2007, 2011) -/

/-- **Separate decoding achievability** (Nazer & Gastpar 2007, 2011):
`¼ log₂(1 + 2P) ≤ C_comp(P)` for all `P > 0`. Used ONLY for the two-sided low-SNR bracket
in Theorem 3(c). -/
def SeparateDecoding : Prop :=
  ∀ P : ℝ, 0 < P → (1 / 4 : ℝ) * Real.logb 2 (1 + 2 * P) ≤ Ccomp P

/-- **Nested lattice compute-and-forward achievability** (Nazer & Gastpar 2011, Thm. 2):
`max(0, ½ log₂(½ + P)) ≤ C_comp(P)` for all `P > 0`. Used ONLY for the two-sided high-SNR
`Θ(1/P)` deficit bracket in Theorem 2(a). -/
def NestedLatticeCF : Prop :=
  ∀ P : ℝ, 0 < P → max 0 ((1 / 2 : ℝ) * Real.logb 2 (1 / 2 + P)) ≤ Ccomp P

/-- Non-vacuity witness: `C_comp(P) ≥ 0` for all `P`. -/
theorem ccomp_nonneg (P : ℝ) : 0 ≤ Ccomp P := by
  unfold Ccomp
  by_cases hne : {R | AchievableFp P R}.Nonempty
  · obtain ⟨R, hR⟩ := hne
    by_cases hbdd : BddAbove {R | AchievableFp P R}
    · exact le_trans hR.1 (le_csSup hbdd hR)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
