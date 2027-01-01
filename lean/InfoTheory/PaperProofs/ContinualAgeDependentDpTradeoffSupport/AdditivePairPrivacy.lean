import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem6_AdditiveNoise

/-! The joint law used in the discrete-time additive-noise obstruction. -/

open scoped ENNReal
open MeasureTheory

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The transcript law given the current bit, with independent noise on a probability space.
The reversed stationary binary transition gives weights `1 - γ/2` and `γ/2` to the same and
different previous bit, respectively. -/
noncomputable def additivePairCondLaw (μ : Measure Ω) (N₁ N₂ : Ω → ℝ)
    (γ : ℝ) (current : Bool) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 - γ / 2) •
      μ.map (fun ω => (N₁ ω + boolToReal current, N₂ ω + boolToReal current)) +
    ENNReal.ofReal (γ / 2) •
      μ.map (fun ω => (N₁ ω + boolToReal (!current), N₂ ω + boolToReal current))

private lemma map_pair_apply_increment (μ : Measure Ω)
    (N₁ N₂ : Ω → ℝ) (h₁ : Measurable N₁) (h₂ : Measurable N₂)
    (a b : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    (μ.map (fun ω => (N₁ ω + a, N₂ ω + b))) ((fun z : ℝ × ℝ => z.2 - z.1) ⁻¹' E) =
      μ {ω | N₂ ω - N₁ ω + (b - a) ∈ E} := by
  have hm : Measurable (fun ω => (N₁ ω + a, N₂ ω + b)) :=
    (h₁.add_const a).prodMk (h₂.add_const b)
  have hpre : MeasurableSet ((fun z : ℝ × ℝ => z.2 - z.1) ⁻¹' E) :=
    (measurable_snd.sub measurable_fst) hE
  rw [Measure.map_apply hm hpre]
  congr 1
  ext ω
  change N₂ ω + b - (N₁ ω + a) ∈ E ↔ N₂ ω - N₁ ω + (b - a) ∈ E
  rw [show N₂ ω + b - (N₁ ω + a) = N₂ ω - N₁ ω + (b - a) by ring]

/-- The independent additive transcript fails the ordered pure-DP inequality at time two.
This uses only equality of the two noise marginals and a finite upper essential bound. -/
theorem thm_discrete_additive_pair_not_private
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N₁ N₂ : Ω → ℝ)
    (h₁ : Measurable N₁) (h₂ : Measurable N₂) (hstat : μ.map N₂ = μ.map N₁)
    (M : ℝ) (hM : ∀ᵐ ω ∂μ, N₂ ω - N₁ ω ≤ M)
    {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) :
    ¬ ∀ b b' (B : Set (ℝ × ℝ)), MeasurableSet B →
      (additivePairCondLaw μ N₁ N₂ γ b B).toReal ≤
        Real.exp ε * (additivePairCondLaw μ N₁ N₂ γ b' B).toReal := by
  obtain ⟨E, hE, hzero, hpos⟩ :=
    thm_additive_discrete_bounded_jump_nogo μ N₁ N₂ h₁ h₂ hstat M hM hγ0 hγ1 hε
  let B : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => z.2 - z.1) ⁻¹' E
  have hB : MeasurableSet B := (measurable_snd.sub measurable_fst) hE
  have hterm (a b : ℝ) (w : ℝ) (hw : 0 ≤ w) :
      ((ENNReal.ofReal w • μ.map (fun ω => (N₁ ω + a, N₂ ω + b))) B).toReal =
        w * (μ {ω | N₂ ω - N₁ ω + (b - a) ∈ E}).toReal := by
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw,
      map_pair_apply_increment μ N₁ N₂ h₁ h₂ a b E hE]
  have hsum (b : Bool) :
      (additivePairCondLaw μ N₁ N₂ γ b B).toReal =
        (1 - γ / 2) * (μ {ω | N₂ ω - N₁ ω + (boolToReal b - boolToReal b) ∈ E}).toReal +
        (γ / 2) * (μ {ω | N₂ ω - N₁ ω + (boolToReal b - boolToReal (!b)) ∈ E}).toReal := by
    unfold additivePairCondLaw
    rw [add_apply, ENNReal.toReal_add,
      hterm _ _ _ (by linarith), hterm _ _ _ (by positivity)]
    all_goals
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      exact measure_ne_top _ _
  intro h
  have hbad := h true false B hB
  rw [hsum true, hsum false] at hbad
  simp only [boolToReal, ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false,
    sub_self, add_zero, sub_zero, zero_sub, ← sub_eq_add_neg] at hbad
  rw [hzero, mul_zero] at hbad
  linarith only [hbad, hpos]

private noncomputable def jumpOddsNum (p : ℤ → ℤ → ℝ) (γ : ℝ) (n k : ℤ) (r : ℝ) : ℝ :=
  r * (1 - γ / 2) * p (n - 1) k + (γ / 2) * p n (k - 1)

private noncomputable def jumpOddsDen (p : ℤ → ℤ → ℝ) (γ : ℝ) (n k : ℤ) (r : ℝ) : ℝ :=
  (1 - γ / 2) * p n k + r * (γ / 2) * p (n - 1) (k + 1)

/-- For public state `n` and increment `k`, the likelihood update preserves the odds interval
on every observation with positive probability. The numerator and denominator distinguish
the two possible current private bits. -/
def MarkovJumpOddsInvariant (p : ℤ → ℤ → ℝ) (γ ε : ℝ) : Prop :=
  ∀ (n k : ℤ) (r : ℝ), Real.exp (-ε) ≤ r → r ≤ Real.exp ε →
    (0 < jumpOddsNum p γ n k r ∨ 0 < jumpOddsDen p γ n k r) →
    Real.exp (-ε) ≤ jumpOddsNum p γ n k r / jumpOddsDen p γ n k r ∧
    jumpOddsNum p γ n k r / jumpOddsDen p γ n k r ≤ Real.exp ε

private lemma jumpOdds_sandwich (p : ℤ → ℤ → ℝ) (hp : ∀ n k, 0 ≤ p n k)
    {γ ε r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hinv : MarkovJumpOddsInvariant p γ ε) (n k : ℤ)
    (hr₀ : Real.exp (-ε) ≤ r) (hr₁ : r ≤ Real.exp ε) :
    Real.exp (-ε) * jumpOddsDen p γ n k r ≤ jumpOddsNum p γ n k r ∧
      jumpOddsNum p γ n k r ≤ Real.exp ε * jumpOddsDen p γ n k r := by
  have hγa : 0 ≤ 1 - γ / 2 := by linarith
  have hγb : 0 ≤ γ / 2 := by positivity
  have hr : 0 ≤ r := (Real.exp_pos _).le.trans hr₀
  have hnum : 0 ≤ jumpOddsNum p γ n k r :=
    add_nonneg (mul_nonneg (mul_nonneg hr hγa) (hp _ _)) (mul_nonneg hγb (hp _ _))
  have hden : 0 ≤ jumpOddsDen p γ n k r :=
    add_nonneg (mul_nonneg hγa (hp _ _)) (mul_nonneg (mul_nonneg hr hγb) (hp _ _))
  by_cases hd : 0 < jumpOddsDen p γ n k r
  · obtain ⟨hl, hu⟩ := hinv n k r hr₀ hr₁ (Or.inr hd)
    exact ⟨(le_div_iff₀ hd).mp hl, (div_le_iff₀ hd).mp hu⟩
  · have hd0 : jumpOddsDen p γ n k r = 0 := le_antisymm (not_lt.mp hd) hden
    have hn0 : jumpOddsNum p γ n k r = 0 := by
      by_contra hn
      have hn' : 0 < jumpOddsNum p γ n k r := lt_of_le_of_ne hnum (Ne.symm hn)
      have hl := (hinv n k r hr₀ hr₁ (Or.inl hn')).1
      rw [hd0, div_zero] at hl
      exact (not_le_of_gt (Real.exp_pos _)) hl
    rw [hn0, hd0]
    simp

/-- Interval invariance of the one-step additive posterior map implies the drift-Lipschitz
inequality. Zero-probability transitions are accounted for before clearing the denominators. -/
theorem thm_additive_drift_of_odds_invariant
    (p : ℤ → ℤ → ℝ) (hp : ∀ n k, 0 ≤ p n k)
    (hmean : ∀ n, Summable (fun k : ℤ => |(k : ℝ)| * p n k))
    {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε)
    (hinv : MarkovJumpOddsInvariant p γ ε) (n : ℤ) :
    (∑' k : ℤ, (k : ℝ) * p (n - 1) k) - (∑' k : ℤ, (k : ℝ) * p n k) ≤
      (γ * Real.exp ε / (2 - γ)) *
        ((∑' m : ℤ, max ((m : ℝ) - 1) 0 * p (n - 1) m) +
         (∑' m : ℤ, max (-(m : ℝ) - 1) 0 * p n m)) := by
  have hE : Real.exp (-ε) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
  have hprod : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  have hden : 0 < 2 - γ := by linarith
  refine thm_additive_drift_lipschitz p hp hmean hγ0 hγ1 ?_ ?_ n
  · intro j k
    have h := (jumpOdds_sandwich p hp hγ0 hγ1 hinv j k hE le_rfl).2
    unfold jumpOddsNum jumpOddsDen at h
    rw [mul_comm (γ / (2 - γ)), mul_div_assoc', le_div_iff₀ hden]
    apply le_of_mul_le_mul_left _ (Real.exp_pos ε)
    calc
      Real.exp ε * ((p (j - 1) k - p j k) * (2 - γ)) ≤
          (Real.exp ε * (Real.exp ε * (γ / 2) * p (j - 1) (k + 1)) -
            (γ / 2) * p j (k - 1)) * 2 := by
        linarith only [h]
      _ = Real.exp ε * ((Real.exp ε * p (j - 1) (k + 1) -
          Real.exp (-ε) * p j (k - 1)) * γ) := by
        linear_combination (p j (k - 1) * γ) * hprod
  · intro j k
    have h := (jumpOdds_sandwich p hp hγ0 hγ1 hinv j k le_rfl hE).1
    unfold jumpOddsNum jumpOddsDen at h
    rw [mul_comm (γ / (2 - γ)), mul_div_assoc', le_div_iff₀ hden]
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-ε))
    calc
      Real.exp (-ε) * ((p j k - p (j - 1) k) * (2 - γ)) ≤
          ((γ / 2) * p j (k - 1) -
            Real.exp (-ε) * (Real.exp (-ε) * (γ / 2) * p (j - 1) (k + 1))) * 2 := by
        linarith only [h]
      _ = Real.exp (-ε) * ((Real.exp ε * p j (k - 1) -
          Real.exp (-ε) * p (j - 1) (k + 1)) * γ) := by
        linear_combination -(p j (k - 1) * γ) * hprod

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
