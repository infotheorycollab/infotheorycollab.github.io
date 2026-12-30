import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorOutputWeights
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorWeights
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessMain

/-!
# Extracting arbitrary fractional count estimates from weighted energy
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Inverse-peak gamma scale with the order retained as its own parameter. -/
noncomputable def fractionalGammaScale (θ B : ℝ) (k : ℕ) : ℝ :=
  2 * (k : ℝ) / (θ * B)

/-- The input gamma weight takes value one at (pB). -/
noncomputable def fractionalGammaNorm (p θ B : ℝ) (k : ℕ) : ℝ :=
  Real.exp (fractionalGammaScale θ B k * (p * B)) * ((p * B) ^ (2 * k))⁻¹

lemma fractionalGammaNorm_pos {p θ B : ℝ} (hp : 0 < p) (hB : 0 < B) (k : ℕ) :
    0 < fractionalGammaNorm p θ B k := by
  unfold fractionalGammaNorm
  positivity

/-- The gamma weight in count scaling equals the exponential of its
fractional logarithmic height. -/
theorem fractionalGammaInput_eq_exp_height {p θ B u : ℝ} (hp : 0 < p) (hθ : 0 < θ)
    (hB : 0 < B) (hu : 0 < u) (k : ℕ) :
    gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k u =
      Real.exp (2 * (k : ℝ) * fractionalGammaHeight p θ (u / B)) := by
  have hpB := mul_pos hp hB
  have hratio : u / (p * B) = (u / B) / p := by rw [div_div, mul_comm B p]
  have hpow : ((p * B) ^ (2 * k))⁻¹ * u ^ (2 * k) =
      Real.exp (2 * (k : ℝ) * Real.log ((u / B) / p)) := by
    rw [inv_mul_eq_div, ← div_pow, ← Real.exp_log (pow_pos (div_pos hu hpB) (2 * k)),
      Real.log_pow, hratio]
    push_cast
    ring
  let γ := fractionalGammaScale θ B k
  have hscale : γ * (p * B) + -γ * u = 2 * (k : ℝ) * ((p - u / B) / θ) := by
    dsimp [γ, fractionalGammaScale]
    field_simp
    ring
  unfold gammaInputWeight fractionalGammaNorm
  change (Real.exp (γ * (p * B)) * ((p * B) ^ (2 * k))⁻¹) *
    Real.exp (-γ * u) * u ^ (2 * k) = _
  calc
    _ = (Real.exp (γ * (p * B)) * Real.exp (-γ * u)) *
        (((p * B) ^ (2 * k))⁻¹ * u ^ (2 * k)) := by ring
    _ = _ := by
      rw [← Real.exp_add, hscale, hpow, ← Real.exp_add, fractionalGammaHeight]
      congr 1
      ring

/-- A sufficiently small order-to-peak ratio makes the weighted zero-count
likelihood at most one wherever the input is nonnegative. -/
theorem fractionalGammaInput_mul_exp_neg_le_one {p θ B u : ℝ}
    (hp : 0 < p) (hθ : 0 < θ) (hB : 0 < B) (hu : 0 ≤ u) (k : ℕ)
    (hk : Real.exp (p / θ) * (2 * (k : ℝ) / (p * B)) ≤ 1) :
    gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k u *
      Real.exp (-u) ≤ 1 := by
  let n := 2 * k
  let γ := fractionalGammaScale θ B k
  have hγ : 0 ≤ γ := by dsimp [γ, fractionalGammaScale]; positivity
  have hpB : 0 < p * B := mul_pos hp hB
  have hn : (n : ℝ) = 2 * (k : ℝ) := by norm_num [n, Nat.cast_mul]
  have hexp : Real.exp (γ * (p * B)) = (Real.exp (p / θ)) ^ n := by
    rw [← Real.exp_nat_mul, hn]
    congr 1
    dsimp [γ, fractionalGammaScale]
    field_simp
  have hcount : Real.exp (-u) * u ^ n ≤ (n : ℝ) ^ n := by
    have h := poissonPmf_le_one hu n
    unfold poissonPmf at h
    have h' := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp h
    rw [one_mul] at h'
    have hfact : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    exact h'.trans hfact
  have hE : Real.exp (-γ * u) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hγ hu)
  have hcoef : 0 ≤ Real.exp (γ * (p * B)) * ((p * B) ^ n)⁻¹ := by positivity
  unfold gammaInputWeight fractionalGammaNorm
  change (Real.exp (γ * (p * B)) * ((p * B) ^ n)⁻¹) *
    Real.exp (-γ * u) * u ^ n * Real.exp (-u) ≤ 1
  calc
    _ = (Real.exp (γ * (p * B)) * ((p * B) ^ n)⁻¹) *
          (Real.exp (-γ * u) * (Real.exp (-u) * u ^ n)) := by ring
    _ ≤ (Real.exp (γ * (p * B)) * ((p * B) ^ n)⁻¹) * (1 * (n : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hE hcount (by positivity) zero_le_one) hcoef
    _ = (Real.exp (p / θ) * ((n : ℝ) / (p * B))) ^ n := by
      rw [hexp, mul_pow (Real.exp (p / θ)) ((n : ℝ) / (p * B)), div_pow]
      ring
    _ ≤ 1 := by
      rw [hn]
      exact pow_le_one₀ (by positivity) hk

/-- A weighted squared count bound on a fixed band transfers to the unweighted
bound at an exponential rate, with (B^{9/2}) as the polynomial factor. -/
theorem fractional_count_flatness_from_gamma_energy
    {B a b p α ε C : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hb : a ≤ b) (hp : b < p) (hα : 0 < α) (hε : 0 < ε) (hC : 0 ≤ C)
    (hheight : ε ≤ fractionalGammaHeight p a b) (haB : 25 ≤ a * B)
    (horder : 2 ≤ α * B ^ (1 / 3 : ℝ))
    (hlarge : 2 ≤ ε * (α * B ^ (1 / 3 : ℝ)))
    {I : Finset ℕ} {qA q : ℕ → ℝ}
    (hband : ∀ y ∈ I, a * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ b * B) :
    let k := Nat.floor (α * B ^ (1 / 3 : ℝ))
    let γ := fractionalGammaScale a B k
    let χ := gammaOutputWeight (fractionalGammaNorm p a B k) γ k
    γ ≤ 1 →
    (∀ y ∈ I, 2 * k ≤ y ∧
      (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1) +
        ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) + (y : ℝ) * γ ^ 2 ≤ 1) →
    (∑ y ∈ I, χ y * centralBinomWeight y * (qA y - q y) ^ 2 ≤ C * B ^ 5) →
    ∑ y ∈ I, (qA y - q y) ^ 2 ≤
      (C / ((1 / 2 : ℝ) * Real.sqrt a)) * B ^ (9 / 2 : ℝ) *
        Real.exp (-(ε * α / 2 * B ^ (1 / 3 : ℝ))) := by
  intro k γ χ hγ herr henergy
  have hp₀ := (ha.trans_le hb).trans hp
  have hγ₀ : 0 ≤ γ := by dsimp [γ, fractionalGammaScale]; positivity
  have hconst := fractionalGammaNorm_pos (θ := a) hp₀ hB k
  refine theorem2_count_flatness_from_weighted_l2 hB hC (by positivity) henergy ?_ ?_
  · intro y hy
    have h := centralBinomWeight_ge_quarter_sqrt
      (show 100 ≤ 4 * (a * B) by linarith)
      (show 4 * (a * B) / 4 ≤ (y : ℝ) by linarith [(hband y hy).1])
    calc
      _ = (1 / 4 : ℝ) * Real.sqrt (4 * (a * B)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul ha.le]
        have h4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
        ring
      _ ≤ _ := h
  · intro y hy
    obtain ⟨hyL, hyR⟩ := hband y hy
    obtain ⟨hky, he⟩ := herr y hy
    have hy₀ : (0 : ℝ) < y := (mul_pos ha hB).trans_le hyL
    have hypos : 0 < y := by exact_mod_cast hy₀
    have hH := (fractionalGammaHeight_right_segment_lower ha
      ((le_div_iff₀ hB).mpr hyL) ((div_le_iff₀ hB).mpr hyR) hp).2
    have hlow := fractionalGammaHeight_weight_lower hε horder (hheight.trans hH)
    have hχ := (gammaOutputWeight_exp_bounds hconst hγ₀ hγ hky hypos).1
    rw [fractionalGammaInput_eq_exp_height hp₀ ha hB hy₀] at hχ
    calc
      _ ≤ Real.exp (-1) * Real.exp (ε * (α * B ^ (1 / 3 : ℝ))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        calc
          _ = ε * (α * B ^ (1 / 3 : ℝ)) / 2 := by ring
          _ ≤ _ := by linarith only [hlarge]
      _ ≤ _ := by
        refine (mul_le_mul (Real.exp_le_exp.mpr ?_) hlow
          (Real.exp_nonneg _) (Real.exp_nonneg _)).trans hχ
        exact neg_le_neg he

run_cmd do
  for result in #[``fractionalGammaInput_eq_exp_height, ``fractionalGammaInput_mul_exp_neg_le_one,
      ``fractional_count_flatness_from_gamma_energy] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
