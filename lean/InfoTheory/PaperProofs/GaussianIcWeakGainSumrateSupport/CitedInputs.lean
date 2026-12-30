import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Fano
import InfoTheory.Known.Certificates.GaussianInterferenceChannel

/-!
# Published theorems used as explicit hypotheses

Nothing in this file is an axiom.  Each cited theorem is a named proposition about the actual
objects; the results that need it take it as a visible hypothesis.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge

/-- **Cited input (Costa's concavity of entropy power).**
M. H. M. Costa, "A new entropy power inequality," IEEE Trans. Inf. Theory 31 (1985), 751--760;
A. Dembo, ibid. 35 (1989), 887--888; C. Villani, ibid. 46 (2000), 1695--1696.
For a random `n`-vector `X` with a density, finite differential entropy and finite second moment,
`t ↦ exp((2/n) h(X + √t Z))` is concave on `(0, ∞)`. -/
def CostaConcavity : Prop :=
  ∀ (n : ℕ) (μ : Measure (Vec n)) (f : Vec n → ℝ), 0 < n → IsProbabilityMeasure μ →
    Integrable sqn μ → Measurable f → (∀ x, 0 ≤ f x) →
    μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) →
    Integrable (fun x => log (f x)) μ →
    ConcaveOn ℝ (Set.Ioi 0) fun t => exp (2 / n * H μ t)

variable {n : ℕ}

lemma H_noise {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) : H (awgnNoise n s) t = h0 n (s + t) := by
  refine le_antisymm ?_ ?_
  · rw [add_comm]; exact H_le ht (noise_sqn s) hs (trCov_noise hs).le
  · have h := H_mono_degraded (μ := awgnNoise n s) ht (le_refl t) (noise_sqn s)
    have st : 0 < s + t := by positivity
    -- compare with the exact Gaussian density
    have e : out (awgnNoise n s) t = awgnNoise n (s + t) := noise_conv hs ht.le
    have dt := noise_dens (n := n) st
    rw [← e] at dt
    have a := (out_dens ht (noise_sqn (n := n) s)).ae_unique dt
    have b : H (awgnNoise n s) t = h0 n (s + t) := by
      unfold H
      have c : ∫ y, log (dens (awgnNoise n s) t y) ∂(out (awgnNoise n s) t) =
          ∫ y, log (gd (s + t) y) ∂(out (awgnNoise n s) t) :=
        integral_congr_ae (a.mono fun y hy => by simp only [hy])
      rw [c, e, noise_entropy st, neg_neg]
    exact b.ge

lemma exp_h0 {t : ℝ} (hn : 0 < n) (ht : 0 < t) : exp (2 / n * h0 n t) = 2 * π * exp 1 * t := by
  have : (n : ℝ) ≠ 0 := by positivity
  have e : 2 / (n : ℝ) * h0 n t = log (2 * π * t) + 1 := by unfold h0; field_simp
  rw [e, exp_add, exp_log (by positivity)]; ring

/-- Non-vacuity: the conclusion of `CostaConcavity` holds for every Gaussian input. -/
theorem costa_gaussian_instance {s : ℝ} (hn : 0 < n) (hs : 0 < s) :
    ConcaveOn ℝ (Set.Ioi 0) fun t => exp (2 / n * H (awgnNoise n s) t) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  have hz : 0 < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  simp only
  rw [H_noise hs.le hx, H_noise hs.le hy, H_noise hs.le hz, exp_h0 hn (by positivity),
    exp_h0 hn (by positivity), exp_h0 hn (by positivity)]
  simp only [smul_eq_mul]
  refine le_of_eq ?_
  linear_combination (2 * π * exp 1 * s) * hab

/-! ### Han--Kobayashi achievability -/

/-- One phase of a superposition scheme on blocks of `k` channel uses: independent laws of the
common parts `U₁, U₂` and private parts `V₁, V₂`, with `X_r = U_r + V_r`. -/
structure Phase (k : ℕ) where
  u₁ : Measure (Vec k)
  v₁ : Measure (Vec k)
  u₂ : Measure (Vec k)
  v₂ : Measure (Vec k)

namespace Phase
variable {k : ℕ} (a b : ℝ) (p : Phase k)

/-- The parts are laws of finite-second-moment random vectors. -/
structure Good : Prop where
  pu₁ : IsProbabilityMeasure p.u₁
  pv₁ : IsProbabilityMeasure p.v₁
  pu₂ : IsProbabilityMeasure p.u₂
  pv₂ : IsProbabilityMeasure p.v₂
  su₁ : Integrable sqn p.u₁
  sv₁ : Integrable sqn p.v₁
  su₂ : Integrable sqn p.u₂
  sv₂ : Integrable sqn p.v₂

/-- `I(X₁; Y₁ | U₂)`. -/
def A₁ : ℝ := H (p.u₁ ∗ p.v₁ ∗ scl a p.v₂) 1 - H (scl a p.v₂) 1
/-- `I(X₂; Y₂ | U₁)`. -/
def A₂ : ℝ := H (p.u₂ ∗ p.v₂ ∗ scl b p.v₁) 1 - H (scl b p.v₁) 1
/-- `I(X₁, U₂; Y₁)`. -/
def G₁ : ℝ := H ((p.u₁ ∗ p.v₁) ∗ scl a (p.u₂ ∗ p.v₂)) 1 - H (scl a p.v₂) 1
/-- `I(X₂, U₁; Y₂)`. -/
def G₂ : ℝ := H ((p.u₂ ∗ p.v₂) ∗ scl b (p.u₁ ∗ p.v₁)) 1 - H (scl b p.v₁) 1
/-- `I(X₁; Y₁ | U₁, U₂)`. -/
def D₁ : ℝ := H (p.v₁ ∗ scl a p.v₂) 1 - H (scl a p.v₂) 1
/-- `I(X₂; Y₂ | U₁, U₂)`. -/
def D₂ : ℝ := H (p.v₂ ∗ scl b p.v₁) 1 - H (scl b p.v₁) 1
/-- `I(X₁, U₂; Y₁ | U₁)`. -/
def E₁ : ℝ := H (p.v₁ ∗ scl a (p.u₂ ∗ p.v₂)) 1 - H (scl a p.v₂) 1
/-- `I(X₂, U₁; Y₂ | U₂)`. -/
def E₂ : ℝ := H (p.v₂ ∗ scl b (p.u₁ ∗ p.v₁)) 1 - H (scl b p.v₁) 1

end Phase

/-- **Cited input, extended (Han--Kobayashi achievability, compact form, coded time sharing).**
T. S. Han and K. Kobayashi, IEEE Trans. Inf. Theory 27 (1981), 49--60; H.-F. Chong, M. Motani,
H. K. Garg and H. El Gamal, ibid. 54 (2008), 3188--3195, Theorem 2; A. El Gamal and Y.-H. Kim,
*Network Information Theory* (2011), Theorem 6.4.
The published theorem is for discrete memoryless channels.  This proposition is its standard
extension to the Gaussian interference channel used in blocks of `k`: a finite time-sharing
variable with weights `w`, superposition inputs `X_r = U_r + V_r` with independent parts, where
the common parts `U_r` are white Gaussian (possibly zero) and the private parts `V_r` are
arbitrary with finite second moment, and average input powers with codes that satisfy the power
constraint for every codeword.  The extension (discretization or information-density decoding,
then power back-off) is assumed here, not proved.  `h` is in nats; rates are in bits per
channel use; the conclusion is membership in the closed operational region. -/
def HanKobayashiAchievability : Prop :=
  ∀ (a b P₁ P₂ R₁ R₂ : ℝ) (k m : ℕ) (w : Fin m → ℝ) (p : Fin m → Phase k), 0 < k →
    0 < P₁ → 0 < P₂ → 0 ≤ R₁ → 0 ≤ R₂ → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, (p i).Good) →
    (∀ i, ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      (p i).u₁ = awgnNoise k c₁ ∧ (p i).u₂ = awgnNoise k c₂) →
    ∑ i, w i * ∫ x, sqn x ∂((p i).u₁ ∗ (p i).v₁) ≤ k * P₁ →
    ∑ i, w i * ∫ x, sqn x ∂((p i).u₂ ∗ (p i).v₂) ≤ k * P₂ →
    k * R₁ * log 2 ≤ ∑ i, w i * (p i).A₁ a →
    k * R₂ * log 2 ≤ ∑ i, w i * (p i).A₂ b →
    k * (R₁ + R₂) * log 2 ≤ ∑ i, w i * ((p i).G₁ a + (p i).D₂ b) →
    k * (R₁ + R₂) * log 2 ≤ ∑ i, w i * ((p i).D₁ a + (p i).G₂ b) →
    k * (R₁ + R₂) * log 2 ≤ ∑ i, w i * ((p i).E₁ a + (p i).E₂ b) →
    k * (2 * R₁ + R₂) * log 2 ≤ ∑ i, w i * ((p i).G₁ a + (p i).D₁ a + (p i).E₂ b) →
    k * (R₁ + 2 * R₂) * log 2 ≤ ∑ i, w i * ((p i).G₂ b + (p i).D₂ b + (p i).E₁ a) →
    (R₁, R₂) ∈ capRegion a b P₁ P₂

/-- Non-vacuity of the conclusion: the zero rate pair. -/
theorem han_kobayashi_zero_instance (a b : ℝ) {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂) :
    ((0 : ℝ), (0 : ℝ)) ∈ capRegion a b P₁ P₂ :=
  subset_closure (Known.Certificates.GaussianInterferenceChannel.zero_achievable a b h₁.le h₂.le)

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
