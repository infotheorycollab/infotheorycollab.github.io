import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.DominationConverse
import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Padding
import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.CitedInputs

/-! The mismatch capacity equals the limit of the multi-letter LM rates: Theorem 1, the
domination case, and the full-support and binary-input corollaries. -/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- The asymptotic form of a converse: reliable long codes have rate at most the multi-letter
LM rate at their own length, up to a vanishing gap. -/
def VanishingGap (W : DMC X Y) (q : X → Y → ℝ) : Prop :=
  ∀ η > 0, ∃ ε₁ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (M : ℕ) (c : Fin M → Fin n → X), 0 < M →
    averageError W q c ≤ ε₁ → Real.log M / n ≤ kLetterLM W q n + η

theorem outputs_nonempty [Nonempty X] (W : DMC X Y) : Nonempty Y := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := W.sum_one (Classical.arbitrary X)
  simp at this

theorem achievable_le_of_gap [Nonempty X] {W : DMC X Y} {q : X → Y → ℝ}
    (h : VanishingGap W q) {R : ℝ} (hR : Achievable W q R) : R ≤ multiLetterLM W q := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε₁, hε₁, N₁, h₁⟩ := h (η / 2) (half_pos hη)
  obtain ⟨N₂, h₂⟩ := hR (η / 2) (half_pos hη) ε₁ hε₁
  let n := max (max N₁ N₂) 1
  obtain ⟨M, c, hM, hrate, herr⟩ := h₂ n ((le_max_right _ _).trans (le_max_left _ _))
  have h3 := h₁ n ((le_max_left _ _).trans (le_max_left _ _)) M c hM herr
  have h4 := kLetterLM_le_multiLetterLM W q (le_max_right (max N₁ N₂) 1)
  change kLetterLM W q n ≤ _ at h4
  linarith

theorem achievable_of_lt [Nonempty X] (hCN : CsiszarNarayanAchievability.{u, v}) (W : DMC X Y)
    {q : X → Y → ℝ} (hq : ∀ x y, 0 < q x y) {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR : R < kLetterLM W q k) : Achievable W q R := by
  intro γ hγ ε hε
  obtain ⟨κ, hκ, N, h⟩ := hCN X Y W q hq k hk R hR
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(κ * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨max N N', fun n hn => ?_⟩
  obtain ⟨M, c, hM, hrate, herr⟩ := h n ((le_max_left _ _).trans hn)
  exact ⟨M, c, hM, by linarith, averageFailure_le_of_forall hM W c _ fun m =>
    (herr m).trans (hN' n ((le_max_right _ _).trans hn))⟩

/-- Capacity from a converse with vanishing gap and the cited achievability theorem. -/
theorem capacity_eq_of_gap [Nonempty X] (hCN : CsiszarNarayanAchievability.{u, v}) {W : DMC X Y}
    {q : X → Y → ℝ} (hq : ∀ x y, 0 < q x y) (h : VanishingGap W q) :
    mismatchCapacity W q = multiLetterLM W q ∧
      Tendsto (kLetterLM W q) atTop (𝓝 (mismatchCapacity W q)) := by
  have hub (R : ℝ) (hR : Achievable W q R) : R ≤ multiLetterLM W q := achievable_le_of_gap h hR
  have hne : ({R | Achievable W q R} : Set ℝ).Nonempty :=
    ⟨-1, achievable_of_lt hCN W hq le_rfl
      ((by norm_num : (-1 : ℝ) < 0).trans_le (kLetterLM_nonneg W q 1))⟩
  have heq : mismatchCapacity W q = multiLetterLM W q := by
    refine le_antisymm (csSup_le hne hub) (multiLetterLM_le fun k hk => ?_)
    exact le_of_forall_lt fun R hR => by
      obtain ⟨R', h1, h2⟩ := exists_between hR
      exact h1.trans_le (le_csSup ⟨_, hub⟩ (achievable_of_lt hCN W hq hk h2))
  exact ⟨heq, heq ▸ kLetterLM_tendsto W hq⟩

/-- Theorem 2 has a vanishing gap. -/
theorem gap_of_driftCertificate [Nonempty X] (W : DMC X Y) {q : X → Y → ℝ}
    (hq : ∀ x y, 0 < q x y) (cert : DriftCertificate W (logMetric q)) : VanishingGap W q := by
  haveI : Nonempty Y := outputs_nonempty W
  intro η hη
  let K := Real.exp ((1 : ℝ) ^ 2 * contiguityConstant cert.redrawChannel W / 2)
  let b := scoreOscillation (logMetric q) / (cert.margin * 1)
  let p (ε : ℝ) := K * √(2 * ε)
  let δ (ε : ℝ) := 2 * ε + b * √(p ε / (1 - p ε))
  let g (ε : ℝ) := Real.binEntropy (δ ε) + δ ε * Real.log (Fintype.card X)
  have hp0 : p 0 = 0 := by simp [p]
  have hδ0 : δ 0 = 0 := by simp [δ, hp0]
  have hg0 : g 0 = 0 := by simp [g, hδ0]
  have hpc : ContinuousAt p 0 := by
    have : Continuous p := by fun_prop
    exact this.continuousAt
  have hδc : ContinuousAt δ 0 := by
    refine (continuous_const.mul continuous_id).continuousAt.add (continuousAt_const.mul ?_)
    refine Real.continuous_sqrt.continuousAt.comp (hpc.div (continuousAt_const.sub hpc) ?_)
    rw [hp0]
    norm_num
  have hgc : ContinuousAt g 0 :=
    (Real.binEntropy_continuous.continuousAt.comp hδc).add (hδc.mul continuousAt_const)
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), p ε < 1 :=
    hpc.eventually_lt continuousAt_const (by rw [hp0]; exact one_pos)
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), δ ε < 1 / 2 :=
    hδc.eventually_lt continuousAt_const (by rw [hδ0]; norm_num)
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε < η / 2 :=
    hgc.eventually_lt continuousAt_const (by rw [hg0]; exact half_pos hη)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  have hlim : Tendsto (fun n : ℕ => Real.log 2 / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_le_const (half_pos hη))
  refine ⟨r / 2, half_pos hr, max N 1, fun n hn M c hM herr => ?_⟩
  have hn1 : 0 < n := (le_max_right N 1).trans hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have he0 : 0 ≤ averageError W q c := averageFailure_nonneg W c _
  obtain ⟨hp, hδ, hg⟩ := hball (y := averageError W q c) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg he0]
    linarith)
  have hsq : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn1)
  have hF := finiteLengthConverse W hq cert hn1 hM c 1 ⟨one_pos, hsq⟩ hp hδ.le
  have hF' : Real.log M ≤ n * kLetterLM W q n + n * g (averageError W q c) + Real.log 2 := hF
  have hN' := hN n ((le_max_left _ _).trans hn)
  rw [div_le_iff₀ hn'] at hN' ⊢
  nlinarith

/-- The domination converse has a vanishing gap. -/
theorem gap_of_domination [Nonempty X] (W : DMC X Y) {q : X → Y → ℝ}
    (hq : ∀ x y, 0 < q x y) (hdom : Domination W (logMetric q)) : VanishingGap W q := by
  haveI : Nonempty Y := outputs_nonempty W
  intro η hη
  let g (ε : ℝ) := Real.binEntropy (4 * ε) + 4 * ε * Real.log (Fintype.card X)
  have hgc : Continuous g :=
    (Real.binEntropy_continuous.comp (continuous_const.mul continuous_id)).add
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hg0 : g 0 = 0 := by simp [g]
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε < η / 2 :=
    hgc.continuousAt.eventually_lt continuousAt_const (by rw [hg0]; exact half_pos hη)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h3
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine h.congr fun n => ?_
    simp
  have hlim : Tendsto (fun n : ℕ => (Real.log 2 + Fintype.card X * Real.log ((n : ℝ) + 1)) / n)
      atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
      (hlog.const_mul (Fintype.card X : ℝ))
    rw [mul_zero, add_zero] at h
    refine h.congr fun n => ?_
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_le_const (half_pos hη))
  refine ⟨min (r / 2) (1 / 8), lt_min (half_pos hr) (by norm_num), max N 1,
    fun n hn M c hM herr => ?_⟩
  have hn1 : 0 < n := (le_max_right N 1).trans hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have he0 : 0 ≤ averageError W q c := averageFailure_nonneg W c _
  have he1 := herr.trans (min_le_left _ _)
  have he2 := herr.trans (min_le_right _ _)
  have hg := hball (y := averageError W q c) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg he0]
    linarith)
  have hF := dominationConverse W hq hdom hn1 hM c (by linarith)
  have hF' : Real.log M ≤ n * kLetterLM W q n + n * g (averageError W q c) +
      (Real.log 2 + Fintype.card X * Real.log ((n : ℝ) + 1)) := hF
  have hN' := hN n ((le_max_left _ _).trans hn)
  rw [div_le_iff₀ hn'] at hN' ⊢
  nlinarith

/-- Theorem 1. A drift certificate implies the Csiszár--Narayan conjecture. -/
theorem capacity_eq_of_driftCertificate [Nonempty X] (hCN : CsiszarNarayanAchievability.{u, v})
    (W : DMC X Y) (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y)
    (cert : Nonempty (DriftCertificate W (logMetric q))) :
    mismatchCapacity W q = multiLetterLM W q ∧
      Tendsto (kLetterLM W q) atTop (𝓝 (mismatchCapacity W q)) :=
  cert.elim fun c => capacity_eq_of_gap hCN hq (gap_of_driftCertificate W hq c)

/-- The domination case. -/
theorem capacity_eq_of_domination [Nonempty X] (hCN : CsiszarNarayanAchievability.{u, v})
    (W : DMC X Y) (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (h : Domination W (logMetric q)) :
    mismatchCapacity W q = multiLetterLM W q ∧
      Tendsto (kLetterLM W q) atTop (𝓝 (mismatchCapacity W q)) :=
  capacity_eq_of_gap hCN hq (gap_of_domination W hq h)

/-- Corollary 1: channels with full support. -/
theorem capacity_eq_of_fullSupport [Nonempty X] (hCN : CsiszarNarayanAchievability.{u, v})
    (W : DMC X Y) (hW : ∀ x y, 0 < W.trans x y) (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) :
    mismatchCapacity W q = multiLetterLM W q ∧
      Tendsto (kLetterLM W q) atTop (𝓝 (mismatchCapacity W q)) :=
  capacity_eq_of_driftCertificate hCN W q hq (fullSupport_certificate W _ hW)

/-- Two inputs always satisfy one of the two conditions. -/
theorem binary_certificate_or_domination (W : DMC Bool Y) (s : Bool → Y → ℝ) :
    Nonempty (DriftCertificate W s) ∨ Domination W s := by
  classical
  by_cases hdiff : MetricEquivalent s false true
  · right
    obtain ⟨y₀⟩ := outputs_nonempty W
    refine ⟨fun x => s x y₀, fun x z y _ => ?_⟩
    have h := hdiff y y₀
    unfold scoreDiff at *
    cases x <;> cases z <;> simp only <;> linarith
  · have h := binaryCertificate_domination_iff W s hdiff
    rcases lt_or_ge ((rowSupport W true).inf' (rowSupport_nonempty W true) (scoreDiff s false true))
      ((rowSupport W false).sup' (rowSupport_nonempty W false) (scoreDiff s false true)) with h' | h'
    · exact Or.inl (h.1.2 h')
    · exact Or.inr (h.2.2 h')

/-- Corollary 2: channels with two inputs and any finite output alphabet. -/
theorem capacity_eq_of_binaryInput (hCN : CsiszarNarayanAchievability.{0, v}) (W : DMC Bool Y)
    (q : Bool → Y → ℝ) (hq : ∀ x y, 0 < q x y) :
    mismatchCapacity W q = multiLetterLM W q ∧
      Tendsto (kLetterLM W q) atTop (𝓝 (mismatchCapacity W q)) :=
  (binary_certificate_or_domination W (logMetric q)).elim
    (capacity_eq_of_driftCertificate hCN W q hq) (capacity_eq_of_domination hCN W q hq)

end InfoTheory.PaperProofs.MismatchMultiletterLM
