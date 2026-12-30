import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.IidRecovery

/-! Recovery at a given ratio below the Kesten--Stigum bound: one value of the Gaussian
information is enough, for i.i.d. labels and for exactly balanced labels. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q : ℕ}

private theorem gap_perturb {K₀ J t : ℝ} (hK : 0 < K₀)
    (hgap : J < (q - 1) * t / 2 - (q - 1) * t ^ 2 / (4 * K₀)) :
    ∃ θ : ℝ, 0 < θ ∧
      (1 + θ) * (J + (q - 1) * (K₀ * (1 + 2 * θ) - t) ^ 2 / (4 * (K₀ * (1 + 2 * θ))) + θ) <
        K₀ * (q - 1) / 4 := by
  let g : ℝ → ℝ := fun θ => (1 + θ) *
    (J + (q - 1) * (K₀ * (1 + 2 * θ) - t) ^ 2 / (4 * (K₀ * (1 + 2 * θ))) + θ)
  have hgc : ContinuousAt g 0 := by
    have : (4 : ℝ) * (K₀ * (1 + 2 * 0)) ≠ 0 := by simpa using hK.ne'
    fun_prop (disch := assumption)
  have hg0 : g 0 < K₀ * (q - 1) / 4 := by
    have e : g 0 = J + ((q - 1) * K₀ / 4 - (q - 1) * t / 2 + (q - 1) * t ^ 2 / (4 * K₀)) := by
      simp only [g]; field_simp; ring
    rw [e]; linarith
  have hev := (hgc.eventually (eventually_lt_nhds hg0)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨θ, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨θ, h2, h1⟩

theorem limitRate_two (K₀ : ℝ) : limitRate 2 q K₀ = K₀ * (q - 1) / 4 := by
  unfold limitRate; norm_num

theorem ksBackground_lt_within (hq : 0 < q) {K₀ s : ℝ} (hs : 0 < s) :
    ksBackground 2 K₀ s < withinDegree 2 q (ksBackground 2 K₀ s) s := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  unfold withinDegree
  rw [monoFrac_two, div_inv_eq_mul]
  have : 0 < s * q := by positivity
  linarith

/-- **Recovery at a given ratio.** If the Gaussian information at some `t` lies below
`(q - 1) t / 2 - (q - 1) t² / (4 K₀)`, then at ratio `K₀` weak recovery is possible at every
sufficiently large bounded degree, both for i.i.d. labels and for exactly balanced labels. -/
theorem weakRecovery_at_ratio (hF : DivergingDegreeFormula q) (hq : 2 ≤ q) {K₀ t : ℝ}
    (hK : 0 < K₀) (ht : 0 < t)
    (hgap : Real.log q - gaussianEntropy q (q * t) <
      (q - 1) * t / 2 - (q - 1) * t ^ 2 / (4 * K₀)) :
    ∀ᶠ s in atTop,
      ksRatio 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) = K₀ ∧
      (∀ N : ℕ → ℝ, Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1) →
        IidWeakRecovery q N (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s)) ∧
      WeakRecovery 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) := by
  obtain ⟨θ, hθ, hg⟩ := gap_perturb hK hgap
  have hKθ : 0 < K₀ * θ := by positivity
  have hρ1 : K₀ < K₀ * (1 + 2 * θ) := by linarith
  have hρ2 : K₀ * (1 + θ) < K₀ * (1 + 2 * θ) := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = rmvPotential q (K₀ * (1 + 2 * θ)) t + θ := ⟨_, rfl⟩
  have hB : (1 + θ) * A < K₀ * (q - 1) / 4 := by rw [hA]; exact hg
  have hq1 : (1 : ℝ) ≤ q - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hA' : A < K₀ * (q - 1) / 4 := by
    rcases le_total A 0 with h | h
    · exact h.trans_lt (by positivity)
    · nlinarith
  have hI := iid_information_le hF hq hK hρ1 ht.le hθ
  have hE := entropy_liminf_ge hF hq hK hθ hρ2 ht.le hθ
  rw [← limitRate_two] at hA' hB
  have hlim := likelihoodRate_tendsto (q := q) hq le_rfl hK
  filter_upwards [hI, hE, hlim.eventually (eventually_gt_nhds hA'),
    hlim.eventually (eventually_gt_nhds hB), eventually_gt_atTop 0] with s h1 h2 h3 h4 h5
  rw [← hA] at h1 h2
  have hab := ksBackground_lt_within (q := q) (by omega) (K₀ := K₀) h5
  exact ⟨ksRatio_ksBackground (by omega) le_rfl hK h5,
    fun N hN => iidWeakRecovery_of_information hq hN (h1.1.trans hab) h1.1 hab.ne' (h1.2 N hN) h3,
    weakRecovery_of_entropy hq le_rfl (h1.1.trans hab) h1.1 (by linarith [h2.2])⟩

/-- **All ratios above a certified one.** The condition at `K₁` implies the condition, and
hence recovery, at every larger ratio. -/
theorem weakRecovery_above_ratio (hF : DivergingDegreeFormula q) (hq : 2 ≤ q) {K₁ t : ℝ}
    (hK : 0 < K₁) (ht : 0 < t)
    (hgap : Real.log q - gaussianEntropy q (q * t) <
      (q - 1) * t / 2 - (q - 1) * t ^ 2 / (4 * K₁)) {K₀ : ℝ} (h : K₁ ≤ K₀) :
    ∀ᶠ s in atTop,
      ksRatio 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) = K₀ ∧
      (∀ N : ℕ → ℝ, Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1) →
        IidWeakRecovery q N (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s)) ∧
      WeakRecovery 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) := by
  refine weakRecovery_at_ratio hF hq (hK.trans_le h) ht (hgap.trans_le ?_)
  have hq1 : (0 : ℝ) ≤ q - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h1 : (q - 1) * t ^ 2 / (4 * K₀) ≤ (q - 1) * t ^ 2 / (4 * K₁) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith

/-- **First-moment ratio on graphs, for both label laws.** No cited formula is used. -/
theorem weakRecovery_first_moment_both (hq : 2 ≤ q) {K₀ : ℝ}
    (h : 4 * Real.log q / (q - 1) < K₀) :
    ∀ᶠ s in atTop,
      ksRatio 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) = K₀ ∧
      (∀ N : ℕ → ℝ, Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1) →
        IidWeakRecovery q N (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s)) ∧
      WeakRecovery 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  have hK : 0 < K₀ := lt_trans (by positivity) h
  have hL : Real.log q < limitRate 2 q K₀ := by
    rw [div_lt_iff₀ hq1] at h
    rw [limitRate_two]; linarith
  have hbal := weakRecovery_of_limitRate (d := 2) hq le_rfl (K₀ := K₀) (by
    refine lt_of_eq_of_lt ?_ h
    norm_num)
  filter_upwards [hbal, (likelihoodRate_tendsto hq le_rfl hK).eventually (eventually_gt_nhds hL),
    (ksBackground_tendsto le_rfl hK).eventually_gt_atTop 0, eventually_gt_atTop 0]
    with s h3 h4 h5 h6
  have hab := ksBackground_lt_within (q := q) (by omega) (K₀ := K₀) h6
  refine ⟨ksRatio_ksBackground (by omega) le_rfl hK h6, fun N hN => ?_, h3⟩
  have hN' := normalizer_tendsto hN
  refine iidWeakRecovery_of_information hq hN (h5.trans hab) h5 hab.ne' ?_ h4
  filter_upwards [hN'.eventually_ge_atTop (withinDegree 2 q (ksBackground 2 K₀ s) s),
    eventually_gt_atTop 0] with n h7 h8
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h8
  have hNp : 0 < N n := (h5.trans hab).trans_le h7
  rw [div_le_iff₀ hn0, mul_comm]
  exact sbmInfo_iid_le_log (by omega) (div_nonneg (h5.trans hab).le hNp.le)
    ((div_le_one hNp).mpr h7) (div_nonneg h5.le hNp.le) ((div_le_one hNp).mpr (hab.le.trans h7))

/-- **Recovery below the Kesten--Stigum bound on graphs, for both label laws.** For every `q ≥ 5`
there is `K_q < 1` such that, at every ratio in `(K_q, 1)` and every sufficiently large bounded
degree, weak recovery is possible with i.i.d. uniform labels, for every normalization `N n ~ n`
of the edge probabilities, and with exactly balanced labels. -/
theorem weakRecovery_subKS_both (h5 : 5 ≤ q) (hF : q ≤ 10 → DivergingDegreeFormula q) :
    ∃ K₁ < 1, 0 < K₁ ∧ ∀ K₀, K₁ < K₀ → K₀ < 1 → ∀ᶠ s in atTop,
      ksRatio 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) = K₀ ∧
      (∀ N : ℕ → ℝ, Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1) →
        IidWeakRecovery q N (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s)) ∧
      WeakRecovery 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) := by
  obtain ⟨K₁, h1, h1', h⟩ := iidWeakRecovery_subKS_graphs h5 hF
  obtain ⟨K₂, h2, h2', h'⟩ := weakRecovery_subKS_graphs h5 hF
  refine ⟨max K₁ K₂, max_lt h1 h2, lt_max_of_lt_left h1', fun K₀ h3 h4 => ?_⟩
  filter_upwards [h K₀ ((le_max_left _ _).trans_lt h3) h4,
    h' K₀ ((le_max_right _ _).trans_lt h3) h4] with s h5 h6
  exact ⟨h5.1, h5.2, h6.2⟩

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
