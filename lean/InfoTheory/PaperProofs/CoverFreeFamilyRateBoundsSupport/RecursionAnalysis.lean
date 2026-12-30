import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Entropy

/-!
# Analytic properties of the recursions `Φ_d` and `Φ_d^{(δ)}`

* running maxima, their monotonicity, continuity and attainment;
* `Φ_d` is continuous, `Φ_d(0) = 0`, and `0 ≤ Φ_d ≤ 1` on `[0,1]`;
* the `δ`-relaxed recursion is uniformly close to `Φ_d` as `δ → 0⁺`
  (the last step of the proof of Theorem 1).
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Real Set Filter Topology

/-! ### Running maxima -/

section runMax

variable {f : ℝ → ℝ}

lemma runMax_bdd (hf1 : ∀ s, 0 ≤ s → f s ≤ 1) (t : ℝ) : BddAbove (f '' Icc 0 t) :=
  ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact hf1 u hu.1⟩

lemma le_runMax (hf1 : ∀ s, 0 ≤ s → f s ≤ 1) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    f s ≤ runMax f t :=
  le_csSup (runMax_bdd hf1 t) ⟨s, ⟨hs0, hst⟩, rfl⟩

lemma runMax_le {t c : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc (0 : ℝ) t, f s ≤ c) : runMax f t ≤ c :=
  csSup_le ⟨f 0, 0, ⟨le_rfl, ht⟩, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)

lemma runMax_mono (hf1 : ∀ s, 0 ≤ s → f s ≤ 1) {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    runMax f t ≤ runMax f t' :=
  runMax_le ht (fun s hs => le_runMax hf1 hs.1 (hs.2.trans htt))

lemma runMax_zero (f : ℝ → ℝ) : runMax f 0 = f 0 := by
  unfold runMax; rw [Icc_self, image_singleton, csSup_singleton]

lemma runMax_eq_reparam (hf0 : f 0 = 0) (t : ℝ) :
    runMax f t = sSup ((fun s => f (s * max t 0)) '' Icc 0 1) := by
  unfold runMax
  rcases lt_or_ge t 0 with ht | ht
  · rw [Icc_eq_empty (not_le.mpr ht), image_empty, Real.sSup_empty, max_eq_right ht.le]
    have : (fun s : ℝ => f (s * 0)) '' Icc 0 1 = {0} := by
      ext y; simp only [mul_zero, hf0, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [this, csSup_singleton]
  · rw [max_eq_left ht]
    congr 1
    ext y
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨u, ⟨hu0, hut⟩, rfl⟩
      rcases eq_or_lt_of_le ht with h0 | hpos
      · subst h0
        have : u = 0 := le_antisymm hut hu0
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [this]⟩
      · refine ⟨u / t, ⟨div_nonneg hu0 ht, (div_le_one hpos).mpr hut⟩, ?_⟩
        rw [div_mul_cancel₀ _ hpos.ne']
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨s * t, ⟨mul_nonneg hs0 ht, by nlinarith⟩, rfl⟩

lemma continuous_runMax (hf : Continuous f) (hf0 : f 0 = 0) : Continuous (runMax f) := by
  have : runMax f = fun t => sSup ((fun s => f (s * max t 0)) '' Icc 0 1) :=
    funext (runMax_eq_reparam hf0)
  rw [this]
  exact isCompact_Icc.continuous_sSup (f := fun t s => f (s * max t 0)) (by fun_prop)

lemma exists_eq_runMax (hf : Continuous f) (hf1 : ∀ s, 0 ≤ s → f s ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s ∈ Icc (0 : ℝ) t, f s = runMax f t := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hf.continuousOn
  exact ⟨s, hs, le_antisymm (le_runMax hf1 hs.1 hs.2) (runMax_le ht (fun u hu => hmax hu))⟩

end runMax

/-! ### Properties of `Φ_d` -/

lemma Phi_le_one : ∀ (d : ℕ) {p : ℝ}, 0 ≤ p → Phi d p ≤ 1
  | 0, p, _ => h2_le_one p
  | 1, p, _ => h2_le_one p
  | (d + 2), p, hp => (min_le_left _ _).trans (b1_le_one _ hp)

lemma Phi_zero : ∀ d : ℕ, Phi d 0 = 0
  | 0 => h2_zero
  | 1 => h2_zero
  | (d + 2) => by
      show min (b1 (d + 2) 0) ((1 - 0) * runMax (Phi (d + 1)) 0) = 0
      rw [b1_zero, runMax_zero, Phi_zero (d + 1)]; simp

lemma Phi_nonneg : ∀ (d : ℕ) {p : ℝ}, p ∈ Icc (0 : ℝ) 1 → 0 ≤ Phi d p
  | 0, p, hp => h2_nonneg hp.1 hp.2
  | 1, p, hp => h2_nonneg hp.1 hp.2
  | (d + 2), p, hp => by
      show 0 ≤ min (b1 (d + 2) p) ((1 - p) * runMax (Phi (d + 1)) p)
      apply le_min (b1_nonneg (by omega) hp)
      apply mul_nonneg (by linarith [hp.2])
      have := le_runMax (fun s hs => Phi_le_one (d + 1) hs) le_rfl hp.1
      rw [Phi_zero] at this; exact this

lemma continuous_Phi : ∀ d : ℕ, Continuous (Phi d)
  | 0 => continuous_h2
  | 1 => continuous_h2
  | (d + 2) => by
      show Continuous fun p => min (b1 (d + 2) p) ((1 - p) * runMax (Phi (d + 1)) p)
      exact (continuous_b1 _).min ((continuous_const.sub continuous_id).mul
        (continuous_runMax (continuous_Phi (d + 1)) (Phi_zero (d + 1))))

lemma Phi_le_runMax (d : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) : Phi d s ≤ runMax (Phi d) t :=
  le_runMax (fun _ hs => Phi_le_one d hs) hs0 hst

lemma runMax_Phi_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ runMax (Phi d) t := by
  have := Phi_le_runMax d le_rfl ht; rwa [Phi_zero] at this

lemma Phi_le_b1 {d : ℕ} (hd : 2 ≤ d) (p : ℝ) : Phi d p ≤ b1 d p := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  exact min_le_left _ _

lemma Phi_le_rec {d : ℕ} (hd : 2 ≤ d) (p : ℝ) : Phi d p ≤ (1 - p) * runMax (Phi (d - 1)) p := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  exact min_le_right _ _

lemma PhiStar_bdd (d : ℕ) : BddAbove (Phi d '' Icc 0 1) :=
  runMax_bdd (fun _ hs => Phi_le_one d hs) 1

lemma Phi_le_PhiStar (d : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : Phi d p ≤ PhiStar d :=
  le_csSup (PhiStar_bdd d) ⟨p, hp, rfl⟩

lemma PhiStar_le {d : ℕ} {c : ℝ} (h : ∀ p ∈ Icc (0 : ℝ) 1, Phi d p ≤ c) : PhiStar d ≤ c :=
  csSup_le ⟨Phi d 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

lemma exists_eq_PhiStar (d : ℕ) : ∃ p ∈ Icc (0 : ℝ) 1, Phi d p = PhiStar d :=
  exists_eq_runMax (continuous_Phi d) (fun _ hs => Phi_le_one d hs) zero_le_one

lemma PhiStar_nonneg (d : ℕ) : 0 ≤ PhiStar d := by
  have := Phi_le_PhiStar d (p := 0) ⟨le_rfl, zero_le_one⟩; rwa [Phi_zero] at this

/-! ### Properties of `Φ_d^{(δ)}` -/

lemma PhiD_le_one (δ : ℝ) : ∀ (d : ℕ) {p : ℝ}, 0 ≤ p → PhiD δ d p ≤ 1
  | 0, p, _ => h2_le_one p
  | 1, p, _ => h2_le_one p
  | (d + 2), p, hp => (min_le_left _ _).trans (b1_le_one _ hp)

lemma PhiD_nonneg {δ : ℝ} (hδ : 0 ≤ δ) : ∀ (d : ℕ) {p : ℝ}, p ∈ Icc (0 : ℝ) 1 → 0 ≤ PhiD δ d p
  | 0, p, hp => h2_nonneg hp.1 hp.2
  | 1, p, hp => h2_nonneg hp.1 hp.2
  | (d + 2), p, hp => by
      show 0 ≤ min (b1 (d + 2) p) ((1 - p) * runMax (PhiD δ (d + 1)) (min 1 (p + δ)))
      apply le_min (b1_nonneg (by omega) hp)
      apply mul_nonneg (by linarith [hp.2])
      have h0 := PhiD_nonneg hδ (d + 1) (p := 0) ⟨le_rfl, zero_le_one⟩
      have := le_runMax (fun s hs => PhiD_le_one δ (d + 1) hs) le_rfl
        (show (0 : ℝ) ≤ min 1 (p + δ) from le_min zero_le_one (by linarith [hp.1]))
      linarith

lemma min_add_le (a b c : ℝ) (hc : 0 ≤ c) : min a (b + c) ≤ min a b + c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]; exact min_le_right _ _

/-- **Uniform approximation.** For every `d ≥ 1` and `ε > 0` there is `δ₀ > 0` such that
`Φ_d^{(δ)} ≤ Φ_d + ε` on `[0,1]` for all `δ ∈ (0, δ₀]`. -/
lemma PhiD_approx : ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∀ p ∈ Icc (0 : ℝ) 1, PhiD δ d p ≤ Phi d p + ε
  | 0, ε, hε => ⟨1, one_pos, fun δ _ _ p _ => by show h2 p ≤ h2 p + ε; linarith⟩
  | 1, ε, hε => ⟨1, one_pos, fun δ _ _ p _ => by show h2 p ≤ h2 p + ε; linarith⟩
  | (d + 2), ε, hε => by
      have hε2 : 0 < ε / 2 := by linarith
      obtain ⟨δ₁, hδ₁, hIH⟩ := PhiD_approx (d + 1) (ε / 2) hε2
      have hcont := continuous_runMax (continuous_Phi (d + 1)) (Phi_zero (d + 1))
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1)
        hcont.continuousOn
      obtain ⟨η, hη, hηprop⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) hε2
      refine ⟨min δ₁ (η / 2), lt_min hδ₁ (by linarith), ?_⟩
      intro δ hδ hδle p hp
      have hδ1 : δ ≤ δ₁ := hδle.trans (min_le_left _ _)
      have hδη : δ < η := lt_of_le_of_lt (hδle.trans (min_le_right _ _)) (by linarith)
      set t := min 1 (p + δ) with ht
      have ht0 : 0 ≤ t := le_min zero_le_one (by linarith [hp.1])
      have ht1 : t ≤ 1 := min_le_left _ _
      have hpt : p ≤ t := le_min hp.2 (by linarith)
      have htp : t - p ≤ δ := by have := min_le_right 1 (p + δ); linarith
      -- runMax of the relaxed level against the exact running maximum
      have hA : runMax (PhiD δ (d + 1)) t ≤ runMax (Phi (d + 1)) t + ε / 2 := by
        apply runMax_le ht0
        intro s hs
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht1⟩
        have := hIH δ hδ hδ1 s hs1
        have := Phi_le_runMax (d + 1) hs.1 hs.2
        linarith
      have hB : runMax (Phi (d + 1)) t ≤ runMax (Phi (d + 1)) p + ε / 2 := by
        have hdt : dist t p < η := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have hdist := hηprop t ⟨ht0, ht1⟩ p hp hdt
        rw [Real.dist_eq] at hdist
        have := le_abs_self (runMax (Phi (d + 1)) t - runMax (Phi (d + 1)) p)
        linarith
      show min (b1 (d + 2) p) ((1 - p) * runMax (PhiD δ (d + 1)) (min 1 (p + δ))) ≤
        min (b1 (d + 2) p) ((1 - p) * runMax (Phi (d + 1)) p) + ε
      rw [← ht]
      have h1p : 0 ≤ 1 - p := by linarith [hp.2]
      have hC : (1 - p) * runMax (PhiD δ (d + 1)) t ≤ (1 - p) * runMax (Phi (d + 1)) p + ε := by
        have := mul_le_mul_of_nonneg_left (hA.trans (by linarith [hB] :
          runMax (Phi (d + 1)) t + ε / 2 ≤ runMax (Phi (d + 1)) p + ε)) h1p
        nlinarith [hp.1]
      exact (min_le_min_left _ hC).trans (min_add_le _ _ _ hε.le)

/-- `sup_{[0,1]} Φ_d^{(δ)} ≤ Φ_d^* + ε` for suitable small `δ > 0`. -/
lemma exists_delta_sSup_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, sSup (PhiD δ d '' Icc 0 1) ≤ PhiStar d + ε := by
  obtain ⟨δ₀, hδ₀, h⟩ := PhiD_approx d ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  have := h δ₀ hδ₀ le_rfl p hp
  have := Phi_le_PhiStar d hp
  linarith

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
