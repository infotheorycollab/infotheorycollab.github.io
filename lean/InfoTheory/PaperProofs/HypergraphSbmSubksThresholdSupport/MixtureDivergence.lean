import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.LocalEntropy
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Likelihood

/-! Relative entropy of a mixture of Bernoulli products against a Bernoulli product. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {α S : Type*} [DecidableEq α] [Fintype S]

theorem edgeWeight_insert_not {E : Finset α} {e : α} (he : e ∉ E) (p : α → ℝ) {G : Finset α}
    (hG : G ⊆ E) : edgeWeight (insert e E) p G = (1 - p e) * edgeWeight E p G := by
  have h1 : insert e E \ G = insert e (E \ G) :=
    Finset.insert_sdiff_of_notMem _ fun h => he (hG h)
  unfold edgeWeight
  rw [h1, Finset.prod_insert fun h => he (Finset.mem_sdiff.mp h).1]
  ring

theorem edgeWeight_insert_mem {E : Finset α} {e : α} (he : e ∉ E) (p : α → ℝ) {G : Finset α}
    (hG : G ⊆ E) : edgeWeight (insert e E) p (insert e G) = p e * edgeWeight E p G := by
  have h1 : insert e E \ insert e G = E \ G := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact absurd h1 h2
      · exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, fun h => he (h ▸ h1), h2⟩
  unfold edgeWeight
  rw [h1, Finset.prod_insert fun h => he (hG h)]
  ring

theorem edgeWeight_pos {E : Finset α} {p : α → ℝ} (h0 : ∀ e ∈ E, 0 < p e)
    (h1 : ∀ e ∈ E, p e < 1) {G : Finset α} (hG : G ⊆ E) : 0 < edgeWeight E p G :=
  mul_pos (Finset.prod_pos fun e he => h0 e (hG he))
    (Finset.prod_pos fun e he => sub_pos.mpr (h1 e (Finset.sdiff_subset he)))

/-- One-edge step, as an inequality. -/
theorem split_log_le {A B r c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hc : 0 < c)
    (hc1 : c < 1) :
    A * Real.log (A / ((1 - c) * r)) + B * Real.log (B / (c * r)) ≤
      (A + B) * Real.log ((A + B) / r) +
        (B - c * (A + B)) ^ 2 / (A + B) * (1 / (c * (1 - c))) := by
  have hc1' : 0 < 1 - c := sub_pos.mpr hc1
  rcases (add_nonneg hA hB).eq_or_lt with h0 | hm
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    simp [hA0, hB0]
  have key {X w : ℝ} (hX : 0 ≤ X) (hw : 0 < w) :
      X * Real.log (X / (w * r)) ≤ X * Real.log ((A + B) / r) + X * (X / (w * (A + B)) - 1) := by
    rcases hX.eq_or_lt with h | h
    · simp [← h]
    have h1 : X / (w * r) = (A + B) / r * (X / (w * (A + B))) := by field_simp
    rw [h1, Real.log_mul (by positivity) (by positivity), mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by positivity)) h.le)
  refine (add_le_add (key hA hc1') (key hB hc)).trans (le_of_eq ?_)
  field_simp
  ring

theorem add_sq_div_le {x₁ x₂ m₁ m₂ : ℝ} (h1 : 0 ≤ m₁) (h2 : 0 ≤ m₂) (h1' : m₁ = 0 → x₁ = 0)
    (h2' : m₂ = 0 → x₂ = 0) :
    (x₁ + x₂) ^ 2 / (m₁ + m₂) ≤ x₁ ^ 2 / m₁ + x₂ ^ 2 / m₂ := by
  rcases h1.eq_or_lt with h | h
  · simp [← h, h1' h.symm]
  rcases h2.eq_or_lt with h3 | h3
  · simp [← h3, h2' h3.symm]
  rw [div_add_div _ _ h.ne' h3.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg h1 h2, sq_nonneg (x₁ * m₂ - x₂ * m₁),
    mul_nonneg (add_nonneg h1 h2) (sq_nonneg (x₁ * m₂ - x₂ * m₁))]

/-- Mixture weight. -/
def mixWeight (w : S → ℝ) (P : S → α → ℝ) (E G : Finset α) : ℝ :=
  ∑ σ, w σ * edgeWeight E (P σ) G

/-- Mixture average of `P σ e - c e`. -/
def mixDev (w : S → ℝ) (P : S → α → ℝ) (c : α → ℝ) (e : α) (E G : Finset α) : ℝ :=
  ∑ σ, w σ * edgeWeight E (P σ) G * (P σ e - c e)

/-- Relative entropy of a mixture of products is at most the sum over coordinates of the
second moments of the centred posterior means. -/
theorem mixture_kl_le {w : S → ℝ} (hw : ∀ σ, 0 ≤ w σ) (hw1 : ∑ σ, w σ = 1) {P : S → α → ℝ}
    {c : α → ℝ} (E : Finset α) (hP0 : ∀ σ, ∀ e ∈ E, 0 ≤ P σ e) (hP1 : ∀ σ, ∀ e ∈ E, P σ e ≤ 1)
    (hc0 : ∀ e ∈ E, 0 < c e) (hc1 : ∀ e ∈ E, c e < 1) :
    ∑ G ∈ E.powerset, mixWeight w P E G * Real.log (mixWeight w P E G / edgeWeight E c G) ≤
      ∑ e ∈ E, (∑ G ∈ E.powerset, mixDev w P c e E G ^ 2 / mixWeight w P E G) *
        (1 / (c e * (1 - c e))) := by
  induction E using Finset.induction_on with
  | empty => simp [mixWeight, edgeWeight, hw1]
  | insert e E he ih =>
    have hP0' := fun σ e' (h : e' ∈ E) => hP0 σ e' (mem_insert_of_mem h)
    have hP1' := fun σ e' (h : e' ∈ E) => hP1 σ e' (mem_insert_of_mem h)
    have hc0' := fun e' (h : e' ∈ E) => hc0 e' (mem_insert_of_mem h)
    have hc1' := fun e' (h : e' ∈ E) => hc1 e' (mem_insert_of_mem h)
    have ih' := ih hP0' hP1' hc0' hc1'
    have hce0 := hc0 e (mem_insert_self _ _)
    have hce1 := hc1 e (mem_insert_self _ _)
    let A (G : Finset α) : ℝ := mixWeight w P (insert e E) G
    let B (G : Finset α) : ℝ := mixWeight w P (insert e E) (insert e G)
    have hAeq {G : Finset α} (hG : G ⊆ E) :
        A G = ∑ σ, w σ * ((1 - P σ e) * edgeWeight E (P σ) G) :=
      Finset.sum_congr rfl fun σ _ => by rw [edgeWeight_insert_not he _ hG]
    have hBeq {G : Finset α} (hG : G ⊆ E) :
        B G = ∑ σ, w σ * (P σ e * edgeWeight E (P σ) G) :=
      Finset.sum_congr rfl fun σ _ => by rw [edgeWeight_insert_mem he _ hG]
    have hEW {G : Finset α} (hG : G ⊆ E) (σ) : 0 ≤ edgeWeight E (P σ) G :=
      edgeWeight_nonneg (hP0' σ) (hP1' σ) hG
    have hAt {G : Finset α} (hG : G ⊆ E) (σ) : 0 ≤ w σ * ((1 - P σ e) * edgeWeight E (P σ) G) :=
      mul_nonneg (hw σ) (mul_nonneg (sub_nonneg.mpr (hP1 σ e (mem_insert_self _ _))) (hEW hG σ))
    have hBt {G : Finset α} (hG : G ⊆ E) (σ) : 0 ≤ w σ * (P σ e * edgeWeight E (P σ) G) :=
      mul_nonneg (hw σ) (mul_nonneg (hP0 σ e (mem_insert_self _ _)) (hEW hG σ))
    have hA0 {G : Finset α} (hG : G ⊆ E) : 0 ≤ A G := by
      rw [hAeq hG]; exact Finset.sum_nonneg fun σ _ => hAt hG σ
    have hB0 {G : Finset α} (hG : G ⊆ E) : 0 ≤ B G := by
      rw [hBeq hG]; exact Finset.sum_nonneg fun σ _ => hBt hG σ
    have hAB {G : Finset α} (hG : G ⊆ E) : A G + B G = mixWeight w P E G := by
      rw [hAeq hG, hBeq hG, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    -- monotonicity of the second moments
    have hmono (e' : α) : ∑ G ∈ E.powerset, mixDev w P c e' E G ^ 2 / mixWeight w P E G ≤
        ∑ G ∈ (insert e E).powerset,
          mixDev w P c e' (insert e E) G ^ 2 / mixWeight w P (insert e E) G := by
      rw [Finset.sum_powerset_insert he, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun G hG => ?_
      have hG' := Finset.mem_powerset.mp hG
      have h1 : mixDev w P c e' E G =
          mixDev w P c e' (insert e E) G + mixDev w P c e' (insert e E) (insert e G) := by
        unfold mixDev
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [edgeWeight_insert_not he _ hG', edgeWeight_insert_mem he _ hG']; ring
      rw [h1, ← hAB hG']
      refine add_sq_div_le (hA0 hG') (hB0 hG') (fun h => ?_) fun h => ?_
      · rw [hAeq hG', Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hAt hG' σ] at h
        refine Finset.sum_eq_zero fun σ hσ => ?_
        rw [edgeWeight_insert_not he _ hG', h σ hσ, zero_mul]
      · rw [hBeq hG', Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hBt hG' σ] at h
        refine Finset.sum_eq_zero fun σ hσ => ?_
        rw [edgeWeight_insert_mem he _ hG', h σ hσ, zero_mul]
    rw [Finset.sum_insert he, Finset.sum_powerset_insert he, ← Finset.sum_add_distrib]
    have hstep : ∀ G ∈ E.powerset,
        mixWeight w P (insert e E) G *
            Real.log (mixWeight w P (insert e E) G / edgeWeight (insert e E) c G) +
          mixWeight w P (insert e E) (insert e G) * Real.log
            (mixWeight w P (insert e E) (insert e G) / edgeWeight (insert e E) c (insert e G)) ≤
        mixWeight w P E G * Real.log (mixWeight w P E G / edgeWeight E c G) +
          mixDev w P c e E G ^ 2 / mixWeight w P E G * (1 / (c e * (1 - c e))) := by
      intro G hG
      have hG' := Finset.mem_powerset.mp hG
      have h := split_log_le (hA0 hG') (hB0 hG') (edgeWeight_pos hc0' hc1' hG') hce0 hce1
      rw [edgeWeight_insert_not he _ hG', edgeWeight_insert_mem he _ hG']
      refine h.trans (le_of_eq ?_)
      rw [hAB hG']
      have : mixDev w P c e E G = B G - c e * mixWeight w P E G := by
        rw [hBeq hG', mixWeight, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun σ _ => by ring
      rw [this]
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_comm]
    have hpos (e') (h : e' ∈ insert e E) : 0 ≤ 1 / (c e' * (1 - c e')) := by
      have := hc0 e' h; have := sub_pos.mpr (hc1 e' h); positivity
    refine add_le_add (mul_le_mul_of_nonneg_right (hmono e) (hpos e (mem_insert_self _ _))) ?_
    exact ih'.trans (Finset.sum_le_sum fun e' he' =>
      mul_le_mul_of_nonneg_right (hmono e') (hpos e' (mem_insert_of_mem he')))

/-- Relative entropy of Bernoulli products is additive. -/
theorem product_kl {p c : α → ℝ} (E : Finset α) (hp0 : ∀ e ∈ E, 0 < p e)
    (hp1 : ∀ e ∈ E, p e < 1) (hc0 : ∀ e ∈ E, 0 < c e) (hc1 : ∀ e ∈ E, c e < 1) :
    edgeExp E p (fun G => Real.log (edgeWeight E p G / edgeWeight E c G)) =
      ∑ e ∈ E, bernoulliKL (p e) (c e) := by
  induction E using Finset.induction_on with
  | empty => simp [edgeExp_empty, edgeWeight]
  | insert e E he ih =>
    have hp0' := fun e' (h : e' ∈ E) => hp0 e' (mem_insert_of_mem h)
    have hp1' := fun e' (h : e' ∈ E) => hp1 e' (mem_insert_of_mem h)
    have hc0' := fun e' (h : e' ∈ E) => hc0 e' (mem_insert_of_mem h)
    have hc1' := fun e' (h : e' ∈ E) => hc1 e' (mem_insert_of_mem h)
    have h0 := hp0 e (mem_insert_self _ _)
    have h1 := sub_pos.mpr (hp1 e (mem_insert_self _ _))
    have h2 := hc0 e (mem_insert_self _ _)
    have h3 := sub_pos.mpr (hc1 e (mem_insert_self _ _))
    rw [edgeExp_insert he, Finset.sum_insert he, ← ih hp0' hp1' hc0' hc1']
    have e1 : edgeExp E p (fun G => Real.log
        (edgeWeight (insert e E) p G / edgeWeight (insert e E) c G)) =
        Real.log ((1 - p e) / (1 - c e)) +
          edgeExp E p (fun G => Real.log (edgeWeight E p G / edgeWeight E c G)) := by
      rw [← edgeExp_const E p (Real.log ((1 - p e) / (1 - c e))), ← edgeExp_add]
      refine edgeExp_congr (fun _ _ => rfl) fun G hG => ?_
      rw [edgeWeight_insert_not he _ hG, edgeWeight_insert_not he _ hG,
        mul_div_mul_comm, Real.log_mul (by positivity)
          (div_pos (edgeWeight_pos hp0' hp1' hG) (edgeWeight_pos hc0' hc1' hG)).ne']
    have e2 : edgeExp E p (fun G => Real.log
        (edgeWeight (insert e E) p (insert e G) / edgeWeight (insert e E) c (insert e G))) =
        Real.log (p e / c e) +
          edgeExp E p (fun G => Real.log (edgeWeight E p G / edgeWeight E c G)) := by
      rw [← edgeExp_const E p (Real.log (p e / c e)), ← edgeExp_add]
      refine edgeExp_congr (fun _ _ => rfl) fun G hG => ?_
      rw [edgeWeight_insert_mem he _ hG, edgeWeight_insert_mem he _ hG,
        mul_div_mul_comm, Real.log_mul (by positivity)
          (div_pos (edgeWeight_pos hp0' hp1' hG) (edgeWeight_pos hc0' hc1' hG)).ne']
    rw [e1, e2]
    unfold bernoulliKL
    ring

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
