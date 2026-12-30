import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Consequences

/-! The cited threshold and constant-margin statements hold for channels with one input
letter. -/

open Filter Topology

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

variable {Y : Type*} [Fintype Y] (W : DMC Unit Y) (q : Unit → Y → ℝ)

theorem unit_gap (hq : ∀ x y, 0 < q x y) : VanishingGap W q :=
  gap_of_domination W hq ⟨fun _ => 0, fun x z y _ => by simp [scoreDiff]⟩

theorem unit_multiLetterLM : multiLetterLM W q = 0 :=
  le_antisymm (multiLetterLM_le fun k _ => (unit_kLetterLM W q k).le) (multiLetterLM_nonneg W q)

/-- One message makes rate zero achievable when some decoder in the class never fails on it. -/
theorem unit_zero_achievableBy
    (F : ∀ {n M : ℕ}, (Fin M → Fin n → Unit) → (Fin M → (Fin n → Y) → Prop) → Prop)
    (h : ∀ n : ℕ, ∃ E : Fin 1 → (Fin n → Y) → Prop, F (fun _ _ => ()) E ∧ ∀ y, ¬ E 0 y) :
    AchievableBy W F 0 := by
  intro γ hγ ε hε
  refine ⟨0, fun n _ => ?_⟩
  obtain ⟨E, hE, hno⟩ := h n
  refine ⟨1, _, E, hE, one_pos, by simpa using hγ.le, ?_⟩
  refine (averageFailure_le_of_forall one_pos W _ E fun m => ?_).trans hε.le
  exact (unit_failureProb W E hno _ m).le

theorem unit_threshold (hq : ∀ x y, 0 < q x y) (k : ℕ) :
    kLetterLM W q k ≤ thresholdCapacity W q := by
  rw [unit_kLetterLM]
  refine le_csSup ⟨0, fun R hR => ?_⟩ (unit_zero_achievableBy W _ fun n =>
    ⟨_, ⟨0, rfl⟩, fun y hy => hy ⟨(wordMetric_pos hq _ y).le, fun j hj =>
      (hj (Subsingleton.elim _ _)).elim⟩⟩)
  rw [← unit_multiLetterLM W q]
  refine achievable_le_of_gap (unit_gap W q hq) (achievable_of_achievableBy W q _ ?_ hR)
  rintro n M c E ⟨T, rfl⟩ m y
  exact threshold_fails q T c m y

theorem unit_marginCapacity (hq : ∀ x y, 0 < q x y) {d : ℝ} (hd : 0 < d) :
    marginCapacity W q d = 0 := by
  have hle (R : ℝ) (hR : AchievableBy W (fun c E => E = MarginFailure q d c) R) : R ≤ 0 := by
    rw [← unit_multiLetterLM W q]
    refine achievable_le_of_gap (unit_gap W q hq) (achievable_of_achievableBy W q _ ?_ hR)
    rintro n M c E rfl m y
    exact margin_fails hq hd c m y
  have h0 : AchievableBy W (fun c E => E = MarginFailure q d c) 0 :=
    unit_zero_achievableBy W _ fun n => ⟨_, rfl, fun y hy => hy fun j hj =>
      (hj (Subsingleton.elim _ _)).elim⟩
  exact le_antisymm (csSup_le ⟨0, h0⟩ hle) (le_csSup ⟨0, hle⟩ h0)

theorem unit_constantMargin (hq : ∀ x y, 0 < q x y) :
    constantMarginCapacity W q = limsup (kLetterLM W q) atTop := by
  have h1 : kLetterLM W q = fun _ => 0 := funext fun k => unit_kLetterLM W q k
  have h2 : {C | ∃ d > 0, C = marginCapacity W q d} = {0} := by
    ext C
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact unit_marginCapacity W q hq hd
    · rintro rfl
      exact ⟨1, one_pos, (unit_marginCapacity W q hq one_pos).symm⟩
  rw [h1, limsup_const]
  unfold constantMarginCapacity
  rw [h2, csSup_singleton]

end InfoTheory.PaperProofs.MismatchMultiletterLM
