import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.CitedInputs
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Kinks

/-!
# The feedback capacity is not definable in any o-minimal structure
-/

open FirstOrder Set

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-- The graph of the feedback capacity along the family. -/
def capGraph : Set (Fin 2 → ℝ) := {v | v 0 ∈ Set.Ioo (0 : ℝ) 2 ∧ v 1 = capCurve (v 0)}

/-- The kink set `{2^{-k} : k ≥ 0}`. -/
def kinkSet : Set ℝ := {t | ∃ k : ℕ, t = (1 / 2) ^ k}

theorem kinkSet_sub {t : ℝ} (h : t ∈ kinkSet) : t ∈ Set.Ioo (0 : ℝ) 2 := by
  obtain ⟨k, rfl⟩ := h
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by positivity, by linarith⟩

theorem kinkSet_countable : kinkSet.Countable := by
  have : kinkSet = Set.range fun k : ℕ => (1 / 2 : ℝ) ^ k := by
    ext t; constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, hk.symm⟩
  rw [this]; exact Set.countable_range _

theorem kinkSet_infinite : kinkSet.Infinite := by
  have : kinkSet = Set.range fun k : ℕ => (1 / 2 : ℝ) ^ k := by
    ext t; constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, hk.symm⟩
  rw [this]
  exact Set.infinite_range_of_injective
    (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).injective

section Def

variable {L : Language} [L.Structure ℝ] (hL : ExpandsGroup L) {α : Type} [Finite α]
include hL

theorem def_add (i j k : α) : (univ : Set ℝ).Definable L {v : α → ℝ | v i + v j = v k} :=
  hL.add.preimage_comp ![i, j, k]

theorem def_lt (i j : α) : (univ : Set ℝ).Definable L {v : α → ℝ | v i < v j} :=
  hL.lt.preimage_comp ![i, j]

/-- Pairs `(t, δ)` for which a nonzero symmetric second difference with step below `δ` exists. -/
def badPair : Set (Fin 2 → ℝ) := {v | ∃ h, 0 < h ∧ h < v 1 ∧ 0 < v 0 - h ∧ v 0 + h < 2 ∧
  v 0 ∈ Set.Ioo (0 : ℝ) 2 ∧ capCurve (v 0 + h) + capCurve (v 0 - h) ≠ 2 * capCurve (v 0)}

omit hL in
theorem badPair_eq : badPair = {v : Fin 2 → ℝ | ∃ u : Fin 8 → ℝ, Sum.elim v u ∈
    ({w : Fin 2 ⊕ Fin 8 → ℝ | w (.inr 7) + w (.inr 7) = w (.inr 7)} ∩
     {w | w (.inr 7) < w (.inr 0)} ∩ {w | w (.inr 0) < w (.inl 1)} ∩
     {w | w (.inl 0) + w (.inr 0) = w (.inr 1)} ∩ {w | w (.inr 2) + w (.inr 0) = w (.inl 0)} ∩
     (fun w => w ∘ ![.inr 1, .inr 3]) ⁻¹' capGraph ∩
     (fun w => w ∘ ![.inr 2, .inr 4]) ⁻¹' capGraph ∩
     (fun w => w ∘ ![.inl 0, .inr 5]) ⁻¹' capGraph ∩
     {w | w (.inr 3) + w (.inr 4) = w (.inr 6)} ∩ {w | w (.inr 5) + w (.inr 5) = w (.inr 6)}ᶜ)} := by
  ext v
  constructor
  · rintro ⟨h, h0, h1, h2, h3, h4, h5⟩
    refine ⟨![h, v 0 + h, v 0 - h, capCurve (v 0 + h), capCurve (v 0 - h), capCurve (v 0),
      capCurve (v 0 + h) + capCurve (v 0 - h), 0], ?_⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact add_zero (0 : ℝ)
    · exact h0
    · exact h1
    · rfl
    · exact sub_add_cancel (v 0) h
    · exact ⟨⟨by change 0 < v 0 + h; linarith [h4.1], h3⟩, rfl⟩
    · exact ⟨⟨h2, by change v 0 - h < 2; linarith [h4.2]⟩, rfl⟩
    · exact ⟨h4, rfl⟩
    · rfl
    · intro he
      have he' : capCurve (v 0) + capCurve (v 0) = capCurve (v 0 + h) + capCurve (v 0 - h) := he
      apply h5; linarith
  · rintro ⟨u, ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩⟩
    have d1 : u 7 + u 7 = u 7 := c1
    have d2 : u 7 < u 0 := c2
    have d3 : u 0 < v 1 := c3
    have d4 : v 0 + u 0 = u 1 := c4
    have d5 : u 2 + u 0 = v 0 := c5
    have d6 : u 1 ∈ Set.Ioo (0 : ℝ) 2 ∧ u 3 = capCurve (u 1) := c6
    have d7 : u 2 ∈ Set.Ioo (0 : ℝ) 2 ∧ u 4 = capCurve (u 2) := c7
    have d8 : v 0 ∈ Set.Ioo (0 : ℝ) 2 ∧ u 5 = capCurve (v 0) := c8
    have d9 : u 3 + u 4 = u 6 := c9
    have d10 : ¬ (u 5 + u 5 = u 6) := c10
    have e2 : v 0 - u 0 = u 2 := by linarith
    refine ⟨u 0, by linarith, d3, by rw [e2]; exact d7.1.1, by rw [d4]; exact d6.1.2, d8.1, ?_⟩
    rw [d4, e2, ← d6.2, ← d7.2, ← d8.2]
    intro he; apply d10; linarith

theorem def_badPair (hG : (univ : Set ℝ).Definable L capGraph) :
    (univ : Set ℝ).Definable L badPair := by
  rw [badPair_eq]
  apply Set.Definable.exists_of_finite
  exact ((((((((def_add hL _ _ _).inter (def_lt hL _ _)).inter (def_lt hL _ _)).inter
    (def_add hL _ _ _)).inter (def_add hL _ _ _)).inter (hG.preimage_comp _)).inter
    (hG.preimage_comp _)).inter (hG.preimage_comp _)).inter (def_add hL _ _ _) |>.inter
    (def_add hL _ _ _).compl

omit hL in
theorem kinkSet_eq : {x : Fin 1 → ℝ | x 0 ∈ kinkSet} =
    {v : Fin 1 → ℝ | ∃ u : Fin 1 → ℝ, Sum.elim v u ∈
      (fun w : Fin 1 ⊕ Fin 1 → ℝ => w ∘ ![.inl 0, .inr 0]) ⁻¹' capGraph} \
    {v : Fin 1 → ℝ | ∃ u : Fin 2 → ℝ, Sum.elim v u ∈
      ({w : Fin 1 ⊕ Fin 2 → ℝ | w (.inr 1) + w (.inr 1) = w (.inr 1)} ∩ {w | w (.inr 1) < w (.inr 0)} ∩
        ((fun w => w ∘ ![.inl 0, .inr 0]) ⁻¹' badPair)ᶜ)} := by
  ext v
  have hcap : ∀ {h : ℝ}, v 0 ∈ Set.Ioo (0 : ℝ) 2 → 0 < h → 0 < v 0 - h → v 0 + h < 2 →
      (capCurve (v 0 + h) + capCurve (v 0 - h) ≠ 2 * capCurve (v 0) ↔
        fE (v 0 + h) + fE (v 0 - h) ≠ 2 * fE (v 0)) := by
    intro h hv h0 h1 h2
    rw [capCurve_eq hv, capCurve_eq (t := v 0 + h) ⟨by linarith [hv.1], h2⟩,
      capCurve_eq (t := v 0 - h) ⟨h1, by linarith [hv.2]⟩]
    constructor <;> intro H H' <;> apply H <;> linarith
  constructor
  · intro hv
    have hv' : v 0 ∈ kinkSet := hv
    have h2 := kinkSet_sub hv'
    refine ⟨⟨fun _ => capCurve (v 0), h2, rfl⟩, ?_⟩
    rintro ⟨u, ⟨c1, c2⟩, c3⟩
    have d1 : u 1 + u 1 = u 1 := c1
    have d2 : u 1 < u 0 := c2
    obtain ⟨h, h3, h4, h5, h6, h7⟩ := (kink_iff h2).2 hv' (u 0) (by linarith)
    exact c3 ⟨h, h3, h4, h5, h6, h2, (hcap h2 h3 h5 h6).2 h7⟩
  · rintro ⟨⟨u, hu⟩, hn⟩
    have h2 : v 0 ∈ Set.Ioo (0 : ℝ) 2 := hu.1
    refine (kink_iff h2).1 fun δ hδ => ?_
    by_contra hcon
    apply hn
    refine ⟨![δ, 0], ⟨add_zero (0 : ℝ), hδ⟩, ?_⟩
    rintro ⟨h, h3, h4, h5, h6, -, h7⟩
    exact hcon ⟨h, h3, h4, h5, h6, (hcap h2 h3 h5 h6).1 h7⟩

theorem def_kinkSet (hG : (univ : Set ℝ).Definable L capGraph) :
    (univ : Set ℝ).Definable₁ L kinkSet := by
  unfold Set.Definable₁
  rw [kinkSet_eq]
  exact (hG.preimage_comp _).exists_of_finite.sdiff
    (((def_add hL _ _ _).inter (def_lt hL _ _)).inter
      ((def_badPair hL hG).preimage_comp _).compl).exists_of_finite

/-- **O-minimal undefinability.** The feedback capacity of the family is not definable, even with
real parameters, in any o-minimal structure on `ℝ` that defines addition and order. -/
theorem capFb_not_definable (hO : OMinimal L) : ¬ (univ : Set ℝ).Definable L capGraph := fun hG =>
  kinkSet_infinite ((hO _ (def_kinkSet hL hG)).finite_of_countable kinkSet_countable)

end Def

/-- In particular it is not definable in the real exponential field (given Wilkie's theorem). -/
theorem capFb_not_definable_exp (hW : WilkieTheorem) :
    ¬ (univ : Set ℝ).Definable Lexp capGraph := capFb_not_definable realExp_expands hW

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
