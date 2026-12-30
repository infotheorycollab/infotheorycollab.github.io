import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.HubBlock

/-! Block size of the hub block: `B ≥ 2^{m(v)} (1 - v 2^{-w})`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset

/-- The template hubs `{0, …, w-1}` as a subset of `Fin v`. -/
def templateHubs {v w : ℕ} (hwv : w ≤ v) : Finset (Fin v) :=
  (univ : Finset (Fin w)).map (Fin.castLEEmb hwv)

theorem mem_templateHubs {v w : ℕ} (hwv : w ≤ v) {x : Fin v} : x ∈ templateHubs hwv ↔ x.val < w := by
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    simp
  · intro hx
    exact mem_map.2 ⟨⟨x.val, hx⟩, mem_univ _, Fin.ext rfl⟩

theorem card_templateHubs {v w : ℕ} (hwv : w ≤ v) : (templateHubs hwv).card = w := by
  simp [templateHubs]

/-- The edges of `[v]` meeting the template hubs number exactly `m(v) = C(v,2) - C(v-w,2)`. -/
theorem card_templatePairs {v w : ℕ} (hwv : w ≤ v) :
    (edgesTouching (univ : Finset (Fin v)) (templateHubs hwv)).card = hubEdgeCount v w := by
  have hsub : edgesWithin ((univ : Finset (Fin v)) \ templateHubs hwv) ⊆ edgesWithin univ :=
    edgesWithin_mono sdiff_subset
  rw [edgesTouching, card_sdiff_of_subset hsub, card_edgesWithin, card_edgesWithin,
    card_sdiff_of_subset (subset_univ _), card_templateHubs, card_univ, Fintype.card_fin, hubEdgeCount]

theorem hubTemplate_eq {v w : ℕ} (hwv : w ≤ v) :
    hubTemplate v w = (edgesTouching (univ : Finset (Fin v)) (templateHubs hwv)).powerset.filter
      fun X => incidentVertices X = univ := by
  classical
  ext X
  simp only [hubTemplate, mem_filter, mem_univ, true_and, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, h2⟩
    obtain ⟨i, hi, hiw⟩ := h1 e he
    exact mem_edgesTouching.2 ⟨subset_univ _, i, hi, (mem_templateHubs hwv).2 hiw⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, h2⟩
    obtain ⟨-, i, hi, hiw⟩ := mem_edgesTouching.1 (h1 he)
    exact ⟨i, hi, (mem_templateHubs hwv).1 hiw⟩

/-- Each vertex lies on at least `w` template pairs. -/
theorem card_pairs_at_ge {v w : ℕ} (hwv : w + 1 ≤ v) (u : Fin v) :
    w ≤ ((edgesTouching (univ : Finset (Fin v)) (templateHubs (by omega : w ≤ v))).filter
      fun e => u ∈ e.1).card := by
  classical
  set H := templateHubs (by omega : w ≤ v)
  let D : Finset (Fin v) := if u ∈ H then univ.erase u else H
  have hD : w ≤ D.card := by
    by_cases hu : u ∈ H
    · have : D = univ.erase u := if_pos hu
      rw [this, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; omega
    · have : D = H := if_neg hu
      rw [this, card_templateHubs]
  have hne : ∀ x ∈ D, x ≠ u := by
    intro x hx
    by_cases hu : u ∈ H
    · have : D = univ.erase u := if_pos hu
      rw [this] at hx; exact (mem_erase.1 hx).1
    · have : D = H := if_neg hu
      rw [this] at hx; rintro rfl; exact hu hx
  have hinj : Function.Injective (fun x : Fin v => s(u, x)) := fun a b h => Sym2.congr_right.1 h
  have hsub : D.image (fun x => s(u, x)) ⊆
      ((edgesTouching (univ : Finset (Fin v)) H).filter fun e => u ∈ e.1).map
        (Function.Embedding.subtype _) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have hx' := hne x hx
    refine mem_map.2 ⟨⟨s(u, x), fun hd => hx' (Sym2.mk_isDiag_iff.1 hd).symm⟩,
      mem_filter.2 ⟨?_, Sym2.mem_mk_left u x⟩, rfl⟩
    refine mem_edgesTouching.2 ⟨subset_univ _, ?_⟩
    by_cases hu : u ∈ H
    · exact ⟨u, Sym2.mem_mk_left u x, hu⟩
    · have : D = H := if_neg hu
      rw [this] at hx
      exact ⟨x, Sym2.mem_mk_right u x, hx⟩
  calc w ≤ D.card := hD
    _ = (D.image fun x => s(u, x)).card := (card_image_of_injective _ hinj).symm
    _ ≤ _ := card_le_card hsub
    _ = _ := card_map _

/-- **Block size.** For `w + 1 ≤ v`, `B = |𝓗₀| ≥ 2^{m(v)} (1 - v/2^w)`. -/
theorem hubTemplate_card_ge {v w : ℕ} (hwv : w + 1 ≤ v) :
    (2:ℝ) ^ hubEdgeCount v w * (1 - v / 2 ^ w) ≤ (hubTemplate v w).card := by
  classical
  have hw : w ≤ v := by omega
  set P := edgesTouching (univ : Finset (Fin v)) (templateHubs hw)
  have hP : P.card = hubEdgeCount v w := card_templatePairs hw
  have hQ : ∀ u : Fin v, w ≤ (P.filter fun e => u ∈ e.1).card := fun u => card_pairs_at_ge hwv u
  have hcomp : ∀ u : Fin v, (P.filter fun e => u ∉ e.1).card ≤ P.card - w := by
    intro u
    have h := card_filter_add_card_filter_not (s := P) (fun e : Edge v => u ∈ e.1)
    have := hQ u
    omega
  have hPw : w ≤ P.card := (hQ ⟨0, by omega⟩).trans (card_filter_le _ _)
  have hbad : P.powerset.filter (fun X => ¬ incidentVertices X = univ) ⊆
      (univ : Finset (Fin v)).biUnion fun u => (P.filter fun e => u ∉ e.1).powerset := by
    intro X hX
    obtain ⟨hXP, hXU⟩ := mem_filter.1 hX
    obtain ⟨u, hu⟩ : ∃ u, u ∉ incidentVertices X := by
      by_contra h; push_neg at h; exact hXU (eq_univ_of_forall h)
    refine mem_biUnion.2 ⟨u, mem_univ _, mem_powerset.2 fun e he => mem_filter.2
      ⟨mem_powerset.1 hXP he, fun hue => hu (mem_incidentVertices.2 ⟨e, he, hue⟩)⟩⟩
  have hsplit := card_filter_add_card_filter_not (s := P.powerset)
    (fun X => incidentVertices X = univ)
  rw [card_powerset] at hsplit
  have hbadc : (P.powerset.filter fun X => ¬ incidentVertices X = univ).card ≤ v * 2 ^ (P.card - w) := by
    refine (card_le_card hbad).trans ((card_biUnion_le).trans ?_)
    calc ∑ u : Fin v, ((P.filter fun e => u ∉ e.1).powerset).card
        ≤ ∑ _u : Fin v, 2 ^ (P.card - w) := sum_le_sum fun u _ => by
          rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) (hcomp u)
      _ = v * 2 ^ (P.card - w) := by simp
  rw [hubTemplate_eq hw]
  have hnat : 2 ^ P.card ≤ (P.powerset.filter fun X => incidentVertices X = univ).card +
      v * 2 ^ (P.card - w) := by omega
  have hreal : (2:ℝ) ^ P.card ≤ (P.powerset.filter fun X => incidentVertices X = univ).card +
      v * 2 ^ (P.card - w) := by exact_mod_cast hnat
  have hpow : (2:ℝ) ^ (P.card - w) = 2 ^ P.card / 2 ^ w := by
    rw [pow_sub₀ _ (by norm_num) hPw, div_eq_mul_inv]
  rw [← hP]
  rw [hpow] at hreal
  have : (2:ℝ) ^ P.card * (1 - v / 2 ^ w) = 2 ^ P.card - v * (2 ^ P.card / 2 ^ w) := by ring
  linarith

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
