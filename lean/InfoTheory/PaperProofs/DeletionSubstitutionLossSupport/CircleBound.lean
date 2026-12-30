import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Circular

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory MeasureTheory
variable {n L : ℕ} {q h : ℝ} (hq : q ∈ Interior)

include hq in
theorem circle_transfer (x u : Word n) (h t : ℝ) :
    circular q x h (t+max 0 (-h)) ≤
      border (n*q) h t + discord q x u t + discord q x u (t+|h|) +
        lagCost x u ⌊|h|⌋₊ t + lagCost x u (⌊|h|⌋₊+1) t := by
  rcases circ_or_edge q x h t with he | ⟨h1,h2,he⟩
  · linarith [discord_nonneg q x u t,discord_nonneg q x u (t+|h|),
      lagCost_nonneg x u ⌊|h|⌋₊ t,lagCost_nonneg x u (⌊|h|⌋₊+1) t]
  have ht : t ∈ Set.Ico 0 (n:ℝ) := ⟨h1.1,h1.2.trans_le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hq.2.le)⟩
  have hb : 0 ≤ border (n*q) h t := by
    unfold border Set.indicator
    split_ifs <;> norm_num
  rw [he,discord,Set.indicator_of_mem h1,Set.indicator_of_mem h2]
  linarith [fractional x u ht (abs_nonneg h),
    gap_triangle (input q x t) (input q x (t+|h|)) (sample x u t),
    gap_triangle (input q x (t+|h|)) (sample x u t) (sample x u (t+|h|))]

theorem translated {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) :
    Integrable (fun t => f (t+a)) :=
  (measurePreserving_add_right volume a).integrable_comp_of_integrable hf

include hq in
theorem circle_bound (x u : Word n) (hh : |h| < L) :
    (∫ t, circular q x h t) ≤
      2 * (∫ t, discord q x u t) + 2 * (variation L (extract u x):ℝ) + 4*L := by
  have hj := (Nat.floor_lt (abs_nonneg h)).mpr hh
  obtain ⟨ha,h1⟩ := lagCost_integral x u hj.le
  obtain ⟨hb,h2⟩ := lagCost_integral x u (Nat.succ_le_of_lt hj)
  obtain ⟨hc,h3⟩ := border_integral (n*q) h
  have hd := discord_integrable q x u
  have he := translated hd |h|
  have hh' := integral_mono (translated (circular_integrable q x h) (max 0 (-h)))
    ((((hc.add hd).add he).add ha).add hb) (circle_transfer hq x u h)
  rw [integral_add' (((hc.add hd).add he).add ha) hb,
    integral_add' ((hc.add hd).add he) ha,integral_add' (hc.add hd) he,
    integral_add' hc hd, integral_add_right_eq_self,integral_add_right_eq_self] at hh'
  linarith

/-- Unnormalized supremum of circular mismatch length. -/
noncomputable def modulus (q : ℝ) (x : Word n) (b : ℝ) :=
  ⨆ h : Set.Icc (-b) b, ∫ t, circular q x h t

include hq in
theorem modulus_bound (x u : Word n) {b : ℝ} (hb : 0 ≤ b) (hl : b < L) :
    modulus q x b ≤ 2 * (∫ t, discord q x u t) + 2 * (variation L (extract u x):ℝ) + 4*L := by
  haveI : Nonempty (Set.Icc (-b) b) := ⟨⟨0,by constructor <;> linarith⟩⟩
  exact ciSup_le fun h => circle_bound hq x u ((abs_le.mpr h.property).trans_lt hl)

run_cmd do
  for result in #[``circle_transfer, ``translated, ``circle_bound, ``modulus_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
