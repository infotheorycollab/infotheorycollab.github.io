import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Region
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Capacity-independent error bounds for the thinning map. -/
namespace InfoTheory.PaperProofs.Dmbc

noncomputable def retain (c r : ℝ) : ℝ := min r c / r

variable {c r s g h : ℝ}

theorem retain_nonneg (hc : 0 ≤ c) (hr : 0 ≤ r) : 0 ≤ retain c r :=
  div_nonneg (le_min hr hc) hr

theorem retain_le_one (c r : ℝ) (hr : 0 ≤ r) : retain c r ≤ 1 := by
  rcases hr.eq_or_lt with e | e
  · simp [retain, ← e]
  exact (div_le_iff₀ e).2 (by simpa using min_le_left r c)

theorem retain_cost (hc : 0 ≤ c) (hr : 0 ≤ r) : retain c r * r = min r c := by
  rcases hr.eq_or_lt with e | e
  · simp [← e, min_eq_left hc]
  exact div_mul_cancel₀ _ e.ne'

theorem retain_fixed (hg : 0 ≤ g) (hgr : g ≤ r) (hrc : r ≤ c) :
    retain c r * g = g := by
  rcases (hg.trans hgr).eq_or_lt with e | e
  · have : g = 0 := by linarith
    simp [this]
  simp [retain, min_eq_left hrc, div_self e.ne']

private lemma ordered_error (hc : 0 ≤ c) (hg : 0 ≤ g) (hgr : g ≤ r) (hrs : r ≤ s) :
    |retain c r * g - retain c s * h| ≤ |g - h| + |r - s| := by
  have hr := hg.trans hgr
  have hs := hr.trans hrs
  have a := retain_nonneg hc hs
  have b := retain_le_one c s hs
  have e : (retain c r - retain c s) * r =
      min r c - min s c + retain c s * (s-r) := by
    linear_combination retain_cost hc hr - retain_cost hc hs
  have u := min_le_min_right c hrs
  have v : min s c - min r c ≤ s-r := by
    rcases le_total c r with H|H
    · rw [min_eq_right H]; linarith [min_le_right s c]
    rw [min_eq_left H]; linarith [min_le_left s c]
  have w : |retain c r - retain c s| * r ≤ s-r := by
    rw [← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr, e, abs_le]
    constructor
    · linarith [mul_nonneg a (sub_nonneg.mpr hrs)]
    linarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hrs)]
  rw [show retain c r * g - retain c s * h =
    retain c s * (g-h) + (retain c r - retain c s) * g by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg a]
    exact mul_le_of_le_one_left (abs_nonneg _) b
  rw [abs_mul, abs_of_nonneg hg, abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
  exact (mul_le_mul_of_nonneg_left hgr (abs_nonneg _)).trans w

/-- Lemma 3(ii). -/
theorem thinning_lipschitz (hc : 0 ≤ c) (hg : 0 ≤ g) (hgr : g ≤ r)
    (hh : 0 ≤ h) (hhs : h ≤ s) :
    |min r c - min s c| ≤ |r - s| ∧
    |retain c r * g - retain c s * h| ≤ |g - h| + |r - s| := by
  constructor
  · simp only [min_def]; split_ifs <;> grind [abs_eq_max_neg]
  rcases le_total r s with H|H
  · exact ordered_error hc hg hgr H
  rw [abs_sub_comm, abs_sub_comm g, abs_sub_comm r]
  exact ordered_error hc hh hhs H

theorem retain_capacity_error {d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hg : 0 ≤ g) (hgr : g ≤ r) :
    |retain c r * g - retain d r * g| ≤ |c-d| := by
  have hr := hg.trans hgr
  rw [← sub_mul, abs_mul, abs_of_nonneg hg]
  refine (mul_le_mul_of_nonneg_left hgr (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr, sub_mul,
    retain_cost hc hr, retain_cost hd hr, min_comm r c, min_comm r d]
  exact (thinning_lipschitz hr (le_refl 0) hc (le_refl 0) hd).1

variable {I : Type*} [Fintype I] [Nonempty I]
  {A : Set (ℝ × (I → ℝ))}

noncomputable def thin (c : ℝ) (a : ℝ × (I → ℝ)) :=
  (min a.1 c, fun i => retain c a.1 * a.2 i)

theorem thin_image (hc : 0 ≤ c) (hA : Convex ℝ A) (h0 : 0 ∈ A)
    (hg : ∀ a ∈ A, ∀ i, 0 ≤ a.2 i ∧ a.2 i ≤ a.1) :
    thin c '' A = {a ∈ A | a.1 ≤ c} := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    have h := hg b hb (Classical.arbitrary I)
    have hr := h.1.trans h.2
    have hv := hA hb h0 (retain_nonneg hc hr) (sub_nonneg.mpr (retain_le_one c b.1 hr))
      (by ring)
    rw [smul_zero, add_zero] at hv
    have e : thin c b = retain c b.1 • b := by
      exact Prod.ext (retain_cost hc hr).symm rfl
    exact ⟨e.symm ▸ hv, min_le_right _ _⟩
  rintro ⟨ha, he⟩
  exact ⟨a, ha, Prod.ext (min_eq_left he) (funext fun i =>
    retain_fixed (hg a ha i).1 (hg a ha i).2 he)⟩

theorem thinning_region (B : I → ℝ) (hc : 0 ≤ c) (hA : Convex ℝ A) (h0 : 0 ∈ A)
    (hg : ∀ a ∈ A, ∀ i, 0 ≤ a.2 i ∧ a.2 i ≤ a.1) :
    region B c A = {R | ∃ a ∈ A, R ∈ poly (B + (thin c a).2) (c - (thin c a).1)} := by
  ext R
  constructor
  · rintro ⟨a, ha, he, hR⟩
    obtain ⟨b,hb,rfl⟩ := (Set.ext_iff.mp (thin_image hc hA h0 hg) a).mpr ⟨ha,he⟩
    exact ⟨b,hb,hR⟩
  rintro ⟨a,ha,hR⟩
  have h := (Set.ext_iff.mp (thin_image hc hA h0 hg) _).mp ⟨a,ha,rfl⟩
  exact ⟨_,h.1,h.2,hR⟩

run_cmd do
  for result in #[``thinning_lipschitz, ``retain_capacity_error, ``retain_fixed, ``thinning_region] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc

