import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Geometry
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeThin

/-! The unconstrained maximization formula and perturbations of polymatroids. -/
namespace InfoTheory.PaperProofs.Dmbc
open Finset
variable {I : Type} [Fintype I] {B B' : I → ℝ} {c d e : ℝ} {A : Set (ℝ × (I → ℝ))}

theorem thinned_max [Nonempty I] (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c)
    (ha : IsCompact A) (hA : Convex ℝ A) (h0 : 0 ∈ A)
    (hg : ∀ a ∈ A, ∀ i, 0 ≤ a.2 i ∧ a.2 i ≤ a.1) :
    ∃ m, IsGreatest ((fun v ↦ (∑ i, (thin c v).2 i) - (thin c v).1) '' A) m ∧
      sumCap (region B c A) = (∑ i, B i) + c + m := by
  obtain ⟨a,_,_,hm,he⟩ := sumCap_region hB hc ha h0 (fun a h i => (hg a h i).1)
  rw [← thin_image hc hA h0 hg,Set.image_image] at hm
  exact ⟨_,hm,he⟩

theorem poly_perturb (hd : 0 ≤ d) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hb : ∀ i, 0 ≤ B' i) (heng : ∀ i, |B i - B' i| ≤ e) (hcd : |c-d| ≤ e)
    {R : I → ℝ} (hR : R ∈ poly B c) :
    ∃ S ∈ poly B' d, ∀ i, |R i - S i| ≤ 2*e := by
  classical
  obtain ⟨s,hs,ht,hr⟩ := (split hc hR.1).mp hR
  let t := fun i => max 0 (s i - e)
  have ht0 (i) : 0 ≤ t i := le_max_left _ _
  have hts (i) : t i ≤ s i := max_le (hs i) (sub_le_self _ he)
  have ht' : ∑ i, t i ≤ d := by
    by_cases h : ∃ i, e ≤ s i
    · obtain ⟨i,hi⟩ := h
      have hi' : s i - t i = e := by unfold t; rw [max_eq_right (sub_nonneg.mpr hi)]; ring
      have h' := single_le_sum (f := fun j => s j - t j)
        (fun j _ => sub_nonneg.mpr (hts j)) (mem_univ i)
      rw [sum_sub_distrib,hi'] at h'
      linarith [(abs_le.mp hcd).2]
    push Not at h
    have eq (i) : t i = 0 := max_eq_left (sub_nonpos.mpr (h i).le)
    simpa [eq] using hd
  refine ⟨fun i => min (R i) (B' i + t i),
    (split hd (fun i => le_min (hR.1 i) (add_nonneg (hb i) (ht0 i)))).mpr
      ⟨t,ht0,ht',fun _ => min_le_right _ _⟩, fun i => ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), sub_le_iff_le_add',
    ← sub_le_iff_le_add]
  apply le_min
  · linarith
  have he' : s i-e ≤ t i := le_max_right _ _
  linarith [hr i,(abs_le.mp (heng i)).2]

def rationalThin (c r : ℚ) := min r c / r

def cell (b : I → ℚ) (c r : ℚ) (g : I → ℚ) : (I → ℚ) × ℚ :=
  let C := max 0 c
  let R := max 0 r
  (fun i => max 0 (b i) + rationalThin C R * min (max 0 (g i)) R, C - min R C)

def ValidCell (v : (I → ℚ) × ℚ) := (∀ i, 0 ≤ v.1 i) ∧ 0 ≤ v.2

theorem cell_valid (b : I → ℚ) (c r : ℚ) (g : I → ℚ) : ValidCell (cell b c r g) := by
  constructor
  · intro i
    exact add_nonneg (le_max_left _ _) (mul_nonneg
      (div_nonneg (le_min (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
      (le_min (le_max_left _ _) (le_max_left _ _)))
  exact sub_nonneg.mpr (min_le_right _ _)

private lemma clip_error {x y : ℝ} (hy : 0 ≤ y) (hx : |x-y| ≤ e) :
    |max 0 x - y| ≤ e := by
  rw [abs_le] at hx ⊢
  rcases le_total 0 x with h|h
  · rwa [max_eq_right h]
  rw [max_eq_left h]
  constructor <;> linarith

private lemma min_error {x y z w : ℝ} (hx : |x-y| ≤ e) (hz : |z-w| ≤ e) :
    |min x z - min y w| ≤ e := by
  rw [abs_le] at hx hz ⊢
  simp only [min_def]; split_ifs <;> constructor <;> linarith

theorem cell_error [Nonempty I] {a : ℝ × (I → ℝ)}
    (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c) (hg : ∀ i, 0 ≤ a.2 i ∧ a.2 i ≤ a.1)
    (b : I → ℚ) (q r : ℚ) (g : I → ℚ)
    (h1 : ∀ i, |(b i : ℝ) - B i| ≤ e) (h2 : |(q : ℝ) - c| ≤ e)
    (h3 : |(r : ℝ) - a.1| ≤ e) (h4 : ∀ i, |(g i : ℝ) - a.2 i| ≤ e) :
    (∀ i, |((cell b q r g).1 i : ℝ) - (B + (thin c a).2) i| ≤ 4*e) ∧
    |((cell b q r g).2 : ℝ) - (c - (thin c a).1)| ≤ 4*e := by
  have hn := hg (Classical.arbitrary I)
  have hc' := clip_error hc h2
  have hr' := clip_error (hn.1.trans hn.2) h3
  have he := (abs_nonneg _).trans h2
  constructor
  · intro i
    have hb := clip_error (hB i) (h1 i)
    have hg' := min_error (clip_error (hg i).1 (h4 i)) hr'
    rw [min_eq_left (hg i).2] at hg'
    have hn' := le_min (le_max_left 0 (g i : ℝ)) (le_max_left 0 (r : ℝ))
    have hle := min_le_right (max 0 (g i:ℝ)) (max 0 (r:ℝ))
    have h₁ := retain_capacity_error (le_max_left 0 (q:ℝ)) hc hn' hle
    have h₂ := (thinning_lipschitz hc hn' hle (hg i).1 (hg i).2).2
    simp only [cell,rationalThin,thin,Pi.add_apply]
    push_cast
    unfold retain at h₁ h₂ ⊢
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  have hm := min_error hr' hc'
  simp only [cell,thin]
  push_cast
  rw [abs_le] at hm hc' ⊢
  constructor <;> linarith

run_cmd do
  for result in #[``thinned_max, ``poly_perturb, ``cell_valid, ``cell_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc

