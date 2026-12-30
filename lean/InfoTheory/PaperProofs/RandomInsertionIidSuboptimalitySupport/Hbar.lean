import Mathlib

/-! # The function `h̄(t) = h(min{t, 1/2})` (nats) and elementary inequalities. -/

noncomputable section
open Real Set

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

/-- `h̄(t) = h(min{t, 1/2})`, binary entropy in nats. -/
def hbar (t : ℝ) : ℝ := Real.binEntropy (min t (1 / 2))

theorem image_min_half : (fun t : ℝ => min t (1 / 2)) '' Ici 0 = Icc 0 (1 / 2) := by
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨le_min (mem_Ici.1 ht) (by norm_num), min_le_right _ _⟩
  · rintro ⟨h0, h1⟩; exact ⟨y, mem_Ici.2 h0, min_eq_left h1⟩

/-- Appendix item 1: `h̄` is concave on `[0, ∞)`. -/
theorem hbar_concave : ConcaveOn ℝ (Ici 0) hbar := by
  have hf : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => min t (1 / 2)) :=
    (concaveOn_id (convex_Ici 0)).inf (concaveOn_const (1 / 2 : ℝ) (convex_Ici 0))
  have hg : ConcaveOn ℝ ((fun t : ℝ => min t (1 / 2)) '' Ici 0) Real.binEntropy := by
    rw [image_min_half]
    exact Real.strictConcave_binEntropy.concaveOn.subset
      (Icc_subset_Icc le_rfl (by norm_num)) (convex_Icc _ _)
  have hm : MonotoneOn Real.binEntropy ((fun t : ℝ => min t (1 / 2)) '' Ici 0) := by
    rw [image_min_half, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
    exact Real.binEntropy_strictMonoOn.monotoneOn
  exact hg.comp hf hm

/-- Appendix item 1: `h̄` is nondecreasing on `[0, ∞)`. -/
theorem hbar_mono : MonotoneOn hbar (Ici 0) := by
  intro s hs t ht hst
  unfold hbar
  have : MonotoneOn Real.binEntropy (Icc 0 (1 / 2)) := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]; exact Real.binEntropy_strictMonoOn.monotoneOn
  exact this ⟨le_min (mem_Ici.1 hs) (by norm_num), min_le_right _ _⟩
    ⟨le_min (mem_Ici.1 ht) (by norm_num), min_le_right _ _⟩ (min_le_min_right _ hst)

theorem hbar_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hbar t :=
  Real.binEntropy_nonneg (le_min ht (by norm_num)) ((min_le_right _ _).trans (by norm_num))

theorem binEntropy_le_hbar {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.binEntropy t ≤ hbar t := by
  unfold hbar
  rcases le_total t (1 / 2) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    exact Real.binEntropy_le_log_two

/-- Subadditivity of the binary entropy on `[0, 1]`. -/
theorem binEntropy_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    Real.binEntropy (s + t) ≤ Real.binEntropy s + Real.binEntropy t := by
  rcases (add_nonneg hs ht).lt_or_eq with hpos | hz
  · have hc := Real.strictConcave_binEntropy.concaveOn
    have hm : s + t ∈ Icc (0 : ℝ) 1 := ⟨hpos.le, hst⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 := hc.2 hm h0 (div_nonneg hs hpos.le) (div_nonneg ht hpos.le)
      (by field_simp)
    have h2 := hc.2 hm h0 (div_nonneg ht hpos.le) (div_nonneg hs hpos.le)
      (by field_simp; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.binEntropy_zero] at h1 h2
    rw [div_mul_cancel₀ _ hpos.ne'] at h1
    rw [div_mul_cancel₀ _ hpos.ne'] at h2
    have : s / (s + t) * Real.binEntropy (s + t) + t / (s + t) * Real.binEntropy (s + t) =
        Real.binEntropy (s + t) := by field_simp
    linarith
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    simp [hs0, ht0]

/-- Appendix item 2: `|h(x) - h(y)| ≤ h̄(|x - y|)`, one direction. -/
theorem binEntropy_sub_le_hbar {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.binEntropy a - Real.binEntropy b ≤ hbar |a - b| := by
  have key : Real.binEntropy a - Real.binEntropy b ≤ Real.binEntropy |a - b| := by
    rcases le_total b a with h | h
    · -- a = b + (a - b)
      have := binEntropy_add_le hb0 (sub_nonneg.2 h) (by linarith)
      rw [add_sub_cancel] at this
      rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith
    · -- use the symmetry h(x) = h(1 - x)
      have := binEntropy_add_le (s := 1 - b) (t := b - a) (by linarith) (sub_nonneg.2 h)
        (by linarith)
      rw [show 1 - b + (b - a) = 1 - a by ring, Real.binEntropy_one_sub,
        Real.binEntropy_one_sub] at this
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; linarith
  exact key.trans (binEntropy_le_hbar (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith))

/-- Appendix item 7: `h(u) ≤ u (1 - log u)` (nats) for `u ∈ (0, 1]`. -/
theorem binEntropy_le_entBound {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) :
    Real.binEntropy u ≤ u * (1 - Real.log u) := by
  rw [show Real.binEntropy u = -u * Real.log u - (1 - u) * Real.log (1 - u) by
    simp [Real.binEntropy, Real.log_inv]; ring]
  have : -(1 - u) * Real.log (1 - u) ≤ u := by
    rcases (sub_nonneg.2 h1).lt_or_eq with hp | hz
    · have := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
      rw [Real.log_inv] at this
      have e : (1 - u) * (1 - u)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
      nlinarith
    · rw [← hz]; simp [h0.le]
  nlinarith

theorem hbar_le_entBound {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1 / 2) :
    hbar u ≤ u * (1 - Real.log u) := by
  unfold hbar; rw [min_eq_left h1]; exact binEntropy_le_entBound h0 (by linarith)

theorem hbar_le_log_two (t : ℝ) : hbar t ≤ Real.log 2 := Real.binEntropy_le_log_two

/-- Jensen's inequality for `h̄` with nonnegative, unnormalized weights. -/
theorem hbar_jensen {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, 0 ≤ v i) :
    ∑ i ∈ s, w i * hbar (v i) ≤ (∑ i ∈ s, w i) * hbar ((∑ i ∈ s, w i * v i) / ∑ i ∈ s, w i) := by
  rcases (Finset.sum_nonneg fun i (_ : i ∈ s) => hw i).lt_or_eq with hW | hW
  · have := hbar_concave.le_map_sum (t := s) (w := fun i => w i / ∑ i ∈ s, w i) (p := v)
      (fun i _ => div_nonneg (hw i) hW.le) (by rw [← Finset.sum_div, div_self hW.ne'])
      (fun i _ => Set.mem_Ici.2 (hv i))
    simp only [smul_eq_mul] at this
    have e1 : ∑ i ∈ s, (w i / ∑ j ∈ s, w j) * hbar (v i) =
        (∑ i ∈ s, w i * hbar (v i)) / ∑ j ∈ s, w j := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp
    have e2 : ∑ i ∈ s, (w i / ∑ j ∈ s, w j) * v i = (∑ i ∈ s, w i * v i) / ∑ j ∈ s, w j := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp
    rw [e1, e2, div_le_iff₀ hW] at this
    linarith
  · have : ∀ i ∈ s, w i = 0 := fun i hi =>
      le_antisymm ((Finset.single_le_sum (fun j _ => hw j) hi).trans hW.symm.le) (hw i)
    rw [Finset.sum_eq_zero fun i hi => by rw [this i hi, zero_mul], ← hW, zero_mul]

/-- Jensen plus monotonicity. -/
theorem hbar_jensen_le {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, 0 ≤ v i) {B : ℝ} (hB : ∑ i ∈ s, w i * v i ≤ B * ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * hbar (v i) ≤ (∑ i ∈ s, w i) * hbar B := by
  refine (hbar_jensen s w v hw hv).trans ?_
  rcases (Finset.sum_nonneg fun i (_ : i ∈ s) => hw i).lt_or_eq with hW | hW
  · refine mul_le_mul_of_nonneg_left ?_ hW.le
    have h0 : 0 ≤ (∑ i ∈ s, w i * v i) / ∑ i ∈ s, w i :=
      div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hv i)) hW.le
    exact hbar_mono (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans (by rwa [div_le_iff₀ hW])))
      (by rwa [div_le_iff₀ hW])
  · rw [← hW, zero_mul, zero_mul]

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
