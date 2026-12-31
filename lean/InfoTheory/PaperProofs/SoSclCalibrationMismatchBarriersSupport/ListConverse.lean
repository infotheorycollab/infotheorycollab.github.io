module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.FixedRate

/-! One-shot list bounds. Use a common dominating measure on the observation
space. Message weights in the converse include the prior. Densities in the
pairwise bound are conditional, without the prior. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.ListBound
open MeasureTheory Filter Real
open scoped Classical

variable {Ω C : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype C]

/-- The list meta-converse with a likelihood-ratio threshold. The threshold
is applied to the joint density. A uniform prior therefore contributes the
number of messages to the corresponding conditional-density threshold. -/
theorem converse (w : C → Ω → ℝ) (q : Ω → ℝ) (t : ℝ) (L : ℕ) (list : Ω → Finset C)
    (iw : ∀ c, Integrable (w c) μ) (hw : ∀ c y, 0 ≤ w c y)
    (iq : Integrable q μ) (hq : ∀ y, 0 ≤ q y) (norm : (∫ y, q y ∂μ) = 1)
    (ht : 0 ≤ t) (size : ∀ y, (list y).card ≤ L)
    (hm : ∀ c, MeasurableSet {y | c ∉ list y}) :
    (∫ y, ∑ c, ({y | w c y ≤ t*q y} : Set Ω).indicator (w c) y ∂μ) - t*L ≤
      ∫ y, ∑ c, ({y | c ∉ list y} : Set Ω).indicator (w c) y ∂μ := by
  let err (c : C) := ({y | c ∉ list y} : Set Ω).indicator (w c)
  let z (c : C) := ({y | w c y ≤ t*q y} : Set Ω).indicator (w c)
  have ie : Integrable (fun y => ∑ c, err c y) μ :=
    integrable_finsetSum _ (f := err) fun c _ => (iw c).indicator (hm c)
  have iz : Integrable (fun y => ∑ c, z c y) μ :=
    integrable_finsetSum _ (f := z) fun c _ => (iw c).indicator₀
      (nullMeasurableSet_le (iw c).aemeasurable (iq.const_mul t).aemeasurable)
  have bound (y : Ω) : (∑ c, z c y) ≤ ∑ c, err c y + t*L*q y := by
    calc
      _ ≤ ∑ c, (err c y + if c ∈ list y then t*q y else 0) := by
        apply Finset.sum_le_sum
        intro c _
        unfold err z
        simp only [Set.indicator, Set.mem_ofPred_eq]
        split_ifs <;> linarith [hw c y, mul_nonneg ht (hq y)]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact add_le_add_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size y))
          (mul_nonneg ht (hq y))).trans (by ring_nf; exact le_rfl)) _
  have h := integral_mono iz (ie.add (iq.const_mul (t*L))) bound
  simp only [Pi.add_apply] at h
  rw [integral_add ie (iq.const_mul _), integral_const_mul, norm, mul_one] at h
  exact sub_le_iff_le_add.mpr h

def overlap (ρ x y : ℝ) := x^(1-ρ) * y^ρ

theorem overlap_lower {x y ρ : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hr : 0 ≤ ρ) :
    x ≤ overlap ρ x y := by
  unfold overlap
  rcases hx.eq_or_lt with e | e
  · rw [← e] at hxy ⊢
    positivity
  calc
    x = x^(1-ρ) * x^ρ := by rw [← Real.rpow_add e, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hr) (by positivity)

/-- A prefix excluded by an exact top-L decision has at least L
competitors of no smaller weight, including ties. This gives 1/L for
every Rényi order, hence also the stated 1/L^ρ. -/
theorem competitors (w : C → ℝ) (c : C) (S : Finset C) (ρ : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (hc : c ∉ S)
    (hs : S.Nonempty) (beats : ∀ v ∈ S, w c ≤ w v) :
    (S.card : ℝ)^ρ * w c ≤ ∑ v ∈ Finset.univ.erase c, overlap ρ (w c) (w v) := by
  have h : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hs
  calc
    _ ≤ (S.card : ℝ) * w c := mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le h hu) (hw c)
    _ = ∑ _ ∈ S, w c := by simp
    _ ≤ ∑ v ∈ S, overlap ρ (w c) (w v) :=
      Finset.sum_le_sum fun v hv => overlap_lower (hw c) (beats v hv) hr
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv
        exact Finset.mem_erase.mpr ⟨fun e => hc (e ▸ hv), Finset.mem_univ v⟩
      intro v _ _
      exact mul_nonneg (Real.rpow_nonneg (hw c) _) (Real.rpow_nonneg (hw v) _)

theorem overlap_integrable (w v : Ω → ℝ) (ρ : ℝ) (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (iw : Integrable w μ) (iv : Integrable v μ) (hw : ∀ y, 0 ≤ w y) (hv : ∀ y, 0 ≤ v y) :
    Integrable (fun y => overlap ρ (w y) (v y)) μ := by
  apply (iw.add iv).mono'
  · exact ((iw.aemeasurable.pow_const _).mul (iv.aemeasurable.pow_const _)).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  have hd := add_nonneg (hw y) (hv y)
  unfold overlap
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (hw y) (1-ρ)) (Real.rpow_nonneg (hv y) ρ))]
  simp only [Pi.add_apply]
  calc
    _ ≤ (w y+v y)^(1-ρ) * (w y+v y)^ρ :=
      mul_le_mul (Real.rpow_le_rpow (hw y) (le_add_of_nonneg_right (hv y)) (sub_nonneg.mpr hu))
        (Real.rpow_le_rpow (hv y) (le_add_of_nonneg_left (hw y)) hr)
        (Real.rpow_nonneg (hv y) _) (Real.rpow_nonneg hd _)
    _ = _ := by rw [← Real.rpow_add_of_nonneg hd (sub_nonneg.mpr hu) hr, sub_add_cancel, Real.rpow_one]

/-- Output symmetry changes the transmitted prefix to zero. The decoder's
tie-breaking need not commute with the output action. Only the competitors,
not the pruning event, are translated. -/
theorem renyi (w : C → Ω → ℝ) (c z : C) (L : ℕ) (ρ : ℝ)
    (iw : ∀ v, Integrable (w v) μ) (hw : ∀ v y, 0 ≤ w v y)
    (hr : 0 < ρ) (hu : ρ ≤ 1) (hl : 0 < L)
    (E : Set Ω) (hE : MeasurableSet E)
    (S : Ω → Finset C) (hs : ∀ y ∈ E, (S y).card = L ∧ c ∉ S y ∧ ∀ v ∈ S y, w c y ≤ w v y)
    (flip : Ω ≃ᵐ Ω) (pres : MeasurePreserving flip μ μ) (e : C ≃ C)
    (ec : e c = z) (eq : ∀ v y, w v y = w (e v) (flip y)) :
    (∫ y in E, w c y ∂μ) ≤ (L:ℝ)^(-ρ) *
      ∑ v ∈ Finset.univ.erase z, ∫ y, overlap ρ (w z y) (w v y) ∂μ := by
  let f (v : C) (y : Ω) := overlap ρ (w z y) (w v y)
  have iw' (v : C) : Integrable (f v) μ :=
    overlap_integrable _ _ ρ hr.le hu (iw z) (iw v) (hw z) (hw v)
  let F (y : Ω) := ∑ v ∈ Finset.univ.erase z, f v y
  have hF : Integrable F μ := integrable_finsetSum _ (f := f) fun v _ => iw' v
  have h (y : Ω) : (L:ℝ)^ρ * E.indicator (w c) y ≤ F (flip y) := by
    by_cases hy : y ∈ E
    · obtain ⟨hc, he, hb⟩ := hs y hy
      have hcomp := competitors (fun v => w v y) c (S y) ρ (fun v => hw v y) hr.le hu he
        (Finset.card_pos.mp (hc.symm ▸ hl)) hb
      rw [hc] at hcomp
      rw [Set.indicator_of_mem hy]
      apply hcomp.trans
      apply le_of_eq
      apply Finset.sum_bij' (fun v _ => e v) (fun v _ => e.symm v)
      · intro v hv
        simpa [← ec] using hv
      · intro v hv
        simpa [← ec, Equiv.symm_apply_eq] using hv
      · exact fun v _ => e.symm_apply_apply v
      · exact fun v _ => e.apply_symm_apply v
      intro v _
      unfold f
      rw [eq c y, eq v y, ec]
    rw [Set.indicator_of_notMem hy, mul_zero]
    exact Finset.sum_nonneg fun v _ =>
      mul_nonneg (Real.rpow_nonneg (hw z _) _) (Real.rpow_nonneg (hw v _) _)
  have h' := integral_mono (((iw c).indicator hE).const_mul ((L:ℝ)^ρ))
    (pres.integrable_comp_of_integrable hF) h
  rw [integral_const_mul, integral_indicator hE] at h'
  change (L:ℝ)^ρ * (∫ y in E, w c y ∂μ) ≤ ∫ y, F (flip y) ∂μ at h'
  rw [pres.integral_comp' F] at h'
  unfold F at h'
  rw [integral_finsetSum _ (fun v _ => iw' v)] at h'
  rw [Real.rpow_neg (by positivity), le_inv_mul_iff₀ (by positivity)]
  exact h'

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.ListBound
