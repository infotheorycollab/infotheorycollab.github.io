import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.BeyondRhoOne
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Interior optimal inputs are exactly the zeros of the Gallager partition derivative. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory Real Set
open scoped BigOperators Topology

/-- The Gallager partition sum written in the binary input parameter `q`. -/
def tiltedPartition {β : Type*} [Fintype β] (W : DMC Bool β) (s q : ℝ) : ℝ :=
  ∑ y : β, (tiltedM W s q y) ^ s

theorem tiltedPartition_eq_gallagerZ {β : Type*} [Fintype β] (W : DMC Bool β)
    (s : ℝ) {q : ℝ} (hq : q ∈ Icc 0 1) :
    tiltedPartition W s q = gallagerZ W s
      (ProbDist.bernoulli (1 - q) (by linarith [hq.2]) (by linarith [hq.1])) := by
  unfold tiltedPartition gallagerZ tiltedM
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_bool, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true,
    sub_sub_cancel]
  congr 1
  ring

private lemma tiltedM_nonneg {β : Type*} [Fintype β] (W : DMC Bool β) (s : ℝ)
    {q : ℝ} (hq : q ∈ Icc 0 1) (y : β) : 0 ≤ tiltedM W s q y :=
  add_nonneg (mul_nonneg hq.1 (Real.rpow_nonneg (W.nonneg false y) _))
    (mul_nonneg (sub_nonneg.mpr hq.2) (Real.rpow_nonneg (W.nonneg true y) _))

/-- The derivative with respect to the input bias, including unused output letters. -/
theorem hasDerivAt_tiltedPartition_bias {β : Type*} [Fintype β] (W : DMC Bool β)
    {s : ℝ} (hs : 1 ≤ s) (q : ℝ) :
    HasDerivAt (tiltedPartition W s)
      (s * ∑ y : β, (tiltedM W s q y) ^ (s - 1) *
        ((W.trans false y) ^ (1 / s) - (W.trans true y) ^ (1 / s))) q := by
  have hterm (y : β) : HasDerivAt (fun u => (tiltedM W s u y) ^ s)
      (s * ((tiltedM W s q y) ^ (s - 1) *
        ((W.trans false y) ^ (1 / s) - (W.trans true y) ^ (1 / s)))) q := by
    have hm : HasDerivAt (fun u => tiltedM W s u y)
        ((W.trans false y) ^ (1 / s) - (W.trans true y) ^ (1 / s)) q := by
      simpa [tiltedM, id, sub_eq_add_neg] using
        (((hasDerivAt_id q).mul_const ((W.trans false y) ^ (1 / s))).fun_add
          (((hasDerivAt_id q).const_sub 1).mul_const ((W.trans true y) ^ (1 / s))))
    exact (hm.rpow_const (Or.inr hs)).congr_deriv (by ring)
  rw [Finset.mul_sum]
  convert HasDerivAt.sum (u := Finset.univ) (fun y _ => hterm y) using 1
  ext u
  simp [tiltedPartition]

lemma convexOn_tiltedPartition {β : Type*} [Fintype β] (W : DMC Bool β)
    {s : ℝ} (hs : 1 ≤ s) : ConvexOn ℝ (Icc 0 1) (tiltedPartition W s) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro q hq r hr a b ha hb hab
  unfold tiltedPartition
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : tiltedM W s (a * q + b * r) y = a * tiltedM W s q y + b * tiltedM W s r y := by
    unfold tiltedM
    linear_combination (-((W.trans true y) ^ (1 / s))) * hab
  rw [hm]
  exact (convexOn_rpow hs).2 (tiltedM_nonneg W s hq y) (tiltedM_nonneg W s hr y) ha hb hab

/-- For an interior input, the zero moment in the tilted-law identities is equivalent
 to minimization over the full probability interval. -/
theorem tiltedPartition_isMinOn_iff {β : Type*} [Fintype β] (W : DMC Bool β)
    {s q : ℝ} (hs : 1 < s) (hq : q ∈ Ioo 0 1) :
    IsMinOn (tiltedPartition W s) (Icc 0 1) q ↔
      ∑ y : β, (tiltedM W s q y) ^ (s - 1) *
        ((W.trans false y) ^ (1 / s) - (W.trans true y) ^ (1 / s)) = 0 := by
  have hd := hasDerivAt_tiltedPartition_bias W hs.le q
  constructor
  · intro hmin
    have hz := (hmin.isLocalMin (Icc_mem_nhds hq.1 hq.2)).deriv_eq_zero
    rw [hd.deriv] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by linarith)
  · intro hzero
    rw [hzero, mul_zero] at hd
    rw [isMinOn_iff]
    intro r hr
    have hc := convexOn_tiltedPartition W hs.le
    have hq' : q ∈ Icc 0 1 := Ioo_subset_Icc_self hq
    rcases lt_trichotomy r q with h | rfl | h
    · have ht := hc.slope_le_of_hasDerivAt hr hq' h hd
      rw [slope_def_field] at ht
      simpa using (div_le_iff₀ (sub_pos.mpr h)).mp ht
    · exact le_rfl
    · have ht := hc.le_slope_of_hasDerivAt hq' hr h hd
      rw [slope_def_field] at ht
      simpa using (le_div_iff₀ (sub_pos.mpr h)).mp ht

/-- Every interior input has a positive partition sum. -/
theorem tiltedPartition_pos {β : Type*} [Fintype β] (W : DMC Bool β)
    {s q : ℝ} (_hs : 0 < s) (hq : q ∈ Ioo 0 1) : 0 < tiltedPartition W s q := by
  classical
  have hRow : ∃ y : β, 0 < W.trans false y := by
    by_contra h
    push Not at h
    have hsum : (∑ y, W.trans false y) = 0 :=
      Finset.sum_eq_zero fun y _ => le_antisymm (h y) (W.nonneg false y)
    exact one_ne_zero ((W.sum_one false).symm.trans hsum)
  obtain ⟨y, hy⟩ := hRow
  have hm : 0 < tiltedM W s q y :=
    add_pos_of_pos_of_nonneg (mul_pos hq.1 (Real.rpow_pos_of_pos hy _))
      (mul_nonneg (sub_nonneg.mpr hq.2.le) (Real.rpow_nonneg (W.nonneg true y) _))
  exact (Real.rpow_pos_of_pos hm s).trans_le
    (Finset.single_le_sum (fun z _ => Real.rpow_nonneg (tiltedM_nonneg W s (Ioo_subset_Icc_self hq) z) _)
      (Finset.mem_univ y))

/-- An interior minimizing input gives the tilted moments and change of measure. -/
theorem tilted_laws_of_minimizer {β : Type*} [Fintype β] (W : DMC Bool β)
    {s₀ q₀ : ℝ} (hs₀ : 1 < s₀) (hq₀ : q₀ ∈ Ioo 0 1)
    (hmin : IsMinOn (tiltedPartition W s₀) (Icc 0 1) q₀) :
    let Z₀ := tiltedPartition W s₀ q₀
    let Q₀ := tiltedQ0 W s₀ q₀ Z₀
    let α := tiltedAlpha W s₀ q₀
    let a := tiltedA W s₀ q₀
    let b := tiltedB W s₀ q₀
    (∑ y : β, Q₀ y = 1) ∧
    (∑ y : β, Q₀ y * α y = q₀) ∧
    (∑ y : β, Q₀ y * (a y) ^ s₀ = Z₀⁻¹) ∧
    (∑ y : β, Q₀ y * (b y) ^ s₀ = Z₀⁻¹) ∧
    (∀ (s q : ℝ), 1 < s → q ∈ Icc 0 1 →
      tiltedPartition W s q =
        Z₀ * ∑ y : β, Q₀ y * (q * (a y) ^ (s₀ / s) + (1 - q) * (b y) ^ (s₀ / s)) ^ s) := by
  have hZ := tiltedPartition_pos W (zero_lt_one.trans hs₀) hq₀
  have hz := tiltedPartition_eq_gallagerZ W s₀ (Ioo_subset_Icc_self hq₀)
  have hfoc := (tiltedPartition_isMinOn_iff W hs₀ hq₀).1 hmin
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    prop2_tilted_laws_forward W hs₀ hq₀.1 hq₀.2 (hz ▸ hZ) hfoc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hz] using h1
  · simpa only [hz] using h2
  · simpa only [hz] using h3
  · simpa only [hz] using h4
  · intro s q hs hq
    simpa only [hz, tiltedPartition_eq_gallagerZ W s hq] using h5 s q hs hq.1 hq.2

/-- Realize a tilted law with an input that minimizes the partition over the whole interval. -/
theorem tilted_laws_realizable_at_minimizer {β : Type*} [Fintype β]
    (w : ProbDist β) (α : β → ℝ) (hα : ∀ y, 0 ≤ α y ∧ α y ≤ 1)
    {s q : ℝ} (hs : 1 < s) (hq : q ∈ Ioo 0 1)
    (hmean : ∑ y : β, w.pmf y * α y = q)
    (hmom : ∑ y : β, w.pmf y * (α y / q) ^ s =
      ∑ y : β, w.pmf y * ((1 - α y) / (1 - q)) ^ s) :
    ∃ W : DMC Bool β,
      (∀ y, tiltedQ0 W s q (tiltedPartition W s q) y = w.pmf y) ∧
      (∀ y, 0 < w.pmf y → tiltedAlpha W s q y = α y) ∧
      IsMinOn (tiltedPartition W s) (Icc 0 1) q := by
  have hpoint : ∃ y, 0 < w.pmf y * α y := by
    by_contra h
    push Not at h
    have hsum : (∑ y, w.pmf y * α y) ≤ 0 := Finset.sum_nonpos fun y _ => h y
    rw [hmean] at hsum
    exact hq.1.not_ge hsum
  obtain ⟨y, hy⟩ := hpoint
  have hyw : 0 < w.pmf y := by
    by_contra h
    exact hy.not_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (hα y).1)
  have hya : 0 < α y := by
    by_contra h
    exact hy.not_ge (mul_nonpos_of_nonneg_of_nonpos (w.nonneg y) (le_of_not_gt h))
  have hc : 0 < ∑ z, w.pmf z * (α z / q) ^ s :=
    (mul_pos hyw (Real.rpow_pos_of_pos (div_pos hya hq.1) s)).trans_le
      (Finset.single_le_sum
        (fun z _ => mul_nonneg (w.nonneg z)
          (Real.rpow_nonneg (div_nonneg (hα z).1 hq.1.le) s)) (Finset.mem_univ y))
  obtain ⟨W, hw, ha, hz⟩ := prop2_tilted_laws_converse w α hα hs hq.1 hq.2 hmean hmom hc
  refine ⟨W, ?_, ha, (tiltedPartition_isMinOn_iff W hs hq).2 hz⟩
  simpa only [tiltedPartition_eq_gallagerZ W s (Ioo_subset_Icc_self hq)] using hw

run_cmd do
  for result in #[``hasDerivAt_tiltedPartition_bias, ``tiltedPartition_isMinOn_iff,
    ``tiltedPartition_pos, ``tilted_laws_of_minimizer, ``tilted_laws_realizable_at_minimizer] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
