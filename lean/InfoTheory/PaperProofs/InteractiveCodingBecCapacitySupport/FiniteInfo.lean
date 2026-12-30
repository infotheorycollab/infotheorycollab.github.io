import InfoTheory.Bridge.CoverThomas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- Expectation of a real-valued function under a finite `ProbDist`. -/
noncomputable def distExpect {α : Type*} [Fintype α] (P : ProbDist α) (f : α → ℝ) : ℝ :=
  ∑ a : α, P.pmf a * f a

theorem distExpect_const {α : Type*} [Fintype α] (P : ProbDist α) (c : ℝ) :
    distExpect P (fun _ => c) = c := by
  unfold distExpect
  rw [← Finset.sum_mul, P.sum_one, one_mul]

theorem distExpect_add {α : Type*} [Fintype α] (P : ProbDist α) (f g : α → ℝ) :
    distExpect P (fun a => f a + g a) = distExpect P f + distExpect P g := by
  simp only [distExpect, mul_add, Finset.sum_add_distrib]

theorem distExpect_sub {α : Type*} [Fintype α] (P : ProbDist α) (f g : α → ℝ) :
    distExpect P (fun a => f a - g a) = distExpect P f - distExpect P g := by
  simp only [distExpect, mul_sub, Finset.sum_sub_distrib]

theorem distExpect_const_mul {α : Type*} [Fintype α] (P : ProbDist α) (c : ℝ) (f : α → ℝ) :
    distExpect P (fun a => c * f a) = c * distExpect P f := by
  simp only [distExpect, ← mul_assoc, mul_comm _ c, Finset.mul_sum]

theorem distExpect_mono {α : Type*} [Fintype α] (P : ProbDist α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : distExpect P f ≤ distExpect P g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

theorem distExpect_mono_supp {α : Type*} [Fintype α] (P : ProbDist α) {f g : α → ℝ}
    (h : ∀ a, 0 < P.pmf a → f a ≤ g a) : distExpect P f ≤ distExpect P g := by
  apply Finset.sum_le_sum
  intro a _
  rcases (P.nonneg a).eq_or_lt with h0 | hp
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h a hp) hp.le

theorem distExpect_nonneg {α : Type*} [Fintype α] (P : ProbDist α) {f : α → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ distExpect P f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (h a)

theorem distExpect_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α)
    (g : α → β) (f : β → ℝ) :
    distExpect (P.map g) f = distExpect P (fun a => f (g a)) := by
  unfold distExpect ProbDist.map
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · simp

theorem distExpect_finset_sum {α ι : Type*} [Fintype α] (P : ProbDist α) (s : Finset ι)
    (f : ι → α → ℝ) :
    distExpect P (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, distExpect P (f i) := by
  unfold distExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Event probability under a finite `ProbDist`. -/
noncomputable def distProb {α : Type*} [Fintype α] (P : ProbDist α) (E : α → Prop) : ℝ :=
  distExpect P (fun a => if E a then 1 else 0)

theorem distProb_nonneg {α : Type*} [Fintype α] (P : ProbDist α) (E : α → Prop) :
    0 ≤ distProb P E :=
  distExpect_nonneg P fun a => by split_ifs <;> norm_num

theorem distProb_le_one {α : Type*} [Fintype α] (P : ProbDist α) (E : α → Prop) :
    distProb P E ≤ 1 := by
  calc distProb P E ≤ distExpect P (fun _ => 1) :=
        distExpect_mono P fun a => by split_ifs <;> norm_num
    _ = 1 := distExpect_const P 1

/-- Markov's inequality for nonnegative functions on a finite `ProbDist`. -/
theorem distMarkov {α : Type*} [Fintype α] (P : ProbDist α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {c : ℝ} (_hc : 0 < c) :
    c * distProb P (fun a => c ≤ f a) ≤ distExpect P f := by
  unfold distProb
  rw [← distExpect_const_mul]
  apply distExpect_mono P
  intro a
  split_ifs with h
  · linarith
  · simp [hf a]

/-- Conditional distribution of `A` given `B = b` for a joint distribution on `A × B`,
falling back to a default distribution when `P.snd.pmf b = 0`. -/
noncomputable def condDist {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : ProbDist (α × β)) (b : β) : ProbDist α :=
  if hb : 0 < P.snd.pmf b then
    { pmf := fun a => P.pmf (a, b) / P.snd.pmf b
      nonneg := fun a => div_nonneg (P.nonneg (a, b)) hb.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self hb.ne' }
  else ProbDist.uniform

theorem condDist_pmf {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : ProbDist (α × β)) {b : β} (hb : 0 < P.snd.pmf b) (a : α) :
    (condDist P b).pmf a = P.pmf (a, b) / P.snd.pmf b := by
  simp [condDist, hb]

/-- `condEntropy P = ∑ b, P.snd.pmf b * shannonEntropy (condDist P b)`. -/
theorem condEntropy_eq_expect {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : ProbDist (α × β)) :
    condEntropy P = distExpect P.snd (fun b => shannonEntropy (condDist P b)) := by
  unfold condEntropy distExpect shannonEntropy
  rw [Fintype.sum_prod_type_right]
  have hterm (b : β) :
      (∑ a : α, negPLogP (P.pmf (a, b))) - negPLogP (P.snd.pmf b) =
        P.snd.pmf b * ∑ a : α, negPLogP ((condDist P b).pmf a) := by
    by_cases hb : 0 < P.snd.pmf b
    · rw [Finset.mul_sum]
      have h1 : ∀ a : α, P.snd.pmf b * negPLogP ((condDist P b).pmf a) =
          negPLogP (P.pmf (a, b)) + P.pmf (a, b) * log2 (P.snd.pmf b) := by
        intro a
        rw [condDist_pmf P hb a]
        rcases (P.nonneg (a, b)).eq_or_lt with h0 | ha
        · simp [← h0, negPLogP]
        · have hdiv : 0 < P.pmf (a, b) / P.snd.pmf b := div_pos ha hb
          simp only [negPLogP, not_le.mpr hdiv, not_le.mpr ha, ↓reduceIte]
          rw [Bridge.log2_div_pos ha hb]
          field_simp [hb.ne']
          ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hsum : (∑ a : α, P.pmf (a, b)) = P.snd.pmf b := rfl
      rw [hsum]
      simp only [negPLogP, not_le.mpr hb, ↓reduceIte]
      ring
    · have hb0 : P.snd.pmf b = 0 := le_antisymm (not_lt.mp hb) (P.snd.nonneg b)
      have ha0 : ∀ a : α, P.pmf (a, b) = 0 := by
        intro a
        have hle : P.pmf (a, b) ≤ ∑ a' : α, P.pmf (a', b) :=
          Finset.single_le_sum (fun a' _ => P.nonneg (a', b)) (Finset.mem_univ a)
        exact le_antisymm (hle.trans_eq hb0) (P.nonneg (a, b))
      simp [hb0, ha0, negPLogP]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => hterm b

/-- Binary entropy of a `Bool`-valued `ProbDist` equals `binaryEntropy (P.pmf true)`. -/
theorem shannonEntropy_bool (P : ProbDist Bool) :
    shannonEntropy P = binaryEntropy (P.pmf true) := by
  unfold shannonEntropy binaryEntropy
  have hsum : P.pmf true + P.pmf false = 1 := by
    simpa [Fintype.sum_bool] using P.sum_one
  have hf : P.pmf false = 1 - P.pmf true := by linarith
  simp [hf]

/-- `binaryEntropy p = binaryEntropy (1 - p)`. -/
theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  unfold binaryEntropy
  rw [sub_sub_cancel, add_comm]

theorem binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binaryEntropy p := by
  unfold binaryEntropy
  exact add_nonneg (Bridge.negPLogP_nonneg hp1) (Bridge.negPLogP_nonneg (by linarith))

theorem binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binaryEntropy p ≤ 1 := by
  let P := ProbDist.bernoulli p hp0 hp1
  have h1 : shannonEntropy P = binaryEntropy p := by
    simpa [P, ProbDist.bernoulli] using shannonEntropy_bool P
  rw [← h1]
  have h2 := Bridge.shannonEntropy_le_log2_card P
  have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
  have hlog : log2 2 = 1 := by
    unfold log2
    exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simpa [hcard, hlog] using h2

theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  rw [← binaryEntropy_zero, ← binaryEntropy_symm 0, sub_zero]

theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  unfold binaryEntropy negPLogP log2
  have hpos : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, ite_eq_right hpos, one_div, Real.log_inv]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp [hlog]
  ring

/-- Derivative of `binaryEntropy` on `(0, 1)`. -/
theorem hasDerivAt_binaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binaryEntropy (Real.log ((1 - x) / x) / Real.log 2) x := by
  have hx1' : 0 < 1 - x := by linarith
  have h1 : HasDerivAt (fun t : ℝ => -(t * Real.log t) / Real.log 2)
      (-(Real.log x + 1) / Real.log 2) x := by
    have ht : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
    rw [one_mul, mul_inv_cancel₀ hx0.ne'] at ht
    exact ht.neg.div_const (Real.log 2)
  have h2 : HasDerivAt (fun t : ℝ => -((1 - t) * Real.log (1 - t)) / Real.log 2)
      ((Real.log (1 - x) + 1) / Real.log 2) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log hx1'.ne').comp x hsub
    have hmul : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
      hsub.mul hlog
    have hsimp : (-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)) =
        -(Real.log (1 - x) + 1) := by
      rw [← mul_assoc, mul_inv_cancel₀ hx1'.ne']
      ring
    rw [hsimp] at hmul
    simpa using hmul.neg.div_const (Real.log 2)
  have hsum : HasDerivAt
      (fun t : ℝ => -(t * Real.log t) / Real.log 2 + -((1 - t) * Real.log (1 - t)) / Real.log 2)
      (-(Real.log x + 1) / Real.log 2 + (Real.log (1 - x) + 1) / Real.log 2) x :=
    h1.add h2
  have hderiv : -(Real.log x + 1) / Real.log 2 + (Real.log (1 - x) + 1) / Real.log 2 =
      Real.log ((1 - x) / x) / Real.log 2 := by
    rw [Real.log_div hx1'.ne' hx0.ne']
    ring
  rw [hderiv] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
  have ht0 : ¬ (t ≤ 0) := not_le.mpr ht.1
  have ht1 : ¬ (1 - t ≤ 0) := not_le.mpr (by linarith [ht.2])
  simp only [binaryEntropy, negPLogP, ht0, ht1, ↓reduceIte, log2]
  ring

theorem continuousOn_binaryEntropy : ContinuousOn binaryEntropy (Set.Icc 0 1) := by
  have hne : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      binaryEntropy x = -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2 := by
    intro x hx
    unfold binaryEntropy negPLogP log2
    by_cases hx0 : x ≤ 0
    · have hx0' : x = 0 := le_antisymm hx0 hx.1
      subst hx0'
      simp
    · by_cases hx1 : 1 - x ≤ 0
      · have hx1' : x = 1 := by linarith [hx.2]
        subst hx1'
        simp
      · simp only [hx0, hx1, ↓reduceIte]
        ring
  refine ContinuousOn.congr ?_ hne
  have hc1 : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Icc 0 1) :=
    Real.continuous_mul_log.continuousOn
  have hc2 : ContinuousOn (fun x : ℝ => (1 - x) * Real.log (1 - x)) (Set.Icc 0 1) :=
    Real.continuous_mul_log.comp_continuousOn (continuous_const.sub continuous_id).continuousOn
  exact ((hc1.add hc2).neg).div_const (Real.log 2)

/-- `binaryEntropy` is strictly increasing on `[0, 1/2]`. -/
theorem binaryEntropy_strictMonoOn : StrictMonoOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (continuousOn_binaryEntropy.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])).deriv]
  apply div_pos _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  apply Real.log_pos
  rw [one_lt_div hx.1]
  linarith [hx.2]

/-- Concavity of `binaryEntropy` on `[0, 1]`. -/
theorem binaryEntropy_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have hanti : AntitoneOn (deriv binaryEntropy) (interior (Set.Icc 0 1)) := by
    intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(hasDerivAt_binaryEntropy hx.1 hx.2).deriv, (hasDerivAt_binaryEntropy hy.1 hy.2).deriv]
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    apply Real.log_le_log (div_pos (by linarith [hy.2]) hy.1)
    rw [div_le_div_iff₀ hy.1 hx.1]
    nlinarith
  exact hanti.concaveOn_of_deriv (convex_Icc 0 1) continuousOn_binaryEntropy (fun x hx => by
    rw [interior_Icc] at hx
    exact (hasDerivAt_binaryEntropy hx.1 hx.2).differentiableAt.differentiableWithinAt)

/-- Jensen's inequality for `binaryEntropy` on a finite `ProbDist`. -/
theorem distExpect_binaryEntropy_le {α : Type*} [Fintype α] (P : ProbDist α)
    (f : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    distExpect P (fun a => binaryEntropy (f a)) ≤ binaryEntropy (distExpect P f) := by
  have h := ConcaveOn.le_map_sum binaryEntropy_concaveOn (t := Finset.univ) (w := P.pmf) (p := f)
    (fun a _ => P.nonneg a) P.sum_one (fun a _ => ⟨hf0 a, hf1 a⟩)
  simpa [distExpect, smul_eq_mul] using h

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
