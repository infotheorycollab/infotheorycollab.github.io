import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.TreeCarry
import InfoTheory.Bridge.MethodOfTypes

/-!
# Separated mixtures in the carry channel

A mixture of two channels has exactly the weighted information of its two
components if the output identifies the component. The analogous separation of
a law and its shift gives exact affine dependence of the shift distance.
-/

open MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

/-- Convex mixture of two countable output laws. -/
noncomputable def carryPMFMix {β : Type*} (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (P Q : GroupPMF β) : GroupPMF β where
  pmf y := a * P.pmf y + (1 - a) * Q.pmf y
  nonneg y := add_nonneg (mul_nonneg ha (P.nonneg y))
    (mul_nonneg (sub_nonneg.mpr ha') (Q.nonneg y))
  summable := (P.summable.mul_left _).add (Q.summable.mul_left _)
  tsum_one := by
    rw [(P.summable.mul_left a).tsum_add (Q.summable.mul_left (1 - a)),
      tsum_mul_left, tsum_mul_left, P.tsum_one, Q.tsum_one, mul_one, mul_one]
    ring

noncomputable def carryKLTerm (p q : ℝ) : ℝ :=
  if p = 0 then 0 else p * Real.log (p / q)

private theorem carryKLTerm_scale {a p q : ℝ} (ha : 0 < a) :
    carryKLTerm (a * p) (a * q) = a * carryKLTerm p q := by
  by_cases hp : p = 0
  · simp [carryKLTerm, hp]
  · simp only [carryKLTerm, mul_ne_zero ha.ne' hp, hp, ite_false]
    rw [mul_div_mul_left _ _ ha.ne', mul_assoc]

noncomputable def carryChannelMarginal {V β : Type*} [Fintype V]
    (J : ProbDist V) (P : V → GroupPMF β) (y : β) : ℝ :=
  ∑ w : V, J.pmf w * (P w).pmf y

private theorem carryChannelMarginal_mix {V β : Type*} [Fintype V] (J : ProbDist V)
    (P Q : V → GroupPMF β) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (y : β) :
    carryChannelMarginal J (fun v => carryPMFMix a ha ha' (P v) (Q v)) y =
      a * carryChannelMarginal J P y + (1 - a) * carryChannelMarginal J Q y := by
  unfold carryChannelMarginal
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  change J.pmf v * (a * (P v).pmf y + (1 - a) * (Q v).pmf y) = _
  ring

/-- If the output distinguishes the mixture component, mutual information is
exactly the weighted mean of the component mutual informations. -/
theorem treeChannelMI_mix_of_disjoint_outputs {V β : Type*} [Fintype V]
    (J : ProbDist V) (P Q : V → GroupPMF β) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (S : Finset β) (hP : ∀ v y, y ∉ S → (P v).pmf y = 0)
    (hQ : ∀ v y, y ∉ S → (Q v).pmf y = 0)
    (hsep : ∀ y, (∀ v, (P v).pmf y = 0) ∨ (∀ v, (Q v).pmf y = 0)) :
    treeChannelMI J (fun v => carryPMFMix a ha.le ha'.le (P v) (Q v)) =
      a * treeChannelMI J P + (1 - a) * treeChannelMI J Q := by
  let R (v : V) := carryPMFMix a ha.le ha'.le (P v) (Q v)
  let f (v : V) (y : β) := carryKLTerm ((P v).pmf y) (carryChannelMarginal J P y)
  let g (v : V) (y : β) := carryKLTerm ((Q v).pmf y) (carryChannelMarginal J Q y)
  let h (v : V) (y : β) := carryKLTerm ((R v).pmf y) (carryChannelMarginal J R y)
  have hpoint (v : V) (y : β) : h v y = a * f v y + (1 - a) * g v y := by
    dsimp only [h, f, g]
    rw [show carryChannelMarginal J R y =
        a * carryChannelMarginal J P y + (1 - a) * carryChannelMarginal J Q y from
      carryChannelMarginal_mix J P Q ha.le ha'.le y]
    change carryKLTerm (a * (P v).pmf y + (1 - a) * (Q v).pmf y) _ = _
    rcases hsep y with hp | hq
    · have hm : carryChannelMarginal J P y = 0 := by simp [carryChannelMarginal, hp]
      simp only [hp v, hm, mul_zero, zero_add, carryKLTerm_scale (sub_pos.mpr ha')]
      simp [carryKLTerm]
    · have hm : carryChannelMarginal J Q y = 0 := by simp [carryChannelMarginal, hq]
      simp only [hq v, hm, mul_zero, add_zero, carryKLTerm_scale ha]
      simp [carryKLTerm]
  have hf (v : V) : Summable (f v) := by
    refine summable_of_ne_finset_zero (s := S) fun y hy => ?_
    simp [f, carryKLTerm, hP v y hy]
  have hg (v : V) : Summable (g v) := by
    refine summable_of_ne_finset_zero (s := S) fun y hy => ?_
    simp [g, carryKLTerm, hQ v y hy]
  have hsum (v : V) : (∑' y : β, h v y) =
      a * (∑' y : β, f v y) + (1 - a) * (∑' y : β, g v y) := by
    simp_rw [hpoint]
    rw [((hf v).mul_left a).tsum_add ((hg v).mul_left (1 - a)), tsum_mul_left, tsum_mul_left]
  change (∑ v : V, J.pmf v * ∑' y : β, h v y) =
    a * (∑ v : V, J.pmf v * ∑' y : β, f v y) + (1 - a) * (∑ v : V, J.pmf v * ∑' y : β, g v y)
  simp_rw [hsum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Shift total variation is affine for two components separated even after
taking the union of each support with its shift. -/
theorem shiftTV_carryPMFMix_of_disjoint_shifts (P Q : GroupPMF ℤ) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (r : ℤ)
    (hsep : ∀ z, (P.pmf z = 0 ∧ P.pmf (z - r) = 0) ∨
      (Q.pmf z = 0 ∧ Q.pmf (z - r) = 0)) :
    shiftTV (carryPMFMix a ha ha' P Q) r =
      a * shiftTV P r + (1 - a) * shiftTV Q r := by
  simp_rw [← tvDist_shift_eq_shiftTV, tvDist_eq_tsum_pos_sub]
  let f (z : ℤ) := max (P.pmf z - (shiftPMF P r).pmf z) 0
  let g (z : ℤ) := max (Q.pmf z - (shiftPMF Q r).pmf z) 0
  have hpoint (z : ℤ) :
      max ((carryPMFMix a ha ha' P Q).pmf z - (shiftPMF (carryPMFMix a ha ha' P Q) r).pmf z) 0 =
        a * f z + (1 - a) * g z := by
    change max ((a * P.pmf z + (1 - a) * Q.pmf z) -
        (a * P.pmf (z - r) + (1 - a) * Q.pmf (z - r))) 0 = _
    dsimp only [f, g, shiftPMF]
    rcases hsep z with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, h₂, mul_zero, zero_add, sub_self, max_self]
      rw [← mul_sub, mul_max_of_nonneg _ _ (sub_nonneg.mpr ha'), mul_zero]
    · simp only [h₁, h₂, mul_zero, add_zero, sub_self, max_self]
      rw [← mul_sub, mul_max_of_nonneg _ _ ha, mul_zero]
  simp_rw [hpoint]
  rw [((summable_pos_sub_pmf P (shiftPMF P r)).mul_left a).tsum_add
    ((summable_pos_sub_pmf Q (shiftPMF Q r)).mul_left (1 - a)), tsum_mul_left, tsum_mul_left]

theorem treeChannelMI_shiftOutputs {V : Type*} [Fintype V]
    (J : ProbDist V) (P : V → GroupPMF ℤ) (s : ℤ) :
    treeChannelMI J (fun v => shiftPMF (P v) s) = treeChannelMI J P := by
  unfold treeChannelMI
  apply Finset.sum_congr rfl
  intro v _
  let f (y : ℤ) := carryKLTerm ((P v).pmf y) (carryChannelMarginal J P y)
  change J.pmf v * (∑' y : ℤ, f (y - s)) = J.pmf v * ∑' y : ℤ, f y
  exact congrArg (J.pmf v * ·) ((Equiv.subRight s).tsum_eq f)

/-- Translating all outputs of the carry channel preserves its mutual information. -/
theorem carryJitterOverhead_shiftPMF (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (W : GroupPMF ℤ) (s : ℤ) :
    carryJitterOverhead k hk r (shiftPMF W s) = carryJitterOverhead k hk r W := by
  unfold carryJitterOverhead
  apply setIntegral_congr_fun measurableSet_Ioo
  intro f hf
  dsimp only
  simp only [dif_pos (Set.mem_Ioo.mp hf)]
  have hshift : (fun j : Fin k => shiftPMF (shiftPMF W s) ((r : ℤ) * (j : ℤ))) =
      fun j : Fin k => shiftPMF (shiftPMF W ((r : ℤ) * (j : ℤ))) s := by
    funext j
    apply GroupPMF.ext
    intro x
    change W.pmf (x - (r : ℤ) * (j : ℤ) - s) = W.pmf (x - s - (r : ℤ) * (j : ℤ))
    congr 1
    ring
  rw [hshift, treeChannelMI_shiftOutputs]

/-- Translating a noise law preserves its shift distance. -/
theorem shiftTV_shiftPMF (W : GroupPMF ℤ) (r s : ℤ) :
    shiftTV (shiftPMF W s) r = shiftTV W r := by
  simp_rw [← tvDist_shift_eq_shiftTV, tvDist_eq_tsum_pos_sub]
  let q (z : ℤ) := max (W.pmf z - W.pmf (z - r)) 0
  calc
    _ = ∑' z : ℤ, q (z - s) := by
      apply tsum_congr
      intro z
      have h : z - r - s = z - s - r := by ring
      simp only [shiftPMF, q, h]
    _ = ∑' z : ℤ, q z := (Equiv.subRight s).tsum_eq q
    _ = _ := rfl

theorem carryKLTerm_eq_mul_log (p q : ℝ) : carryKLTerm p q = p * Real.log (p / q) := by
  by_cases hp : p = 0 <;> simp [carryKLTerm, hp]

private theorem carryKLTerm_add_le {p₀ p₁ q₀ q₁ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁)
    (h₀ : q₀ = 0 → p₀ = 0) (h₁ : q₁ = 0 → p₁ = 0) :
    carryKLTerm (p₀ + p₁) (q₀ + q₁) ≤ carryKLTerm p₀ q₀ + carryKLTerm p₁ q₁ := by
  let p : Bool → ℝ := fun b => if b then p₀ else p₁
  let q : Bool → ℝ := fun b => if b then q₀ else q₁
  have hp (b : Bool) (_ : b ∈ (Finset.univ : Finset Bool)) : 0 ≤ p b := by
    cases b <;> assumption
  have hq (b : Bool) (_ : b ∈ (Finset.univ : Finset Bool)) : 0 ≤ q b := by
    cases b <;> assumption
  have hac (b : Bool) (_ : b ∈ (Finset.univ : Finset Bool)) : q b = 0 → p b = 0 := by
    cases b <;> assumption
  have hs := InfoTheory.Bridge.log_sum_inequality Finset.univ p q hp hq hac
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he {x y : ℝ} (hx : 0 ≤ x) :
      (if x ≤ 0 then 0 else x * log2 (x / y)) * Real.log 2 = carryKLTerm x y := by
    rcases hx.eq_or_lt with h | h
    · simp [← h, carryKLTerm]
    · rw [ite_eq_right h.not_ge, carryKLTerm_eq_mul_log]
      unfold log2
      field_simp [hlog.ne']
  have hmul := mul_le_mul_of_nonneg_right hs hlog.le
  simp only [Fintype.sum_bool, p, q, Bool.false_eq_true, ↓reduceIte] at hmul
  have hleft : (p₀ + p₁) * log2 ((p₀ + p₁) / (q₀ + q₁)) * Real.log 2 =
      carryKLTerm (p₀ + p₁) (q₀ + q₁) := by
    rw [carryKLTerm_eq_mul_log]
    unfold log2
    field_simp [hlog.ne']
  rw [hleft, add_mul, he hp₀, he hp₁] at hmul
  exact hmul

/-- In a finite-output channel, replacing each row by a common convex
combination can only decrease mutual information relative to revealing the
mixture component. -/
theorem treeChannelMI_mix_le_of_finite_outputs {V β : Type*} [Fintype V]
    (J : ProbDist V) (P Q : V → GroupPMF β) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (S : Finset β) (hP : ∀ v y, y ∉ S → (P v).pmf y = 0)
    (hQ : ∀ v y, y ∉ S → (Q v).pmf y = 0) :
    treeChannelMI J (fun v => carryPMFMix a ha.le ha'.le (P v) (Q v)) ≤
      a * treeChannelMI J P + (1 - a) * treeChannelMI J Q := by
  let R (v : V) := carryPMFMix a ha.le ha'.le (P v) (Q v)
  let f (v : V) (y : β) := carryKLTerm ((P v).pmf y) (carryChannelMarginal J P y)
  let g (v : V) (y : β) := carryKLTerm ((Q v).pmf y) (carryChannelMarginal J Q y)
  let h (v : V) (y : β) := carryKLTerm ((R v).pmf y) (carryChannelMarginal J R y)
  have hnonneg (A : V → GroupPMF β) (y : β) : 0 ≤ carryChannelMarginal J A y :=
    Finset.sum_nonneg fun j _ => mul_nonneg (J.nonneg j) ((A j).nonneg y)
  have hscore (A : V → GroupPMF β) (v : V) (y : β) :
      J.pmf v * (A v).pmf y ≤ carryChannelMarginal J A y :=
    Finset.single_le_sum (fun j _ => mul_nonneg (J.nonneg j) ((A j).nonneg y)) (Finset.mem_univ v)
  have habs (A : V → GroupPMF β) {v : V} (hv : 0 < J.pmf v) {y : β}
      {t : ℝ} (ht : 0 < t) (hh : t * carryChannelMarginal J A y = 0) :
      t * (A v).pmf y = 0 := by
    have hg : carryChannelMarginal J A y = 0 := (mul_eq_zero.mp hh).resolve_left ht.ne'
    have hzero : (A v).pmf y = 0 := by
      have hs := hscore A v y
      rw [hg] at hs
      have hnon := mul_nonneg hv.le ((A v).nonneg y)
      exact (mul_eq_zero.mp (le_antisymm hs hnon)).resolve_left hv.ne'
    rw [hzero, mul_zero]
  have hpoint {v : V} (hv : 0 < J.pmf v) (y : β) : h v y ≤ a * f v y + (1 - a) * g v y := by
    dsimp only [h, f, g]
    rw [show carryChannelMarginal J R y =
        a * carryChannelMarginal J P y + (1 - a) * carryChannelMarginal J Q y from
      carryChannelMarginal_mix J P Q ha.le ha'.le y]
    change carryKLTerm (a * (P v).pmf y + (1 - a) * (Q v).pmf y) _ ≤ _
    have ha₁ := sub_pos.mpr ha'
    have hp := carryKLTerm_add_le (mul_nonneg ha.le ((P v).nonneg y))
      (mul_nonneg ha₁.le ((Q v).nonneg y)) (mul_nonneg ha.le (hnonneg P y))
      (mul_nonneg ha₁.le (hnonneg Q y)) (habs P hv ha) (habs Q hv ha₁)
    simpa only [carryKLTerm_scale ha, carryKLTerm_scale ha₁] using hp
  have hf (v : V) : Summable (f v) := by
    refine summable_of_ne_finset_zero (s := S) fun y hy => ?_
    simp [f, carryKLTerm, hP v y hy]
  have hg (v : V) : Summable (g v) := by
    refine summable_of_ne_finset_zero (s := S) fun y hy => ?_
    simp [g, carryKLTerm, hQ v y hy]
  have hh (v : V) : Summable (h v) := by
    refine summable_of_ne_finset_zero (s := S) fun y hy => ?_
    simp [h, R, carryPMFMix, carryKLTerm, hP v y hy, hQ v y hy]
  have hsum (v : V) : J.pmf v * (∑' y : β, h v y) ≤
      J.pmf v * (a * (∑' y : β, f v y) + (1 - a) * (∑' y : β, g v y)) := by
    by_cases hv : 0 < J.pmf v
    · apply mul_le_mul_of_nonneg_left _ hv.le
      have hz := (hh v).tsum_le_tsum (hpoint hv)
        (((hf v).mul_left a).add ((hg v).mul_left (1 - a)))
      rwa [((hf v).mul_left a).tsum_add ((hg v).mul_left (1 - a)), tsum_mul_left, tsum_mul_left] at hz
    · rw [le_antisymm (not_lt.mp hv) (J.nonneg v), zero_mul, zero_mul]
  change (∑ v : V, J.pmf v * ∑' y : β, h v y) ≤
    a * (∑ v : V, J.pmf v * ∑' y : β, f v y) + (1 - a) * (∑ v : V, J.pmf v * ∑' y : β, g v y)
  calc
    _ ≤ ∑ v : V, J.pmf v * (a * (∑' y : β, f v y) + (1 - a) * (∑' y : β, g v y)) :=
      Finset.sum_le_sum fun v _ => hsum v
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- Finite probability mixture of countably supported laws. -/
noncomputable def carryPMFFiniteMixture {ι β : Type*} [Fintype ι]
    (w : ProbDist ι) (P : ι → GroupPMF β) : GroupPMF β where
  pmf z := ∑ i : ι, w.pmf i * (P i).pmf z
  nonneg z := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((P i).nonneg z)
  summable := summable_sum fun i _ => (P i).summable.mul_left _
  tsum_one := by
    rw [Summable.tsum_finsetSum (fun i _ => (P i).summable.mul_left _)]
    simp_rw [tsum_mul_left, (P _).tsum_one, mul_one]
    exact w.sum_one

private theorem carryChannelMarginal_finiteMixture {ι V β : Type*} [Fintype ι] [Fintype V]
    (w : ProbDist ι) (J : ProbDist V) (P : ι → V → GroupPMF β) (y : β) :
    carryChannelMarginal J (fun v => carryPMFFiniteMixture w (fun i => P i v)) y =
      ∑ i : ι, w.pmf i * carryChannelMarginal J (P i) y := by
  change (∑ v : V, J.pmf v * ∑ i : ι, w.pmf i * (P i v).pmf y) =
    ∑ i : ι, w.pmf i * ∑ v : V, J.pmf v * (P i v).pmf y
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring

private theorem carryKLTerm_finset_sum_le {ι : Type*} (T : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ T, 0 ≤ p i) (hq : ∀ i ∈ T, 0 ≤ q i)
    (hac : ∀ i ∈ T, q i = 0 → p i = 0) :
    carryKLTerm (∑ i ∈ T, p i) (∑ i ∈ T, q i) ≤ ∑ i ∈ T, carryKLTerm (p i) (q i) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm {a b : ℝ} :
      a * log2 (a / b) * Real.log 2 = carryKLTerm a b := by
    rw [carryKLTerm_eq_mul_log]
    unfold log2
    field_simp [hlog.ne']
  have h := mul_le_mul_of_nonneg_right (InfoTheory.Bridge.log_sum_inequality T p q hp hq hac) hlog.le
  rw [hterm, Finset.sum_mul] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  by_cases hz : p i = 0
  · simp [hz, carryKLTerm]
  · rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne (hp i hi) (Ne.symm hz))), hterm]

private theorem carryKLTerm_scale_nonneg {a p q : ℝ} (ha : 0 ≤ a) :
    carryKLTerm (a * p) (a * q) = a * carryKLTerm p q := by
  rcases ha.eq_or_lt with ha₀ | ha₁
  · simp [← ha₀, carryKLTerm]
  · exact carryKLTerm_scale ha₁

/-- Mutual information is convex in the channel law if the input distribution
is fixed. This finite-mixture form uses a common finite output support. -/
theorem treeChannelMI_finiteMixture_le {ι V β : Type*} [Fintype ι] [Fintype V]
    (w : ProbDist ι) (J : ProbDist V) (P : ι → V → GroupPMF β)
    (S : Finset β) (hS : ∀ i v y, y ∉ S → (P i v).pmf y = 0) :
    treeChannelMI J (fun v => carryPMFFiniteMixture w (fun i => P i v)) ≤
      ∑ i : ι, w.pmf i * treeChannelMI J (P i) := by
  let R (v : V) := carryPMFFiniteMixture w (fun i => P i v)
  let f (i : ι) (v : V) (y : β) := carryKLTerm ((P i v).pmf y) (carryChannelMarginal J (P i) y)
  let g (v : V) (y : β) := carryKLTerm ((R v).pmf y) (carryChannelMarginal J R y)
  have hpoint {v : V} (hv : 0 < J.pmf v) (y : β) : g v y ≤ ∑ i : ι, w.pmf i * f i v y := by
    dsimp only [g, f]
    rw [show carryChannelMarginal J R y = ∑ i : ι, w.pmf i * carryChannelMarginal J (P i) y from
      carryChannelMarginal_finiteMixture w J P y]
    change carryKLTerm (∑ i : ι, w.pmf i * (P i v).pmf y) _ ≤ _
    have hrow (i : ι) : J.pmf v * (P i v).pmf y ≤ carryChannelMarginal J (P i) y :=
      Finset.single_le_sum (fun u _ => mul_nonneg (J.nonneg u) ((P i u).nonneg y)) (Finset.mem_univ v)
    have hB (i : ι) : 0 ≤ carryChannelMarginal J (P i) y :=
      Finset.sum_nonneg fun u _ => mul_nonneg (J.nonneg u) ((P i u).nonneg y)
    have hac (i : ι) (hzero : w.pmf i * carryChannelMarginal J (P i) y = 0) :
        w.pmf i * (P i v).pmf y = 0 := by
      rcases mul_eq_zero.mp hzero with hw | hB₀
      · rw [hw, zero_mul]
      · have hp := hrow i
        rw [hB₀] at hp
        have hz : J.pmf v * (P i v).pmf y = 0 :=
          le_antisymm hp (mul_nonneg hv.le ((P i v).nonneg y))
        rw [(mul_eq_zero.mp hz).resolve_left hv.ne', mul_zero]
    have hi := carryKLTerm_finset_sum_le Finset.univ
      (fun i => w.pmf i * (P i v).pmf y) (fun i => w.pmf i * carryChannelMarginal J (P i) y)
      (fun i _ => mul_nonneg (w.nonneg i) ((P i v).nonneg y))
      (fun i _ => mul_nonneg (w.nonneg i) (hB i)) (fun i _ => hac i)
    simpa only [carryKLTerm_scale_nonneg (w.nonneg _)] using hi
  have hf (i : ι) (v : V) : Summable (f i v) := by
    refine summable_of_ne_finset_zero (s := S) fun y hy => ?_
    simp [f, carryKLTerm, hS i v y hy]
  have hg (v : V) : Summable (g v) := by
    refine summable_of_ne_finset_zero (s := S) fun y hy => ?_
    simp [g, R, carryPMFFiniteMixture, carryKLTerm, hS _ _ y hy]
  have hsum (v : V) : J.pmf v * (∑' y : β, g v y) ≤
      J.pmf v * (∑ i : ι, w.pmf i * ∑' y : β, f i v y) := by
    by_cases hv : 0 < J.pmf v
    · apply mul_le_mul_of_nonneg_left _ hv.le
      have hi := (hg v).tsum_le_tsum (hpoint hv)
        (summable_sum fun i _ => (hf i v).mul_left _)
      rw [Summable.tsum_finsetSum (fun i _ => (hf i v).mul_left _)] at hi
      simpa only [tsum_mul_left] using hi
    · rw [le_antisymm (not_lt.mp hv) (J.nonneg v), zero_mul, zero_mul]
  change (∑ v : V, J.pmf v * ∑' y : β, g v y) ≤
    ∑ i : ι, w.pmf i * ∑ v : V, J.pmf v * ∑' y : β, f i v y
  calc
    _ ≤ ∑ v : V, J.pmf v * (∑ i : ι, w.pmf i * ∑' y : β, f i v y) :=
      Finset.sum_le_sum fun v _ => hsum v
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring

run_cmd do
  for result in #[``treeChannelMI_mix_of_disjoint_outputs, ``shiftTV_carryPMFMix_of_disjoint_shifts,
      ``treeChannelMI_shiftOutputs, ``carryJitterOverhead_shiftPMF, ``shiftTV_shiftPMF,
      ``carryKLTerm_eq_mul_log, ``treeChannelMI_mix_le_of_finite_outputs,
      ``treeChannelMI_finiteMixture_le] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
