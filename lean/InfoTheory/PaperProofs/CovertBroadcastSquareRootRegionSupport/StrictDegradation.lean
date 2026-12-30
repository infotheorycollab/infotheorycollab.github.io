import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! ## Strict data processing for the single-user degraded-channel slope -/

open InfoTheory InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

variable {A B : Type*} [Fintype A] [Fintype B]

private noncomputable def finiteFDivergence (f : ℝ → ℝ) (P Q : ProbDist A) : ℝ :=
  ∑ a, Q.pmf a * f (P.pmf a / Q.pmf a)

/-- A channel strictly contracts a strictly convex divergence exactly when some output
has positive posterior weight on two different input likelihood ratios. -/
private lemma finiteFDivergence_postprocess (M : DMC A B) (P Q : ProbDist A) (hac : AbsCont P Q)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f) :
    finiteFDivergence f (outDist M P) (outDist M Q) ≤ finiteFDivergence f P Q ∧
    (finiteFDivergence f (outDist M P) (outDist M Q) < finiteFDivergence f P Q ↔
      ∃ (b : B) (a a' : A), 0 < Q.pmf a * M.trans a b ∧ 0 < Q.pmf a' * M.trans a' b ∧
        P.pmf a / Q.pmf a ≠ P.pmf a' / Q.pmf a') := by
  let weight := fun b a => Q.pmf a * M.trans a b
  let ratio := fun a => P.pmf a / Q.pmf a
  let q := fun b => (outDist M Q).pmf b
  let p := fun b => (outDist M P).pmf b
  have hWeight b a : 0 ≤ weight b a := mul_nonneg (Q.nonneg a) (M.nonneg a b)
  have hQ b : ∑ a, weight b a = q b := rfl
  have hP b : ∑ a, weight b a * ratio a = p b := by
    simp only [p, outDist_pmf]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : Q.pmf a = 0
    · simp [weight, h, hac a h]
    · dsimp only [weight, ratio]
      field_simp
  have hInput : finiteFDivergence f P Q = ∑ b, ∑ a, weight b a * f (ratio a) := by
    rw [Finset.sum_comm]
    unfold finiteFDivergence
    apply Finset.sum_congr rfl
    intro a _
    calc
      Q.pmf a * f (ratio a) = (Q.pmf a * ∑ b, M.trans a b) * f (ratio a) := by
        rw [M.sum_one, mul_one]
      _ = ∑ b, weight b a * f (ratio a) := by
        rw [Finset.mul_sum, Finset.sum_mul]
  let Left := fun b => q b * f (p b / q b)
  let Right := fun b => ∑ a, weight b a * f (ratio a)
  have hPoint b : Left b ≤ Right b ∧
      (Left b < Right b ↔
        ∃ a a', 0 < weight b a ∧ 0 < weight b a' ∧ ratio a ≠ ratio a') := by
    have hq : 0 ≤ q b := (outDist M Q).nonneg b
    rcases hq.eq_or_lt with hzero | hpos
    · have hwzero (a : A) : weight b a = 0 := by
        have hle := Finset.single_le_sum (f := weight b) (fun c _ => hWeight b c)
          (Finset.mem_univ a)
        rw [hQ, ← hzero] at hle
        exact le_antisymm hle (hWeight b a)
      simp [Left, Right, ← hzero, hwzero]
    · let w := fun a => weight b a / q b
      have hw a (_ : a ∈ Finset.univ) : 0 ≤ w a := div_nonneg (hWeight b a) hpos.le
      have hwSum : ∑ a, w a = 1 := by
        simp only [w, ← Finset.sum_div, hQ, div_self hpos.ne']
      have hr a (_ : a ∈ Finset.univ) : ratio a ∈ Set.Ici (0 : ℝ) :=
        div_nonneg (P.nonneg a) (Q.nonneg a)
      have hCenter : ∑ a, w a • ratio a = p b / q b := by
        simp only [w, smul_eq_mul]
        trans ∑ a, (weight b a * ratio a) / q b
        · exact Finset.sum_congr rfl (fun a _ => div_mul_eq_mul_div _ _ _)
        · rw [← Finset.sum_div, hP]
      have hfSum : ∑ a, w a • f (ratio a) = Right b / q b := by
        simp only [w, smul_eq_mul, Right]
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun a _ => div_mul_eq_mul_div _ _ _)
      have hle := hf.convexOn.map_sum_le hw hwSum hr
      have hlt := hf.map_sum_lt_iff_of_nonneg hw hwSum hr
      rw [hCenter, hfSum] at hle hlt
      refine ⟨?_, ?_⟩
      · exact (le_div_iff₀' hpos).mp hle
      · rw [show Left b < Right b ↔ f (p b / q b) < Right b / q b from
          (lt_div_iff₀' hpos).symm, hlt]
        simp only [Finset.mem_univ, true_and, w, div_ne_zero_iff]
        constructor
        · rintro ⟨a, a', ha, ha', hne⟩
          exact ⟨a, a', lt_of_le_of_ne (hWeight b a) (Ne.symm ha.1),
            lt_of_le_of_ne (hWeight b a') (Ne.symm ha'.1), hne⟩
        · rintro ⟨a, a', ha, ha', hne⟩
          exact ⟨a, a', ⟨ha.ne', hpos.ne'⟩, ⟨ha'.ne', hpos.ne'⟩, hne⟩
  rw [hInput]
  change (∑ b, Left b) ≤ (∑ b, Right b) ∧ ((∑ b, Left b) < (∑ b, Right b) ↔ _)
  refine ⟨Finset.sum_le_sum (fun b _ => (hPoint b).1), ?_⟩
  constructor
  · intro h
    by_contra! hNone
    have hle : (∑ b, Right b) ≤ ∑ b, Left b := by
      apply Finset.sum_le_sum
      intro b _
      apply le_of_not_gt
      intro hb
      obtain ⟨a, a', ha, ha', hne⟩ := (hPoint b).2.mp hb
      exact hne (hNone b a a' ha ha')
    exact h.not_ge hle
  · rintro ⟨b, a, a', ha, ha', hne⟩
    exact Finset.sum_lt_sum (fun c _ => (hPoint c).1)
      ⟨b, Finset.mem_univ _, (hPoint b).2.mpr ⟨a, a', ha, ha', hne⟩⟩

private lemma finiteFDivergence_klNats (P Q : ProbDist A) (hac : AbsCont P Q) :
    finiteFDivergence (fun r => r * Real.log r) P Q = klNats P Q := by
  rw [klNats_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hQ : Q.pmf a = 0
  · simp [hQ, hac a hQ]
  · by_cases hP : P.pmf a = 0
    · simp [hP]
    · rw [if_neg (not_le_of_gt (lt_of_le_of_ne (P.nonneg a) (Ne.symm hP))), ← mul_assoc,
        mul_div_cancel₀ _ hQ]

private lemma finiteFDivergence_chi2 (P Q : ProbDist A) :
    finiteFDivergence (fun r => (r - 1) ^ 2) P Q = chi2 P Q := by
  unfold finiteFDivergence chi2
  apply Finset.sum_congr rfl
  intro a _
  rcases (Q.nonneg a).eq_or_lt with hzero | hpos
  · simp [← hzero]
  · rw [if_neg (not_le_of_gt hpos)]
    field_simp

private lemma absCont_postprocess (M : DMC A B) {P Q : ProbDist A} (hac : AbsCont P Q) :
    AbsCont (outDist M P) (outDist M Q) := by
  intro b hb
  simp only [outDist_pmf] at hb ⊢
  apply Finset.sum_eq_zero
  intro a _
  have h := Finset.single_le_sum (f := fun c => Q.pmf c * M.trans c b)
    (fun c _ => mul_nonneg (Q.nonneg c) (M.nonneg c b)) (Finset.mem_univ a)
  rw [hb] at h
  rcases mul_eq_zero.mp (le_antisymm h (mul_nonneg (Q.nonneg a) (M.nonneg a b))) with hQ | hM
  · simp [hac a hQ]
  · simp [hM]

private lemma strictConvexOn_pearson :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r => (r - 1) ^ 2) := by
  have hEven : Even (2 : ℕ) := by decide
  have hconv := (hEven.strictConvexOn_pow (by decide)).translate_left (-1)
  simp only [Set.preimage_univ, Function.comp_def, sub_eq_add_neg] at hconv ⊢
  exact hconv.subset (Set.subset_univ _) (convex_Ici _)

/-- Pearson divergence is nonincreasing under channel degradation, including constant outputs. -/
theorem chi2_degraded_binary_le (WY : DMC Bool B) (WZ : DMC Bool A)
    (hdeg : StochDegraded WZ WY) (hAC : AbsCont (dmcRow WZ true) (dmcRow WZ false)) :
    chi2 (dmcRow WY true) (dmcRow WY false) ≤ chi2 (dmcRow WZ true) (dmcRow WZ false) := by
  obtain ⟨M, rfl⟩ := hdeg
  have hrow (x : Bool) : dmcRow (dmcComp WZ M) x = outDist M (dmcRow WZ x) := by
    rw [← outDist_pointMass, outDist_dmcComp, outDist_pointMass]
  rw [hrow, hrow, ← finiteFDivergence_chi2, ← finiteFDivergence_chi2]
  exact (finiteFDivergence_postprocess M _ _ hAC strictConvexOn_pearson).1

/-- Strict KL contraction of binary channel rows implies strict contraction of Pearson
divergence, and strict KL contraction of every mixture with positive active mass. -/
theorem strict_degraded_binary_divergences (WY : DMC Bool B) (WZ : DMC Bool A)
    (hdeg : StochDegraded WZ WY) (hAC : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ false))
    (hd : dFunc WY false true < dFunc WZ false true) :
    chi2 (dmcRow WY true) (dmcRow WY false) < chi2 (dmcRow WZ true) (dmcRow WZ false) ∧
    ∀ p : ProbDist Bool, 0 < p.pmf true →
      divFunc WY false p < divFunc WZ false p := by
  obtain ⟨M, rfl⟩ := hdeg
  have hrow (x : Bool) : dmcRow (dmcComp WZ M) x = outDist M (dmcRow WZ x) := by
    rw [← outDist_pointMass, outDist_dmcComp, outDist_pointMass]
  let P := dmcRow WZ true
  let Q := dmcRow WZ false
  have hac : AbsCont P Q := hAC true
  rw [dFunc, dFunc, hrow, hrow, ← finiteFDivergence_klNats _ _ (absCont_postprocess M hac),
    ← finiteFDivergence_klNats _ _ hac] at hd
  obtain ⟨b, a, a', ha, ha', hr⟩ :=
    (finiteFDivergence_postprocess M P Q hac Real.strictConvexOn_mul_log).2.mp hd
  refine ⟨?_, ?_⟩
  · rw [hrow, hrow, ← finiteFDivergence_chi2, ← finiteFDivergence_chi2]
    exact (finiteFDivergence_postprocess M P Q hac strictConvexOn_pearson).2.mpr
      ⟨b, a, a', ha, ha', hr⟩
  · intro p hp
    let R := outDist WZ p
    have hR : AbsCont R Q := absCont_outDist_of_rows WZ false hAC p
    rw [divFunc, divFunc, outDist_dmcComp, hrow,
      ← finiteFDivergence_klNats _ _ (absCont_postprocess M hR), ← finiteFDivergence_klNats _ _ hR]
    apply (finiteFDivergence_postprocess M R Q hR Real.strictConvexOn_mul_log).2.mpr
    refine ⟨b, a, a', ha, ha', ?_⟩
    have hratio (z : A) (hq : Q.pmf z ≠ 0) :
        R.pmf z / Q.pmf z = p.pmf false + p.pmf true * (P.pmf z / Q.pmf z) := by
      change (outDist WZ p).pmf z / Q.pmf z = _
      rw [outDist_pmf, Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc]
      change p.pmf true * (P.pmf z / Q.pmf z) + p.pmf false * (Q.pmf z / Q.pmf z) = _
      rw [div_self hq, mul_one, add_comm]
    rw [hratio a (left_ne_zero_of_mul ha.ne'), hratio a' (left_ne_zero_of_mul ha'.ne')]
    exact fun heq => hr ((mul_right_inj' hp.ne').mp (add_left_cancel heq))

run_cmd do
  for result in #[``chi2_degraded_binary_le, ``strict_degraded_binary_divergences] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
