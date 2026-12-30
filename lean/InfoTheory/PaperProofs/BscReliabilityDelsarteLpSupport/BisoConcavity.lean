import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Lean.Util.CollectAxioms

/-!
# The BISO triple-overlap comparison

Each output contributes a tilted moment and an affinity with the same weight
`(P₀(y) + P₁(y))/2`. An algebraic relation expresses the affinity as a convex
function of the tilted moment. Jensen's inequality then gives the BSC comparison.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set Finset

private def pairWeight (p q : ℝ) : ℝ := (p + q) / 2

private def pairMomentNum (p q : ℝ) : ℝ :=
  p ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) + q ^ (2 / 3 : ℝ) * p ^ (1 / 3 : ℝ)

private def pairMoment (p q : ℝ) : ℝ := pairMomentNum p q / (p + q)

private def pairAffinity (p q : ℝ) : ℝ := 2 * Real.sqrt (p * q) / (p + q)

private def affinityOfMoment (x : ℝ) : ℝ := 2 * x * Real.sqrt x / Real.sqrt (1 + 3 * x)

private lemma pairMoment_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ pairMoment p q := by
  unfold pairMoment pairMomentNum
  positivity

private lemma pairAffinity_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ pairAffinity p q := by
  unfold pairAffinity
  positivity

private lemma pairWeight_mul_moment {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    pairWeight p q * pairMoment p q = pairMomentNum p q / 2 := by
  by_cases h : p + q = 0
  · have hp' : p = 0 := by linarith
    have hq' : q = 0 := by linarith
    simp [pairWeight, pairMoment, pairMomentNum, hp', hq',
      Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  · unfold pairWeight pairMoment
    field_simp [h]

private lemma pairWeight_mul_affinity {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    pairWeight p q * pairAffinity p q = Real.sqrt (p * q) := by
  by_cases h : p + q = 0
  · have hp' : p = 0 := by linarith
    have hq' : q = 0 := by linarith
    simp [pairWeight, pairAffinity, hp', hq']
  · unfold pairWeight pairAffinity
    field_simp [h]

private lemma cube_rpow_third {p : ℝ} (hp : 0 ≤ p) :
    (p ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp,
    show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

private lemma sq_rpow_third {p : ℝ} (hp : 0 ≤ p) :
    (p ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = p ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hp, show (1 / 3 : ℝ) * 2 = 2 / 3 by ring]

private lemma pair_square_relation {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    pairAffinity p q ^ 2 * (1 + 3 * pairMoment p q) = 4 * pairMoment p q ^ 3 := by
  by_cases h : p + q = 0
  · simp [pairAffinity, pairMoment, h]
  let a := p ^ (1 / 3 : ℝ)
  let b := q ^ (1 / 3 : ℝ)
  have ha : a ^ 3 = p := cube_rpow_third hp
  have hb : b ^ 3 = q := cube_rpow_third hq
  have hnum : pairMomentNum p q = a * b * (a + b) := by
    rw [pairMomentNum, ← sq_rpow_third hp, ← sq_rpow_third hq]
    change a ^ 2 * b + b ^ 2 * a = a * b * (a + b)
    ring
  have hpoly : p * q * (p + q + 3 * pairMomentNum p q) = pairMomentNum p q ^ 3 := by
    rw [hnum, ← ha, ← hb]
    ring
  unfold pairAffinity pairMoment
  calc
    _ = 4 * (p * q * (p + q + 3 * pairMomentNum p q)) / (p + q) ^ 3 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hp hq)]
      field_simp [h]
      ring
    _ = _ := by rw [hpoly, div_pow]; ring

private lemma affinityOfMoment_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ affinityOfMoment x := by
  unfold affinityOfMoment
  positivity

private lemma affinityOfMoment_square {x : ℝ} (hx : 0 ≤ x) :
    affinityOfMoment x ^ 2 * (1 + 3 * x) = 4 * x ^ 3 := by
  have hpos : 0 < 1 + 3 * x := by positivity
  unfold affinityOfMoment
  rw [div_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

private lemma affinityOfMoment_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y ^ 2 * (1 + 3 * x) = 4 * x ^ 3) : affinityOfMoment x = y := by
  apply (sq_eq_sq₀ (affinityOfMoment_nonneg hx) hy).mp
  exact mul_right_cancel₀ (by positivity : 1 + 3 * x ≠ 0)
    ((affinityOfMoment_square hx).trans h.symm)

private lemma affinityOfMoment_continuous : ContinuousOn affinityOfMoment (Ici 0) := by
  have hnum : Continuous (fun x : ℝ => 2 * x * Real.sqrt x) :=
    (continuous_const.mul continuous_id).mul Real.continuous_sqrt
  have harg : Continuous (fun x : ℝ => 1 + 3 * x) :=
    continuous_const.add (continuous_const.mul continuous_id)
  unfold affinityOfMoment
  apply hnum.continuousOn.div (Real.continuous_sqrt.comp harg).continuousOn
  intro x hx
  exact (Real.sqrt_pos.mpr (by linarith [show 0 ≤ x from hx])).ne'

private def affinityOfMomentSlope (x : ℝ) : ℝ :=
  3 * Real.sqrt x * (1 + 2 * x) / Real.sqrt (1 + 3 * x) ^ 3

private lemma affinityOfMoment_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt affinityOfMoment (affinityOfMomentSlope x) x := by
  let S := Real.sqrt x
  let T := Real.sqrt (1 + 3 * x)
  have hS : 0 < S := Real.sqrt_pos.mpr hx
  have hT₀ : 0 < 1 + 3 * x := by positivity
  have hT : 0 < T := Real.sqrt_pos.mpr hT₀
  have hSq : S ^ 2 = x := Real.sq_sqrt hx.le
  have hTq : T ^ 2 = 1 + 3 * x := Real.sq_sqrt hT₀.le
  have hdS : HasDerivAt Real.sqrt (1 / (2 * S)) x := Real.hasDerivAt_sqrt hx.ne'
  have hlin : HasDerivAt (fun t : ℝ => 1 + 3 * t) 3 x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (3 : ℝ)).const_add 1
  have hdT : HasDerivAt (fun t : ℝ => Real.sqrt (1 + 3 * t)) (3 / (2 * T)) x :=
    hlin.sqrt hT₀.ne'
  have hnum : HasDerivAt (fun t : ℝ => 2 * t * Real.sqrt t) (3 * S) x := by
    refine (((hasDerivAt_id x).const_mul (2 : ℝ)).fun_mul hdS).congr_deriv ?_
    change 2 * 1 * S + (2 * x) * (1 / (2 * S)) = 3 * S
    rw [← hSq]
    field_simp [hS.ne']
    ring
  unfold affinityOfMoment affinityOfMomentSlope
  refine (hnum.fun_div hdT hT.ne').congr_deriv ?_
  change (3 * S * T - 2 * x * S * (3 / (2 * T))) / T ^ 2 = 3 * S * (1 + 2 * x) / T ^ 3
  have hnum' : 3 * S * T - 2 * x * S * (3 / (2 * T)) = 3 * S * (1 + 2 * x) / T := by
    apply (eq_div_iff hT.ne').mpr
    calc
      _ = 3 * S * T ^ 2 - 3 * x * S := by field_simp [hT.ne']
      _ = _ := by rw [hTq]; ring
  rw [hnum']
  field_simp [hT.ne']

private lemma affinityOfMomentSlope_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt affinityOfMomentSlope
      (3 / (2 * Real.sqrt x * Real.sqrt (1 + 3 * x) ^ 5)) x := by
  let S := Real.sqrt x
  let T := Real.sqrt (1 + 3 * x)
  have hS : 0 < S := Real.sqrt_pos.mpr hx
  have hT₀ : 0 < 1 + 3 * x := by positivity
  have hT : 0 < T := Real.sqrt_pos.mpr hT₀
  have hSq : S ^ 2 = x := Real.sq_sqrt hx.le
  have hTq : T ^ 2 = 1 + 3 * x := Real.sq_sqrt hT₀.le
  have hdS : HasDerivAt Real.sqrt (1 / (2 * S)) x := Real.hasDerivAt_sqrt hx.ne'
  have hlin₂ : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add 1
  have hlin₃ : HasDerivAt (fun t : ℝ => 1 + 3 * t) 3 x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (3 : ℝ)).const_add 1
  have hdT : HasDerivAt (fun t : ℝ => Real.sqrt (1 + 3 * t)) (3 / (2 * T)) x :=
    hlin₃.sqrt hT₀.ne'
  have hnum : HasDerivAt (fun t : ℝ => 3 * Real.sqrt t * (1 + 2 * t))
      (3 * (1 + 6 * x) / (2 * S)) x := by
    refine ((hdS.const_mul (3 : ℝ)).fun_mul hlin₂).congr_deriv ?_
    change 3 * (1 / (2 * S)) * (1 + 2 * x) + 3 * S * 2 = 3 * (1 + 6 * x) / (2 * S)
    rw [← hSq]
    field_simp [hS.ne']
    ring
  have hden : HasDerivAt (fun t : ℝ => Real.sqrt (1 + 3 * t) ^ 3) (9 * T / 2) x := by
    refine (hdT.fun_pow 3).congr_deriv ?_
    change 3 * T ^ (3 - 1 : ℕ) * (3 / (2 * T)) = 9 * T / 2
    norm_num
    field_simp [hT.ne']
    ring
  have hT3 : T ^ (3 : ℕ) ≠ 0 := pow_ne_zero _ hT.ne'
  unfold affinityOfMomentSlope
  refine (hnum.fun_div hden hT3).congr_deriv ?_
  change (3 * (1 + 6 * x) / (2 * S) * T ^ 3 - 3 * S * (1 + 2 * x) * (9 * T / 2)) /
    (T ^ 3) ^ 2 = 3 / (2 * S * T ^ 5)
  have hfactor : (1 + 6 * x) * T ^ 2 - 9 * S ^ 2 * (1 + 2 * x) = 1 := by
    rw [hTq, hSq]
    ring
  calc
    _ = 3 * T * ((1 + 6 * x) * T ^ 2 - 9 * S ^ 2 * (1 + 2 * x)) / (2 * S * (T ^ 3) ^ 2) := by
      field_simp [hS.ne', hT.ne']
    _ = _ := by rw [hfactor]; field_simp [hS.ne', hT.ne']

private lemma affinityOfMoment_convexOn : ConvexOn ℝ (Ici 0) affinityOfMoment := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := affinityOfMomentSlope)
    (f'' := fun x => 3 / (2 * Real.sqrt x * Real.sqrt (1 + 3 * x) ^ 5))
    (convex_Ici 0) affinityOfMoment_continuous
  · intro x hx
    rw [interior_Ici] at hx
    exact (affinityOfMoment_hasDerivAt hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (affinityOfMomentSlope_hasDerivAt hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx
    positivity

private lemma affinityOfMoment_strictMonoOn : StrictMonoOn affinityOfMoment (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) affinityOfMoment_continuous
  intro x hx
  rw [interior_Ici] at hx
  rw [(affinityOfMoment_hasDerivAt hx).deriv]
  have hx' : 0 < x := hx
  unfold affinityOfMomentSlope
  positivity

private lemma momentA_third_eq_twoThirds {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hW : W.IsBISO) : W.momentA (1 / 3) = W.momentA (2 / 3) := by
  obtain ⟨σ, hinv, hswap⟩ := hW
  have hswap' (y : Y) : W.P1 (σ y) = W.P0 y := by rw [← hswap, hinv]
  unfold BinaryDMC.momentA
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring, show (1 : ℝ) - 2 / 3 = 1 / 3 by ring]
  calc
    _ = ∑ y : Y, W.P0 (σ y) ^ (2 / 3 : ℝ) * W.P1 (σ y) ^ (1 / 3 : ℝ) :=
      (Equiv.sum_comp σ fun y => W.P0 y ^ (2 / 3 : ℝ) * W.P1 y ^ (1 / 3 : ℝ)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hswap, hswap', mul_comm]

private theorem affinityOfMoment_momentA_le {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hW : W.IsBISO) : affinityOfMoment (W.momentA (1 / 3)) ≤ W.zCoeff := by
  let w (y : Y) := pairWeight (W.P0 y) (W.P1 y)
  let f (y : Y) := pairMoment (W.P0 y) (W.P1 y)
  have hw_nonneg (y : Y) : 0 ≤ w y := by
    unfold w pairWeight
    exact div_nonneg (add_nonneg (W.P0_nonneg y) (W.P1_nonneg y)) (by norm_num)
  have hw_sum : ∑ y, w y = 1 := by
    simp only [w, pairWeight, ← Finset.sum_div, Finset.sum_add_distrib, W.P0_sum, W.P1_sum]
    norm_num
  have hF (y : Y) : f y ∈ Set.Ici (0 : ℝ) := pairMoment_nonneg (W.P0_nonneg y) (W.P1_nonneg y)
  have hweighted (y : Y) : w y * f y = pairMomentNum (W.P0 y) (W.P1 y) / 2 :=
    pairWeight_mul_moment (W.P0_nonneg y) (W.P1_nonneg y)
  have hMoment : ∑ y, w y * f y = W.momentA (1 / 3) := by
    simp only [hweighted, ← Finset.sum_div, pairMomentNum, Finset.sum_add_distrib]
    have h₁ : (∑ y : Y, W.P0 y ^ (2 / 3 : ℝ) * W.P1 y ^ (1 / 3 : ℝ)) = W.momentA (1 / 3) := by
      unfold BinaryDMC.momentA
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring]
    have h₂ : (∑ y : Y, W.P1 y ^ (2 / 3 : ℝ) * W.P0 y ^ (1 / 3 : ℝ)) = W.momentA (2 / 3) := by
      unfold BinaryDMC.momentA
      rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by ring]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [h₁, h₂, ← momentA_third_eq_twoThirds W hW]
    ring
  have hAffinity : ∑ y, w y * affinityOfMoment (f y) = W.zCoeff := by
    unfold BinaryDMC.zCoeff
    apply Finset.sum_congr rfl
    intro y _
    have hp := W.P0_nonneg y
    have hq := W.P1_nonneg y
    have hmatch : affinityOfMoment (f y) = pairAffinity (W.P0 y) (W.P1 y) :=
      affinityOfMoment_eq (hF y) (pairAffinity_nonneg hp hq) (pair_square_relation hp hq)
    rw [hmatch]
    exact pairWeight_mul_affinity hp hq
  have hj := affinityOfMoment_convexOn.map_sum_le
    (t := Finset.univ) (w := w) (p := f) (fun y _ => hw_nonneg y) hw_sum (fun y _ => hF y)
  simpa only [smul_eq_mul, hMoment, hAffinity] using hj

private lemma momentA_third_pos {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hz : 0 < W.zCoeff) : 0 < W.momentA (1 / 3) := by
  have hex : ∃ y, 0 < Real.sqrt (W.P0 y * W.P1 y) := by
    by_contra! h
    have hz' : W.zCoeff = 0 :=
      Finset.sum_eq_zero fun y _ => le_antisymm (h y) (Real.sqrt_nonneg _)
    exact hz.ne' hz'
  obtain ⟨y, hy⟩ := hex
  have hpq := Real.sqrt_pos.mp hy
  have hp := pos_of_mul_pos_left hpq (W.P1_nonneg y)
  have hq := pos_of_mul_pos_right hpq (W.P0_nonneg y)
  unfold BinaryDMC.momentA
  exact (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hq _)).trans_le
    (Finset.single_le_sum (fun j _ => mul_nonneg (Real.rpow_nonneg (W.P0_nonneg j) _)
      (Real.rpow_nonneg (W.P1_nonneg j) _)) (Finset.mem_univ y))

private lemma affinityOfMoment_bsc {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    affinityOfMoment (z * Real.cosh (arcosh (1 / z) / 3)) = z := by
  let v := arcosh (1 / z)
  let C := Real.cosh (v / 3)
  have hC : 0 < C := Real.cosh_pos _
  have hsec : 1 < 1 / z := (lt_div_iff₀ hz₀).mpr (by simpa using hz₁)
  have hcosh : Real.cosh v = 1 / z := by
    simpa only [v, arcosh, Real.arcosh] using Real.cosh_arcosh hsec.le
  have hTriple : (4 * C ^ 3 - 3 * C) * z = 1 := by
    apply (eq_div_iff hz₀.ne').mp
    change 4 * Real.cosh (v / 3) ^ 3 - 3 * Real.cosh (v / 3) = 1 / z
    rw [← hcosh, ← Real.cosh_three_mul]
    congr 1
    ring
  change affinityOfMoment (z * C) = z
  apply affinityOfMoment_eq (mul_nonneg hz₀.le hC.le) hz₀.le
  linear_combination -(z ^ 2) * hTriple

/-- The BISO tilted moment does not exceed the matched BSC moment. -/
theorem biso_momentA_third_le_bsc {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hW : W.IsBISO) (hz₀ : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    W.momentA (1 / 3) ≤ W.zCoeff * Real.cosh (arcosh (1 / W.zCoeff) / 3) := by
  have hC : 0 < Real.cosh (arcosh (1 / W.zCoeff) / 3) := Real.cosh_pos _
  have hA : 0 < W.momentA (1 / 3) := momentA_third_pos W hz₀
  have hJensen := affinityOfMoment_momentA_le W hW
  exact (affinityOfMoment_strictMonoOn.le_iff_le hA.le (mul_nonneg hz₀.le hC.le)).mp
    (hJensen.trans_eq (affinityOfMoment_bsc hz₀ hz₁).symm)

private lemma kappaW_eq_moment_ratio {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hW : W.IsBISO) {v : ℝ} (hv : Real.cosh v = 1 / W.zCoeff)
    (hL : 0 < Real.log (Real.cosh v)) :
    W.kappaW = 2 + (3 / 2) * (Real.log (W.momentA (1 / 3)) / Real.log (Real.cosh v)) := by
  have hzlog : Real.log W.zCoeff = -Real.log (Real.cosh v) := by
    rw [hv, one_div, Real.log_inv, neg_neg]
  unfold BinaryDMC.kappaW BinaryDMC.aW
  rw [← momentA_third_eq_twoThirds W hW, max_self]
  change 2 - 3 * (-(Real.log (W.momentA (1 / 3)) / Real.log 2) /
    (2 * -(Real.log W.zCoeff / Real.log 2))) = _
  rw [hzlog]
  field_simp [hL.ne', log2_pos_log2.ne']
  ring

/-- The BISO triple-overlap exponent is bounded by the matched BSC exponent. -/
theorem kappaW_le_kappaBSC {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hW : W.IsBISO) (hz₀ : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    W.kappaW ≤ kappaBSC W.zCoeff := by
  let z := W.zCoeff
  let v := arcosh (1 / z)
  let C := Real.cosh (v / 3)
  let A := W.momentA (1 / 3)
  have hA : 0 < A := momentA_third_pos W hz₀
  have hC : 0 < C := Real.cosh_pos _
  have hsec : 1 < 1 / z := (lt_div_iff₀ hz₀).mpr (by simpa using hz₁)
  have hcosh : Real.cosh v = 1 / z := by
    simpa only [v, arcosh, Real.arcosh] using Real.cosh_arcosh hsec.le
  have hL : 0 < Real.log (Real.cosh v) := Real.log_pos (hcosh.symm ▸ hsec)
  have hzlog : Real.log z = -Real.log (Real.cosh v) := by
    rw [hcosh, one_div, Real.log_inv, neg_neg]
  have hLog := Real.log_le_log hA (biso_momentA_third_le_bsc W hW hz₀ hz₁)
  change Real.log A ≤ Real.log (z * C) at hLog
  rw [Real.log_mul hz₀.ne' hC.ne', hzlog] at hLog
  have hratio := div_le_div_of_nonneg_right hLog hL.le
  rw [add_div, neg_div, div_self hL.ne'] at hratio
  rw [kappaW_eq_moment_ratio W hW hcosh hL]
  change 2 + (3 / 2) * (Real.log A / Real.log (Real.cosh v)) ≤
    1 / 2 + (3 / 2) * (Real.log C / Real.log (Real.cosh v))
  linarith

/-- The binary symmetric channel on the two-element output alphabet. -/
def bscDMC (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : BinaryDMC Bool where
  P0 y := if y then p else 1 - p
  P1 y := if y then 1 - p else p
  P0_nonneg y := by cases y <;> simp [hp₀, sub_nonneg.mpr hp₁]
  P1_nonneg y := by cases y <;> simp [hp₀, sub_nonneg.mpr hp₁]
  P0_sum := by simp
  P1_sum := by simp

private lemma bscDMC_isBISO {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (bscDMC p hp₀ hp₁).IsBISO := by
  refine ⟨Equiv.swap false true, Equiv.swap_apply_self _ _, ?_⟩
  intro y
  cases y <;> simp [bscDMC]

/-- The two-output channel has its usual Bhattacharyya coefficient. -/
theorem bscDMC_zCoeff {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (bscDMC p hp₀ hp₁).zCoeff = zBSC p := by
  simp [BinaryDMC.zCoeff, bscDMC, zBSC, mul_comm p (1 - p), two_mul]

/-- The actual two-output BSC attains the matched tilted moment. -/
theorem bscDMC_momentA_third_eq {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    (bscDMC p hp₀.le (by linarith)).momentA (1 / 3) =
      zBSC p * Real.cosh (arcosh (1 / zBSC p) / 3) := by
  have hp' : p < 1 := by linarith
  let W := bscDMC p hp₀.le hp'.le
  have hM : W.momentA (1 / 3) = pairMoment p (1 - p) := by
    unfold BinaryDMC.momentA
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring]
    simp [W, bscDMC, pairMoment, pairMomentNum]
  have hz₀ := zBSC_pos hp₀ hp'
  have hz₁ := zBSC_lt_one hp₀ hp₁
  have hZ : pairAffinity p (1 - p) = zBSC p := by simp [pairAffinity, zBSC]
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'.le
  have hLeft : affinityOfMoment (pairMoment p (1 - p)) = zBSC p :=
    (affinityOfMoment_eq (pairMoment_nonneg hp₀.le hq) (pairAffinity_nonneg hp₀.le hq)
      (pair_square_relation hp₀.le hq)).trans hZ
  change W.momentA (1 / 3) = _
  rw [hM]
  exact affinityOfMoment_strictMonoOn.injOn (pairMoment_nonneg hp₀.le hq)
    (mul_nonneg hz₀.le (Real.cosh_pos _).le)
    (hLeft.trans (affinityOfMoment_bsc hz₀ hz₁).symm)

/-- The actual two-output BSC attains the matched triple-overlap exponent. -/
theorem bscDMC_kappaW_eq_kappaBSC {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    (bscDMC p hp₀.le (by linarith)).kappaW = kappaBSC (zBSC p) := by
  have hp' : p < 1 := by linarith
  let W := bscDMC p hp₀.le hp'.le
  let z := zBSC p
  let v := arcosh (1 / z)
  let C := Real.cosh (v / 3)
  have hz₀ := zBSC_pos hp₀ hp'
  have hz₁ := zBSC_lt_one hp₀ hp₁
  have hC : 0 < C := Real.cosh_pos _
  have hsec : 1 < 1 / z := (lt_div_iff₀ hz₀).mpr (by simpa using hz₁)
  have hcosh : Real.cosh v = 1 / z := by
    simpa only [v, arcosh, Real.arcosh] using Real.cosh_arcosh hsec.le
  have hL : 0 < Real.log (Real.cosh v) := Real.log_pos (hcosh.symm ▸ hsec)
  have hzlog : Real.log z = -Real.log (Real.cosh v) := by
    rw [hcosh, one_div, Real.log_inv, neg_neg]
  have hZW : W.zCoeff = z := bscDMC_zCoeff hp₀.le hp'.le
  have hcoshW : Real.cosh v = 1 / W.zCoeff := by rw [hZW, hcosh]
  have hM : W.momentA (1 / 3) = z * C := bscDMC_momentA_third_eq hp₀ hp₁
  change W.kappaW = 1 / 2 + (3 / 2) * (Real.log C / Real.log (Real.cosh v))
  rw [kappaW_eq_moment_ratio W (bscDMC_isBISO hp₀.le hp'.le) hcoshW hL,
    hM, Real.log_mul hz₀.ne' hC.ne', hzlog, add_div, neg_div, div_self hL.ne']
  ring

private lemma sum_tilted_le_affinity_rpow {Y : Type*} [Fintype Y] (p q : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (hpSum : ∑ y, p y = 1) :
    (∑ y, p y ^ (2 / 3 : ℝ) * q y ^ (1 / 3 : ℝ)) ≤
      (∑ y, Real.sqrt (p y * q y)) ^ (2 / 3 : ℝ) := by
  let f (y : Y) := p y ^ (1 / 3 : ℝ)
  let g (y : Y) := Real.sqrt (p y * q y) ^ (2 / 3 : ℝ)
  have hf (y : Y) : 0 ≤ f y := Real.rpow_nonneg (hp y) _
  have hg (y : Y) : 0 ≤ g y := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hprod (y : Y) : f y * g y = p y ^ (2 / 3 : ℝ) * q y ^ (1 / 3 : ℝ) := by
    change p y ^ (1 / 3 : ℝ) * Real.sqrt (p y * q y) ^ (2 / 3 : ℝ) = _
    rw [← Real.rpow_div_two_eq_sqrt _ (mul_nonneg (hp y) (hq y)),
      show (2 / 3 : ℝ) / 2 = 1 / 3 by ring,
      Real.mul_rpow (hp y) (hq y), ← mul_assoc,
      ← Real.rpow_add' (hp y) (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≠ 0),
      show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by ring]
  have hfPower (y : Y) : f y ^ (3 : ℝ) = p y := by
    change (p y ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = _
    rw [← Real.rpow_mul (hp y), show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
  have hgPower (y : Y) : g y ^ (3 / 2 : ℝ) = Real.sqrt (p y * q y) := by
    change (Real.sqrt (p y * q y) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = _
    rw [← Real.rpow_mul (Real.sqrt_nonneg _),
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have hConj : Real.HolderConjugate 3 (3 / 2) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := f) (g := g)
    hConj (fun y _ => hf y) (fun y _ => hg y)
  simpa only [hprod, hfPower, hgPower, hpSum, Real.one_rpow, one_mul,
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] using h

private lemma zCoeff_sq_le_tilted_moments {Y : Type*} [Fintype Y] (W : BinaryDMC Y) :
    W.zCoeff ^ 2 ≤ W.momentA (1 / 3) * W.momentA (2 / 3) := by
  unfold BinaryDMC.zCoeff BinaryDMC.momentA
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring, show (1 : ℝ) - 2 / 3 = 1 / 3 by ring]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro y _
    exact mul_nonneg (Real.rpow_nonneg (W.P0_nonneg y) _) (Real.rpow_nonneg (W.P1_nonneg y) _)
  · intro y _
    exact mul_nonneg (Real.rpow_nonneg (W.P0_nonneg y) _) (Real.rpow_nonneg (W.P1_nonneg y) _)
  · intro y _
    have hp := W.P0_nonneg y
    have hq := W.P1_nonneg y
    apply le_of_eq
    rw [Real.sq_sqrt (mul_nonneg hp hq)]
    have hp' : W.P0 y = W.P0 y ^ (2 / 3 : ℝ) * W.P0 y ^ (1 / 3 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_of_add_eq hp one_ne_zero (by ring : (2 / 3 : ℝ) + 1 / 3 = 1)
    have hq' : W.P1 y = W.P1 y ^ (1 / 3 : ℝ) * W.P1 y ^ (2 / 3 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_of_add_eq hq one_ne_zero (by ring : (1 / 3 : ℝ) + 2 / 3 = 1)
    calc
      _ = (W.P0 y ^ (2 / 3 : ℝ) * W.P0 y ^ (1 / 3 : ℝ)) *
          (W.P1 y ^ (1 / 3 : ℝ) * W.P1 y ^ (2 / 3 : ℝ)) := by rw [← hp', ← hq']
      _ = _ := by ring

/-- The triple-overlap exponent of any finite binary-input DMC with
nondegenerate Bhattacharyya coefficient lies in `[1/2, 1]`. -/
theorem kappaW_bounds {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hz₀ : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    (1 / 2 : ℝ) ≤ W.kappaW ∧ W.kappaW ≤ 1 := by
  let M := max (W.momentA (1 / 3)) (W.momentA (2 / 3))
  have hM : 0 < M := (momentA_third_pos W hz₀).trans_le (le_max_left _ _)
  have hA : W.momentA (1 / 3) ≤ W.zCoeff ^ (2 / 3 : ℝ) := by
    unfold BinaryDMC.momentA BinaryDMC.zCoeff
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring]
    exact sum_tilted_le_affinity_rpow W.P0 W.P1 W.P0_nonneg W.P1_nonneg W.P0_sum
  have hB : W.momentA (2 / 3) ≤ W.zCoeff ^ (2 / 3 : ℝ) := by
    unfold BinaryDMC.momentA BinaryDMC.zCoeff
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by ring]
    calc
      _ = ∑ y, W.P1 y ^ (2 / 3 : ℝ) * W.P0 y ^ (1 / 3 : ℝ) :=
        Finset.sum_congr rfl fun y _ => mul_comm _ _
      _ ≤ (∑ y, Real.sqrt (W.P1 y * W.P0 y)) ^ (2 / 3 : ℝ) :=
        sum_tilted_le_affinity_rpow W.P1 W.P0 W.P1_nonneg W.P0_nonneg W.P1_sum
      _ = _ := by
        have hsum : (∑ y, Real.sqrt (W.P1 y * W.P0 y)) =
            ∑ y, Real.sqrt (W.P0 y * W.P1 y) :=
          Finset.sum_congr rfl fun y _ => congrArg Real.sqrt (mul_comm _ _)
        rw [hsum]
  have hB₀ : 0 ≤ W.momentA (2 / 3) := by
    unfold BinaryDMC.momentA
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (Real.rpow_nonneg (W.P0_nonneg y) _) (Real.rpow_nonneg (W.P1_nonneg y) _)
  have hUpper : M ≤ W.zCoeff ^ (2 / 3 : ℝ) := max_le hA hB
  have hLower : W.zCoeff ≤ M := by
    apply (sq_le_sq₀ hz₀.le hM.le).mp
    rw [pow_two M]
    exact (zCoeff_sq_le_tilted_moments W).trans
      (mul_le_mul (le_max_left _ _) (le_max_right _ _) hB₀ hM.le)
  have hlogUpper := log2_le_log2 hM hUpper
  have hlogLower := log2_le_log2 hz₀ hLower
  rw [log2_rpow hz₀] at hlogUpper
  have hb : 0 < 2 * bParam W.zCoeff := mul_pos (by norm_num) (bParam_pos hz₀ hz₁)
  have ha₀ : 1 / 3 ≤ W.aW := by
    change (1 / 3 : ℝ) ≤ -log2 M / (2 * bParam W.zCoeff)
    rw [le_div_iff₀ hb, bParam]
    linarith
  have ha₁ : W.aW ≤ 1 / 2 := by
    change -log2 M / (2 * bParam W.zCoeff) ≤ (1 / 2 : ℝ)
    rw [div_le_iff₀ hb, bParam]
    linarith
  unfold BinaryDMC.kappaW
  exact ⟨by linarith, by linarith⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``biso_momentA_third_le_bsc, ``kappaW_le_kappaBSC, ``bscDMC_zCoeff,
      ``bscDMC_momentA_third_eq, ``bscDMC_kappaW_eq_kappaBSC, ``kappaW_bounds] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
