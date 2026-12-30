import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCovering
import Lean.Util.CollectAxioms

/-! A soft-covering estimate for nonnegative likelihood ratios, including zero ratios. -/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open DirtyPaperWiretapCapacity (books expectedTV soft_covering_bound)

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem clipped_ratio_le {x s t : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    x - min x (Real.exp t) ≤ Real.exp (-s * t) * x ^ (1 + s) := by
  rcases le_total x (Real.exp t) with h | h
  · rw [min_eq_left h, sub_self]
    positivity
  rw [min_eq_right h]
  apply (sub_le_self _ (Real.exp_nonneg _)).trans
  have hpow : Real.exp (t * s) ≤ x ^ s := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_nonneg _) h hs
  have hfactor : 1 ≤ Real.exp (-s * t) * x ^ s := by
    calc
      1 = Real.exp (-s * t) * Real.exp (t * s) := by
        rw [← Real.exp_add, show -s * t + t * s = 0 by ring, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
  calc
    x ≤ x * (Real.exp (-s * t) * x ^ s) := le_mul_of_one_le_right hx hfactor
    _ = _ := by
      rw [Real.rpow_add ((Real.exp_pos _).trans_le h) 1 s, Real.rpow_one]
      ring

/-- The likelihood ratio may vanish. A moment above order one controls the clipped tail
in the total-variation soft-covering bound. -/
theorem expectedTV_le_power_moment {m : ℕ} (hm : 0 < m) {L : V × U → ℝ}
    (hL : Measurable L) (h0 : ∀ p, 0 ≤ L p)
    (hint : ∀ y, Integrable (fun x => L (y, x)) μ)
    (hmean : ∀ y, (∫ x, L (y, x) ∂μ) = 1) {s : ℝ} (hs : 0 ≤ s)
    (hmoment : Integrable (fun p => L p ^ (1 + s)) (ν.prod μ)) (t : ℝ) :
    expectedTV μ ν m L ≤ Real.exp (-s * t) * (∫ p, L p ^ (1 + s) ∂ν.prod μ) +
      Real.sqrt (Real.exp t / m) / 2 := by
  let Z := fun p => min (L p) (Real.exp t)
  have hZ : Measurable Z := hL.min measurable_const
  have hLj : Integrable L (ν.prod μ) := by
    apply (integrable_prod_iff hL.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hint, ?_⟩
    simp_rw [Real.norm_of_nonneg (h0 _), hmean]
    exact integrable_const _
  have hZj : Integrable Z (ν.prod μ) := by
    apply hLj.mono' hZ.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun p => ?_
    change ‖min (L p) (Real.exp t)‖ ≤ L p
    rw [Real.norm_of_nonneg (le_min (h0 p) (Real.exp_nonneg _))]
    exact min_le_left _ _
  have hbound := soft_covering_bound (μ := μ) (ν := ν) hm hL hint hmean hZ
    (fun p => le_min (h0 p) (Real.exp_nonneg _)) (fun _ => min_le_right _ _)
    (fun _ => min_le_left _ _) (Real.exp_nonneg t)
  refine hbound.trans (add_le_add ?_ le_rfl)
  rw [← integral_const_mul]
  exact integral_mono (hLj.sub hZj) (hmoment.const_mul _)
    (fun p => clipped_ratio_le (t := t) (h0 p) hs)

/-- Independent block likelihood ratios multiply, including when a coordinate ratio
is zero. Their power moment is the product of the coordinate power moments. -/
theorem block_power_moment (n : ℕ) {L : V × U → ℝ} (h0 : ∀ p, 0 ≤ L p) (a : ℝ)
    (hint : Integrable (fun p => L p ^ a) (ν.prod μ)) :
    Integrable (fun p : (Fin n → V) × (Fin n → U) => (∏ i, L (p.1 i, p.2 i)) ^ a)
        ((books ν n).prod (books μ n)) ∧
      (∫ p : (Fin n → V) × (Fin n → U), (∏ i, L (p.1 i, p.2 i)) ^ a
        ∂(books ν n).prod (books μ n)) = (∫ p, L p ^ a ∂ν.prod μ) ^ n := by
  have hen := measurePreserving_arrowProdEquivProdArrow V U (Fin n) (fun _ => ν) (fun _ => μ)
  unfold books
  rw [← hen.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), ← hen.integral_comp']
  change Integrable (fun w : Fin n → V × U => (∏ i, L (w i)) ^ a) _ ∧
    (∫ w : Fin n → V × U, (∏ i, L (w i)) ^ a ∂Measure.pi (fun _ => ν.prod μ)) = _
  have hpow (w : Fin n → V × U) (indices : Finset (Fin n)) :
      (∏ i ∈ indices, L (w i)) ^ a = ∏ i ∈ indices, L (w i) ^ a := by
    classical
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert i indices hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.mul_rpow (h0 (w i)) (Finset.prod_nonneg fun j _ => h0 (w j)), ih]
  simp_rw [hpow]
  refine ⟨Integrable.fintype_prod (f := fun _ p => L p ^ a) (fun _ => hint), ?_⟩
  rw [integral_fintype_prod_eq_pow (fun p => L p ^ a), Fintype.card_fin]

/-- A strict rate gap above a one-letter likelihood-ratio moment gives exponential
soft covering for independent blocks. The statement allows zero likelihood ratios. -/
theorem iid_expectedTV_le_power_gap {L : V × U → ℝ}
    (hL : Measurable L) (h0 : ∀ p, 0 ≤ L p)
    (hint : ∀ y, Integrable (fun x => L (y, x)) μ)
    (hmean : ∀ y, (∫ x, L (y, x) ∂μ) = 1) {s a t R : ℝ}
    (hs : 0 < s) (ha : a < t) (ht : t < R) (hR : 0 < R)
    (hmoment : Integrable (fun p => L p ^ (1 + s)) (ν.prod μ))
    (hbound : (∫ p, L p ^ (1 + s) ∂ν.prod μ) ≤ Real.exp (s * a)) :
    ∃ β : ℝ, 0 < β ∧ ∀ n : ℕ, expectedTV (books μ n) (books ν n)
      ⌊Real.exp ((n : ℝ) * R)⌋₊ (fun p => ∏ i, L (p.1 i, p.2 i)) ≤
        2 * Real.exp (-(n : ℝ) * β) := by
  let β := min (s * (t - a)) ((R - t) / 2)
  refine ⟨β, lt_min (mul_pos hs (sub_pos.mpr ha)) (half_pos (sub_pos.mpr ht)), ?_⟩
  intro n
  let ratio : (Fin n → V) × (Fin n → U) → ℝ := fun p => ∏ i, L (p.1 i, p.2 i)
  let count := ⌊Real.exp ((n : ℝ) * R)⌋₊
  have hcount : 1 ≤ count := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) hR.le))
  have hrow (y : Fin n → V) : Integrable (fun x => ratio (y, x)) (books μ n) := by
    exact Integrable.fintype_prod (f := fun i x => L (y i, x)) (fun i => hint (y i))
  have hnorm (y : Fin n → V) : (∫ x, ratio (y, x) ∂books μ n) = 1 := by
    change (∫ x : Fin n → U, ∏ i, L (y i, x i) ∂Measure.pi (fun _ => μ)) = 1
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => U) (fun i x => L (y i, x))]
    simp [hmean]
  obtain ⟨hblock, heq⟩ := block_power_moment n h0 (1 + s) hmoment
  have hTV := expectedTV_le_power_moment hcount (L := ratio)
    (by unfold ratio; fun_prop) (fun p => Finset.prod_nonneg fun i _ => h0 _)
    hrow hnorm hs.le hblock ((n : ℝ) * t)
  have htail : Real.exp (-s * ((n : ℝ) * t)) *
      (∫ p, ratio p ^ (1 + s) ∂(books ν n).prod (books μ n)) ≤
        Real.exp (-(n : ℝ) * (s * (t - a))) := by
    rw [show (∫ p, ratio p ^ (1 + s) ∂(books ν n).prod (books μ n)) = _ from heq]
    have hnn : 0 ≤ ∫ p, L p ^ (1 + s) ∂ν.prod μ :=
      integral_nonneg fun p => Real.rpow_nonneg (h0 p) _
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hbound n) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  have hcard : (1 : ℝ) ≤ (count : ℝ) := by exact_mod_cast hcount
  have hfloor : Real.exp ((n : ℝ) * R) ≤ 2 * count := by
    have h := Nat.lt_floor_add_one (Real.exp ((n : ℝ) * R))
    change _ < (count : ℝ) + 1 at h
    linarith
  have hsample : Real.sqrt (Real.exp ((n : ℝ) * t) / count) / 2 ≤
      Real.exp (-(n : ℝ) * ((R - t) / 2)) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ (show 0 < (count : ℝ) by linarith)).mpr ?_⟩
    have hm : (Real.exp (-(n : ℝ) * ((R - t) / 2))) ^ 2 *
        Real.exp ((n : ℝ) * R) = Real.exp ((n : ℝ) * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [← hm]
    nlinarith only [mul_le_mul_of_nonneg_left hfloor
      (sq_nonneg (Real.exp (-(n : ℝ) * ((R - t) / 2)))),
      mul_nonneg (show 0 ≤ (count : ℝ) by linarith)
        (sq_nonneg (Real.exp (-(n : ℝ) * ((R - t) / 2))))]
  refine hTV.trans ((add_le_add htail hsample).trans ?_)
  rw [two_mul]
  exact add_le_add
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_left _ _) (by simp)))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_right _ _) (by simp)))

open Lean in
run_cmd do
  for decl in [``expectedTV_le_power_moment, ``block_power_moment,
      ``iid_expectedTV_le_power_gap] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
