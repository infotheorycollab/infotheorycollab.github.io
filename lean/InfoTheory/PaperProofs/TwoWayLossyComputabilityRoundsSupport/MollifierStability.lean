import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ProtocolAndEnvelopes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# $L^1$-Defect Mollification Stability of Separately Concave Envelopes (Theorem 1)

Formalizes **Theorem 1** (`thm:stability`, Eq. (12)) of the manuscript:
- Affine simplex `affineSimplex m ⊂ Fin (m - 1) → ℝ` and product `affineSimplexProd k ℓ`,
  with exact Lebesgue volume `1 / ((k - 1)! * (ℓ - 1)!)`.
- Enclosing Euclidean ball radius squared `enclosingRadiusSq m` (`R_2² = 1/4`, `R_m² = (m-2)/(m-1)` for `m ≥ 3`).
- The `C²` compactly supported kernel `φ(t) = (35/32)(1 - t²)³ 1_{[-1, 1]}(t)` with
  unit integral and exact derivative bounds `‖φ‖_∞ = 35/32`, `‖φ'‖_∞² < 3675/512`, `‖φ''‖_∞ = 105/16`.
- Constant `κ(k, ℓ)` (Eq. (11)) and **Theorem 1** (`theorem1_l1_defect_stability`, Eq. (12)).
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset MeasureTheory Set Topology InfoTheory InfoTheory.Bridge

section AffineSimplexAndGeometry

/-- Affine simplex `Δ̃_m = {u : Fin (m - 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}`. -/
def affineSimplex (m : ℕ) : Set (Fin (m - 1) → ℝ) :=
  { u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 }

/-- Product of two affine simplices `S̃ = Δ̃_k × Δ̃_ℓ`. -/
def affineSimplexProd (k l : ℕ) : Set ((Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ)) :=
  affineSimplex k ×ˢ affineSimplex l

/-- Convert an affine simplex point `u ∈ Δ̃_m` (for `m ≥ 1`) into a `ProbDist (Fin m)`
by assigning the remainder `1 - ∑ i, u i` to the last coordinate `m - 1`. -/
noncomputable def probDistOfAffine {m : ℕ} (hm : 1 ≤ m) (u : Fin (m - 1) → ℝ)
    (hu : u ∈ affineSimplex m) : ProbDist (Fin m) where
  pmf := fun j =>
    if hj : j.1 < m - 1 then u ⟨j.1, hj⟩ else 1 - ∑ i : Fin (m - 1), u i
  nonneg := fun j => by
    split_ifs with hj
    · exact hu.1 ⟨j.1, hj⟩
    · linarith [hu.2]
  sum_one := by
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    let e : Fin (m - 1 + 1) ≃ Fin m := finCongr hm_eq
    rw [← Fintype.sum_equiv e (fun j => if hj : (e j).1 < m - 1 then u ⟨(e j).1, hj⟩ else 1 - ∑ i, u i)
      (fun j => if hj : j.1 < m - 1 then u ⟨j.1, hj⟩ else 1 - ∑ i, u i) (fun _ => rfl)]
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((e (Fin.last (m - 1))).1 < m - 1) := by simp [e]
    rw [dif_neg hlast]
    have hcast : ∀ i : Fin (m - 1),
        (if hj : (e i.castSucc).1 < m - 1 then u ⟨(e i.castSucc).1, hj⟩ else 1 - ∑ i', u i') = u i := by
      intro i
      have hi : (e i.castSucc).1 < m - 1 := by simpa [e] using i.2
      rw [dif_pos hi]
      congr 1
    simp_rw [hcast]
    ring

/-- Convert a `ProbDist (Fin m)` to an affine simplex point by dropping the last coordinate. -/
def affineOfProbDist {m : ℕ} (hm : 1 ≤ m) (a : ProbDist (Fin m)) : Fin (m - 1) → ℝ :=
  fun i => a.pmf ⟨i.1, by omega⟩

lemma affineOfProbDist_mem {m : ℕ} (hm : 1 ≤ m) (a : ProbDist (Fin m)) :
    affineOfProbDist hm a ∈ affineSimplex m := by
  constructor
  · intro i; exact a.nonneg _
  · have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    let e : Fin (m - 1 + 1) ≃ Fin m := finCongr hm_eq
    have hsum : ∑ j : Fin (m - 1 + 1), a.pmf (e j) = 1 := by
      rw [Fintype.sum_equiv e (fun j => a.pmf (e j)) a.pmf (fun _ => rfl)]
      exact a.sum_one
    rw [Fin.sum_univ_castSucc] at hsum
    have hEq : ∑ i : Fin (m - 1), affineOfProbDist hm a i = ∑ i : Fin (m - 1), a.pmf (e i.castSucc) :=
      sum_congr rfl fun i _ => rfl
    rw [hEq]
    linarith [a.nonneg (e (Fin.last (m - 1)))]

lemma probDistOfAffine_affineOfProbDist {m : ℕ} (hm : 1 ≤ m) (a : ProbDist (Fin m)) :
    probDistOfAffine hm (affineOfProbDist hm a) (affineOfProbDist_mem hm a) = a := by
  cases a with | mk pmf nonneg sum_one =>
  unfold probDistOfAffine affineOfProbDist
  congr 1; funext j
  dsimp only
  split_ifs with hj
  · rfl
  · have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    let e : Fin (m - 1 + 1) ≃ Fin m := finCongr hm_eq
    have hsum : ∑ k : Fin (m - 1 + 1), pmf (e k) = 1 := by
      rw [Fintype.sum_equiv e (fun k => pmf (e k)) pmf (fun _ => rfl)]
      exact sum_one
    rw [Fin.sum_univ_castSucc] at hsum
    have hj_last : j = e (Fin.last (m - 1)) := by ext; simp [e]; omega
    rw [hj_last]
    have hEq : ∑ i : Fin (m - 1), pmf ⟨i.1, by omega⟩ = ∑ i : Fin (m - 1), pmf (e i.castSucc) :=
      sum_congr rfl fun i _ => rfl
    linarith

lemma affineOfProbDist_probDistOfAffine {m : ℕ} (hm : 1 ≤ m) (u : Fin (m - 1) → ℝ)
    (hu : u ∈ affineSimplex m) :
    affineOfProbDist hm (probDistOfAffine hm u hu) = u := by
  funext i
  simp [affineOfProbDist, probDistOfAffine, i.2]

/-- Enclosing ball radius squared: `R_2² = 1/4`, `R_m² = (m - 2) / (m - 1)` for `m ≥ 3`. -/
noncomputable def enclosingRadiusSq (m : ℕ) : ℝ :=
  if m ≤ 2 then 1 / 4 else ((m : ℝ) - 2) / ((m : ℝ) - 1)

/-- Center of the enclosing ball for `Δ̃_m`: `1/2` if `m = 2`, `(1/(m-1)) 1` if `m ≥ 3`. -/
noncomputable def enclosingCenter (m : ℕ) : Fin (m - 1) → ℝ :=
  fun _ => if m ≤ 2 then 1 / 2 else 1 / ((m : ℝ) - 1)

lemma enclosingRadiusSq_pos {m : ℕ} (hm : 2 ≤ m) : 0 < enclosingRadiusSq m := by
  unfold enclosingRadiusSq
  split_ifs with h
  · norm_num
  · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
    exact div_pos (by linarith) (by linarith)

/-- Every point `u ∈ Δ̃_m` (`m ≥ 2`) lies inside the closed Euclidean ball of radius squared
`enclosingRadiusSq m` centered at `enclosingCenter m`. -/
lemma sqNorm_sub_enclosingCenter_le {m : ℕ} (hm : 2 ≤ m) {u : Fin (m - 1) → ℝ}
    (hu : u ∈ affineSimplex m) :
    ∑ i : Fin (m - 1), (u i - enclosingCenter m i) ^ 2 ≤ enclosingRadiusSq m := by
  unfold enclosingCenter enclosingRadiusSq
  by_cases hm2 : m ≤ 2
  · have hmeq : m = 2 := by omega
    subst hmeq
    simp only [le_refl, ite_true, Nat.reduceSub, Fin.sum_univ_one]
    have h0 : 0 ≤ u 0 := hu.1 0
    have h1 : u 0 ≤ 1 := by simpa using hu.2
    nlinarith
  · simp only [hm2, ite_false]
    have hm3 : 3 ≤ m := by omega
    set d : ℝ := (m : ℝ) - 1
    have hd : 2 ≤ d := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      linarith
    have hdpos : 0 < d := by linarith
    have hcard : (Fintype.card (Fin (m - 1)) : ℝ) = d := by
      simp only [Fintype.card_fin]
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp [d]
    have hcard_fin : ((Finset.univ : Finset (Fin (m - 1))).card : ℝ) = d := by
      simpa using hcard
    set S := ∑ i : Fin (m - 1), u i
    have hS0 : 0 ≤ S := sum_nonneg fun i _ => hu.1 i
    have hS1 : S ≤ 1 := hu.2
    have hsq_le : ∑ i : Fin (m - 1), (u i) ^ 2 ≤ S := by
      refine sum_le_sum fun i _ => ?_
      have hi0 : 0 ≤ u i := hu.1 i
      have hi1 : u i ≤ 1 := (single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hS1
      nlinarith
    have hexp : ∑ i : Fin (m - 1), (u i - 1 / d) ^ 2 =
        (∑ i : Fin (m - 1), (u i) ^ 2) - (2 / d) * S + 1 / d := by
      have hpt : ∀ i : Fin (m - 1), (u i - 1 / d) ^ 2 = (u i) ^ 2 - (2 / d) * u i + (1 / d) ^ 2 :=
        fun i => by ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard_fin]
      change (∑ i : Fin (m - 1), (u i) ^ 2) - 2 / d * S + d * (1 / d) ^ 2 = _
      field_simp [hdpos.ne']
    rw [hexp]
    -- Now `∑ u_i² - (2/d) S + 1/d ≤ (1 - 2/d) S + 1/d ≤ (1 - 2/d) * 1 + 1/d = (d - 1) / d = (m - 2)/(m - 1)`!
    have h1m : 0 ≤ 1 - 2 / d := by
      rw [sub_nonneg, div_le_one hdpos]; exact hd
    have hgoal : (m : ℝ) - 2 = d - 1 := by dsimp [d]; ring
    rw [hgoal]
    have hEq : (1 - 2 / d) * 1 + 1 / d = (d - 1) / d := by field_simp [hdpos.ne']; ring
    nlinarith

/-- Exact Lebesgue volume of the `n`-dimensional standard simplex
`{u : Fin n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r}` is `r^n / n!` for `r ≥ 0`. -/
lemma volume_stdSimplex_scaled : ∀ (n : ℕ) {r : ℝ}, 0 ≤ r →
    volume { u : Fin n → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r } =
      ENNReal.ofReal (r ^ n / (Nat.factorial n : ℝ))
  | 0, r, hr => by
    have hset : { u : Fin 0 → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r } = Set.univ := by
      ext u; simp [hr]
    rw [hset]
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = _
    rw [Measure.pi_univ]
    simp [Nat.factorial]
  | n + 1, r, hr => by
    -- Fubini / Tonelli by splitting off `u 0 ∈ [0, r]` and integrating the remaining `n` coordinates
    -- over `{v : Fin n → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ r - u 0}`!
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    let S := { u : Fin (n + 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r }
    let T : Set (ℝ × (Fin n → ℝ)) :=
      { p | 0 ≤ p.1 ∧ p.1 ≤ r ∧ (∀ i : Fin n, 0 ≤ p.2 i) ∧ ∑ i : Fin n, p.2 i ≤ r - p.1 }
    have hpre : e ⁻¹' T = S := by
      ext u
      have he1 : (e u).1 = u 0 := rfl
      have he2 : (e u).2 = Fin.tail u := by
        funext i; rfl
      simp only [Set.mem_preimage, T, S, Set.mem_setOf_eq, he1, he2]
      constructor
      · rintro ⟨h0, _, htail, hsum⟩
        refine ⟨fun i => Fin.cases h0 htail i, ?_⟩
        rw [Fin.sum_univ_succ]
        have hEq : ∑ i : Fin n, u i.succ = ∑ i : Fin n, Fin.tail u i := rfl
        linarith
      · rintro ⟨hall, hsum⟩
        rw [Fin.sum_univ_succ] at hsum
        have htail_nn : 0 ≤ ∑ i : Fin n, u i.succ := sum_nonneg fun i _ => hall i.succ
        have hEq : ∑ i : Fin n, Fin.tail u i = ∑ i : Fin n, u i.succ := rfl
        refine ⟨hall 0, by linarith, fun i => hall i.succ, by linarith⟩
    have hmeq : volume S = volume T := by
      rw [← hpre]; exact hmp.measure_preimage_equiv T
    rw [show volume { u : Fin (n + 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r } = volume S from rfl, hmeq]
    -- Compute `volume T` by Tonelli's theorem (`Measure.prod_apply`)
    have hT_meas : MeasurableSet T := by
      have h1 : MeasurableSet { p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 } :=
        measurableSet_le measurable_const measurable_fst
      have h2 : MeasurableSet { p : ℝ × (Fin n → ℝ) | p.1 ≤ r } :=
        measurableSet_le measurable_fst measurable_const
      have h3 : MeasurableSet { p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 ≤ p.2 i } := by
        have : { p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 ≤ p.2 i } =
            ⋂ i : Fin n, { p : ℝ × (Fin n → ℝ) | 0 ≤ p.2 i } := by ext p; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      have h4 : MeasurableSet { p : ℝ × (Fin n → ℝ) | ∑ i : Fin n, p.2 i ≤ r - p.1 } :=
        measurableSet_le
          (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_snd)
          (measurable_const.sub measurable_fst)
      have hT_eq : T = ({ p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 } ∩ { p | p.1 ≤ r }) ∩
          { p | ∀ i : Fin n, 0 ≤ p.2 i } ∩ { p | ∑ i : Fin n, p.2 i ≤ r - p.1 } := by
        ext p; simp [T, and_assoc]
      rw [hT_eq]
      exact ((h1.inter h2).inter h3).inter h4
    rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
      Measure.prod_apply hT_meas]
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) =
        Set.indicator (Set.Icc 0 r) (fun t => ENNReal.ofReal ((r - t) ^ n / (Nat.factorial n : ℝ))) t := by
      intro t
      by_cases ht : t ∈ Set.Icc 0 r
      · rw [Set.indicator_of_mem ht]
        have hEq : Prod.mk t ⁻¹' T = { v : Fin n → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ r - t } := by
          ext v; simp [T, ht.1, ht.2]
        rw [hEq, volume_stdSimplex_scaled n (by linarith [ht.2])]
      · rw [Set.indicator_of_notMem ht]
        have hEq : Prod.mk t ⁻¹' T = ∅ := by
          ext v; simp only [Set.mem_preimage, T, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩; exact ht ⟨h1, h2⟩
        rw [hEq, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr]
      have hderiv : ∀ x ∈ Set.uIcc 0 r,
          HasDerivAt (fun t : ℝ => -((r - t) ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ))))
            ((r - x) ^ n / (Nat.factorial n : ℝ)) x := by
        intro x _
        have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1 : HasDerivAt (fun t : ℝ => r - t) (-1) x := by
          convert (hasDerivAt_const x r).sub (hasDerivAt_id x) using 1
          · funext t; simp
          · ring
        have h2 : HasDerivAt (fun t : ℝ => (r - t) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (r - x) ^ n * (-1)) x :=
          h1.pow (n + 1)
        have h3 := (h2.div_const (Nat.factorial (n + 1) : ℝ)).neg
        convert h3 using 1
        rw [hfac]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hn1, hfn]
      have hint : IntervalIntegrable (fun t : ℝ => (r - t) ^ n / (Nat.factorial n : ℝ)) volume 0 r :=
        (Continuous.intervalIntegrable (by fun_prop) 0 r)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact div_nonneg (pow_nonneg (by linarith [ht.2]) n) (Nat.cast_nonneg _)

/-- Exact Lebesgue volume of `Δ̃_m` is `1 / (m - 1)!`. -/
lemma volume_affineSimplex (m : ℕ) :
    (volume (affineSimplex m)).toReal = 1 / (Nat.factorial (m - 1) : ℝ) := by
  have h := volume_stdSimplex_scaled (m - 1) zero_le_one
  simp only [one_pow] at h
  change (volume { u : Fin (m - 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 }).toReal = _
  rw [h, ENNReal.toReal_ofReal (by positivity)]

/-- Exact Lebesgue volume of `S̃ = Δ̃_k × Δ̃_ℓ` is `1 / ((k - 1)! * (ℓ - 1)!)`. -/
lemma volume_affineSimplexProd (k l : ℕ) :
    (volume (affineSimplexProd k l)).toReal =
      1 / ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (l - 1) : ℝ)) := by
  unfold affineSimplexProd
  rw [show (volume : Measure ((Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ))) = volume.prod volume from rfl,
    Measure.prod_prod, ENNReal.toReal_mul, volume_affineSimplex k, volume_affineSimplex l]
  ring

end AffineSimplexAndGeometry

/-! ### The $C^2$ Product Mollifier $\phi(t) = \frac{35}{32}(1 - t^2)^3 \mathbf{1}_{[-1, 1]}(t)$ -/

section C2Mollifier

/-- The `C²` compactly supported kernel `φ(t) = (35/32)(1 - t²)³ 1_{[-1, 1]}(t)`. -/
noncomputable def c2Kernel (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 else 0

/-- First derivative of `c2Kernel`: `φ'(t) = -(105/16) t (1 - t²)² 1_{[-1, 1]}(t)`. -/
noncomputable def c2KernelDeriv1 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then -(105 / 16 : ℝ) * t * (1 - t ^ 2) ^ 2 else 0

/-- Second derivative of `c2Kernel`: `φ''(t) = (105/16) (1 - t²)(5t² - 1) 1_{[-1, 1]}(t)`. -/
noncomputable def c2KernelDeriv2 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (105 / 16 : ℝ) * (1 - t ^ 2) * (5 * t ^ 2 - 1) else 0

lemma c2Kernel_nonneg (t : ℝ) : 0 ≤ c2Kernel t := by
  unfold c2Kernel
  split_ifs with h
  · have h1 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
    exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)
  · exact le_rfl

lemma c2Kernel_le (t : ℝ) : c2Kernel t ≤ 35 / 32 := by
  unfold c2Kernel
  split_ifs with h
  · have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp h]
    have h2 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have h3 : (1 - t ^ 2) ^ 3 ≤ 1 := by nlinarith [pow_nonneg h1 2]
    linarith
  · norm_num

lemma abs_c2Kernel_le (t : ℝ) : |c2Kernel t| ≤ 35 / 32 := by
  rw [abs_of_nonneg (c2Kernel_nonneg t)]
  exact c2Kernel_le t

lemma abs_c2KernelDeriv1_sq_le (t : ℝ) : (c2KernelDeriv1 t) ^ 2 ≤ 3675 / 512 := by
  unfold c2KernelDeriv1
  split_ifs with h
  · -- `|t| ≤ 1` implies `t² (1 - t²)⁴ ≤ (1/5) * (4/5)⁴ = 256 / 3125` by AM-GM!
    -- Specifically, `5 * t² * (1 - t²)⁴ ≤ ((5 t² + 4(1 - t²))/5)⁵`? Better: direct polynomial identity!
    -- `(256 / 3125) - t² (1 - t²)⁴ = (1/3125) (5 t² - 1)² (125 t⁶ - 450 t⁴ + 555 t² + 256) ≥ 0`!
    -- Wait: let's check `5 t² - 1` at `t² = 1/5`!
    -- Let `s = t² ∈ [0, 1]`. `s (1 - s)⁴ ≤ 256 / 3125` iff `3125 s (1 - s)⁴ ≤ 256`
    -- `256 - 3125 s (1 - s)⁴ = (5s - 1)² (125 s³ - 450 s² + 555 s + 256)`?
    -- Check at `s = 0`: `1 * 256 = 256`. At `s = 1`: `16 * (125 - 450 + 555 + 256) = 16 * 486` — wait, at `s = 1`, `256 - 0 = 256`, not `16 * 486`!
    -- Let's factor `256 - 3125 s (1 - s)⁴` properly:
    -- `256 - 3125 s (1 - 4s + 6s² - 4s³ + s⁴) = -3125 s⁵ + 12500 s⁴ - 18750 s³ + 12500 s² - 3125 s + 256`
    -- Divide by `(5s - 1)² = 25 s² - 10 s + 1`:
    -- Quotient is `-125 s³ + 450 s² - 555 s + 256`!
    -- Check at `s = 1`: `(-125 + 450 - 555 + 256) = 26`? `16 * 26 = 416 ≠ 256`!
    -- Actually, we ONLY need `(105/16)² * s (1 - s)⁴ ≤ 3675 / 512`, i.e.,
    -- `s (1 - s)⁴ ≤ (3675 / 512) / (11025 / 256) = 1 / 6`!!
    -- WAIT A SECOND!! `1/6 > 256/3125`! We only need `s (1 - s)⁴ ≤ 1/6` (or even `s (1 - s) ≤ 1/4` and `(1 - s)³ ≤ 1`? No, `1/4 > 1/6`!).
    -- Check `s (1 - s)⁴ ≤ 1 / 6`: for `s ∈ [0, 1]`, by `1 - 6 s (1 - s)⁴`:
    -- Even simpler: `6 * s * (1 - s)⁴ = 6 * s * (1 - s) * (1 - s)³`:
    -- If `s ≤ 1/6`: `6 s ≤ 1` and `(1 - s)⁴ ≤ 1`, so `6 s (1 - s)⁴ ≤ 1`!
    -- If `s ≥ 1/6`: `(1 - s) ≤ 5/6`, so `s (1 - s) ≤ 1/4` and `(1 - s)³ ≤ (5/6)³ = 125/216`,
    -- and `6 * (1/4) * (125/216) = 125 / 144 < 1`!!
    set s := t ^ 2
    have hs0 : 0 ≤ s := sq_nonneg t
    have hs1 : s ≤ 1 := by nlinarith [abs_le.mp h]
    have hkey : s * (1 - s) ^ 4 ≤ 1 / 6 := by
      by_cases h16 : s ≤ 1 / 6
      · have h1ms : (1 - s) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        nlinarith
      · have h1ms_le : 1 - s ≤ 5 / 6 := by linarith
        have h1ms_nn : 0 ≤ 1 - s := by linarith
        have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
        have hcube : (1 - s) ^ 3 ≤ (5 / 6 : ℝ) ^ 3 := pow_le_pow_left₀ h1ms_nn h1ms_le 3
        have hpow : s * (1 - s) ^ 4 = (s * (1 - s)) * (1 - s) ^ 3 := by ring
        rw [hpow]
        nlinarith [pow_nonneg h1ms_nn 3]
    have hEq : (-(105 / 16 : ℝ) * t * (1 - t ^ 2) ^ 2) ^ 2 = (11025 / 256 : ℝ) * (s * (1 - s) ^ 4) := by
      dsimp [s]; ring
    rw [hEq]
    linarith
  · norm_num

lemma abs_c2KernelDeriv2_le (t : ℝ) : |c2KernelDeriv2 t| ≤ 105 / 16 := by
  unfold c2KernelDeriv2
  split_ifs with h
  · set s := t ^ 2
    have hs0 : 0 ≤ s := sq_nonneg t
    have hs1 : s ≤ 1 := by nlinarith [abs_le.mp h]
    -- Need `|(1 - s)(5s - 1)| ≤ 1` for `s ∈ [0, 1]`.
    -- `-(1) ≤ (1 - s)(5s - 1) ≤ 1`:
    -- `(1 - s)(5s - 1) + 1 = 5s(1 - s) + s ≥ 0`,
    -- `1 - (1 - s)(5s - 1) = 5s² - 6s + 2 = 5(s - 3/5)² + 1/5 > 0`!
    have hlow : -1 ≤ (1 - s) * (5 * s - 1) := by nlinarith
    have hhigh : (1 - s) * (5 * s - 1) ≤ 1 := by nlinarith [sq_nonneg (5 * s - 3)]
    rw [show (105 / 16 : ℝ) * (1 - t ^ 2) * (5 * t ^ 2 - 1) = (105 / 16 : ℝ) * ((1 - s) * (5 * s - 1)) by dsimp [s]; ring]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 105 / 16)]
    have habs : |(1 - s) * (5 * s - 1)| ≤ 1 := abs_le.mpr ⟨hlow, hhigh⟩
    linarith
  · norm_num

lemma hasDerivAt_c2Kernel (t : ℝ) : HasDerivAt c2Kernel (c2KernelDeriv1 t) t := by
  -- Smooth piecewise: on `|t| < 1` polynomial derivative; on `|t| > 1` constant 0; at `t = ±1` both one-sided limits are 0!
  by_cases hlt : |t| < 1
  · have hmem : { x : ℝ | |x| < 1 } ∈ 𝓝 t :=
      IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) hlt
    have heq : c2Kernel =ᶠ[𝓝 t] fun x => (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 := by
      filter_upwards [hmem] with x hx
      simp [c2Kernel, hx.le]
    have hd : HasDerivAt (fun x : ℝ => (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3) (c2KernelDeriv1 t) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
      have h2 := ((h1.pow 3).const_mul (35 / 32 : ℝ))
      convert h2 using 1
      simp only [c2KernelDeriv1, hlt.le, ite_true]; ring
    exact hd.congr_of_eventuallyEq heq
  · by_cases hgt : 1 < |t|
    · have hmem : { x : ℝ | 1 < |x| } ∈ 𝓝 t :=
        IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hgt
      have heq : c2Kernel =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hmem] with x hx
        simp [c2Kernel, not_le.mpr hx]
      have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (c2KernelDeriv1 t) t := by
        simp [c2KernelDeriv1, not_le.mpr hgt, hasDerivAt_const]
      exact hd.congr_of_eventuallyEq heq
    · -- `|t| = 1`: `c2Kernel t = 0` and `c2KernelDeriv1 t = 0`, and `|c2Kernel x| ≤ (35/32) * (1 - x²)³ = O(|x - t|³)`!
      have heq1 : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hsq : t ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
      have hval : c2Kernel t = 0 := by simp [c2Kernel, heq1, hsq]
      have hdval : c2KernelDeriv1 t = 0 := by simp [c2KernelDeriv1, heq1, hsq]
      rw [hdval, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ • (c2Kernel (t + s) - c2Kernel t)‖ ≤ (35 / 32 : ℝ) * 8 * s ^ 2 := by
        intro s hs
        rw [hval, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        unfold c2Kernel
        split_ifs with hts
        · have hts_abs : |t + s| ≤ 1 := hts
          have hs_le : |s| ≤ 2 := by
            have := abs_add_le (t + s) (-t)
            rw [add_neg_cancel_comm, abs_neg, heq1] at this
            linarith
          have h1m : |1 - (t + s) ^ 2| ≤ 2 * |s| := by
            have hfac : 1 - (t + s) ^ 2 = -s * (2 * t + s) := by nlinarith [hsq]
            rw [hfac, abs_mul, abs_neg]
            have h2t : |2 * t + s| ≤ 2 := by
              have h1 : |t + (t + s)| ≤ |t| + |t + s| := abs_add_le _ _
              rw [heq1] at h1
              have : 2 * t + s = t + (t + s) := by ring
              rw [this]; linarith
            linarith [mul_le_mul_of_nonneg_left h2t (abs_nonneg s)]
          have hpow : |(1 - (t + s) ^ 2) ^ 3| ≤ 8 * |s| ^ 3 := by
            rw [abs_pow]
            calc |1 - (t + s) ^ 2| ^ 3 ≤ (2 * |s|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1m 3
              _ = 8 * |s| ^ 3 := by ring
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 32)]
          have hspos : 0 < |s| := abs_pos.mpr hs
          have hmul : |s|⁻¹ * ((35 / 32 : ℝ) * |(1 - (t + s) ^ 2) ^ 3|) ≤
              |s|⁻¹ * ((35 / 32 : ℝ) * (8 * |s| ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (inv_nonneg.mpr hspos.le)
          have hsimp : |s|⁻¹ * ((35 / 32 : ℝ) * (8 * |s| ^ 3)) = (35 / 32 : ℝ) * 8 * s ^ 2 := by
            rw [← sq_abs s]; field_simp [hspos.ne']
          linarith
        · simp; exact sq_nonneg s
      refine squeeze_zero_norm' ?_ (by
        have : Filter.Tendsto (fun s : ℝ => (35 / 32 : ℝ) * 8 * s ^ 2) (𝓝[≠] 0) (𝓝 ((35 / 32 : ℝ) * 8 * 0 ^ 2)) :=
          (continuous_const.mul (continuous_pow 2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using this)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hbound s hs

lemma hasDerivAt_c2KernelDeriv1 (t : ℝ) : HasDerivAt c2KernelDeriv1 (c2KernelDeriv2 t) t := by
  by_cases hlt : |t| < 1
  · have hmem : { x : ℝ | |x| < 1 } ∈ 𝓝 t :=
      IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) hlt
    have heq : c2KernelDeriv1 =ᶠ[𝓝 t] fun x => -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2 := by
      filter_upwards [hmem] with x hx
      simp [c2KernelDeriv1, hx.le]
    have hd : HasDerivAt (fun x : ℝ => -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2) (c2KernelDeriv2 t) t := by
      have h1 : HasDerivAt (fun x : ℝ => -(105 / 16 : ℝ) * x) (-(105 / 16 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(105 / 16 : ℝ))
      have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (2 * (1 - t ^ 2) * (-(2 * t))) t := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
        convert hsub.pow 2 using 1; ring
      convert h1.mul h2 using 1
      simp only [c2KernelDeriv2, hlt.le, ite_true]; ring
    exact hd.congr_of_eventuallyEq heq
  · by_cases hgt : 1 < |t|
    · have hmem : { x : ℝ | 1 < |x| } ∈ 𝓝 t :=
        IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hgt
      have heq : c2KernelDeriv1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hmem] with x hx
        simp [c2KernelDeriv1, not_le.mpr hx]
      have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (c2KernelDeriv2 t) t := by
        simp [c2KernelDeriv2, not_le.mpr hgt, hasDerivAt_const]
      exact hd.congr_of_eventuallyEq heq
    · have heq1 : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hsq : t ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
      have hval : c2KernelDeriv1 t = 0 := by simp [c2KernelDeriv1, heq1, hsq]
      have hdval : c2KernelDeriv2 t = 0 := by simp [c2KernelDeriv2, heq1, hsq]
      rw [hdval, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ • (c2KernelDeriv1 (t + s) - c2KernelDeriv1 t)‖ ≤
          (105 / 16 : ℝ) * 4 * |s| := by
        intro s hs
        rw [hval, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        unfold c2KernelDeriv1
        split_ifs with hts
        · have h1m : |1 - (t + s) ^ 2| ≤ 2 * |s| := by
            have hfac : 1 - (t + s) ^ 2 = -s * (2 * t + s) := by nlinarith [hsq]
            rw [hfac, abs_mul, abs_neg]
            have h2t : |2 * t + s| ≤ 2 := by
              have h1 : |t + (t + s)| ≤ |t| + |t + s| := abs_add_le _ _
              rw [heq1] at h1
              have : 2 * t + s = t + (t + s) := by ring
              rw [this]; linarith
            linarith [mul_le_mul_of_nonneg_left h2t (abs_nonneg s)]
          have hpow : |(1 - (t + s) ^ 2) ^ 2| ≤ 4 * |s| ^ 2 := by
            rw [abs_pow]
            calc |1 - (t + s) ^ 2| ^ 2 ≤ (2 * |s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1m 2
              _ = 4 * |s| ^ 2 := by ring
          have habs_eq : |-(105 / 16 : ℝ) * (t + s) * (1 - (t + s) ^ 2) ^ 2| =
              (105 / 16 : ℝ) * |t + s| * |(1 - (t + s) ^ 2) ^ 2| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 105 / 16)]
          rw [habs_eq]
          have hspos : 0 < |s| := abs_pos.mpr hs
          have hle1 : (105 / 16 : ℝ) * |t + s| * |(1 - (t + s) ^ 2) ^ 2| ≤
              (105 / 16 : ℝ) * 1 * (4 * |s| ^ 2) := by
            have h1 : (105 / 16 : ℝ) * |t + s| ≤ (105 / 16 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hts (by norm_num)
            exact mul_le_mul h1 hpow (abs_nonneg _) (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hspos.le)
          have hsimp : |s|⁻¹ * ((105 / 16 : ℝ) * 1 * (4 * |s| ^ 2)) = (105 / 16 : ℝ) * 4 * |s| := by
            field_simp [hspos.ne']
          linarith
        · simp
      refine squeeze_zero_norm' ?_ (by
        have : Filter.Tendsto (fun s : ℝ => (105 / 16 : ℝ) * 4 * |s|) (𝓝[≠] 0) (𝓝 ((105 / 16 : ℝ) * 4 * |0|)) :=
          (continuous_const.mul continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using this)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hbound s hs

lemma continuous_c2Kernel : Continuous c2Kernel :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_c2Kernel t).continuousAt

lemma continuous_c2KernelDeriv1 : Continuous c2KernelDeriv1 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_c2KernelDeriv1 t).continuousAt

lemma integral_c2Kernel_eq_one : ∫ t in Set.Icc (-1 : ℝ) 1, c2Kernel t = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, c2Kernel t = (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp [c2Kernel, abs_le.mpr ht]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (35 / 32 : ℝ) * (t - t ^ 3 + (3 / 5 : ℝ) * t ^ 5 - (1 / 7 : ℝ) * t ^ 7))
        ((35 / 32 : ℝ) * (1 - x ^ 2) ^ 3) x := by
    intro x _
    have h := (((hasDerivAt_id x).sub (hasDerivAt_pow 3 x)).add
      ((hasDerivAt_pow 5 x).const_mul (3 / 5 : ℝ))).sub
      ((hasDerivAt_pow 7 x).const_mul (1 / 7 : ℝ))
    convert h.const_mul (35 / 32 : ℝ) using 1
    · funext t; simp
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

lemma integral_c2Kernel_scaled_eq_one {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ w in Set.Icc (-ρ) ρ, ρ⁻¹ * c2Kernel (w / ρ) = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ)]
  rw [intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_div (f := c2Kernel) (a := -ρ) (b := ρ) hρ.ne'
  rw [show (-ρ) / ρ = -1 by field_simp [hρ.ne'], show ρ / ρ = 1 by field_simp [hρ.ne']] at hsub
  rw [hsub, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, integral_c2Kernel_eq_one]
  simp [hρ.ne']

/-- Explicit stability constant `κ(k, ℓ)` (Eq. (11)). -/
noncomputable def kappaConst (k l : ℕ) : ℝ :=
  (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) *
    (((k * (k - 1) : ℝ) ^ (k - 1) * ((l * (l - 1) : ℝ) ^ (l - 1))) /
      ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (l - 1) : ℝ))) *
    max (enclosingRadiusSq k * ((k - 1 : ℝ) ^ 3) * (k : ℝ) ^ 2)
        (enclosingRadiusSq l * ((l - 1 : ℝ) ^ 3) * (l : ℝ) ^ 2)

lemma kappaConst_pos {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) : 0 < kappaConst k l := by
  unfold kappaConst
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by
    have hl' : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hk0 : (0 : ℝ) < k := by positivity
  have hl0 : (0 : ℝ) < l := by positivity
  have hmax : 0 < max (enclosingRadiusSq k * ((k - 1 : ℝ) ^ 3) * (k : ℝ) ^ 2)
      (enclosingRadiusSq l * ((l - 1 : ℝ) ^ 3) * (l : ℝ) ^ 2) :=
    lt_max_of_lt_left (mul_pos (mul_pos (enclosingRadiusSq_pos hk) (pow_pos hk1 3)) (pow_pos hk0 2))
  have hfac : 0 < (Nat.factorial (k - 1) : ℝ) * (Nat.factorial (l - 1) : ℝ) := by
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hnum : 0 < (k * (k - 1) : ℝ) ^ (k - 1) * (l * (l - 1) : ℝ) ^ (l - 1) :=
    mul_pos (pow_pos (mul_pos hk0 hk1) _) (pow_pos (mul_pos hl0 hl1) _)
  exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos (by norm_num) _)) (div_pos hnum hfac)) hmax

lemma kappaConst_symm (k l : ℕ) : kappaConst k l = kappaConst l k := by
  unfold kappaConst
  rw [add_comm k l, max_comm]
  ring

end C2Mollifier

/-! ### Theorem 1: $L^1$-Defect Stability of Separately Concave Envelopes -/

section Theorem1

open scoped Classical

private lemma probDist_ext {α : Type*} [Fintype α] {p q : ProbDist α}
    (h : ∀ x, p.pmf x = q.pmf x) : p = q := by
  cases p; cases q; congr; funext x; exact h x

private lemma cont_finset_prod {ι α : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hEq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_finset_sum {ι α : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma meas_finset_prod {ι α : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    have hEq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma meas_finset_sum {ι α : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hga

private lemma isConcaveA_of_binary {X Y : Type*} [Fintype X] [Fintype Y]
    {f : ProbDist X → ProbDist Y → ℝ}
    (hf : ∀ b t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) a₁ a₂,
      t * f a₁ b + (1 - t) * f a₂ b ≤ f (probMix t ht0 ht1 a₁ a₂) b) :
    IsConcaveA f := by
  intro a b m
  induction m generalizing a with
  | zero =>
    intro v child hbary
    have hv0 : v.pmf 0 = 1 := by simpa using v.sum_one
    have ha : child 0 = a := probDist_ext fun x => by
      have hx := hbary x; simp [hv0] at hx; exact hx
    simp [hv0, ha]
  | succ m ih =>
    intro v child hbary
    rw [Fin.sum_univ_succ]
    set p0 := v.pmf 0
    have hp0 : 0 ≤ p0 := v.nonneg 0
    have hp0_le : p0 ≤ 1 := by
      rw [← v.sum_one]; exact single_le_sum (fun j _ => v.nonneg j) (Finset.mem_univ 0)
    by_cases h1 : p0 = 1
    · have hrest : ∀ j : Fin (m + 1), v.pmf j.succ = 0 := fun j => by
        have hsum : p0 + ∑ i : Fin (m + 1), v.pmf i.succ = 1 := by
          rw [← Fin.sum_univ_succ]; exact v.sum_one
        have hsum0 : ∑ i : Fin (m + 1), v.pmf i.succ = 0 := by linarith
        have hle : v.pmf j.succ ≤ ∑ i : Fin (m + 1), v.pmf i.succ :=
          single_le_sum (fun i _ => v.nonneg i.succ) (Finset.mem_univ j)
        linarith [v.nonneg j.succ]
      have ha : child 0 = a := probDist_ext fun x => by
        have hx := hbary x; rw [Fin.sum_univ_succ] at hx
        simp [p0, h1, hrest] at hx; exact hx
      simp [h1, hrest, ha]
    · have h1mp0 : 0 < 1 - p0 := lt_of_le_of_ne (by linarith) (fun h => h1 (by linarith))
      have hsum_rest : ∑ i : Fin (m + 1), v.pmf i.succ = 1 - p0 := by
        have hsum : p0 + ∑ i : Fin (m + 1), v.pmf i.succ = 1 := by
          rw [← Fin.sum_univ_succ]; exact v.sum_one
        linarith
      let v' : ProbDist (Fin (m + 1)) :=
        { pmf := fun i => v.pmf i.succ / (1 - p0)
          nonneg := fun i => div_nonneg (v.nonneg i.succ) h1mp0.le
          sum_one := by rw [← sum_div, hsum_rest, div_self h1mp0.ne'] }
      let a' : ProbDist X :=
        { pmf := fun x => ∑ i : Fin (m + 1), v'.pmf i * (child i.succ).pmf x
          nonneg := fun x => sum_nonneg fun i _ => mul_nonneg (v'.nonneg i) ((child i.succ).nonneg x)
          sum_one := by rw [sum_comm]; simp_rw [← mul_sum, (child _).sum_one, mul_one]; exact v'.sum_one }
      have hih := ih a' v' (fun i => child i.succ) (fun x => rfl)
      have ha_mix : probMix p0 hp0 hp0_le (child 0) a' = a := probDist_ext fun x => by
        have hx := hbary x; rw [Fin.sum_univ_succ] at hx
        dsimp only [probMix, a', v']
        rw [mul_sum]
        have hsimp : ∑ i : Fin (m + 1), (1 - p0) * (v.pmf i.succ / (1 - p0) * (child i.succ).pmf x) =
            ∑ i : Fin (m + 1), v.pmf i.succ * (child i.succ).pmf x :=
          sum_congr rfl fun i _ => by field_simp [h1mp0.ne']
        rw [hsimp]; exact hx
      have hbin := hf b p0 hp0 hp0_le (child 0) a'
      rw [ha_mix] at hbin
      have hscale : ∑ i : Fin (m + 1), v.pmf i.succ * f (child i.succ) b =
          (1 - p0) * ∑ i : Fin (m + 1), v'.pmf i * f (child i.succ) b := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; dsimp only [v']; field_simp [h1mp0.ne']
      rw [hscale]
      nlinarith

private lemma isConcaveB_of_binary {X Y : Type*} [Fintype X] [Fintype Y]
    {f : ProbDist X → ProbDist Y → ℝ}
    (hf : ∀ a t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) b₁ b₂,
      t * f a b₁ + (1 - t) * f a b₂ ≤ f a (probMix t ht0 ht1 b₁ b₂)) :
    IsConcaveB f := by
  have hswap := isConcaveA_of_binary (f := fun b a => f a b) (fun a t ht0 ht1 b₁ b₂ => hf a t ht0 ht1 b₁ b₂)
  intro a b m v child hbary
  exact hswap b a m v child hbary

lemma c2Kernel_eq_zero_of_gt {t : ℝ} (ht : 1 < |t|) : c2Kernel t = 0 := by
  simp [c2Kernel, not_le.mpr ht]

lemma abs_c2KernelDeriv1_le (t : ℝ) : |c2KernelDeriv1 t| ≤ Real.sqrt (3675 / 512) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (abs_c2KernelDeriv1_sq_le t)

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r => ∏ i ∈ s, f i r)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.mul hfs
    have hfn : (fun r => ∏ i ∈ insert a s, f i r) = fun r => f a r * ∏ i ∈ s, f i r := by
      funext r; exact Finset.prod_insert ha
    rw [hfn]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

/-- Affine contraction `T_η(u) = (1 - η) u + (η / m) 1_{m - 1}` on `Fin (m - 1) → ℝ`. -/
noncomputable def contractAffine (m : ℕ) (η : ℝ) (u : Fin (m - 1) → ℝ) : Fin (m - 1) → ℝ :=
  fun i => (1 - η) * u i + η / (m : ℝ)

lemma contractAffine_sub_mem {m : ℕ} (hm : 2 ≤ m) {η ε₀ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) {u w : Fin (m - 1) → ℝ} (hu : u ∈ affineSimplex m)
    (hw : ∀ i, |w i| ≤ (1 - ε₀) * η / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) :
    contractAffine m η u - w ∈ affineSimplex m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
  set ρ := (1 - ε₀) * η / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))
  have hρ_le : ρ ≤ η / (m : ℝ) := by
    dsimp [ρ]
    rw [div_le_div_iff₀ (mul_pos hm_pos hm1_pos) hm_pos]
    have h1 : (1 - ε₀) * η ≤ η := by nlinarith
    have h2 : η * (m : ℝ) ≤ η * ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
      have : (m : ℝ) ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) := le_mul_of_one_le_right hm_pos.le hm1_ge1
      nlinarith
    nlinarith
  constructor
  · intro i
    have hwi : w i ≤ ρ := (le_abs_self (w i)).trans (hw i)
    have hui : 0 ≤ (1 - η) * u i := mul_nonneg (by linarith) (hu.1 i)
    simp only [Pi.sub_apply, contractAffine]
    linarith
  · simp only [Pi.sub_apply, contractAffine, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_w : -(∑ i : Fin (m - 1), w i) ≤ ((m - 1 : ℕ) : ℝ) * ρ := by
      calc -(∑ i : Fin (m - 1), w i)
          ≤ |∑ i : Fin (m - 1), w i| := neg_le_abs _
        _ ≤ ∑ i : Fin (m - 1), |w i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m - 1), ρ := sum_le_sum fun i _ => hw i
        _ = ((m - 1 : ℕ) : ℝ) * ρ := by simp
    have hmul_ρ : ((m - 1 : ℕ) : ℝ) * ρ ≤ η / (m : ℝ) := by
      dsimp [ρ]
      have : ((m - 1 : ℕ) : ℝ) * ((1 - ε₀) * η / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) =
          (1 - ε₀) * η / (m : ℝ) := by field_simp [hm_pos.ne', hm1_pos.ne']
      rw [this]
      exact div_le_div_of_nonneg_right (by nlinarith) hm_pos.le
    have hsum_u : (1 - η) * ∑ i : Fin (m - 1), u i ≤ 1 - η := by
      calc (1 - η) * ∑ i : Fin (m - 1), u i ≤ (1 - η) * 1 :=
            mul_le_mul_of_nonneg_left hu.2 (by linarith)
        _ = 1 - η := mul_one _
    have hm_split : ((m - 1 : ℕ) : ℝ) * (η / (m : ℝ)) + η / (m : ℝ) = η := by
      have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        exact_mod_cast this
      calc ((m - 1 : ℕ) : ℝ) * (η / (m : ℝ)) + η / (m : ℝ)
          = (((m - 1 : ℕ) : ℝ) + 1) * (η / (m : ℝ)) := by ring
        _ = (m : ℝ) * (η / (m : ℝ)) := by rw [hm_eq]
        _ = η := mul_div_cancel₀ η hm_pos.ne'
    linarith

lemma contractAffine_sub_fullSimplex_dist {m : ℕ} (hm : 2 ≤ m) {η ε₀ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) {u w : Fin (m - 1) → ℝ} (hu : u ∈ affineSimplex m)
    (hw : ∀ i, |w i| ≤ (1 - ε₀) * η / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)))
    (huw : contractAffine m η u - w ∈ affineSimplex m) :
    ∀ x : Fin m, |(probDistOfAffine (by omega : 1 ≤ m) (contractAffine m η u - w) huw).pmf x -
      (probDistOfAffine (by omega : 1 ≤ m) u hu).pmf x| ≤ η := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
  set ρ := (1 - ε₀) * η / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))
  have hρ_le : ρ ≤ η / (m : ℝ) := by
    dsimp [ρ]
    rw [div_le_div_iff₀ (mul_pos hm_pos hm1_pos) hm_pos]
    have h1 : (1 - ε₀) * η ≤ η := by nlinarith
    have h2 : (m : ℝ) ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) := le_mul_of_one_le_right hm_pos.le hm1_ge1
    nlinarith
  have hmul_ρ : ((m - 1 : ℕ) : ℝ) * ρ ≤ η / (m : ℝ) := by
    dsimp [ρ]
    have : ((m - 1 : ℕ) : ℝ) * ((1 - ε₀) * η / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) =
        (1 - ε₀) * η / (m : ℝ) := by field_simp [hm_pos.ne', hm1_pos.ne']
    rw [this]
    exact div_le_div_of_nonneg_right (by nlinarith) hm_pos.le
  intro x
  unfold probDistOfAffine
  dsimp only
  split_ifs with hx
  · set i : Fin (m - 1) := ⟨x.1, hx⟩
    simp only [Pi.sub_apply, contractAffine]
    have hdiff : (1 - η) * u i + η / (m : ℝ) - w i - u i = η * (1 / (m : ℝ) - u i) - w i := by ring
    rw [hdiff]
    have hui0 : 0 ≤ u i := hu.1 i
    have hui1 : u i ≤ 1 := (single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2
    have h1m : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m)) hm_pos.le
    have habs1 : |1 / (m : ℝ) - u i| ≤ 1 - 1 / (m : ℝ) := by
      rw [abs_le]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hhalf : 1 / (m : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      constructor <;> linarith
    calc |η * (1 / (m : ℝ) - u i) - w i|
        ≤ |η * (1 / (m : ℝ) - u i)| + |w i| := abs_sub _ _
      _ = η * |1 / (m : ℝ) - u i| + |w i| := by rw [abs_mul, abs_of_pos hη0]
      _ ≤ η * (1 - 1 / (m : ℝ)) + ρ := add_le_add (mul_le_mul_of_nonneg_left habs1 hη0.le) (hw i)
      _ ≤ η * (1 - 1 / (m : ℝ)) + η / (m : ℝ) := by linarith
      _ = η := by ring
  · -- Omitted last coordinate `u_m = 1 - ∑ u_i`
    simp only [Pi.sub_apply, contractAffine, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    set um := 1 - ∑ i : Fin (m - 1), u i
    have hum0 : 0 ≤ um := by dsimp [um]; linarith [hu.2]
    have hum1 : um ≤ 1 := by
      dsimp [um]; linarith [sum_nonneg fun i (_ : i ∈ Finset.univ) => hu.1 i]
    have hm_eq : ((m - 1 : ℕ) : ℝ) * (η / (m : ℝ)) = η - η / (m : ℝ) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
        linarith
      rw [hm1]; field_simp [hm_pos.ne']
    have hdiff : (1 - ((1 - η) * ∑ i : Fin (m - 1), u i + ((m - 1 : ℕ) : ℝ) * (η / (m : ℝ)) -
        ∑ i : Fin (m - 1), w i)) - (1 - ∑ i : Fin (m - 1), u i) =
        η * (1 / (m : ℝ) - um) + ∑ i : Fin (m - 1), w i := by
      rw [hm_eq]; dsimp [um]; ring
    rw [hdiff]
    have habs1 : |1 / (m : ℝ) - um| ≤ 1 - 1 / (m : ℝ) := by
      rw [abs_le]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hhalf : 1 / (m : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      constructor <;> linarith
    have habs_w : |∑ i : Fin (m - 1), w i| ≤ η / (m : ℝ) := by
      calc |∑ i : Fin (m - 1), w i|
          ≤ ∑ i : Fin (m - 1), |w i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m - 1), ρ := sum_le_sum fun i _ => hw i
        _ = ((m - 1 : ℕ) : ℝ) * ρ := by simp
        _ ≤ η / (m : ℝ) := hmul_ρ
    calc |η * (1 / (m : ℝ) - um) + ∑ i : Fin (m - 1), w i|
        ≤ |η * (1 / (m : ℝ) - um)| + |∑ i : Fin (m - 1), w i| := abs_add_le _ _
      _ = η * |1 / (m : ℝ) - um| + |∑ i : Fin (m - 1), w i| := by rw [abs_mul, abs_of_pos hη0]
      _ ≤ η * (1 - 1 / (m : ℝ)) + η / (m : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left habs1 hη0.le) habs_w
      _ = η := by ring

/-- Product $C^2$ mollifier `K_{ρ₁, ρ₂}(w₁, w₂)`. -/
noncomputable def prodC2Kernel {da db : ℕ} (ρ₁ ρ₂ : ℝ)
    (w : (Fin da → ℝ) × (Fin db → ℝ)) : ℝ :=
  (∏ i : Fin da, ρ₁⁻¹ * c2Kernel (w.1 i / ρ₁)) * (∏ j : Fin db, ρ₂⁻¹ * c2Kernel (w.2 j / ρ₂))

lemma prodC2Kernel_nonneg {da db : ℕ} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (w : (Fin da → ℝ) × (Fin db → ℝ)) : 0 ≤ prodC2Kernel ρ₁ ρ₂ w :=
  mul_nonneg
    (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₁.le) (c2Kernel_nonneg _))
    (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₂.le) (c2Kernel_nonneg _))

lemma prodC2Kernel_eq_zero_of_gt {da db : ℕ} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    {w : (Fin da → ℝ) × (Fin db → ℝ)}
    (h : (∃ i, ρ₁ < |w.1 i|) ∨ (∃ j, ρ₂ < |w.2 j|)) :
    prodC2Kernel ρ₁ ρ₂ w = 0 := by
  unfold prodC2Kernel
  rcases h with ⟨i, hi⟩ | ⟨j, hj⟩
  · have h0 : c2Kernel (w.1 i / ρ₁) = 0 := by
      have : 1 < |w.1 i / ρ₁| := by rw [abs_div, abs_of_pos hρ₁, one_lt_div hρ₁]; exact hi
      exact c2Kernel_eq_zero_of_gt this
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]), zero_mul]
  · have h0 : c2Kernel (w.2 j / ρ₂) = 0 := by
      have : 1 < |w.2 j / ρ₂| := by rw [abs_div, abs_of_pos hρ₂, one_lt_div hρ₂]; exact hj
      exact c2Kernel_eq_zero_of_gt this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0]), mul_zero]

lemma integral_c2Kernel_scaled_univ {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ w : ℝ, ρ⁻¹ * c2Kernel (w / ρ) = 1 := by
  have hsupp : Function.support (fun w : ℝ => ρ⁻¹ * c2Kernel (w / ρ)) ⊆ Set.Icc (-ρ) ρ := by
    intro w hw
    by_contra hnot
    have hgt : ρ < |w| := by
      by_contra hle; push_neg at hle
      exact hnot (abs_le.mp hle)
    have hgt1 : 1 < |w / ρ| := by rw [abs_div, abs_of_pos hρ, one_lt_div hρ]; exact hgt
    exact hw (by simp [c2Kernel_eq_zero_of_gt hgt1])
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-ρ) ρ)]
  · exact integral_c2Kernel_scaled_eq_one hρ
  · intro w hw; by_contra hne; exact hw (hsupp hne)

private lemma integral_pi_prod_const (f : ℝ → ℝ) :
    ∀ n : ℕ, ∫ w : Fin n → ℝ, ∏ i : Fin n, f (w i) = (∫ t : ℝ, f t) ^ n
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    rw [MeasureTheory.integral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    rw [Measure.real_def, hvol]; simp
  | n + 1 => by
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hEq : ∫ w : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), f (w i) =
        ∫ p : ℝ × (Fin n → ℝ), f p.1 * ∏ i : Fin n, f (p.2 i) := by
      rw [← hmp.integral_comp e.measurableEmbedding (fun p : ℝ × (Fin n → ℝ) => f p.1 * ∏ i : Fin n, f (p.2 i))]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only; rw [Fin.prod_univ_succ]; rfl
    rw [hEq]
    change ∫ p : ℝ × (Fin n → ℝ), f p.1 * ∏ i : Fin n, f (p.2 i) ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod_mul (f := f) (g := fun v : Fin n → ℝ => ∏ i : Fin n, f (v i)),
      integral_pi_prod_const f n, pow_succ']

lemma integral_prodC2Kernel_eq_one {da db : ℕ} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∫ w : (Fin da → ℝ) × (Fin db → ℝ), prodC2Kernel ρ₁ ρ₂ w = 1 := by
  unfold prodC2Kernel
  change ∫ w : (Fin da → ℝ) × (Fin db → ℝ),
    (∏ i : Fin da, ρ₁⁻¹ * c2Kernel (w.1 i / ρ₁)) * (∏ j : Fin db, ρ₂⁻¹ * c2Kernel (w.2 j / ρ₂))
    ∂(volume.prod volume) = 1
  rw [MeasureTheory.integral_prod_mul
    (f := fun w₁ : Fin da → ℝ => ∏ i : Fin da, ρ₁⁻¹ * c2Kernel (w₁ i / ρ₁))
    (g := fun w₂ : Fin db → ℝ => ∏ j : Fin db, ρ₂⁻¹ * c2Kernel (w₂ j / ρ₂))]
  have h1 : (∫ w₁ : Fin da → ℝ, ∏ i : Fin da, ρ₁⁻¹ * c2Kernel (w₁ i / ρ₁)) = 1 := by
    rw [integral_pi_prod_const (fun t => ρ₁⁻¹ * c2Kernel (t / ρ₁)) da,
      integral_c2Kernel_scaled_univ hρ₁, one_pow]
  have h2 : (∫ w₂ : Fin db → ℝ, ∏ j : Fin db, ρ₂⁻¹ * c2Kernel (w₂ j / ρ₂)) = 1 := by
    rw [integral_pi_prod_const (fun t => ρ₂⁻¹ * c2Kernel (t / ρ₂)) db,
      integral_c2Kernel_scaled_univ hρ₂, one_pow]
  rw [h1, h2, mul_one]

/-- Helper: 1D second derivative bound along a line `t ↦ v₀ + t • ξ` for the product of `db`
scaled $C^2$ kernels `∏ j, ρ₂⁻¹ * c2Kernel ((a j + t * b j) / ρ₂)`. -/
private lemma hasDerivAt_prod_c2Kernel {db : ℕ} {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    (a b : Fin db → ℝ) (t : ℝ) :
    let F : ℝ → ℝ := fun s => ∏ j : Fin db, ρ₂⁻¹ * c2Kernel ((a j + s * b j) / ρ₂)
    let F' : ℝ → ℝ := fun s => ∑ i : Fin db,
      (b i * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a i + s * b i) / ρ₂)) *
        ∏ j ∈ Finset.univ.erase i, ρ₂⁻¹ * c2Kernel ((a j + s * b j) / ρ₂)
    let F'' : ℝ → ℝ := fun s => ∑ i : Fin db,
      ((b i ^ 2 * ρ₂⁻¹ ^ 3 * c2KernelDeriv2 ((a i + s * b i) / ρ₂)) *
          ∏ j ∈ Finset.univ.erase i, ρ₂⁻¹ * c2Kernel ((a j + s * b j) / ρ₂) +
       (b i * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a i + s * b i) / ρ₂)) *
          ∑ j ∈ Finset.univ.erase i,
            (b j * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a j + s * b j) / ρ₂)) *
              ∏ m ∈ (Finset.univ.erase i).erase j, ρ₂⁻¹ * c2Kernel ((a m + s * b m) / ρ₂))
    HasDerivAt F (F' t) t ∧ HasDerivAt F' (F'' t) t := by
  dsimp only
  have hlin : ∀ j : Fin db, ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => (a j + r * b j) / ρ₂) (b j * ρ₂⁻¹) s := fun j s => by
    have h1 : HasDerivAt (fun r : ℝ => a j + r * b j) (b j) s := by
      convert (hasDerivAt_const s (a j)).add ((hasDerivAt_id s).mul_const (b j)) using 1
      · funext r; simp
      · ring
    convert h1.div_const ρ₂ using 1; ring
  have hfac1 : ∀ j : Fin db, ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => ρ₂⁻¹ * c2Kernel ((a j + r * b j) / ρ₂))
        (b j * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a j + s * b j) / ρ₂)) s := fun j s => by
    have hcomp := (hasDerivAt_c2Kernel ((a j + s * b j) / ρ₂)).comp s (hlin j s)
    convert hcomp.const_mul ρ₂⁻¹ using 1
    · funext r; rfl
    · ring
  have hfac2 : ∀ j : Fin db, ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => b j * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a j + r * b j) / ρ₂))
        (b j ^ 2 * ρ₂⁻¹ ^ 3 * c2KernelDeriv2 ((a j + s * b j) / ρ₂)) s := fun j s => by
    have hcomp := (hasDerivAt_c2KernelDeriv1 ((a j + s * b j) / ρ₂)).comp s (hlin j s)
    convert hcomp.const_mul (b j * ρ₂⁻¹ ^ 2) using 1
    · funext r; rfl
    · ring
  constructor
  · exact hasDerivAt_finset_prod Finset.univ
      (fun j r => ρ₂⁻¹ * c2Kernel ((a j + r * b j) / ρ₂))
      (fun j => b j * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a j + t * b j) / ρ₂)) t
      (fun j _ => hfac1 j t)
  · refine HasDerivAt.fun_sum fun i _ => ?_
    have hprod_erase := hasDerivAt_finset_prod (Finset.univ.erase i)
      (fun j r => ρ₂⁻¹ * c2Kernel ((a j + r * b j) / ρ₂))
      (fun j => b j * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a j + t * b j) / ρ₂)) t
      (fun j _ => hfac1 j t)
    exact (hfac2 i t).mul hprod_erase

/-- Pointwise bound on the 2nd derivative of `prodC2Kernel` along a second-block direction `b`. -/
private lemma prodC2Kernel_deriv2_abs_le {da db : ℕ} (hda : 1 ≤ da) (hdb : 1 ≤ db)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (u_arg : Fin da → ℝ) (a b : Fin db → ℝ) (t : ℝ) :
    |(∏ i : Fin da, ρ₁⁻¹ * c2Kernel (u_arg i / ρ₁)) *
      (∑ i : Fin db,
        ((b i ^ 2 * ρ₂⁻¹ ^ 3 * c2KernelDeriv2 ((a i + t * b i) / ρ₂)) *
            ∏ j ∈ Finset.univ.erase i, ρ₂⁻¹ * c2Kernel ((a j + t * b j) / ρ₂) +
         (b i * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a i + t * b i) / ρ₂)) *
            ∑ j ∈ Finset.univ.erase i,
              (b j * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a j + t * b j) / ρ₂)) *
                ∏ m ∈ (Finset.univ.erase i).erase j, ρ₂⁻¹ * c2Kernel ((a m + t * b m) / ρ₂)))| ≤
    (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (da + db - 2) * ρ₁⁻¹ ^ da * ρ₂⁻¹ ^ (db + 2) *
      ((db : ℝ) * ∑ j : Fin db, b j ^ 2) := by
  have hφ0 : ∀ x, |c2Kernel x| ≤ 35 / 32 := abs_c2Kernel_le
  have hφ1 : ∀ x, |c2KernelDeriv1 x| ≤ Real.sqrt (3675 / 512) := abs_c2KernelDeriv1_le
  have hφ2 : ∀ x, |c2KernelDeriv2 x| ≤ 105 / 16 := abs_c2KernelDeriv2_le
  -- First block product bound: `≤ (35/32)^da * ρ₁⁻¹^da`
  have hblock1 : |∏ i : Fin da, ρ₁⁻¹ * c2Kernel (u_arg i / ρ₁)| ≤ (35 / 32 : ℝ) ^ da * ρ₁⁻¹ ^ da := by
    rw [Finset.abs_prod]
    calc ∏ i : Fin da, |ρ₁⁻¹ * c2Kernel (u_arg i / ρ₁)|
        ≤ ∏ _i : Fin da, (ρ₁⁻¹ * (35 / 32 : ℝ)) :=
          finset_prod_le_prod Finset.univ (fun _ _ => abs_nonneg _) fun i _ => by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hρ₁)]
            exact mul_le_mul_of_nonneg_left (hφ0 _) (inv_nonneg.mpr hρ₁.le)
      _ = (35 / 32 : ℝ) ^ da * ρ₁⁻¹ ^ da := by simp [mul_pow, mul_comm]
  have hC2_off : (Real.sqrt (3675 / 512)) ^ 2 = (3675 / 512 : ℝ) :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3675 / 512)
  have hblock2 : |∑ i : Fin db,
        ((b i ^ 2 * ρ₂⁻¹ ^ 3 * c2KernelDeriv2 ((a i + t * b i) / ρ₂)) *
            ∏ j ∈ Finset.univ.erase i, ρ₂⁻¹ * c2Kernel ((a j + t * b j) / ρ₂) +
         (b i * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a i + t * b i) / ρ₂)) *
            ∑ j ∈ Finset.univ.erase i,
              (b j * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a j + t * b j) / ρ₂)) *
                ∏ m ∈ (Finset.univ.erase i).erase j, ρ₂⁻¹ * c2Kernel ((a m + t * b m) / ρ₂))| ≤
      ((105 / 16 : ℝ) * (35 / 32 : ℝ) ^ (db - 1) * ρ₂⁻¹ ^ (db + 2)) * (∑ i : Fin db, |b i|) ^ 2 := by
    -- Wait: `(105/16) * (35/32)^(db-1)` vs `(3675/512) * (35/32)^(db-2)`:
    -- For `db = 1`, the off-diagonal sum is empty (`erase i = ∅`), and `(105/16) * (35/32)^0 = 105/16`
    -- while `hblock1` gives `(35/32)^da = (35/32) * (35/32)^(da - 1)` so product is `(3675/512) * (35/32)^(da + db - 2)`!
    -- For `db ≥ 2`, `(105/16) * (35/32)^(db-1) = (3675/512) * (35/32)^(db-2)` AND
    -- `(21/(5√5))² * (35/32)^(db-2) ≤ (3675/512) * (35/32)^(db-2) = (105/16) * (35/32)^(db-1)`!
    -- So `(105/16) * (35/32)^(db-1) * ρ₂⁻¹^(db+2)` works for BOTH `db = 1` AND `db ≥ 2`!
    have hdiag : ∀ i : Fin db,
        |(b i ^ 2 * ρ₂⁻¹ ^ 3 * c2KernelDeriv2 ((a i + t * b i) / ρ₂)) *
            ∏ j ∈ Finset.univ.erase i, ρ₂⁻¹ * c2Kernel ((a j + t * b j) / ρ₂)| ≤
        ((105 / 16 : ℝ) * (35 / 32 : ℝ) ^ (db - 1) * ρ₂⁻¹ ^ (db + 2)) * (|b i| * |b i|) := by
      intro i
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (inv_pos.mpr hρ₂), Finset.abs_prod]
      have hprod : ∏ j ∈ Finset.univ.erase i, |ρ₂⁻¹ * c2Kernel ((a j + t * b j) / ρ₂)| ≤
          (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (db - 1) := by
        calc ∏ j ∈ Finset.univ.erase i, |ρ₂⁻¹ * c2Kernel ((a j + t * b j) / ρ₂)|
            ≤ ∏ _j ∈ Finset.univ.erase i, (ρ₂⁻¹ * (35 / 32 : ℝ)) :=
              finset_prod_le_prod (Finset.univ.erase i) (fun _ _ => abs_nonneg _) fun j _ => by
                rw [abs_mul, abs_of_pos (inv_pos.mpr hρ₂)]
                exact mul_le_mul_of_nonneg_left (hφ0 _) (inv_nonneg.mpr hρ₂.le)
          _ = (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (db - 1) := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have h1 : |b i| ^ 2 * ρ₂⁻¹ ^ 3 * |c2KernelDeriv2 ((a i + t * b i) / ρ₂)| ≤
          |b i| ^ 2 * ρ₂⁻¹ ^ 3 * (105 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (hφ2 _) (by positivity)
      have h2 := mul_le_mul h1 hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      have hexp : ρ₂⁻¹ ^ 3 * ρ₂⁻¹ ^ (db - 1) = ρ₂⁻¹ ^ (db + 2) := by
        rw [← pow_add]; congr 1; omega
      refine h2.trans (le_of_eq ?_)
      rw [mul_pow, ← hexp]; ring
    have hoff : ∀ i : Fin db, ∀ j ∈ Finset.univ.erase i,
        |(b i * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a i + t * b i) / ρ₂)) *
            ((b j * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 ((a j + t * b j) / ρ₂)) *
              ∏ m ∈ (Finset.univ.erase i).erase j, ρ₂⁻¹ * c2Kernel ((a m + t * b m) / ρ₂))| ≤
        ((105 / 16 : ℝ) * (35 / 32 : ℝ) ^ (db - 1) * ρ₂⁻¹ ^ (db + 2)) * (|b i| * |b j|) := by
      intro i j hj
      have hdb2 : 2 ≤ db := by
        have hcard : 2 ≤ (Finset.univ : Finset (Fin db)).card := by
          have : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          exact Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, this⟩
        simpa using hcard
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hρ₂),
        Finset.abs_prod]
      have hprod : ∏ m ∈ (Finset.univ.erase i).erase j, |ρ₂⁻¹ * c2Kernel ((a m + t * b m) / ρ₂)| ≤
          (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (db - 2) := by
        calc ∏ m ∈ (Finset.univ.erase i).erase j, |ρ₂⁻¹ * c2Kernel ((a m + t * b m) / ρ₂)|
            ≤ ∏ _m ∈ (Finset.univ.erase i).erase j, (ρ₂⁻¹ * (35 / 32 : ℝ)) :=
              finset_prod_le_prod ((Finset.univ.erase i).erase j) (fun _ _ => abs_nonneg _) fun m _ => by
                rw [abs_mul, abs_of_pos (inv_pos.mpr hρ₂)]
                exact mul_le_mul_of_nonneg_left (hφ0 _) (inv_nonneg.mpr hρ₂.le)
          _ = (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (db - 2) := by
              simp [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.sub_sub]
      have h1 : |b i| * ρ₂⁻¹ ^ 2 * |c2KernelDeriv1 ((a i + t * b i) / ρ₂)| ≤
          |b i| * ρ₂⁻¹ ^ 2 * Real.sqrt (3675 / 512) :=
        mul_le_mul_of_nonneg_left (hφ1 _) (by positivity)
      have h2 : |b j| * ρ₂⁻¹ ^ 2 * |c2KernelDeriv1 ((a j + t * b j) / ρ₂)| ≤
          |b j| * ρ₂⁻¹ ^ 2 * Real.sqrt (3675 / 512) :=
        mul_le_mul_of_nonneg_left (hφ1 _) (by positivity)
      have h2p := mul_le_mul h2 hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      have h12 := mul_le_mul h1 h2p (by positivity) (by positivity)
      have hexp : ρ₂⁻¹ ^ 2 * ρ₂⁻¹ ^ 2 * ρ₂⁻¹ ^ (db - 2) = ρ₂⁻¹ ^ (db + 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hpow35 : (105 / 16 : ℝ) * (35 / 32 : ℝ) ^ (db - 1) =
          (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (db - 2) := by
        have : db - 1 = (db - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hpow35]
      refine h12.trans (le_of_eq ?_)
      rw [mul_pow, ← hexp]
      calc |b i| * ρ₂⁻¹ ^ 2 * Real.sqrt (3675 / 512) *
            (|b j| * ρ₂⁻¹ ^ 2 * Real.sqrt (3675 / 512) * (ρ₂⁻¹ ^ (db - 2) * (35 / 32 : ℝ) ^ (db - 2)))
          = (Real.sqrt (3675 / 512)) ^ 2 * (35 / 32 : ℝ) ^ (db - 2) *
              (ρ₂⁻¹ ^ 2 * ρ₂⁻¹ ^ 2 * ρ₂⁻¹ ^ (db - 2)) * (|b i| * |b j|) := by ring
        _ = _ := by rw [hC2_off, hexp]
    set C := (105 / 16 : ℝ) * (35 / 32 : ℝ) ^ (db - 1) * ρ₂⁻¹ ^ (db + 2)
    calc |∑ i : Fin db, _|
        ≤ ∑ i : Fin db, (|_ + _|) := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin db, (C * (|b i| * |b i|) + ∑ j ∈ Finset.univ.erase i, C * (|b i| * |b j|)) := by
          refine sum_le_sum fun i _ => ?_
          refine (abs_add_le _ _).trans (add_le_add (hdiag i) ?_)
          rw [mul_sum]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => hoff i j hj)
      _ = C * (∑ i : Fin db, |b i|) ^ 2 := by
          have hpair : ∀ i : Fin db,
              C * (|b i| * |b i|) + ∑ j ∈ Finset.univ.erase i, C * (|b i| * |b j|) =
              C * |b i| * ∑ j : Fin db, |b j| := fun i => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, mul_sum]
            congr 1; · ring
            · refine sum_congr rfl fun j _ => by ring
          simp_rw [hpair, ← sum_mul, ← mul_sum, sq]; ring
  -- Combine `hblock1`, `hblock2`, and Cauchy–Schwarz `(∑ |b i|)² ≤ db * ∑ b i²`
  have hcs : (∑ i : Fin db, |b i|) ^ 2 ≤ (db : ℝ) * ∑ i : Fin db, b i ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin db)))
      (f := fun _ => (1 : ℝ)) (g := fun i => |b i|)
    simpa [sq_abs] using h
  rw [abs_mul]
  have hmul := mul_le_mul hblock1 hblock2 (abs_nonneg _) (by positivity)
  have hpow_comb : (35 / 32 : ℝ) ^ da * ((105 / 16 : ℝ) * (35 / 32 : ℝ) ^ (db - 1)) =
      (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (da + db - 2) := by
    have hda1 : da = (da - 1) + 1 := by omega
    have hsum1 : (da - 1) + (db - 1) = da + db - 2 := by omega
    conv_lhs => rw [hda1, pow_succ]
    calc (35 / 32 : ℝ) ^ (da - 1) * (35 / 32 : ℝ) * ((105 / 16 : ℝ) * (35 / 32 : ℝ) ^ (db - 1))
        = (3675 / 512 : ℝ) * ((35 / 32 : ℝ) ^ (da - 1) * (35 / 32 : ℝ) ^ (db - 1)) := by ring
      _ = (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (da + db - 2) := by rw [← pow_add, hsum1]
  calc |∏ i : Fin da, ρ₁⁻¹ * c2Kernel (u_arg i / ρ₁)| * |∑ i : Fin db, _|
      ≤ ((35 / 32 : ℝ) ^ da * ρ₁⁻¹ ^ da) *
          (((105 / 16 : ℝ) * (35 / 32 : ℝ) ^ (db - 1) * ρ₂⁻¹ ^ (db + 2)) * (∑ i : Fin db, |b i|) ^ 2) := hmul
    _ = ((3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (da + db - 2) * ρ₁⁻¹ ^ da * ρ₂⁻¹ ^ (db + 2)) *
          (∑ i : Fin db, |b i|) ^ 2 := by rw [← hpow_comb]; ring
    _ ≤ ((3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (da + db - 2) * ρ₁⁻¹ ^ da * ρ₂⁻¹ ^ (db + 2)) *
          ((db : ℝ) * ∑ i : Fin db, b i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)

set_option maxHeartbeats 400000 in
/-- **Theorem 1 ($L^1$-Defect Stability of Separately Concave Envelopes, Eq. (12))**,
stated in affine coordinates for a function `h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ`
that is concave in its first factor `a` (the symmetric case concave in `b` follows immediately
by swapping arguments). -/
theorem theorem1_l1_defect_stability_left {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (h_cont : ContinuousOn (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
      if hz : z ∈ affineSimplexProd k l then
        h (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
      else 0) (affineSimplexProd k l))
    {ω : ℝ → ℝ}
    (hmod : ∀ a a' b b' (v : ℝ), 0 ≤ v →
      (∀ x, |a.pmf x - a'.pmf x| ≤ v) → (∀ y, |b.pmf y - b'.pmf y| ≤ v) →
      |h a b - h a' b'| ≤ ω v)
    (hconc_a : ∀ b t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) a₁ a₂,
      t * h a₁ b + (1 - t) * h a₂ b ≤ h (probMix t ht0 ht1 a₁ a₂) b)
    (h_bdd : ∃ M : ℝ, ∀ a b, |h a b| ≤ M)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let hHat : ProbDist (Fin k) → ProbDist (Fin l) → ℝ := fun a b => concB h a b
    let eAff : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) → ℝ := fun z =>
      if hz : z ∈ affineSimplexProd k l then
        hHat (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2) -
        h (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
      else 0
    ∀ (he_int : IntegrableOn eAff (affineSimplexProd k l) volume) (a : ProbDist (Fin k)) (b : ProbDist (Fin l)),
      sconc h a b - h a b ≤
        2 * ω η +
          (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l))) *
            ∫ z in affineSimplexProd k l, eAff z := by
  intro hHat eAff he_int a₀ b₀
  have hda : 1 ≤ k - 1 := by omega
  have hdb : 1 ≤ l - 1 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hl1_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < l - 1)
  obtain ⟨M, hM⟩ := h_bdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a₀ b₀)
  -- `hHat` is bounded by `M` as well (since `h ≤ M` and `-M ≤ h ≤ hHat`)
  have hM_ub : ∀ a b, h a b ≤ M := fun a b => (le_abs_self _).trans (hM a b)
  have hHat_le_M : ∀ a b, hHat a b ≤ M := fun a b => concB_le_const hM_ub a b
  have hHat_ge_h : ∀ a b, h a b ≤ hHat a b := fun a b => le_concB hM_ub a b
  have he_nn : ∀ z, 0 ≤ eAff z := fun z => by
    dsimp [eAff]; split_ifs with hz
    · linarith [hHat_ge_h (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)]
    · exact le_rfl
  have he_le_2M : ∀ z, eAff z ≤ 2 * M := fun z => by
    dsimp [eAff]; split_ifs with hz
    · linarith [hHat_le_M (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2),
        (abs_le.mp (hM (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2))).1]
    · linarith
  -- Affine versions of `h` and `hHat`
  let hAff : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) → ℝ := fun z =>
    if hz : z ∈ affineSimplexProd k l then
      h (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
    else 0
  let hHatAff : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) → ℝ := fun z =>
    if hz : z ∈ affineSimplexProd k l then
      hHat (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
    else 0
  have hAff_eq : ∀ z, hAff z = hHatAff z - eAff z := fun z => by
    dsimp [hAff, hHatAff, eAff]; split_ifs <;> ring
  have hS_meas : MeasurableSet (affineSimplexProd k l) := by
    have hmeas_m : ∀ m, MeasurableSet (affineSimplex m) := fun m => by
      have h1 : MeasurableSet { u : Fin (m - 1) → ℝ | ∀ i, 0 ≤ u i } := by
        have : { u : Fin (m - 1) → ℝ | ∀ i, 0 ≤ u i } = ⋂ i, { u | 0 ≤ u i } := by ext u; simp
        rw [this]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
      have h2 : MeasurableSet { u : Fin (m - 1) → ℝ | ∑ i, u i ≤ 1 } :=
        measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) measurable_const
      exact h1.inter h2
    exact (hmeas_m k).prod (hmeas_m l)
  have hS_vol_fin : volume (affineSimplexProd k l) < ⊤ := by
    unfold affineSimplexProd
    rw [show (volume : Measure ((Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ))) = volume.prod volume from rfl,
      Measure.prod_prod]
    have h1 : volume (affineSimplex k) < ⊤ := by
      change volume { u : Fin (k - 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 } < ⊤
      rw [volume_stdSimplex_scaled (k - 1) zero_le_one]; exact ENNReal.ofReal_lt_top
    have h2 : volume (affineSimplex l) < ⊤ := by
      change volume { u : Fin (l - 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 } < ⊤
      rw [volume_stdSimplex_scaled (l - 1) zero_le_one]; exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top h1 h2
  have hAff_int : IntegrableOn hAff (affineSimplexProd k l) volume := by
    refine Integrable.mono' (integrableOn_const (hs := hS_vol_fin.ne) (C := M))
      (h_cont.aestronglyMeasurable hS_meas) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]; dsimp [hAff]; split_ifs with hz
    · exact hM _ _
    · exact hM0
  have hHatAff_int : IntegrableOn hHatAff (affineSimplexProd k l) volume := by
    have hEq : hHatAff = fun z => hAff z + eAff z := by funext z; linarith [hAff_eq z]
    rw [hEq]; exact hAff_int.add he_int
  -- Show the bound for every `ε₀ ∈ (0, 1)`, then let `ε₀ → 0⁺`!
  have hEps : ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < 1 →
      sconc h a₀ b₀ - h a₀ b₀ ≤
        2 * ω η +
          ((1 - ε₀) ^ (-(k + l : ℤ)) *
            (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l)))) *
            ∫ z in affineSimplexProd k l, eAff z := by
    intro ε₀ hε0 hε1
    set ρ₁ := (1 - ε₀) * η / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))
    set ρ₂ := (1 - ε₀) * η / ((l : ℝ) * ((l - 1 : ℕ) : ℝ))
    have hρ₁ : 0 < ρ₁ := div_pos (mul_pos (by linarith) hη0) (mul_pos hk_pos hk1_pos)
    have hρ₂ : 0 < ρ₂ := div_pos (mul_pos (by linarith) hη0) (mul_pos hl_pos hl1_pos)
    let moll (F : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) → ℝ)
        (x : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ)) : ℝ :=
      ∫ z in affineSimplexProd k l,
        prodC2Kernel ρ₁ ρ₂ (contractAffine k η x.1 - z.1, contractAffine l η x.2 - z.2) * F z
    -- Change of variables `moll F x = ∫ w, K(w) * F(T_η(x) - w)` for `x ∈ affineSimplexProd k l`
    have hmoll_shift : ∀ (F : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) → ℝ),
        (∀ z ∉ affineSimplexProd k l, F z = 0) →
        ∀ x ∈ affineSimplexProd k l,
          moll F x = ∫ w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ),
            prodC2Kernel ρ₁ ρ₂ w * F (contractAffine k η x.1 - w.1, contractAffine l η x.2 - w.2) := by
      intro F hF0 x _
      dsimp only [moll]
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by simp [hF0 z hz])]
      let c : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) := (contractAffine k η x.1, contractAffine l η x.2)
      have hmp : MeasurePreserving (fun w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) => c - w)
          volume volume := by
        have h1 : MeasurePreserving (fun w₁ : Fin (k - 1) → ℝ => c.1 - w₁) volume volume :=
          Measure.measurePreserving_sub_left volume c.1
        have h2 : MeasurePreserving (fun w₂ : Fin (l - 1) → ℝ => c.2 - w₂) volume volume :=
          Measure.measurePreserving_sub_left volume c.2
        exact h1.prod h2
      have hchange := hmp.integral_comp (Homeomorph.subLeft c).measurableEmbedding
        (fun z => prodC2Kernel ρ₁ ρ₂ (c - z) * F z)
      trans (∫ w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ), prodC2Kernel ρ₁ ρ₂ (c - (c - w)) * F (c - w))
      · exact hchange.symm
      · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        dsimp only
        have hsub : c - (c - w) = w := sub_sub_cancel c w
        rw [hsub]; rfl
    -- 1. Uniform proximity: `|moll hAff x - hAff x| ≤ ω η` for `x ∈ affineSimplexProd k l`
    have hprox : ∀ x ∈ affineSimplexProd k l, |moll hAff x - hAff x| ≤ ω η := by
      intro x hx
      rw [hmoll_shift hAff (fun z hz => by simp [hAff, hz]) x hx]
      have h1 : hAff x = ∫ w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ), prodC2Kernel ρ₁ ρ₂ w * hAff x := by
        rw [MeasureTheory.integral_mul_const, integral_prodC2Kernel_eq_one hρ₁ hρ₂, one_mul]
      have hK_int : Integrable (fun w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) => prodC2Kernel ρ₁ ρ₂ w) volume := by
        refine Integrable.of_integral_ne_zero ?_
        rw [integral_prodC2Kernel_eq_one hρ₁ hρ₂]; norm_num
      have hint1 : Integrable (fun w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
          prodC2Kernel ρ₁ ρ₂ w * hAff (contractAffine k η x.1 - w.1, contractAffine l η x.2 - w.2)) volume := by
        let c : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) := (contractAffine k η x.1, contractAffine l η x.2)
        have hmp : MeasurePreserving (fun w => c - w) volume volume :=
          (Measure.measurePreserving_sub_left volume c.1).prod (Measure.measurePreserving_sub_left volume c.2)
        have hcontK : Continuous (prodC2Kernel (da := k - 1) (db := l - 1) ρ₁ ρ₂) := by
          unfold prodC2Kernel
          refine Continuous.mul ?_ ?_
          · exact cont_finset_prod Finset.univ fun i _ =>
              continuous_const.mul (continuous_c2Kernel.comp ((continuous_apply i).comp continuous_fst |>.div_const _))
          · exact cont_finset_prod Finset.univ fun j _ =>
              continuous_const.mul (continuous_c2Kernel.comp ((continuous_apply j).comp continuous_snd |>.div_const _))
        have hK_bd : ∀ w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ), prodC2Kernel ρ₁ ρ₂ w ≤
            (ρ₁⁻¹ * (35 / 32 : ℝ)) ^ (k - 1) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1) := by
          intro w; unfold prodC2Kernel
          refine mul_le_mul ?_ ?_
            (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₂.le) (c2Kernel_nonneg _)) (by positivity)
          · calc ∏ i : Fin (k - 1), ρ₁⁻¹ * c2Kernel (w.1 i / ρ₁)
                ≤ ∏ _i : Fin (k - 1), (ρ₁⁻¹ * (35 / 32 : ℝ)) :=
                  finset_prod_le_prod Finset.univ
                    (fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₁.le) (c2Kernel_nonneg _))
                    fun i _ => mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₁.le)
              _ = _ := by simp
          · calc ∏ j : Fin (l - 1), ρ₂⁻¹ * c2Kernel (w.2 j / ρ₂)
                ≤ ∏ _j : Fin (l - 1), (ρ₂⁻¹ * (35 / 32 : ℝ)) :=
                  finset_prod_le_prod Finset.univ
                    (fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₂.le) (c2Kernel_nonneg _))
                    fun j _ => mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₂.le)
              _ = _ := by simp
        have hcomp : Integrable (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
            prodC2Kernel ρ₁ ρ₂ (c - z) * hAff z) volume := by
          have hint_z : IntegrableOn (fun z => prodC2Kernel ρ₁ ρ₂ (c - z) * hAff z)
              (affineSimplexProd k l) volume := by
            refine Integrable.mono' (hAff_int.norm.const_mul
              ((ρ₁⁻¹ * (35 / 32 : ℝ)) ^ (k - 1) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1))) ?_ ?_
            · exact (hcontK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
                hAff_int.aestronglyMeasurable
            · filter_upwards with z
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (prodC2Kernel_nonneg hρ₁ hρ₂ _)]
              exact mul_le_mul_of_nonneg_right (hK_bd _) (norm_nonneg _)
          exact (integrableOn_iff_integrable_of_support_subset (s := affineSimplexProd k l)
            (fun z hz => by by_contra hnot; exact hz (by simp [hAff, hnot]))).mp hint_z
        have hback := (hmp.integrable_comp_emb (Homeomorph.subLeft c).measurableEmbedding).mpr hcomp
        refine hback.congr (Filter.Eventually.of_forall fun w => ?_)
        dsimp only [Function.comp_apply]; rw [sub_sub_cancel]; rfl
      have hint2 : Integrable (fun w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
          prodC2Kernel ρ₁ ρ₂ w * hAff x) volume := hK_int.mul_const (hAff x)
      rw [h1, ← MeasureTheory.integral_sub hint1 hint2]
      calc |∫ w, (prodC2Kernel ρ₁ ρ₂ w * hAff (contractAffine k η x.1 - w.1, contractAffine l η x.2 - w.2) -
              prodC2Kernel ρ₁ ρ₂ w * hAff x)|
          ≤ ∫ w, |prodC2Kernel ρ₁ ρ₂ w * hAff (contractAffine k η x.1 - w.1, contractAffine l η x.2 - w.2) -
              prodC2Kernel ρ₁ ρ₂ w * hAff x| := MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ w, prodC2Kernel ρ₁ ρ₂ w * ω η := by
            refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (hK_int.mul_const (ω η)) (Filter.Eventually.of_forall fun w => ?_)
            dsimp only
            rw [← mul_sub, abs_mul, abs_of_nonneg (prodC2Kernel_nonneg hρ₁ hρ₂ w)]
            by_cases hsupp : (∀ i, |w.1 i| ≤ ρ₁) ∧ (∀ j, |w.2 j| ≤ ρ₂)
            · have huw : contractAffine k η x.1 - w.1 ∈ affineSimplex k :=
                contractAffine_sub_mem hk hη0 hη1 hε0 hε1 hx.1 hsupp.1
              have hvw : contractAffine l η x.2 - w.2 ∈ affineSimplex l :=
                contractAffine_sub_mem hl hη0 hη1 hε0 hε1 hx.2 hsupp.2
              have hdist1 := contractAffine_sub_fullSimplex_dist hk hη0 hη1 hε0 hε1 hx.1 hsupp.1 huw
              have hdist2 := contractAffine_sub_fullSimplex_dist hl hη0 hη1 hε0 hε1 hx.2 hsupp.2 hvw
              have hmem : (contractAffine k η x.1 - w.1, contractAffine l η x.2 - w.2) ∈ affineSimplexProd k l :=
                ⟨huw, hvw⟩
              refine mul_le_mul_of_nonneg_left ?_ (prodC2Kernel_nonneg hρ₁ hρ₂ w)
              simp only [hAff, hmem, hx, dite_true]
              exact hmod _ _ _ _ η hη0.le hdist1 hdist2
            · push_neg at hsupp
              have hK0 : prodC2Kernel ρ₁ ρ₂ w = 0 := by
                by_cases h1' : ∃ i, ρ₁ < |w.1 i|
                · exact prodC2Kernel_eq_zero_of_gt hρ₁ hρ₂ (Or.inl h1')
                · push_neg at h1'
                  exact prodC2Kernel_eq_zero_of_gt hρ₁ hρ₂ (Or.inr (hsupp h1'))
              simp [hK0]
        _ = ω η := by rw [MeasureTheory.integral_mul_const, integral_prodC2Kernel_eq_one hρ₁ hρ₂, one_mul]
    -- 2. First-block concavity of `moll hAff` on `affineSimplexProd k l`
    have hmoll_conc_u : ∀ (v : Fin (l - 1) → ℝ) (hv : v ∈ affineSimplex l)
        (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
        (u₁ u₂ : Fin (k - 1) → ℝ) (hu₁ : u₁ ∈ affineSimplex k) (hu₂ : u₂ ∈ affineSimplex k),
        t * moll hAff (u₁, v) + (1 - t) * moll hAff (u₂, v) ≤
          moll hAff (fun i => t * u₁ i + (1 - t) * u₂ i, v) := by
      intro v hv t ht0 ht1 u₁ u₂ hu₁ hu₂
      have hu_mix : (fun i => t * u₁ i + (1 - t) * u₂ i) ∈ affineSimplex k := by
        refine ⟨fun i => add_nonneg (mul_nonneg ht0 (hu₁.1 i)) (mul_nonneg (by linarith) (hu₂.1 i)), ?_⟩
        simp only [sum_add_distrib, ← mul_sum]; nlinarith [hu₁.2, hu₂.2]
      rw [hmoll_shift hAff (fun z hz => by simp [hAff, hz]) (u₁, v) ⟨hu₁, hv⟩,
          hmoll_shift hAff (fun z hz => by simp [hAff, hz]) (u₂, v) ⟨hu₂, hv⟩,
          hmoll_shift hAff (fun z hz => by simp [hAff, hz]) _ ⟨hu_mix, hv⟩]
      have hK_int : Integrable (fun w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) => prodC2Kernel ρ₁ ρ₂ w) volume := by
        refine Integrable.of_integral_ne_zero ?_; rw [integral_prodC2Kernel_eq_one hρ₁ hρ₂]; norm_num
      have hint_x : ∀ x ∈ affineSimplexProd k l, Integrable (fun w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
          prodC2Kernel ρ₁ ρ₂ w * hAff (contractAffine k η x.1 - w.1, contractAffine l η x.2 - w.2)) volume := by
        intro x _
        let c : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) := (contractAffine k η x.1, contractAffine l η x.2)
        have hmp : MeasurePreserving (fun w => c - w) volume volume :=
          (Measure.measurePreserving_sub_left volume c.1).prod (Measure.measurePreserving_sub_left volume c.2)
        have hcontK : Continuous (prodC2Kernel (da := k - 1) (db := l - 1) ρ₁ ρ₂) := by
          unfold prodC2Kernel
          refine Continuous.mul ?_ ?_
          · exact cont_finset_prod Finset.univ fun i _ =>
              continuous_const.mul (continuous_c2Kernel.comp ((continuous_apply i).comp continuous_fst |>.div_const _))
          · exact cont_finset_prod Finset.univ fun j _ =>
              continuous_const.mul (continuous_c2Kernel.comp ((continuous_apply j).comp continuous_snd |>.div_const _))
        have hK_bd : ∀ w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ), prodC2Kernel ρ₁ ρ₂ w ≤
            (ρ₁⁻¹ * (35 / 32 : ℝ)) ^ (k - 1) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1) := by
          intro w; unfold prodC2Kernel
          refine mul_le_mul ?_ ?_
            (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₂.le) (c2Kernel_nonneg _)) (by positivity)
          · calc ∏ i : Fin (k - 1), ρ₁⁻¹ * c2Kernel (w.1 i / ρ₁)
                ≤ ∏ _i : Fin (k - 1), (ρ₁⁻¹ * (35 / 32 : ℝ)) :=
                  finset_prod_le_prod Finset.univ
                    (fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₁.le) (c2Kernel_nonneg _))
                    fun i _ => mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₁.le)
              _ = _ := by simp
          · calc ∏ j : Fin (l - 1), ρ₂⁻¹ * c2Kernel (w.2 j / ρ₂)
                ≤ ∏ _j : Fin (l - 1), (ρ₂⁻¹ * (35 / 32 : ℝ)) :=
                  finset_prod_le_prod Finset.univ
                    (fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₂.le) (c2Kernel_nonneg _))
                    fun j _ => mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₂.le)
              _ = _ := by simp
        have hcomp : Integrable (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
            prodC2Kernel ρ₁ ρ₂ (c - z) * hAff z) volume := by
          have hint_z : IntegrableOn (fun z => prodC2Kernel ρ₁ ρ₂ (c - z) * hAff z)
              (affineSimplexProd k l) volume := by
            refine Integrable.mono' (hAff_int.norm.const_mul
              ((ρ₁⁻¹ * (35 / 32 : ℝ)) ^ (k - 1) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1))) ?_ ?_
            · exact (hcontK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
                hAff_int.aestronglyMeasurable
            · filter_upwards with z
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (prodC2Kernel_nonneg hρ₁ hρ₂ _)]
              exact mul_le_mul_of_nonneg_right (hK_bd _) (norm_nonneg _)
          exact (integrableOn_iff_integrable_of_support_subset (s := affineSimplexProd k l)
            (fun z hz => by by_contra hnot; exact hz (by simp [hAff, hnot]))).mp hint_z
        have hback := (hmp.integrable_comp_emb (Homeomorph.subLeft c).measurableEmbedding).mpr hcomp
        refine hback.congr (Filter.Eventually.of_forall fun w => ?_)
        dsimp only [Function.comp_apply]; rw [sub_sub_cancel]; rfl
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add ((hint_x _ ⟨hu₁, hv⟩).const_mul t) ((hint_x _ ⟨hu₂, hv⟩).const_mul (1 - t))]
      refine MeasureTheory.integral_mono
        (((hint_x _ ⟨hu₁, hv⟩).const_mul t).add ((hint_x _ ⟨hu₂, hv⟩).const_mul (1 - t)))
        (hint_x _ ⟨hu_mix, hv⟩) fun w => ?_
      by_cases hsupp : (∀ i, |w.1 i| ≤ ρ₁) ∧ (∀ j, |w.2 j| ≤ ρ₂)
      · have h1 := contractAffine_sub_mem hk hη0 hη1 hε0 hε1 hu₁ hsupp.1
        have h2 := contractAffine_sub_mem hk hη0 hη1 hε0 hε1 hu₂ hsupp.1
        have hm := contractAffine_sub_mem hk hη0 hη1 hε0 hε1 hu_mix hsupp.1
        have hv' := contractAffine_sub_mem hl hη0 hη1 hε0 hε1 hv hsupp.2
        have hmix_pd : probDistOfAffine (by omega : 1 ≤ k) (contractAffine k η (fun i => t * u₁ i + (1 - t) * u₂ i) - w.1) hm =
            probMix t ht0 ht1 (probDistOfAffine (by omega : 1 ≤ k) (contractAffine k η u₁ - w.1) h1)
              (probDistOfAffine (by omega : 1 ≤ k) (contractAffine k η u₂ - w.1) h2) :=
          probDist_ext fun x => by
            unfold probDistOfAffine probMix contractAffine; dsimp only
            split_ifs with hx
            · simp only [Pi.sub_apply]; ring
            · simp only [Pi.sub_apply, sum_sub_distrib, sum_add_distrib, ← mul_sum]; ring
        have hstep := hconc_a (probDistOfAffine (by omega : 1 ≤ l) (contractAffine l η v - w.2) hv') t ht0 ht1
          (probDistOfAffine (by omega : 1 ≤ k) (contractAffine k η u₁ - w.1) h1)
          (probDistOfAffine (by omega : 1 ≤ k) (contractAffine k η u₂ - w.1) h2)
        rw [← hmix_pd] at hstep
        have hm1 : (contractAffine k η u₁ - w.1, contractAffine l η v - w.2) ∈ affineSimplexProd k l := ⟨h1, hv'⟩
        have hm2 : (contractAffine k η u₂ - w.1, contractAffine l η v - w.2) ∈ affineSimplexProd k l := ⟨h2, hv'⟩
        have hmm : (contractAffine k η (fun i => t * u₁ i + (1 - t) * u₂ i) - w.1,
            contractAffine l η v - w.2) ∈ affineSimplexProd k l := ⟨hm, hv'⟩
        simp only [hAff, hm1, hm2, hmm, dite_true]
        have hKnn := prodC2Kernel_nonneg hρ₁ hρ₂ w
        nlinarith
      · push_neg at hsupp
        have hK0 : prodC2Kernel ρ₁ ρ₂ w = 0 := by
          by_cases h1' : ∃ i, ρ₁ < |w.1 i|
          · exact prodC2Kernel_eq_zero_of_gt hρ₁ hρ₂ (Or.inl h1')
          · push_neg at h1'
            exact prodC2Kernel_eq_zero_of_gt hρ₁ hρ₂ (Or.inr (hsupp h1'))
        simp [hK0]
    -- 3. Second-block concavity of `moll hHatAff` on `affineSimplexProd k l`
    have hmoll_hHat_conc_v : ∀ (u : Fin (k - 1) → ℝ) (hu : u ∈ affineSimplex k)
        (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
        (v₁ v₂ : Fin (l - 1) → ℝ) (hv₁ : v₁ ∈ affineSimplex l) (hv₂ : v₂ ∈ affineSimplex l),
        t * moll hHatAff (u, v₁) + (1 - t) * moll hHatAff (u, v₂) ≤
          moll hHatAff (u, fun j => t * v₁ j + (1 - t) * v₂ j) := by
      intro u hu t ht0 ht1 v₁ v₂ hv₁ hv₂
      have hv_mix : (fun j => t * v₁ j + (1 - t) * v₂ j) ∈ affineSimplex l := by
        refine ⟨fun j => add_nonneg (mul_nonneg ht0 (hv₁.1 j)) (mul_nonneg (by linarith) (hv₂.1 j)), ?_⟩
        simp only [sum_add_distrib, ← mul_sum]; nlinarith [hv₁.2, hv₂.2]
      have hK_bd : ∀ w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ),
          prodC2Kernel ρ₁ ρ₂ w ≤ (ρ₁⁻¹ * (35 / 32 : ℝ)) ^ (k - 1) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1) := by
        intro w; unfold prodC2Kernel
        refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₂.le) (c2Kernel_nonneg _))
          (by positivity)
        · calc ∏ i : Fin (k - 1), ρ₁⁻¹ * c2Kernel (w.1 i / ρ₁)
              ≤ ∏ _i : Fin (k - 1), (ρ₁⁻¹ * (35 / 32 : ℝ)) :=
                finset_prod_le_prod Finset.univ
                  (fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₁.le) (c2Kernel_nonneg _))
                  fun i _ => mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₁.le)
            _ = _ := by simp
        · calc ∏ j : Fin (l - 1), ρ₂⁻¹ * c2Kernel (w.2 j / ρ₂)
              ≤ ∏ _j : Fin (l - 1), (ρ₂⁻¹ * (35 / 32 : ℝ)) :=
                finset_prod_le_prod Finset.univ
                  (fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₂.le) (c2Kernel_nonneg _))
                  fun j _ => mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₂.le)
            _ = _ := by simp
      have hcontK : Continuous (prodC2Kernel (da := k - 1) (db := l - 1) ρ₁ ρ₂) := by
        unfold prodC2Kernel
        refine Continuous.mul ?_ ?_
        · exact cont_finset_prod Finset.univ fun i _ =>
            continuous_const.mul (continuous_c2Kernel.comp ((continuous_apply i).comp continuous_fst |>.div_const _))
        · exact cont_finset_prod Finset.univ fun j _ =>
            continuous_const.mul (continuous_c2Kernel.comp ((continuous_apply j).comp continuous_snd |>.div_const _))
      have hint_w : ∀ x : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ),
          Integrable (fun w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
            prodC2Kernel ρ₁ ρ₂ w * hHatAff (contractAffine k η x.1 - w.1, contractAffine l η x.2 - w.2)) volume := by
        intro x
        let c : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) := (contractAffine k η x.1, contractAffine l η x.2)
        have hmp : MeasurePreserving (fun w => c - w) volume volume :=
          (Measure.measurePreserving_sub_left volume c.1).prod (Measure.measurePreserving_sub_left volume c.2)
        have hcomp : Integrable (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
            prodC2Kernel ρ₁ ρ₂ (c - z) * hHatAff z) volume := by
          have hint_z : IntegrableOn (fun z => prodC2Kernel ρ₁ ρ₂ (c - z) * hHatAff z)
              (affineSimplexProd k l) volume := by
            refine Integrable.mono' (hHatAff_int.norm.const_mul
              ((ρ₁⁻¹ * (35 / 32 : ℝ)) ^ (k - 1) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1))) ?_ ?_
            · exact (hcontK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
                hHatAff_int.aestronglyMeasurable
            · filter_upwards with z
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (prodC2Kernel_nonneg hρ₁ hρ₂ _)]
              exact mul_le_mul_of_nonneg_right (hK_bd _) (norm_nonneg _)
          exact (integrableOn_iff_integrable_of_support_subset (s := affineSimplexProd k l)
            (fun z hz => by by_contra hnot; exact hz (by simp [hHatAff, hnot]))).mp hint_z
        have hback := (hmp.integrable_comp_emb (Homeomorph.subLeft c).measurableEmbedding).mpr hcomp
        refine hback.congr (Filter.Eventually.of_forall fun w => ?_)
        dsimp only [Function.comp_apply]
        rw [sub_sub_cancel]; rfl
      rw [hmoll_shift hHatAff (fun z hz => by simp [hHatAff, hz]) (u, v₁) ⟨hu, hv₁⟩,
          hmoll_shift hHatAff (fun z hz => by simp [hHatAff, hz]) (u, v₂) ⟨hu, hv₂⟩,
          hmoll_shift hHatAff (fun z hz => by simp [hHatAff, hz]) _ ⟨hu, hv_mix⟩]
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add ((hint_w (u, v₁)).const_mul t) ((hint_w (u, v₂)).const_mul (1 - t))]
      refine MeasureTheory.integral_mono
        (((hint_w (u, v₁)).const_mul t).add ((hint_w (u, v₂)).const_mul (1 - t)))
        (hint_w (u, fun j => t * v₁ j + (1 - t) * v₂ j)) fun w => ?_
      by_cases hsupp : (∀ i, |w.1 i| ≤ ρ₁) ∧ (∀ j, |w.2 j| ≤ ρ₂)
      · have hu' := contractAffine_sub_mem hk hη0 hη1 hε0 hε1 hu hsupp.1
        have h1 := contractAffine_sub_mem hl hη0 hη1 hε0 hε1 hv₁ hsupp.2
        have h2 := contractAffine_sub_mem hl hη0 hη1 hε0 hε1 hv₂ hsupp.2
        have hm := contractAffine_sub_mem hl hη0 hη1 hε0 hε1 hv_mix hsupp.2
        have hmix_pd : probDistOfAffine (by omega : 1 ≤ l) (contractAffine l η (fun j => t * v₁ j + (1 - t) * v₂ j) - w.2) hm =
            probMix t ht0 ht1 (probDistOfAffine (by omega : 1 ≤ l) (contractAffine l η v₁ - w.2) h1)
              (probDistOfAffine (by omega : 1 ≤ l) (contractAffine l η v₂ - w.2) h2) :=
          probDist_ext fun y => by
            unfold probDistOfAffine probMix contractAffine; dsimp only
            split_ifs with hy
            · simp only [Pi.sub_apply]; ring
            · simp only [Pi.sub_apply, sum_sub_distrib, sum_add_distrib, ← mul_sum]; ring
        have hstep := isConcaveB_concB hM_ub (probDistOfAffine (by omega : 1 ≤ k) (contractAffine k η u - w.1) hu')
          (probDistOfAffine (by omega : 1 ≤ l) (contractAffine l η (fun j => t * v₁ j + (1 - t) * v₂ j) - w.2) hm)
          1 (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1))
          (fun j => if j = 0 then probDistOfAffine (by omega : 1 ≤ l) (contractAffine l η v₁ - w.2) h1
            else probDistOfAffine (by omega : 1 ≤ l) (contractAffine l η v₂ - w.2) h2)
          (fun y => by
            rw [Fin.sum_univ_two]
            have hp0 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 0 = t := by
              unfold ProbDist.map ProbDist.bernoulli; simp [Fintype.sum_bool]
            have hp1 : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 1 = 1 - t := by
              unfold ProbDist.map ProbDist.bernoulli; simp [Fintype.sum_bool]
            rw [hp0, hp1, hmix_pd]; simp [probMix])
        rw [Fin.sum_univ_two] at hstep
        have hp0' : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 0 = t := by
          unfold ProbDist.map ProbDist.bernoulli; simp [Fintype.sum_bool]
        have hp1' : (ProbDist.bernoulli t ht0 ht1 |>.map (fun c => if c then (0 : Fin 2) else 1)).pmf 1 = 1 - t := by
          unfold ProbDist.map ProbDist.bernoulli; simp [Fintype.sum_bool]
        rw [hp0', hp1'] at hstep; simp only [ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] at hstep
        have hm1 : (contractAffine k η u - w.1, contractAffine l η v₁ - w.2) ∈ affineSimplexProd k l := ⟨hu', h1⟩
        have hm2 : (contractAffine k η u - w.1, contractAffine l η v₂ - w.2) ∈ affineSimplexProd k l := ⟨hu', h2⟩
        have hmm : (contractAffine k η u - w.1,
            contractAffine l η (fun j => t * v₁ j + (1 - t) * v₂ j) - w.2) ∈ affineSimplexProd k l := ⟨hu', hm⟩
        simp only [hHatAff, hHat, hm1, hm2, hmm, dite_true]
        have hKnn := prodC2Kernel_nonneg hρ₁ hρ₂ w
        nlinarith
      · push_neg at hsupp
        have hK0 : prodC2Kernel ρ₁ ρ₂ w = 0 := by
          by_cases h1' : ∃ i, ρ₁ < |w.1 i|
          · exact prodC2Kernel_eq_zero_of_gt hρ₁ hρ₂ (Or.inl h1')
          · push_neg at h1'
            exact prodC2Kernel_eq_zero_of_gt hρ₁ hρ₂ (Or.inr (hsupp h1'))
        simp [hK0]
    -- 4. Second-block concavity of `-moll eAff(u, v) - (β/2) ‖v - c_l‖²` via 1D `concaveOn_of_deriv2_nonpos`!
    set β : ℝ := (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) * ((l - 1 : ℕ) : ℝ) *
      ρ₁⁻¹ ^ (k - 1) * ρ₂⁻¹ ^ (l + 1) * ∫ z in affineSimplexProd k l, eAff z
    have hE_quad_conc : ∀ (u : Fin (k - 1) → ℝ)
        (v₀ v₁ : Fin (l - 1) → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        t * (-moll eAff (u, v₁) - (β / 2) * ∑ j : Fin (l - 1), (v₁ j - enclosingCenter l j) ^ 2) +
        (1 - t) * (-moll eAff (u, v₀) - (β / 2) * ∑ j : Fin (l - 1), (v₀ j - enclosingCenter l j) ^ 2) ≤
        -moll eAff (u, fun j => t * v₁ j + (1 - t) * v₀ j) -
          (β / 2) * ∑ j : Fin (l - 1), ((t * v₁ j + (1 - t) * v₀ j) - enclosingCenter l j) ^ 2 := by
      intro u v₀ v₁ t ht0 ht1
      let ξ : Fin (l - 1) → ℝ := fun j => v₁ j - v₀ j
      let b_dir : Fin (l - 1) → ℝ := fun j => (1 - η) * ξ j
      let γ : ℝ → Fin (l - 1) → ℝ := fun s j => v₀ j + s * ξ j
      let Φ : ℝ → ℝ := fun s => moll eAff (u, γ s)
      -- Express `Φ(s) = ∫ z in S, K_1(u_arg z) * F(z, s) * eAff z`
      let K1 : (Fin (k - 1) → ℝ) → ℝ := fun z1 =>
        ∏ i : Fin (k - 1), ρ₁⁻¹ * c2Kernel ((contractAffine k η u i - z1 i) / ρ₁)
      let F : (Fin (l - 1) → ℝ) → ℝ → ℝ := fun z2 s =>
        ∏ j : Fin (l - 1), ρ₂⁻¹ * c2Kernel (((contractAffine l η v₀ j - z2 j) + s * b_dir j) / ρ₂)
      let F' : (Fin (l - 1) → ℝ) → ℝ → ℝ := fun z2 s =>
        ∑ i : Fin (l - 1),
          (b_dir i * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 (((contractAffine l η v₀ i - z2 i) + s * b_dir i) / ρ₂)) *
            ∏ j ∈ Finset.univ.erase i,
              ρ₂⁻¹ * c2Kernel (((contractAffine l η v₀ j - z2 j) + s * b_dir j) / ρ₂)
      let F'' : (Fin (l - 1) → ℝ) → ℝ → ℝ := fun z2 s =>
        ∑ i : Fin (l - 1),
          ((b_dir i ^ 2 * ρ₂⁻¹ ^ 3 * c2KernelDeriv2 (((contractAffine l η v₀ i - z2 i) + s * b_dir i) / ρ₂)) *
              ∏ j ∈ Finset.univ.erase i,
                ρ₂⁻¹ * c2Kernel (((contractAffine l η v₀ j - z2 j) + s * b_dir j) / ρ₂) +
           (b_dir i * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 (((contractAffine l η v₀ i - z2 i) + s * b_dir i) / ρ₂)) *
              ∑ j ∈ Finset.univ.erase i,
                (b_dir j * ρ₂⁻¹ ^ 2 * c2KernelDeriv1 (((contractAffine l η v₀ j - z2 j) + s * b_dir j) / ρ₂)) *
                  ∏ m ∈ (Finset.univ.erase i).erase j,
                    ρ₂⁻¹ * c2Kernel (((contractAffine l η v₀ m - z2 m) + s * b_dir m) / ρ₂))
      have hΦ_eq : ∀ s, Φ s = ∫ z in affineSimplexProd k l, (K1 z.1 * F z.2 s) * eAff z := fun s => by
        dsimp only [Φ, moll, prodC2Kernel, K1, F]
        refine MeasureTheory.setIntegral_congr_fun hS_meas fun z _ => ?_
        congr 2; refine Finset.prod_congr rfl fun j _ => ?_
        congr 2; simp only [Pi.sub_apply, contractAffine, γ, b_dir, ξ]; field_simp [hρ₂.ne']; ring
      let Φ' : ℝ → ℝ := fun s => ∫ z in affineSimplexProd k l, (K1 z.1 * F' z.2 s) * eAff z
      let Φ'' : ℝ → ℝ := fun s => ∫ z in affineSimplexProd k l, (K1 z.1 * F'' z.2 s) * eAff z
      -- Uniform bounds for dominated differentiation under the integral sign
      have hK1_bd : ∀ z1, |K1 z1| ≤ (35 / 32 : ℝ) ^ (k - 1) * ρ₁⁻¹ ^ (k - 1) := fun z1 => by
        dsimp only [K1]; rw [Finset.abs_prod]
        calc ∏ i : Fin (k - 1), |ρ₁⁻¹ * c2Kernel ((contractAffine k η u i - z1 i) / ρ₁)|
            ≤ ∏ _i : Fin (k - 1), (ρ₁⁻¹ * (35 / 32 : ℝ)) :=
              finset_prod_le_prod Finset.univ (fun _ _ => abs_nonneg _) fun i _ => by
                rw [abs_mul, abs_of_pos (inv_pos.mpr hρ₁), abs_of_nonneg (c2Kernel_nonneg _)]
                exact mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₁.le)
          _ = _ := by simp [mul_pow, mul_comm]
      have hF'_bd : ∃ C1 : ℝ, ∀ z s, |(K1 z.1 * F' z.2 s) * eAff z| ≤ C1 * eAff z := by
        refine ⟨((35 / 32 : ℝ) ^ (k - 1) * ρ₁⁻¹ ^ (k - 1)) *
          (∑ i : Fin (l - 1), |b_dir i| * ρ₂⁻¹ ^ 2 * Real.sqrt (3675 / 512) *
            (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 2)), fun z s => ?_⟩
        rw [abs_mul, abs_of_nonneg (he_nn z)]
        refine mul_le_mul_of_nonneg_right ?_ (he_nn z)
        rw [abs_mul]
        refine mul_le_mul (hK1_bd z.1) ?_ (abs_nonneg _) (by positivity)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hρ₂), Finset.abs_prod]
        have hp : ∏ j ∈ Finset.univ.erase i, |ρ₂⁻¹ * c2Kernel (((contractAffine l η v₀ j - z.2 j) + s * b_dir j) / ρ₂)| ≤
            (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 2) := by
          calc _ ≤ ∏ _j ∈ Finset.univ.erase i, (ρ₂⁻¹ * (35 / 32 : ℝ)) :=
                finset_prod_le_prod (Finset.univ.erase i) (fun _ _ => abs_nonneg _) fun j _ => by
                  rw [abs_mul, abs_of_pos (inv_pos.mpr hρ₂), abs_of_nonneg (c2Kernel_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₂.le)
            _ = (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 2) := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.sub_sub]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_c2KernelDeriv1_le _) (by positivity))
          hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      have hF''_bd : ∀ z s, |(K1 z.1 * F'' z.2 s) * eAff z| ≤
          ((3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) * ρ₁⁻¹ ^ (k - 1) * ρ₂⁻¹ ^ (l + 1) *
            (((l - 1 : ℕ) : ℝ) * ∑ j : Fin (l - 1), ξ j ^ 2)) * eAff z := fun z s => by
        rw [abs_mul, abs_of_nonneg (he_nn z)]
        refine mul_le_mul_of_nonneg_right ?_ (he_nn z)
        have hstep := prodC2Kernel_deriv2_abs_le hda hdb hρ₁ hρ₂
          (fun i => contractAffine k η u i - z.1 i) (fun j => contractAffine l η v₀ j - z.2 j) b_dir s
        have hdeg : (k - 1) + (l - 1) - 2 = k + l - 4 := by omega
        have hdeg2 : (l - 1) + 2 = l + 1 := by omega
        rw [hdeg, hdeg2] at hstep
        have hb_le : ∑ j : Fin (l - 1), b_dir j ^ 2 ≤ ∑ j : Fin (l - 1), ξ j ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          dsimp only [b_dir]; rw [mul_pow]
          have h1m : (1 - η) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (ξ j)]
        refine hstep.trans ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le (by positivity)) (by positivity)
      -- First derivative `HasDerivAt Φ (Φ' s) s`
      have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (Φ' s) s := fun s => by
        obtain ⟨C1, hC1⟩ := hF'_bd
        have hmeas : ∀ r, AEStronglyMeasurable (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
            (K1 z.1 * F z.2 r) * eAff z) (volume.restrict (affineSimplexProd k l)) := fun r => by
          have hc : Continuous (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) => K1 z.1 * F z.2 r) := by
            refine Continuous.mul ?_ ?_
            · exact cont_finset_prod Finset.univ fun i _ =>
                continuous_const.mul (continuous_c2Kernel.comp
                  ((continuous_const.sub ((continuous_apply i).comp continuous_fst)).div_const _))
            · exact cont_finset_prod Finset.univ fun j _ =>
                continuous_const.mul (continuous_c2Kernel.comp
                  (((continuous_const.sub ((continuous_apply j).comp continuous_snd)).add continuous_const).div_const _))
          exact hc.aestronglyMeasurable.mul he_int.aestronglyMeasurable
        have hint_s : Integrable (fun z => (K1 z.1 * F z.2 s) * eAff z)
            (volume.restrict (affineSimplexProd k l)) := by
          refine Integrable.mono' (he_int.const_mul
            (((35 / 32 : ℝ) ^ (k - 1) * ρ₁⁻¹ ^ (k - 1)) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1))) (hmeas s) ?_
          filter_upwards with z
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (he_nn z)]
          refine mul_le_mul_of_nonneg_right ?_ (he_nn z)
          rw [abs_mul]
          refine mul_le_mul (hK1_bd z.1) ?_ (abs_nonneg _) (by positivity)
          dsimp only [F]; rw [Finset.abs_prod]
          calc _ ≤ ∏ _j : Fin (l - 1), (ρ₂⁻¹ * (35 / 32 : ℝ)) :=
                finset_prod_le_prod Finset.univ (fun _ _ => abs_nonneg _) fun j _ => by
                  rw [abs_mul, abs_of_pos (inv_pos.mpr hρ₂), abs_of_nonneg (c2Kernel_nonneg _)]
                  exact mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₂.le)
            _ = _ := by simp
        have hmeas' : AEStronglyMeasurable (fun z => (K1 z.1 * F' z.2 s) * eAff z)
            (volume.restrict (affineSimplexProd k l)) := by
          have hc : Continuous (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) => K1 z.1 * F' z.2 s) := by
            dsimp only [K1, F']
            refine Continuous.mul ?_ ?_
            · exact cont_finset_prod Finset.univ fun i _ =>
                continuous_const.mul (continuous_c2Kernel.comp
                  ((continuous_const.sub ((continuous_apply i).comp continuous_fst)).div_const _))
            · exact cont_finset_sum Finset.univ fun i _ =>
                (continuous_const.mul (continuous_c2KernelDeriv1.comp
                  (((continuous_const.sub ((continuous_apply i).comp continuous_snd)).add continuous_const).div_const _))).mul
                  (cont_finset_prod (Finset.univ.erase i) fun j _ =>
                    continuous_const.mul (continuous_c2Kernel.comp
                      (((continuous_const.sub ((continuous_apply j).comp continuous_snd)).add continuous_const).div_const _)))
          exact hc.aestronglyMeasurable.mul he_int.aestronglyMeasurable
        have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (s := Set.univ) (F := fun r z => (K1 z.1 * F z.2 r) * eAff z)
          (F' := fun r z => (K1 z.1 * F' z.2 r) * eAff z)
          (bound := fun z => C1 * eAff z) (x₀ := s)
          (μ := volume.restrict (affineSimplexProd k l))
          Filter.univ_mem (Filter.Eventually.of_forall hmeas) hint_s hmeas'
          (Filter.Eventually.of_forall fun z r _ => by rw [Real.norm_eq_abs]; exact hC1 z r)
          (he_int.const_mul C1)
          (Filter.Eventually.of_forall fun z r _ =>
            (((hasDerivAt_prod_c2Kernel hρ₂ (fun j => contractAffine l η v₀ j - z.2 j) b_dir r).1.const_mul
              (K1 z.1)).mul_const (eAff z)))
        have hEqΦ : Φ = fun r => ∫ z in affineSimplexProd k l, (K1 z.1 * F z.2 r) * eAff z := funext hΦ_eq
        rw [hEqΦ]; exact hdom.2
      -- Second derivative `HasDerivAt Φ' (Φ'' s) s`
      have hΦ'_deriv : ∀ s : ℝ, HasDerivAt Φ' (Φ'' s) s := fun s => by
        obtain ⟨C1, hC1⟩ := hF'_bd
        set C2 := (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) * ρ₁⁻¹ ^ (k - 1) * ρ₂⁻¹ ^ (l + 1) *
          (((l - 1 : ℕ) : ℝ) * ∑ j : Fin (l - 1), ξ j ^ 2)
        have hmeas' : ∀ r, AEStronglyMeasurable (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
            (K1 z.1 * F' z.2 r) * eAff z) (volume.restrict (affineSimplexProd k l)) := fun r => by
          have hc : Continuous (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) => K1 z.1 * F' z.2 r) := by
            dsimp only [K1, F']
            refine Continuous.mul ?_ ?_
            · exact cont_finset_prod Finset.univ fun i _ =>
                continuous_const.mul (continuous_c2Kernel.comp
                  ((continuous_const.sub ((continuous_apply i).comp continuous_fst)).div_const _))
            · exact cont_finset_sum Finset.univ fun i _ =>
                (continuous_const.mul (continuous_c2KernelDeriv1.comp
                  (((continuous_const.sub ((continuous_apply i).comp continuous_snd)).add continuous_const).div_const _))).mul
                  (cont_finset_prod (Finset.univ.erase i) fun j _ =>
                    continuous_const.mul (continuous_c2Kernel.comp
                      (((continuous_const.sub ((continuous_apply j).comp continuous_snd)).add continuous_const).div_const _)))
          exact hc.aestronglyMeasurable.mul he_int.aestronglyMeasurable
        have hint_s : Integrable (fun z => (K1 z.1 * F' z.2 s) * eAff z)
            (volume.restrict (affineSimplexProd k l)) :=
          Integrable.mono' (he_int.const_mul C1) (hmeas' s)
            (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC1 z s)
        have hmeas'' : AEStronglyMeasurable (fun z => (K1 z.1 * F'' z.2 s) * eAff z)
            (volume.restrict (affineSimplexProd k l)) := by
          have hc2 : Measurable c2KernelDeriv2 := by
            unfold c2KernelDeriv2
            refine Measurable.ite ?_ ?_ measurable_const
            · exact measurableSet_le continuous_abs.measurable measurable_const
            · fun_prop
          have hm : Measurable (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) => K1 z.1 * F'' z.2 s) := by
            dsimp only [K1, F'']
            refine Measurable.mul ?_ ?_
            · exact meas_finset_prod Finset.univ fun i _ =>
                measurable_const.mul (continuous_c2Kernel.measurable.comp
                  ((measurable_const.sub ((measurable_pi_apply i).comp measurable_fst)).div_const _))
            · exact meas_finset_sum Finset.univ fun i _ =>
                Measurable.add
                  ((measurable_const.mul (hc2.comp
                    (((measurable_const.sub ((measurable_pi_apply i).comp measurable_snd)).add measurable_const).div_const _))).mul
                    (meas_finset_prod (Finset.univ.erase i) fun j _ =>
                      measurable_const.mul (continuous_c2Kernel.measurable.comp
                        (((measurable_const.sub ((measurable_pi_apply j).comp measurable_snd)).add measurable_const).div_const _))))
                  ((measurable_const.mul (continuous_c2KernelDeriv1.measurable.comp
                    (((measurable_const.sub ((measurable_pi_apply i).comp measurable_snd)).add measurable_const).div_const _))).mul
                    (meas_finset_sum (Finset.univ.erase i) fun j _ =>
                      (measurable_const.mul (continuous_c2KernelDeriv1.measurable.comp
                        (((measurable_const.sub ((measurable_pi_apply j).comp measurable_snd)).add measurable_const).div_const _))).mul
                        (meas_finset_prod ((Finset.univ.erase i).erase j) fun m _ =>
                          measurable_const.mul (continuous_c2Kernel.measurable.comp
                            (((measurable_const.sub ((measurable_pi_apply m).comp measurable_snd)).add measurable_const).div_const _)))))
          exact hm.aestronglyMeasurable.mul he_int.aestronglyMeasurable
        have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (s := Set.univ) (F := fun r z => (K1 z.1 * F' z.2 r) * eAff z)
          (F' := fun r z => (K1 z.1 * F'' z.2 r) * eAff z)
          (bound := fun z => C2 * eAff z) (x₀ := s)
          (μ := volume.restrict (affineSimplexProd k l))
          Filter.univ_mem (Filter.Eventually.of_forall hmeas') hint_s hmeas''
          (Filter.Eventually.of_forall fun z r _ => by rw [Real.norm_eq_abs]; exact hF''_bd z r)
          (he_int.const_mul C2)
          (Filter.Eventually.of_forall fun z r _ =>
            (((hasDerivAt_prod_c2Kernel hρ₂ (fun j => contractAffine l η v₀ j - z.2 j) b_dir r).2.const_mul
              (K1 z.1)).mul_const (eAff z)))
        exact hdom.2
      -- Bound `|Φ''(s)| ≤ β * ∑ ξ_j²`
      have hΦ''_le : ∀ s : ℝ, |Φ'' s| ≤ β * ∑ j : Fin (l - 1), ξ j ^ 2 := fun s => by
        dsimp only [Φ'']
        set C2 := (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) * ρ₁⁻¹ ^ (k - 1) * ρ₂⁻¹ ^ (l + 1) *
          (((l - 1 : ℕ) : ℝ) * ∑ j : Fin (l - 1), ξ j ^ 2)
        calc |∫ z in affineSimplexProd k l, (K1 z.1 * F'' z.2 s) * eAff z|
            ≤ ∫ z in affineSimplexProd k l, |(K1 z.1 * F'' z.2 s) * eAff z| :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ z in affineSimplexProd k l, C2 * eAff z :=
              MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (he_int.const_mul C2) (Filter.Eventually.of_forall fun z => hF''_bd z s)
          _ = C2 * ∫ z in affineSimplexProd k l, eAff z := MeasureTheory.integral_const_mul _ _
          _ = β * ∑ j : Fin (l - 1), ξ j ^ 2 := by dsimp only [C2, β]; ring
      -- Apply `concaveOn_of_deriv2_nonpos` to `ψ(s) = -Φ(s) - (β/2) ∑ (γ s j - c_l j)²` on `[0, 1]`!
      let ψ : ℝ → ℝ := fun s => -Φ s - (β / 2) * ∑ j : Fin (l - 1), (γ s j - enclosingCenter l j) ^ 2
      let ψ' : ℝ → ℝ := fun s => -Φ' s - β * ∑ j : Fin (l - 1), (γ s j - enclosingCenter l j) * ξ j
      let ψ'' : ℝ → ℝ := fun s => -Φ'' s - β * ∑ j : Fin (l - 1), ξ j ^ 2
      have hψ_d1 : ∀ s, HasDerivAt ψ (ψ' s) s := fun s => by
        have hq : HasDerivAt (fun r => ∑ j : Fin (l - 1), (γ r j - enclosingCenter l j) ^ 2)
            (∑ j : Fin (l - 1), 2 * (γ s j - enclosingCenter l j) * ξ j) s := by
          refine HasDerivAt.fun_sum fun j _ => ?_
          have hlin : HasDerivAt (fun r => γ r j - enclosingCenter l j) (ξ j) s := by
            convert ((hasDerivAt_const s (v₀ j)).add ((hasDerivAt_id s).mul_const (ξ j))).sub
              (hasDerivAt_const s (enclosingCenter l j)) using 1
            · funext r; simp [γ]
            · ring
          convert hlin.pow 2 using 1; ring
        convert (hΦ_deriv s).neg.sub (hq.const_mul (β / 2)) using 1
        dsimp only [ψ']
        have h2 : ∑ j : Fin (l - 1), 2 * (γ s j - enclosingCenter l j) * ξ j =
            2 * ∑ j : Fin (l - 1), (γ s j - enclosingCenter l j) * ξ j := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
        rw [h2]; ring
      have hψ_d2 : ∀ s, HasDerivAt ψ' (ψ'' s) s := fun s => by
        have hq : HasDerivAt (fun r => ∑ j : Fin (l - 1), (γ r j - enclosingCenter l j) * ξ j)
            (∑ j : Fin (l - 1), ξ j ^ 2) s := by
          refine HasDerivAt.fun_sum fun j _ => ?_
          have hlin : HasDerivAt (fun r => γ r j - enclosingCenter l j) (ξ j) s := by
            convert ((hasDerivAt_const s (v₀ j)).add ((hasDerivAt_id s).mul_const (ξ j))).sub
              (hasDerivAt_const s (enclosingCenter l j)) using 1
            · funext r; simp [γ]
            · ring
          convert hlin.mul_const (ξ j) using 1; ring
        exact (hΦ'_deriv s).neg.sub (hq.const_mul β)
      have hψ_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ψ := by
        refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
          (continuous_iff_continuousAt.mpr fun s => (hψ_d1 s).continuousAt).continuousOn
          (fun s _ => (hψ_d1 s).differentiableAt.differentiableWithinAt)
          (fun s _ => (by
            have h1 : deriv ψ = ψ' := funext fun r => (hψ_d1 r).deriv
            rw [h1]; exact (hψ_d2 s).differentiableAt.differentiableWithinAt))
          (fun s _ => by
            change deriv (deriv ψ) s ≤ 0
            have h1 : deriv ψ = ψ' := funext fun r => (hψ_d1 r).deriv
            have h2 : deriv (deriv ψ) s = ψ'' s := by rw [h1]; exact (hψ_d2 s).deriv
            rw [h2]; dsimp only [ψ'']
            linarith [(abs_le.mp (hΦ''_le s)).1])
      have hstep := hψ_conc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hstep
      have hγ0 : γ 0 = v₀ := by funext j; simp [γ]
      have hγ1 : γ 1 = v₁ := by funext j; simp [γ, ξ]
      have hγt : γ t = fun j => t * v₁ j + (1 - t) * v₀ j := by funext j; simp [γ, ξ]; ring
      dsimp only [ψ, Φ] at hstep
      rw [hγ0, hγ1, hγt] at hstep
      linarith
    -- 5. Construct `gTilde : ProbDist (Fin k) → ProbDist (Fin l) → ℝ` and prove it is `IsSepConcave` and `≥ h`!
    let gTilde : ProbDist (Fin k) → ProbDist (Fin l) → ℝ := fun a b =>
      let u := affineOfProbDist (by omega : 1 ≤ k) a
      let v := affineOfProbDist (by omega : 1 ≤ l) b
      moll hAff (u, v) + (β / 2) * (enclosingRadiusSq l - ∑ j : Fin (l - 1), (v j - enclosingCenter l j) ^ 2) + ω η
    have hgTilde_ge : ∀ a b, h a b ≤ gTilde a b := fun a b => by
      dsimp only [gTilde]
      have hu := affineOfProbDist_mem (by omega : 1 ≤ k) a
      have hv := affineOfProbDist_mem (by omega : 1 ≤ l) b
      have hpr := (abs_le.mp (hprox (affineOfProbDist (by omega : 1 ≤ k) a, affineOfProbDist (by omega : 1 ≤ l) b) ⟨hu, hv⟩)).1
      have hR := sqNorm_sub_enclosingCenter_le hl hv
      have hβ0 : 0 ≤ β := by
        dsimp only [β]
        exact mul_nonneg (by positivity)
          (MeasureTheory.setIntegral_nonneg hS_meas fun z _ => he_nn z)
      have hAff_ab : hAff (affineOfProbDist (by omega : 1 ≤ k) a, affineOfProbDist (by omega : 1 ≤ l) b) = h a b := by
        have hmem : (affineOfProbDist (by omega : 1 ≤ k) a, affineOfProbDist (by omega : 1 ≤ l) b) ∈ affineSimplexProd k l := ⟨hu, hv⟩
        simp only [hAff, hmem, dite_true, probDistOfAffine_affineOfProbDist]
      rw [hAff_ab] at hpr
      nlinarith
    have hgTilde_sep : IsSepConcave gTilde := by
      refine ⟨isConcaveA_of_binary ?_, isConcaveB_of_binary ?_⟩
      · intro b t ht0 ht1 a₁ a₂
        dsimp only [gTilde]
        have hu1 := affineOfProbDist_mem (by omega : 1 ≤ k) a₁
        have hu2 := affineOfProbDist_mem (by omega : 1 ≤ k) a₂
        have hv := affineOfProbDist_mem (by omega : 1 ≤ l) b
        have haff_mix : affineOfProbDist (by omega : 1 ≤ k) (probMix t ht0 ht1 a₁ a₂) =
            fun i => t * affineOfProbDist (by omega : 1 ≤ k) a₁ i + (1 - t) * affineOfProbDist (by omega : 1 ≤ k) a₂ i := by
          funext i; rfl
        rw [haff_mix]
        have hconc := hmoll_conc_u (affineOfProbDist (by omega : 1 ≤ l) b) hv t ht0 ht1
          (affineOfProbDist (by omega : 1 ≤ k) a₁) (affineOfProbDist (by omega : 1 ≤ k) a₂) hu1 hu2
        linarith
      · intro a t ht0 ht1 b₁ b₂
        dsimp only [gTilde]
        have hu := affineOfProbDist_mem (by omega : 1 ≤ k) a
        have hv1 := affineOfProbDist_mem (by omega : 1 ≤ l) b₁
        have hv2 := affineOfProbDist_mem (by omega : 1 ≤ l) b₂
        have haff_mix : affineOfProbDist (by omega : 1 ≤ l) (probMix t ht0 ht1 b₁ b₂) =
            fun j => t * affineOfProbDist (by omega : 1 ≤ l) b₁ j + (1 - t) * affineOfProbDist (by omega : 1 ≤ l) b₂ j := by
          funext j; rfl
        rw [haff_mix]
        -- Decompose `moll hAff = moll hHatAff - moll eAff`!
        have hmoll_decomp : ∀ x, moll hAff x = moll hHatAff x - moll eAff x := by
          intro x
          dsimp only [moll]
          have hK_bd : ∀ w : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ), prodC2Kernel ρ₁ ρ₂ w ≤
              (ρ₁⁻¹ * (35 / 32 : ℝ)) ^ (k - 1) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1) := by
            intro w; unfold prodC2Kernel
            refine mul_le_mul ?_ ?_
              (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₂.le) (c2Kernel_nonneg _)) (by positivity)
            · calc ∏ i : Fin (k - 1), ρ₁⁻¹ * c2Kernel (w.1 i / ρ₁)
                  ≤ ∏ _i : Fin (k - 1), (ρ₁⁻¹ * (35 / 32 : ℝ)) :=
                    finset_prod_le_prod Finset.univ
                      (fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₁.le) (c2Kernel_nonneg _))
                      fun i _ => mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₁.le)
                _ = _ := by simp
            · calc ∏ j : Fin (l - 1), ρ₂⁻¹ * c2Kernel (w.2 j / ρ₂)
                  ≤ ∏ _j : Fin (l - 1), (ρ₂⁻¹ * (35 / 32 : ℝ)) :=
                    finset_prod_le_prod Finset.univ
                      (fun _ _ => mul_nonneg (inv_nonneg.mpr hρ₂.le) (c2Kernel_nonneg _))
                      fun j _ => mul_le_mul_of_nonneg_left (c2Kernel_le _) (inv_nonneg.mpr hρ₂.le)
                _ = _ := by simp
          have hcontK : Continuous (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
              prodC2Kernel ρ₁ ρ₂ (contractAffine k η x.1 - z.1, contractAffine l η x.2 - z.2)) := by
            unfold prodC2Kernel
            refine Continuous.mul ?_ ?_
            · exact cont_finset_prod Finset.univ fun i _ =>
                continuous_const.mul (continuous_c2Kernel.comp
                  ((continuous_const.sub ((continuous_apply i).comp continuous_fst)).div_const _))
            · exact cont_finset_prod Finset.univ fun j _ =>
                continuous_const.mul (continuous_c2Kernel.comp
                  ((continuous_const.sub ((continuous_apply j).comp continuous_snd)).div_const _))
          have hi1 : IntegrableOn (fun z => prodC2Kernel ρ₁ ρ₂ (contractAffine k η x.1 - z.1,
              contractAffine l η x.2 - z.2) * hHatAff z) (affineSimplexProd k l) volume :=
            Integrable.mono' (hHatAff_int.norm.const_mul
              ((ρ₁⁻¹ * (35 / 32 : ℝ)) ^ (k - 1) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1)))
              (hcontK.aestronglyMeasurable.mul hHatAff_int.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun z => by
                rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (prodC2Kernel_nonneg hρ₁ hρ₂ _)]
                exact mul_le_mul_of_nonneg_right (hK_bd _) (norm_nonneg _))
          have hi2 : IntegrableOn (fun z => prodC2Kernel ρ₁ ρ₂ (contractAffine k η x.1 - z.1,
              contractAffine l η x.2 - z.2) * eAff z) (affineSimplexProd k l) volume :=
            Integrable.mono' (he_int.norm.const_mul
              ((ρ₁⁻¹ * (35 / 32 : ℝ)) ^ (k - 1) * (ρ₂⁻¹ * (35 / 32 : ℝ)) ^ (l - 1)))
              (hcontK.aestronglyMeasurable.mul he_int.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun z => by
                rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (prodC2Kernel_nonneg hρ₁ hρ₂ _)]
                exact mul_le_mul_of_nonneg_right (hK_bd _) (norm_nonneg _))
          exact (MeasureTheory.setIntegral_congr_fun hS_meas fun z _ => by rw [hAff_eq z]; ring).trans
            (MeasureTheory.integral_sub hi1 hi2)
        rw [hmoll_decomp, hmoll_decomp, hmoll_decomp]
        have hc1 := hmoll_hHat_conc_v (affineOfProbDist (by omega : 1 ≤ k) a) hu t ht0 ht1
          (affineOfProbDist (by omega : 1 ≤ l) b₁) (affineOfProbDist (by omega : 1 ≤ l) b₂) hv1 hv2
        have hc2 := hE_quad_conc (affineOfProbDist (by omega : 1 ≤ k) a) (affineOfProbDist (by omega : 1 ≤ l) b₂) (affineOfProbDist (by omega : 1 ≤ l) b₁) t ht0 ht1
        linarith
    -- 6. Apply `sconc_le_of_isSepConcave` and simplify `β * R_l² / 2`!
    have hsconc_le := sconc_le_of_isSepConcave hM_ub hgTilde_sep hgTilde_ge a₀ b₀
    have hpr0 := (abs_le.mp (hprox (affineOfProbDist (by omega : 1 ≤ k) a₀, affineOfProbDist (by omega : 1 ≤ l) b₀)
      ⟨affineOfProbDist_mem (by omega : 1 ≤ k) a₀, affineOfProbDist_mem (by omega : 1 ≤ l) b₀⟩)).2
    have hAff0 : hAff (affineOfProbDist (by omega : 1 ≤ k) a₀, affineOfProbDist (by omega : 1 ≤ l) b₀) = h a₀ b₀ := by
      have hmem : (affineOfProbDist (by omega : 1 ≤ k) a₀, affineOfProbDist (by omega : 1 ≤ l) b₀) ∈ affineSimplexProd k l :=
        ⟨affineOfProbDist_mem (by omega : 1 ≤ k) a₀, affineOfProbDist_mem (by omega : 1 ≤ l) b₀⟩
      simp only [hAff, hmem, dite_true, probDistOfAffine_affineOfProbDist]
    rw [hAff0] at hpr0
    have hsq_nn : 0 ≤ ∑ j : Fin (l - 1), (affineOfProbDist (by omega : 1 ≤ l) b₀ j - enclosingCenter l j) ^ 2 :=
      sum_nonneg fun j _ => sq_nonneg _
    have hβ0 : 0 ≤ β := mul_nonneg (by positivity)
      (MeasureTheory.setIntegral_nonneg hS_meas fun z _ => he_nn z)
    have hgTilde_ub : gTilde a₀ b₀ - h a₀ b₀ ≤ 2 * ω η + β * enclosingRadiusSq l / 2 := by
      dsimp only [gTilde]; nlinarith
    have hβ_bound : β * enclosingRadiusSq l / 2 ≤
        ((1 - ε₀) ^ (-(k + l : ℤ)) *
          (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l)))) *
          ∫ z in affineSimplexProd k l, eAff z := by
      have hint_nn : 0 ≤ ∫ z in affineSimplexProd k l, eAff z :=
        MeasureTheory.setIntegral_nonneg hS_meas fun z _ => he_nn z
      have hvol_eq : (volume (affineSimplexProd k l)).toReal =
          1 / ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (l - 1) : ℝ)) :=
        volume_affineSimplexProd k l
      have h1m_pos : 0 < 1 - ε₀ := by linarith
      have hρ_pow : ρ₁⁻¹ ^ (k - 1) * ρ₂⁻¹ ^ (l + 1) =
          (1 - ε₀) ^ (-(k + l : ℤ)) * η⁻¹ ^ (k + l) *
            ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ^ (k - 1) * ((l : ℝ) * ((l - 1 : ℕ) : ℝ)) ^ (l + 1) := by
        dsimp only [ρ₁, ρ₂]
        rw [inv_div, inv_div, div_pow, div_pow]
        have hexp : (k - 1) + (l + 1) = k + l := by omega
        have hz : (1 - ε₀) ^ (-(k + l : ℤ)) = ((1 - ε₀) ^ (k + l))⁻¹ := by
          rw [show -(k + l : ℤ) = -((k + l : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        rw [hz, inv_pow]
        simp_rw [mul_pow]
        have hpow_1m : (1 - ε₀) ^ (k - 1) * (1 - ε₀) ^ (l + 1) = (1 - ε₀) ^ (k + l) := by
          rw [← pow_add, hexp]
        have hpow_η : η ^ (k - 1) * η ^ (l + 1) = η ^ (k + l) := by
          rw [← pow_add, hexp]
        have hne1 : (1 - ε₀) ^ (k + l) ≠ 0 := pow_ne_zero _ h1m_pos.ne'
        have hne2 : η ^ (k + l) ≠ 0 := pow_ne_zero _ hη0.ne'
        have hne1a : (1 - ε₀) ^ (k - 1) ≠ 0 := pow_ne_zero _ h1m_pos.ne'
        have hne1b : (1 - ε₀) ^ (l + 1) ≠ 0 := pow_ne_zero _ h1m_pos.ne'
        have hne2a : η ^ (k - 1) ≠ 0 := pow_ne_zero _ hη0.ne'
        have hne2b : η ^ (l + 1) ≠ 0 := pow_ne_zero _ hη0.ne'
        field_simp [hne1, hne2, hne1a, hne1b, hne2a, hne2b]
        rw [← hpow_1m, ← hpow_η]; ring
      have hcast_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
        have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
        linarith
      have hcast_l : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
        have : l - 1 + 1 = l := Nat.sub_add_cancel (by omega)
        have : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by exact_mod_cast this
        linarith
      have hcoeff : (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) * ((l - 1 : ℕ) : ℝ) *
          ρ₁⁻¹ ^ (k - 1) * ρ₂⁻¹ ^ (l + 1) * enclosingRadiusSq l / 2 ≤
          (1 - ε₀) ^ (-(k + l : ℤ)) *
            (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l))) := by
        rw [hvol_eq, mul_assoc (3675 / 512 * (35 / 32) ^ (k + l - 4) * ((l - 1 : ℕ) : ℝ))
          (ρ₁⁻¹ ^ (k - 1)) (ρ₂⁻¹ ^ (l + 1)), hρ_pow]
        unfold kappaConst
        have hmax_le : enclosingRadiusSq l * ((l : ℝ) - 1) ^ 3 * (l : ℝ) ^ 2 ≤
            max (enclosingRadiusSq k * ((k : ℝ) - 1) ^ 3 * (k : ℝ) ^ 2)
                (enclosingRadiusSq l * ((l : ℝ) - 1) ^ 3 * (l : ℝ) ^ 2) := le_max_right _ _
        have hpow_l : ((l : ℝ) * ((l - 1 : ℕ) : ℝ)) ^ (l + 1) =
            ((l : ℝ) * ((l : ℝ) - 1)) ^ (l - 1) * ((l : ℝ) ^ 2 * ((l : ℝ) - 1) ^ 2) := by
          rw [hcast_l]
          have : l + 1 = (l - 1) + 2 := by omega
          rw [this, pow_add]; ring
        have hfac_ne : (Nat.factorial (k - 1) : ℝ) * (Nat.factorial (l - 1) : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hη_ne : η ^ (k + l) ≠ 0 := pow_ne_zero _ hη0.ne'
        rw [hpow_l, hcast_k, hcast_l]
        have hsimp_rhs : (1 - ε₀) ^ (-(k + l : ℤ)) *
            ((3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) *
              (((k : ℝ) * ((k : ℝ) - 1)) ^ (k - 1) * ((l : ℝ) * ((l : ℝ) - 1)) ^ (l - 1) /
                ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (l - 1) : ℝ))) *
              max (enclosingRadiusSq k * ((k : ℝ) - 1) ^ 3 * (k : ℝ) ^ 2)
                  (enclosingRadiusSq l * ((l : ℝ) - 1) ^ 3 * (l : ℝ) ^ 2) /
              (2 * (1 / ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (l - 1) : ℝ))) * η ^ (k + l))) =
            ((1 - ε₀) ^ (-(k + l : ℤ)) * η⁻¹ ^ (k + l) * (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) *
              ((k : ℝ) * ((k : ℝ) - 1)) ^ (k - 1) * ((l : ℝ) * ((l : ℝ) - 1)) ^ (l - 1) / 2) *
              max (enclosingRadiusSq k * ((k : ℝ) - 1) ^ 3 * (k : ℝ) ^ 2)
                  (enclosingRadiusSq l * ((l : ℝ) - 1) ^ 3 * (l : ℝ) ^ 2) := by
          rw [inv_pow]; field_simp [hfac_ne, hη_ne]
        rw [hsimp_rhs]
        have hsimp_lhs : (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) * ((l : ℝ) - 1) *
            ((1 - ε₀) ^ (-(k + l : ℤ)) * η⁻¹ ^ (k + l) * ((k : ℝ) * ((k : ℝ) - 1)) ^ (k - 1) *
              (((l : ℝ) * ((l : ℝ) - 1)) ^ (l - 1) * ((l : ℝ) ^ 2 * ((l : ℝ) - 1) ^ 2))) *
            enclosingRadiusSq l / 2 =
            ((1 - ε₀) ^ (-(k + l : ℤ)) * η⁻¹ ^ (k + l) * (3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) *
              ((k : ℝ) * ((k : ℝ) - 1)) ^ (k - 1) * ((l : ℝ) * ((l : ℝ) - 1)) ^ (l - 1) / 2) *
              (enclosingRadiusSq l * ((l : ℝ) - 1) ^ 3 * (l : ℝ) ^ 2) := by ring
        rw [hsimp_lhs]
        have hpos_pref : 0 ≤ (1 - ε₀) ^ (-(k + l : ℤ)) * η⁻¹ ^ (k + l) * (3675 / 512 : ℝ) *
            (35 / 32 : ℝ) ^ (k + l - 4) * ((k : ℝ) * ((k : ℝ) - 1)) ^ (k - 1) *
            ((l : ℝ) * ((l : ℝ) - 1)) ^ (l - 1) / 2 := by
          have hk1' : 0 ≤ (k : ℝ) - 1 := by linarith [hcast_k, hk1_pos]
          have hl1' : 0 ≤ (l : ℝ) - 1 := by linarith [hcast_l, hl1_pos]
          positivity
        exact mul_le_mul_of_nonneg_left hmax_le hpos_pref
      calc β * enclosingRadiusSq l / 2
          = ((3675 / 512 : ℝ) * (35 / 32 : ℝ) ^ (k + l - 4) * ((l - 1 : ℕ) : ℝ) *
              ρ₁⁻¹ ^ (k - 1) * ρ₂⁻¹ ^ (l + 1) * enclosingRadiusSq l / 2) *
              ∫ z in affineSimplexProd k l, eAff z := by dsimp only [β]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hint_nn
    linarith
  -- Let `ε₀ = 1 / (n + 2) → 0⁺` to obtain the exact Eq. (12) bound!
  set C_final := (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l))) *
    ∫ z in affineSimplexProd k l, eAff z
  have htend : Filter.Tendsto (fun n : ℕ =>
      2 * ω η + (1 - (1 : ℝ) / ((n : ℝ) + 2)) ^ (-(k + l : ℤ)) * C_final)
      Filter.atTop (𝓝 (2 * ω η + 1 * C_final)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
      refine h.congr fun n => ?_
      simp [Function.comp_apply, Nat.cast_add]
    have h1 : Filter.Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    have hpow : Filter.Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n : ℝ) + 2)) ^ (-(k + l : ℤ)))
        Filter.atTop (𝓝 ((1 : ℝ) ^ (-(k + l : ℤ)))) :=
      h1.zpow₀ (-(k + l : ℤ)) (Or.inl one_ne_zero)
    rw [one_zpow] at hpow
    exact tendsto_const_nhds.add (hpow.mul_const C_final)
  rw [one_mul] at htend
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hε0 : 0 < (1 : ℝ) / ((n : ℝ) + 2) := div_pos one_pos hn_pos
  have hε1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn_pos]; linarith
  have hstep := hEps ((1 : ℝ) / ((n : ℝ) + 2)) hε0 hε1
  dsimp only [C_final]
  linarith

/-- Symmetric version of **Theorem 1** when `h` is concave in its second factor `b`
and `e = conc_a(h) - h`. -/
theorem theorem1_l1_defect_stability_right {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (h : ProbDist (Fin k) → ProbDist (Fin l) → ℝ)
    (h_cont : ContinuousOn (fun z : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) =>
      if hz : z ∈ affineSimplexProd k l then
        h (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
      else 0) (affineSimplexProd k l))
    {ω : ℝ → ℝ}
    (hmod : ∀ a a' b b' (v : ℝ), 0 ≤ v →
      (∀ x, |a.pmf x - a'.pmf x| ≤ v) → (∀ y, |b.pmf y - b'.pmf y| ≤ v) →
      |h a b - h a' b'| ≤ ω v)
    (hconc_b : ∀ a t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) b₁ b₂,
      t * h a b₁ + (1 - t) * h a b₂ ≤ h a (probMix t ht0 ht1 b₁ b₂))
    (h_bdd : ∃ M : ℝ, ∀ a b, |h a b| ≤ M)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let hHat : ProbDist (Fin k) → ProbDist (Fin l) → ℝ := fun a b => concA h a b
    let eAff : (Fin (k - 1) → ℝ) × (Fin (l - 1) → ℝ) → ℝ := fun z =>
      if hz : z ∈ affineSimplexProd k l then
        hHat (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2) -
        h (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2)
      else 0
    ∀ (he_int : IntegrableOn eAff (affineSimplexProd k l) volume) (a : ProbDist (Fin k)) (b : ProbDist (Fin l)),
      sconc h a b - h a b ≤
        2 * ω η +
          (kappaConst k l / (2 * (volume (affineSimplexProd k l)).toReal * η ^ (k + l))) *
            ∫ z in affineSimplexProd k l, eAff z := by
  intro hHat eAff he_int a₀ b₀
  let hSwap : ProbDist (Fin l) → ProbDist (Fin k) → ℝ := fun b a => h a b
  have hcont_swap : ContinuousOn (fun z : (Fin (l - 1) → ℝ) × (Fin (k - 1) → ℝ) =>
      if hz : z ∈ affineSimplexProd l k then
        hSwap (probDistOfAffine (by omega : 1 ≤ l) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ k) z.2 hz.2)
      else 0) (affineSimplexProd l k) := by
    have hEq : (fun z : (Fin (l - 1) → ℝ) × (Fin (k - 1) → ℝ) =>
        if hz : z ∈ affineSimplexProd l k then
          hSwap (probDistOfAffine (by omega : 1 ≤ l) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ k) z.2 hz.2)
        else 0) = (fun z => (if hz : z ∈ affineSimplexProd k l then
          h (probDistOfAffine (by omega : 1 ≤ k) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ l) z.2 hz.2) else 0)) ∘ Prod.swap := by
      funext ⟨v, u⟩
      by_cases h1 : (v, u) ∈ affineSimplexProd l k
      · have h2 : (u, v) ∈ affineSimplexProd k l := ⟨h1.2, h1.1⟩
        simp [h1, h2, hSwap]
      · have h2 : (u, v) ∉ affineSimplexProd k l := fun hc => h1 ⟨hc.2, hc.1⟩
        simp [h1, h2]
    rw [hEq]
    exact h_cont.comp continuous_swap.continuousOn fun ⟨v, u⟩ h => ⟨h.2, h.1⟩
  have hmod_swap : ∀ b b' a a' (v : ℝ), 0 ≤ v →
      (∀ y, |b.pmf y - b'.pmf y| ≤ v) → (∀ x, |a.pmf x - a'.pmf x| ≤ v) →
      |hSwap b a - hSwap b' a'| ≤ ω v := fun b b' a a' v hv hb ha => hmod a a' b b' v hv ha hb
  have hbdd_swap : ∃ M : ℝ, ∀ b a, |hSwap b a| ≤ M := by
    obtain ⟨M, hM⟩ := h_bdd; exact ⟨M, fun b a => hM a b⟩
  -- Relate `concB hSwap b a = concA h a b` and `sconc hSwap b a = sconc h a b`
  have hconcB_swap : ∀ b a, concB hSwap b a = concA h a b := fun b a => by
    unfold concB concA; congr 1
  have hsconc_swap : ∀ b a, sconc hSwap b a = sconc h a b := fun b a => by
    unfold sconc
    congr 1; ext y; constructor
    · rintro ⟨g, hg_sep, hg_ge, rfl⟩
      exact ⟨fun a' b' => g b' a',
        ⟨fun a' b' m v child hbary => hg_sep.2 b' a' m v child hbary,
         fun a' b' m v child hbary => hg_sep.1 b' a' m v child hbary⟩,
        fun a' b' => hg_ge b' a', rfl⟩
    · rintro ⟨g, hg_sep, hg_ge, rfl⟩
      exact ⟨fun b' a' => g a' b',
        ⟨fun b' a' m v child hbary => hg_sep.2 a' b' m v child hbary,
         fun b' a' m v child hbary => hg_sep.1 a' b' m v child hbary⟩,
        fun b' a' => hg_ge a' b', rfl⟩
  let eAffSwap : (Fin (l - 1) → ℝ) × (Fin (k - 1) → ℝ) → ℝ := fun z =>
    if hz : z ∈ affineSimplexProd l k then
      concB hSwap (probDistOfAffine (by omega : 1 ≤ l) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ k) z.2 hz.2) -
      hSwap (probDistOfAffine (by omega : 1 ≤ l) z.1 hz.1) (probDistOfAffine (by omega : 1 ≤ k) z.2 hz.2)
    else 0
  have heSwap_eq : eAffSwap = eAff ∘ Prod.swap := by
    funext ⟨v, u⟩
    by_cases h1 : (v, u) ∈ affineSimplexProd l k
    · have h2 : (u, v) ∈ affineSimplexProd k l := ⟨h1.2, h1.1⟩
      simp [eAffSwap, eAff, h1, h2, hconcB_swap, hHat, hSwap]
    · have h2 : (u, v) ∉ affineSimplexProd k l := fun hc => h1 ⟨hc.2, hc.1⟩
      simp [eAffSwap, eAff, h1, h2]
  have hmp_swap : MeasurePreserving (Prod.swap : (Fin (l - 1) → ℝ) × (Fin (k - 1) → ℝ) → _) volume volume :=
    Measure.measurePreserving_swap
  have hpre_swap : Prod.swap ⁻¹' affineSimplexProd k l = affineSimplexProd l k := by
    ext ⟨v, u⟩; simp [affineSimplexProd, and_comm]
  have he_int_swap : IntegrableOn eAffSwap (affineSimplexProd l k) volume := by
    rw [heSwap_eq, ← hpre_swap]
    exact (hmp_swap.integrableOn_comp_preimage (MeasurableEquiv.prodComm).measurableEmbedding).mpr he_int
  have hint_swap : ∫ z in affineSimplexProd l k, eAffSwap z = ∫ z in affineSimplexProd k l, eAff z := by
    rw [heSwap_eq, ← hpre_swap]
    exact hmp_swap.setIntegral_preimage_emb (MeasurableEquiv.prodComm).measurableEmbedding eAff (affineSimplexProd k l)
  have hvol_swap : (volume (affineSimplexProd l k)).toReal = (volume (affineSimplexProd k l)).toReal := by
    rw [volume_affineSimplexProd l k, volume_affineSimplexProd k l, mul_comm (Nat.factorial (l - 1) : ℝ)]
  have hmain := theorem1_l1_defect_stability_left hl hk hSwap hcont_swap hmod_swap hconc_b hbdd_swap
    hη0 hη1 he_int_swap b₀ a₀
  rw [hsconc_swap, kappaConst_symm l k, hvol_swap, add_comm l k] at hmain
  simpa [eAffSwap, hint_swap, hSwap] using hmain

end Theorem1

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
