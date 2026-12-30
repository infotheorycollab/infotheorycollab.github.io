import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueKernels
import Lean.Util.CollectAxioms

/-! Expectation and iterated expectation for nonnegative unit-bounded PMF tests. -/

open Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprExpectation {X : Type*} (P : PMF X) (f : X → ℝ) : ℝ :=
  ∑' x, (P x).toReal * f x

private def ennExpectation {X : Type*} (P : PMF X) (f : X → ℝ) : ℝ≥0∞ :=
  ∑' x, P x * ENNReal.ofReal (f x)

private theorem enn_expectation_le_one {X : Type*} (P : PMF X) (f : X → ℝ)
    (hf : ∀ x, f x ≤ 1) : ennExpectation P f ≤ 1 := by
  unfold ennExpectation
  calc
    _ ≤ ∑' x, P x * 1 := by
      apply ENNReal.tsum_le_tsum
      intro x
      have h : ENNReal.ofReal (f x) ≤ 1 := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hf x)
      gcongr
    _ = 1 := by simp only [mul_one, PMF.tsum_coe]

private theorem expectation_eq_toReal {X : Type*} (P : PMF X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) : mprExpectation P f = (ennExpectation P f).toReal := by
  unfold mprExpectation ennExpectation
  rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (P.apply_ne_top x) ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf _)]

theorem mpr_expectation_unit {X : Type*} (P : PMF X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) : mprExpectation P f ∈ Icc (0 : ℝ) 1 := by
  rw [expectation_eq_toReal P f (fun x => (hf x).1)]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.one_ne_top
    (enn_expectation_le_one P f (fun x => (hf x).2))
  simpa only [ENNReal.toReal_one] using h

theorem mpr_expectation_bind {X Y : Type*} (P : PMF X) (K : X → PMF Y)
    (f : Y → ℝ) (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1) :
    mprExpectation (P.bind K) f = mprExpectation P (fun x => mprExpectation (K x) f) := by
  rw [expectation_eq_toReal _ _ (fun x => (hf x).1),
    expectation_eq_toReal _ _ (fun x => (mpr_expectation_unit _ _ hf).1)]
  congr 1
  unfold ennExpectation
  have hLift (x : X) : ENNReal.ofReal (mprExpectation (K x) f) = ennExpectation (K x) f := by
    rw [expectation_eq_toReal _ _ (fun y => (hf y).1), ENNReal.ofReal_toReal]
    exact ((enn_expectation_le_one (K x) f (fun y => (hf y).2)).trans_lt ENNReal.one_lt_top).ne
  simp only [hLift, PMF.bind_apply]
  simp_rw [ennExpectation, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

theorem mpr_expectation_pure {X : Type*} (x : X) (f : X → ℝ) :
    mprExpectation (PMF.pure x) f = f x := by
  classical
  rw [mprExpectation, tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy, Ne.symm hy]

theorem mpr_expectation_map {X Y : Type*} (P : PMF X) (g : X → Y) (f : Y → ℝ)
    (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1) :
    mprExpectation (P.map g) f = mprExpectation P (fun x => f (g x)) := by
  change mprExpectation (P.bind (fun x => PMF.pure (g x))) f = _
  rw [mpr_expectation_bind P _ _ hf]
  simp only [mpr_expectation_pure]

theorem mpr_expectation_mono {X : Type*} (P : PMF X) (f g : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) (hle : ∀ x, f x ≤ g x) :
    mprExpectation P f ≤ mprExpectation P g := by
  rw [expectation_eq_toReal P f hf, expectation_eq_toReal P g (fun x => (hg x).1)]
  apply ENNReal.toReal_mono ((enn_expectation_le_one P g (fun x => (hg x).2)).trans_lt ENNReal.one_lt_top).ne
  apply ENNReal.tsum_le_tsum
  intro x
  have h := ENNReal.ofReal_le_ofReal (hle x)
  gcongr

theorem mpr_expectation_mul_left {X : Type*} (P : PMF X) (a : ℝ) (f : X → ℝ) :
    mprExpectation P (fun x => a * f x) = a * mprExpectation P f := by
  unfold mprExpectation
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  ring

/-- Affine functions of a bounded test have the expected affine mean. -/
theorem mpr_expectation_affine {X : Type*} (P : PMF X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    mprExpectation P (fun x => a + b * f x) = a + b * mprExpectation P f := by
  have hs := ENNReal.summable_toReal P.tsum_coe_ne_top
  have hweighted := hs.of_nonneg_of_le
    (g := fun x => (P x).toReal * f x)
    (fun x => mul_nonneg ENNReal.toReal_nonneg (hf x).1)
    (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf x).2)
  unfold mprExpectation
  have hm (x : X) : (P x).toReal * (a + b * f x) =
      (P x).toReal * a + b * ((P x).toReal * f x) := by ring
  simp_rw [hm]
  rw [(hs.mul_right a).tsum_add (hweighted.mul_left b), tsum_mul_right, tsum_mul_left,
    ← ENNReal.tsum_toReal_eq P.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one, one_mul]

/-- Inclusion-exclusion for two conditional idle probabilities under an
arbitrary joint queue law. -/
theorem mpr_expectation_no_attempts {X : Type*} (P : PMF X) (f g : X → ℝ)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (a b : ℝ) :
    mprExpectation P (fun x => (1 - a * f x) * (1 - b * g x)) =
      1 - a * mprExpectation P f - b * mprExpectation P g +
        a * b * mprExpectation P (fun x => f x * g x) := by
  have hs := ENNReal.summable_toReal P.tsum_coe_ne_top
  have hWeighted (F : X → ℝ) (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1) :
      Summable (fun x => (P x).toReal * F x) :=
    hs.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hF x).1)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF x).2)
  have hsf := (hWeighted f hf).mul_left (-a)
  have hsg := (hWeighted g hg).mul_left (-b)
  have hfg (x : X) : f x * g x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hf x).1 (hg x).1, mul_le_one₀ (hf x).2 (hg x).1 (hg x).2⟩
  have hsfg := (hWeighted _ hfg).mul_left (a * b)
  have hstep (x : X) : (P x).toReal * ((1 - a * f x) * (1 - b * g x)) =
      ((P x).toReal + (-a) * ((P x).toReal * f x)) + (-b) * ((P x).toReal * g x) +
        (a * b) * ((P x).toReal * (f x * g x)) := by ring
  unfold mprExpectation
  simp_rw [hstep]
  rw [((hs.add hsf).add hsg).tsum_add hsfg, (hs.add hsf).tsum_add hsg, hs.tsum_add hsf,
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    ← ENNReal.tsum_toReal_eq P.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one]
  ring

theorem mpr_expectation_independent_product {X Y : Type*}
    (P : PMF X) (Q : PMF Y) (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1) :
    mprExpectation (mprIndependentPair P Q) (fun z => f z.1 * g z.2) =
      mprExpectation P f * mprExpectation Q g := by
  have hfg (z : X × Y) : f z.1 * g z.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hf _).1 (hg _).1, mul_le_one₀ (hf _).2 (hg _).1 (hg _).2⟩
  rw [mprIndependentPair, mpr_expectation_bind _ _ _ hfg]
  simp only [mpr_expectation_map _ _ _ hfg]
  unfold mprExpectation
  have hinner (x : X) : (∑' y, (Q y).toReal * (f x * g y)) =
      f x * ∑' y, (Q y).toReal * g y := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro y
    ring
  simp_rw [hinner, ← mul_assoc]
  rw [tsum_mul_right]

/-- A unit-bounded test with mean one equals one on the support. -/
theorem mpr_expectation_one_on_support {X : Type*} (P : PMF X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hE : mprExpectation P f = 1)
    (x : X) (hx : x ∈ P.support) : f x = 1 := by
  have hnon (y : X) : 0 ≤ (P y).toReal * (1 - f y) :=
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hf y).2)
  have hs := (ENNReal.summable_toReal P.tsum_coe_ne_top).of_nonneg_of_le hnon
    (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (sub_le_self _ (hf y).1))
  have hzero : (∑' y, (P y).toReal * (1 - f y)) = 0 := by
    have h := mpr_expectation_affine P f hf 1 (-1)
    rw [hE] at h
    simpa [mprExpectation, sub_eq_add_neg] using h
  have hprod := (hs.le_tsum x (fun y _ => hnon y)).trans_eq hzero
  have hpositive : 0 < (P x).toReal :=
    ENNReal.toReal_pos ((P.mem_support_iff x).mp hx) (P.apply_ne_top x)
  exact le_antisymm (hf x).2
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod hpositive))

open Lean Elab Command in
run_cmd do
  for n in [``mpr_expectation_unit, ``mpr_expectation_bind,
      ``mpr_expectation_pure, ``mpr_expectation_map, ``mpr_expectation_mono, ``mpr_expectation_mul_left,
      ``mpr_expectation_affine,
      ``mpr_expectation_no_attempts, ``mpr_expectation_independent_product,
      ``mpr_expectation_one_on_support] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
