import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueKernels
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.BoundedPmfExpectation
import Lean.Util.CollectAxioms

/-! The Channel B functional equation derived from the actual one-slot update. -/

open Set unitInterval
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprPairPGF (ν : PMF (ℕ × ℕ)) (x y : ℝ) : ℝ :=
  mprExpectation ν (fun q => x^q.1 * y^q.2)

def channelBHalfMarks : PMF (Bool × Bool) :=
  (mprBernoulli (⟨(1/2 : ℝ), by norm_num, by norm_num⟩ : I)).map fun b => (b, !b)

def channelBHalfKernel (lam₂ lam₃ : I) : (ℕ × ℕ) → PMF (ℕ × ℕ) :=
  mprInterfererKernel lam₂ lam₃ channelBHalfMarks

def mprBernoulliPairPGF (lam₂ lam₃ : I) (x y : ℝ) : ℝ :=
  (1 - (lam₂ : ℝ) + (lam₂ : ℝ)*x) * (1 - (lam₃ : ℝ) + (lam₃ : ℝ)*y)

private theorem mpr_expectation_coin (p : I) (f : Bool → ℝ) :
    mprExpectation (mprBernoulli p) f = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  simp only [mprExpectation, tsum_fintype, Fintype.sum_bool, mpr_bernoulli_apply,
    Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]

private theorem mpr_pgf_test_unit {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (q : ℕ × ℕ) : x^q.1 * y^q.2 ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg hy.1 _),
    (mul_le_mul (pow_le_one₀ hx.1 hx.2) (pow_le_one₀ hy.1 hy.2) (pow_nonneg hy.1 _) zero_le_one).trans_eq
      (mul_one _)⟩

private theorem mpr_pgf_test_summable (ν : PMF (ℕ × ℕ)) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Summable (fun q : ℕ × ℕ => (ν q).toReal * (x^q.1 * y^q.2)) := by
  have hu := (ENNReal.hasSum_toReal ν.tsum_coe_ne_top).summable
  refine hu.of_nonneg_of_le (fun q => mul_nonneg ENNReal.toReal_nonneg (mpr_pgf_test_unit hx hy q).1)
    (fun q => mul_le_of_le_one_right ENNReal.toReal_nonneg (mpr_pgf_test_unit hx hy q).2)

private theorem mpr_pgf_arrival_test (lam₂ lam₃ : I) (q : ℕ × ℕ) (d : Bool × Bool) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    mprExpectation (mprIndependentPair (mprBernoulli lam₂) (mprBernoulli lam₃))
      (fun a => x^(mprGeoGeoUpdate q.1 d.1 a.1) * y^(mprGeoGeoUpdate q.2 d.2 a.2)) =
      mprBernoulliPairPGF lam₂ lam₃ x y * (x^(q.1 - d.1.toNat) * y^(q.2 - d.2.toNat)) := by
  let f (a : Bool) := x^(mprGeoGeoUpdate q.1 d.1 a)
  let g (a : Bool) := y^(mprGeoGeoUpdate q.2 d.2 a)
  have hf (a : Bool) : f a ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hg (a : Bool) : g a ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hy.1 _, pow_le_one₀ hy.1 hy.2⟩
  change mprExpectation (mprIndependentPair (mprBernoulli lam₂) (mprBernoulli lam₃))
    (fun a => f a.1 * g a.2) = _
  rw [mpr_expectation_independent_product _ _ f g hf hg, mpr_expectation_coin, mpr_expectation_coin]
  dsimp only [f, g]
  simp only [mprGeoGeoUpdate, mprBernoulliPairPGF, Bool.toNat_true, Bool.toNat_false, Nat.add_zero, pow_succ]
  ring

private theorem mpr_power_decrease (x : ℝ) (k : ℕ) :
    x * x^(k-1) = x^k + (x-1) * (0:ℝ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero, mul_comm]

private theorem channel_b_half_step_polynomial (lam₂ lam₃ : I) (q : ℕ × ℕ) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    2*x*y * mprPairPGF (channelBHalfKernel lam₂ lam₃ q) x y =
      mprBernoulliPairPGF lam₂ lam₃ x y *
        ((x+y)*(x^q.1*y^q.2) + x*(y-1)*(x^q.1*(0:ℝ)^q.2) +
          y*(x-1)*((0:ℝ)^q.1*y^q.2)) := by
  unfold mprPairPGF channelBHalfKernel mprInterfererKernel channelBHalfMarks
  rw [mpr_expectation_bind _ _ _ (mpr_pgf_test_unit hx hy)]
  rw [mpr_expectation_map _ _ _ (fun d =>
    mpr_expectation_unit _ _ (mpr_pgf_test_unit hx hy))]
  rw [mpr_expectation_coin]
  let F (d : Bool × Bool) :=
    mprExpectation ((mprIndependentPair (mprBernoulli lam₂) (mprBernoulli lam₃)).map
        (fun a => (mprGeoGeoUpdate q.1 d.1 a.1, mprGeoGeoUpdate q.2 d.2 a.2)))
      (fun z => x ^ z.1 * y ^ z.2)
  have hF (d : Bool × Bool) : F d = mprBernoulliPairPGF lam₂ lam₃ x y *
      (x ^ (q.1 - d.1.toNat) * y ^ (q.2 - d.2.toNat)) := by
    dsimp only [F]
    rw [mpr_expectation_map _ _ _ (mpr_pgf_test_unit hx hy)]
    exact mpr_pgf_arrival_test lam₂ lam₃ q d hx hy
  change 2*x*y * (1/2 * F (true, false) + (1-1/2) * F (false, true)) = _
  rw [hF, hF]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.sub_zero]
  have h₁ := mpr_power_decrease x q.1
  have h₂ := mpr_power_decrease y q.2
  let a := mprBernoulliPairPGF lam₂ lam₃ x y
  change _ = a * _
  calc
    _ = a * (y*y^q.2*(x*x^(q.1-1)) + x*x^q.1*(y*y^(q.2-1))) := by ring
    _ = _ := by rw [h₁, h₂]; ring

/-- The rational-kernel functional equation is the actual one-step PGF
balance of the half-access capture channel. -/
theorem channel_b_half_forward_pgf (ν : PMF (ℕ × ℕ)) (lam₂ lam₃ : I) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    2*x*y * mprPairPGF (ν.bind (channelBHalfKernel lam₂ lam₃)) x y =
      mprBernoulliPairPGF lam₂ lam₃ x y *
        ((x+y)*mprPairPGF ν x y + x*(y-1)*mprPairPGF ν x 0 +
          y*(x-1)*mprPairPGF ν 0 y) := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hXY := mpr_pgf_test_summable ν hx hy
  have hX₀ := mpr_pgf_test_summable ν hx hzero
  have h₀Y := mpr_pgf_test_summable ν hzero hy
  let a := mprBernoulliPairPGF lam₂ lam₃ x y
  change 2*x*y * mprExpectation (ν.bind (channelBHalfKernel lam₂ lam₃))
    (fun q => x^q.1*y^q.2) = _
  rw [mpr_expectation_bind _ _ _ (mpr_pgf_test_unit hx hy)]
  change 2*x*y * (∑' q, (ν q).toReal * mprPairPGF (channelBHalfKernel lam₂ lam₃ q) x y) = _
  rw [← tsum_mul_left]
  have hq (q : ℕ × ℕ) :
      2*x*y * ((ν q).toReal * mprPairPGF (channelBHalfKernel lam₂ lam₃ q) x y) =
        a * ((x+y)*((ν q).toReal*(x^q.1*y^q.2)) +
          x*(y-1)*((ν q).toReal*(x^q.1*(0:ℝ)^q.2)) +
          y*(x-1)*((ν q).toReal*((0:ℝ)^q.1*y^q.2))) := by
    rw [mul_left_comm (2*x*y), channel_b_half_step_polynomial lam₂ lam₃ q hx hy]
    change (ν q).toReal * (a * _) = _
    ring
  simp_rw [hq]
  rw [tsum_mul_left, ((hXY.mul_left (x+y)).add (hX₀.mul_left (x*(y-1)))).tsum_add
      (h₀Y.mul_left (y*(x-1))), (hXY.mul_left (x+y)).tsum_add (hX₀.mul_left (x*(y-1))),
    tsum_mul_left, tsum_mul_left, tsum_mul_left]
  rfl

open Lean Elab Command in
run_cmd do
  let n := ``channel_b_half_forward_pgf
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
