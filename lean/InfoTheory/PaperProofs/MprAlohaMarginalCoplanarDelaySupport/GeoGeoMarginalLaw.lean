import Mathlib
import Lean.Util.CollectAxioms

/-! Exact equilibrium of the departure-first Bernoulli single-server queue. -/

open unitInterval
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- A Bernoulli coin, with `true` denoting success. -/
def mprBernoulli (p : I) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ))) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)]
    simp)

theorem mpr_bernoulli_apply (p : I) (b : Bool) :
    mprBernoulli p b = ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ)) :=
  PMF.ofFintype_apply _ _

def mprGeoGeoUpdate (n : ℕ) (service arrival : Bool) : ℕ :=
  n - service.toNat + arrival.toNat

/-- The two coins are independent and are sampled afresh each slot. -/
def mprGeoGeoKernel (lam srv : I) (n : ℕ) : PMF ℕ :=
  (mprBernoulli srv).bind fun d => (mprBernoulli lam).map (mprGeoGeoUpdate n d)

def mprGeoRatio (lam srv : ℝ) : ℝ := (1 - srv) * lam / (srv * (1 - lam))

def mprGeoGeoMass (lam srv : ℝ) : ℕ → ℝ
  | 0 => 1 - lam / srv
  | n + 1 => (lam / srv) * (1 - mprGeoRatio lam srv) * mprGeoRatio lam srv ^ n

theorem mpr_geo_ratio_nonneg {lam srv : I} : 0 ≤ mprGeoRatio lam srv :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr srv.2.2) lam.2.1)
    (mul_nonneg srv.2.1 (sub_nonneg.mpr lam.2.2))

theorem mpr_geo_ratio_lt_one {lam srv : I} (h : (lam : ℝ) < srv) : mprGeoRatio lam srv < 1 := by
  have hden : 0 < (srv : ℝ) * (1 - (lam : ℝ)) :=
    mul_pos (lam.2.1.trans_lt h) (sub_pos.mpr (h.trans_le srv.2.2))
  exact (div_lt_one hden).mpr (by nlinarith only [h])

theorem mpr_geo_mass_nonneg {lam srv : I} (h : (lam : ℝ) < srv) (n : ℕ) :
    0 ≤ mprGeoGeoMass lam srv n := by
  cases n with
  | zero => exact sub_nonneg.mpr ((div_lt_one (lam.2.1.trans_lt h)).mpr h).le
  | succ n =>
    exact mul_nonneg (mul_nonneg (div_nonneg lam.2.1 srv.2.1)
      (sub_nonneg.mpr (mpr_geo_ratio_lt_one h).le)) (pow_nonneg mpr_geo_ratio_nonneg n)

theorem mpr_geo_mass_sum {lam srv : I} (h : (lam : ℝ) < srv) :
    Summable (mprGeoGeoMass lam srv) ∧ (∑' n, mprGeoGeoMass lam srv n) = 1 := by
  let r := mprGeoRatio lam srv
  let c := ((lam : ℝ) / srv) * (1 - r)
  have hr0 : 0 ≤ r := mpr_geo_ratio_nonneg
  have hr1 : r < 1 := mpr_geo_ratio_lt_one h
  have hsum := (summable_geometric_of_lt_one hr0 hr1).mul_left c
  have htail : (fun n => mprGeoGeoMass lam srv (n + 1)) = fun n => c * r ^ n := rfl
  have hS : Summable (mprGeoGeoMass lam srv) :=
    (summable_nat_add_iff 1 (f := mprGeoGeoMass lam srv)).mp (htail ▸ hsum)
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add, htail, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  change (1 - (lam : ℝ) / srv) + ((lam : ℝ) / srv * (1 - r)) * (1 - r)⁻¹ = 1
  rw [mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hr1).ne', mul_one]
  ring

/-- The equilibrium probability mass function, including the zero-arrival endpoint. -/
def mprGeoGeoStationary (lam srv : I) (h : (lam : ℝ) < srv) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (mprGeoGeoMass lam srv n), ENNReal.summable.hasSum_iff.2 (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (mpr_geo_mass_nonneg h) (mpr_geo_mass_sum h).1,
      (mpr_geo_mass_sum h).2, ENNReal.ofReal_one])⟩

theorem mpr_geo_stationary_mass (lam srv : I) (h : (lam : ℝ) < srv) (n : ℕ) :
    (mprGeoGeoStationary lam srv h n).toReal = mprGeoGeoMass lam srv n :=
  ENNReal.toReal_ofReal (mpr_geo_mass_nonneg h n)

theorem mpr_geo_margin_zero_one (lam srv : I) (h : (lam : ℝ) < srv) :
    let π := mprGeoGeoStationary lam srv h
    (π 0).toReal = 1 - (lam : ℝ) / srv ∧
    (srv : ℝ) * (1 - (lam : ℝ)) * (π 1).toReal =
      (lam : ℝ) * (1 - (lam : ℝ) / srv) := by
  intro π
  change (mprGeoGeoStationary lam srv h 0).toReal = _ ∧ _
  constructor
  · exact mpr_geo_stationary_mass lam srv h 0
  · change (srv : ℝ) * (1 - (lam : ℝ)) * (mprGeoGeoStationary lam srv h 1).toReal = _
    rw [mpr_geo_stationary_mass]
    simp only [mprGeoGeoMass, pow_zero, mul_one, mprGeoRatio]
    field_simp [(lam.2.1.trans_lt h).ne', (sub_pos.mpr (h.trans_le srv.2.2)).ne'] <;> ring

private theorem mpr_geo_kernel_apply (lam srv : I) (n k : ℕ) :
    (mprGeoGeoKernel lam srv n k).toReal =
      ((if k = n - 1 then (srv : ℝ) * (1 - (lam : ℝ)) else 0) +
       (if k = n - 1 + 1 then (srv : ℝ) * (lam : ℝ) else 0)) +
      ((if k = n then (1 - (srv : ℝ)) * (1 - (lam : ℝ)) else 0) +
       (if k = n + 1 then (1 - (srv : ℝ)) * (lam : ℝ) else 0)) := by
  classical
  simp only [mprGeoGeoKernel, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.map_apply,
    mpr_bernoulli_apply, mprGeoGeoUpdate, Bool.toNat_false, Bool.toNat_true, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, Nat.sub_zero, Nat.add_zero]
  have htop (x : ℝ) (j k : ℕ) : (if k = j then ENNReal.ofReal x else 0) ≠ ∞ := by
    split_ifs <;> simp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨htop _ _ _, htop _ _ _⟩))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨htop _ _ _, htop _ _ _⟩))]
  simp only [ENNReal.toReal_mul]
  rw [ENNReal.toReal_add (htop _ _ _) (htop _ _ _),
    ENNReal.toReal_add (htop _ _ _) (htop _ _ _)]
  split_ifs <;> simp [ENNReal.toReal_ofReal, lam.2.1, srv.2.1,
    sub_nonneg.mpr lam.2.2, sub_nonneg.mpr srv.2.2] <;> ring

private theorem mpr_geo_detailed_balance (lam srv : I) (h : (lam : ℝ) < srv) (n k : ℕ) :
    mprGeoGeoStationary lam srv h n * mprGeoGeoKernel lam srv n k =
      mprGeoGeoStationary lam srv h k * mprGeoGeoKernel lam srv k n := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ((mprGeoGeoStationary lam srv h).apply_ne_top n) ((mprGeoGeoKernel lam srv n).apply_ne_top k))
    (ENNReal.mul_ne_top ((mprGeoGeoStationary lam srv h).apply_ne_top k) ((mprGeoGeoKernel lam srv k).apply_ne_top n))).mp
  simp only [ENNReal.toReal_mul, mpr_geo_stationary_mass, mpr_geo_kernel_apply]
  have hprev (m : ℕ) : mprGeoGeoMass lam srv m * (if m = 0 then (lam : ℝ)
      else (1 - (srv : ℝ)) * (lam : ℝ)) =
      mprGeoGeoMass lam srv (m + 1) * ((srv : ℝ) * (1 - (lam : ℝ))) := by
    have hl : 0 < 1 - (lam : ℝ) := sub_pos.mpr (h.trans_le srv.2.2)
    have hs : 0 < (srv : ℝ) := lam.2.1.trans_lt h
    cases m with
    | zero =>
      norm_num [mprGeoGeoMass, mprGeoRatio]
      field_simp [hs.ne', hl.ne'] <;> ring
    | succ m =>
      simp only [mprGeoGeoMass, Nat.succ_ne_zero, ↓reduceIte, pow_succ]
      have he : mprGeoRatio lam srv * ((srv : ℝ) * (1 - (lam : ℝ))) =
          (1 - (srv : ℝ)) * (lam : ℝ) :=
        div_mul_cancel₀ _ (mul_ne_zero hs.ne' hl.ne')
      rw [← he]
      ring
  have hsplit : (srv : ℝ) * (lam : ℝ) + (1 - (srv : ℝ)) * (lam : ℝ) = lam := by ring
  by_cases he : n = k
  · subst k
    rfl
  by_cases hright : k = n + 1
  · subst k
    by_cases hzero : n = 0
    · subst n
      simpa [hsplit] using hprev 0
    · have hn : n - 1 + 1 = n := by omega
      have hw : n + 1 ≠ n - 1 := by omega
      have hy : n ≠ n + 1 + 1 := by omega
      simpa [hzero, hn, hw, hy, Nat.ne_of_lt (Nat.lt_succ_self n),
        Nat.ne_of_gt (Nat.lt_succ_self n)] using hprev n
  by_cases hleft : n = k + 1
  · subst n
    by_cases hzero : k = 0
    · subst k
      simpa [hsplit] using (hprev 0).symm
    · have hk : k - 1 + 1 = k := by omega
      have hw : k + 1 ≠ k - 1 := by omega
      have hy : k ≠ k + 1 + 1 := by omega
      simpa [hzero, hk, hw, hy, Nat.ne_of_lt (Nat.lt_succ_self k),
        Nat.ne_of_gt (Nat.lt_succ_self k)] using (hprev k).symm
  have hb₁ : k ≠ n - 1 := by omega
  have hb₂ : k ≠ n - 1 + 1 := by omega
  have hb₃ : n ≠ k - 1 := by omega
  have hb₄ : n ≠ k - 1 + 1 := by omega
  simp [he, Ne.symm he, hright, hleft, hb₁, hb₂, hb₃, hb₄]

/-- Detailed balance certifies stationarity for the actual Bernoulli update. -/
theorem mpr_geo_stationary_invariant (lam srv : I) (h : (lam : ℝ) < srv) :
    (mprGeoGeoStationary lam srv h).bind (mprGeoGeoKernel lam srv) =
      mprGeoGeoStationary lam srv h := by
  ext k
  rw [PMF.bind_apply]
  simp_rw [mpr_geo_detailed_balance lam srv h]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

open Lean Elab Command in
run_cmd do
  for n in [``mpr_bernoulli_apply, ``mpr_geo_ratio_nonneg, ``mpr_geo_ratio_lt_one,
    ``mpr_geo_mass_nonneg, ``mpr_geo_mass_sum, ``mpr_geo_stationary_mass,
    ``mpr_geo_margin_zero_one, ``mpr_geo_stationary_invariant] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
