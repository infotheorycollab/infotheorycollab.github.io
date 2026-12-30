import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoMarginalLaw
import Lean.Util.CollectAxioms

/-! The exact forward recurrence of the departure-first single queue. -/

open unitInterval
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem geo_increase_law (ν : PMF ℕ) (k : ℕ) :
    ν.map (fun n => n + 1) k = if k = 0 then 0 else ν (k-1) := by
  classical
  cases k with
  | zero => simp [PMF.map_apply]
  | succ k =>
    rw [PMF.map_apply, tsum_eq_single k]
    · simp
    · intro a ha
      simp [Ne.symm ha]

private theorem geo_decrease_zero (ν : PMF ℕ) :
    ν.map (fun n => n - 1) 0 = ν 0 + ν 1 := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp
  · intro a ha
    have h : 0 ≠ a - 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      omega
    simp [h]

private theorem geo_decrease_pos (ν : PMF ℕ) (k : ℕ) (hk : 0 < k) :
    ν.map (fun n => n - 1) k = ν (k+1) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (k+1)]
  · simp
  · intro a ha
    have h : k ≠ a - 1 := by omega
    simp [h]

private theorem geo_decrease_increase_one (ν : PMF ℕ) :
    ν.map (fun n => n - 1 + 1) 1 = ν 0 + ν 1 := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp
  · intro a ha
    have h : 1 ≠ a - 1 + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      omega
    exact if_neg h

private theorem geo_decrease_increase_large (ν : PMF ℕ) (k : ℕ) (hk : 1 < k) :
    ν.map (fun n => n - 1 + 1) k = ν k := by
  classical
  rw [PMF.map_apply, tsum_eq_single k]
  · have h : k - 1 + 1 = k := by omega
    simp [h]
  · intro a ha
    have h : k ≠ a - 1 + 1 := by omega
    simp [h]

private theorem geo_bind_coin_first (ν : PMF ℕ) (lam srv : I) :
    ν.bind (mprGeoGeoKernel lam srv) =
      (mprBernoulli srv).bind (fun d =>
        (mprBernoulli lam).bind (fun a => ν.map (fun n => mprGeoGeoUpdate n d a))) := by
  unfold mprGeoGeoKernel
  rw [PMF.bind_comm ν (mprBernoulli srv)]
  congr 1
  funext d
  exact PMF.bind_comm ν (mprBernoulli lam) (fun n a => PMF.pure (mprGeoGeoUpdate n d a))

private theorem geo_coin_bind_apply {X : Type*} (p : I) (K : Bool → PMF X) (k : X) :
    ((mprBernoulli p).bind K k).toReal =
      (p : ℝ) * (K true k).toReal + (1 - (p : ℝ)) * (K false k).toReal := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add]
  · simp only [mpr_bernoulli_apply, Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
  · exact ENNReal.mul_ne_top ((mprBernoulli p).apply_ne_top true) ((K true).apply_ne_top k)
  · exact ENNReal.mul_ne_top ((mprBernoulli p).apply_ne_top false) ((K false).apply_ne_top k)

/-- Forward atom probabilities of the physical single-user kernel,
including the two special rows at queue lengths zero and one. -/
theorem mpr_geo_forward_mass (ν : PMF ℕ) (lam srv : I) (k : ℕ) :
    (ν.bind (mprGeoGeoKernel lam srv) k).toReal =
      let l := (lam : ℝ)
      let s := (srv : ℝ)
      let a := fun n => (ν n).toReal
      if k = 0 then (1-l)*(a 0+s*a 1)
      else if k = 1 then
        l*a 0+(s*l+(1-s)*(1-l))*a 1+s*(1-l)*a 2
      else
        (1-s)*l*a (k-1)+(s*l+(1-s)*(1-l))*a k+s*(1-l)*a (k+1) := by
  rw [geo_bind_coin_first]
  simp only [geo_coin_bind_apply, mprGeoGeoUpdate, Bool.toNat_true, Bool.toNat_false,
    Nat.sub_zero, Nat.add_zero]
  have hid : ν.map (fun n : ℕ => n) = ν := PMF.map_id ν
  rw [hid, geo_increase_law]
  rcases k with _ | (_ | k)
  · have h0 : ν.map (fun n : ℕ => n-1+1) 0 = 0 := by
      simp [PMF.map_apply]
    rw [geo_decrease_zero, h0, ENNReal.toReal_add (ν.apply_ne_top 0) (ν.apply_ne_top 1)]
    simp
    ring
  · rw [geo_decrease_pos ν 1 (by decide), geo_decrease_increase_one,
      ENNReal.toReal_add (ν.apply_ne_top 0) (ν.apply_ne_top 1)]
    norm_num
    ring
  · rw [geo_decrease_pos ν (k+2) (by omega), geo_decrease_increase_large ν (k+2) (by omega)]
    simp
    ring

open Lean Elab Command in
run_cmd do
  let n := ``mpr_geo_forward_mass
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
