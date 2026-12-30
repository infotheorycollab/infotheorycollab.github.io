import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Tensor
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Capacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology Finset
variable {n m : ℕ} {q a L : ℝ} {c v : ℕ → ℝ}

def Flat (n : ℕ) (c : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ j ≤ r+n, mix r n (fun _ => 1) c j ≤ 1+a/(r+n:ℝ)

theorem padded_power (hp : Paired n c v) (hc : ∀ j ≤ n, 0 ≤ c j)
    (hv : ∀ j ≤ n, |v j| ≤ L) (hq : expect n c q = 1)
    {K : ℝ} (hK : 0 ≤ K) (he : ∀ r ≥ m, ∀ j ≤ r+n, mix r n (fun _ => 1) c j ≤ K)
    (k : ℕ) :
    ∃ d w, Paired (m+k*n) d w ∧ (∀ j ≤ m+k*n, 0 ≤ d j ∧ d j ≤ K^k) ∧
      (∀ j ≤ m+k*n, |w j| ≤ L^k) ∧ expect (m+k*n) d q = 1 := by
  induction k with
  | zero =>
    simp only [zero_mul,add_zero,pow_zero]
    exact ⟨_,_,identity_paired m,fun _ _ => ⟨zero_le_one,le_rfl⟩,fun _ _ => by simp,
      identity_expect m q⟩
  | succ k ih =>
    obtain ⟨d,w,hd,hc',hv',hq'⟩ := ih
    rw [Nat.succ_mul,← Nat.add_assoc,pow_succ,pow_succ]
    refine ⟨_,_,mix_paired hd hp,fun j hj => ⟨mix_pos (fun i hi => (hc' _ hi).1) hc j,?_⟩,
      fun _ hj => mix_norm hv' hv hj,?_⟩
    · exact (mix_upper (fun i hi => (hc' _ hi).2) hc j).trans
        (mul_le_mul_of_nonneg_left (he _ (Nat.le_add_right _ _) j hj) (by positivity))
    rw [mix_expect,hq',hq,one_mul]

theorem scale_pair (hp : Paired n c v) (t : ℝ) :
    Paired n (fun i => t*c i) (fun j => t*v j) := by
  have hs (d : ℕ → ℝ) (x y : ℂ) :
      sector n (fun i => t*d i) x y = t * sector n d x y := by
    unfold sector
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    push_cast
    ring
  intro x y
  rw [hs,hs,hp]

theorem scale_expect (n : ℕ) (c : ℕ → ℝ) (t p : ℝ) :
    expect n (fun i => t*c i) p = t*expect n c p := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem padded_test (hp : Paired n c v) (hc : ∀ j ≤ n, 0 ≤ c j)
    (hv : ∀ j ≤ n, |v j| ≤ L) (hq : expect n c q = 1)
    {K : ℝ} (hK : 0 ≤ K) (he : ∀ r ≥ m, ∀ j ≤ r+n, mix r n (fun _ => 1) c j ≤ K)
    (k : ℕ) {t M : ℝ} (ht : 0 ≤ t) (ht' : t*K^k ≤ 1) (hM : t*L^k ≤ M) :
    OneShot (m+k*n) q t M := by
  obtain ⟨d,w,hd,hc',hv',hq'⟩ := padded_power hp hc hv hq hK he k
  refine ⟨_,_,scale_pair hd t,fun j hj => ?_,fun j hj => ?_,?_⟩
  · exact ⟨mul_nonneg ht (hc' _ hj).1,(mul_le_mul_of_nonneg_left (hc' _ hj).2 ht).trans ht'⟩
  · rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (hv' _ hj) ht).trans hM
  rw [scale_expect,hq',mul_one]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.padded_power, ``PPT.scale_pair, ``PPT.scale_expect, ``PPT.padded_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
