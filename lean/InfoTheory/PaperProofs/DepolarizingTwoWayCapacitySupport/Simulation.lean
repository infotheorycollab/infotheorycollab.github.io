import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Restriction
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Selection
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Capacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology
variable {n : ℕ} {M p q f : ℝ} {c v : ℕ → ℝ}

theorem slice_bounds (hc : ∀ j ≤ n+1, c j ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (j : ℕ) (hj : j ≤ n) :
    slice p c j ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := hc (j+1) (by omega)
  obtain ⟨h₃,h₄⟩ := hc j (by omega)
  have h₅ := hp.1
  have h₆ := sub_nonneg.mpr hp.2
  unfold slice
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h₂ h₅,
    mul_le_mul_of_nonneg_left h₄ h₆]⟩

theorem slice_norm (hv : ∀ j ≤ n+1, |v j| ≤ M) (q : ℝ) (j : ℕ) (hj : j ≤ n) :
    |slice q v j| ≤ (|q|+|1-q|)*M := by
  unfold slice
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv _ (by omega)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hv _ (by omega)) (abs_nonneg _))

def fee (q : ℝ) := |q-1/2| + |1-(q-1/2)|

theorem iterate_test (h : Paired n c v) (hc : ∀ j ≤ n, c j ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ j ≤ n, |v j| ≤ M) (p : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) {e : ℕ} (he : e ≤ n) :
    OneShot (n-e) p (expect (n-e) ((slice q)^[e] c) p) (fee q ^ e * M) := by
  induction e generalizing n c v M with
  | zero =>
    simp only [Nat.sub_zero,Function.iterate_zero_apply,pow_zero,one_mul]
    exact ⟨c,v,h,hc,hv,rfl⟩
  | succ e ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_succ,Function.iterate_succ_apply,pow_succ,mul_assoc]
      exact ih (restrict h q) (slice_bounds hc hq) (slice_norm hv (q-1/2)) (by omega)

theorem expect_le_one (hc : ∀ j ≤ n, c j ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) : expect n c p ≤ 1 := by
  apply le_trans _ (identity_expect n p).le
  unfold expect
  have h1 := hp.1
  have h2 := sub_nonneg.mpr hp.2
  refine Finset.sum_le_sum (fun j hj => ?_)
  gcongr
  exact (hc _ (Finset.mem_range_succ_iff.mp hj)).2

theorem simulate {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (ht : OneShot n ((1-r)*p+r*q) f M) :
    ∃ (e : ℕ) (g : ℝ), e ≤ n ∧ OneShot (n-e) p g (fee q ^ e * M) ∧
      f-1/n ≤ g ∧ g ≤ 1 ∧ ((e:ℝ)-n*r)^2 ≤ n^2*(1-f+1/n) := by
  obtain ⟨c,v,h,hc,hv,rfl⟩ := ht
  have hh (e : ℕ) (he : e ≤ n) :=
    iterate_test h hc hv p hq he
  have hb (e : ℕ) (he : e ≤ n) : expect (n-e) ((slice q)^[e] c) p ≤ 1 := by
    obtain ⟨_,_,_,hd,_,heq⟩ := hh e he
    rw [← heq]
    exact expect_le_one hd hp
  obtain ⟨e,he,hl,hs⟩ := slice_choice p q r hr.1 hr.2 n c hb
  exact ⟨e,_,he,hh e he,by linarith only [hl],hb e he,hs⟩

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.slice_bounds, ``PPT.slice_norm, ``PPT.iterate_test, ``PPT.expect_le_one, ``PPT.simulate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
