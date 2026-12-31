module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Repetition

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {n : ℕ}
variable {t : ℝ}

def testMoment (t : ℝ) (A : Op J) (a : J → ℂ) (E : Op J) :=
  contribution t (Q E a) (obs A E)

/-- Freeze every site except one. The test bound for all vectors gives a
one-site submeasurement, so its likelihood moment can replace that site.
This tensorizes the measured moment without an attainment hypothesis. -/
theorem replace_sites (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (ht : 0 < t)
    {E : X → Fin n → Op J} (hE : ∀ x k, (E x k).PosSemidef)
    (h : ∑ x, multi (E x) ≤ 1) (S : Finset (Fin n)) (v : Fin n → J → ℂ) :
    ∑ x, ∏ k, (if k ∈ S then testMoment t A a (E x k) else Q (E x k) (v k)) ≤
      ∏ k, (if k ∈ S then exp (t*measuredR t A a) else sizeSq (v k)) := by
  induction S using Finset.induction_on generalizing v with
  | empty => simpa only [notMem_empty,ite_false] using identity_test hE h v
  | @insert i S hi ih =>
    let f (x : X) k := if k ∈ S then testMoment t A a (E x k) else Q (E x k) (v k)
    let g k := if k ∈ S then exp (t*measuredR t A a) else sizeSq (v k)
    let b x := ∏ k ∈ univ.erase i, f x k
    let c := ∏ k ∈ univ.erase i, g k
    have hb x : 0 ≤ b x := by
      refine prod_nonneg fun k _ => ?_
      unfold f
      split
      · exact contribution_pos (Q_nonneg (hE x k) a) _ _
      · exact Q_nonneg (hE x k) _
    have hc : 0 ≤ c := by
      refine prod_nonneg fun k _ => ?_
      unfold g
      split
      · exact (exp_pos _).le
      · exact size_nonneg _
    have hu (u : J → ℂ) : ∑ x, b x * Q (E x i) u ≤ c * sizeSq u := by
      let w := Function.update v i u
      apply le_trans _ ((ih w).trans_eq ?_)
      · refine le_of_eq (sum_congr rfl fun x _ => ?_)
        rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_right hi,show w i = u by simp [w]]
        congr 1
        exact prod_congr rfl fun k hk => by
          rw [show w k = v k from Function.update_of_ne (mem_erase.mp hk).1 _ _]
      rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_right hi,show w i = u by simp [w]]
      congr 1
      exact prod_congr rfl fun k hk => by
        rw [show w k = v k from Function.update_of_ne (mem_erase.mp hk).1 _ _]
    apply le_trans _ ((scaled_moment ha hA ht hc (fun x => hE x i) hb hu).trans_eq ?_)
    · refine le_of_eq (sum_congr rfl fun x _ => ?_)
      rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left (mem_insert_self _ _)]
      apply congrArg (· * testMoment t A a (E x i))
      exact prod_congr rfl fun k hk => by simp [f,(mem_erase.mp hk).1]
    rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left (mem_insert_self _ _)]
    congr 1
    exact prod_congr rfl fun k hk => by simp [g,(mem_erase.mp hk).1]

theorem contribution_product {p q : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hq : ∀ k, 0 < p k → 0 < q k) (t : ℝ) :
    contribution t (∏ k, p k) (∏ k, q k) = ∏ k, contribution t (p k) (q k) := by
  by_cases h : ∀ k, 0 < p k
  · rw [contribution,log_prod (fun k _ => (h k).ne'),log_prod (fun k _ => (hq k (h k)).ne'),
      ← sum_sub_distrib,Finset.mul_sum,exp_sum,← prod_mul_distrib]
    rfl
  obtain ⟨k,hk⟩ := not_forall.mp h
  have hh := le_antisymm (le_of_not_gt hk) (hp k)
  simp only [contribution,prod_mul_distrib,prod_eq_zero (mem_univ k) hh,zero_mul]

theorem product_moment (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (ht : 0 < t)
    {E : X → Fin n → Op J} (hE : ∀ x k, (E x k).PosSemidef) (h : ∑ x, multi (E x) ≤ 1) :
    moment t (tensor n A) (copies n a) (fun x => multi (E x)) ≤
      exp (n*(t*measuredR t A a)) := by
  have hh := replace_sites ha hA ht hE h univ (fun _ => a)
  simp only [mem_univ,ite_true,prod_const,card_univ,Fintype.card_fin,← exp_nat_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun x _ => ?_
  rw [show copies n a = wordVec (fun _ => a) from rfl,multi_Q (hE x),multi_obs hA.posSemidef (hE x)]
  exact contribution_product (fun k => Q_nonneg (hE x k) a)
    (fun k => likelihood_positive ha hA (hE x k)) _

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
