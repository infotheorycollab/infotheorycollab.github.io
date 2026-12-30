import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedConverse
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedWalsh

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {m N : ℕ} {X : Type} [Fintype X] (A : BitSubspace m) (e : X ≃ A)

def near (p : ℝ) (y : Fin N → BitVector m) : Finset (Fin N → X) :=
  Finset.univ.filter (fun x => distance (encode A e x) y ≤ N*(p*m))

lemma markov_bound (hm : 0 < m) {θ : ℝ} (ht : 0 ≤ θ) (p : ℝ) (y : Fin N → BitVector m) :
    ((near A e p y).card:ℝ) ≤ exp (N * (log (Fintype.card A) - m*log 2*objective A p θ)) := by
  let g := fun i (x : X) => tilt θ ^ bitWeight ((e x).1 + -y i)
  have hg (i : Fin N) : (∑ x, g i x) ≤ Z (weight A) θ := by
    rw [Z_enum]
    unfold g
    rw [e.sum_comp (fun x => tilt θ ^ bitWeight (x.1 + -y i))]
    exact coset_le A _ (tilt_pos θ) (tilt_le ht)
  have hp (x : Fin N → X) :
      exp (-θ * distance (encode A e x) y) = ∏ i, g i (x i) := by
    rw [distance,Finset.mul_sum,exp_sum]
    exact Finset.prod_congr rfl (fun i _ => by rw [mul_comm,exp_nat_mul,sub_eq_add_neg]; rfl)
  have hu : ((near A e p y).card:ℝ) * exp (-θ*(N*(p*m))) ≤ (Z (weight A) θ)^N := by
    calc
      _ = ∑ _x ∈ near A e p y, exp (-θ*(N*(p*m))) := by simp
      _ ≤ ∑ x ∈ near A e p y, exp (-θ * distance (encode A e x) y) :=
        Finset.sum_le_sum (fun x hx => exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (Finset.mem_filter.mp hx).2 (neg_nonpos.mpr ht)))
      _ ≤ ∑ x : Fin N → X, exp (-θ * distance (encode A e x) y) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (exp_pos _).le)
      _ = ∏ i, ∑ x, g i x := by simp_rw [hp]; exact (Fintype.prod_sum g).symm
      _ ≤ ∏ _i : Fin N, Z (weight A) θ := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg (fun x _ => pow_nonneg (tilt_pos θ).le _)) (fun i _ => hg i)
      _ = _ := by simp
  rw [log_obj A hm]
  apply le_of_mul_le_mul_right _ (exp_pos (-θ*(N*(p*m))))
  rw [← exp_add,show N*(log (Z (weight A) θ)+θ*(p*m)) + -θ*(N*(p*m)) =
    N*log (Z (weight A) θ) by ring,exp_nat_mul,exp_log (Zpos _ _)]
  exact hu


open Lean in
run_cmd do
  for n in #[``markov_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
