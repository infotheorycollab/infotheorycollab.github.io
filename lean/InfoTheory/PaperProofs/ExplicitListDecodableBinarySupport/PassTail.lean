import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassWitness

/-! A single pass has exponentially small cost under a sparse schedule. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset
open scoped Classical
variable {I A B C : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype C]
    (W : Channel I A B) (Z : Rule I A B) (ε : ℝ) (d : ℕ)

def tests : Finset (Finset I) :=
  univ.filter fun J => J.card = d ∧ ∀ i ∈ J, W.mean Z i ≤ ε

def charge (x : I → A) (y : I → B) :=
  ∑ J ∈ tests W Z ε d, W.prob x y * ∏ i ∈ J, Z.z i (y i) (x i)

lemma charge_nonneg (x : I → A) (y : I → B) : 0 ≤ charge W Z ε d x y :=
  sum_nonneg fun _ _ => mul_nonneg (W.prob_nonneg _ _) (prod_nonneg fun _ _ => Z.nonneg _ _ _)

variable {W Z ε d} {γ : ℝ}

theorem charge_lower (hs : Sparse W Z ε γ d) (hg : 0 ≤ γ)
    {x : I → A} {y : I → B} (hh : Hits Z x y) :
    W.prob x y * γ^d ≤ charge W Z ε d x y := by
  obtain ⟨J,hJ,hF,hi⟩ := witness hs hg hh
  exact (mul_le_mul_of_nonneg_left hi (W.prob_nonneg _ _)).trans
    (single_le_sum (f:=fun K : Finset I => W.prob x y * ∏ i ∈ K, Z.z i (y i) (x i))
      (fun _ _ => mul_nonneg (W.prob_nonneg _ _) (prod_nonneg fun _ _ => Z.nonneg _ _ _))
      (show J ∈ tests W Z ε d from mem_filter.mpr ⟨mem_univ _,hJ,hF⟩))


theorem charge_upper (W : Channel I A B) (Z : Rule I A B)
    {X : C → I → A} (hX : Uniform X d) (he : 0 ≤ ε) :
    ∑ x, ∑ y, charge W Z ε d (X x) y ≤
      (2:ℝ)^Fintype.card I * ((Fintype.card C:ℝ)*ε^d) := by
  unfold charge
  simp_rw [show ∀ x, (∑ y, ∑ J ∈ tests W Z ε d,
      W.prob (X x) y * ∏ i ∈ J, Z.z i (y i) (X x i)) =
      ∑ J ∈ tests W Z ε d, ∑ y, W.prob (X x) y * ∏ i ∈ J, Z.z i (y i) (X x i)
      from fun _ => sum_comm]
  rw [sum_comm]
  calc
    _ ≤ ∑ _J ∈ tests W Z ε d, (Fintype.card C:ℝ)*ε^d := by
      refine sum_le_sum fun J hJ => ?_
      obtain ⟨hj,hm⟩ := (mem_filter.mp hJ).2
      rw [W.moments Z hX J hj.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (prod_le_prod₀ (fun i _ => W.mean_nonneg Z i) hm).trans_eq (by rw [prod_const,hj])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h := card_le_univ (tests W Z ε d)
      rw [Fintype.card_finset] at h
      exact_mod_cast h

open Lean in
run_cmd do
  for n in #[``tests, ``charge, ``charge_nonneg, ``charge_lower, ``charge_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
