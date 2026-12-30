import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HullSplit

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer Known.Operational
namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G]

theorem entropy_le_cost (ν P : ProbDist G) : shannonEntropy P ≤ Frontier.cost ν P := by
  let a : G × G → G := fun z => z.2 + z.1
  have e : given (ν.prod P) a Prod.fst = given (ν.prod P) Prod.snd Prod.fst := by
    apply given_factors
    intro i j h
    simp [a,h]
  have h := given_le_H (ν.prod P) a Prod.fst
  rw [e] at h
  have hi : H (ν.prod P) (pair Prod.snd Prod.fst) = shannonEntropy (ν.prod P) :=
    shannonEntropy_map_equiv (Equiv.prodComm G G) _
  have hf : H (ν.prod P) Prod.fst = shannonEntropy ν := by
    rw [H,map_fst_eq_fst,shannonEntropy_prod_fst]
  rw [given,hi,hf,shannonEntropy_prod,add_sub_cancel_left] at h
  exact h

/-- The prefix may have length zero. In that case collision excess is zero
even if the typical input contains a point of probability one. -/
theorem dimensions {n : ℕ} {u f a δ : ℝ} (hu : 0 ≤ u) (hf : u ≤ f)
    (ha : 0 < a) (hd : 0 < δ) (hn : a ≤ n * δ) :
    ∃ k l : ℕ,
      (k = 0 ∨ k*a ≤ n*(u-2*δ)) ∧
      n*(f+2*δ) ≤ (k+l:ℕ)*a ∧ (k+l:ℕ)*a ≤ n*(f+3*δ) ∧
      l*a ≤ n*(f-u+6*δ) := by
  let k := ⌊n*(u-2*δ)/a⌋₊
  let j := ⌈n*(f+2*δ)/a⌉₊
  have hj : n*(f+2*δ) ≤ (j:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hnon : 0 ≤ n*(f+2*δ)/a :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ha.le
  have hj' : (j:ℝ)*a ≤ n*(f+3*δ) := by
    have e : (j:ℝ) < n*(f+2*δ)/a + 1 := Nat.ceil_lt_add_one hnon
    have hm := mul_lt_mul_of_pos_right e ha
    rw [add_mul,div_mul_cancel₀ _ ha.ne'] at hm
    linarith
  have hk : n*(u-2*δ) < ((k:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hd' : k = 0 ∨ (k:ℝ)*a ≤ n*(u-2*δ) := by
    by_cases h : 0 ≤ n*(u-2*δ)/a
    · exact .inr ((le_div_iff₀ ha).mp (Nat.floor_le h))
    exact .inl (Nat.floor_of_nonpos (le_of_not_ge h))
  have hkj : k ≤ j := by
    rcases hd' with h|h
    · exact h ▸ Nat.zero_le _
    have hm := le_trans h (le_trans (mul_le_mul_of_nonneg_left
      (show u-2*δ ≤ f+2*δ by linarith) (Nat.cast_nonneg n)) hj)
    exact_mod_cast (le_of_mul_le_mul_right hm ha)
  refine ⟨k,j-k,hd',?_,?_,?_⟩
  · rwa [Nat.add_sub_of_le hkj]
  · rwa [Nat.add_sub_of_le hkj]
  rw [Nat.cast_sub hkj]
  linarith
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.dimensions, ``Nested.entropy_le_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
