import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedSize

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {a m J N : ℕ} {K : Type} [Fintype K] (P : K → Pass a m)

/-- Number of target-tuple or kernel events that need to be enumerated. -/
lemma index_bound (ha : a ≤ m) :
    Fintype.card (Index P J) ≤ 2^m + Fintype.card K * ((2^m)^J * (2^m * (2^m)^J)) := by
  rw [Fintype.card_sum,Fintype.card_sigma]
  apply Nat.add_le_add
  · exact (nonzero_bound a).trans (Nat.pow_le_pow_right (by decide) ha)
  · simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => config_total (P i) J ha)

/-- A comparison in pick uses two score evaluations. For each event one
evaluation checks at most m output positions and enumerates 2^a rows
to compute its number of passing rows (even without precomputation). -/
def checks (J : ℕ) (rows : List (BitVector a)) :=
  2*m*rows.length*Fintype.card (Index P J)*(m+2^a)

lemma check_bound (rows : List (BitVector a)) (hl : rows.Nodup) (ha : a ≤ m)
    (hN : 2^m ≤ N) :
    checks P J rows ≤ 4 * (1+Fintype.card K) * N^(2*J+4) := by
  have ha' := (Nat.pow_le_pow_right (show 0 < 2 by decide) ha).trans hN
  have hm : m ≤ N := (Nat.lt_two_pow_self).le.trans hN
  have hr : rows.length ≤ N := by
    rw [← List.toFinset_card_of_nodup hl]
    exact (Finset.card_le_univ _).trans ((binary_card a).le.trans ha')
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hi : Fintype.card (Index P J) ≤ (1+Fintype.card K)*N^(2*J+1) := by
    apply (index_bound P ha).trans
    rw [add_mul,one_mul]
    apply Nat.add_le_add
    · exact hN.trans (Nat.le_self_pow (by omega) _)
    · rw [show 2*J+1=J+(1+J) by omega,pow_add,pow_add,pow_one]
      gcongr
  calc
    _ ≤ 2*N*N*((1+Fintype.card K)*N^(2*J+1))*(N+N) := by
      unfold checks
      gcongr
    _ = _ := by ring

lemma row_order : ∃ rows : List (BitVector a), rows.Nodup ∧ ∀ v, v ∈ rows :=
  ⟨Finset.univ.toList,Finset.nodup_toList _,by simp⟩


open Lean in
run_cmd do
  for n in #[``index_bound, ``check_bound, ``row_order] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
