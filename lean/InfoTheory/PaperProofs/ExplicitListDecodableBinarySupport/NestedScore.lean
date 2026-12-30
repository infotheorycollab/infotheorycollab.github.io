import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedAverage

namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


/-- A rectangular event tests a row against a local condition. Each row has
the same number of passing assignments, but need not use the same test. -/
structure Tests (m : ℕ) (I A : Type) [Fintype A] where
  hit : I → Fin m → A → Bool
  count : I → ℕ
  exact_count : ∀ i j, (∑ a, if hit i j a then (1:ℕ) else 0) = count i

variable {I A : Type} [Fintype A] [Fintype I] {m : ℕ}
    (T : Tests m I A)

abbrev alive (i : I) (r : Fin m → A) (k : ℕ) : Prop :=
  ∀ j : Fin m, j.val < k → T.hit i j (r j)

def score (r : Fin m → A) (k : ℕ) : ℕ :=
  ∑ i, if alive T i r k then T.count i ^ (m-k) else 0

lemma score_zero (r : Fin m → A) : score T r 0 = ∑ i, T.count i ^ m := by
  simp [score,alive]

lemma alive_update (r : Fin m → A) (k : Fin m) (a : A) (i : I) :
    alive T i (Function.update r k a) (k.val+1) ↔ alive T i r k.val ∧ T.hit i k a := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,by simpa using h k (Nat.lt_succ_self _)⟩
    have he : j ≠ k := ne_of_lt hj
    simpa [he] using h j (by omega)
  · rintro ⟨h,hk⟩ j hj
    by_cases e : j = k
    · simpa [e] using hk
    simpa [e] using h j (by omega)

lemma score_step (r : Fin m → A) (k : Fin m) :
    ∑ a, score T (Function.update r k a) (k.val+1) = score T r k.val := by
  unfold score
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [alive_update]
  by_cases h : alive T i r k.val
  · rw [ite_eq_left h]; simp_rw [and_iff_right h]
    conv_rhs => rw [show m-k.val = m-(k.val+1)+1 by omega,pow_succ']
    conv_rhs => lhs; rw [← T.exact_count i k]
    rw [Finset.sum_mul]
    simp [ite_mul]
  · rw [ite_eq_right h]; apply Finset.sum_eq_zero; intro a _; exact ite_eq_right (fun hh => h hh.1)

lemma terminal (r : Fin m → A) (h : score T r m < 1) :
    ∀ i, ¬ ∀ j, T.hit i j (r j) := by
  intro i hi
  have ha : alive T i r m := fun j _ => hi j
  have hh := Finset.single_le_sum (f:=fun i =>
    if alive T i r m then T.count i ^ (m-m) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  apply h.not_ge
  rw [ite_eq_left ha,Nat.sub_self,pow_zero] at hh; simpa only [score,Nat.sub_self] using hh


open Lean in
run_cmd do
  for n in #[``score_zero, ``alive_update, ``score_step, ``terminal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
