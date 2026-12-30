import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.PlanLabels

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G]
  {m n : ℕ}

def shorten (G : Type) [AddCommGroup G] (h : m ≤ n) : Word G n →+ Word G m where
  toFun x := x ∘ Fin.castLE h
  map_zero' := rfl
  map_add' _ _ := rfl

lemma shorten_surjective (h : m ≤ n) : Function.Surjective (shorten G h) := by
  intro y
  let f : Fin m ↪ Fin n := Fin.castLEEmb h
  let z := Function.extend f y (fun _ => 0)
  refine ⟨z,funext fun j => ?_⟩
  exact f.injective.extend_apply y (fun _ => 0) j

lemma word_size (G : Type) [Fintype G] [Nonempty G] (m : ℕ) :
    (Fintype.card (Word G m):ℝ) = 2 ^ ((m:ℝ)*log2 (Fintype.card G)) := by
  unfold Word
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm (m:ℝ),
    Real.rpow_mul zero_lt_two.le,exp_log (by positivity),Real.rpow_natCast]

lemma short_length (G : Type) [Fintype G] (hc : 2 ≤ Fintype.card G) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ log2 (Fintype.card G)) (n : ℕ) :
    ∃ m ≤ n, labels (n*r) ≤ Fintype.card (Word G m) ∧
      (Fintype.card (Word G m):ℝ) ≤ 2 ^ (n*r + log2 (Fintype.card G)) := by
  letI : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  let a := log2 (Fintype.card G)
  have ha : 0 < a := div_pos (Real.log_pos (by exact_mod_cast
    (show 1 < Fintype.card G by omega))) (Real.log_pos one_lt_two)
  let m := ⌈n*r/a⌉₊
  have hm : m ≤ n := Nat.ceil_le.mpr
    ((div_le_iff₀ ha).mpr (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)))
  have hm' : n*r ≤ m*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hl : (m:ℝ) < n*r/a+1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) ha.le)
  have he := mul_lt_mul_of_pos_right hl ha
  rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at he
  refine ⟨m,hm,max_le (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero) ?_,?_⟩
  · have h : (2:ℝ)^(n*r) ≤ Fintype.card (Word G m) := by
      rw [word_size]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hm'
    exact Nat.floor_le_of_le h
  rw [word_size]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two he.le

lemma fits {k : ℕ} {a : ℝ} (h : (k:ℝ) ≤ 2^a) : k ≤ labels a :=
  le_trans (Nat.le_floor h) (le_max_right _ _)
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.shorten_surjective, ``Nested.short_length, ``Nested.fits] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
