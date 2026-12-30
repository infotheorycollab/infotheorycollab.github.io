import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.AxMcEliece
import InfoTheory.Problems.ReedMullerCapacityGeneralDmc
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The divisibility lattice of the actual Reed–Muller evaluation code. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset
open scoped BigOperators
open InfoTheory.Problems.ReedMullerCapacityGeneralDmc

def reedMullerLatticeStep (m r : ℕ) : ℕ :=
  if r = 0 then 2^m else 2^(m ⌈/⌉ r - 1)

theorem reedMullerLatticeStep_dvd_length (m r : ℕ) :
    reedMullerLatticeStep m r ∣ 2^m := by
  by_cases hr : r = 0
  · simp [reedMullerLatticeStep, hr]
  · rw [reedMullerLatticeStep, if_neg hr]
    apply pow_dvd_pow
    have hceil : m ⌈/⌉ r ≤ m := by
      apply (ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero hr)).2
      simpa using Nat.mul_le_mul_right m (show 1 ≤ r by omega)
    omega

private theorem eq_one_of_ne_zero_zmod_two {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (ha rfl).elim
  · rfl

theorem reedMuller_has_monomial_expansion {m r : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ reedMullerCode m r) :
    ∃ s : Finset (Finset (Fin m)), (∀ T ∈ s, T.card ≤ r) ∧ f = xorMonomialSum s := by
  classical
  let ι := {T : Finset (Fin m) // T.card ≤ r}
  let v : ι → (Fin m → ZMod 2) → ZMod 2 := fun T => rmMonomial m T.val
  have he : reedMullerCode m r = Submodule.span (ZMod 2) (Set.range v) := by
    unfold reedMullerCode
    congr 1
    ext w
    constructor
    · rintro ⟨T,hT,rfl⟩
      exact ⟨⟨T,hT⟩,rfl⟩
    · rintro ⟨T,rfl⟩
      exact ⟨T.val,T.property,rfl⟩
  rw [he] at hf
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hf
  let s := (Finset.univ.filter (fun T : ι => c T ≠ 0)).map
    ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨s,?_⟩
  constructor
  · intro T hT
    obtain ⟨U,_,rfl⟩ := Finset.mem_map.1 hT
    exact U.property
  · ext x
    have h := congrFun hc x
    have h' : (∑ T : ι, c T * rmMonomial m T.val x) = f x := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] using h
    rw [← h', xorMonomialSum]
    dsimp [s]
    rw [Finset.sum_map, Finset.sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : c T = 0
    · simp [hT]
    · simp [hT, eq_one_of_ne_zero_zmod_two hT, rmMonomial]

theorem reedMuller_weight_divisible {m r : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ reedMullerCode m r) :
    reedMullerLatticeStep m r ∣ ((Finset.univ : Finset (Fin m → ZMod 2)).filter
      (fun x => f x = 1)).card := by
  classical
  obtain ⟨s,hs,rfl⟩ := reedMuller_has_monomial_expansion hf
  by_cases hr : r = 0
  · subst r
    have hc (x : Fin m → ZMod 2) : xorMonomialSum s x = xorMonomialSum s 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      have he : T = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hs T hT))
      simp [he]
    unfold reedMullerLatticeStep
    simp_rw [hc]
    by_cases h : xorMonomialSum s 0 = 1
    · simp [h, Fintype.card_fun, ZMod.card]
    · simp [h]
  · have he : ((Finset.univ : Finset (Fin m → ZMod 2)).filter
        (fun x => xorMonomialSum s x = 1)).card = xorMonomialWeight s := by
      unfold xorMonomialWeight
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [h]; decide, eq_one_of_ne_zero_zmod_two⟩
    rw [he, reedMullerLatticeStep, if_neg hr]
    exact ax_mceliece_monomial_weight s (Nat.pos_of_ne_zero hr) hs

open Lean in
run_cmd do
  for name in #[``reedMullerLatticeStep_dvd_length,
      ``reedMuller_has_monomial_expansion, ``reedMuller_weight_divisible] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
