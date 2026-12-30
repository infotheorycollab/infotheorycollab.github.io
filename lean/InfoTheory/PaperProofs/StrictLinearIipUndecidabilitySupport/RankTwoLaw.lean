import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RawRankSplit
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-! A two-symbol finite-field law for all rank-at-most-two raw tables,
including arbitrary loops and parallel classes. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open InfoTheory.Bridge InfoTheory.Known

private theorem projection_uniform {K : Type} [Field K] [Fintype K] (t : K) :
    (ProbDist.uniform : ProbDist (K × K)).map (fun x => x.1 + t * x.2) =
      (ProbDist.uniform : ProbDist K) := by
  classical
  unfold ProbDist.map ProbDist.uniform
  congr
  funext y
  rw [Fintype.sum_prod_type_right]
  have hc : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [← eq_sub_iff_add_eq, Fintype.card_prod]

variable {n : ℕ} {R : Vector n}

private theorem field_law (hR : UnitRank R) (ht : R Finset.univ ≤ 2)
    {K : Type} [Field K] [Fintype K] (t : Finset (Fin n) ↪ K) :
    IsEntropicVector n (log2 (Fintype.card K) • R) := by
  classical
  let e := Fintype.equivFin K
  let f (x : K × K) (i : Fin n) := e (if R {i} = 1 then x.1 + t (line R i) * x.2 else 0)
  let P := (ProbDist.uniform : ProbDist (K × K))
  convert entropic_of_rows P f using 1
  ext S
  rw [Pi.smul_apply, smul_eq_mul]
  rcases mask_cases hR ht S with ⟨hz, hzero⟩ | ⟨ho, i, hi, hri, hall⟩ |
      ⟨htwo, i, hi, j, hj, hri, hrj, hne⟩
  · rw [hz, mul_zero]
    symm
    apply MapEntropy.entropy_map_eq_zero_of_const
    intro x y
    funext u
    simp [f, hzero u.val u.property]
  · let q (x : K × K) := x.1 + t (line R i) * x.2
    let g (b : K) (u : S) := e (if R {u.val} = 1 then b else 0)
    have hg : Function.Injective g := by
      intro b c he
      simpa [g, hri] using congrFun he ⟨i, hi⟩
    have hf : (fun x (u : S) => f x u.val) = g ∘ q := by
      funext x u
      by_cases hru : R {u.val} = 1
      · simp [f, g, q, hru, hall u.val u.property hru]
      · simp [f, g, hru]
    have hq : P.map q = ProbDist.uniform := projection_uniform _
    rw [ho, mul_one, hf, ← map_comp_eq, shannonEntropy_map_injective _ hg,
      hq, shannonEntropy_uniform]
  · rw [htwo, shannonEntropy_map_injective]
    · have hp : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
      rw [show P = ProbDist.uniform from rfl, shannonEntropy_uniform,
        Fintype.card_prod, Nat.cast_mul, log2_mul_pos hp hp]
      ring
    · intro x y he
      have hi' : x.1 + t (line R i) * x.2 = y.1 + t (line R i) * y.2 := by
        simpa [f, hri] using congrFun he ⟨i, hi⟩
      have hj' : x.1 + t (line R j) * x.2 = y.1 + t (line R j) * y.2 := by
        simpa [f, hrj] using congrFun he ⟨j, hj⟩
      have hd : (t (line R i) - t (line R j)) * (x.2 - y.2) = 0 := by
        linear_combination hi' - hj'
      have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left
        (sub_ne_zero.mpr (t.injective.ne hne)))
      rw [h₂] at hi'
      exact Prod.ext (add_right_cancel hi') h₂

theorem rank_two_almostEntropic (hR : UnitRank R) (ht : R Finset.univ ≤ 2) :
    InAlmostEntropicCone n R := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (Fintype.card (Finset (Fin n)))
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨t⟩ : Nonempty (Finset (Fin n) ↪ ZMod p) :=
    Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; exact hp)
  have hpos : 0 < log2 (Fintype.card (ZMod p)) := by
    rw [ZMod.card, log2]
    exact div_pos (Real.log_pos (by exact_mod_cast hp'.one_lt)) (Real.log_pos (by norm_num))
  have he := almostEntropic_smul (entropic_almostEntropic (field_law hR ht t))
    (inv_nonneg.mpr hpos.le)
  rwa [inv_smul_smul₀ hpos.ne'] at he

theorem rank_three_of_weights (hR : UnitRank R) (ht : R Finset.univ ≤ 3)
    {h : Vector n} (hh : h ∈ slice n) (hw : Weights R h) : InAlmostEntropicCone n R := by
  rcases weighted_dichotomy hR ht hh hw with he | ⟨P, Q, rfl, hP, hQ, hm, hn⟩
  · exact he
  · exact almostEntropic_add (rank_two_almostEntropic hP hm) (rank_two_almostEntropic hQ hn)

end RawRank
end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.rank_two_almostEntropic,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.rank_three_of_weights] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
