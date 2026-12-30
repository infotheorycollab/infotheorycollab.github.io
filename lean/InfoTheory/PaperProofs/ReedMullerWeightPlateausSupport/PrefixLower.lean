import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PrefixBlocks
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalEnumerator
import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite prefix interpolation for the cumulative weight count. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc ReedMullerGeneralDmc
open CssStabilizerGvBarriers Finset Filter

/-- Independent low-weight words on L prefix blocks inject into the
larger code and their total weight is bounded by L times the radius. -/
theorem prefix_count_interpolation {t m r w W L : ℕ} (hL : L ≤ 2^t) (hw : L*w ≤ W) :
    rmLowWeightCount m r w ^ L ≤ rmLowWeightCount (t+m) (r+t) W := by
  classical
  have hcard : Fintype.card (BitVector t) = 2^t := by simp [BitVector, ZMod.card]
  obtain ⟨S,hSU,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (BitVector t)))
    (n := L) (by simpa [hcard] using hL)
  let Inner := {g : reedMullerCode m r // rmWordWeight g.val ≤ w}
  let Outer := {g : reedMullerCode (t+m) (r+t) // rmWordWeight g.val ≤ W}
  let Q (family : S → Inner) (a : BitVector t) := if h : a ∈ S then (family ⟨a,h⟩).val.val else 0
  let extn (family : S → Inner) : Outer :=
    ⟨⟨prefixConcatenate (Q family), prefixConcatenate_mem (Q family) (fun a => by
      unfold Q
      split_ifs
      · exact (family _).val.property
      · exact Submodule.zero_mem _)⟩,by
      change rmWordWeight (prefixConcatenate (Q family)) ≤ W
      rw [prefixConcatenate_weight]
      have hbound : (∑ a : BitVector t, rmWordWeight (Q family a)) ≤
          ∑ a : BitVector t, if a ∈ S then w else 0 := by
        apply Finset.sum_le_sum
        intro a _
        unfold Q
        split_ifs with ha
        · exact (family ⟨a,ha⟩).property
        · simp [rmWordWeight]
      refine hbound.trans ?_
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,hS]
      simpa [nsmul_eq_mul] using hw⟩
  have hInjective : Function.Injective extn := by
    intro A B he
    have he' := congrArg (fun u : Outer => u.val.val) he
    change prefixConcatenate (Q A) = prefixConcatenate (Q B) at he'
    have hq := prefixConcatenate_injective he'
    funext a
    apply Subtype.ext
    apply Subtype.ext
    simpa only [Q, a.property, dite_true] using congrFun hq a.val
  have h := Nat.card_le_card_of_injective extn hInjective
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := S),Fintype.card_coe,hS] at h
  exact h

/-- Strict dyadic approximants from below with a prescribed error. -/
theorem dyadic_prefix_approximation {x η : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) (hη : 0 < η) :
    ∃ t L : ℕ, L ≤ 2^t ∧ (0:ℝ) < L/(2:ℝ)^t ∧ x-η < L/(2:ℝ)^t ∧ L/(2:ℝ)^t < x := by
  have hpow : Tendsto (fun t : ℕ => (2:ℝ)^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨t, ht⟩ := (hpow.eventually_ge_atTop (max (2/x) (3/η))).exists
  let D := (2:ℝ)^t
  let L := ⌊x*D⌋₊ - 1
  have hd : 0 < D := by positivity
  have hxD : 2 ≤ x*D := by
    rw [mul_comm]
    exact (div_le_iff₀ hx.1).1 ((le_max_left _ _).trans ht)
  have hηD : 3 ≤ η*D := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).1 ((le_max_right _ _).trans ht)
  have hh : 2 ≤ ⌊x*D⌋₊ := (Nat.le_floor_iff (mul_nonneg hx.1.le hd.le)).2 (by simpa using hxD)
  have hL : (L:ℝ) + 1 = ⌊x*D⌋₊ := by
    dsimp only [L]
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  have h₁ := Nat.floor_le (mul_nonneg hx.1.le hd.le)
  have h₂ := Nat.lt_floor_add_one (x*D)
  have hlt : (L:ℝ) < x*D := by linarith
  have hLd : (L:ℝ) ≤ D := hlt.le.trans (mul_le_of_le_one_left hd.le hx.2)
  have hLp : 0 < L := by dsimp [L]; omega
  have hLn : L ≤ 2^t := by
    change (L:ℝ) ≤ (2:ℝ)^t at hLd
    exact_mod_cast hLd
  refine ⟨t,L,hLn,div_pos (by exact_mod_cast hLp) hd, ?_, (div_lt_iff₀ hd).2 hlt⟩
  exact (lt_div_iff₀ hd).2 (by linarith)

open Lean in
run_cmd do
  for name in #[``prefix_count_interpolation, ``dyadic_prefix_approximation] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
