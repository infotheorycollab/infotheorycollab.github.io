import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Corners
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.BookShare

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity Known.Certificates.TwoObserverDmcCapacity
namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G]

theorem Region.trim_rate {ν : ProbDist G} {a b r R : ℝ}
    (h : Region ν a b r) (hr : R ≤ r) : Region ν a b R := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨C,hc,hk,hl,hm⟩ := hn
  exact ⟨C,hc,hk,hl,(Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hr ε) (Nat.cast_nonneg _))).trans hm⟩

variable (F : Type) [Field F] [Fintype F] [Module F G]
include F

theorem region_one (ν : ProbDist G) (hc : 2 ≤ Fintype.card G)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : let L := log2 (Fintype.card G)
         let H := shannonEntropy ν
         b ≤ L-H + H * min (a/L) 1) :
    twoObserverCapacity (km ν) a b = b := by
  let L := log2 (Fintype.card G)
  let H := shannonEntropy ν
  let c := L-H
  have hL : 0 < L := div_pos (Real.log_pos (by exact_mod_cast
    (show 1 < Fintype.card G by omega))) (Real.log_pos one_lt_two)
  refine le_antisymm ((cut_set ν ha hb).trans ((min_le_right _ _).trans (min_le_left _ _))) ?_
  by_cases hb' : b ≤ c
  · exact (decode_trim F ν hb hb').lower ha le_rfl
  have hc' := lt_of_not_ge hb'
  have hH : 0 < H := by
    have hh : b ≤ c + H*1 := h.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (shannonEntropy_nonneg _)) _)
    linarith
  let α := (b-c)/H
  have hα : 0 ≤ α := div_nonneg (by linarith) hH.le
  have hα' : α ≤ min (a/L) 1 := by
    rw [show α = (b-c)/H by rfl,div_le_iff₀ hH,mul_comm]
    change b ≤ c + H*min (a/L) 1 at h
    linarith
  have hx := (le_div_iff₀ hL).mp (hα'.trans (min_le_left _ _))
  have he : α*L+(1-α)*c = b := by
    have hh : α*H = b-c := div_mul_cancel₀ _ hH.ne'
    unfold c at *
    linarith
  have hs : Region ν (α*L+(1-α)*0) (α*L+(1-α)*c) (α*L+(1-α)*c) :=
    (raw_point F ν).mix (decode_forward F ν) hα (hα'.trans (min_le_right _ _))
  rw [he] at hs
  exact hs.lower (by simpa) le_rfl

theorem region_two (ν : ProbDist G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ shannonEntropy ν)
    (h' : log2 (Fintype.card G) - shannonEntropy ν + 2*a ≤ b) :
    twoObserverCapacity (km ν) a b = log2 (Fintype.card G) - shannonEntropy ν + a := by
  let L := log2 (Fintype.card G)
  let H := shannonEntropy ν
  let c := L-H
  refine le_antisymm ((cut_set ν ha hb).trans ((min_le_right _ _).trans (min_le_right _ _))) ?_
  obtain hz|hp := ha.eq_or_lt
  · subst a
    simp only [add_zero]
    exact (decode_forward F ν).lower le_rfl (by linarith)
  have hH : 0 < H := hp.trans_le h
  let α := a/H
  have hα : 0 ≤ α := div_nonneg ha hH.le
  have hα' : α ≤ 1 := (div_le_iff₀ hH).mpr (by simpa using h)
  have hh : α*H = a := div_mul_cancel₀ _ hH.ne'
  have he : α*L+(1-α)*c = c+a := by unfold c; linarith
  have hs : Region ν (α*H+(1-α)*0) (α*(L+H)+(1-α)*c) (α*L+(1-α)*c) :=
    (km_point F ν).mix (decode_forward F ν) hα hα'
  rw [he,hh,mul_zero,add_zero] at hs
  change c + 2*a ≤ b at h'
  exact hs.lower le_rfl (by linarith)
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.region_one, ``Nested.region_two] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
