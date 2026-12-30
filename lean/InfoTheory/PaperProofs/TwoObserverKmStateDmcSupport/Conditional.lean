import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerCondition
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Information
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Frontier

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer

variable {Ω A B C D : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable (P : ProbDist Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C)

theorem given_chain : given P (pair x y) z = given P x (pair y z) + given P y z := by
  have e : H P (pair (pair x y) z) = H P (pair x (pair y z)) := by
    apply H_eq
    simp [pair, and_assoc]
  unfold given
  rw [e]
  ring

theorem given_flip : given P (pair x y) z = given P (pair y x) z := by
  unfold given
  congr 1
  apply H_eq
  simp [pair, and_comm]

theorem given_factors {w : Ω → D} (h : ∀ i j, z i = z j → (x i = x j ↔ w i = w j)) :
    given P x z = given P w z := by
  unfold given
  congr 1
  apply H_eq
  intro i j
  simp only [pair, Prod.mk.injEq]
  by_cases e : z i = z j
  · simp [e,h i j e]
  · simp [e]

theorem conditioning_swap : given P x (pair y z) = given P x (pair z y) :=
  le_antisymm (given_le _ _ fun i j e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
    (given_le _ _ fun i j e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem given_two (a b : Ω → Bool) :
    given P (pair a b) z ≤ 2 := by
  have h : ∀ (u : Ω → Bool) {T : Type} [Fintype T] (w : Ω → T), given P u w ≤ 1 := by
    intro u T _ w
    apply (given_le_H P u w).trans
    have hh := shannonEntropy_le_log2_card (P.map u)
    simpa [H, log2, (Real.log_pos one_lt_two).ne'] using hh
  rw [given_chain]
  exact (add_le_add (h a _) (h b _)).trans_eq (by norm_num)

theorem conditional_chord {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (s t : Ω → Bool)
    (h : ∀ c, 0 < (P.map z).pmf c →
      H (slice P z c) t = mglFun p (H (slice P z c) s)) :
    given P t z ≤ binaryEntropy p + (1 - binaryEntropy p) * given P s z := by
  rw [disintegrate, disintegrate P s]
  have hd : ∑ c, (P.map z).pmf c * binaryEntropy p = binaryEntropy p := by
    rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]
  calc
    _ ≤ ∑ c, (P.map z).pmf c * (binaryEntropy p +
        (1-binaryEntropy p) * H (slice P z c) s) := by
      refine Finset.sum_le_sum fun c _ => ?_
      rcases ((P.map z).nonneg c).eq_or_lt with hc|hc
      · simp [←hc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [h c hc]
      let u := H (slice P z c) s
      have hu : 0 ≤ u := shannonEntropy_nonneg _
      have hu' : u ≤ 1 := by
        have hs := shannonEntropy_le_log2_card ((slice P z c).map s)
        simpa [u,H,log2,(Real.log_pos one_lt_two).ne'] using hs
      have hj := (convexOn_mglFun hp.le hp'.le).2 (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr hu') hu (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, curve_zero, curve_one] at hj
      change mglFun p u ≤ binaryEntropy p + (1-binaryEntropy p) * u
      linarith
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, hd, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring

open Lean in
run_cmd do
  for n in #[``given_chain, ``given_flip, ``given_factors, ``conditioning_swap, ``given_two, ``conditional_chord] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
