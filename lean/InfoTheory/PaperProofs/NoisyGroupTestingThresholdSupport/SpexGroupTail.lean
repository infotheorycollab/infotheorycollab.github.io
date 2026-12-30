import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexGroupMoment
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexBandLoad

/-! Exponential probability bound for an overloaded compartment. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical
variable {L n m : ℕ}

theorem overloaded_le (hL : 0 < L) (S : Finset (Fin n)) (a : Fin L) {t : ℝ} (ht : 0 < t) :
    weight (fun g : Fin n → Fin L => m < (S.filter fun i => g i = a).card) ≤
      (Fintype.card (Fin n → Fin L):ℝ)*
        Real.exp (S.card*((Real.exp t-1)/L)-t*(m+1:ℝ)) := by
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (b := ∑ g : Fin n → Fin L,
    Real.exp (t*((S.filter fun i => g i = a).card:ℝ))) ?_ ?_
  · unfold weight
    rw [sum_mul]
    apply sum_le_sum
    intro g _
    split
    · rename_i h
      rw [one_mul,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) ht.le
    · rw [zero_mul]
      exact (Real.exp_pos _).le
  · rw [group_moment hL,Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn : 0 ≤ (Real.exp t-1)/L :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le)) (by positivity)
    rw [add_comm]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

theorem compartment_tilt {r : ℝ} (hr : 1 < r) :
    ∃ t > (0:ℝ), Real.exp t - 1 < t*r := by
  let y := (1+r)/2
  have hy : 1 < y := by unfold y; linarith
  have hy' : y < r := by unfold y; linarith
  have ht := Real.log_pos hy
  refine ⟨Real.log y,ht,?_⟩
  rw [Real.exp_log (zero_lt_one.trans hy)]
  have h := mul_le_mul_of_nonneg_right
    (Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans hy)) (zero_lt_one.trans hy).le
  rw [sub_mul,inv_mul_cancel₀ (zero_lt_one.trans hy).ne',one_mul] at h
  exact h.trans_lt (mul_lt_mul_of_pos_left hy' ht)

set_option maxHeartbeats 500000 in
theorem unbalanced_le {J s : ℕ} (hL : 0 < J*s) {r t : ℝ} (ht : 0 < t)
    (S : Finset (Fin n)) (hm : (S.card:ℝ)*r/(J*s:ℕ) ≤ m+1) :
    weight (fun g : Fin n → Fin (J*s) => ¬Balanced g S m) ≤
      (Fintype.card (Fin n → Fin (J*s)):ℝ)*
        (((J*s:ℕ):ℝ)*Real.exp (-(S.card:ℝ)*((t*r-(Real.exp t-1))/(J*s:ℕ)))) := by
  refine (weight_cover (fun g : Fin n → Fin (J*s) => ¬Balanced g S m) (univ : Finset (Fin (J*s))) (fun a (g : Fin n → Fin (J*s)) => m < (S.filter fun i => g i = a).card)
    ?_ (fun a _ => overloaded_le (m := m) hL S a ht)).trans ?_
  · intro g hg
    unfold Balanced at hg
    push Not at hg
    obtain ⟨a,ha⟩ := hg
    exact ⟨a,mem_univ _,ha⟩
  · rw [card_univ,Fintype.card_fin,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left hm ht.le
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``unbalanced_le,``compartment_tilt] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
