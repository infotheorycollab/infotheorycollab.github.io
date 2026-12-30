import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Sizes
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Chain
import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.CitedInputs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Application to exact-weight chains, from the cited Hadamard order bound -/
noncomputable section
open Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open InfoTheory.PaperProofs.HammingWeightSquareRoot
open Signs Line

variable {N r t : ℕ}

theorem had_real (h : IsHadamardOrder N) : Had N := by
  obtain ⟨hN,H,hH⟩ := h
  refine ⟨hN, fun i j => H i j,?_,?_⟩
  · intro i j
    rcases hH.1 i j with he|he <;> simp [he,Sign]
  · intro i j
    split
    · subst j;simpa using congrArg (Int.cast (R := ℝ)) (hH.row_dot_self i)
    · simpa using congrArg (Int.cast (R := ℝ)) (hH.2 i j ‹_›)

theorem gap_density (gap : HadamardGapInput) : DenseOrders := by
  have ex (x : ℝ) : ∃ h : ℕ, gap.X₀ ≤ x →
      Had h ∧ (h:ℝ) ≤ x ∧ x-gap.C*x^((1:ℝ)/4) ≤ (h:ℝ) := by
    by_cases hx : gap.X₀ ≤ x
    · obtain ⟨h,hh,h1,h2⟩ := gap.exists_hadamard_order x hx
      exact ⟨h,fun _ => ⟨had_real hh,h1,h2⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose φ hφ using ex
  refine ⟨φ,?_,?_⟩
  · filter_upwards [eventually_ge_atTop gap.X₀] with x hx
    exact ⟨(hφ x hx).1,(hφ x hx).2.1⟩
  · have h := ((tendsto_rpow_neg_atTop (show (0:ℝ)<3/4 by norm_num)).const_mul gap.C).const_sub 1
    rw [mul_zero,sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop gap.X₀,eventually_gt_atTop 0] with x hx hp
      rw [show -(3/4:ℝ) = 1/4-1 by ring,Real.rpow_sub hp,Real.rpow_one,le_div_iff₀ hp]
      apply le_trans _ (hφ x hx).2.2
      exact le_of_eq (by field_simp)
    · filter_upwards [eventually_ge_atTop gap.X₀,eventually_gt_atTop 0] with x hx hp
      exact (div_le_one hp).mpr (hφ x hx).2.1

def bit (x : ℝ) : Bool := decide (x=1)
theorem bits_corr (p : ℕ → Fin r → ℝ) (hp : ∀ i c, Sign (p i c)) (i j : ℕ) :
    Corr p i j = (r:ℝ)-2*hammingDist (bit ∘ p i) (bit ∘ p j) := by
  have hh (c : Fin r) : p i c*p j c =
      1 - 2*(if (bit ∘ p i) c ≠ (bit ∘ p j) c then 1 else 0) := by
    rcases hp i c with h|h <;> rcases hp j c with g|g <;> norm_num [h,g,bit]
  rw [Corr,hammingDist,card_filter,Nat.cast_sum]
  simp only [hh,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,← mul_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem works_limit (h : Works t r) : Limit 1 t ≤ r := by
  obtain ⟨F,⟨p,hp,he⟩,hf⟩ := h
  let v (i) := bit ∘ p i
  have h' (i j : ℕ) (hij : i<j) : 2*t+1 ≤ j-i+hammingDist (v i) (v j) := by
    by_cases hj : j-i ≤ 2*t
    · have hh := hf i j hij hj
      rw [← he,bits_corr p hp] at hh
      apply Nat.cast_le (α := ℝ) |>.mp
      simp only [v,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      linarith
    · omega
  apply (stabilization Nat.one_pos t).2.2.2
  refine ⟨v,fun i j hij => ?_⟩
  simp only [Nat.div_one] at hij
  rcases lt_or_gt_of_ne hij with h|h
  · rw [natDist_eq_sub_of_le h.le];exact h' _ _ h
  · rw [natDist_eq_sub_of_le_right h.le,hammingDist_comm];exact h' _ _ h

theorem exact_unit (gap : HadamardGapInput) (hN : 10 ≤ N) :
    ∀ᶠ t : ℕ in atTop, Limit 1 t ≤ ⌈4*(t:ℝ)-(D N-12/N)*√t⌉₊ := by
  filter_upwards [Signs.unit (gap_density gap)
    (fun k => had_real (isHadamardOrder_two_pow k)) hN] with t ht
  exact works_limit ht
