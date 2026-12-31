module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.LevelCrossing
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CitedInputs

/-! Converting stationary single-queue balance equations into level flows. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.ArrivalLaw

open Filter Topology Finset

variable (B : ArrivalLaw)

def single (c : ℝ) (i j : ℕ) :=
  (1-c)*arrivalTransition B i j + c*arrivalTransition B (i-1) j

lemma transition_sum (i : ℕ) : HasSum (arrivalTransition B i) 1 := by
  rw [← hasSum_nat_add_iff' i]
  have h : ∑ j ∈ range i, arrivalTransition B i j = 0 :=
    sum_eq_zero fun j hj => by simp [arrivalTransition,not_le.mpr (mem_range.mp hj)]
  rw [h]; simpa [arrivalTransition] using B.pmf_sum

lemma single_sum (c : ℝ) (i : ℕ) : HasSum (B.single c i) 1 := by
  convert ((B.transition_sum i).mul_left (1-c)).add ((B.transition_sum (i-1)).mul_left c) using 1
  · rfl
  · ring

lemma single_nonneg {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (i j : ℕ) : 0 ≤ B.single c i j := by
  have ht (k : ℕ) : 0 ≤ arrivalTransition B k j := by
    unfold arrivalTransition; split <;> simp [B.pmf_nonneg]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc') (ht i)) (mul_nonneg hc (ht _))

lemma transition_below {i n : ℕ} (hi : i ≤ n) :
    ∑ j ∈ range (n+1), arrivalTransition B i j = 1 - B.above (n-i) := by
  induction i generalizing n with
  | zero =>
    simp only [arrivalTransition,Nat.zero_le,ite_true,Nat.sub_zero]
    have h := B.pmf_sum.sub (B.above_sum n)
    rw [← h.tsum_eq,tsum_eq_sum (s := range (n+1))]
    · apply sum_congr rfl
      intro j hj
      simp [not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hj))]
    intro j hj
    simp [show n < j by simp at hj; omega]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_range_succ',Nat.succ_sub_succ_eq_sub,← ih (by omega : i ≤ n)]
      simp [arrivalTransition]

lemma single_zero (c : ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), B.single c 0 j = 1 - B.above n := by
  simp only [single,Nat.zero_sub,sum_add_distrib,← mul_sum,B.transition_below (Nat.zero_le n),Nat.sub_zero]
  ring

lemma single_busy (c : ℝ) {i n : ℕ} (hi : i < n) :
    ∑ j ∈ range (n+1), B.single c (i+1) j = 1 - B.up c (n-(i+1)) := by
  have he : B.above (n-i) = B.above (n-(i+1)) - B.pmf (n-(i+1)+1) := by
    conv_lhs => rw [show n-i = n-(i+1)+1 by omega,above_succ]
  simp only [single,Nat.add_sub_cancel,sum_add_distrib,← mul_sum,
    B.transition_below (show i+1 ≤ n from hi),B.transition_below hi.le,he,up]
  ring

lemma single_down (c : ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), B.single c (n+1) j = B.down c := by
  rw [sum_range_succ,sum_eq_zero]
  · simp [single,arrivalTransition,down]
  intro j hj
  have h := mem_range.mp hj
  simp [single,arrivalTransition,not_le.mpr h,not_le.mpr (show j < n+1 by omega)]

variable {B} {c : ℝ} {p : ℕ → ℝ}

theorem single_flow (h : ∀ j, HasSum (fun i => p i * B.single c i j) (p j)) :
    B.Flow c p := by
  intro n
  have he : ∑ j ∈ range (n+1), p j =
      ∑ i ∈ range (n+2), p i * ∑ j ∈ range (n+1), B.single c i j := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← (h j).tsum_eq,tsum_eq_sum (s := range (n+2))]
    intro i hi
    simp only [mem_range] at hj hi
    simp [single,arrivalTransition,show ¬ i ≤ j by omega,show ¬ i-1 ≤ j by omega]
  have hbusy : ∑ i ∈ range n, p (i+1) * ∑ j ∈ range (n+1), B.single c (i+1) j =
      (∑ i ∈ range n, p (i+1)) - ∑ k ∈ range n, B.up c k * p (n-k) := by
    rw [← sum_range_reflect (fun k => B.up c k * p (n-k)),← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    rw [B.single_busy c hh, show n-1-i = n-(i+1) by omega,show n-(n-(i+1)) = i+1 by omega]
    ring
  rw [sum_range_succ' p,sum_range_succ _ (n+1),sum_range_succ',hbusy,
    B.single_zero,B.single_down] at he
  linarith

theorem stationary_rate (hs : B.IsSteep) (hc : B.mean < c) (hc' : c < 1)
    (hn : ∀ n, 0 ≤ p n) (ht : HasSum p 1)
    (h : ∀ j, HasSum (fun i => p i * B.single c i j) (p j)) :
    ∃ r : ℝ, 1 < r ∧ ↑r < B.radius ∧ B.mgf r*(1-c*(1-r⁻¹)) = 1 ∧
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*Real.log (rightTail p n))) atTop (𝓝 (Real.log r)) := by
  obtain ⟨r,hr,hR,he,_⟩ := B.service_root hs hc hc'
  exact ⟨r,hr,hR,he,(single_flow h).rate hc hc' hn ht hr hR he⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.ArrivalLaw
