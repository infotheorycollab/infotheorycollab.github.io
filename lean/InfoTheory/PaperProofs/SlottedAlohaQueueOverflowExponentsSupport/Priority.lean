module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Edge
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CitedInputs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The strict-priority example has an explicit stationary law. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Edge

open Filter Topology

def rival : ℕ → ℝ
  | 0 => 2/3
  | n+1 => 8/27*(1/9)^n

def mass (q : ℕ × ℕ) := A.pmf q.1 * rival q.2

theorem rival_nonneg (n : ℕ) : 0 ≤ rival n := by
  cases n <;> simp only [rival] <;> positivity

theorem rival_total : HasSum rival 1 := by
  rw [← hasSum_nat_add_iff' 1]
  have h := ((hasSum_geometric_of_lt_one (r := (1/9:ℝ)) (by norm_num) (by norm_num)).mul_left (8/27))
  norm_num [rival] at h ⊢
  exact h

theorem input_total : HasSum A.pmf 1 := by
  have h := A.summable_mgf 1 zero_le_one A.one_lt_radius
  simp only [one_pow,mul_one] at h
  exact A.pmf_tsum_one ▸ h.hasSum

theorem mass_total : HasSum mass 1 := by
  have h := input_total.mul rival_total
    (input_total.summable.mul_of_nonneg rival_total.summable A.pmf_nonneg rival_nonneg)
  rw [one_mul] at h
  exact h

def precursors (j : ℕ) : Finset (ℕ × ℕ) :=
  ({0,1} : Finset ℕ) ×ˢ ({j-1,j,j+1} : Finset ℕ)

theorem outside (i j : ℕ) : ∀ q ∉ precursors j,
    mass q * queueKernel A A priority 1 1 q (i,j) = 0 := by
  rintro ⟨a,b⟩ h
  simp [precursors] at h
  by_cases ha : a = 0 ∨ a = 1
  · have hb := h ha
    have h0 : arrivalTransition A b j = 0 := by
      simp only [arrivalTransition,A,bernoulliArrival]
      split_ifs <;> first | rfl | omega
    have h1 : arrivalTransition A (b-1) j = 0 := by
      simp only [arrivalTransition,A,bernoulliArrival]
      split_ifs <;> first | rfl | omega
    simp [queueKernel,h0,h1]
  push Not at ha
  simp [mass,A,bernoulliArrival,ha.1,ha.2]

theorem row (a b i j : ℕ) (ha : a = 0 ∨ a = 1) :
    queueKernel A A priority 1 1 (a,b) (i,j) =
    A.pmf i * arrivalTransition A (if a = 0 then b-1 else b) j := by
  have hpost : arrivalTransition A 0 i = A.pmf i := by simp [arrivalTransition]
  rcases ha with rfl|rfl <;> by_cases hb : b = 0 <;>
    norm_num [queueKernel,priority,TwoUserMprChannel.nu1,TwoUserMprChannel.nu2,
      TwoUserMprChannel.mu1,TwoUserMprChannel.mu2,TwoUserMprChannel.mu12,hb,hpost]

theorem balance_at (i j : ℕ) :
    HasSum (fun q => mass q * queueKernel A A priority 1 1 q (i,j)) (mass (i,j)) := by
  suffices he : ∑ q ∈ precursors j, mass q * queueKernel A A priority 1 1 q (i,j) = mass (i,j) by
    exact he ▸ hasSum_sum_of_ne_finset_zero (outside i j)
  unfold precursors
  rw [Finset.sum_product]
  simp only [Finset.sum_insert (show (0:ℕ) ∉ ({1} : Finset ℕ) by simp),
    Finset.sum_singleton,row 0 _ _ _ (Or.inl rfl),row 1 _ _ _ (Or.inr rfl)]
  match j with
  | 0 => norm_num [mass,rival,arrivalTransition,A,bernoulliArrival] <;> split_ifs <;> ring
  | 1 => norm_num [mass,rival,arrivalTransition,A,bernoulliArrival] <;> split_ifs <;> ring
  | n+2 =>
    simp only [Nat.add_sub_cancel,mass,rival,arrivalTransition,A,bernoulliArrival]
    norm_num [pow_succ] <;> split_ifs <;> ring

def stationary : StationaryQueues A A priority 1 1 where
  hp1 := ⟨zero_lt_one,le_rfl⟩
  hp2 := ⟨zero_lt_one,le_rfl⟩
  mass := mass
  nonneg q := mul_nonneg (A.pmf_nonneg q.1) (rival_nonneg q.2)
  total := mass_total
  invariant r := balance_at r.1 r.2

theorem priority_tail_one {n : ℕ} (hn : 2 ≤ n) : stationary.tail1 n = 0 := by
  unfold StationaryQueues.tail1
  rw [tsum_eq_sum (s := ∅)]
  · simp
  rintro ⟨a,b⟩ _
  change (if n ≤ a then A.pmf a * rival b else 0) = 0
  split
  · simp [A,bernoulliArrival,show a ≠ 0 by omega,show a ≠ 1 by omega]
  · rfl

theorem priority_tail_two (n : ℕ) :
    (∑' q : ℕ × ℕ, if n+1 ≤ q.2 then stationary.mass q else 0) = 3*(1/9:ℝ)^(n+1) := by
  let f := fun j => if n+1 ≤ j then rival j else 0
  have ht : HasSum f (3*(1/9:ℝ)^(n+1)) := by
    rw [← hasSum_nat_add_iff' (n+1)]
    have hz : ∑ j ∈ Finset.range (n+1), f j = 0 :=
      Finset.sum_eq_zero (fun j hj => by unfold f; rw [if_neg (not_le.mpr (Finset.mem_range.mp hj))])
    rw [hz,sub_zero]
    have hs := (hasSum_geometric_of_lt_one (r := (1/9:ℝ)) (by norm_num)
      (by norm_num)).mul_left (8/27*(1/9)^n)
    convert hs using 1
    · funext j
      simp [f,rival,← Nat.add_assoc,pow_add]
      ring
    · ring
  have hf : ∀ j, 0 ≤ f j := by intro j; unfold f; split; exact rival_nonneg _; exact le_rfl
  have h := input_total.mul ht (input_total.summable.mul_of_nonneg ht.summable A.pmf_nonneg hf)
  simpa only [stationary,mass,f,mul_ite,mul_zero,one_mul] using h.tsum_eq

theorem priority_rate_two :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * Real.log
      (∑' q : ℕ × ℕ, if n ≤ q.2 then stationary.mass q else 0)))
      atTop (𝓝 (Real.log 9)) := by
  have hc : Tendsto (fun n : ℕ => Real.log 9 - (n:ℝ)⁻¹ * Real.log 3)
      atTop (𝓝 (Real.log 9)) := by
    simpa using (tendsto_const_nhds (x := Real.log 9)).sub
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const (Real.log 3))
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [priority_tail_two,Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      one_div,Real.log_inv]
    push_cast
    field_simp
    ring

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Edge
