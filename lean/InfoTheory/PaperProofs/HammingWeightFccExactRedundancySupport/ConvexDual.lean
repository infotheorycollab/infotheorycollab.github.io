import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Cliques
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Obstructions

/-! # Convex decreasing optimal duals, Theorem 9(a)

The alternating word simultaneously saturates the cuts of all contiguous
unweighted cliques. Consequently the sum of the scaled capacities is at
most one. The same lift works directly with this inequality.
-/
noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.General
open Finset Shift

variable {H : ℕ} {g y : ℕ → ℝ} {α : ℝ}

def dense (n : ℕ) : Clique := ⟨n,id,fun _ => 1,n/2⟩
def tri (g : ℕ → ℝ) (n : ℕ) := (dense n).objective g
def diff2 (y : ℕ → ℝ) (k : ℕ) := y k - 2*y (k+1) + y (k+2)

theorem dense_good {n : ℕ} (hn : n ≤ H+1) : (dense n).Good H := by
  simp [Clique.Good,dense,Clique.W]
  constructor <;> intros <;> omega

theorem tri_next (g : ℕ → ℝ) (n : ℕ) :
    tri g (n+1) = tri g n + ∑ i ∈ range n, g (n-i) := by
  simp only [tri,Clique.objective,Clique.total,dense,id_eq,Nat.cast_one,one_mul]
  rw [sum_range_succ]

theorem tri_step (g : ℕ → ℝ) (n : ℕ) :
    tri g (n+2) - 2*tri g (n+1) + tri g n = g (n+1) := by
  have h : (∑ i ∈ range (n+1), g (n+1-i)) = (∑ i ∈ range n, g (n-i)) + g (n+1) := by
    rw [sum_range_succ']
    simp
  rw [tri_next g (n+1),h,tri_next g n]
  ring

theorem parts (g y : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Icc 1 n, diff2 y k * tri g (k+1)) =
    (∑ j ∈ Icc 1 n, y j*g j) + y (n+2)*tri g (n+1) - y (n+1)*(2*tri g (n+1)-tri g n) := by
  induction n with
  | zero => simp [tri,dense,Clique.objective,Clique.total]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),sum_Icc_succ_top (by omega : 1 ≤ n+1),ih]
    unfold diff2
    linarith only [congrArg (fun x => y (n+1)*x) (tri_step g n)]

def parityDemand (j : ℕ) : ℝ := (j%2:ℕ)

theorem alternating_dist (j : ℕ) : alternating.dist j false false = parityDemand j := by
  have he (i : ℕ) : alternating.read i false = decide (i%2 = 1) := by
    change Nat.testBit 2 (i%2) = _
    have : i%2 = 0 ∨ i%2 = 1 := by omega
    rcases this with h|h <;> rw [h] <;> decide
  unfold Cycle.dist
  rw [show alternating.n = 2 from rfl]
  have hj : j%2 = 0 ∨ j%2 = 1 := by omega
  rcases hj with h|h
  · have hh : (1+j)%2 = 1 := by omega
    norm_num [sum_range_succ,he,parityDemand,h,hh,delta]
  · have hh : (1+j)%2 = 0 := by omega
    norm_num [sum_range_succ,he,parityDemand,h,hh,delta]

theorem odd_count (n : ℕ) :
    (∑ i ∈ range n, parityDemand (n-i)) = ((n+1)/2:ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero,ih]
    unfold parityDemand
    rw [← Nat.cast_add]
    congr 1
    omega

theorem alternating_cap (n : ℕ) : tri parityDemand n = ((dense n).cap:ℝ) := by
  induction n with
  | zero => simp [tri,dense,Clique.objective,Clique.total,Clique.cap,Clique.W]
  | succ n ih =>
    rw [tri_next,ih,odd_count,← Nat.cast_add]
    congr 1
    simp [Clique.cap,dense,Clique.W]
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h|h
    · rw [show (n+1)/2=n/2 by omega,show n+1-n/2=n-n/2+1 by omega]
      ring
    · rw [show (n+1)/2=n/2+1 by omega,show n+1-(n/2+1)=n-n/2 by omega,
        show n-n/2=n/2+1 by omega]
      ring

theorem convex_sep (hg : ∀ j ∈ Icc 1 H, 0 ≤ g j) (ha : 0 < α)
    (hf : 0 < sInf (Base H g)) (hy : Optimal H g y)
    (hY : y (H+1) = 0) (hY' : y (H+2) = 0)
    (hd : ∀ j ∈ Icc 1 H, 0 ≤ diff2 y j) :
    sInf (Coupled H g α) = sInf (Separated H g α) ∧
    sInf (Separated H g α) = α+sInf (Base H g) := by
  have htri (f : ℕ → ℝ) :
      (∑ k ∈ Icc 1 H, diff2 y k * tri f (k+1)) = ∑ j ∈ Icc 1 H, y j*f j := by
    simpa only [hY,hY',zero_mul,add_zero,sub_zero] using parts f y H
  let c := ∑ k ∈ Icc 1 H, diff2 y k * tri parityDemand (k+1)
  have hc : c ≤ 1 := by
    unfold c
    rw [htri]
    simpa only [alternating_dist] using hy.2.1 alternating (bin_mk 2 2 (by decide))
  have hn : 0 ≤ c := sum_nonneg (fun k hk => mul_nonneg (hd _ hk)
    (by rw [alternating_cap]; positivity))
  apply conclude hg ha
  intro L hL
  have step (k : ℕ) (hk : k ∈ Icc 1 H) : diff2 y k *
      (tri g (k+1) + tri parityDemand (k+1)*α) ≤
        diff2 y k * (tri parityDemand (k+1)*mass L) := by
    rw [alternating_cap]
    exact mul_le_mul_of_nonneg_left
      (lift_cut (dense_good (Nat.succ_le_succ (mem_Icc.mp hk).2)) hL) (hd k hk)
  have h := sum_le_sum step
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul] at h
  rw [htri g,hy.2.2] at h
  change sInf (Base H g) + c*α ≤ c*mass L at h
  have hx : α ≤ mass L := by
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_left h'.le hn]
  linarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx)]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.General
end
