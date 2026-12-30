import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Mixtures

/-!
# Separability from weighted clique duals (Theorem 9a)

Translate each finite subset of integers to nonnegative offsets before
ordering it. All coefficients and constraints depend only on differences.
-/
noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.General
open Finset Shift
open scoped Classical

structure Clique where
  n : ℕ
  off : ℕ → ℕ
  w : ℕ → ℕ
  cut : ℕ
def Clique.W (b : Clique) := ∑ i ∈ range b.n, b.w i
def Clique.cap (b : Clique) := b.W/2*(b.W-b.W/2)
def Clique.Good (b : Clique) (H : ℕ) :=
  (∀ i j, i < j → j < b.n → b.off i < b.off j ∧ b.off j - b.off i ≤ H) ∧
  (∀ i < b.n, 0 < b.w i) ∧ b.cut ≤ b.n ∧ (∑ i ∈ range b.cut, b.w i) = b.W/2
def Clique.side (b : Clique) (i : ℕ) := decide (i < b.cut)
def Clique.total (b : Clique) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range b.n, ∑ i ∈ range j, b.w i * (b.w j:ℝ) * f i j
def Clique.objective (b : Clique) (g : ℕ → ℝ) :=
  b.total (fun i j => g (b.off j - b.off i))
def Clique.energy (b : Clique) (s : Cycle) :=
  b.total (fun i j => s.dist (b.off j-b.off i) (b.side i) (b.side j))
def SplitCone (H : ℕ) (y : ℕ → ℝ) :=
  ∃ n : ℕ, ∃ b : Fin n → Clique, ∃ c : Fin n → ℝ, (∀ r, (b r).Good H) ∧
    (∀ r, 0 < c r) ∧ (∑ r, c r * ((b r).cap:ℝ)) = 1 ∧
    ∀ j ∈ Icc 1 H, y j = ∑ r, c r * (b r).objective (fun d => if d=j then 1 else 0)

variable {H : ℕ} {g y : ℕ → ℝ} {α : ℝ} {L : Mix} {b : Clique}

theorem total_add (b : Clique) (f h : ℕ → ℕ → ℝ) :
    b.total (fun i j => f i j + h i j) = b.total f + b.total h := by
  simp only [Clique.total,mul_add,sum_add_distrib]

theorem total_mul (b : Clique) (x : ℝ) (f : ℕ → ℕ → ℝ) :
    b.total (fun i j => f i j*x) = b.total f*x := by
  simp only [Clique.total,sum_mul,mul_assoc]

theorem total_sum {ι : Type} (b : Clique) (S : Finset ι) (f : ι → ℕ → ℕ → ℝ) :
    b.total (fun i j => ∑ k ∈ S, f k i j) = ∑ k ∈ S, b.total (f k) := by
  induction S using Finset.induction_on with
  | empty => simp [Clique.total]
  | @insert k S hk ih =>
    simp only [sum_insert hk,total_add,ih]

theorem total_mono (b : Clique) {f h : ℕ → ℕ → ℝ}
    (he : ∀ i j, i < j → j < b.n → f i j ≤ h i j) : b.total f ≤ b.total h := by
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_left (he i j (mem_range.mp hi) (mem_range.mp hj)) (by positivity)

theorem total_eq (b : Clique) {f h : ℕ → ℕ → ℝ}
    (he : ∀ i j, i < j → j < b.n → f i j = h i j) : b.total f = b.total h :=
  le_antisymm (total_mono b fun i j hi hj => (he i j hi hj).le)
    (total_mono b fun i j hi hj => (he i j hi hj).ge)

theorem total_cut (b : Clique) (f : ℕ → Bool) :
    b.total (fun i j => delta (f i) (f j)) =
      ((groupWt b.n b.w f true * groupWt b.n b.w f false : ℕ):ℝ) := by
  rw [← cut_eq]
  unfold pairs Clique.total
  simp only [Nat.cast_sum,Nat.cast_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  by_cases h : f i = f j <;> simp [delta,mismatch,h]

theorem group_sum (b : Clique) (f : ℕ → Bool) :
    groupWt b.n b.w f true + groupWt b.n b.w f false = b.W := by
  unfold groupWt Clique.W
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases f i <;> simp

theorem binary_cut (b : Clique) (f : ℕ → Bool) :
    b.total (fun i j => delta (f i) (f j)) ≤ b.cap := by
  rw [total_cut,Nat.cast_le]
  have he := group_sum b f
  unfold Clique.cap
  generalize groupWt b.n b.w f true = x, groupWt b.n b.w f false = z, b.W = n at *
  have hx : x ≤ n/2 ∨ z ≤ n/2 := by omega
  have ho : n/2 ≤ n-n/2 := by omega
  rcases hx with h|h
  · have : n-n/2 ≤ z := by omega
    nlinarith [show n-n/2+n/2 = n by omega]
  · have : n-n/2 ≤ x := by omega
    nlinarith [show n-n/2+n/2 = n by omega]

theorem side_cut (hb : b.Good H) :
    b.total (fun i j => delta (b.side i) (b.side j)) = b.cap := by
  have h1 : groupWt b.n b.w b.side true = b.W/2 := by
    have he : (range b.n).filter (fun i => b.side i = true) = range b.cut := by
      ext i
      simp [Clique.side]
      have := hb.2.2.1
      omega
    unfold groupWt
    rw [← sum_filter,he,hb.2.2.2]
  have h2 := group_sum b b.side
  have h3 : groupWt b.n b.w b.side false = b.W - b.W/2 := by omega
  rw [total_cut,h1,h3,Clique.cap]

theorem cycle_cut (hb : b.Good H) (s : Cycle) : b.energy s ≤ b.cap := by
  let f (t i : ℕ) := s.read (t+b.off i) (b.side i)
  have h := sum_le_sum (s := range s.n) (fun t _ => binary_cut b (f t))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  have he : b.energy s * s.n =
      b.total (fun i j => ∑ t ∈ range s.n, delta (f t i) (f t j)) := by
    unfold Clique.energy
    rw [← total_mul]
    refine total_eq b fun i j hi hj => ?_
    have hx := (hb.1 i j hi hj).1
    have hh := s.reindex (b.off i) (b.off j-b.off i) (b.side i) (b.side j)
    rw [Nat.add_sub_of_le hx.le] at hh
    exact hh.symm
  rw [total_sum] at he
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr s.hn : (0:ℝ) < s.n)
  rw [he,mul_comm (b.cap:ℝ)]
  exact h

def Clique.pay (b : Clique) (L : Mix) :=
  b.total (fun i j => score L (b.off j-b.off i) (b.side i) (b.side j))

theorem mixture_cut (hb : b.Good H) (L : Mix) : b.pay L ≤ b.cap * mass L := by
  induction L with
  | nil => simp [Clique.pay,Clique.total,score,mass]
  | cons p L ih =>
    have he : b.pay (p::L) = b.energy p.s * p.w + b.pay L := by
      unfold Clique.pay Clique.energy
      rw [← total_mul,← total_add]
      refine total_eq b fun i j _ _ => ?_
      simp [score,mul_comm]
    rw [he]
    change _ ≤ (b.cap:ℝ) * (p.w + mass L)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (cycle_cut hb p.s) p.hw) ih

theorem lift_cut (hb : b.Good H) (hL : Feasible H g α L) :
    b.objective g + (b.cap:ℝ)*α ≤ (b.cap:ℝ)*mass L := by
  refine le_trans ?_ (mixture_cut hb L)
  rw [← side_cut hb, Clique.objective,← total_mul,← total_add]
  refine total_mono b fun i j hi hj => ?_
  obtain ⟨hl,hu⟩ := hb.1 i j hi hj
  have hx := hL (b.off j-b.off i) (mem_Icc.mpr ⟨by omega,hu⟩)
  by_cases h1 : i < b.cut <;> by_cases h2 : j < b.cut
  · simpa [Clique.side,h1,h2,delta] using hx.2.1
  · simpa [Clique.side,h1,h2,delta] using hx.2.2.1
  · omega
  · simpa [Clique.side,h1,h2,delta] using hx.1

theorem objective_lookup (hb : b.Good H) (g : ℕ → ℝ) :
    (∑ j ∈ Icc 1 H, b.objective (fun d => if d=j then 1 else 0)*g j) = b.objective g := by
  unfold Clique.objective
  simp_rw [← total_mul]
  rw [← total_sum]
  refine total_eq b fun i j hi hj => ?_
  obtain ⟨hl,hu⟩ := hb.1 i j hi hj
  have hx : b.off j-b.off i ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,hu⟩
  simp [hx]

theorem sep_criterion (hg : ∀ j ∈ Icc 1 H, 0 ≤ g j) (ha : 0 < α)
    (hy : Optimal H g y) (hs : SplitCone H y) :
    sInf (Coupled H g α) = sInf (Separated H g α) ∧
    sInf (Separated H g α) = α+sInf (Base H g) := by
  obtain ⟨n,b,c,hb,hc,he,hy'⟩ := hs
  apply conclude hg ha
  intro L hL
  have hh := sum_le_sum (s := univ) (fun r _ =>
    mul_le_mul_of_nonneg_left (lift_cut (hb r) hL) (hc r).le)
  have hx : (∑ r, c r*(b r).objective g) = sInf (Base H g) := by
    rw [← hy.2.2]
    calc
      _ = ∑ r, c r * ∑ j ∈ Icc 1 H, (b r).objective (fun d => if d=j then 1 else 0)*g j :=
        sum_congr rfl fun r _ => by rw [objective_lookup (hb r)]
      _ = _ := by
        simp only [Finset.mul_sum,← mul_assoc]
        rw [sum_comm]
        exact sum_congr rfl fun j hj => by rw [hy' j hj,sum_mul]
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,he,hx,one_mul] at hh
  rw [add_comm]
  exact hh

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.General
end
