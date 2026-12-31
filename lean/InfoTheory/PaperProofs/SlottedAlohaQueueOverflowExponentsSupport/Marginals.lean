module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.SingleQueue

/-! Coordinate projections of the two-user stationary equations. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

open Filter Topology

theorem sum_back {α β : Type} {f : α × β → ℝ} {g : α → ℝ} {v : ℝ}
    (hn : 0 ≤ f) (h : HasSum g v) (hf : ∀ i, HasSum (fun j => f (i,j)) (g i)) :
    HasSum f v := by
  have hs : Summable f := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun i => (hf i).summable,?_⟩
    simpa only [(hf _).tsum_eq] using h.summable
  rw [← (hs.hasSum.prod_fiberwise hf).unique h]
  exact hs.hasSum

theorem sum_swap {α β : Type} {f : α → β → ℝ} {g : α → ℝ} {k : β → ℝ} {v : ℝ}
    (hn : ∀ i j, 0 ≤ f i j) (h : HasSum g v) (hf : ∀ i, HasSum (f i) (g i))
    (hk : ∀ j, HasSum (fun i => f i j) (k j)) : HasSum k v := by
  have hs := sum_back (f := Function.uncurry f) (fun p => hn p.1 p.2) h hf
  exact ((Equiv.prodComm β α).hasSum_iff.mpr hs).prod_fiberwise hk

namespace StationaryQueues

variable {A B : ArrivalLaw} {C : TwoUserMprChannel} {p q : ℝ}
    (L : StationaryQueues A B C p q)

def left (i : ℕ) := ∑' j, L.mass (i,j)
def right (j : ℕ) := ∑' i, L.mass (i,j)
def tail2 (n : ℕ) := ∑' u, if n ≤ u.2 then L.mass u else 0

lemma left_sum (i : ℕ) : HasSum (fun j => L.mass (i,j)) (L.left i) :=
  (L.total.summable.prod_factor i).hasSum
lemma right_sum (j : ℕ) : HasSum (fun i => L.mass (i,j)) (L.right j) :=
  (L.total.summable.prod_symm.prod_factor j).hasSum
lemma left_nonneg (i : ℕ) : 0 ≤ L.left i := tsum_nonneg fun j => L.nonneg (i,j)
lemma right_nonneg (j : ℕ) : 0 ≤ L.right j := tsum_nonneg fun i => L.nonneg (i,j)
lemma left_total : HasSum L.left 1 := L.total.prod_fiberwise L.left_sum
lemma right_total : HasSum L.right 1 :=
  ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr L.total).prod_fiberwise L.right_sum

lemma tail1_eq (n : ℕ) : L.tail1 n = ArrivalLaw.rightTail L.left n := by
  unfold tail1
  rw [(L.hasSum_tail1 n).summable.tsum_prod]
  unfold ArrivalLaw.rightTail
  apply tsum_congr
  intro j
  by_cases h : n ≤ j <;> simp [h,left]

lemma tail2_eq (n : ℕ) : L.tail2 n = ArrivalLaw.rightTail L.right n := by
  let f := fun u : ℕ × ℕ => if n ≤ u.2 then L.mass u else 0
  have hs : Summable f :=
    Summable.of_nonneg_of_le (fun u => by unfold f; split <;> simp [L.nonneg])
      (fun u => by unfold f; split <;> simp [L.nonneg]) L.total.summable
  change ∑' u, f u = _
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq f]
  exact Eq.trans ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hs).tsum_prod (by
    unfold ArrivalLaw.rightTail
    apply tsum_congr
    intro j
    by_cases h : n ≤ j <;> simp [f,h,right])

lemma nu1_le (hp : p ∈ Set.Ioc (0:ℝ) 1) (C : TwoUserMprChannel) : C.nu1 p ≤ 1 :=
  (mul_le_of_le_one_right hp.1.le C.q1_1_le_one).trans hp.2
lemma nu2_le (hq : q ∈ Set.Ioc (0:ℝ) 1) (C : TwoUserMprChannel) : C.nu2 q ≤ 1 :=
  (mul_le_of_le_one_right hq.1.le C.q2_2_le_one).trans hq.2

variable (h₂ : C.mu2 p q = 0) (h₃ : C.mu12 p q = 0)

def serviceLeft (C : TwoUserMprChannel) (p q : ℝ) (j : ℕ) :=
  if j = 0 then C.nu1 p else C.mu1 p q
def serviceRight (C : TwoUserMprChannel) (q : ℝ) (i : ℕ) :=
  if i = 0 then C.nu2 q else 0

include h₂ h₃ in
lemma priority_kernel (A B : ArrivalLaw) (u v : ℕ × ℕ) :
    queueKernel A B C p q u v =
    A.single (serviceLeft C p q u.2) u.1 v.1 * B.single (serviceRight C q u.1) u.2 v.2 := by
  unfold queueKernel ArrivalLaw.single serviceLeft serviceRight
  by_cases hi : u.1 = 0 <;> by_cases hj : u.2 = 0 <;>
    simp [hi,hj,h₂,h₃] <;> ring

include h₂ h₃ in
lemma left_transition (h₁ : 0 < C.mu1 p q) (i : ℕ) :
    HasSum (fun u => L.mass u * A.single (serviceLeft C p q u.2) u.1 i) (L.left i) := by
  have hb := C.mu1_le_nu1 L.hp1.1.le L.hp2.1.le
  refine sum_swap (f := fun j u => L.mass u * queueKernel A B C p q u (i,j))
    ?_ (L.left_sum i) (fun j => L.invariant (i,j)) ?_
  · intro j u
    rw [priority_kernel h₂ h₃]
    apply mul_nonneg (L.nonneg u)
    apply mul_nonneg
    · apply A.single_nonneg <;> unfold serviceLeft <;> split <;>
        linarith [nu1_le L.hp1 C]
    · have hn := mul_nonneg L.hp2.1.le (C.q2_12_nonneg.trans C.q2_mono)
      change 0 ≤ C.nu2 q at hn
      apply B.single_nonneg <;> unfold serviceRight <;> split <;>
        linarith [nu2_le L.hp2 C]
  intro u
  simp only [priority_kernel h₂ h₃,← mul_assoc]
  simpa only [mul_one] using (B.single_sum (serviceRight C q u.1) u.2).mul_left
    (L.mass u * A.single (serviceLeft C p q u.2) u.1 i)

include h₂ h₃ in
theorem left_single (h₁ : 0 < C.mu1 p q) (h : C.nu1 p = C.mu1 p q) (i : ℕ) :
    HasSum (fun j => L.left j * A.single (C.mu1 p q) j i) (L.left i) := by
  apply (L.left_transition h₂ h₃ h₁ i).prod_fiberwise
  intro j
  simpa only [serviceLeft,h,ite_self] using (L.left_sum j).mul_right (A.single (C.mu1 p q) j i)

include h₂ h₃ in
theorem left_rate (h₁ : A.mean < C.mu1 p q) (h₁' : C.mu1 p q < 1)
    (h : C.nu1 p = C.mu1 p q) (hs : A.IsSteep) :
    ∃ x : ℝ, 1 < x ∧ ↑x < A.radius ∧ phi12 A B C p q x 1 = 1 ∧
      Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*Real.log (L.tail1 n))) atTop (𝓝 (Real.log x)) := by
  simpa only [phi12_at_y_one,L.tail1_eq] using ArrivalLaw.stationary_rate hs h₁ h₁'
    L.left_nonneg L.left_total (L.left_single h₂ h₃ (A.mean_pos.trans h₁) h)

end StationaryQueues
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
