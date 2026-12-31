module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Marginals

/-! Flux comparisons for a boundary on which the first user sees better service
while the second queue is empty. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

open Filter Topology Finset
namespace ArrivalLaw
variable (A : ArrivalLaw)

lemma single_before (c : ℝ) (i n : ℕ) (hi : n+1 < i) :
    ∑ j ∈ range (n+1), A.single c i j = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have := mem_range.mp hj
  simp [single,arrivalTransition,show ¬ i ≤ j by omega,show ¬ i-1 ≤ j by omega]

lemma single_order {c d : ℝ} (h : c ≤ d) (i n : ℕ) :
    ∑ j ∈ range (n+1), A.single c i j ≤ ∑ j ∈ range (n+1), A.single d i j := by
  rcases lt_trichotomy i (n+1) with hi|hi|hi
  · cases i with
    | zero => rw [single_zero,single_zero]
    | succ i =>
      have hi' : i < n := by omega
      rw [A.single_busy c hi',A.single_busy d hi']
      unfold up
      linarith [mul_le_mul_of_nonneg_right h (A.pmf_nonneg (n-(i+1)+1))]
  · subst i
    rw [single_down,single_down]
    exact mul_le_mul_of_nonneg_right h (A.pmf_nonneg _)
  · rw [A.single_before c i n hi,A.single_before d i n hi]

def move (c : ℝ) (p : ℕ → ℝ) (j : ℕ) := ∑' i, p i * A.single c i j

lemma move_sum (c : ℝ) (p : ℕ → ℝ) (j : ℕ) :
    HasSum (fun i => p i * A.single c i j) (A.move c p j) := by
  apply Summable.hasSum
  apply summable_of_ne_finset_zero (s := range (j+2))
  intro i hi
  simp only [mem_range] at hi
  simp [single,arrivalTransition,show ¬ i ≤ j by omega,show ¬ i-1 ≤ j by omega]

lemma move_total {c v : ℝ} {p : ℕ → ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (ht : HasSum p v) : HasSum (A.move c p) v := by
  refine sum_swap (f := fun i j => p i * A.single c i j)
    (fun i j => mul_nonneg (hp i) (A.single_nonneg hc hc' i j)) ht ?_ (A.move_sum c p)
  intro i
  simpa only [mul_one] using (A.single_sum c i).mul_left (p i)

lemma flux (c : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), A.move c p j =
      (∑ i ∈ range (n+1), p i) + A.down c * p (n+1) -
       (p 0 * A.above n + ∑ k ∈ range n, A.up c k * p (n-k)) := by
  have he : ∑ j ∈ range (n+1), A.move c p j =
      ∑ i ∈ range (n+2), p i * ∑ j ∈ range (n+1), A.single c i j := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [move,tsum_eq_sum (s := range (n+2))]
    intro i hi
    simp only [mem_range] at hj hi
    simp [single,arrivalTransition,show ¬ i ≤ j by omega,show ¬ i-1 ≤ j by omega]
  have hbusy : ∑ i ∈ range n, p (i+1) * ∑ j ∈ range (n+1), A.single c (i+1) j =
      (∑ i ∈ range n, p (i+1)) - ∑ k ∈ range n, A.up c k * p (n-k) := by
    rw [← sum_range_reflect (fun k => A.up c k * p (n-k)),← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    rw [A.single_busy c hh, show n-1-i = n-(i+1) by omega,show n-(n-(i+1)) = i+1 by omega]
    ring
  rw [he,sum_range_succ' p,sum_range_succ _ (n+1),sum_range_succ',hbusy,
    A.single_zero,A.single_down]
  ring


def active (w : ℕ → ℝ) (i : ℕ) := if i = 0 then 0 else w i

lemma active_sum {w : ℕ → ℝ} {v : ℝ} (h : HasSum w v) :
    HasSum (active w) (v - w 0) := by
  convert h.sub (hasSum_ite_eq (0 : ℕ) (w 0)) using 1
  funext i
  by_cases hi : i = 0 <;> simp [active,hi]

lemma restricted_lower {w : ℕ → ℝ} {c v : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (ht : HasSum w v)
    (h : ∀ i, A.move c (active w) i ≤ w i) : A.LowerFlow c w := by
  have hn : ∀ i, 0 ≤ active w i := by intro i; unfold active; split <;> simp [hw]
  have hs := ht.sub (A.move_total hc hc' hn (active_sum ht))
  intro n
  have he := hs.summable.sum_le_tsum (range (n+1)) (fun i _ => sub_nonneg.mpr (h i))
  rw [hs.tsum_eq,sum_sub_distrib,flux,sum_range_succ' w,sum_range_succ' (active w)] at he
  have hac : ∑ k ∈ range n, A.up c k * active w (n-k) =
      ∑ k ∈ range n, A.up c k * w (n-k) := by
    refine sum_congr rfl fun k hk => ?_
    simp [active,(Nat.sub_pos_of_lt (mem_range.mp hk)).ne']
  rw [hac] at he
  simp only [active,ite_true,Nat.succ_ne_zero,ite_false] at he
  linarith

lemma zero_bound {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (i : ℕ) :
    A.single c i 0 ≤ A.pmf 0 := by
  have ht (j : ℕ) : arrivalTransition A j 0 ≤ A.pmf 0 := by
    by_cases h : j = 0
    · simp [h,arrivalTransition]
    · simp [arrivalTransition,h,A.pmf_nonneg]
  unfold single
  linarith [mul_le_mul_of_nonneg_left (ht i) (sub_nonneg.mpr hc'),
    mul_le_mul_of_nonneg_left (ht (i-1)) hc]

end ArrivalLaw

namespace StationaryQueues

open ArrivalLaw
variable {A B : ArrivalLaw} {C : TwoUserMprChannel} {p q : ℝ}
  (L : StationaryQueues A B C p q)

def rivalBusy (i : ℕ) := L.left i - L.mass (i,0)

lemma busy_sum : HasSum L.rivalBusy (1-L.right 0) :=
  L.left_total.sub (L.right_sum 0)

lemma busy_bound (i : ℕ) : 0 ≤ L.rivalBusy i ∧ L.rivalBusy i ≤ L.left i := by
  have h := (L.left_sum i).summable.le_tsum 0 (fun j _ => L.nonneg (i,j))
  rw [(L.left_sum _).tsum_eq] at h
  exact ⟨sub_nonneg.mpr h,sub_le_self _ (L.nonneg _)⟩

lemma busy_fiber (i : ℕ) :
    HasSum (fun j => if j = 0 then 0 else L.mass (i,j)) (L.rivalBusy i) :=
  active_sum (L.left_sum i)

variable (h₁ : 0 < C.mu1 p q) (h₂ : C.mu2 p q = 0) (h₃ : C.mu12 p q = 0)

include L h₁ in
lemma left_service (i : ℕ) : 0 < C.mu1 p q ∧ C.mu1 p q ≤ serviceLeft C p q i ∧
    serviceLeft C p q i ≤ 1 := by
  have h := C.mu1_le_nu1 L.hp1.1.le L.hp2.1.le
  have hh := nu1_le L.hp1 C
  unfold serviceLeft
  split <;> exact ⟨h₁,by linarith,by linarith⟩

include L in
lemma right_service (i : ℕ) : 0 ≤ serviceRight C q i ∧ serviceRight C q i ≤ 1 := by
  have h : 0 ≤ C.nu2 q := mul_nonneg L.hp2.1.le (C.q2_12_nonneg.trans C.q2_mono)
  have hh := nu2_le L.hp2 C
  unfold serviceRight
  split <;> constructor <;> linarith

include h₁ h₂ h₃ in
lemma upper_flux : A.UpperFlow (C.mu1 p q) L.left := by
  intro n
  have hc := (L.left_service h₁ 0).2.1.trans (L.left_service h₁ 0).2.2
  have hh (i : ℕ) : HasSum (fun u => L.mass u * A.single (C.mu1 p q) u.1 i)
      (A.move (C.mu1 p q) L.left i) := by
    apply sum_back (g := fun j => L.left j * A.single (C.mu1 p q) j i) _
      (A.move_sum (C.mu1 p q) L.left i) (fun j => (L.left_sum j).mul_right _)
    exact fun u => mul_nonneg (L.nonneg u) (A.single_nonneg h₁.le hc u.1 i)
  have hs (m : ℕ) :
      HasSum (fun u => L.mass u * ∑ i ∈ range m, A.single (C.mu1 p q) u.1 i)
        (∑ i ∈ range m, A.move (C.mu1 p q) L.left i) ∧
      HasSum (fun u => L.mass u * ∑ i ∈ range m, A.single (serviceLeft C p q u.2) u.1 i)
        (∑ i ∈ range m, L.left i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [sum_range_succ,mul_add]
      exact ⟨ih.1.add (hh m),ih.2.add (L.left_transition h₂ h₃ h₁ m)⟩
  have he := hasSum_le (fun u => mul_le_mul_of_nonneg_left
    (A.single_order (L.left_service h₁ u.2).2.1 u.1 n) (L.nonneg u))
    (hs (n+1)).1 (hs (n+1)).2
  rw [flux] at he
  linarith

include h₁ h₂ h₃ in
lemma restricted_move (i : ℕ) :
    A.move (C.mu1 p q) (active L.rivalBusy) i ≤ L.rivalBusy i := by
  have hc := (L.left_service h₁ 0).2.1.trans (L.left_service h₁ 0).2.2
  let f := fun u : ℕ × ℕ => if u.1 = 0 ∨ u.2 = 0 then 0 else L.mass u * A.single (C.mu1 p q) u.1 i
  have hf : HasSum f (A.move (C.mu1 p q) (active L.rivalBusy) i) := by
    refine sum_back (g := fun j => active L.rivalBusy j * A.single (C.mu1 p q) j i)
      ?_ (A.move_sum _ _ _) ?_
    · intro u
      unfold f
      split
      · exact le_rfl
      · exact mul_nonneg (L.nonneg u) (A.single_nonneg h₁.le hc _ _)
    intro j
    by_cases h : j = 0
    · simp [f,h,active]
    simpa only [f,h, false_or,active,ite_false,ite_mul,zero_mul] using
      (L.busy_fiber j).mul_right (A.single (C.mu1 p q) j i)
  refine hasSum_le ?_ hf ((L.left_transition h₂ h₃ h₁ i).sub (L.invariant (i,0)))
  intro u
  rw [priority_kernel h₂ h₃,← mul_assoc]
  have hs := L.left_service h₁ u.2
  have ha := mul_nonneg (L.nonneg u)
    (A.single_nonneg (h₁.le.trans hs.2.1) hs.2.2 u.1 i)
  unfold f
  split
  · have hh := B.zero_bound (L.right_service u.1).1 (L.right_service u.1).2 u.2
    have hB := B.above_nonneg 0
    rw [B.above_zero] at hB
    exact sub_nonneg.mpr (mul_le_of_le_one_right ha (hh.trans (by linarith)))
  · next hn =>
      simp only [not_or] at hn
      simp [serviceLeft,serviceRight,hn.1,hn.2,single,arrivalTransition]

include h₁ h₂ h₃ in
lemma lower_flux : A.LowerFlow (C.mu1 p q) L.rivalBusy :=
  A.restricted_lower h₁.le ((L.left_service h₁ 0).2.1.trans (L.left_service h₁ 0).2.2)
    (fun i => (L.busy_bound i).1) L.busy_sum (L.restricted_move h₁ h₂ h₃)

include h₁ h₂ h₃ in
lemma initial_mass (hl : A.mean < C.mu1 p q) (hc : C.mu1 p q < 1) : 0 < L.left 1 := by
  have hle : L.left 0 ≤ A.pmf 0 := by
    have ht := L.total.mul_right (A.pmf 0)
    rw [one_mul] at ht
    refine hasSum_le ?_ (L.left_transition h₂ h₃ h₁ 0) ht
    intro u
    exact mul_le_mul_of_nonneg_left
      (A.zero_bound (h₁.le.trans (L.left_service h₁ u.2).2.1)
        (L.left_service h₁ u.2).2.2 u.1) (L.nonneg u)
  have hp : 0 < A.pmf 0 := pos_of_mul_pos_right (A.down_pos hl hc.le) h₁.le
  by_contra! h
  have hzero : ∀ n, L.left (n+1) = 0 := by
    intro n
    induction n with
    | zero => exact le_antisymm h (L.left_nonneg _)
    | succ n ih =>
      have hd (u : ℕ × ℕ) : 0 ≤ L.mass u * A.single (serviceLeft C p q u.2) u.1 (n+1) :=
        mul_nonneg (L.nonneg u) (A.single_nonneg (h₁.le.trans (L.left_service h₁ u.2).2.1)
          (L.left_service h₁ u.2).2.2 _ _)
      have hs := L.left_transition h₂ h₃ h₁ (n+1)
      have he (j : ℕ) : L.mass (n+2,j) = 0 := by
        have hl := hs.summable.le_tsum (n+2,j) (fun u _ => hd u)
        rw [hs.tsum_eq,ih] at hl
        have hx : 0 < A.single (serviceLeft C p q j) (n+2) (n+1) := by
          simpa [single,arrivalTransition] using mul_pos
            (h₁.trans_le (L.left_service h₁ j).2.1) hp
        exact le_antisymm (nonpos_of_mul_nonpos_left hl hx) (L.nonneg _)
      simp [left,he]
  have ht := L.left_total
  rw [← hasSum_nat_add_iff' 1] at ht
  have hh := ht.tsum_eq
  simp [hzero] at hh
  have hu := A.above_pos
  rw [A.above_zero] at hu
  linarith

include h₁ h₂ h₃ in
lemma busy_positive (hl : A.mean < C.mu1 p q) (hc : C.mu1 p q < 1) :
    ∀ i, 0 < L.rivalBusy i := by
  have hleft := L.initial_mass h₁ h₂ h₃ hl hc
  have hb : 0 < L.rivalBusy 1 := by
    have hlt := L.left_transition h₂ h₃ h₁ 1
    have he : L.mass (1,0) ≤ L.left 1 * B.pmf 0 := by
      refine hasSum_le ?_ (L.invariant (1,0)) (hlt.mul_right _)
      intro u
      rw [priority_kernel h₂ h₃,← mul_assoc]
      have hs := L.left_service h₁ u.2
      exact mul_le_mul_of_nonneg_left
        (B.zero_bound (L.right_service u.1).1 (L.right_service u.1).2 u.2)
        (mul_nonneg (L.nonneg u) (A.single_nonneg (h₁.le.trans hs.2.1) hs.2.2 _ _))
    have hp := B.above_pos
    rw [B.above_zero] at hp
    unfold rivalBusy
    linarith [mul_pos hleft hp]
  have hd := A.down_pos hl hc.le
  have h0 : 0 < L.rivalBusy 0 := by
    have he := A.move_sum (C.mu1 p q) (active L.rivalBusy) 0
    have hn (j : ℕ) : 0 ≤ active L.rivalBusy j * A.single (C.mu1 p q) j 0 := by
      apply mul_nonneg _ (A.single_nonneg h₁.le hc.le _ _)
      unfold active
      split
      · exact le_rfl
      · exact (L.busy_bound j).1
    have hg := he.summable.le_tsum 1 (fun j _ => hn j)
    rw [he.tsum_eq] at hg
    apply lt_of_lt_of_le _ (hg.trans (L.restricted_move h₁ h₂ h₃ 0))
    simpa [active,single,arrivalTransition,down] using mul_pos hb hd
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    cases i with
    | zero => exact hb
    | succ i =>
      apply pos_of_mul_pos_right _ hd.le
      apply lt_of_lt_of_le _ (L.lower_flux h₁ h₂ h₃ (i+1))
      apply Finset.sum_pos' (fun k _ => mul_nonneg (A.up_nonneg h₁ hc.le k) (L.busy_bound _).1)
      refine ⟨0,mem_range.mpr (by omega),?_⟩
      exact mul_pos ((mul_pos (sub_pos.mpr hc) A.above_pos).trans_le (A.up_le h₁ 0)) ih

include h₂ h₃ in
theorem degenerate_left (hl : A.mean < C.mu1 p q) (hc : C.mu1 p q < 1) (hs : A.IsSteep) :
    ∃ x : ℝ, 1 < x ∧ ↑x < A.radius ∧ phi12 A B C p q x 1 = 1 ∧
      Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*Real.log (L.tail1 n))) atTop (𝓝 (Real.log x)) := by
  have hp := A.mean_pos.trans hl
  obtain ⟨x,hx,hR,he,_⟩ := A.service_root hs hl hc
  refine ⟨x,hx,hR,by rwa [phi12_at_y_one],?_⟩
  simp only [L.tail1_eq]
  exact sandwich_rate (L.upper_flux hp h₂ h₃) (L.lower_flux hp h₂ h₃)
    (L.busy_positive hp h₂ h₃ hl hc) (fun i => (L.busy_bound i).2)
    hl hc.le (Or.inl hc) L.left_total hx hR he

include h₂ h₃ in
theorem degenerate_left_nontrivial (hl : A.mean < C.mu1 p q)
    (hn : C.mu1 p q < 1 ∨ A.batch) (hs : A.IsSteep) :
    ∃ x : ℝ, 1 < x ∧ ↑x < A.radius ∧ phi12 A B C p q x 1 = 1 ∧
      Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*Real.log (L.tail1 n))) atTop (𝓝 (Real.log x)) := by
  have h := C.mu1_le_nu1 L.hp1.1.le L.hp2.1.le
  have hv := nu1_le L.hp1 C
  rcases (h.trans hv).lt_or_eq with hc|hc
  · exact L.degenerate_left h₂ h₃ hl hc hs
  have hν : C.nu1 p = C.mu1 p q := le_antisymm (by linarith) h
  have hf := single_flow (L.left_single h₂ h₃ (A.mean_pos.trans hl) hν)
  rw [hc] at hf hl hn
  obtain ⟨x,hx,hR,he⟩ := A.service_root_one hs hl (hn.resolve_left (lt_irrefl _))
  refine ⟨x,hx,hR,by rwa [phi12_at_y_one,hc],?_⟩
  simp only [L.tail1_eq]
  exact hf.general_rate hl le_rfl hn L.left_nonneg L.left_total hx hR he

end StationaryQueues
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
