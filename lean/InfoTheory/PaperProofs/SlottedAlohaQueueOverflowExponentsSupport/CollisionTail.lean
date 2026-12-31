import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CollisionGeometry
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.DegenerateRight

/-! Stationary collision tail upper bounds from infeasibility of the MGF
test. No assumption about a logarithmic limit enters the argument. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Real Set Filter Topology Taper Drift
variable {a b p q r s x y c d : ℝ} {S Ω : Type*}

def v (Q R : S → ℕ) (x y : ℝ) (u : S) := x^(Q u)*y^(R u)
def face (a b p q x y : ℝ) (i j : ℕ) :=
  if i = 0 then if j = 0 then J a b 0 0 x y else J a b 0 q x y
  else if j = 0 then J a b p 0 x y else J a b (p*(1-q)) (q*(1-p)) x y

structure Rows (P : Stationary S Ω) (Q R : S → ℕ) (a b p q : ℝ) : Prop where
  arrivals : a ∈ Ioo (0:ℝ) 1 ∧ b ∈ Ioo (0:ℝ) 1
  control : p ∈ Ioc (0:ℝ) 1 ∧ q ∈ Ioc (0:ℝ) 1
  steps : ∀ u i, Q (P.next u i) ≤ Q u + 1 ∧ R (P.next u i) ≤ R u + 1 ∧
    R u ≤ R (P.next u i) + 1
  row_mgf : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ∀ u,
    P.mean (v Q R x y) u = v Q R x y u * face a b p q x y (Q u) (R u)
  support : ∀ n, ∃ u, 0 < P.mass u ∧ n ≤ Q u

lemma taper (hd : 0 < d) (c : ℝ) {n m : ℕ} (hu : m ≤ n+1) (hl : n ≤ m+1) :
    let r := ratio 0 c d n
    H 0 c d n * r^m * (1-d) ≤ H 0 c d m * r^n := by
  intro r
  have hr : 1 ≤ r := one _ _ _ _
  have hr₀ := zero_lt_one.trans_le hr
  rcases lt_trichotomy n m with h|h|h
  · rw [show m=n+1 by omega,step,pow_succ]
    exact (mul_le_of_le_one_right (mul_nonneg (pos _ _ _ _).le
      (mul_nonneg (pow_pos hr₀ _).le hr₀.le)) (sub_le_self _ hd.le)).trans_eq
      (by unfold r;ring)
  · subst m
    exact mul_le_of_le_one_right (mul_nonneg (pos _ _ _ _).le (pow_pos hr₀ _).le)
      (sub_le_self _ hd.le)
  have en : n=m+1 := by omega
  subst n
  rw [step,pow_succ]
  have hg := gap hd 0 c m
  norm_num at hg
  have hh : ratio 0 c d m * (1-d) ≤ ratio 0 c d (m+1) := by
    nlinarith [mul_le_mul_of_nonneg_left (one 0 c d m) hd.le]
  convert mul_le_mul_of_nonneg_left hh (mul_nonneg (pos 0 c d m).le (pow_pos hr₀ m).le) using 1
  · ring
  · unfold r;ring

lemma uniform_gap (hx : 1 < x) (hc : 1 ≤ c)
    (hf : 1 < J a b p 0 x c) (hi : ∀ y ∈ Icc 1 c, 1 < J a b r s x y) :
    ∃ d ∈ Ioo (0:ℝ) 1, 1 < J a b p 0 x c*(1-d) ∧
      ∀ y ∈ Icc 1 c, 1 < J a b r s x y*(1-d) := by
  have h : ∀ᶠ d : ℝ in 𝓝 0, 1 < J a b p 0 x c*(1-d) :=
    (show ContinuousAt (fun d : ℝ => J a b p 0 x c*(1-d)) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using hf))
  have hct : ContinuousOn (J a b r s x) (Icc 1 c) := by
    intro y hy
    exact ((J_cont a b r s (zero_lt_one.trans hx) (zero_lt_one.trans_le hy.1)).comp
      (f:=fun u => (x,u)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hc) hct
  have h' : ∀ᶠ d : ℝ in 𝓝 0, 1 < J a b r s x z*(1-d) :=
    (show ContinuousAt (fun d : ℝ => J a b r s x z*(1-d)) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using hi z hz))
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd',hm,hz'⟩ := (hpos.and
    (((gt_mem_nhds zero_lt_one).and (h.and h')).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,⟨hd,hd'⟩,hm,fun y hy => hz'.trans_le (mul_le_mul_of_nonneg_right
    (hmin hy) (sub_nonneg.mpr hd'.le))⟩

namespace Rows
variable {P : Stationary S Ω} {Q R : S → ℕ} (L : Rows P Q R a b p q) [Fintype Ω]
include L
lemma tail_pos (n : ℕ) : 0 < P.tail Q n := by
  obtain ⟨u,hu,hn⟩ := L.support n
  have h : ∀ s : S, 0 ≤ if n ≤ Q s then P.mass s else 0 :=
    fun s => by split <;> simp [P.nonneg]
  have h₁ := (P.tail_sum n Q).summable.le_tsum u (fun i _ => h i)
  rw [(P.tail_sum n Q).tsum_eq,ite_eq_left hn] at h₁
  exact hu.trans_le h₁

lemma taper_mean (hx : 1 < x) (hc : 1 ≤ c) (hd : 0 < d) (hd' : d < 1) (u : S)
    (hh : 1 < face a b p q x (ratio 0 c d (R u)) (Q u) (R u) * (1-d)) :
    x^(Q u)*H 0 c d (R u) <
      ∑ i, P.prob u i * (x^(Q (P.next u i))*H 0 c d (R (P.next u i))) := by
  let r := ratio 0 c d (R u)
  let h := H 0 c d (R u)
  have hx₀ := zero_lt_one.trans hx
  have hr := zero_lt_one.trans_le (one 0 c d (R u))
  have h₀ := pos 0 c d (R u)
  have hm := L.row_mgf x r hx.le (one _ _ _ _) u
  unfold Stationary.mean at hm
  rw [tsum_fintype] at hm
  have hi : x^(Q u)*h*r^(R u) < (∑ i, P.prob u i * v Q R x r (P.next u i))*h*(1-d) := by
    rw [hm]
    convert lt_mul_of_one_lt_right (mul_pos (mul_pos (pow_pos hx₀ (Q u)) h₀)
      (pow_pos hr (R u))) hh using 1
    unfold v h r;ring
  apply lt_of_mul_lt_mul_right _ (pow_pos hr (R u)).le
  refine hi.trans_le ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs := L.steps u i
  convert mul_le_mul_of_nonneg_left (taper hd c hs.2.1 hs.2.2)
    (mul_nonneg (P.pos u i) (pow_pos hx₀ (Q (P.next u i))).le) using 1 <;> (try unfold v h r) <;> ring


theorem no_test (hx : 1 < x) (hn : ¬T a b p q x) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, k ≤ P.tail Q n*x^n := by
  obtain ⟨c,hc,hf,hi⟩ := separate L.arrivals.1.1 L.arrivals.2.1
    ⟨L.control.1.1.le,L.control.1.2⟩ ⟨L.control.2.1.le,L.control.2.2⟩ hx hn
  obtain ⟨d,hd,hf',hi'⟩ := uniform_gap hx hc hf hi
  obtain ⟨M,hM,hb⟩ := bounded hc hd.1 0
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt M hx
  obtain ⟨u,hu,hnu⟩ := L.support n
  let V := fun t => x^(Q t)*H 0 c d (R t)
  have hx₀ := zero_lt_one.trans hx
  have hv : M < V u := (hn'.trans_le (pow_le_pow_right₀ hx.le hnu)).trans_le
    (le_mul_of_one_le_right (pow_pos hx₀ _).le
      (Finset.one_le_prod₀ fun j _ => one _ _ _ _))
  refine P.reverse_bound (Q:=Q) (V:=V) hx hM.le (mul_pos hM hx₀) ?_ hu hv ?_
  · intro s hs
    simpa [V,hs] using hb (R s)
  intro t ht
  have hq : Q t ≠ 0 := by intro he;simp [V,he] at ht;exact ht.not_ge (hb _)
  refine ⟨Finset.univ,L.taper_mean hx hc hd.1 hd.2 t ?_,?_⟩
  · unfold face
    rw [ite_eq_right hq]
    split
    · rename_i he
      simpa only [he,start hc] using hf'
    exact hi' _ ⟨one _ _ _ _,bound hc hd.1 _ _⟩
  intro i _
  unfold V
  rw [mul_assoc,mul_comm x,← pow_succ]
  exact (mul_le_mul (pow_le_pow_right₀ hx.le (L.steps t i).1) (hb _)
    (pos _ _ _ _).le (pow_pos hx₀ _).le).trans_eq (mul_comm _ _)

end Rows
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end
