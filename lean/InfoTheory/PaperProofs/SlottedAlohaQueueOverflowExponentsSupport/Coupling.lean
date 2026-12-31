import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Coalition

/-! A coupling is needed only at states with all coalition members busy.
A common positive-probability arrival with no service controls all other rows. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Real Filter Topology Finset
variable {S R Ω : Type*} [Fintype R] {x c d r : ℝ} {K : ℕ}

namespace Stationary
variable (P : Stationary S Ω)

lemma reach {s : S} {o : Ω} (hs : 0 < P.mass s) (ho : 0 < P.prob s o) :
    0 < P.mass (P.next s o) := by
  classical
  let t := P.next s o
  let f := fun u => if u = t then (1:ℝ) else 0
  have hf (u) : f u ∈ Icc (0:ℝ) 1 := by unfold f; split <;> simp
  have hp (u : S) (i : Ω) := mul_nonneg (P.pos u i) (hf (P.next u i)).1
  have hr := (P.bounded_row hf s).le_tsum o (fun i _ => hp _ i)
  have he : f (P.next s o) = 1 := ite_eq_left rfl
  rw [he,mul_one] at hr
  have hi := P.invariant f 1 hf
  have hu := hi.summable.le_tsum s (fun u _ =>
    mul_nonneg (P.nonneg u) (tsum_nonneg (hp u)))
  rw [hi.tsum_eq] at hu
  simp [f,t] at hu hr
  exact (mul_pos hs (ho.trans_le hr)).trans_le hu

lemma high (Q : S → ℕ) (hu : ∀ s, ∃ o, 0 < P.prob s o ∧ Q s < Q (P.next s o)) (n : ℕ) :
    ∃ s, 0 < P.mass s ∧ n ≤ Q s := by
  induction n with
  | zero =>
    obtain ⟨s,hs⟩ := StationaryQueues.positive_site P.nonneg P.total
    exact ⟨s,hs,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨s,hs,hq⟩ := ih
    obtain ⟨o,ho,hle⟩ := hu s
    exact ⟨_,P.reach hs ho,by omega⟩

end Stationary

namespace Coalition
open Taper
variable (P : Stationary S Ω) (J : Jumps R Ω) (Q : S → ℕ) (X : S → R → ℕ)

structure Coupled : Prop where
  common : ∀ s o, P.prob s o = J.prob o
  cap : ∀ o, ∃ k, ∀ s, Q (P.next s o) ≤ Q s + k
  up : ∃ o, 0 < J.prob o ∧ ∀ s, Q s < Q (P.next s o) ∧ ∀ j, X s j < X (P.next s o) j
  interior : ∀ s, 0 < Q s → (∀ j, 0 < X s j) → ∀ o,
    (Q s:ℤ) + J.tag o ≤ Q (P.next s o) ∧ ∀ j, (X s j:ℤ)+J.diff o j ≤ X (P.next s o) j

def w (K : ℕ) (c d x : ℝ) (s : S) := x^(Q s)*rivalWeight K c d (X s)

lemma up_step (hx : 1 < x) (hc : 1 ≤ c) (hd : 0 < d) (K : ℕ) {s t : S}
    (hs : Q s < Q t) (h : ∀ j, X s j < X t j) {j : R} (hj : X s j = 0) :
    w Q X K c d x s * c ≤ w Q X K c d x t := by
  have hp := one_pos.trans hx
  unfold w
  rw [mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ hx.le hs.le) ?_
    (mul_nonneg (rival_pos _ _ _ _).le (zero_le_one.trans hc)) (pow_pos hp _).le
  classical
  have hh : (∏ i, if i = j then c else 1) = c := by simp
  conv_lhs => rhs; rw [← hh]
  unfold rivalWeight
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (pos _ _ _ _).le (by split <;> linarith)) ?_
  intro i _
  split
  · rename_i he;subst i
    refine le_trans ?_ (mono hd K c (h j))
    rw [step,hj]
    simp [ratio,max_eq_right hc]
  rw [mul_one]
  exact mono hd K c (h i).le

lemma busy_step (hx : 1 < x) (hd : 0 < d) (hr : 0 < r) (hr' : r < 1)
    (he : d*(K+1:ℝ) = 1-r)
    (h : Coupled P J Q X) (s : S) (hs : 0 < Q s) (hs' : ∀ j, 0 < X s j)
    (F : Finset Ω) (hu : ∀ o ∈ F, ∀ j, J.diff o j ≤ K)
    (hF : 1 < J.part F x (fun j => ratio K c d (X s j+K)) * r^(Fintype.card R)) :
    w Q X K c d x s < ∑ o ∈ F, P.prob s o*w Q X K c d x (P.next s o) := by
  have hp := one_pos.trans hx
  have hw : 0 < w Q X K c d x s := mul_pos (pow_pos hp _) (rival_pos _ _ _ _)
  refine (lt_mul_of_one_lt_right hw hF).trans_le ?_
  rw [Jumps.part,sum_mul,mul_sum]
  apply sum_le_sum
  intro o ho
  obtain ⟨ht,hx'⟩ := h.interior s hs hs' o
  have ht' : x^(Q s)*x^(J.tag o) ≤ x^(Q (P.next s o)) := by
    simpa only [zpow_add₀ hp.ne',zpow_natCast] using zpow_le_zpow_right₀ hx.le ht
  have hz := product_step (c:=c) hd hr hr' he (J.skip o) (hu o ho) hx'
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul ht' hz
    (mul_nonneg (rival_pos _ _ _ _).le (mul_nonneg
      (prod_nonneg (fun i _ => (zpow_pos (one_pos.trans_le (one _ _ _ _)) _).le))
      (pow_pos hr _).le)) (pow_pos hp _).le) (J.nn o)
  rw [h.common]
  simp only [Jumps.val,max_eq_right (one K c d _),w]
  exact le_trans (by apply le_of_eq; ring) hv


theorem outside (h : Coupled P J Q X) (hx : 1 < x) (hout : x ∉ J.domain)
    (Z : S → ℕ) (hz : ∀ s, Q s ≤ Z s) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, b ≤ P.tail Z n*x^n := by
  classical
  obtain ⟨a,ha,hup⟩ := h.up
  let c := 1+(J.prob a)⁻¹
  have hc : 1 ≤ c := le_add_of_nonneg_right (inv_pos.mpr ha).le
  have hc' : 1 < J.prob a*c := by
    rw [show J.prob a*c = J.prob a + 1 by unfold c;field_simp]
    linarith
  obtain ⟨F,r,hr,hr',hF⟩ := J.uniform hx hc hout
  let K := F.sup (fun o => Finset.univ.sup (fun j => (J.diff o j).toNat))
  have hu (o : Ω) (ho : o ∈ F) (j : R) : J.diff o j ≤ K := by
    have : (J.diff o j).toNat ≤ K :=
      le_trans (Finset.le_sup (f:=fun j => (J.diff o j).toNat) (mem_univ j))
        (Finset.le_sup (f:=fun i => Finset.univ.sup (fun j => (J.diff i j).toNat)) ho)
    omega
  let d := (1-r)/((K:ℝ)+1)
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  have he : d*((K:ℝ)+1) = 1-r := div_mul_cancel₀ _ (by positivity)
  obtain ⟨M,hM,hM'⟩ := bounded hc hd K
  let C := M^(Fintype.card R)
  have hC : 0 < C := pow_pos hM _
  have hh (s : S) : rivalWeight K c d (X s) ≤ C := by
    simpa [C,rivalWeight] using prod_le_prod₀ (s:=Finset.univ)
      (fun j _ => (pos K c d (X s j)).le) (fun j _ => hM' (X s j))
  have hzero (s : S) (hs : Q s = 0) : w Q X K c d x s ≤ C := by
    simpa [w,hs] using hh s
  choose k hk using h.cap
  let L := (insert a F).sup k
  have hv (s : S) (o : Ω) (ho : o ∈ insert a F) :
      w Q X K c d x (P.next s o) ≤ x^L*C*x^(Z s) := by
    have hq : Q (P.next s o) ≤ L + Z s := by
      have : k o ≤ L := Finset.le_sup (f:=k) ho
      have := hk o s
      have := hz s
      omega
    rw [mul_right_comm,← pow_add]
    exact mul_le_mul (pow_le_pow_right₀ hx.le hq) (hh _) (rival_pos _ _ _ _).le
      (pow_pos (one_pos.trans hx) _).le
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hx
  obtain ⟨u,hm,hq⟩ := P.high Q (fun s => ⟨a,by rw [h.common];exact ha,(hup s).1⟩) n
  have h0 : C < w Q X K c d x u := by
    have ht : 1 ≤ rivalWeight K c d (X u) :=
      one_le_prod₀ (fun _ _ => one_le_prod₀ (fun _ _ => one _ _ _ _))
    exact (hn.trans_le (pow_le_pow_right₀ hx.le hq)).trans_le
      (le_mul_of_one_le_right (pow_pos (one_pos.trans hx) _).le ht)
  apply P.reverse_bound hx hC.le (mul_pos (pow_pos (one_pos.trans hx) L) hC)
    (fun s hs => hzero s (by have := hz s;omega)) hm h0
  intro s hs
  by_cases hb : ∀ j, 0 < X s j
  · have hqs : 0 < Q s := Nat.pos_of_ne_zero (fun heq => hs.not_ge (hzero s heq))
    refine ⟨F,busy_step P J Q X hx hd hr hr' he h s hqs hb F hu ?_,fun o ho =>
      hv _ _ (mem_insert_of_mem ho)⟩
    exact hF _ ⟨fun j => one _ _ _ _,fun j => bound hc hd _ _⟩
  push Not at hb
  obtain ⟨j,hj⟩ := hb
  refine ⟨{a},?_,fun o ho => hv _ _ (by simp [mem_singleton.mp ho])⟩
  rw [sum_singleton,h.common]
  have hw := up_step Q X hx hc hd K (hup s).1 (hup s).2 (Nat.eq_zero_of_le_zero hj)
  exact (lt_mul_of_one_lt_right (hC.trans hs) hc').trans_le
    (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hw ha.le)

end Coalition
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end
