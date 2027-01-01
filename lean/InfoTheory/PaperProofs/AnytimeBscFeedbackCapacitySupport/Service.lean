import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.Stack

/-! A single weighted change of measure, including expurgation. -/
namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Filter
noncomputable section
open Classical

variable {M : Type*} [Fintype M] [DecidableEq M] [Nontrivial M]

structure ChannelRound (M : Type*) [Fintype M] [DecidableEq M] where
  q : ℝ
  hq : 0 < q
  hq' : q < 1/2
  cut : Weights M → M → Bool
  threshold : M → ℝ
  t : ℝ
  ht : 0 < t
  moment : ∀ u w, ∃ B, PacketMomentLE q t hq hq' threshold cut u w B

namespace ChannelRound
variable (r : ChannelRound M)

def likelihood (w : Weights M) (y : Bool) (u : M) :=
  if y = r.cut w u then 1-r.q else r.q

lemma likelihood_pos (w : Weights M) (y : Bool) (u : M) :
    0 < r.likelihood w y u := by
  unfold likelihood; split_ifs <;> linarith [r.hq,r.hq']

def next (w : Weights M) (y : Bool) : Weights M :=
  ⟨fun u => w.val u * r.likelihood w y u, fun u => mul_pos (w.property _) (r.likelihood_pos w y u)⟩

lemma good (w : Weights M) (u : M) :
    r.next w (r.cut w u) = updateWeights r.cut u
      (div_pos r.hq (by linarith [r.hq'] : 0 < 1-r.q)) w := by
  have hp : 0 < 1-r.q := by linarith [r.hq']
  have h : 1 + r.q / (1-r.q) = (1-r.q)⁻¹ := by field_simp; ring
  apply Subtype.ext
  ext i
  by_cases he : r.cut w u = r.cut w i <;> simp only [next, likelihood, updateWeights, he,
    ne_eq, not_true_eq_false, ↓reduceIte, not_false_eq_true, h, div_inv_eq_mul] <;> field_simp

lemma bad (w : Weights M) (u : M) :
    r.next w (!r.cut w u) = updateWeights r.cut u
      (div_pos (by linarith [r.hq'] : 0 < 1-r.q) r.hq) w := by
  have hq := r.hq
  have h : 1 + (1-r.q) / r.q = r.q⁻¹ := by field_simp; ring
  apply Subtype.ext
  ext i
  simp only [next, likelihood, updateWeights, h, div_inv_eq_mul]
  cases r.cut w u <;> cases r.cut w i <;> simp <;> field_simp

def decoded (w : Weights M) (h : packetStop r.threshold w) : M :=
  Classical.choose h

/-- Finite truncation with lower boundary payoff c when the round remains open. -/
def paid (f : M → M → ℝ) (c : ℝ) : ℕ → M → Weights M → ℝ
  | 0, u, w => if h : packetStop r.threshold w then f u (r.decoded w h) else c
  | n+1, u, w => if h : packetStop r.threshold w then f u (r.decoded w h) else
      (2 : ℝ)^r.t * ∑ y : Bool, r.likelihood w y u * paid f c n u (r.next w y)

lemma bool_step (w : Weights M) (u : M) (g : Weights M → ℝ) :
    (∑ y : Bool, r.likelihood w y u * g (r.next w y)) =
      (1-r.q) * g (r.next w (r.cut w u)) + r.q * g (r.next w (!r.cut w u)) := by
  rw [Fintype.sum_bool]
  unfold likelihood
  cases r.cut w u <;> simp [add_comm]

def raw (u : M) :=
  truncMoment r.q r.t (packetStop r.threshold)
    (updateWeights r.cut u (div_pos r.hq (by linarith [r.hq'] : 0 < 1-r.q)))
    (updateWeights r.cut u (div_pos (by linarith [r.hq'] : 0 < 1-r.q) r.hq))

lemma raw_step (u : M) (n : ℕ) (w : Weights M) :
    r.raw u (n+1) w = if packetStop r.threshold w then 1 else
      (2 : ℝ)^r.t * ∑ y : Bool, r.likelihood w y u * r.raw u n (r.next w y) := by
  rw [r.bool_step w u (r.raw u n), r.good, r.bad]
  unfold raw; rw [truncMoment]

variable {f : M → M → ℝ} {c : ℝ}

lemma monotone_paid (hc : 0 < c) (hf : ∀ u v, c ≤ f u v) (u : M) (w : Weights M) :
    Monotone (fun n => r.paid f c n u w) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing w with
  | zero =>
    rw [paid, paid]
    split_ifs with h
    · exact le_rfl
    have hh (y : Bool) : c ≤ r.paid f c 0 u (r.next w y) := by
      rw [paid]; split_ifs <;> first | apply hf | exact le_rfl
    have hsum : c ≤ ∑ y : Bool, r.likelihood w y u * r.paid f c 0 u (r.next w y) := by
      rw [r.bool_step w u (fun s => r.paid f c 0 u s)]
      linarith [mul_le_mul_of_nonneg_left (hh (r.cut w u)) (by linarith [r.hq'] : 0 ≤ 1-r.q),
        mul_le_mul_of_nonneg_left (hh (!r.cut w u)) r.hq.le]
    exact hsum.trans (le_mul_of_one_le_left (hc.le.trans hsum)
      (Real.one_le_rpow (by norm_num) r.ht.le))
  | succ n ih =>
    rw [paid,paid]
    split_ifs
    · exact le_rfl
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ih _) (r.likelihood_pos _ _ _).le) (by positivity)

lemma paid_le_raw {L : ℝ} (hc : c ≤ L) (hf : ∀ u v, f u v ≤ L)
    (n : ℕ) (u : M) (w : Weights M) :
    r.paid f c n u w ≤ L * r.raw u n w := by
  induction n generalizing w with
  | zero =>
    rw [paid, raw, truncMoment, mul_one]
    split_ifs <;> first | apply hf | exact hc
  | succ n ih =>
    rw [paid, r.raw_step]
    split_ifs
    · rw [mul_one]; apply hf
    rw [mul_left_comm L]
    conv_rhs => arg 2; rw [Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (ih _) (r.likelihood_pos _ _ _).le

def value (f : M → M → ℝ) (c : ℝ) (u : M) (w : Weights M) :=
  ⨆ n, r.paid f c n u w

lemma paid_tendsto (hc : 0 < c) (hf : ∀ u v, c ≤ f u v) (u : M) (w : Weights M) :
    Tendsto (fun n => r.paid f c n u w) atTop (nhds (r.value f c u w)) := by
  obtain ⟨B,hB⟩ := r.moment u w
  obtain ⟨⟨i,j⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun x : M × M => f x.1 x.2) Finset.univ_nonempty
  have hu (i' j') : f i' j' ≤ f i j := hm (i',j') (Finset.mem_univ _)
  refine tendsto_atTop_ciSup (r.monotone_paid hc hf u w) ⟨f i j * B, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (r.paid_le_raw (hf i j) hu n u w).trans
    (mul_le_mul_of_nonneg_left (hB n) (hc.le.trans (hf i j)))

lemma value_ge (hc : 0 < c) (hf : ∀ u v, c ≤ f u v) (u : M) (w : Weights M) :
    c ≤ r.value f c u w := by
  refine ge_of_tendsto (r.paid_tendsto hc hf u w) (Eventually.of_forall fun n => ?_)
  refine le_trans ?_ (r.monotone_paid hc hf u w (Nat.zero_le n))
  change c ≤ r.paid f c 0 u w
  rw [paid]; split_ifs <;> first | apply hf | exact le_rfl

lemma value_stop (u : M) (w : Weights M) (h : packetStop r.threshold w) :
    r.value f c u w = f u (r.decoded w h) := by
  have he (n) : r.paid f c n u w = f u (r.decoded w h) := by
    cases n <;> simp [paid,h]
  unfold value
  simp_rw [he]
  exact ciSup_const

lemma value_active (hc : 0 < c) (hf : ∀ u v, c ≤ f u v)
    (u : M) (w : Weights M) (h : ¬packetStop r.threshold w) :
    (1-r.q)*r.value f c u (r.next w (r.cut w u)) +
    r.q*r.value f c u (r.next w (!r.cut w u)) =
      (2 : ℝ)^(-r.t)*r.value f c u w := by
  have ht := (r.paid_tendsto hc hf u w).comp (tendsto_add_atTop_nat 1)
  have hh := (((r.paid_tendsto hc hf u (r.next w (r.cut w u))).const_mul (1-r.q)).add
    ((r.paid_tendsto hc hf u (r.next w (!r.cut w u))).const_mul r.q)).const_mul ((2 : ℝ)^r.t)
  have he := tendsto_nhds_unique ht (hh.congr' (f₂ := fun n => r.paid f c (n+1) u w)
    (Eventually.of_forall fun n => by
      simp only [paid,dif_neg h,r.bool_step w u (fun s => r.paid f c n u s)]))
  rw [he, ← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]

/-- One weighted inequality covers the true POP and all data words.
The weights α on true messages may differ from the Bayesian weights. -/
lemma aggregate {α β : M → ℝ} (hc : 0 < c) (hf : ∀ u v, c ≤ f u v)
    (hβ : ∀ i, 0 ≤ β i) (hcβ : ∀ i, α i*c ≤ β i)
    (hterm : ∀ w : Weights M, ∀ h : packetStop r.threshold w,
      (∑ u, w.val u * α u * f u (r.decoded w h)) ≤ ∑ u, w.val u * β u)
    (π : Weights M) (B : M → ℝ)
    (hb : ∀ u, PacketMomentLE r.q r.t r.hq r.hq' r.threshold r.cut u π (B u)) :
    (∑ u, π.val u * α u * r.value f c u π) ≤ ∑ u, π.val u * β u * B u := by
  have hs (n : ℕ) (w : Weights M) :
      (∑ u, w.val u * α u * r.paid f c n u w) ≤ ∑ u, w.val u * β u * r.raw u n w := by
    induction n generalizing w with
    | zero =>
      simp only [paid,raw,truncMoment,mul_one]
      by_cases h : packetStop r.threshold w
      · simp only [dif_pos h]; exact hterm w h
      simp only [dif_neg h]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcβ i) (w.property _).le
    | succ n ih =>
      by_cases h : packetStop r.threshold w
      · simp only [paid,raw_step,dif_pos h,if_pos h,mul_one]
        exact hterm w h
      simp only [paid,raw_step,dif_neg h,if_neg h,Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := M))]
      refine Finset.sum_le_sum fun y _ => ?_
      have hi := mul_le_mul_of_nonneg_left (ih (r.next w y))
        (by positivity : 0 ≤ (2 : ℝ)^r.t)
      simp only [Finset.mul_sum,next] at hi ⊢
      convert hi using 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  refine le_of_tendsto (tendsto_finsetSum _ (fun u _ =>
    (r.paid_tendsto hc hf u π).const_mul (π.val u * α u))) (Eventually.of_forall fun n => ?_)
  exact (hs n π).trans (Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (hb u n) (mul_nonneg (π.property _).le (hβ u)))

end ChannelRound
variable {k n : ℕ} {A D c : ℝ}

abbrev Active (r : ChannelRound (Command n)) :=
  {w : Weights (Command n) // ¬packetStop r.threshold w}

def project (e : Packet k ↪ Packet n) : Command n → Command k :=
  Option.map (Function.invFun e)

lemma projected_charge (hA : 1 ≤ A) (hD : 1 ≤ D) (e : Packet k ↪ Packet n)
    (u : Command k) (v : Command n) :
    charge A D u (project e v) ≤ charge A D (Option.map e u) v := by
  cases u with
  | none => cases v <;> simp [charge,project]
  | some u =>
    cases v with
    | none => simp [charge,project]
    | some v =>
      by_cases he : v = e u
      · subst v; simp [charge,project,Function.leftInverse_invFun e.injective u]
      · simp only [project,Option.map_some,charge,Option.some.injEq,he,↓reduceIte]
        split_ifs
        · exact (inv_le_one_of_one_le₀ hA).trans hD
        · exact le_rfl

def subround (r : ChannelRound (Command n)) (π : Active r) (e : Packet k ↪ Packet n)
    (A D c : ℝ) : Round k (Active r) where
  initial := π
  send w u := r.cut w.val (Option.map e u)
  advance w y :=
    let z := r.next w.val y
    if h : packetStop r.threshold z then .inr (project e (r.decoded z h))
    else .inl ⟨z,h⟩
  W u w := r.value (charge A D) c (Option.map e u) w.val

lemma subround_valid (r : ChannelRound (Command n)) (π : Active r) (e : Packet k ↪ Packet n)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hc : 0 < c)
    (hf : ∀ u v : Command n, c ≤ charge A D u v)
    (hreset : ∀ u, r.value (charge A D) c (Option.map e u) π.val ≤ 1) :
    (subround r π e A D c).Valid r.q A D c ((2 : ℝ)^(-r.t)) := by
  refine ⟨fun u x => r.value_ge hc hf _ _, hreset, ?_⟩
  intro u w
  have he (y : Bool) : (subround r π e A D c).future A D u w y ≤
      r.value (charge A D) c (Option.map e u) (r.next w.val y) := by
    simp only [Round.future,subround]
    split_ifs with h
    · rw [r.value_stop _ _ h]
      exact projected_charge hA hD e _ _
    · exact le_rfl
  exact (add_le_add (mul_le_mul_of_nonneg_left (he _) (by linarith [r.hq'] : 0 ≤ 1-r.q))
    (mul_le_mul_of_nonneg_left (he _) r.hq.le)).trans_eq (r.value_active hc hf _ _ w.property)

lemma select_half {g : Packet (k+1) → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hs : ∑ i, g i ≤ (2 : ℝ)^k) : ∃ e : Packet k ↪ Packet (k+1), ∀ i, g (e i) ≤ 1 := by
  let bad := Finset.univ.filter fun i => 1 < g i
  let good := Finset.univ.filter fun i => g i ≤ 1
  have hb : (bad.card : ℝ) ≤ (2 : ℝ)^k := by
    calc
      _ = ∑ _i ∈ bad, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ bad, g i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ _ := (Finset.sum_le_univ_sum_of_nonneg hg).trans hs
  have hbn : bad.card ≤ 2^k := by exact_mod_cast hb
  have hcnt : good.card + bad.card = 2^(k+1) := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => g i ≤ 1)
    simpa [good,bad,Packet,Fintype.card_fun] using h
  have hk : Fintype.card (Packet k) ≤ Fintype.card good := by
    rw [Fintype.card_coe]
    simp only [Packet,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [pow_succ] at hcnt
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
  exact ⟨e.trans (Function.Embedding.subtype _), fun i => (Finset.mem_filter.mp (e i).property).2⟩


def budget (A D g : ℝ) (T : Command n → ℝ) (u : Command n) :=
  match u with
  | none => g * D⁻¹ + A * (2 : ℝ)^(-T u)
  | some _ => A⁻¹ + D * (2 : ℝ)^(-T u)

def tilt (g : ℝ) (u : Command n) : ℝ :=
  match u with
  | none => g
  | some _ => 1

lemma terminal_budget {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hA : 1 ≤ A) (hD : 1 ≤ D)
    (r : ChannelRound (Command n))
    (w : Weights (Command n)) (h : packetStop r.threshold w) :
    (∑ u, w.val u * tilt g u * charge A D u (r.decoded w h)) ≤
    ∑ u, w.val u * budget A D g r.threshold u := by
  let v := r.decoded w h
  have ha : 0 < A := by linarith
  have hd : 0 < D := by linarith
  have hβ (u) : 0 ≤ budget A D g r.threshold u := by cases u <;> unfold budget <;> positivity
  have hv : r.threshold v ≤ -log2 (rival 1 v w) := Classical.choose_spec h
  have hr : (∑ u ∈ Finset.univ.erase v, w.val u) ≤ (2 : ℝ)^(-r.threshold v)*w.val v := by
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show log2 (rival 1 v w) ≤ -r.threshold v by linarith)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (log2 _), log2,
      mul_div_cancel₀ _ log2_pos_denom.ne', Real.exp_log (rival_pos _ _ _)] at hle
    simp only [rival,Real.rpow_one,← Finset.sum_div] at hle
    exact (div_le_iff₀ (w.property _)).mp hle
  let P : ℝ := if v = none then A else D
  have hP : 0 < P := by unfold P; split_ifs <;> assumption
  have hs : (∑ u ∈ Finset.univ.erase v, w.val u * tilt g u * charge A D u v) ≤
      (2 : ℝ)^(-r.threshold v) * w.val v * P := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hP.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    have hne := Finset.ne_of_mem_erase hu
    have hw := w.property u
    change u ≠ v at hne
    have hp : charge A D u v = P := by
      unfold P
      cases hv' : v with
      | none => rw [hv'] at hne; simp [charge,hne]
      | some j => rw [hv'] at hne; simp [charge,hne.symm]
    rw [hp]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw.le (by cases u <;> simp [tilt,hg1])) hP.le
  refine le_trans (b := w.val v * budget A D g r.threshold v) ?_
    (Finset.single_le_sum (f := fun u => w.val u * budget A D g r.threshold u)
      (fun u _ => mul_nonneg (w.property _).le (hβ _)) (Finset.mem_univ v))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  refine (add_le_add_right hs _).trans ?_
  change w.val v * tilt g v * charge A D v v + _ ≤ _
  unfold P
  cases v <;> simp [charge,tilt,budget] <;> linarith


lemma valid_of_budget {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hA : 1 ≤ A) (hD : 1 ≤ D)
    (r : ChannelRound (Command (k+1))) (π : Active r)
    (hn : π.val.val none * g = (2 : ℝ)^(k+1))
    (hs : ∀ i, π.val.val (some i) = 1) (B : Command (k+1) → ℝ)
    (hb : ∀ u, PacketMomentLE r.q r.t r.hq r.hq' r.threshold r.cut u π.val (B u))
    (htotal : (∑ u, π.val.val u * budget A D g r.threshold u * B u) ≤ (2 : ℝ)^k) :
    ∃ (p : Round k (Active r)) (c : ℝ), 0 < c ∧ p.Valid r.q A D c ((2 : ℝ)^(-r.t)) := by
  have ha : 0 < A := by linarith
  have hd : 0 < D := by linarith
  let c := min A⁻¹ D⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hca : c ≤ A⁻¹ := min_le_left _ _
  have hcd : c ≤ D⁻¹ := min_le_right _ _
  have hc1 : c ≤ 1 := hca.trans (inv_le_one_of_one_le₀ hA)
  have hf : ∀ u v : Command (k+1), c ≤ charge A D u v := by
    intro u v
    cases v <;> simp only [charge] <;> split_ifs <;> linarith
  have hβ : ∀ u, 0 ≤ budget A D g r.threshold u := by
    intro u; cases u <;> simp only [budget] <;> positivity
  have hcβ : ∀ u, tilt g u*c ≤ budget A D g r.threshold u := by
    intro u
    cases u with
    | none => exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hcd hg.le) (by positivity)
    | some i =>
      simp only [tilt,budget,one_mul]
      exact le_add_of_le_of_nonneg hca (by positivity)
  have hs0 := (r.aggregate hc hf hβ hcβ (terminal_budget hg hg1 hA hD r) π.val B hb).trans htotal
  let V := fun u => r.value (charge A D) c u π.val
  have hv (u) : 0 ≤ V u := hc.le.trans (r.value_ge hc hf _ _)
  have hh : (2 : ℝ)^(k+1) * V none + (∑ i, V (some i)) ≤ (2 : ℝ)^k := by
    rw [Fintype.sum_option] at hs0
    simp only [tilt,hn,hs,one_mul] at hs0
    exact hs0
  have hnon := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hv (some i))
  have hn' : V none ≤ 1 := by
    rw [pow_succ] at hh
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2^k)
    linarith [show (0 : ℝ) < 2^k by positivity]
  obtain ⟨e, he⟩ := select_half (fun i => hv (some i))
    ((le_add_of_nonneg_left (mul_nonneg (by positivity) (hv none))).trans hh)
  refine ⟨subround r π e A D c, c, hc, subround_valid r π e hA hD hc hf ?_⟩
  rintro (_|i)
  · exact hn'
  · exact he i

end
end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
