import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Occupation
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Longest

/-! Stationary two-user scheduling frames for symmetric Bernoulli inputs.
For random scheduling a frame is one slot and the coin is shared.
For alternating scheduling user i's frame begins just after its own
service opportunity. The two streams are offset by one slot. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Frame
open Set Real Filter Topology Drift
abbrev S := ℕ × ℕ
abbrev Ω := Bool × Bool × Bool × Bool

def coin (p : ℝ) (i : Bool) := if i then p else 1-p
def b (a : ℝ) (random : Bool) := if random then 1/2 else a
def prob (a : ℝ) (random : Bool) (w : Ω) :=
  coin a w.1 * coin a w.2.1 * coin (b a random) w.2.2.1 * coin (b a random) w.2.2.2

def step (random : Bool) (s : S) (w : Ω) : S :=
  (s.1+w.1.toNat+w.2.2.1.toNat-1,
   s.2+w.2.1.toNat+(if random then !w.2.2.1 else w.2.2.2).toNat-1)

def see (random phase : Bool) (s : S) (w : Ω) : S :=
  (s.1+w.1.toNat+(if !random && phase then w.2.2.1.toNat else 0),
   s.2+w.2.1.toNat+(if !random && !phase then w.2.2.2.toNat else 0))

variable {a : ℝ} {random : Bool}
def transition (a : ℝ) (random : Bool) (f : S → ℝ) (s : S) :=
  ∑ w, prob a random w * f (step random s w)

def marginal (a c : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  (1-a)*(1-c)*f (i-1) + (a*(1-c)+(1-a)*c)*f i + a*c*f (i+1)

lemma first (a : ℝ) (random : Bool) (f : ℕ → ℝ) (s : S) :
    transition a random (fun t => f t.1) s = marginal a (b a random) f s.1 := by
  cases random <;>
    simp [transition,Fintype.sum_prod_type,step,prob,coin,marginal,b] <;> ring

lemma second (a : ℝ) (random : Bool) (f : ℕ → ℝ) (s : S) :
    transition a random (fun t => f t.2) s = marginal a (b a random) f s.2 := by
  cases random <;>
    simp [transition,Fintype.sum_prod_type,step,prob,coin,marginal,b] <;> ring

lemma total (a : ℝ) (random : Bool) : ∑ w, prob a random w = 1 := by
  simpa [transition,marginal] using (first a random (fun _ => 1) (0,0)).trans
    (show marginal a (b a random) (fun _ => 1) 0 = 1 by unfold marginal;ring)

lemma nn (ha : a ∈ Ioo (0:ℝ) (1/2)) (r : Bool) (w : Ω) : 0 ≤ prob a r w := by
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (i : Bool) : 0 ≤ coin x i := by
    unfold coin;split; exact hx.1;exact sub_nonneg.mpr hx.2
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,by linarith [ha.2]⟩
  have hb : b a r ∈ Icc (0:ℝ) 1 := by unfold b;split;constructor <;> norm_num;exact ha'
  exact mul_nonneg (mul_nonneg (mul_nonneg (h a ha' _) (h a ha' _)) (h _ hb _)) (h _ hb _)

def op (ha : a ∈ Ioo (0:ℝ) (1/2)) (r : Bool) : Operator S where
  T := {
    toFun := transition a r
    map_add' := by
      intro f g;funext u
      simp [transition,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro k f;funext u
      simp only [transition,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }
  mono := fun _ _ hl u => Finset.sum_le_sum (s:=Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_left (hl (step r u w)) (nn ha r w)
  const := by
    intro k;funext u
    change (∑ w, prob a r w*k) = k
    rw [← Finset.sum_mul,total,one_mul]

structure Law (a : ℝ) (random : Bool) where
  load : a ∈ Ioo (0:ℝ) (1/2)
  mass : S → ℝ
  nn : ∀ u, 0 ≤ mass u
  total : HasSum mass 1
  invariant : ∀ (f : S → ℝ) (K : ℝ), (∀ u, f u ∈ Icc 0 K) →
    HasSum (fun u => mass u * transition a random f u) (∑' u, mass u*f u)

lemma load (ha : a ∈ Ioo (0:ℝ) (1/2)) (r : Bool) : 0 < b a r ∧ a+b a r < 1 := by
  unfold b
  split <;> constructor <;> linarith [ha.1,ha.2]

lemma contract {c : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : a+c < 1) :
    ∃ x ρ B : ℝ, 1 < x ∧ ρ < 1 ∧ 0 ≤ B ∧ ∀ i,
      marginal a c (fun n => x^n) i ≤ ρ*x^i+B := by
  let D := (1-a)*(1-c)
  let U := a*c
  let H := a*(1-c)+(1-a)*c
  have hU : 0 < U := mul_pos ha hc
  have he : D+H+U = 1 := by unfold D H U;ring
  have hd : 1 < D/U := (one_lt_div hU).mpr (by unfold D U;linarith)
  obtain ⟨x,hx,hx'⟩ := exists_between hd
  have hx₀ := zero_lt_one.trans hx
  have hr : D/x+H+U*x < 1 := by
    have h' := mul_pos (sub_pos.mpr hx) (sub_pos.mpr ((lt_div_iff₀ hU).mp hx'))
    rw [← sub_pos]
    apply pos_of_mul_pos_left _ hx₀.le
    rw [sub_mul,add_mul,add_mul,div_mul_cancel₀ _ hx₀.ne']
    linarith only [h',congrArg (fun t : ℝ => t*x) he]
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  refine ⟨x,D/x+H+U*x,D,hx,hr,hD.le,?_⟩
  intro i
  change D*x^(i-1)+H*x^i+U*x^(i+1) ≤ _
  cases i with
  | zero => simp;linarith [div_pos hD hx₀]
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ]
    rw [show (D/x+H+U*x)*(x^n*x) = D*x^n+H*(x^n*x)+U*(x^n*x*x) by field_simp]
    rw [pow_succ];linarith


theorem existence (ha : a ∈ Ioo (0:ℝ) (1/2)) (r : Bool) : Nonempty (Law a r) := by
  obtain ⟨x,ρ,B,hx,hρ,hB,hd⟩ := contract ha.1 (load ha r).1 (load ha r).2
  let V := fun s : S => x^s.1+x^s.2
  let P := op ha r
  have hx₀ := zero_lt_one.trans hx
  have hh : P.Tight V ρ (B+B) := by
    refine ⟨fun i => add_nonneg (pow_pos hx₀ _).le (pow_pos hx₀ _).le,
      hρ,add_nonneg hB hB,?_,?_⟩
    · intro i
      change P.T ((fun s : S => x^s.1)+(fun s : S => x^s.2)) i ≤ _
      rw [map_add,Pi.add_apply]
      change transition a r (fun s => x^s.1) i + transition a r (fun s => x^s.2) i ≤ _
      rw [first a r (fun n => x^n),second a r (fun n => x^n)]
      unfold V
      linarith only [hd i.1,hd i.2]
    intro k
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt k hx
    refine ⟨Finset.range n ×ˢ Finset.range n,?_⟩
    intro i hi
    simp only [Finset.mem_product,Finset.mem_range,not_and] at hi
    rcases lt_or_ge i.1 n with hl|hl
    · exact (hn.le.trans (pow_le_pow_right₀ hx.le (le_of_not_gt (hi hl)))).trans
        (le_add_of_nonneg_left (pow_pos hx₀ _).le)
    exact (hn.le.trans (pow_le_pow_right₀ hx.le hl)).trans
      (le_add_of_nonneg_right (pow_pos hx₀ _).le)
  refine ⟨ha,P.mass (0,0),P.nonneg _,P.total _ hh,?_⟩
  intro f K hf
  have he := P.integral (0,0) hh (P.monotone_test hf)
  rw [P.invariant _ hf,← (P.integral (0,0) hh hf).tsum_eq] at he
  exact he

namespace Law
variable (L : Law a random)
include L

lemma geom (Q : S → ℕ) (hQ : ∀ f : ℕ → ℝ, ∀ s,
    transition a random (fun t => f (Q t)) s = marginal a (b a random) f (Q s)) (n : ℕ) :
    HasSum (fun i => if n ≤ Q i then L.mass i else 0)
      ((a*b a random/((1-a)*(1-b a random)))^n) := by
  let z := fun i => Longest.residual (Q i)
  have ht (i : S) : (z i).1+(z i).2 = Q i := by simp only [z,Longest.residual];omega
  have H : ∀ f : S → ℝ, (∀ i, f i ∈ Icc (0:ℝ) 1) →
      HasSum (fun i => L.mass i * Longest.arrivals a (b a random)
        (Longest.choose (fun _ => 1) f) (z i)) (∑' i, L.mass i * f (z i)) := by
    intro f hf
    convert L.invariant (fun i => f (z i)) 1 (fun i => hf _) using 1
    funext i
    rw [hQ (fun j => f (Longest.residual j)) i,Longest.residual_arrivals]
    rfl
  let Z : Longest.Stationary a (b a random) S :=
    ⟨L.load.1,(Frame.load L.load random).1,(Frame.load L.load random).2,z,fun i => by
      unfold z Longest.band Longest.residual;dsimp;omega,
      fun _ _ => 1,fun _ _ => ⟨zero_le_one,le_rfl⟩,L.mass,L.nn,L.total,H⟩
  have hs := Z.T_sum n
  rw [Z.T_geom] at hs
  convert hs using 1
  funext i
  change _ = L.mass i * Longest.totalEvent n (z i)
  simp [Longest.totalEvent,ht]


def event (a : ℝ) (random phase : Bool) (n : ℕ) (s : S) :=
  ∑ w : Ω, if n ≤ max (see random phase s w).1 (see random phase s w).2
    then prob a random w else 0

def overflow (L : Law a random) (phase : Bool) (n : ℕ) :=
  ∑' s, L.mass s * event a random phase n s

lemma event_bounds (phase : Bool) (n : ℕ) (s : S) : event a random phase n s ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => ?_),
    (Finset.sum_le_sum (fun i _ => ?_)).trans_eq (Frame.total a random)⟩ <;>
      split <;> first | exact Frame.nn L.load random _ | exact le_rfl

lemma event_sum (phase : Bool) (n : ℕ) :
    HasSum (fun s => L.mass s * event a random phase n s) (L.overflow phase n) :=
  (Longest.event_mass L.nn L.total _ (L.event_bounds phase n)).hasSum

def ratio (a : ℝ) (r : Bool) := a*b a r/((1-a)*(1-b a r))

lemma bounds (phase : Bool) (n : ℕ) :
    (ratio a random)^n ≤ L.overflow phase n ∧ L.overflow phase n ≤ 2*(ratio a random)^(n-2) := by
  have h₁ := L.geom Prod.fst (first a random)
  have h₂ := L.geom Prod.snd (second a random)
  have ht := L.event_sum phase n
  constructor
  · refine hasSum_le ?_ (h₁ n) ht
    intro s
    split
    · rename_i hn
      have he : event a random phase n s = 1 := by
        refine Eq.trans (Finset.sum_congr rfl ?_) (Frame.total a random)
        intro w _
        exact ite_eq_left (by unfold see;simp only;omega)
      rw [he,mul_one]
    exact mul_nonneg (L.nn s) (L.event_bounds phase n s).1
  rw [two_mul]
  refine hasSum_le ?_ ht ((h₁ (n-2)).add (h₂ (n-2)))
  intro s
  have h := mul_le_of_le_one_right (L.nn s) (L.event_bounds phase n s).2
  by_cases hf : n-2 ≤ s.1
  · rw [ite_eq_left hf]
    exact h.trans (le_add_of_nonneg_right (by split;exact L.nn _;exact le_rfl))
  rw [ite_eq_right hf,zero_add]
  split
  · exact h
  rename_i hs
  have he : event a random phase n s = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    apply ite_eq_right
    have ht (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
    have hi := ht w.1
    have hj := ht w.2.1
    have hk := ht w.2.2.1
    have hl := ht w.2.2.2
    unfold see
    split_ifs <;> simp only <;> omega
  rw [he,mul_zero]

lemma rate (phase : Bool) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*log (L.overflow phase n))) atTop
      (𝓝 (log (ratio a random)⁻¹)) := by
  let x := (ratio a random)⁻¹
  have hx : 1 < x := by
    unfold x ratio;rw [inv_div]
    exact (thm7_exact_exponents_and_capacities L.load.1 (Frame.load L.load random).1
      (Frame.load L.load random).2 one_pos).1
  have hp := zero_lt_one.trans hx
  have hu : 0 < 2*x^2 := by positivity
  have h (n : ℕ) (hn : 2 ≤ n) :
      log x - (n:ℝ)⁻¹*log (2*x^2) ≤ -((n:ℝ)⁻¹ * log (L.overflow phase n)) ∧
      -((n:ℝ)⁻¹ * log (L.overflow phase n)) ≤ log x - (n:ℝ)⁻¹*log 1 := by
    have hb := L.bounds phase n
    rw [show ratio a random = x⁻¹ by simp [x],inv_pow x n,inv_pow x (n-2)] at hb
    have ht := (inv_pos.mpr (pow_pos hp _)).trans_le hb.1
    rw [(ArrivalLaw.comparison_iff hp hu ht n (by omega)).1,
        (ArrivalLaw.comparison_iff hp one_pos ht n (by omega)).2]
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right hb.2 (pow_nonneg hp.le _)) ?_
      rw [mul_assoc,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),
        inv_mul_le_iff₀ (pow_pos hp _),← pow_add,Nat.sub_add_cancel (by omega)]
    rw [← inv_le_iff_one_le_mul₀ (pow_pos hp _)]
    exact hb.1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ArrivalLaw.comparison_rate hp hu) (ArrivalLaw.comparison_rate hp one_pos)
  · exact (eventually_ge_atTop 2).mono fun n hn => (h n hn).1
  · exact (eventually_ge_atTop 2).mono fun n hn => (h n hn).2


omit L
lemma feasible (ha : a ∈ Ioo (0:ℝ) (1/2)) (r : Bool) (δ : ℝ) :
    δ ≤ log (ratio a r)⁻¹ ↔ a ≤ if r then lamSymRtdma δ else lamSymDtdma δ := by
  have h := ha.1
  have hp : 0 < 1-a := by linarith [ha.2]
  cases r
  · rw [show (ratio a false)⁻¹ = ((1-a)/a)^2 by simp [ratio,b];ring,
        Real.log_pow]
    norm_num
    rw [show δ ≤ 2*log ((1-a)/a) ↔ δ/2 ≤ log ((1-a)/a) by
      constructor <;> intro <;> linarith,← Real.exp_le_exp,Real.exp_log (div_pos hp h),
      le_div_iff₀ h,lamSymDtdma,← one_div,le_div_iff₀ (by positivity)]
    constructor <;> intro <;> linarith
  rw [show (ratio a true)⁻¹ = (1-a)/a by simp [ratio,b];ring]
  simp only [ite_true]
  rw [← Real.exp_le_exp,Real.exp_log (div_pos hp h),le_div_iff₀ h,lamSymRtdma,
      ← one_div,le_div_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

theorem capacity (r : Bool) {δ : ℝ} (hd : 0 < δ) :
    IsGreatest {a | ∃ l : Law a r, ∀ phase : Bool, ∃ t : ℝ, δ ≤ t ∧
      Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * log (l.overflow phase n))) atTop (𝓝 t)}
      (if r then lamSymRtdma δ else lamSymDtdma δ) := by
  let c := if r then lamSymRtdma δ else lamSymDtdma δ
  have hc : c ∈ Ioo (0:ℝ) (1/2) := by
    have aux (d : ℝ) (h : 0 < d) : (1 + exp d)⁻¹ ∈ Ioo (0:ℝ) (1/2) := by
      refine ⟨by positivity,?_⟩
      rw [← one_div,div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [one_lt_exp_iff.mpr h]
    unfold c
    split
    · exact aux _ hd
    exact aux _ (by linarith : 0 < δ/2)
  refine ⟨⟨(existence hc r).some,fun phase =>
    ⟨_,(feasible hc r δ).mpr le_rfl,rate _ phase⟩⟩,?_⟩
  rintro a ⟨l,hl⟩
  obtain ⟨t,ht,h⟩ := hl false
  rw [tendsto_nhds_unique h (l.rate false)] at ht
  exact (feasible l.load r δ).mp ht

end Law
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Frame
end
