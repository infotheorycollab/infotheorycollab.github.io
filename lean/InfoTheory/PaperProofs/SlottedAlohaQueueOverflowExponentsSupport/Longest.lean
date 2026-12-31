import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.LqfHierarchy
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.LevelCrossing
import Mathlib.Analysis.Normed.Group.Tannery

/-! Stationary LQF overflow for arbitrary stable Bernoulli input rates.

Use the state just after service and before arrivals. Starting empty the two
residual lengths differ by at most one. Their sum is a reflected birth-death
chain whose probability of a birth is ab and probability of a death is
(1-a)(1-b). The stationary argument permits randomized tie breaking. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Longest
open Filter Topology Real Set

abbrev Pair := ℕ × ℕ

def band (q : Pair) := q.1 ≤ q.2+1 ∧ q.2 ≤ q.1+1

def serve (q : Pair) (tie : Bool) := lqfStep q 0 0 tie

theorem band_empty : band (0,0) := by simp [band]

theorem band_next {q : Pair} (h : band q) {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (tie : Bool) :
    band (serve (q.1+i,q.2+j) tie) := by
  simp only [serve,lqfStep,lqfDeparture,band] at *
  split_ifs <;> omega

theorem work_conserving (q : Pair) (tie : Bool) :
    (serve q tie).1 + (serve q tie).2 = q.1+q.2-1 := by
  simp only [serve,lqfStep,lqfDeparture]
  split_ifs <;> omega

def arrivals (a b : ℝ) (f : Pair → ℝ) (q : Pair) :=
  (1-a)*(1-b)*f q + a*(1-b)*f (q.1+1,q.2) +
    (1-a)*b*f (q.1,q.2+1) + a*b*f (q.1+1,q.2+1)

def choose (t : Pair → ℝ) (f : Pair → ℝ) (q : Pair) :=
  t q*f (serve q true) + (1-t q)*f (serve q false)

/-- A stationary distribution on the closed band generated from the empty state.
The index type can encode the pair itself, or enumerate its support. -/
structure Stationary (a b : ℝ) (ι : Type) where
  ha : 0 < a
  hb : 0 < b
  hs : a+b < 1
  state : ι → Pair
  closed : ∀ i, band (state i)
  tie : ι → Pair → ℝ
  prob : ∀ i q, tie i q ∈ Icc (0:ℝ) 1
  mass : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : HasSum mass 1
  invariant : ∀ f : Pair → ℝ, (∀ q, f q ∈ Icc (0:ℝ) 1) →
    HasSum (fun i => mass i * arrivals a b (choose (tie i) f) (state i))
      (∑' i, mass i * f (state i))

variable {a b : ℝ} {ι : Type} (L : Stationary a b ι)

def totalEvent (n : ℕ) (q : Pair) : ℝ := if n ≤ q.1+q.2 then 1 else 0

def maxEvent (n : ℕ) (q : Pair) : ℝ := if n ≤ max q.1 q.2 then 1 else 0

def Stationary.T (L : Stationary a b ι) (n : ℕ) :=
  ∑' i, L.mass i * totalEvent n (L.state i)

/-- The observable queue sizes at the start of the next slot include both arrivals. -/
def Stationary.overflow (L : Stationary a b ι) (n : ℕ) :=
  ∑' i, L.mass i * arrivals a b (maxEvent n) (L.state i)

theorem event_mass {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (ht : HasSum m 1)
    (f : ι → ℝ) (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    Summable (fun i => m i * f i) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (hm i) (hf i).1)
    (fun i => mul_le_of_le_one_right (hm i) (hf i).2) ht.summable

lemma total_unit (n : ℕ) (q : Pair) : totalEvent n q ∈ Icc (0:ℝ) 1 := by
  unfold totalEvent; split <;> simp

theorem Stationary.T_sum (n : ℕ) : HasSum (fun i => L.mass i * totalEvent n (L.state i)) (L.T n) :=
  (event_mass L.nonneg L.total _ (fun i => total_unit n (L.state i))).hasSum

lemma choose_total (t : Pair → ℝ) (n : ℕ) (q : Pair) :
    choose t (totalEvent (n+1)) q = totalEvent (n+2) q := by
  unfold choose totalEvent
  simp only [work_conserving,show n+1 ≤ q.1+q.2-1 ↔ n+2 ≤ q.1+q.2 by omega]
  ring

lemma step_total (a b : ℝ) (t : Pair → ℝ) (n : ℕ) (q : Pair) :
    arrivals a b (choose t (totalEvent (n+1))) q =
      (1-a)*(1-b)*totalEvent (n+2) q +
      (a*(1-b)+(1-a)*b)*totalEvent (n+1) q + a*b*totalEvent n q := by
  simp only [arrivals,choose_total,totalEvent,
    show n+2 ≤ q.1+1+q.2 ↔ n+1 ≤ q.1+q.2 by omega,
    show n+2 ≤ q.1+(q.2+1) ↔ n+1 ≤ q.1+q.2 by omega,
    show n+2 ≤ q.1+1+(q.2+1) ↔ n ≤ q.1+q.2 by omega]
  ring

theorem Stationary.T_balance (n : ℕ) :
    (1-a)*(1-b)*L.T (n+2)-a*b*L.T (n+1) =
    (1-a)*(1-b)*L.T (n+1)-a*b*L.T n := by
  have h := L.invariant _ (total_unit (n+1))
  have k := (((L.T_sum (n+2)).mul_left ((1-a)*(1-b))).add
    ((L.T_sum (n+1)).mul_left (a*(1-b)+(1-a)*b))).add ((L.T_sum n).mul_left (a*b))
  have he : L.T (n+1) = (1-a)*(1-b)*L.T (n+2) +
      (a*(1-b)+(1-a)*b)*L.T (n+1) + a*b*L.T n := by
    refine h.unique ?_
    convert k using 1
    funext i
    rw [step_total]
    ring
  linarith

theorem Stationary.T_zero : Tendsto L.T atTop (𝓝 0) := by
  have hs := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n i => L.mass i * totalEvent n (L.state i)) (g := fun _ => (0:ℝ))
    L.total.summable
  simp only [tsum_zero] at hs
  apply hs
  · intro i
    refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop ((L.state i).1+(L.state i).2)] with n hn
    simp [totalEvent,not_le.mpr hn]
  · exact Eventually.of_forall fun n i => by
      unfold totalEvent
      split <;> simp [Real.norm_of_nonneg (L.nonneg i),L.nonneg]

theorem Stationary.T_geom (n : ℕ) :
    L.T n = (a*b/((1-a)*(1-b)))^n := by
  let F := fun k => (1-a)*(1-b)*L.T (k+1)-a*b*L.T k
  have he : ∀ k, F k = F 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (L.T_balance k).trans ih
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero,Function.comp_apply,F] using
      (((L.T_zero.comp (tendsto_add_atTop_nat 1)).const_mul ((1-a)*(1-b))).sub
        (L.T_zero.const_mul (a*b)))
  have hz : F 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (ht.congr' (Eventually.of_forall he))
  have hd : 0 < (1-a)*(1-b) := mul_pos (by linarith [L.hs,L.hb]) (by linarith [L.hs,L.ha])
  induction n with
  | zero => simpa [Stationary.T,totalEvent] using L.total.tsum_eq
  | succ n ih =>
    rw [pow_succ,← ih,mul_div_assoc',eq_div_iff hd.ne']
    have hu := (he n).trans hz
    unfold F at hu
    linarith

lemma arrival_bound {q : Pair} {f : Pair → ℝ} {u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a+b < 1)
    (h : ∀ i j : ℕ, i ≤ 1 → j ≤ 1 → u ≤ f (q.1+i,q.2+j) ∧ f (q.1+i,q.2+j) ≤ v) :
    u ≤ arrivals a b f q ∧ arrivals a b f q ≤ v := by
  have h00 := h 0 0 (by decide) (by decide)
  have h01 := h 0 1 (by decide) (by decide)
  have h10 := h 1 0 (by decide) (by decide)
  have h11 := h 1 1 (by decide) (by decide)
  simp only [Nat.add_zero,Prod.mk.eta] at h00 h01 h10
  have h₁ : 0 < 1-a := by linarith
  have h₂ : 0 < 1-b := by linarith
  unfold arrivals
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h00.1 (mul_pos h₁ h₂).le,
      mul_le_mul_of_nonneg_left h10.1 (mul_pos ha h₂).le,
      mul_le_mul_of_nonneg_left h01.1 (mul_pos h₁ hb).le,
      mul_le_mul_of_nonneg_left h11.1 (mul_pos ha hb).le]
  · linarith only [mul_le_mul_of_nonneg_left h00.2 (mul_pos h₁ h₂).le,
      mul_le_mul_of_nonneg_left h10.2 (mul_pos ha h₂).le,
      mul_le_mul_of_nonneg_left h01.2 (mul_pos h₁ hb).le,
      mul_le_mul_of_nonneg_left h11.2 (mul_pos ha hb).le]

theorem Stationary.bounds (n : ℕ) :
    (a*b/((1-a)*(1-b)))^(2*n) ≤ L.overflow n ∧
    L.overflow n ≤ (a*b/((1-a)*(1-b)))^(2*n-3) := by
  have hh (i : ι) : totalEvent (2*n) (L.state i) ≤ arrivals a b (maxEvent n) (L.state i) ∧
      arrivals a b (maxEvent n) (L.state i) ≤ totalEvent (2*n-3) (L.state i) := by
    apply arrival_bound L.ha L.hb L.hs
    intro u v hu hv
    have h := L.closed i
    unfold band at h
    simp only [totalEvent,maxEvent]
    split_ifs <;> norm_num <;> omega
  have hs : Summable (fun i => L.mass i * arrivals a b (maxEvent n) (L.state i)) :=
    event_mass L.nonneg L.total _ fun i => ⟨(total_unit _ _).1.trans (hh i).1,
      (hh i).2.trans (total_unit _ _).2⟩
  rw [← L.T_geom,← L.T_geom]
  exact ⟨hasSum_le (fun i => mul_le_mul_of_nonneg_left (hh i).1 (L.nonneg i))
    (L.T_sum _) hs.hasSum,hasSum_le (fun i => mul_le_mul_of_nonneg_left (hh i).2 (L.nonneg i))
      hs.hasSum (L.T_sum _)⟩

theorem Stationary.rate :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * Real.log (L.overflow n))) atTop
      (𝓝 (lqfExp a b)) := by
  let x := (1-a)*(1-b)/(a*b)
  have hx : 1 < x := (thm7_exact_exponents_and_capacities L.ha L.hb L.hs one_pos).1
  have hxp := zero_lt_one.trans hx
  have hx' : 0 < x^2 := by positivity
  have hu : 0 < x^3 := by positivity
  have he : lqfExp a b = Real.log (x^2) := by simp [Real.log_pow,lqfExp,x]
  have h (n : ℕ) (hn : 2 ≤ n) :
      Real.log (x^2) - (n:ℝ)⁻¹*Real.log (x^3) ≤ -((n:ℝ)⁻¹ * Real.log (L.overflow n)) ∧
      -((n:ℝ)⁻¹ * Real.log (L.overflow n)) ≤ Real.log (x^2) - (n:ℝ)⁻¹*Real.log 1 := by
    have hb := L.bounds n
    rw [show a*b/((1-a)*(1-b)) = x⁻¹ by unfold x; rw [inv_div], inv_pow, inv_pow] at hb
    have ht := (inv_pos.mpr (pow_pos hxp _)).trans_le hb.1
    rw [(ArrivalLaw.comparison_iff hx' hu ht n (by omega)).1,
        (ArrivalLaw.comparison_iff hx' one_pos ht n (by omega)).2,← pow_mul]
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right hb.2 (pow_nonneg hxp.le _)) ?_
      rw [inv_mul_le_iff₀ (pow_pos hxp _),← pow_add,Nat.sub_add_cancel (by omega)]
    · rw [← inv_le_iff_one_le_mul₀ (pow_pos hxp _)]
      exact hb.1
  rw [he]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ArrivalLaw.comparison_rate hx' hu) (ArrivalLaw.comparison_rate hx' one_pos)
  · exact (eventually_ge_atTop 2).mono fun n hn => (h n hn).1
  · exact (eventually_ge_atTop 2).mono fun n hn => (h n hn).2


/-- For the deterministic tie policy serving queue one, the residual pair is
a deterministic function of its total. -/
def residual (n : ℕ) : Pair := (n/2,(n+1)/2)

lemma residual_step (n : ℕ) {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) :
    serve ((residual n).1+i,(residual n).2+j) true = residual (n+i+j-1) := by
  simp only [serve,residual,lqfStep,lqfDeparture,Prod.mk.injEq]
  split_ifs <;> omega

lemma residual_arrivals (a b : ℝ) (f : Pair → ℝ) (n : ℕ) :
    arrivals a b (choose (fun _ => 1) f) (residual n) =
      (1-a)*(1-b)*f (residual (n-1)) +
      (a*(1-b)+(1-a)*b)*f (residual n) + a*b*f (residual (n+1)) := by
  have h00 := residual_step n (i := 0) (j := 0) (by decide) (by decide)
  have h01 := residual_step n (i := 0) (j := 1) (by decide) (by decide)
  have h10 := residual_step n (i := 1) (j := 0) (by decide) (by decide)
  have h11 := residual_step n (i := 1) (j := 1) (by decide) (by decide)
  simp only [Nat.add_zero,Prod.mk.eta,Nat.add_sub_cancel] at h00 h01 h10 h11
  simp only [arrivals,choose,one_mul,sub_self,zero_mul,add_zero,h00,h01,h10,h11]
  ring

theorem existence (ha : 0 < a) (hb : 0 < b) (hs : a+b < 1) :
    Nonempty (Stationary a b ℕ) := by
  let d := (1-a)*(1-b)
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  let r := a*b/d
  have hr : 0 < r := div_pos (mul_pos ha hb) hd
  have hr' : r < 1 := (div_lt_iff₀ hd).mpr (by unfold d; linarith)
  have he : a*b = r*d := (div_mul_cancel₀ _ hd.ne').symm
  let m := fun n : ℕ => (1-r)*r^n
  have hm : HasSum m 1 := by
    have h := (hasSum_geometric_of_lt_one hr.le hr').mul_left (1-r)
    rwa [mul_inv_cancel₀ (sub_pos.mpr hr').ne'] at h
  have hn : ∀ n, 0 ≤ m n := fun n => mul_nonneg (sub_nonneg.mpr hr'.le) (pow_nonneg hr.le _)
  refine ⟨⟨ha,hb,hs,residual,fun n => by unfold band residual; dsimp; omega,
    fun _ _ => 1,fun _ _ => ⟨zero_le_one,le_rfl⟩,m,hn,hm,?_⟩⟩
  intro f hf
  let V := ∑' n, m n * f (residual n)
  have hV : HasSum (fun n => m n*f (residual n)) V :=
    (event_mass hn hm _ (fun i => hf _)).hasSum
  have hd' : HasSum (fun n => m n*f (residual (n-1))) (r*V + m 0*f (residual 0)) := by
    rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,Nat.zero_sub,add_sub_cancel_right]
    convert hV.mul_left r using 1
    funext n
    rw [Nat.add_sub_cancel]
    unfold m
    ring
  have hu : HasSum (fun n => m n*f (residual (n+1))) ((V-m 0*f (residual 0))/r) := by
    have h := hV
    rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one] at h
    convert h.div_const r using 1
    funext n
    unfold m
    field_simp; ring
  have hw := ((hd'.mul_left d).add (hV.mul_left (a*(1-b)+(1-a)*b))).add (hu.mul_left (a*b))
  convert hw using 1
  · funext n
    rw [residual_arrivals]
    unfold d
    ring
  · change V = _
    rw [show a*b*((V-m 0*f (residual 0))/r) = d*(V-m 0*f (residual 0)) by
      rw [he]; field_simp]
    have hdv : d*r*V = a*b*V := by rw [mul_comm d,← he]
    have hh : d+a*(1-b)+(1-a)*b+a*b = 1 := by unfold d; ring
    linarith only [congrArg (fun z : ℝ => z*V) hh,hdv]


theorem symmetric_feasible {a δ : ℝ} (ha : 0 < a) (ha' : a < 1) :
    δ ≤ lqfExp a a ↔ a ≤ lamSymLqf δ := by
  have hp := sub_pos.mpr ha'
  have he : lqfExp a a = 4*Real.log ((1-a)/a) := by
    unfold lqfExp
    rw [show (1-a)*(1-a)/(a*a) = ((1-a)/a)^2 by ring,Real.log_pow]
    push_cast; ring
  rw [he,show δ ≤ 4*Real.log ((1-a)/a) ↔ δ/4 ≤ Real.log ((1-a)/a) by
    constructor <;> intro <;> linarith,← Real.exp_le_exp,Real.exp_log (div_pos hp ha),
    le_div_iff₀ ha,lamSymLqf,← one_div,le_div_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

theorem capacity {δ : ℝ} (hd : 0 < δ) :
    IsGreatest {a | 0 < a ∧ a+a < 1 ∧ δ ≤ lqfExp a a} (lamSymLqf δ) := by
  have he : 1 < Real.exp (δ/4) := Real.one_lt_exp_iff.mpr (by linarith)
  have hp : 0 < lamSymLqf δ := by unfold lamSymLqf; positivity
  have hs : lamSymLqf δ + lamSymLqf δ < 1 := by
    unfold lamSymLqf
    rw [← two_mul,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨⟨hp,hs,(symmetric_feasible hp (by linarith)).mpr le_rfl⟩,?_⟩
  rintro a ⟨ha,h,h'⟩
  exact (symmetric_feasible ha (by linarith)).mp h'

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Longest
