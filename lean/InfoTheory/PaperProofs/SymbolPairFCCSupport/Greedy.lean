module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Segments
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Totient
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Greedy integer allocation through the last active period.
A coarse quadratic totient lower bound suffices for termination.
The sharp constant uses the triangular estimate, not a cutoff approximation. -/
open Finset Real
namespace InfoTheory.PaperProofs.SymbolPairFCC.ET

def order (T p : ℕ) := roundOrder (max 16 p) (Nat.sqrt T)
def full (T p : ℕ) := T*Nat.totient p / supply (order T p)
def capacity (T p : ℕ) := promise (order T p) (full T p)
def cumulative (T N : ℕ) := ∑ p ∈ Icc 2 N, capacity T p
def lastRep (t T N : ℕ) :=
  let d := supply (order T N)
  let m := 12^(order T N).b
  (2*t-cumulative T (N-1)+2*m+d-1)/d

structure Allocation (t T : ℕ) where
  N : ℕ
  large : 2 ≤ N
  reached : 2*t ≤ cumulative T N
  previous : cumulative T (N-1) < 2*t
  positive : 1 ≤ T

variable {p N t T : ℕ}

theorem order_bounds (hT : 1 ≤ T) (hp : 2 ≤ p) :
    2 ≤ (order T p).a ∧ 12^(order T p).b ≤ Nat.sqrt T ∧
    p ≤ (order T p).size ∧ (order T p).size ≤ 8*p ∧
    0 < supply (order T p) ∧ supply (order T p) ≤ 18*p := by
  obtain ⟨ha,hb,hl,hu⟩ := rounded (p := max 16 p) (le_max_left _ _)
    (Nat.sqrt_pos.mpr hT)
  unfold order
  have h := supply_exact ha
  refine ⟨ha,hb,?_⟩
  rcases le_total 16 p with he|he
  · rw [max_eq_right he] at *
    omega
  · rw [max_eq_left he] at *
    have hh : (roundOrder 16 (Nat.sqrt T)).size ≤ 16 := by
      exact ((search_opt 16 (Nat.log 12 (Nat.sqrt T))).2.2.2 0 (by omega)).trans
        (show (trial 16 0).size ≤ 16 by decide)
    omega

theorem capacity_bounds (hT : 1 ≤ T) (hp : 2 ≤ p) :
    capacity T p ≤ T*Nat.totient p ∧ T*Nat.totient p ≤ capacity T p + 20*p := by
  obtain ⟨ha,_,_,hu,hd,hm⟩ := order_bounds hT hp
  have h0 := order_min ha
  have hl := Nat.div_mul_le_self (T*Nat.totient p) (supply (order T p))
  have h1 : T*Nat.totient p < full T p * supply (order T p) + supply (order T p) :=
    Nat.lt_div_mul_add hd
  unfold capacity promise
  exact ⟨(Nat.sub_le _ _).trans hl,by omega⟩

theorem coarse_phi (N : ℕ) :
    (N:ℝ)^2 ≤ 16*∑ d ∈ Icc 1 N, (Nat.totient d:ℝ) := by
  have hs : ∑ i ∈ Icc 1 N, (i:ℝ) = N*((N:ℝ)+1)/2 := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega),ih]
      push_cast;ring
  have h := divisor_flip N (fun d _ => (Nat.totient d:ℝ))
  have hd (i : ℕ) : ∑ x ∈ i.divisorsAntidiagonal, (Nat.totient x.1:ℝ) = i := by
    rw [Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.totient d:ℝ))]
    exact_mod_cast Nat.sum_totient i
  simp only [hd,hs,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at h
  have hl (d : ℕ) :
      ((N/d:ℕ):ℝ)*Nat.totient d ≤ (if d ≤ N/4 then (N:ℝ) else 0) + 4*Nat.totient d := by
    split
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact_mod_cast (Nat.mul_le_mul_left (N/d) (Nat.totient_le d)).trans (Nat.div_mul_le_self N d)
    next he =>
      rw [zero_add]
      have hv : N/d < 4 := (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).2 (by omega)
      exact_mod_cast Nat.mul_le_mul_right (Nat.totient d) hv.le
  have he := sum_le_sum (s := Icc 1 N) (fun d _ => hl d)
  have hf : (Icc 1 N).filter (fun d => d ≤ N/4) = Icc 1 (N/4) := by ext; simp;omega
  rw [sum_add_distrib,← sum_filter,hf,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,
    ← Finset.mul_sum] at he
  have h4 : ((N/4:ℕ):ℝ)*4 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 4
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) N)]

theorem enough (hT : 2048 ≤ T) (hN : 16 ≤ N) :
    (T:ℝ)*N^2 ≤ 64*cumulative T N := by
  have h := coarse_phi N
  rw [← insert_Icc_add_one_left_eq_Icc (show 1 ≤ N by omega),sum_insert (by simp)] at h
  norm_num at h
  have hl (p : ℕ) (hp : p ∈ Icc 2 N) :
      (T:ℝ)*Nat.totient p ≤ capacity T p + 20*(N:ℝ) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hp
    exact_mod_cast (capacity_bounds (by omega : 1 ≤ T) hl).2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 20 hu) _)
  have hh := sum_le_sum (s := Icc 2 N) hl
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul] at hh
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have ht : (2048:ℝ) ≤ T := by exact_mod_cast hT
  have he : ((N+1-2:ℕ):ℝ) ≤ N := by exact_mod_cast (show N+1-2 ≤ N by omega)
  have hf : (N:ℝ)^2 ≤ 32*∑ i ∈ Icc 2 N, (Nat.totient i:ℝ) := by nlinarith
  unfold cumulative
  rw [Nat.cast_sum]
  nlinarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) T),
    mul_le_mul_of_nonneg_right ht (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) N)]

theorem allocate (ht : 1 ≤ t) (hT : 1 ≤ T) (hN : 2*t ≤ cumulative T N) :
    ∃ A : Allocation t T, A.N ≤ N ∧ ∀ k < A.N, cumulative T k < 2*t := by
  have hex : ∃ k, 2*t ≤ cumulative T k := ⟨N,hN⟩
  let m := Nat.find hex
  have h := Nat.find_spec hex
  have hm : 2 ≤ m := by
    by_contra! he
    change 2*t ≤ cumulative T m at h
    simp [cumulative,Icc_eq_empty_of_lt he] at h
    omega
  have hp (k : ℕ) (hk : k < m) : cumulative T k < 2*t :=
    lt_of_not_ge (Nat.find_min hex hk)
  exact ⟨⟨m,hm,h,hp _ (by omega),hT⟩,Nat.find_min' hex hN,hp⟩

theorem sum_shift {R : Type} [AddCommMonoid R] (f : ℕ → R) (hn : 2 ≤ N) :
    ∑ i ∈ range (N-1), f (i+2) = ∑ j ∈ Icc 2 N, f j := by
  rw [range_eq_Ico,sum_Ico_add',show 0+2=2 by rfl,show N-1+2=N+1 by omega,
    Ico_add_one_right_eq_Icc]

namespace Allocation
variable (A : Allocation t T)
def reps (p : ℕ) := if p=A.N then lastRep t T A.N else full T p
def reward (p : ℕ) := promise (order T p) (A.reps p)
def length := ∑ p ∈ Icc 2 A.N, bitCount (order T p) (A.reps p)
def pay := ∑ p ∈ Icc 2 A.N, A.reward p
def program (U : Library) : Parities := fun z =>
  serial (A.N-1) fun i => unitBlock U (order T (i+2)) (A.reps (i+2)) (z%(i+2))

theorem last : lastRep t T A.N ≤ full T A.N ∧
    2*t ≤ A.pay ∧ A.pay ≤ 2*t + 18*A.N := by
  have hN := A.large
  have h1 := A.reached
  have h2 := A.previous
  have hd := (order_bounds A.positive hN).2.2.2.2.1
  have hu := (order_bounds A.positive hN).2.2.2.2.2
  have hs : cumulative T A.N = cumulative T (A.N-1)+capacity T A.N := by
    unfold cumulative
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ A.N by omega),sum_Icc_succ_top (by omega)]
    rw [Nat.sub_add_cancel (show 1 ≤ A.N by omega)]
  have he : A.pay = cumulative T (A.N-1)+promise (order T A.N) (lastRep t T A.N) := by
    have hh : ∑ i ∈ Icc 2 (A.N-1), A.reward i = cumulative T (A.N-1) := by
      apply sum_congr rfl
      intro i hi
      rw [reward,reps,ite_eq_right (show i ≠ A.N by have := (mem_Icc.mp hi).2;omega)]
      rfl
    unfold pay
    rw [← Nat.sub_add_cancel (show 1 ≤ A.N by omega),sum_Icc_succ_top (by omega),hh,
      Nat.sub_add_cancel (show 1 ≤ A.N by omega),reward,reps,ite_eq_left rfl]
  let d := supply (order T A.N)
  let y := 2*t-cumulative T (A.N-1)+2*12^(order T A.N).b+d-1
  have hl : lastRep t T A.N*d ≤ y := Nat.div_mul_le_self y d
  have hr : y < lastRep t T A.N*d+d := Nat.lt_div_mul_add hd
  unfold y d at hl hr
  unfold capacity promise at hs
  unfold promise at he
  refine ⟨?_,by omega,by omega⟩
  change y/d ≤ full T A.N
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  unfold y d
  omega

theorem reward_budget (hp : 2 ≤ p) : A.reward p ≤ T*Nat.totient p := by
  have h : A.reps p ≤ full T p := by
    unfold reps
    split
    · subst p; exact A.last.1
    exact le_rfl
  apply le_trans _ (capacity_bounds A.positive hp).1
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h) _

theorem program_length (U : Library) (z : ℕ) : (A.program U z).length = A.length := by
  rw [program,serial_length]
  have hh (i : ℕ) : 2 ≤ (order T (i+2)).a := (order_bounds A.positive (by omega : 2 ≤ i+2)).1
  simp_rw [fun i => unit_length U (hh i)]
  exact sum_shift (fun p => bitCount (order T p) (A.reps p)) A.large

theorem reliable (U : Library) : Reliable t T A.length (A.program U) := by
  refine ⟨A.program_length U,?_⟩
  intro z h hh
  let f (z p : ℕ) := unitBlock U (order T p) (A.reps p) (z%p)
  have hp (p : ℕ) (hl : 2 ≤ p) : (A.reward p:ℝ)-(if p ∣ h then (A.reward p:ℝ) else 0) ≤
      interiorDistance (f z p) (f (z+h) p) := by
    split
    · rw [sub_self]
      exact reads_zero _
    next hn =>
      obtain ⟨ha,_,hu,_⟩ := order_bounds A.positive hl
      have hm (u : ℕ) := (Nat.mod_lt u (by omega : 0<p)).trans_le hu
      rw [sub_zero]
      apply unit_distance U ha _ (hm _) (hm _)
      intro he
      have he' : z+0 ≡ z+h [MOD p] := he
      exact hn (Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_iff_left rfl).mp he').symm)
  have he := sum_le_sum (s := Icc 2 A.N) (fun i hi => hp i (mem_Icc.mp hi).1)
  rw [sum_sub_distrib,← Nat.cast_sum] at he
  have hb := divisor_budget (N := A.N) (w := fun i => (A.reward i:ℝ))
    (Nat.cast_nonneg (α := ℝ) T) hh (fun i hi => by exact_mod_cast A.reward_budget (mem_Icc.mp hi).1)
  have h1 : 2*(t:ℝ) ≤ A.pay := by exact_mod_cast A.last.2.1
  unfold pay at h1
  have ht := idist_serial (n := A.N-1) (f := fun i => f z (i+2)) (g := fun i => f (z+h) (i+2))
    (by intro i _;unfold f;rw [unit_length U (order_bounds A.positive (by omega : 2 ≤ i+2)).1,
      unit_length U (order_bounds A.positive (by omega : 2 ≤ i+2)).1])
  rw [sum_shift (fun i => interiorDistance (f z i) (f (z+h) i)) A.large] at ht
  apply le_trans _ (add_le_add_right ht _)
  linarith

end Allocation
end InfoTheory.PaperProofs.SymbolPairFCC.ET
end

section
/-! Explicit redundancy analysis for growing sublinear widths.
The last period need not be full because its triangular weight is zero. -/
open Finset Real Filter
open scoped Topology
namespace InfoTheory.PaperProofs.SymbolPairFCC.ET

variable {t T : ℕ} {ε : ℝ} {R : ℕ}

def AccurateOrders (T R : ℕ) (ε : ℝ) :=
  ∀ p ≥ R, ((order T p).size:ℝ) ≤ (1+ε)*p

theorem orders (hε : 0 < ε) :
    ∃ R : ℕ, ∀ T ≥ R^2, AccurateOrders T R ε := by
  obtain ⟨L,hL⟩ := rounding_rate hε
  refine ⟨max L 16,?_⟩
  intro T ht p hp
  rw [order,max_eq_right (show 16 ≤ p by omega)]
  exact hL p (by omega) _ (le_trans (le_max_left _ _) (Nat.le_sqrt'.mpr ht))

namespace Allocation
variable (A : Allocation t T)

theorem weighted (p : ℕ) (hp : p ∈ Icc 2 A.N) :
    T*(Nat.totient p:ℝ)*((A.N:ℝ)/p-1)-20*A.N ≤ A.reward p*((A.N:ℝ)/p-1) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hp
  by_cases he : p=A.N
  · subst p
    have h : (A.N:ℝ) ≠ 0 := by positivity
    rw [div_self h]
    simp
  have hh : (T:ℝ)*Nat.totient p ≤ A.reward p + 20*(p:ℝ) := by
    rw [reward,reps,ite_eq_right he]
    exact_mod_cast (capacity_bounds A.positive hl).2
  have hp' : (0:ℝ) < p := by positivity
  have hx : (1:ℝ) ≤ (A.N:ℝ)/p := (one_le_div hp').mpr (by exact_mod_cast hu)
  have hv := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hx)
  have hz : (p:ℝ)*(A.N/p:ℝ) = A.N := by field_simp
  linarith

theorem bonus :
    2*t/(A.N:ℝ) + 3/π^2*T*A.N - T*(3+log A.N) - 20*A.N ≤
      ∑ p ∈ Icc 2 A.N, A.reward p/(p:ℝ) := by
  have hn := A.large
  have hn' : 0 < (A.N:ℝ) := by positivity
  have ht := triangular_bound (N := A.N) (by omega)
  rw [← insert_Icc_add_one_left_eq_Icc (show 1 ≤ A.N by omega),sum_insert (by simp)] at ht
  norm_num at ht
  have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) T)
  have hh := sum_le_sum (s := Icc 2 A.N) (fun i hi => A.weighted i hi)
  have he (i : ℕ) :
      (A.reward i:ℝ)*(A.N/i-1:ℝ) = A.N*(A.reward i/(i:ℝ))-A.reward i := by ring
  simp_rw [he, mul_assoc (T:ℝ)] at hh
  rw [sum_sub_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_const,← Finset.mul_sum,
    Nat.card_Icc,nsmul_eq_mul,← Nat.cast_sum] at hh
  have hf : 2*(t:ℝ) ≤ A.pay := by exact_mod_cast A.last.2.1
  unfold pay at hf
  have hi : ((A.N+1-2:ℕ):ℝ) ≤ A.N := by exact_mod_cast (show A.N+1-2 ≤ A.N by omega)
  have hi' := mul_le_mul_of_nonneg_right hi hn'.le
  apply le_of_mul_le_mul_left _ hn'
  have hz : (A.N:ℝ)*(2*t/A.N:ℝ) = 2*t := by field_simp
  ring_nf at h1 hh hi' hz ⊢
  linarith [Nat.cast_nonneg (α := ℝ) T]

theorem conversion (hε : 0 < ε) (hr : AccurateOrders T R ε) :
    (∑ p ∈ Icc 2 A.N, A.reward p/(p:ℝ)) - T*(R:ℝ) - ε*T*A.N ≤
      ∑ p ∈ Icc 2 A.N, A.reward p/((order T p).size:ℝ) := by
  have he (p : ℕ) (hp : p ∈ Icc 2 A.N) :
      A.reward p/(p:ℝ) ≤ A.reward p/((order T p).size:ℝ) +
        (if p ≤ R then (T:ℝ) else 0) + ε*T := by
    have hn := (mem_Icc.mp hp).1
    have hp' : (0:ℝ) < p := by positivity
    have hh : A.reward p/(p:ℝ) ≤ T := by
      rw [div_le_iff₀ hp']
      exact_mod_cast (A.reward_budget hn).trans (Nat.mul_le_mul_left T (Nat.totient_le p))
    split
    · linarith [show 0 ≤ A.reward p/((order T p).size:ℝ) by positivity,
        show 0 ≤ ε*T by positivity]
    next h =>
      obtain ⟨_,_,hq,_⟩ := order_bounds A.positive hn
      have hq' : (p:ℝ) ≤ (order T p).size := by exact_mod_cast hq
      have hq0 := hp'.trans_le hq'
      have h1 := mul_le_mul_of_nonneg_left (hr p (by omega))
        (show 0 ≤ A.reward p/((order T p).size:ℝ) by positivity)
      have h2 : A.reward p/((order T p).size:ℝ) ≤ T :=
        (div_le_div_of_nonneg_left (by positivity) hp' hq').trans hh
      have h3 : A.reward p/((order T p).size:ℝ)*(order T p).size = A.reward p := by field_simp
      rw [div_le_iff₀ hp']
      linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ ε*p by positivity)]
  have ht := sum_le_sum (s := Icc 2 A.N) he
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at ht
  have h1 : (((Icc 2 A.N).filter (fun p => p ≤ R)).card:ℝ) ≤ R := by
    have hh : (Icc 2 A.N).filter (fun p => p ≤ R) ⊆ Icc 1 R := by intro i; simp;omega
    exact_mod_cast ((card_le_card hh).trans (by simp))
  have h2 : ((Icc 2 A.N).card:ℝ) ≤ A.N := by
    exact_mod_cast (show (Icc 2 A.N).card ≤ A.N by rw [Nat.card_Icc];omega)
  linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) T),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ ε*T by positivity)]

theorem cost :
    (A.length:ℝ) ≤ 8/3*t + 24*A.N + 8/3*√T*A.N -
      4/3*(∑ p ∈ Icc 2 A.N, A.reward p/((order T p).size:ℝ)) := by
  have he (p : ℕ) (hp : p ∈ Icc 2 A.N) :
      (bitCount (order T p) (A.reps p):ℝ) ≤
      4/3*(A.reward p:ℝ) + 8/3*√T - 4/3*(A.reward p/((order T p).size:ℝ)) := by
    obtain ⟨ha,hb,_⟩ := order_bounds A.positive (mem_Icc.mp hp).1
    have hh : (12:ℝ)^(order T p).b ≤ √T := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.le_sqrt'.mp hb
    unfold reward
    have hh' := cost_unit ha (A.reps p)
    ring_nf at hh' ⊢
    linarith
  have ht := sum_le_sum (s := Icc 2 A.N) he
  rw [← Nat.cast_sum,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Nat.cast_sum,sum_const,← Finset.mul_sum,nsmul_eq_mul] at ht
  have hh : (A.pay:ℝ) ≤ 2*(t:ℝ)+18*A.N := by exact_mod_cast A.last.2.2
  have h2 : ((Icc 2 A.N).card:ℝ) ≤ A.N := by
    exact_mod_cast (show (Icc 2 A.N).card ≤ A.N by rw [Nat.card_Icc];omega)
  unfold pay at hh
  unfold length
  linarith [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (T:ℝ))]

theorem tune :
    2*√6/π*√((t:ℝ)*T) ≤ 2*t/(A.N:ℝ) + 3/π^2*T*A.N := by
  have hn := A.large
  have h := sq_nonneg (√6*√T*A.N - 2*π*√t)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),
    mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at h
  rw [Real.sqrt_mul (by positivity)]
  have hn' : (0:ℝ) < A.N := by positivity
  field_simp
  linarith

theorem finite_saving (he : 0 < ε) (hr : AccurateOrders T R ε) :
    (A.length:ℝ) ≤ 8/3*t - 8*√6/(3*π)*√((t:ℝ)*T) +
      (52+3*√T+2*ε*T)*A.N + 2*T*(3+log A.N+R) := by
  have hl : 0 ≤ log A.N := log_nonneg (by exact_mod_cast (le_trans (by decide) A.large : 1 ≤ A.N))
  have h1 := A.cost
  have h2 := A.tune
  have h3 := A.bonus
  have h4 := A.conversion he hr
  ring_nf at h1 h2 h3 h4 ⊢
  linarith [show 0 ≤ (T:ℝ)*log A.N by positivity,
    show 0 ≤ ε*T*A.N by positivity,show 0 ≤ (T:ℝ)*R by positivity,
    show 0 ≤ √T*A.N by positivity,Nat.cast_nonneg (α := ℝ) A.N,Nat.cast_nonneg (α := ℝ) T]

end Allocation

def scale (t T : ℕ) := √((t:ℝ)/T)

theorem scale_eq (t T : ℕ) : scale t T * T = √((t:ℝ)*T) := by
  by_cases ht : T=0
  · simp [ht]
  rw [scale,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
  have hh := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)
  field_simp
  rw [hh]

theorem scale_square (ht : 1 ≤ T) (t : ℕ) : (scale t T)^2 * T = t := by
  rw [scale,Real.sq_sqrt (by positivity)]
  field_simp

theorem end_bound (hT : 2048 ≤ T) (hs : 1 ≤ scale t T) :
    2*t ≤ cumulative T (16*⌈scale t T⌉₊) ∧
    ((16*⌈scale t T⌉₊:ℕ):ℝ) ≤ 32*scale t T := by
  let N := 16*⌈scale t T⌉₊
  have hh : scale t T ≤ (⌈scale t T⌉₊:ℝ) := Nat.le_ceil _
  have h : 16 ≤ N := Nat.le_mul_of_pos_right _ (by exact_mod_cast
    (show (1:ℝ) ≤ ⌈scale t T⌉₊ by linarith))
  have ht : 16*scale t T ≤ (N:ℝ) := by unfold N;push_cast;linarith
  have hx := Nat.ceil_lt_add_one (show 0 ≤ scale t T by linarith)
  refine ⟨?_,by push_cast;linarith⟩
  have h1 := enough hT h
  have h2 : (16*scale t T)^2 ≤ (N:ℝ)^2 := by gcongr
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) T)
  have h4 := scale_square (by omega : 1 ≤ T) t
  have hf : 2*(t:ℝ) ≤ cumulative T N := by linarith [Nat.cast_nonneg (α := ℝ) t]
  exact_mod_cast hf

theorem log_small (R : ℕ) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 3+log (32*x) + R ≤ ε*x := by
  have h := isLittleO_log_id_atTop.bound (show 0 < ε/2 by positivity)
  filter_upwards [h,eventually_ge_atTop (max 1 (2*(3+log 32+R)/ε))] with x hx hx'
  obtain ⟨h1,h2⟩ := max_le_iff.mp hx'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_nonneg (log_nonneg h1),
    abs_of_nonneg (by linarith)] at hx
  rw [log_mul (by norm_num) (by linarith)]
  linarith [(div_le_iff₀ he).mp h2]

theorem sqrt_small (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, 52+3*√T ≤ ε*T := by
  have h : Tendsto (fun t : ℕ => √(t:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (max 1 (55/ε)))] with t ht
  obtain ⟨h1,h2⟩ := max_le_iff.mp ht
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h2) (sqrt_nonneg (t:ℝ))
  rw [mul_comm _ ε,mul_assoc,Real.mul_self_sqrt (by positivity)] at hh
  linarith

theorem growing_saving (he : 0 < ε) :
    ∃ S : ℕ, ∀ T ≥ S, ∀ t : ℕ, S ≤ scale t T →
    ∃ A : Allocation t T, (∀ k < A.N, cumulative T k < 2*t) ∧
      A.N^2 ≤ 1024*t ∧ A.length ≤ 4*t ∧
      (A.length:ℝ) ≤ 8/3*t - (8*√6/(3*π)-ε)*√((t:ℝ)*T) := by
  let δ := min (ε/100) (1/100)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨R,hR⟩ := orders hd
  obtain ⟨X,hX⟩ := eventually_atTop.mp (log_small R hd)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (sqrt_small hd)
  refine ⟨2048+Y+R^2+⌈X⌉₊,?_⟩
  intro T hT t hs
  have hS : 2048 ≤ (scale t T) := le_trans (by exact_mod_cast
    (show 2048 ≤ 2048+Y+R^2+⌈X⌉₊ by omega)) hs
  have h1 : X ≤ scale t T := (Nat.le_ceil X).trans (le_trans (by
    exact_mod_cast (show ⌈X⌉₊ ≤ 2048+Y+R^2+⌈X⌉₊ by omega)) hs)
  have hh := end_bound (by omega : 2048 ≤ T) (show 1 ≤ scale t T by linarith)
  have ht : 1 ≤ t := by
    by_contra! h
    simp [scale,show t=0 by omega] at hS
    norm_num at hS
  obtain ⟨A,hN,hmin⟩ := allocate ht (by omega : 1 ≤ T) hh.1
  have hn : (A.N:ℝ) ≤ 32*scale t T := le_trans (Nat.cast_le.mpr hN) hh.2
  have hn0 := A.large
  have h2 := scale_square A.positive t
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast A.positive
  have h3 : scale t T ^ 2 ≤ t := by nlinarith [sq_nonneg (scale t T)]
  have h4 : (A.N:ℝ)^2 ≤ 1024*(t:ℝ) := by
    have : (A.N:ℝ)^2 ≤ (32*scale t T)^2 := by gcongr
    linarith
  have hi := hY T (by omega)
  have hj := hX _ h1
  have hk := log_le_log (by positivity : (0:ℝ)<A.N) hn
  have hl := mul_le_mul (show 52+3*√T+2*δ*T ≤ 3*δ*T by linarith) hn
    (Nat.cast_nonneg A.N) (by positivity)
  have hm := mul_le_mul_of_nonneg_left
    (show 3+log A.N+R ≤ δ*scale t T by linarith) (show 0 ≤ 2*(T:ℝ) by positivity)
  have hc := A.finite_saving hd (hR T (by omega))
  rw [← scale_eq] at hc
  have hb : (A.length:ℝ) ≤ 8/3*t-(8*√6/(3*π)-98*δ)*(scale t T*T) := by linarith
  have h5 : scale t T*T ≤ t := by
    rw [← h2]
    gcongr
    nlinarith
  have h6 : 98*δ ≤ 1 := by linarith [show δ ≤ 1/100 from min_le_right _ _]
  have h7 : 98*δ ≤ ε := by linarith [show δ ≤ ε/100 from min_le_left _ _]
  have h8 : 0 ≤ scale t T * T := by unfold scale; positivity
  have h9 : (A.length:ℝ) ≤ 4*t := by
    linarith [mul_le_mul_of_nonneg_right h6 h8,
      mul_nonneg (show 0 ≤ 8*√6/(3*π) by positivity) h8,Nat.cast_nonneg (α := ℝ) t]
  refine ⟨A,hmin,by exact_mod_cast h4,by exact_mod_cast h9,?_⟩
  rw [← scale_eq]
  linarith [mul_le_mul_of_nonneg_right h7 h8]

end InfoTheory.PaperProofs.SymbolPairFCC.ET
end
