module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Facets
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Weighted totient asymptotic by Möbius inversion. We need just
one triangularly smoothed sum because the last period can carry a
fractional mass in the LP. -/
open Finset Filter Real ArithmeticFunction
open scoped Moebius Topology
namespace InfoTheory.PaperProofs.SymbolPairFCC

def mob (d : ℕ) : ℝ := μ d / (d:ℝ)^2

theorem mob_sum : HasSum mob (6/π^2) := by
  have hh : 1 < (2:ℂ).re := by norm_num
  have he (f : ℕ → ℝ) :
      LSeries (fun i => (f i:ℂ)) 2 = ↑(∑' i, f i/(i:ℝ)^2) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · simp [LSeries.term, hi, Complex.cpow_ofNat]
  have hs := LSeries_one_mul_Lseries_moebius hh
  rw [show (1 : ℕ → ℂ) = fun _ => ((1:ℝ):ℂ) by ext; simp,
      he (fun _ => 1),show (fun i => (μ i:ℂ)) = fun i => ((μ i:ℝ):ℂ) by ext; simp, he (fun i => (μ i:ℝ)),hasSum_zeta_two.tsum_eq] at hs
  have ht : π^2/6 * (∑' i, mob i) = 1 := by
    apply Complex.ofReal_injective
    simpa [mob] using hs
  have hz : Summable mob := by
    apply Complex.summable_ofReal.mp
    apply (LSeriesSummable_moebius_iff.mpr hh).congr
    intro i
    by_cases hi : i = 0
    · simp [hi,mob]
    · simp [LSeries.term, hi,mob,Complex.cpow_ofNat]
  have heq : (∑' i, mob i) = 6/π^2 := by
    apply (eq_div_iff (by positivity : π^2 ≠ 0)).2
    linarith
  rw [← heq]
  exact hz.hasSum

theorem mob_abs (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := d))

theorem partial_mob {N : ℕ} (hN : 0 < N) :
    6/π^2 ≤ (∑ i ∈ Icc 1 N, mob i) + 1/N := by
  have he : Icc 0 N = insert 0 (Icc 1 N) :=
    (insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)).symm
  have hbase : ∑ i ∈ range (N+1), mob i = ∑ i ∈ Icc 1 N, mob i := by
    rw [range_eq_Ico, Ico_add_one_right_eq_Icc,he, sum_insert (by simp)]
    simp [mob]
  have haux (n : ℕ) (hn : N ≤ n) :
      ∑ i ∈ range (n+1), mob i + 1/(n:ℝ) ≤ (∑ i ∈ Icc 1 N, mob i) + 1/N := by
    induction n, hn using Nat.le_induction with
    | base => rw [hbase]
    | succ n hn ih =>
      have h : 0 < (n:ℝ) := by exact_mod_cast hN.trans_le hn
      have h1 : mob (n+1) ≤ 1/(n:ℝ) - 1/(n+1:ℝ) := by
        unfold mob
        push_cast
        have h2 := (le_abs_self _).trans (mob_abs (n+1))
        field_simp
        nlinarith
      rw [sum_range_succ]
      push_cast
      linarith
  apply le_of_tendsto mob_sum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  obtain _ | n := m
  · omega
  exact (le_add_of_nonneg_right (by positivity)).trans (haux n (by omega))

theorem divisor_flip (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, g x.1 x.2 =
    ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N/d), g d k := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun ⟨_,x⟩ _ => ⟨x.1,x.2⟩) (fun ⟨d,k⟩ _ => ⟨d*k,d,k⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,d,k⟩ h
    simp only [mem_sigma, mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨_,hu⟩,he,hn⟩ := h
    subst n
    have hd : 0 < d := Nat.pos_of_ne_zero (fun e => hn (by simp [e]))
    have hk : 0 < k := Nat.pos_of_ne_zero (fun e => hn (by simp [e]))
    exact ⟨⟨hd,(Nat.le_mul_of_pos_right d hk).trans hu⟩,hk,(Nat.le_div_iff_mul_le hd).2
      (by rw [Nat.mul_comm];exact hu)⟩
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    have hp := Nat.mul_pos h.1.1 h.2.1
    exact ⟨⟨hp,by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le h.1.1).1 h.2.2⟩,trivial,hp.ne'⟩
  · rintro ⟨n,d,k⟩ h
    simp only [mem_sigma,Nat.mem_divisorsAntidiagonal] at h
    simp [h.2.1]
  · intros; rfl
  · intros; rfl

theorem triangular (N : ℕ) :
    ∑ n ∈ Icc 1 N, (Nat.totient n:ℝ)*((N:ℝ)/n-1) =
    ∑ d ∈ Icc 1 N, (μ d:ℝ)*∑ k ∈ Icc 1 (N/d), ((N:ℝ)/d-k) := by
  have hi := (sum_eq_iff_sum_smul_moebius_eq (f := fun i => (Nat.totient i:ℝ))
    (g := fun i => (i:ℝ))).mp (fun n _ => by exact_mod_cast Nat.sum_totient n)
  simp_rw [Finset.mul_sum]
  rw [← divisor_flip N (fun d k => (μ d:ℝ)*((N:ℝ)/d-k))]
  apply sum_congr rfl
  intro n hn
  rw [← hi n (mem_Icc.mp hn).1,Finset.sum_mul]
  apply sum_congr rfl
  rintro ⟨d,k⟩ h
  obtain ⟨he,hh⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change d*k=n at he
  subst n
  have hd : d ≠ 0 := fun e => hh (by simp [e])
  have hk : k ≠ 0 := fun e => hh (by simp [e])
  simp only [zsmul_eq_mul, Nat.cast_mul]
  field_simp


theorem inner_bound (N d : ℕ) (hd : 0 < d) :
    (N:ℝ)^2/2 * mob d - N*(d:ℝ)⁻¹ ≤ (μ d:ℝ)*∑ k ∈ Icc 1 (N/d), ((N:ℝ)/d-k) := by
  have hs (t : ℕ) : ∑ k ∈ Icc 1 t, ((N:ℝ)/d-k) =
      t*((N:ℝ)/d) - t*((t:ℝ)+1)/2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  let x := (N:ℝ)/d
  let t := ((N/d : ℕ):ℝ)
  have hx : t ≤ x := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < d)).2
    unfold t
    exact_mod_cast Nat.div_mul_le_self N d
  have hy : x ≤ t + 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).2
    unfold t
    have hh : N ≤ (N/d + 1)*d := by rw [add_mul,one_mul];exact (Nat.lt_div_mul_add hd).le
    exact_mod_cast hh
  have ht : 0 ≤ t := by unfold t; positivity
  have he : |x^2/2 - (t*x - t*(t+1)/2)| ≤ x := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (x-t)]
    · nlinarith
  have hm : (μ d:ℝ)*(x^2/2 - (t*x-t*(t+1)/2)) ≤ x := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (mob_abs d) he (abs_nonneg _) zero_le_one).trans (by simp)
  rw [hs,show (N:ℝ)^2/2 * mob d = (μ d:ℝ)*(x^2/2) by
    unfold mob x
    ring,← div_eq_mul_inv]
  change (μ d:ℝ)*(x^2/2)-x ≤ (μ d:ℝ)*(t*x-t*(t+1)/2)
  linarith

theorem harmonic_bound (N : ℕ) :
    ∑ i ∈ Icc 1 N, (i:ℝ)⁻¹ ≤ 1 + Real.log N := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log N

theorem triangular_bound {N : ℕ} (hN : 0 < N) :
    3/π^2*N^2 - N*(2+Real.log N) ≤ ∑ n ∈ Icc 1 N, (Nat.totient n:ℝ)*((N:ℝ)/n-1) := by
  rw [triangular]
  apply le_trans _ (sum_le_sum (s := Icc 1 N) fun d hd => inner_bound N d (mem_Icc.mp hd).1)
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (partial_mob hN) (show 0 ≤ (N:ℝ)^2/2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (harmonic_bound N) (Nat.cast_nonneg (α := ℝ) N)
  have h3 : (N:ℝ)^2/2 * (1/N) = N/2 := by field_simp
  ring_nf at h1 h2 h3 ⊢
  linarith [Nat.cast_nonneg (α := ℝ) N]

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Random permutations of the balanced four-part partition give
periodic circulations with a common off-diagonal disagreement. -/
open Finset SimpleGraph
namespace InfoTheory.PaperProofs.SymbolPairFCC

variable {n H : ℕ}

def tint {n : ℕ} (i : Fin n) := color (i.val%4)
def beta (n : ℕ) := 2*(turanNumber n 4:ℝ) / (n*(n-1:ℝ))
def factor (n : ℕ) := 4/3*(1-1/(n:ℝ)+2/(n:ℝ)^2)

theorem turan_exact (n : ℕ) :
    3*n^2 = 8*turanNumber n 4 + n%4*(4-n%4) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [turanNumber_eq,Nat.choose_two_right]
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 4 := ⟨n-4,by omega⟩
    rw [turanNumber_add, Nat.add_mod_right]
    norm_num [Nat.choose_two_right]
    nlinarith [ih k (by omega)]

theorem tint_count (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, disagreement (tint i) (tint j) =
      2*(turanNumber n 4:ℝ) := by
  have he : ∑ i : Fin n, ∑ j : Fin n,
      (if i.val%4 ≠ j.val%4 then (1:ℕ) else 0) = 2*turanNumber n 4 := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp_rw [degree,neighborFinset_eq_filter,card_filter,turanGraph_adj]
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_mul,← he]
  push_cast
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold disagreement tint color
  simp only [Prod.mk.injEq,decide_eq_decide]
  split <;> split <;> norm_num
  all_goals omega

theorem average_pair (i j : Fin n) (hij : i ≠ j) (u v : Fin n) (huv : u ≠ v)
    (g : Fin n → Fin n → ℝ) :
    ∑ e : Equiv.Perm (Fin n), g (e i) (e j) =
      ∑ e : Equiv.Perm (Fin n), g (e u) (e v) := by
  let e := Equiv.swap i u
  have hi : e i = u := Equiv.swap_apply_left i u
  have hj : u ≠ e j := hi ▸ e.injective.ne hij
  let p := e.trans (Equiv.swap (e j) v)
  have hp : p i = u := by simp only [p,Equiv.trans_apply,hi,Equiv.swap_apply_of_ne_of_ne hj huv]
  have hq : p j = v := by simp [p]
  have ht := Function.Bijective.sum_comp (Group.mulRight_bijective p)
    (fun f : Equiv.Perm (Fin n) => g (f i) (f j))
  simpa only [Equiv.Perm.mul_apply,hp,hq] using ht.symm

theorem beta_average (hn : 2 ≤ n) (i j : Fin n) (h : i ≠ j) :
    ∑ e : Equiv.Perm (Fin n), disagreement (tint (e i)) (tint (e j)) =
      (Fintype.card (Equiv.Perm (Fin n)):ℝ)*beta n := by
  let g (x y : Fin n) := disagreement (tint x) (tint y)
  let S := ∑ e : Equiv.Perm (Fin n), g (e i) (e j)
  have hh (u v : Fin n) : ∑ e : Equiv.Perm (Fin n), g (e u) (e v) =
      if u = v then 0 else S := by
    split
    · subst v; simp [g,disagreement]
    · exact average_pair u v (by assumption) i j h g
  have hk (u : Fin n) : ∑ v : Fin n, (if u=v then 0 else S) = (n-1:ℝ)*S := by
    have ht (v : Fin n) : (if u=v then (0:ℝ) else S) = S - (if u=v then S else 0) :=
      by split <;> simp
    simp_rw [ht]
    rw [sum_sub_distrib]
    simp [sub_mul]
  have ht (e : Equiv.Perm (Fin n)) :
      ∑ u, ∑ v, g (e u) (e v) = 2*(turanNumber n 4:ℝ) := by
    simp_rw [fun u => Equiv.sum_comp e (g (e u))]
    rw [Equiv.sum_comp e (fun u => ∑ v, g u v)]
    exact tint_count n
  have hsum : (Fintype.card (Equiv.Perm (Fin n)):ℝ) * (2*turanNumber n 4) =
      (n:ℝ)*((n-1:ℝ)*S) := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const,← show _ = _ from funext ht]
    rw [sum_comm]
    have he (u : Fin n) : (∑ e : Equiv.Perm (Fin n), ∑ v, g (e u) (e v)) = (n-1:ℝ)*S := by
      rw [sum_comm]
      simp_rw [hh]
      exact hk u
    simp_rw [he]
    simp
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  change S = _
  rw [beta,← mul_div_assoc]
  apply (eq_div_iff (mul_ne_zero (by linarith) (by linarith))).2
  linarith

theorem factor_bounds (hn : 2 ≤ n) :
    0 ≤ factor n ∧ 1 ≤ factor n*beta n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (0:ℝ) < n-1 := by linarith
  have hh : 3*(n:ℝ)^2 ≤ 8*(turanNumber n 4:ℝ)+4 := by
    have he := turan_exact n
    have hb : n%4*(4-n%4) ≤ 4 := by
      have h : n%4 < 4 := Nat.mod_lt _ (by decide)
      generalize n%4 = r at *
      interval_cases r <;> decide
    exact_mod_cast (he.le.trans (Nat.add_le_add_left hb _))
  have hp : 0 ≤ (n:ℝ)^2-n+2 := by nlinarith
  unfold factor beta
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh hp]

def blend {I : Type} (S : Finset I) (d : I → ℝ) (m : I → Flow H) : Flow H :=
  fun w => ∑ i ∈ S, d i * m i w

theorem eval_blend {I : Type} (S : Finset I) (d : I → ℝ) (m : I → Flow H) (g : Windows H → ℝ) :
    value (blend S d m) g = ∑ i ∈ S, d i * value (m i) g := by
  simp only [blend, value, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact sum_comm

theorem balanced_blend {I : Type} (S : Finset I) {d : I → ℝ} {m : I → Flow H}
    (hd : ∀ i ∈ S, 0 ≤ d i) (hm : ∀ i ∈ S, Circulation (m i)) :
    Circulation (blend S d m) := by
  refine ⟨fun w => sum_nonneg (fun i hi => mul_nonneg (hd i hi) ((hm i hi).1 w)),?_⟩
  intro g
  rw [eval_blend,eval_blend]
  exact sum_congr rfl fun i hi => by rw [(hm i hi).2 g]

theorem periodic_unit (hn : 2 ≤ n) (H : ℕ) :
    ∃ m : Flow H, Circulation m ∧ value m (fun _ => 1) = factor n ∧
      ∀ h ≤ H, ∀ a b, (if n ∣ h then (0:ℝ) else 1) ≤
        value m (fun w => point w h a b) := by
  let pos (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt _ (by omega)⟩
  let phase (e : Equiv.Perm (Fin n)) : Phase := fun i _ => tint (e (pos i))
  let P := Fintype.card (Equiv.Perm (Fin n))
  let d := factor n/((P:ℝ)*n)
  have hn0 : 0 < n := by omega
  have hp : 0 < P := Fintype.card_pos
  have hd : 0 ≤ d := div_nonneg (factor_bounds hn).1 (by positivity)
  let m := blend univ (fun _ => d) (fun e => orbit (phase e) n H)
  have hc : Circulation m := by
    apply balanced_blend _ (fun i _ => hd)
    intro e _
    apply orbit_balanced
    intro i; simp [phase,pos]
  refine ⟨m,hc,?_,?_⟩
  · simp [m,eval_blend,eval_orbit,d]
    field_simp
    exact mul_comm (P:ℝ) _
  intro h hh a b
  split
  · unfold value
    apply sum_nonneg
    intro w _
    apply mul_nonneg (hc.1 w)
    simp only [point, disagreement]
    split <;> norm_num
  next hnd =>
    have he (i : ℕ) : pos i ≠ pos (i+h) := by
      intro e
      have hh' : i + 0 ≡ i+h [MOD n] := congrArg Fin.val e
      exact hnd (Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_iff_left rfl).mp hh').symm)
    apply (factor_bounds hn).2.trans
    apply le_of_eq
    simp only [m,eval_blend,eval_orbit,point,window,Fin.val_zero,Nat.add_zero,
      min_eq_left hh,phase]
    rw [← Finset.mul_sum,sum_comm]
    simp_rw [fun i => beta_average hn _ _ (he i)]
    rw [sum_const,card_range,nsmul_eq_mul]
    change _ = d * (n*((P:ℝ)*beta n))
    unfold d
    field_simp

theorem divisor_budget {x : ℝ} {N h : ℕ} {w : ℕ → ℝ} (hx : 0 ≤ x) (hh : 1 ≤ h)
    (hw : ∀ n ∈ Icc 2 N, w n ≤ x * Nat.totient n) :
    ∑ n ∈ Icc 2 N, (if n ∣ h then w n else 0) ≤ x*((h:ℝ)-1) := by
  have h1 : 1 ∈ h.divisors := Nat.mem_divisors.mpr ⟨one_dvd h,by omega⟩
  have he : (∑ n ∈ h.divisors.erase 1, (Nat.totient n:ℝ)) = h-1 := by
    rw [eq_sub_iff_add_eq]
    have he' := sum_erase_add h.divisors Nat.totient h1
    rw [Nat.sum_totient, Nat.totient_one] at he'
    exact_mod_cast he'
  rw [← sum_filter,← he, Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun i => x * Nat.totient i) (s := (Icc 2 N).filter (fun n => n ∣ h)) ?_ (fun _ _ _ => by positivity))
  · apply sum_le_sum
    intro n hn
    exact hw n (mem_filter.mp hn).1
  intro n hn
  obtain ⟨hm,hd⟩ := mem_filter.mp hn
  have := (mem_Icc.mp hm).1
  exact mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨hd,by omega⟩⟩

theorem periodic_upper {x : ℝ} {N : ℕ} {w : ℕ → ℝ} (hx : 0 < x)
    (hw : ∀ n ∈ Icc 2 N, 0 ≤ w n ∧ w n ≤ x * Nat.totient n)
    (ht : ∑ n ∈ Icc 2 N, w n = 2) :
    cp x ≤ ∑ n ∈ Icc 2 N, w n*factor n := by
  let H := ⌊2/x⌋₊+1
  have hm (n : ℕ) : ∃ m : Flow H, n ∈ Icc 2 N → Circulation m ∧
      value m (fun _ => 1) = factor n ∧ ∀ h ≤ H, ∀ a b,
      (if n ∣ h then (0:ℝ) else 1) ≤ value m (fun t => point t h a b) := by
    by_cases hn : n ∈ Icc 2 N
    · obtain ⟨m,h⟩ := periodic_unit (mem_Icc.mp hn).1 H
      exact ⟨m,fun _ => h⟩
    · exact ⟨fun _ => 0,fun h => (hn h).elim⟩
  choose m hm using hm
  refine optimal ⟨blend (Icc 2 N) w m,
    ⟨balanced_blend _ (fun i hi => (hw i hi).1) (fun i hi => (hm i hi).1),?_⟩,?_⟩
  · intro h hh hh' a b
    have hb := divisor_budget hx.le hh (fun n hn => (hw n hn).2)
    have he : (h:ℝ)-1 ≤ lag h a b := by
      cases a <;> cases b <;> norm_num [lag,bit]; linarith
    have hh'' := mul_le_mul_of_nonneg_left he hx.le
    rw [eval_blend]
    apply le_trans (b := ∑ n ∈ Icc 2 N, (w n - (if n ∣ h then w n else 0)))
    · rw [sum_sub_distrib,ht]
      linarith
    apply sum_le_sum
    intro n hn
    apply le_trans _ (mul_le_mul_of_nonneg_left ((hm n hn).2.2 h hh' a b) (hw n hn).1)
    split <;> simp
  · rw [eval_blend]
    exact le_of_eq (sum_congr rfl fun n hn => by rw [(hm n hn).2.1])

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Euler–totient second order term. Fill the divisor budget through
period N−1 and use a partial last period. This avoids inverting the
asymptotic expansion and yields a uniform explicit error constant. -/
open Finset Filter Real
open scoped Topology
namespace InfoTheory.PaperProofs.SymbolPairFCC

variable {x : ℝ} {N : ℕ} {w : ℕ → ℝ}

structure Filled (x : ℝ) (N : ℕ) (w : ℕ → ℝ) : Prop where
  hn : 2 ≤ N
  budget : ∀ n ∈ Icc 2 N, 0 ≤ w n ∧ w n ≤ x * Nat.totient n
  total : ∑ n ∈ Icc 2 N, w n = 2
  saturated : ∀ n ∈ Icc 2 N, n ≠ N → w n = x * Nat.totient n
  size : x*(N-2:ℝ) ≤ 2

theorem fill_periods (hx : 0 < x) : ∃ N w, Filled x N w := by
  let S (n : ℕ) := ∑ i ∈ Icc 2 n, x * Nat.totient i
  have hS (n : ℕ) : x*(n:ℝ) ≤ S (n+1) := by
    have h := sum_le_sum (s := Icc 2 (n+1)) (f := fun _ => x)
      (g := fun i => x * Nat.totient i) (fun i hi => by
        have hp : 1 ≤ Nat.totient i := Nat.totient_pos.mpr (by have := (mem_Icc.mp hi).1; omega)
        exact le_mul_of_one_le_right hx.le (by exact_mod_cast hp))
    rw [sum_const,Nat.card_Icc,show n+1+1-2=n by omega,nsmul_eq_mul,mul_comm] at h
    exact h
  have hh : ∃ n, 2 ≤ S n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (2/x)
    exact ⟨n+1,((div_lt_iff₀ hx).mp hn).le.trans (by rw [mul_comm]; exact hS n)⟩
  let N := Nat.find hh
  have hn : 2 ≤ S N := Nat.find_spec hh
  have hn' : 2 ≤ N := by
    by_contra! ha
    simp [S,Icc_eq_empty_of_lt ha] at hn
    norm_num at hn
  have hp : S (N-1) < 2 := lt_of_not_ge (Nat.find_min hh (show N-1 < N by omega))
  have he : S N = S (N-1) + x*Nat.totient N := by
    unfold S
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ N by omega),sum_Icc_succ_top (by omega)]
    rw [Nat.sub_add_cancel (show 1 ≤ N by omega)]
  let w (n : ℕ) := if n=N then 2-S (N-1) else x*Nat.totient n
  refine ⟨N,w,hn',?_,?_,?_,?_⟩
  · intro n _
    unfold w
    split
    · subst n; constructor <;> linarith
    · exact ⟨by positivity,le_rfl⟩
  · have hh' : ∑ n ∈ Icc 2 (N-1), w n = S (N-1) := by
      exact sum_congr rfl fun i hi => ite_eq_right (by have := (mem_Icc.mp hi).2; omega)
    rw [← Nat.sub_add_cancel (show 1 ≤ N by omega),sum_Icc_succ_top (by omega),hh',
        Nat.sub_add_cancel (show 1 ≤ N by omega)]
    simp [w]
  · exact fun n _ he => ite_eq_right he
  · have h := hS (N-2)
    rw [show N-2+1 = N-1 by omega,Nat.cast_sub hn'] at h
    norm_num at h
    exact h.trans hp.le

theorem accrual (h : Filled x N w) (hx : 0 < x) :
    2/(N:ℝ) + 3/π^2*x*N - x*(3 + log N) ≤ ∑ n ∈ Icc 2 N, w n/n := by
  have hn := h.hn
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : ∑ n ∈ Icc 2 N, w n*((N:ℝ)/n-1) =
      x*∑ n ∈ Icc 2 N, (Nat.totient n:ℝ)*((N:ℝ)/n-1) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro n hn'
    by_cases e : n=N
    · subst n; simp [hN.ne']
    rw [h.saturated n hn' e,mul_assoc]
  have he' (n : ℕ) : w n*((N:ℝ)/n-1) = N*(w n/n)-w n := by ring
  simp_rw [he'] at he
  rw [sum_sub_distrib,← Finset.mul_sum,h.total] at he
  have ht := triangular_bound (N := N) (by omega)
  rw [← insert_Icc_add_one_left_eq_Icc (show 1 ≤ N by omega),sum_insert (by simp)] at ht
  norm_num at ht
  have hb := mul_le_mul_of_nonneg_left ht hx.le
  apply le_of_mul_le_mul_left _ hN
  have he'' : (N:ℝ)*(2/N) = 2 := by field_simp
  ring_nf at he he'' hb ⊢
  linarith

theorem losses (h : Filled x N w) (hx : 0 < x) :
    ∑ n ∈ Icc 2 N, w n/(n:ℝ)^2 ≤ x*(1 + log N) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_bound N) hx.le)
  rw [Finset.mul_sum]
  apply le_trans (b := ∑ i ∈ Icc 2 N, x*(i:ℝ)⁻¹)
  · refine sum_le_sum fun n hn => ?_
    have hn' : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have hh := (h.budget n hn).2.trans (mul_le_mul_of_nonneg_left
      (show (Nat.totient n:ℝ) ≤ n by exact_mod_cast Nat.totient_le n) hx.le)
    field_simp
    simpa [mul_comm] using hh
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => by
    simp only [mem_Icc] at hi ⊢; omega) (fun _ _ _ => by positivity)

theorem tune (hx : 0 < x) (hN : 0 < N) :
    2*√6/π*√x ≤ 2/(N:ℝ) + 3/π^2*x*N := by
  have he : √6^2 = 6 := sq_sqrt (by norm_num)
  have h := sq_nonneg (√6*√x*N - 2*π)
  rw [sub_sq,mul_pow,mul_pow,he,sq_sqrt hx.le] at h
  field_simp
  linarith

theorem et_upper (hx : 0 < x) (hx' : x ≤ 1/10) :
    cp x ≤ 8/3 - 8*√6/(3*π)*√x + 16*x*log (1/x) := by
  obtain ⟨N,w,h⟩ := fill_periods hx
  have hn := h.hn
  have hN : 0 < N := by omega
  have hl : 1 ≤ log (1/x) := by
    rw [← exp_le_exp,exp_log (by positivity),le_div_iff₀ hx]
    nlinarith [exp_one_lt_d9]
  have hs : log N ≤ 2*log (1/x) := by
    have h1 : (N:ℝ) ≤ (1/x)^2 := by
      have h2 : x*N ≤ 3 := by linarith [h.size]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h2 hx.le]
    have h2 := log_le_log (by positivity) h1
    rw [log_pow] at h2
    norm_num only [Nat.cast_ofNat] at h2
    exact h2
  have he (n : ℕ) : w n*factor n =
      4/3*(w n - w n/n + 2*(w n/(n:ℝ)^2)) := by unfold factor; ring
  have hu := periodic_upper hx h.budget h.total
  simp_rw [he] at hu
  rw [← Finset.mul_sum,sum_add_distrib,sum_sub_distrib,h.total,← Finset.mul_sum] at hu
  have hb := accrual h hx
  have ht := tune hx hN
  have hc := losses h hx
  have hh := mul_le_mul_of_nonneg_left hs hx.le
  have hh' := mul_le_mul_of_nonneg_left hl hx.le
  ring_nf at hu hb ht hc hh hh' ⊢
  linarith

def saving (x : ℝ) := (8/3 - cp x)/√x

theorem second_order :
    2.079191 < 8*√6/(3*π) ∧
    8*√6/(3*π) ≤ liminf saving (𝓝[>] 0) ∧
    liminf saving (𝓝[>] 0) ≤ limsup saving (𝓝[>] 0) ∧
    limsup saving (𝓝[>] 0) ≤ 2*π/3 ∧ 2*π/3 < 2.094396 := by
  let lo (x : ℝ) := 8*√6/(3*π) + 16*(log x * √x)
  let hi (x : ℝ) := 2*π/3 + √x
  have hlo : Tendsto lo (𝓝[>] 0) (𝓝 (8*√6/(3*π))) := by
    have ht := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)
    simpa [lo,Real.sqrt_eq_rpow] using ((ht.const_mul 16).const_add (8*√6/(3*π)))
  have hhi : Tendsto hi (𝓝[>] 0) (𝓝 (2*π/3)) := by
    simpa [hi] using ((tendsto_nhdsWithin_of_tendsto_nhds (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)
      (s := Set.Ioi (0:ℝ))).sqrt.const_add (2*π/3))
  have hl : lo ≤ᶠ[𝓝[>] 0] saving := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/10 by norm_num))] with x hx hx'
    change 0 < x at hx
    have hu := et_upper hx (le_of_lt hx')
    rw [one_div,log_inv] at hu
    unfold saving lo
    rw [le_div_iff₀ (by positivity : 0 < √x),add_mul,mul_assoc,mul_assoc,Real.mul_self_sqrt hx.le]
    linarith
  have hu : saving ≤ᶠ[𝓝[>] 0] hi := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    unfold saving hi
    rw [div_le_iff₀ (by positivity : 0 < √x),add_mul,Real.mul_self_sqrt hx.le]
    linarith [cp_cosine hx]
  have hb := hlo.isBoundedUnder_ge.mono_ge hl
  have ha := hhi.isBoundedUnder_le.mono_le hu
  refine ⟨?_,?_,liminf_le_limsup ha hb,?_,by linarith [pi_lt_d6]⟩
  · rw [lt_div_iff₀ (by positivity)]
    have hs : 2.4494897 < √6 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith [pi_lt_d6]
  · exact hlo.liminf_eq.symm.le.trans (liminf_le_liminf hl hlo.isBoundedUnder_ge
      ha.isCoboundedUnder_ge)
  · exact (limsup_le_limsup hu hb.isCoboundedUnder_le hhi.isBoundedUnder_le).trans
      hhi.limsup_eq.le

end InfoTheory.PaperProofs.SymbolPairFCC
end
