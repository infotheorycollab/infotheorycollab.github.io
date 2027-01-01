module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.NumberTheory.Niven
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

@[expose] public section

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset Module Real
open scoped Classical

variable {n k g : ℕ} {J X F K V : Type*} [AddCommGroup J] [Field F] [Field K]
variable [AddCommGroup V] [Module K V]

/-- Standard evaluation-space inputs: for the given degree and rational
class b, weak approximation gives a disjoint representative. Riemann–Roch
gives the dimension. Vanishing on S makes the residual class effective. -/
structure Evaluations (F : Type*) [Field F] (k : ℕ) (x : Fin n → J)
    (rational theta : Set J) where
  space : J → Submodule F (Fin n → F)
  rank : ∀ b ∈ rational, finrank F (space b) = k
  vanish : ∀ b ∈ rational, ∀ v ∈ space b, v ≠ 0 →
    ∀ s : Finset (Fin n), s.card = k → (∀ i ∈ s, v i = 0) → b - ∑ i ∈ s, x i ∈ theta

def MeetsSingleton (C : Submodule F (Fin n → F)) (k : ℕ) : Prop :=
  finrank F C = k ∧ ∀ v ∈ C, v ≠ 0 → n-k+1 ≤ (univ.filter fun i => v i ≠ 0).card

lemma meets_of_avoids {x : Fin n → J} {rat θ : Set J} (A : Evaluations F k x rat θ)
    (hk : k ≤ n) {b : J} (hb : b ∈ rat)
    (h : ∀ s : Finset (Fin n), s.card = k → b - ∑ i ∈ s, x i ∉ θ) :
    MeetsSingleton (A.space b) k := by
  refine ⟨A.rank b hb, ?_⟩
  intro v hv hv'
  have hcard : (univ.filter fun i => v i = 0).card < k := by
    by_contra! he
    obtain ⟨s,hs,he'⟩ := exists_subset_card_eq he
    exact h s he' (A.vanish b hb v hv hv' s he' (fun i hi => (mem_filter.mp (hs hi)).2))
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => v i = 0)
  rw [card_univ, Fintype.card_fin] at hc
  change n-k+1 ≤ (univ.filter fun i => ¬ v i = 0).card
  omega

def effectiveClasses (g : ℕ) (j : X → J) : Set J :=
  {c | ∃ E : Multiset X, E.card = g-1 ∧ (E.map j).sum = c}

/-- Inputs on geometric points and functions. j is the Abel map at infinity,
φ the Frobenius on the Jacobian, τ the twisted Frobenius on the curve.
The spaces low and rr q represent L((2g-4)∞) and L(q+(2g-3)∞).
Only the classical dimension, valuation and divisor identities are used. -/
structure Hyperelliptic (X J K V : Type*) [AddCommGroup J] [Field K] [AddCommGroup V]
    [Module K V] (g : ℕ) where
  j : X → J
  infinity : X
  atInfinity : j infinity = 0
  inv : X → X
  fixes : inv infinity = infinity
  involution : Function.Involutive inv
  tau : X → X
  injective : Function.Injective tau
  commute : ∀ x, tau (inv x) = inv (tau x)
  phi : J →+ J
  twisted : ∀ x, j (tau x) = -phi (j x)
  lang : Function.Surjective (fun b => b - phi b)
  valuation : V → X → ℤ
  low : Submodule K V
  rr : X → Submodule K V
  finiteRR : ∀ q, FiniteDimensional K (rr q)
  inclusion : ∀ q, low ≤ rr q
  polynomials : g-1 ≤ finrank K low
  riemannRoch : ∀ q, q ≠ infinity → finrank K (rr q) ≤ g-1
  invariant : ∀ f ∈ low, f ≠ 0 → ∀ x, valuation f (inv x) = valuation f x
  principal : ∀ (q : X) (E : Multiset X), E.card = 2*g-2 → (E.map j).sum = j q →
    ∃ f ∈ rr q, f ≠ 0 ∧ ∀ x, x ≠ infinity →
      (E.count x : ℤ) = (if x=q then 1 else 0) + valuation f x

namespace Hyperelliptic

variable (D : Hyperelliptic X J K V g)

lemma twisted_sum (E : Multiset X) :
    ((E.map D.tau).map D.j).sum = -D.phi (E.map D.j).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih => simp only [Multiset.map_cons, Multiset.sum_cons, D.twisted, ih, map_add]; abel

lemma double_count (E : Multiset X) {x : X} (hx : D.tau x = x) :
    ((E + E.map D.tau).count x : ℤ) = 2*(E.count x : ℤ) := by
  have hc := Multiset.count_map_eq_count' D.tau E D.injective x
  rw [hx] at hc
  rw [Multiset.count_add, hc, Nat.cast_add, two_mul]

/-- Parity obstruction: the two fixed-point multiplicities cannot differ by one. -/
lemma no_residual (hg : 2 ≤ g) {q : X} (hq : D.tau q = q) (hneq : D.inv q ≠ q)
    (E : Multiset X) (hE : E.card = g-1) :
    (E.map D.j).sum - D.phi (E.map D.j).sum ≠ D.j q := by
  intro he
  have hqi : q ≠ D.infinity := by rintro rfl; exact hneq D.fixes
  have hi : D.inv q ≠ D.infinity := fun h => hqi (D.involution.injective (h.trans D.fixes.symm))
  have hti : D.tau (D.inv q) = D.inv q := by rw [D.commute, hq]
  let Z := E + E.map D.tau
  have hZ : Z.card = 2*g-2 := by
    unfold Z
    rw [Multiset.card_add, Multiset.card_map, hE]
    omega
  have hj : (Z.map D.j).sum = D.j q := by
    unfold Z
    rw [Multiset.map_add, Multiset.sum_add, D.twisted_sum, ← sub_eq_add_neg]
    exact he
  obtain ⟨f,hf,hf0,hv⟩ := D.principal q Z hZ hj
  let : FiniteDimensional K (D.rr q) := D.finiteRR q
  have hs := Submodule.eq_of_le_of_finrank_le (D.inclusion q)
    ((D.riemannRoch q hqi).trans D.polynomials)
  have hinv := D.invariant f (hs.symm ▸ hf) hf0 q
  have h1 := hv q hqi
  have h2 := hv (D.inv q) hi
  rw [ite_eq_left rfl, D.double_count E hq] at h1
  rw [ite_eq_right hneq, D.double_count E hti, hinv] at h2
  omega

/-- Theorem 3, finite version of the construction. -/
theorem square_code (hg : 2 ≤ g) {q : X} (hq : D.tau q = q) (hneq : D.inv q ≠ q)
    {x : Fin n → J} (hx : ∀ i, D.phi (x i) = x i)
    (A : Evaluations F k x {b | D.phi (D.phi b) = b} (effectiveClasses g D.j))
    (hk : k ≤ n) : ∃ b, D.phi (D.phi b) = b ∧ MeetsSingleton (A.space b) k := by
  obtain ⟨b,hb⟩ := D.lang (D.j q)
  change b - D.phi b = D.j q at hb
  have hc := D.twisted q
  rw [hq, ← hb, map_sub] at hc
  have hr : D.phi (D.phi b) = b := by
    rw [neg_sub] at hc
    exact sub_left_inj.mp hc.symm
  refine ⟨b,hr,meets_of_avoids A hk hr ?_⟩
  rintro s _ ⟨E,hE,hj⟩
  apply D.no_residual hg hq hneq E hE
  rw [hj, map_sub, map_sum, ← hb]
  simp only [hx]
  abel

lemma twist_point {W : Finset X} (hW : ∀ x ∈ W, D.tau x = x)
    (hsmall : (W.filter fun x => D.inv x = x).card < W.card) :
    ∃ q, D.tau q = q ∧ D.inv q ≠ q := by
  by_contra! he
  have h : W.filter (fun x => D.inv x = x) = W := filter_true_of_mem (fun x hx => he x (hW x hx))
  rw [h] at hsmall
  exact (lt_irrefl _ hsmall)

end Hyperelliptic


/-- A uniform numerical threshold valid simultaneously for the curve, its twist,
and all extension degrees. The parameter R is the square root of the base size. -/
structure LowerRange (g : ℕ) (ρ R : ℝ) : Prop where
  rate : 0 < ρ
  rate' : ρ < 1
  size : 4*((g:ℝ)+1) ≤ R
  slack : 2*((g:ℝ)+3) ≤ min ρ (1-ρ)*R^2

variable {ρ R : ℝ}

lemma LowerRange.point (h : LowerRange g ρ R) : 2*(g:ℝ)+2 < R^2+1-2*g*R := by
  have hn := Nat.cast_nonneg (α := ℝ) g
  have hp : 0 ≤ R := by linarith [h.size]
  nlinarith [h.size, mul_le_mul_of_nonneg_left h.size hp]

lemma LowerRange.dimension (h : LowerRange g ρ R) (hn : R^2+1-2*g*R ≤ (n:ℝ)) :
    g+2 ≤ min ⌊ρ*n⌋₊ (n-⌊ρ*n⌋₊) := by
  have hp : 0 ≤ R := by linarith [h.size, Nat.cast_nonneg (α := ℝ) g]
  have hu : R^2 ≤ 2*n := by nlinarith [mul_le_mul_of_nonneg_right h.size hp]
  have hl := (h.slack.trans (mul_le_mul_of_nonneg_left hu (lt_min h.rate (sub_pos.mpr h.rate')).le))
  have h1 := mul_le_mul_of_nonneg_right (min_le_left ρ (1-ρ)) (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right ρ (1-ρ)) (Nat.cast_nonneg (α := ℝ) n)
  have h3 := Nat.lt_floor_add_one (ρ*n)
  have h4 := Nat.floor_le (mul_nonneg h.rate.le (Nat.cast_nonneg n))
  have hk : (g:ℝ)+2 ≤ ⌊ρ*n⌋₊ := by linarith
  have hk' : (g:ℝ)+2+(⌊ρ*n⌋₊:ℝ) ≤ n := by linarith
  apply le_min (by exact_mod_cast hk)
  have : g+2+⌊ρ*n⌋₊ ≤ n := by exact_mod_cast hk'
  omega

theorem lower_range_exists (g : ℕ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, LowerRange g ρ R := by
  have hm := lt_min hρ (sub_pos.mpr hρ')
  refine ⟨max (4*((g:ℝ)+1)) (2*((g:ℝ)+3)/min ρ (1-ρ)), ?_⟩
  intro R hR
  obtain ⟨h1,h2⟩ := max_le_iff.mp hR
  have h3 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) g]
  refine ⟨hρ,hρ',h1,?_⟩
  rw [mul_comm (min _ _)]
  exact (div_le_iff₀ hm).mp (h2.trans (by nlinarith))

theorem square_rate (D : Hyperelliptic X J K V g) (hg : 2 ≤ g) (h : LowerRange g ρ R)
    (hn : R^2+1-2*g*R ≤ (n:ℝ)) {W : Finset X} (hW : ∀ x ∈ W, D.tau x = x)
    (hsize : R^2+1-2*g*R ≤ (W.card:ℝ))
    (hw : (W.filter fun x => D.inv x = x).card ≤ 2*g+2)
    {x : Fin n → J} (hx : ∀ i, D.phi (x i) = x i)
    (A : Evaluations F ⌊ρ*n⌋₊ x {b | D.phi (D.phi b) = b} (effectiveClasses g D.j)) :
    g+2 ≤ min ⌊ρ*n⌋₊ (n-⌊ρ*n⌋₊) ∧
      ∃ b, D.phi (D.phi b) = b ∧ MeetsSingleton (A.space b) ⌊ρ*n⌋₊ := by
  have hl : 2*g+2 < W.card := by exact_mod_cast h.point.trans_le hsize
  obtain ⟨q,hq,hq'⟩ := D.twist_point hW (hw.trans_lt hl)
  have hd := h.dimension hn
  exact ⟨hd, D.square_code hg hq hq' hx A (by omega)⟩

lemma coset_code [Fintype J] (H : AddSubgroup J) {theta : Finset J} {x : Fin n → J}
    (hx : ∀ i, x i ∈ H) (A : Evaluations F k x Set.univ (theta : Set J)) (hk : k ≤ n)
    (hsmall : Fintype.card H * theta.card < Fintype.card J) :
    ∃ b, MeetsSingleton (A.space b) k := by
  let f : H × ↥theta → J := fun z => z.1.1 + z.2.1
  have hns : ¬ Function.Surjective f := fun he =>
    (not_le_of_gt hsmall) (by simpa using Fintype.card_le_of_surjective f he)
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨b,hb⟩ := hns
  refine ⟨b,meets_of_avoids A hk (Set.mem_univ _) ?_⟩
  intro s _ he
  apply hb (⟨∑ i ∈ s, x i,H.sum_mem fun i _ => hx i⟩,⟨_,he⟩)
  dsimp [f]
  abel

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open Finset

noncomputable def orderTwo (p : ℕ) := orderOf (2 : ZMod p)

variable {p s N : ℕ}

lemma two_nonzero (hp : p.Prime) (ho : Odd p) : (2 : ZMod p) ≠ 0 := by
  have hn : p ≠ 2 := by intro h; obtain ⟨k,hk⟩ := ho; omega
  have hd : ¬p ∣ 2 := fun h => hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hd

lemma order_pos (hp : p.Prime) (ho : Odd p) : 0 < orderTwo p := by
  let : Fact p.Prime := ⟨hp⟩
  have h := FiniteField.pow_card_sub_one_eq_one _ (two_nonzero hp ho)
  rw [ZMod.card] at h
  exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one h) (by have := hp.one_lt; omega)

lemma minus_criterion (hp : p.Prime) (ho : Odd p) :
    p ∣ 2^s+1 ↔ orderTwo p ∣ s*2 ∧ ¬orderTwo p ∣ s := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_two, Nat.cast_one,
    ← eq_neg_iff_add_eq_zero, orderTwo, orderOf_dvd_iff_pow_eq_one,
    orderOf_dvd_iff_pow_eq_one, pow_mul, sq_eq_one_iff]
  have hn : (-1:ZMod p) ≠ 1 := by
    intro h
    apply two_nonzero hp ho
    rw [← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp h.symm
  exact ⟨fun h => ⟨Or.inr h, fun e => hn (h.symm.trans e)⟩, fun h => h.1.resolve_left h.2⟩

lemma vtwo_necessary (hp : p.Prime) (ho : Odd p) (hs : s ≠ 0) (h : p ∣ 2^s+1) :
    (orderTwo p).factorization 2 = s.factorization 2 + 1 := by
  obtain ⟨⟨u,hu⟩,hnot⟩ := (minus_criterion hp ho).mp h
  have hodd : ¬2 ∣ u := by
    rintro ⟨v,rfl⟩
    exact hnot ⟨v, Nat.mul_right_cancel (by decide : 0 < 2) (by rw [hu]; ring)⟩
  have h0 : u ≠ 0 := fun h0 => hodd (h0.symm ▸ dvd_zero _)
  have he := congrArg (fun n : ℕ => n.factorization 2) hu
  simp only [Nat.factorization_mul hs (by decide : 2 ≠ 0),
    Nat.factorization_mul (order_pos hp ho).ne' h0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hodd, Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_same,
    add_zero] at he
  exact he.symm

lemma common_odd_multiple (S : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ p ∈ S, d p ≠ 0) :
    ∃ u : ℕ, Odd u ∧ ∀ p ∈ S, ordCompl[2] (d p) ∣ u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, odd_one, by simp⟩
  | @insert p S _ ih =>
    obtain ⟨u,hu,hdiv⟩ := ih (fun j hj => hd j (mem_insert_of_mem hj))
    have ho : Odd (ordCompl[2] (d p)) :=
      Nat.not_even_iff_odd.mp (fun he => Nat.not_dvd_ordCompl Nat.prime_two
        (hd p (mem_insert_self _ _)) (even_iff_two_dvd.mp he))
    refine ⟨(ordCompl[2] (d p))*u, ho.mul hu, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (hdiv j h) _

lemma lift_odd (ho : Odd N) (hs : ∀ p ∈ N.primeFactors, p ∣ 2^s+1) :
    N ∣ 2^(s*N)+1 := by
  rw [← Nat.factorization_le_iff_dvd ho.pos.ne' (by positivity)]
  intro p
  by_cases hp : p ∈ N.primeFactors
  · obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨hp'⟩
    have hn : ¬p ∣ 2^s := by
      intro hx
      have : p ∣ 1 := (Nat.dvd_add_right hx).mp (hs p hp)
      exact hp'.not_dvd_one this
    have ht := Nat.multiplicity_pow_add_pow (ho.of_dvd_nat hd) (hs p hp) hn ho
    rw [one_pow, ← pow_mul, Nat.multiplicity_eq_factorization hp',
      Nat.multiplicity_eq_factorization hp', Nat.multiplicity_eq_factorization hp'] at ht
    exact ht.symm ▸ Nat.le_add_left _ _
  · have hz : N.factorization p = 0 := by
      by_contra h
      exact hp (Nat.mem_primeFactors.mpr ⟨of_not_not (fun hn => h (Nat.factorization_eq_zero_of_not_prime N hn)),
        Nat.dvd_of_factorization_pos h, ho.pos.ne'⟩)
    rw [hz]
    exact Nat.zero_le _

/-- A common 2-adic valuation gives an odd common exponent after
removing the 2-primary parts. LTE raises the simultaneous congruences
to the full modulus at once, without a cyclicity assumption. -/
lemma minus_exists (ho : Odd N) {v : ℕ}
    (hv : ∀ p ∈ N.primeFactors, (orderTwo p).factorization 2 = v+1) :
    ∃ s : ℕ, 1 ≤ s ∧ N ∣ 2^s+1 := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : p.Prime ∧ Odd p :=
    ⟨Nat.prime_of_mem_primeFactors h, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)⟩
  obtain ⟨u,hu,hd⟩ := common_odd_multiple N.primeFactors orderTwo (fun p h =>
    (order_pos (hp p h).1 (hp p h).2).ne')
  let s := 2^v*u
  have hs : 0 < s := by have := hu.pos; unfold s; positivity
  refine ⟨s*N, mul_pos hs ho.pos, lift_odd ho ?_⟩
  intro p h
  obtain ⟨hprime,hodd⟩ := hp p h
  rw [minus_criterion hprime hodd]
  constructor
  · have h1 := Nat.ordProj_mul_ordCompl_eq_self (orderTwo p) 2
    rw [hv p h] at h1
    have he : s*2 = 2^(v+1)*u := by unfold s; rw [pow_succ]; ring
    rw [he]
    have hh := hd p h
    rw [hv p h] at hh
    exact h1 ▸ mul_dvd_mul_left (2^(v+1)) hh
  intro hdiv
  have hle := (Nat.factorization_le_iff_dvd (order_pos hprime hodd).ne' hs.ne').mpr hdiv 2
  have hn : ¬2 ∣ u := fun he => Nat.not_even_iff_odd.mpr hu (even_iff_two_dvd.mpr he)
  dsimp [s] at hle
  rw [hv p h, Nat.factorization_mul (by positivity) hu.pos.ne', Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero] at hle
  omega

theorem minus_iff (ho : Odd N) :
    (∃ s : ℕ, 1 ≤ s ∧ N ∣ 2^s+1) ↔
    ∃ v : ℕ, ∀ p ∈ N.primeFactors, (orderTwo p).factorization 2 = v+1 := by
  refine ⟨?_, fun ⟨_,h⟩ => minus_exists ho h⟩
  rintro ⟨s,hs,h⟩
  refine ⟨s.factorization 2, ?_⟩
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  exact vtwo_necessary (Nat.prime_of_mem_primeFactors hp) (ho.of_dvd_nat hd)
    (by omega) (hd.trans h)

theorem minus_unbounded (ho : Odd N) (hs : 1 ≤ s) (h : N ∣ 2^s+1) (t : ℕ) :
    ∃ b : ℕ, t < b ∧ N ∣ 2^b+1 := by
  let u := 2*t+1
  have hu : Odd u := ⟨t,rfl⟩
  have ht : t < s*u*N := by
    have h1 := Nat.le_mul_of_pos_left u hs
    have h2 := Nat.le_mul_of_pos_right (s*u) ho.pos
    unfold u at *
    omega
  refine ⟨_,ht,lift_odd ho ?_⟩
  intro p hp
  have he := Nat.dvd_of_mem_primeFactors hp
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, pow_mul]
  have h' : (2:ZMod p)^s = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    simpa using (ZMod.natCast_eq_zero_iff (2^s+1) p).mpr (he.trans h)
  rw [Nat.cast_two, h', hu.neg_one_pow]
  simp

end InfoTheory.PaperProofs.HigherGenusMdsAgLengths

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset Real
open scoped Classical

variable {g s n k : ℕ} {J X F K V : Type*} [AddCommGroup J] [Field F] [Field K]
variable [AddCommGroup V] [Module K V]

/-- Algebraic identity defining the morphism from the Hermitian curve. -/
lemma hermitian_map [CharP F 2] {x y : F} (he : y^(2^s)+y = x^(2^s+1))
    (hd : 2*g+1 ∣ 2^s+1) :
    (∑ i ∈ range s, y^(2^i))^2 + (∑ i ∈ range s, y^(2^i)) =
      (x^((2^s+1)/(2*g+1)))^(2*g+1) := by
  rw [← pow_mul, Nat.div_mul_cancel hd, ← he]
  have h2 : (2:F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
  clear he hd
  induction s with
  | zero => simp [← two_mul, h2]
  | succ s ih =>
    rw [sum_range_succ, add_sq, h2, pow_succ 2 s, pow_mul]
    linear_combination ih + y^(2^s)*h2

theorem maximal_square (D : Hyperelliptic X J K V g) (hg : 2 ≤ g)
    (hs : 2*g < 2^s) (hn : n=2^(2*s)+2*g*2^s+1)
    {W : Finset X} (hW : ∀ x ∈ W, D.tau x = x) (hw : (W.filter fun x => D.inv x = x).card ≤ 1)
    (ht : n + W.card = 2*(2^(2*s)+1))
    {x : Fin n → J} (hx : ∀ i, D.phi (x i) = x i)
    (A : Evaluations F k x {b | D.phi (D.phi b) = b} (effectiveClasses g D.j))
    (hk : g+2 ≤ min k (n-k)) : ∃ b, D.phi (D.phi b) = b ∧ MeetsSingleton (A.space b) k := by
  have hpow : 2^(2*s) = (2^s)^2 := by rw [mul_comm 2 s, pow_mul]
  have hl : 1 < W.card := by
    rw [hpow] at ht hn
    nlinarith [Nat.mul_lt_mul_of_pos_right hs (show 0 < 2^s by positivity)]
  obtain ⟨q,hq,hq'⟩ := D.twist_point hW (hw.trans_lt hl)
  exact D.square_code hg hq hq' hx A (by omega)

/-- Niven's theorem excludes periodicity of the normalized sixth-power trace. -/
lemma irrational_phase {θ : ℝ} (h : cos θ = -3/4) : Irrational (θ / (2*π)) := by
  rintro ⟨q,hq⟩
  have he : θ = (↑(2*q):ℝ)*π := by
    push_cast
    have := (eq_div_iff (by positivity : 2*π ≠ 0)).mp hq
    linarith
  have hn := niven ⟨2*q,he⟩ ⟨-3/4,by norm_num [h]⟩
  norm_num [h] at hn

theorem near_phase {θ ε : ℝ} (h : cos θ = -3/4) (hε : 0 < ε) (T : ℕ) :
    ∃ t : ℕ, T < t ∧ cos (t * θ) < -1 + ε/6 := by
  let m := T+1
  have hm : 0 < m := Nat.succ_pos _
  let y := (m:ℝ)*θ
  have hy : Irrational (y/(2*π)) := by
    unfold y
    rw [mul_div_assoc]
    exact (irrational_phase h).natCast_mul hm.ne'
  have hd : DenseRange (fun z : ℤ => z • (y:Real.Angle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hy
  let U : Set Real.Angle := {a | Real.Angle.cos a < min 0 (-1+ε/6)}
  have hu : IsOpen U := isOpen_lt Real.Angle.continuous_cos continuous_const
  have hπ : (π:Real.Angle) ∈ U := by
    change Real.Angle.cos _ < _
    rw [Real.Angle.cos_coe_pi]
    exact lt_min (by norm_num) (by linarith)
  obtain ⟨z,hz⟩ := hd.exists_mem_open hu ⟨_,hπ⟩
  change Real.Angle.cos (z • (y:Real.Angle)) < _ at hz
  rw [← Real.Angle.coe_zsmul, Real.Angle.cos_coe, zsmul_eq_mul, lt_min_iff] at hz
  have hz' : z ≠ 0 := by intro e; simp [e] at hz; linarith [hz.1]
  refine ⟨z.natAbs*m, lt_of_lt_of_le (Nat.lt_succ_self T)
    (Nat.le_mul_of_pos_left m (Int.natAbs_pos.mpr hz')), ?_⟩
  rw [Nat.cast_mul, mul_assoc, Nat.cast_natAbs,Int.cast_abs]
  rcases le_total 0 (z:ℝ) with he | he
  · rw [abs_of_nonneg he]; exact hz.2
  · rw [abs_of_nonpos he, neg_mul, cos_neg]; exact hz.2

lemma genus_three_sequence {θ ε ρ : ℝ} (h : cos θ = -3/4) (hε : 0 < ε)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (T : ℕ) :
    ∃ t : ℕ, T < t ∧ LowerRange 3 ρ ((2:ℝ)^(3*t)) ∧
      (2:ℝ)^(6*t)+(6-ε)*2^(3*t)+1 ≤ 2^(6*t)+1-6*2^(3*t)*cos (t*θ) := by
  obtain ⟨R₀,hR⟩ := lower_range_exists 3 hρ hρ'
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt R₀ (by norm_num : (1:ℝ) < 2)
  obtain ⟨t,ht,hc⟩ := near_phase h hε (max T N)
  refine ⟨t,by omega,hR _ (hN.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))),?_⟩
  linarith [mul_lt_mul_of_pos_left hc (by positivity : 0 < (2:ℝ)^(3*t))]

/-- At the maximal endpoint all Weil numbers equal the negative square root. -/
lemma maximal_eigenvalues {R : ℝ} (z : Fin (2*g) → ℂ)
    (hz : ∀ i, ‖z i‖ = R) (h : ∑ i, (z i).re = -(2*g*R)) : ∀ i, z i = -(R:ℂ) := by
  have hb (i : Fin (2*g)) : 0 ≤ (z i).re + R := by
    have he := (abs_le.mp (Complex.abs_re_le_norm (z i))).1
    rw [hz] at he
    linarith
  have hs : ∑ i, ((z i).re + R) = 0 := by
    rw [sum_add_distrib,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  intro i
  have he := (sum_eq_zero_iff_of_nonneg fun j _ => hb j).mp hs i (mem_univ _)
  have hr : (z i).re = -R := by linarith
  apply Complex.ext
  · simpa using hr
  · have hi := Complex.sq_norm_sub_sq_re (z i)
    rw [hz,hr] at hi
    simp only [Complex.neg_im, Complex.ofReal_im, neg_zero]
    nlinarith

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
