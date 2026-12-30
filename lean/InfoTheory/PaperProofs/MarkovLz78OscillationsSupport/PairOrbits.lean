module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp

/-! Orbit representatives and translation of the grouped coefficients
of two geometric rate families. -/

public noncomputable section
open Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations.PairOrbits

variable {Q x g : ℝ} {s m : ℕ}

@[expose] def order (Q x : ℝ) : ℤ := ⌊Real.log x / Real.log Q⌋

@[expose] def rep (Q x : ℝ) : ℝ := x * Q^(-order Q x)

theorem order_mul (hQ : 1 < Q) (hx : 0 < x) (k : ℤ) :
    order Q (x*Q^k) = order Q x + k := by
  have hq := zero_lt_one.trans hQ
  unfold order
  rw [Real.log_mul hx.ne' (zpow_pos hq _).ne',← Real.rpow_intCast,
    Real.log_rpow hq,add_div,mul_div_cancel_right₀ _ (Real.log_pos hQ).ne',Int.floor_add_intCast]

theorem rep_pos (hQ : 1 < Q) (hx : 0 < x) : 0 < rep Q x :=
  mul_pos hx (zpow_pos (zero_lt_one.trans hQ) _)

theorem order_rep (hQ : 1 < Q) (hx : 0 < x) : order Q (rep Q x) = 0 := by
  rw [rep,order_mul hQ hx,add_neg_cancel]

theorem rep_mul (hQ : 1 < Q) (hx : 0 < x) (k : ℤ) :
    rep Q (x*Q^k) = rep Q x := by
  unfold rep
  rw [order_mul hQ hx,mul_assoc,← zpow_add₀ (zero_lt_one.trans hQ).ne']
  congr 2
  omega

theorem scaled_rep (hQ : 1 < Q) (hg : 0 < g) (hx : 0 < x) :
    rep Q (g*rep Q x) = rep Q (g*x) := by
  rw [show rep Q x = x * Q^(-order Q x) from rfl,← mul_assoc,rep_mul hQ (mul_pos hg hx)]

theorem rep_scaled_iff (hQ : 1 < Q) (hg : 0 < g) (hx : 0 < x)
    {y : ℝ} (hy : 0 < y) : rep Q (g*x) = rep Q (g*y) ↔ rep Q x = rep Q y := by
  constructor
  · intro h
    have he := congrArg (fun t => rep Q (g⁻¹*t)) h
    simpa only [scaled_rep hQ (inv_pos.mpr hg) (mul_pos hg hx),
      scaled_rep hQ (inv_pos.mpr hg) (mul_pos hg hy),inv_mul_cancel_left₀ hg.ne'] using he
  · intro h
    rw [← scaled_rep hQ hg hx,← scaled_rep hQ hg hy,h]

theorem exists_bases (hQ : 1 < Q) (r : Fin s → ℝ) (hr : ∀ i, 0 < r i) (hg : 0 < g) :
    ∃ (m : ℕ) (b : Fin m → ℝ), (∀ i, 0 < b i) ∧
      Function.Injective (fun p : Fin m × ℤ => b p.1 * Q^p.2) ∧
      (∀ i, ∃ j, b j = rep Q (r i)) ∧ (∀ i, ∃ j, b j = rep Q (g*r i)) := by
  let f : Fin s ⊕ Fin s → ℝ := Sum.elim r (fun i => g*r i)
  have hf (i) : 0 < f i := by cases i with
    | inl i => exact hr _
    | inr i => exact mul_pos hg (hr _)
  let S := Set.range (fun i => rep Q (f i))
  let e := (Fintype.equivFin ↥S).symm
  let b := fun j => (e j).val
  have hb (j) : ∃ i, b j = rep Q (f i) := by
    obtain ⟨i,hi⟩ := (e j).property
    exact ⟨i,hi.symm⟩
  have hh (i) : ∃ j, b j = rep Q (f i) := by
    obtain ⟨j,hj⟩ := e.surjective ⟨_,i,rfl⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  have hpos (j) : 0 < b j := by
    obtain ⟨i,hi⟩ := hb j
    rw [hi];exact rep_pos hQ (hf _)
  refine ⟨_,b,hpos,?_,fun i => hh (.inl i),fun i => hh (.inr i)⟩
  have ho (j) : order Q (b j) = 0 := by
    obtain ⟨i,hi⟩ := hb j
    rw [hi,order_rep hQ (hf _)]
  rintro ⟨j,n⟩ ⟨k,l⟩ (he : b j * Q^n = b k * Q^l)
  have ht := congrArg (order Q) he
  rw [order_mul hQ (hpos j),order_mul hQ (hpos k),ho,ho,zero_add,zero_add] at ht
  subst l
  exact Prod.ext (e.injective (Subtype.ext (mul_right_cancel₀
    (zpow_pos (zero_lt_one.trans hQ) n).ne' he))) rfl

variable {V : Type*} [NormedAddCommGroup V]

@[expose] def grouped (Q : ℝ) (r : Fin s → ℝ) (v : Fin s → V) (x : ℝ) :=
  ∑ j, if rep Q (r j) = x then v j else 0

theorem grouped_support {r : Fin s → ℝ} {v : Fin s → V}
    (h : grouped Q r v x ≠ 0) : ∃ j, rep Q (r j) = x := by
  by_contra! hn
  exact h (sum_eq_zero fun i _ => ite_eq_right (hn i))

theorem grouped_scaled (hQ : 1 < Q) (hg : 0 < g)
    {r : Fin s → ℝ} (hr : ∀ i, 0 < r i) (v : Fin s → V) (hx : 0 < x) :
    grouped Q (fun i => g*r i) v (rep Q (g*x)) = grouped Q r v (rep Q x) := by
  exact sum_congr rfl fun i _ => by simp only [rep_scaled_iff hQ hg (hr i) hx]

/-- Equality of the matched norms gives both unit scaling and a rational
relation between the rate offsets. -/
theorem orbit_period (hQ : 1 < Q) (hg : 0 < g)
    {r : Fin s → ℝ} (hr : ∀ i, 0 < r i) {v : Fin s → V} {u : ℝ} (hu : 0 < u)
    (hmatch : ∀ x, ‖grouped Q r v x‖ = u*‖grouped Q (fun i => g*r i) v x‖)
    (hn : ∃ x, grouped Q r v x ≠ 0) :
    u = 1 ∧ ∃ (n : ℕ) (k : ℤ), 1 ≤ n ∧ g^n = Q^k := by
  classical
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,rfl⟩ := grouped_support hx
  let f := fun n : ℕ => g^n * r i
  have hf n : 0 < f n := mul_pos (pow_pos hg _) (hr _)
  have he (n : ℕ) :
      ‖grouped Q r v (rep Q (f n))‖ = u^n * ‖grouped Q r v (rep Q (r i))‖ := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      have h : f (n+1) = g*f n := by unfold f;rw [pow_succ',mul_assoc]
      rw [h,hmatch,grouped_scaled hQ hg hr v (hf n),ih,pow_succ',mul_assoc]
  have hh (n) : ∃ j, rep Q (r j) = rep Q (f n) := grouped_support (norm_ne_zero_iff.mp
    ((he n).trans_ne (mul_ne_zero (pow_pos hu n).ne' (norm_ne_zero_iff.mpr hx))))
  choose j hj using hh
  obtain ⟨l,n,hln,heq⟩ : ∃ l n, l < n ∧ j l = j n := by
    obtain ⟨l,n,hln,h⟩ := Finite.exists_ne_map_eq_of_infinite j
    rcases hln.lt_or_gt with hln|hln
    · exact ⟨l,n,hln,h⟩
    · exact ⟨n,l,hln,h.symm⟩
  have hrep := (hj l).symm.trans (heq ▸ hj n : rep Q (r (j l)) = rep Q (f n))
  have hu' : u^l = u^n := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
    ((he l).symm.trans (by rw [hrep,he n]))
  constructor
  · rcases lt_trichotomy u 1 with h|h|h
    · exact False.elim ((pow_lt_pow_right_of_lt_one₀ hu h hln).ne hu'.symm)
    · exact h
    · exact False.elim ((pow_lt_pow_right₀ h hln).ne hu')
  · refine ⟨n-l,order Q (f n)-order Q (f l),by omega,?_⟩
    have hq := zero_lt_one.trans hQ
    rw [pow_sub₀ _ hg.ne' hln.le,zpow_sub₀ hq.ne']
    unfold rep at hrep
    rw [zpow_neg,zpow_neg] at hrep
    unfold f at *
    have hri := hr i
    field_simp at hrep ⊢
    exact hrep.symm

end InfoTheory.PaperProofs.MarkovLz78Oscillations.PairOrbits
