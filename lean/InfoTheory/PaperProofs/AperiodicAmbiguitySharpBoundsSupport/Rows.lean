module
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/- Discrete Fourier rows for eqs. row-parseval, parseval-floor and parseval-upgrade. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds

open Finset AddChar
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

def sample {ι : Type} [Fintype ι] (p : ι → ZMod N) (a : ι → ℂ) (v : ZMod N) :=
  ∑ i, a i * ZMod.stdAddChar (-(p i * v))

theorem energy {ι : Type} [Fintype ι] {p : ι → ZMod N} (hp : Function.Injective p)
    (a : ι → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    ∑ v, ‖sample p a v‖ ^ 2 = (N : ℝ) * Fintype.card ι := by
  classical
  have ortho (z : ZMod N) :
      ∑ v, ZMod.stdAddChar (z*v) = if z = 0 then (N : ℂ) else 0 := by
    split_ifs with h
    · simp [h, map_zero_eq_one, ZMod.card]
    · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)
  have pair (i j : ι) :
      (∑ v : ZMod N, a i * ZMod.stdAddChar (-(p i*v)) *
        conj (a j * ZMod.stdAddChar (-(p j*v)))) =
        if j = i then (N : ℂ) else 0 := by
    calc
      _ = ∑ v : ZMod N, (a i * conj (a j)) *
          ZMod.stdAddChar ((p j - p i)*v) := by
        refine sum_congr rfl fun v _ => ?_
        rw [map_mul, ← AddChar.map_neg_eq_conj, neg_neg, sub_mul, sub_eq_add_neg,
          map_add_eq_mul]
        ring
      _ = _ := by
        simp only [← mul_sum, ortho, sub_eq_zero, hp.eq_iff]
        by_cases h : j = i
        · subst j
          simp [Complex.mul_conj', ha]
        · simp [h]
  apply Complex.ofReal_injective
  change Complex.ofRealHom (∑ v, ‖sample p a v‖ ^ 2) = _
  rw [map_sum]
  calc
    _ = ∑ v, sample p a v * conj (sample p a v) := by
      refine sum_congr rfl fun v _ => ?_
      change ((‖sample p a v‖ ^ 2 : ℝ) : ℂ) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = _ := by
      simp only [sample, map_sum, sum_mul, mul_sum]
      rw [← sum_comm_cycle]
      simp_rw [pair]
      simp [mul_comm]

def left (t : ℤ) (i : Fin (N - t.natAbs)) : Fin N :=
  ⟨i.val + (-t).toNat, by omega⟩

def right (t : ℤ) (i : Fin (N - t.natAbs)) : Fin N :=
  ⟨i.val + t.toNat, by omega⟩

omit [NeZero N] in
theorem align (t : ℤ) (i : Fin (N - t.natAbs)) :
    ((left (N := N) t i).val : ℤ) + t = (right (N := N) t i).val := by
  simp only [left, right]
  omega

omit [NeZero N] in
theorem cover (t : ℤ) (a b : Fin N) (h : (a.val : ℤ) + t = b.val) :
    ∃ i : Fin (N - t.natAbs), left (N := N) t i = a ∧ right (N := N) t i = b := by
  refine ⟨⟨a.val - (-t).toNat, by omega⟩, ?_, ?_⟩ <;>
    apply Fin.ext <;> simp only [left, right] <;> omega

def periodic (x y : ZMod N → ℂ) (t : ZMod N) : ZMod N → ℂ :=
  sample id (fun i => x i * conj (y (i+t)))

theorem periodic_energy {x y : ZMod N → ℂ} (hx : ∀ j, ‖x j‖ = 1)
    (hy : ∀ j, ‖y j‖ = 1) (t : ZMod N) :
    ∑ v, ‖periodic x y t v‖ ^ 2 = (N : ℝ) * N := by
  unfold periodic
  rw [energy Function.injective_id _ (fun i => by rw [norm_mul, Complex.norm_conj, hx, hy, one_mul]),
      ZMod.card]

def row (x y : Fin N → ℂ) (t : ℤ) : ZMod N → ℂ :=
  sample (fun i : Fin (N - t.natAbs) => ZMod.finEquiv N (left (N := N) t i))
    (fun i => x (left (N := N) t i) * conj (y (right (N := N) t i)))

variable {x y : Fin N → ℂ} (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1)
include hx hy

theorem row_energy (t : ℤ) :
    ∑ v, ‖row x y t v‖ ^ 2 = (N : ℝ) * ((N - t.natAbs : ℕ) : ℝ) := by
  have hp : Function.Injective
      (fun i : Fin (N - t.natAbs) => ZMod.finEquiv N (left (N := N) t i)) := by
    intro i j hij
    have eq := congrArg Fin.val ((ZMod.finEquiv N).injective hij)
    apply Fin.ext
    exact Nat.add_right_cancel eq
  unfold row
  rw [energy hp _ (fun i => by rw [norm_mul, Complex.norm_conj, hx, hy, one_mul]),
      Fintype.card_fin]

theorem floor_sq (t : ℤ) {θ : ℝ} (h : ∀ v, ‖row x y t v‖ ≤ θ) :
    ((N - t.natAbs : ℕ) : ℝ) ≤ θ ^ 2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply le_of_mul_le_mul_left _ hn
  rw [← row_energy hx hy t]
  calc
    _ ≤ ∑ _v : ZMod N, θ ^ 2 :=
      sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _) (h v) _
    _ = _ := by simp [ZMod.card]

theorem upgrade (t : ℤ) {θ : ℝ} (h : ∀ v, ‖row x y t v‖ ≤ θ)
    {r : ℕ} (hr : 1 ≤ r) :
    ∑ v, ‖row x y t v‖ ^ (2*r) ≤
      θ ^ (2*r-2) * ((N : ℝ) * ((N - t.natAbs : ℕ) : ℝ)) := by
  rw [← row_energy hx hy t, mul_sum]
  refine sum_le_sum fun v _ => ?_
  calc
    _ = ‖row x y t v‖ ^ (2*r-2) * ‖row x y t v‖ ^ 2 := by
      rw [← pow_add, show 2*r - 2 + 2 = 2*r by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (h v) _) (sq_nonneg _)

omit hy in
theorem spike (v : ZMod N) :
    row x x 0 v = if v = 0 then (N : ℂ) else 0 := by
  let e : Fin (N - (0 : ℤ).natAbs) ≃ ZMod N :=
    (finCongr (by simp : N - (0 : ℤ).natAbs = N)).trans (ZMod.finEquiv N)
  calc
    _ = ∑ t : ZMod N, ZMod.stdAddChar (-v*t) := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      have h : right (N := N) 0 i = left (N := N) 0 i := by
        apply Fin.ext
        simp [left, right]
      have h' : e i = ZMod.finEquiv N (left (N := N) 0 i) := by
        unfold e
        rw [Equiv.trans_apply]
        congr 1
      dsimp only
      rw [h, Complex.mul_conj', hx, h', neg_mul, mul_comm v]
      simp
    _ = _ := by
      split_ifs with h
      · simp [h, map_zero_eq_one, ZMod.card]
      · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.mpr h))

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
