module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Count
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Moments
public import Mathlib.Data.Fin.Rev

/-! Exact Dirichlet moments. Reflection converts the absolute moment into
a single central coefficient. The extraction works on grids without aliasing
and on the entire circle with normalized Haar measure. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar MeasureTheory
open scoped ComplexConjugate

variable {N Q : ℕ} [NeZero N] [NeZero Q]

def dirichlet (N : ℕ) (z : Circle) : ℂ := ∑ i : Fin N, (z : ℂ)^i.val

omit [NeZero N] in
theorem reflect_dirichlet (z : Circle) :
    conj (dirichlet N z) = dirichlet N z * conj ((z : ℂ)^(N-1)) := by
  unfold dirichlet
  rw [map_sum, sum_mul]
  refine Fintype.sum_equiv (Fin.revPerm (n := N)) _ _ fun i => ?_
  have he : N-1 = i.rev.val + i.val := by simp only [Fin.val_rev]; omega
  change _ = (z : ℂ)^i.rev.val * _
  rw [he, pow_add, map_mul, ← mul_assoc, Complex.mul_conj']
  simp
omit [NeZero N] in

theorem dirichlet_expansion (r : ℕ) (z : Circle) :
    ((‖dirichlet N z‖ ^ (2*r) : ℝ) : ℂ) =
    ∑ x : Fin (2*r) → Fin N, (z : ℂ) ^ (∑ i, (x i).val) * conj ((z : ℂ)^(r*(N-1))) := by
  have h : dirichlet N z ^ (2*r) =
      ∑ x : Fin (2*r) → Fin N, (z : ℂ) ^ (∑ i, (x i).val) := by
    simpa [dirichlet, ← prod_pow_eq_pow_sum] using
      (Fintype.prod_sum (fun (_ : Fin (2*r)) (i : Fin N) => (z : ℂ)^i.val))
  rw [← sum_mul, ← h, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj',
    reflect_dirichlet, ← mul_assoc, ← sq, mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm (N-1)]

theorem integer_count (r : ℕ) :
    coefficient N (2*r) (r*((N : ℤ)-1)) =
    ∑ x : Fin (2*r) → Fin N, if (∑ i, (x i).val) = r*(N-1) then (1 : ℝ) else 0 := by
  unfold coefficient
  refine sum_congr rfl fun x _ => ?_
  have h : ((∑ i, (x i).val : ℕ) : ℤ) = (r : ℤ)*(N-1) ↔
      (∑ i, (x i).val) = r*(N-1) := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (show 1 ≤ N from Nat.pos_of_ne_zero (NeZero.ne N)), ← Nat.cast_mul, Nat.cast_inj]
  simp only [← Nat.cast_sum, h]

theorem continuous_moment (μ : Measure Circle) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] (r : ℕ) :
    (∫ z : Circle, ‖dirichlet N z‖ ^ (2*r) ∂μ) =
      coefficient N (2*r) (r*((N : ℤ)-1)) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, integer_count, Complex.ofReal_sum]
  simp_rw [dirichlet_expansion]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun x _ => ?_
    rw [pow_phase]
    split <;> simp
  · intro x _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

theorem power_grid (a b : ℕ) (h₁ : a < b + Q) (h₂ : b < a + Q) :
    (∑ v : ZMod Q, (ZMod.stdAddChar v)^a * conj ((ZMod.stdAddChar v)^b)) =
      if a = b then (Q : ℂ) else 0 := by
  by_cases h : a = b
  · subst b
    simp [-map_pow, Complex.mul_conj', ZMod.stdAddChar_apply, ZMod.card]
  have hz : (a : ZMod Q) - b ≠ 0 := by
    intro he
    have ht : a % Q = b % Q := by
      simpa [ZMod.val_natCast] using congrArg ZMod.val (sub_eq_zero.mp he)
    have ha := Nat.mod_add_div a Q
    have hb := Nat.mod_add_div b Q
    rcases lt_trichotomy (a/Q) (b/Q) with ha'|ha'|ha'
    · have := Nat.mul_le_mul_left Q ha'
      rw [Nat.mul_succ] at this
      omega
    · rw [ha'] at ha; omega
    · have := Nat.mul_le_mul_left Q ha'
      rw [Nat.mul_succ] at this
      omega
  rw [ite_eq_right h]
  simp only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q hz)

theorem sampled_moment (r : ℕ) (hq : r*(N-1) < Q) :
    ∑ v : ZMod Q, ‖dirichlet N (ZMod.toCircle v)‖ ^ (2*r) =
      Q * coefficient N (2*r) (r*((N : ℤ)-1)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, integer_count, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_natCast, mul_sum]
  simp_rw [dirichlet_expansion]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hl : (∑ i, (x i).val) ≤ 2*r*(N-1) := by
    simpa using (sum_le_sum (s := univ) (f := fun i => (x i).val)
      (g := fun _ => N-1) (fun i _ => by omega))
  have hh := power_grid (Q := Q) (∑ i, (x i).val) (r*(N-1))
    (by rw [mul_assoc] at hl; omega) (by omega)
  simp only [ZMod.stdAddChar_apply] at hh
  rw [hh]
  split <;> simp

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
