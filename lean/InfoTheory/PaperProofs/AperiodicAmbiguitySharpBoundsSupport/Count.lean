module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Frame
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Central coefficients of powers of a finite geometric sum. Signed arguments
make the finite-difference identity valid even at a support endpoint. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds

open Finset

def simplex : ℕ → ℤ → ℝ
  | 0, t => if t = 0 then 1 else 0
  | 1, t => if 0 ≤ t then 1 else 0
  | k+2, t => simplex (k+1) t * (t + (k : ℝ) + 1) / (k+1 : ℝ)

theorem simplex_neg (k : ℕ) {t : ℤ} (ht : t < 0) : simplex k t = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [simplex, ne_of_lt ht]
  | one => simp [simplex, not_le.mpr ht]
  | more k _ ih => rw [simplex, ih]; ring

theorem simplex_diff (k : ℕ) (t : ℤ) :
    simplex (k+1) t - simplex (k+1) (t-1) = simplex k t := by
  induction k with
  | zero =>
    simp only [simplex]
    split_ifs <;> first | omega | norm_num
  | succ k ih =>
    rw [simplex.eq_3, simplex.eq_3]
    push_cast
    field_simp
    cases k with
    | zero =>
      simp only [simplex] at *
      split_ifs at * <;> norm_num <;> omega
    | succ k =>
      have h : simplex (k+2) t * ((k : ℝ)+1) = simplex (k+1) t * (t + (k : ℝ) + 1) := by
        rw [simplex.eq_3, div_mul_cancel₀ _ (by positivity)]
      push_cast at *
      linear_combination (t + (k : ℝ) + 1) * ih - h

def delta (N : ℕ) (g : ℤ → ℝ) (t : ℤ) := g t - g (t-N)

def coefficient (N k : ℕ) (t : ℤ) :=
  ∑ x : Fin k → Fin N, if (∑ i, ((x i).val : ℤ)) = t then (1 : ℝ) else 0

theorem coeff_step (N k : ℕ) (t : ℤ) :
    coefficient N (k+1) t = ∑ i ∈ range N, coefficient N k (t-i) := by
  unfold coefficient
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ x : Fin k → Fin N,
    if (∑ j, ((x j).val : ℤ)) = t-(i : ℕ) then (1 : ℝ) else 0)]
  rw [← Fintype.sum_prod_type' (fun (i : Fin N) (x : Fin k → Fin N) =>
    if (∑ j, ((x j).val : ℤ)) = t-i.val then (1 : ℝ) else 0)]
  symm
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Fin N)) _ _ ?_
  rintro ⟨i,x⟩
  simp only [Fin.sum_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> first | omega | rfl

theorem delta_sum (k N M : ℕ) (g : ℤ → ℝ) (t : ℤ) :
    (∑ i ∈ range M, (delta N)^[k] g (t-i)) =
      (delta N)^[k] (fun s => ∑ i ∈ range M, g (s-i)) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', delta, sum_sub_distrib]
    rw [ih, ← ih (t-N)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show t-i-N = t-N-i by ring]

theorem coeff_formula (N k : ℕ) (t : ℤ) :
    coefficient N k t = (delta N)^[k] (simplex k) t := by
  induction k generalizing t with
  | zero => simp [coefficient, simplex, eq_comm]
  | succ k ih =>
    have hs (s : ℤ) : (∑ i ∈ range N, simplex k (s-i)) = delta N (simplex (k+1)) s := by
      suffices ∀ M : ℕ, (∑ i ∈ range M, simplex k (s-i)) = delta M (simplex (k+1)) s from this N
      intro M
      induction M with
      | zero => simp [delta]
      | succ M hm =>
        rw [sum_range_succ, hm, ← simplex_diff k]
        simp only [delta, Nat.cast_succ, ← sub_sub]
        ring
    rw [coeff_step]
    simp_rw [ih]
    rw [delta_sum, show (fun s => ∑ i ∈ range N, simplex k (s-i)) =
        delta N (simplex (k+1)) from funext hs, Function.iterate_succ_apply]

theorem fourth_count (N : ℕ) [NeZero N] :
    coefficient N 4 (2*((N : ℤ)-1)) = (2*(N : ℝ)^3 + N)/3 := by
  have hn : N ≠ 0 := NeZero.ne N
  rw [coeff_formula]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, delta]
  rw [simplex_neg 4 (by omega : 2*((N : ℤ)-1)-N-N < 0),
      simplex_neg 4 (by omega : 2*((N : ℤ)-1)-N-N-N < 0),
      simplex_neg 4 (by omega : 2*((N : ℤ)-1)-N-N-N-N < 0)]
  by_cases h : N = 1
  · subst N; norm_num [simplex]
  norm_num [simplex, show 0 ≤ 2*((N : ℤ)-1) by omega, show 0 ≤ 2*((N : ℤ)-1)-N by omega]
  split_ifs <;> first | omega | ring

theorem sixth_count (N : ℕ) [NeZero N] :
    coefficient N 6 (3*((N : ℤ)-1)) = (11*(N : ℝ)^5 + 5*(N : ℝ)^3 + 4*N)/20 := by
  have hn : N ≠ 0 := NeZero.ne N
  rw [coeff_formula]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, delta]
  rw [simplex_neg 6 (by omega : 3*((N : ℤ)-1)-N-N-N < 0),
      simplex_neg 6 (by omega : 3*((N : ℤ)-1)-N-N-N-N < 0),
      simplex_neg 6 (by omega : 3*((N : ℤ)-1)-N-N-N-N-N < 0),
      simplex_neg 6 (by omega : 3*((N : ℤ)-1)-N-N-N-N-N-N < 0)]
  by_cases h : N = 1
  · subst N; norm_num [simplex]
  by_cases h' : N = 2
  · subst N; norm_num [simplex]
  norm_num [simplex, show 0 ≤ 3*((N : ℤ)-1) by omega, show 0 ≤ 3*((N : ℤ)-1)-N by omega,
    show 0 ≤ 3*((N : ℤ)-1)-N-N by omega]
  split_ifs <;> first | omega | ring

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
