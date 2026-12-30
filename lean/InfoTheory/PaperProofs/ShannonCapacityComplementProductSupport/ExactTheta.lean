import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.MMatrix
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Eberlein
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Theorem 2: Exact Non-Asymptotic Lovász Theta of `G(r, k, p)ᶜ` (`thm:exact-theta`)

Implements Steps 1–5 of Appendix B, combining Lemma 3 (`MMatrix.lean`) and
Lemma 4 (`Eberlein.lean`) to prove that for all `p ≥ 2`, `m ≥ 1`,
`k = (m + 1) p - 1`, and `r ≥ 64 k^9`:
1. The normalized Eberlein submatrix `A_{j,i} = P_{t_i, s_j}` is invertible.
2. `ϑ(G(r,k,p)ᶜ) = 1 + 1ᵀ (-A)⁻¹ 1`.
3. `(1 - 32 k^9 / r) c(k,p) r^m ≤ ϑ(G(r,k,p)ᶜ) ≤ (1 + 32 k^9 / r) c(k,p) r^m`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory

/-! ## Step 1: Telescoping Binomial Inequality `R(i, j) ≤ k^(d - 1)` -/

/-- One-step binomial reduction:
`choose N (d * p - 1) ≤ (N - p + 1) * choose N (p - 1) * choose (N - p) ((d - 1) * p - 1)`
for `p ≥ 2`, `d ≥ 2`, `d * p - 1 ≤ N`. -/
lemma choose_telescope_step (N p d : ℕ) (hp : 2 ≤ p) (hd : 2 ≤ d) (hN : d * p - 1 ≤ N) :
    Nat.choose N (d * p - 1) ≤
      (N - p + 1) * Nat.choose N (p - 1) * Nat.choose (N - p) ((d - 1) * p - 1) := by
  -- Use factorial identity:
  -- choose N (dp-1) * (dp-1)! * (N - dp + 1)! = N!
  -- choose N (p-1) * (p-1)! * (N - p + 1)! = N!
  -- choose (N-p) ((d-1)p-1) * ((d-1)p-1)! * (N - dp + 1)! = (N - p)!
  -- Multiply LHS by (dp-1)! * (N - dp + 1)! * (N - p)! and RHS by the same!
  have hdp_ge : p ≤ d * p := by nlinarith
  have h1 : Nat.choose N (d * p - 1) * Nat.factorial (d * p - 1) * Nat.factorial (N - (d * p - 1)) =
      Nat.factorial N :=
    Nat.choose_mul_factorial_mul_factorial hN
  have h2 : Nat.choose N (p - 1) * Nat.factorial (p - 1) * Nat.factorial (N - (p - 1)) =
      Nat.factorial N :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hsub_eq : (N - p) - ((d - 1) * p - 1) = N - (d * p - 1) := by
    have hdp_eq : (d - 1) * p + p = d * p := by
      have := Nat.sub_mul d 1 p; omega
    have hdp1 : 1 ≤ (d - 1) * p := by
      have : 1 ≤ d - 1 := by omega
      exact Nat.mul_pos this (by omega)
    omega
  have h3 : Nat.choose (N - p) ((d - 1) * p - 1) * Nat.factorial ((d - 1) * p - 1) *
      Nat.factorial (N - (d * p - 1)) = Nat.factorial (N - p) := by
    rw [← hsub_eq]
    exact Nat.choose_mul_factorial_mul_factorial (by
      have : (d - 1) * p + p = d * p := by have := Nat.sub_mul d 1 p; omega
      have : 1 ≤ (d - 1) * p := Nat.mul_pos (by omega) (by omega)
      omega)
  have hfac_step : Nat.factorial (N - (p - 1)) = (N - p + 1) * Nat.factorial (N - p) := by
    have hpN : p ≤ N := by
      have : 2 * p ≤ d * p := Nat.mul_le_mul_right p hd
      omega
    have heq : N - (p - 1) = (N - p) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  -- Also (p - 1)! * ((d - 1) * p - 1)! ≤ (d * p - 1)!
  have hfac_le : Nat.factorial (p - 1) * Nat.factorial ((d - 1) * p - 1) ≤ Nat.factorial (d * p - 1) := by
    have hch_pos : 1 ≤ Nat.choose (d * p - 1) (p - 1) := Nat.choose_pos (by omega)
    have hmul := Nat.choose_mul_factorial_mul_factorial (n := d * p - 1) (k := p - 1) (by omega)
    have hle1 : (d - 1) * p - 1 ≤ (d * p - 1) - (p - 1) := by
      have : (d - 1) * p + p = d * p := by have := Nat.sub_mul d 1 p; omega
      omega
    have hfac_mono : Nat.factorial ((d - 1) * p - 1) ≤ Nat.factorial ((d * p - 1) - (p - 1)) :=
      Nat.factorial_le hle1
    calc Nat.factorial (p - 1) * Nat.factorial ((d - 1) * p - 1)
        ≤ Nat.factorial (p - 1) * Nat.factorial ((d * p - 1) - (p - 1)) :=
          Nat.mul_le_mul_left _ hfac_mono
      _ ≤ Nat.choose (d * p - 1) (p - 1) * (Nat.factorial (p - 1) * Nat.factorial ((d * p - 1) - (p - 1))) :=
          Nat.le_mul_of_pos_left _ hch_pos
      _ = Nat.factorial (d * p - 1) := by rw [← mul_assoc]; exact hmul
  -- Combine via positive factor M = (dp - 1)! * (N - dp + 1)! * (N - p)!
  have hM_pos : 0 < Nat.factorial (d * p - 1) * Nat.factorial (N - (d * p - 1)) * Nat.factorial (N - p) := by
    positivity
  have hLHS : Nat.choose N (d * p - 1) *
      (Nat.factorial (d * p - 1) * Nat.factorial (N - (d * p - 1)) * Nat.factorial (N - p)) =
      Nat.factorial N * Nat.factorial (N - p) := by
    calc _ = (Nat.choose N (d * p - 1) * Nat.factorial (d * p - 1) * Nat.factorial (N - (d * p - 1))) *
              Nat.factorial (N - p) := by ring
      _ = Nat.factorial N * Nat.factorial (N - p) := by rw [h1]
  have hRHS_ge : Nat.factorial N * Nat.factorial (N - p) ≤
      ((N - p + 1) * Nat.choose N (p - 1) * Nat.choose (N - p) ((d - 1) * p - 1)) *
        (Nat.factorial (d * p - 1) * Nat.factorial (N - (d * p - 1)) * Nat.factorial (N - p)) := by
    calc Nat.factorial N * Nat.factorial (N - p)
        = (Nat.choose N (p - 1) * Nat.factorial (p - 1) * ((N - p + 1) * Nat.factorial (N - p))) *
          (Nat.choose (N - p) ((d - 1) * p - 1) * Nat.factorial ((d - 1) * p - 1) *
            Nat.factorial (N - (d * p - 1))) := by rw [← hfac_step, h2, h3]
      _ = ((N - p + 1) * Nat.choose N (p - 1) * Nat.choose (N - p) ((d - 1) * p - 1)) *
          ((Nat.factorial (p - 1) * Nat.factorial ((d - 1) * p - 1)) *
            Nat.factorial (N - (d * p - 1)) * Nat.factorial (N - p)) := by ring
      _ ≤ ((N - p + 1) * Nat.choose N (p - 1) * Nat.choose (N - p) ((d - 1) * p - 1)) *
          (Nat.factorial (d * p - 1) * Nat.factorial (N - (d * p - 1)) * Nat.factorial (N - p)) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac_le))
  exact Nat.le_of_mul_le_mul_right (hLHS ▸ hRHS_ge) hM_pos

/-- **Step 1 (`eq:Rij`)**: Telescoping binomial bound: for `p ≥ 2`, `m ≥ 1`, `k = (m + 1) p - 1`,
and `0 ≤ i < j ≤ m`,
`choose ((m + 1 - i) p - 1) ((j - i) p - 1) ≤ k ^ (j - i - 1) * ∏_{h ∈ Icc (i+1) j} choose ((m + 2 - h) p - 1) (p - 1)`. -/
theorem telescoping_binomial_bound (p m i j : ℕ) (hp : 2 ≤ p) (hij : i < j) (hjm : j ≤ m) :
    let k := (m + 1) * p - 1
    Nat.choose ((m + 1 - i) * p - 1) ((j - i) * p - 1) ≤
      k ^ (j - i - 1) *
        ∏ h ∈ Finset.Icc (i + 1) j, Nat.choose ((m + 2 - h) * p - 1) (p - 1) := by
  intro k
  induction hd : j - i generalizing i with
  | zero => omega
  | succ d ih =>
    rcases d with _ | d'
    · -- j - i = 1: single term h = i + 1 = j
      have hj_eq : j = i + 1 := by omega
      subst hj_eq
      simp
    · -- j - i = d' + 2 ≥ 2
      have hd2 : 2 ≤ j - i := by omega
      have hN : (j - i) * p - 1 ≤ (m + 1 - i) * p - 1 := by
        have : j - i ≤ m + 1 - i := by omega
        have : (j - i) * p ≤ (m + 1 - i) * p := Nat.mul_le_mul_right p this
        omega
      have hstep := choose_telescope_step ((m + 1 - i) * p - 1) p (j - i) hp hd2 hN
      have hNsub : ((m + 1 - i) * p - 1) - p = (m + 1 - (i + 1)) * p - 1 := by
        have h1 : m + 1 - i = (m + 1 - (i + 1)) + 1 := by omega
        rw [h1, Nat.add_mul, one_mul]
        have hpos : 1 ≤ (m + 1 - (i + 1)) * p := by
          have : 1 ≤ m + 1 - (i + 1) := by omega
          nlinarith
        omega
      have hN_le_k : (m + 1 - (i + 1)) * p - 1 + 1 ≤ k := by
        dsimp only [k]
        have h1 : (m + 1 - (i + 1)) * p + p ≤ (m + 1) * p := by
          have : m + 1 - (i + 1) + 1 ≤ m + 1 := by omega
          calc (m + 1 - (i + 1)) * p + p = (m + 1 - (i + 1) + 1) * p := by ring
            _ ≤ (m + 1) * p := Nat.mul_le_mul_right p this
        have h2 : 1 ≤ (m + 1 - (i + 1)) * p := Nat.mul_pos (by omega) (by omega)
        omega
      have hd_sub : (j - i) - 1 = j - (i + 1) := by omega
      rw [hNsub, hd_sub] at hstep
      have hih := ih (i + 1) (by omega) (by omega)
      have hdi1 : j - (i + 1) = d' + 1 := by omega
      rw [← hdi1, show i + 1 + 1 = i + 2 from rfl] at hih
      have hprod_split :
          ∏ h ∈ Finset.Icc (i + 1) j, Nat.choose ((m + 2 - h) * p - 1) (p - 1) =
          Nat.choose ((m + 1 - i) * p - 1) (p - 1) *
            ∏ h ∈ Finset.Icc (i + 2) j, Nat.choose ((m + 2 - h) * p - 1) (p - 1) := by
        have hsp : Finset.Icc (i + 1) j = insert (i + 1) (Finset.Icc (i + 2) j) := by
          ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : i + 1 ∉ Finset.Icc (i + 2) j := by simp
        rw [hsp, Finset.prod_insert hnot]
        have heq_m : m + 2 - (i + 1) = m + 1 - i := by omega
        rw [heq_m]
      rw [hprod_split, ← hd]
      have hexp : j - i - 1 = (j - (i + 1) - 1) + 1 := by omega
      calc Nat.choose ((m + 1 - i) * p - 1) ((j - i) * p - 1)
          ≤ ((m + 1 - (i + 1)) * p - 1 + 1) * Nat.choose ((m + 1 - i) * p - 1) (p - 1) *
              Nat.choose ((m + 1 - (i + 1)) * p - 1) ((j - (i + 1)) * p - 1) := hstep
        _ ≤ k * Nat.choose ((m + 1 - i) * p - 1) (p - 1) *
              (k ^ (j - (i + 1) - 1) *
                ∏ h ∈ Finset.Icc (i + 2) j, Nat.choose ((m + 2 - h) * p - 1) (p - 1)) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hN_le_k) hih
        _ = k ^ (j - i - 1) * (Nat.choose ((m + 1 - i) * p - 1) (p - 1) *
              ∏ h ∈ Finset.Icc (i + 2) j, Nat.choose ((m + 2 - h) * p - 1) (p - 1)) := by
            rw [hexp, pow_succ]; ring

/-! ## Reference Vectors `ỹ` and `ã` and Eberlein Submatrix `A` -/

/-- Normalized Eberlein submatrix `A_{j, i} = P_{t_i, s_j}` (`0 ≤ i, j < m`, 0-indexed)
where `t_i = (i + 1) p` and `s_j = (m - j) p`. -/
noncomputable def eberleinSubmatrix (r p m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun j i => normEberlein r ((m + 1) * p - 1) ((i.1 + 1) * p) ((m - j.1) * p)

/-- Reference dual vector `ỹ_j` (0-indexed: `j.1 + 1` corresponds to 1-indexed `j`). -/
noncomputable def yTilde (r p m : ℕ) (j : Fin m) : ℝ :=
  ((Nat.choose ((m + 1) * p - 1) (p - 1) : ℝ) *
    (∏ h ∈ Finset.Icc 2 (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
    (∏ h ∈ Finset.Icc 1 (j.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
    (r : ℝ) ^ (j.1 + 1)

/-- Reference primal vector `ã_i` (0-indexed: `i.1 + 1` corresponds to 1-indexed `i`). -/
noncomputable def aTilde (r p m : ℕ) (i : Fin m) : ℝ :=
  ((Nat.choose ((m + 1) * p - 1) ((i.1 + 1) * p - 1) : ℝ) *
    (∏ h ∈ Finset.Icc (i.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
    (∏ h ∈ Finset.Icc (i.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
    (r : ℝ) ^ (m - i.1)

lemma yTilde_last (r p m : ℕ) (hm : 1 ≤ m) :
    yTilde r p m ⟨m - 1, by omega⟩ = ckp m p * (r : ℝ) ^ m := by
  unfold yTilde ckp
  have hm1 : m - 1 + 1 = m := by omega
  rw [hm1]
  -- Reindex ∏_{h ∈ Icc 2 m} choose ((m+2-h)p - 1) (p - 1) with choose ((m+1)p - 1) (p - 1)
  have hprod : (Nat.choose ((m + 1) * p - 1) (p - 1) : ℝ) *
      (∏ h ∈ Finset.Icc 2 m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) =
      ∏ t ∈ Finset.Icc 2 (m + 1), (Nat.choose (t * p - 1) (p - 1) : ℝ) := by
    have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
    rw [hsplit, Finset.prod_insert hnot]
    congr 1
    refine Finset.prod_bij (fun h _ => m + 2 - h) ?_ ?_ ?_ ?_
    · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
    · intro h₁ hh₁ h₂ hh₂ heq; simp only [Finset.mem_Icc] at hh₁ hh₂; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht
      refine ⟨m + 2 - t, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro h _; rfl
  rw [hprod]

lemma yTilde_pos (r p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) (hr : 1 ≤ r) (j : Fin m) :
    0 < yTilde r p m j := by
  unfold yTilde
  refine mul_pos (div_pos (mul_pos ?_ ?_) ?_) (pow_pos (Nat.cast_pos.mpr hr) _)
  · exact Nat.cast_pos.mpr (Nat.choose_pos (by
      have : p ≤ (m + 1) * p := Nat.le_mul_of_pos_left p (by omega)
      omega))
  · refine Finset.prod_pos fun h hh => ?_
    have hh' := Finset.mem_Icc.mp hh
    exact Nat.cast_pos.mpr (Nat.choose_pos (by
      have : p ≤ (m + 2 - h) * p := Nat.le_mul_of_pos_left p (by omega)
      omega))
  · refine Finset.prod_pos fun h hh => ?_
    have hh' := Finset.mem_Icc.mp hh
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))

lemma aTilde_pos (r p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) (hr : 1 ≤ r) (i : Fin m) :
    0 < aTilde r p m i := by
  unfold aTilde
  refine mul_pos (div_pos (mul_pos ?_ ?_) ?_) (pow_pos (Nat.cast_pos.mpr hr) _)
  · exact Nat.cast_pos.mpr (Nat.choose_pos (by
      have : i.1 + 1 ≤ m + 1 := by omega
      have : (i.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p this
      omega))
  · refine Finset.prod_pos fun h hh => ?_
    have hh' := Finset.mem_Icc.mp hh
    exact Nat.cast_pos.mpr (Nat.choose_pos (by
      have : p ≤ (m + 2 - h) * p := Nat.le_mul_of_pos_left p (by omega)
      omega))
  · refine Finset.prod_pos fun h hh => ?_
    have hh' := Finset.mem_Icc.mp hh
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))

/-- Step ratio of `yTilde`: for `j.1 ≥ 1`,
`yTilde j = (choose ((m + 1 - j.1) * p - 1) (p - 1) * r / ((j.1 + 1) * (m - j.1) * p^2)) * yTilde (j - 1)`. -/
lemma yTilde_step (r p m : ℕ) (j : Fin m) (hj : 1 ≤ j.1) :
    yTilde r p m j =
      ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) * (r : ℝ) /
        (((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ)) *
      yTilde r p m ⟨j.1 - 1, by omega⟩ := by
  unfold yTilde
  have hj1 : j.1 - 1 + 1 = j.1 := by omega
  rw [hj1]
  have hnum : ∏ h ∈ Finset.Icc 2 (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) =
      (Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
        ∏ h ∈ Finset.Icc 2 j.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) := by
    have hsp : Finset.Icc 2 (j.1 + 1) = insert (j.1 + 1) (Finset.Icc 2 j.1) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : j.1 + 1 ∉ Finset.Icc 2 j.1 := by simp
    rw [hsp, Finset.prod_insert hnot]
    have : m + 2 - (j.1 + 1) = m + 1 - j.1 := by omega
    rw [this]
  have hden : ∏ h ∈ Finset.Icc 1 (j.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) =
      (((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) *
        ∏ h ∈ Finset.Icc 1 j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) := by
    have hsp : Finset.Icc 1 (j.1 + 1) = insert (j.1 + 1) (Finset.Icc 1 j.1) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : j.1 + 1 ∉ Finset.Icc 1 j.1 := by simp
    rw [hsp, Finset.prod_insert hnot]
    have : m + 1 - (j.1 + 1) = m - j.1 := by omega
    rw [this]
  rw [hnum, hden, pow_succ]
  ring

/-- Step ratio of `aTilde`: for `i.1 + 1 < m`,
`aTilde i / choose k ℓ_i = (choose ((m - i.1) * p - 1) (p - 1) * r / ((i.1 + 1) * (m - i.1) * p^2)) * (aTilde (i + 1) / choose k ℓ_{i+1})`. -/
lemma aTilde_step (r p m : ℕ) (hp : 2 ≤ p) (i : Fin m) (hi : i.1 + 1 < m) :
    let k := (m + 1) * p - 1
    aTilde r p m i / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ) =
      ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) * (r : ℝ) /
        (((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ)) *
      (aTilde r p m ⟨i.1 + 1, hi⟩ / (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) := by
  intro k
  have hc1 : (Nat.choose k ((i.1 + 1) * p - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by
      have : (i.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega)
      omega)).ne'
  have hc2 : (Nat.choose k ((i.1 + 2) * p - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by
      have : (i.1 + 2) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega)
      omega)).ne'
  unfold aTilde
  have h1 : ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) *
      (∏ h ∈ Finset.Icc (i.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
      (∏ h ∈ Finset.Icc (i.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
      (r : ℝ) ^ (m - i.1) / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ) =
      ((∏ h ∈ Finset.Icc (i.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
      (∏ h ∈ Finset.Icc (i.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
      (r : ℝ) ^ (m - i.1) := by field_simp [hc1]
  have h2 : ((Nat.choose k ((i.1 + 2) * p - 1) : ℝ) *
      (∏ h ∈ Finset.Icc (i.1 + 3) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
      (∏ h ∈ Finset.Icc (i.1 + 2) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
      (r : ℝ) ^ (m - (i.1 + 1)) / (Nat.choose k ((i.1 + 2) * p - 1) : ℝ) =
      ((∏ h ∈ Finset.Icc (i.1 + 3) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
      (∏ h ∈ Finset.Icc (i.1 + 2) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
      (r : ℝ) ^ (m - (i.1 + 1)) := by field_simp [hc2]
  have hi2 : i.1 + 1 + 1 = i.1 + 2 := by omega
  have hi3 : i.1 + 1 + 2 = i.1 + 3 := by omega
  change _ = _
  rw [show ((m + 1) * p - 1) = k from rfl, h1]
  simp only [hi2, hi3]
  rw [h2]
  have hnum : ∏ h ∈ Finset.Icc (i.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) =
      (Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
        ∏ h ∈ Finset.Icc (i.1 + 3) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) := by
    have hsp : Finset.Icc (i.1 + 2) m = insert (i.1 + 2) (Finset.Icc (i.1 + 3) m) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : i.1 + 2 ∉ Finset.Icc (i.1 + 3) m := by simp
    rw [hsp, Finset.prod_insert hnot]
    have : m + 2 - (i.1 + 2) = m - i.1 := by omega
    rw [this]
  have hden : ∏ h ∈ Finset.Icc (i.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) =
      (((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) *
        ∏ h ∈ Finset.Icc (i.1 + 2) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) := by
    have hsp : Finset.Icc (i.1 + 1) m = insert (i.1 + 1) (Finset.Icc (i.1 + 2) m) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : i.1 + 1 ∉ Finset.Icc (i.1 + 2) m := by simp
    rw [hsp, Finset.prod_insert hnot]
    have : m + 1 - (i.1 + 1) = m - i.1 := by omega
    rw [this]
  have hpow : (r : ℝ) ^ (m - i.1) = (r : ℝ) * (r : ℝ) ^ (m - (i.1 + 1)) := by
    have : m - i.1 = (m - (i.1 + 1)) + 1 := by omega
    rw [this, pow_succ']
  rw [hnum, hden, hpow]
  ring

/-! ## Elementary Power/Bernoulli Bounds for Steps 2–5 -/

lemma one_sub_pow_ge (ε : ℝ) (n : ℕ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    calc 1 - ((m : ℝ) + 1) * ε ≤ (1 - (m : ℝ) * ε) * (1 - ε) := by
          have : 0 ≤ (m : ℝ) * ε ^ 2 := by positivity
          linarith
      _ ≤ (1 - ε) ^ m * (1 - ε) := mul_le_mul_of_nonneg_right ih (by linarith)

lemma one_add_pow_le (ε : ℝ) (n : ℕ) (hε0 : 0 ≤ ε) (hnε : (n : ℝ) * ε ≤ 1 / 2) :
    (1 + ε) ^ n ≤ 1 + 2 * (n : ℝ) * ε := by
  have hrec : (1 + ε) ^ n * (1 - (n : ℝ) * ε) ≤ 1 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      rw [Nat.cast_succ] at hnε
      have h1 : (m : ℝ) * ε ≤ 1 / 2 := by nlinarith
      have hih := ih h1
      have hnn : 0 ≤ (1 + ε) ^ m := by positivity
      have hstep : (1 + ε) * (1 - ((m : ℝ) + 1) * ε) ≤ 1 - (m : ℝ) * ε := by
        have : 0 ≤ ((m : ℝ) + 1) * ε ^ 2 := by positivity
        linarith
      calc (1 + ε) ^ m * (1 + ε) * (1 - ((m : ℝ) + 1) * ε)
          = (1 + ε) ^ m * ((1 + ε) * (1 - ((m : ℝ) + 1) * ε)) := by ring
        _ ≤ (1 + ε) ^ m * (1 - (m : ℝ) * ε) := mul_le_mul_of_nonneg_left hstep hnn
        _ ≤ 1 := hih
  have hden : 0 < 1 - (n : ℝ) * ε := by linarith
  have h1 : (1 + ε) ^ n ≤ 1 / (1 - (n : ℝ) * ε) := (le_div_iff₀ hden).mpr hrec
  have h2 : 1 / (1 - (n : ℝ) * ε) ≤ 1 + 2 * (n : ℝ) * ε := by
    rw [div_le_iff₀ hden]
    have : 0 ≤ (n : ℝ) * ε * (1 - 2 * (n : ℝ) * ε) := mul_nonneg (by positivity) (by linarith)
    linarith
  exact h1.trans h2

/-! ## Theorem 2 (`thm:exact-theta`): Exact Primal–Dual Formula and `32 k^9 / r` Squeeze -/

lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

lemma one_le_prod_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact one_le_mul_of_one_le_of_one_le ha1 hs1

lemma choose_le_pow_self (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n k)

set_option maxHeartbeats 4800000 in
/-- **Theorem 2 (`thm:exact-theta`)**: For all `p ≥ 2`, `m ≥ 1`, `k = (m + 1) p - 1`,
and `r ≥ 64 k^9`:
1. The normalized Eberlein submatrix `A` is invertible (`IsUnit A.det`).
2. `∃ y, A *ᵥ y = -1 ∧ lovaszTheta (modIntGraph r k p)ᶜ = 1 + ∑ i, y i`.
3. `(1 - 17 k^9 / r) * ckp m p * r^m ≤ lovaszTheta (modIntGraph r k p)ᶜ ≤ (1 + 32 k^9 / r) * ckp m p * r^m`. -/
private theorem exact_lovasz_theta_modIntGraph_tight (hJSDP : JohnsonSchemeSDP)
    (r p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hr : 64 * ((m + 1) * p - 1) ^ 9 ≤ r) :
    let k := (m + 1) * p - 1
    let A := eberleinSubmatrix r p m
    IsUnit A.det ∧ 0 < ckp m p * (r : ℝ) ^ m ∧
    ∃ y : Fin m → ℝ,
      A.mulVec y = (fun _ => -1) ∧
      lovaszTheta (modIntGraph r k p)ᶜ = 1 + ∑ i : Fin m, y i ∧
      (1 - 17 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m p * (r : ℝ) ^ m ≤
        lovaszTheta (modIntGraph r k p)ᶜ ∧
      lovaszTheta (modIntGraph r k p)ᶜ ≤
        (1 + 32 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m p * (r : ℝ) ^ m := by
  intro k A
  have hk3 : 3 ≤ k := by
    dsimp only [k]; have : 4 ≤ (m + 1) * p := by nlinarith
    omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hr_ge : 64 * (k : ℝ) ^ 9 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by
    have : 0 < 64 * (k : ℝ) ^ 9 := by positivity
    linarith
  have hr_eb : 2 * k + 2 * k ^ 3 ≤ r := by
    have hr' : 64 * k ^ 9 ≤ r := hr
    have h1 : k ^ 3 ≤ k ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : k ≤ k ^ 9 := le_trans (Nat.le_self_pow (by omega : 3 ≠ 0) k) h1
    omega
  have hr_2k_half : (r : ℝ) / 2 ≤ (r : ℝ) - 2 * (k : ℝ) := by
    have : (4 : ℝ) * (k : ℝ) ≤ (r : ℝ) := by
      have : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_trans (by linarith) (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ 9))
      linarith
    linarith
  -- Split A = L + U
  let L : Matrix (Fin m) (Fin m) ℝ := fun j i => if i.1 ≤ j.1 then A j i else 0
  let U : Matrix (Fin m) (Fin m) ℝ := fun j i => if j.1 < i.1 then A j i else 0
  have hA_eq : A = L + U := by
    ext j i
    change A j i = L j i + U j i
    dsimp only [L, U]
    by_cases h : i.1 ≤ j.1
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  set δ : ℝ := 4 * (k : ℝ) ^ 3 / (r : ℝ)
  set ε₀ : ℝ := 3 * δ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / (16 * (k : ℝ) ^ 6) := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hr_pos (by positivity)]
    have : 4 * (k : ℝ) ^ 3 * (16 * (k : ℝ) ^ 6) = 64 * (k : ℝ) ^ 9 := by ring
    linarith
  have hδ_lt : δ ≤ 1 / 432 := by
    refine hδ_le.trans ?_
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    have : (27 : ℝ) ≤ (k : ℝ) ^ 6 := by
      have h3 : (3 : ℝ) ^ 6 ≤ (k : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hk_ge3R 6
      norm_num at h3; linarith
    nlinarith
  have h2k3_le_δ : 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)) ≤ δ := by
    dsimp only [δ]
    have hden_pos : 0 < (r : ℝ) - 2 * (k : ℝ) := by linarith
    calc 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))
        ≤ 2 * (k : ℝ) ^ 3 / ((r : ℝ) / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hr_2k_half
      _ = 4 * (k : ℝ) ^ 3 / (r : ℝ) := by ring
  -- Entry bounds on L and U from Lemma 4
  have hL_diag_bounds : ∀ j : Fin m,
      (1 - δ) * ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) /
        ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) ≤ -L j j ∧
      -L j j ≤ (1 / (1 - δ)) * ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) /
        ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) := by
    intro j
    have hts : (j.1 + 1) * p + (m - j.1) * p = k + 1 := by
      dsimp only [k]
      have h1 : (j.1 + 1) + (m - j.1) = m + 1 := by omega
      have h2 : (j.1 + 1) * p + (m - j.1) * p = (m + 1) * p := by rw [← Nat.add_mul, h1]
      have h3 : 1 ≤ (m + 1) * p := by nlinarith
      omega
    have heb := eberlein_diagonal r k ((j.1 + 1) * p) ((m - j.1) * p) hk3 hr_eb
      (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) hts
    have hLjj : L j j = normEberlein r k ((j.1 + 1) * p) ((m - j.1) * p) := by
      dsimp only [L, A, eberleinSubmatrix, k]; rw [if_pos le_rfl]
    rw [hLjj]
    have hch_symm : Nat.choose k ((m - j.1) * p) = Nat.choose k ((j.1 + 1) * p - 1) := by
      have hpos1 : 1 ≤ (j.1 + 1) * p := Nat.mul_pos (by omega) (by omega)
      have : k - (m - j.1) * p = (j.1 + 1) * p - 1 := by omega
      rw [← this, Nat.choose_symm (by omega)]
    rw [hch_symm] at heb
    have hprod_eq : (((j.1 + 1) * p : ℕ) : ℝ) * (((m - j.1) * p : ℕ) : ℝ) =
        (((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hprod_eq] at heb
    have hch_pos : (0 : ℝ) < Nat.choose k ((j.1 + 1) * p - 1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hrk_pos : 0 < (r : ℝ) - (k : ℝ) := by linarith
    have hrk_le_r : (r : ℝ) - (k : ℝ) ≤ (r : ℝ) := by linarith
    have h1mδ_r : (1 - δ) * (r : ℝ) ≤ (r : ℝ) - (k : ℝ) := by
      have hkr : (k : ℝ) ≤ δ * (r : ℝ) := by
        dsimp only [δ]; rw [div_mul_cancel₀ _ hr_pos.ne']
        have : (k : ℝ) ≤ (k : ℝ) ^ 3 := le_trans (by linarith) (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ 3))
        linarith
      linarith
    constructor
    · refine le_trans ?_ heb.1
      have h1 : 1 - δ ≤ 1 - 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ)) := by linarith
      have h2 : (((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ)) ≤
          (((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * ((r : ℝ) - (k : ℝ))) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hch_pos hrk_pos)
          (mul_le_mul_of_nonneg_left hrk_le_r hch_pos.le)
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    · refine heb.2.trans ?_
      rw [one_div_mul_eq_div, div_div]
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (mul_pos hch_pos hr_pos) (by linarith)) ?_
      have : (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ) * (1 - δ) =
          (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * ((1 - δ) * (r : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h1mδ_r hch_pos.le
  have hL_sub_bounds : ∀ j i : Fin m, i.1 < j.1 →
      (1 - δ) * ((Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) /
        (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) ≤ L j i ∧
      L j i ≤ (Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) /
        (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) := by
    intro j i hij
    have hts : (i.1 + 1) * p + (m - j.1) * p ≤ k := by
      dsimp only [k]
      have h1 : (i.1 + 1) + (m - j.1) ≤ m := by omega
      have h2 : (i.1 + 1) * p + (m - j.1) * p ≤ m * p := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right p h1
      have h3 : m * p + 1 ≤ (m + 1) * p := by rw [Nat.add_mul, one_mul]; omega
      omega
    have heb := eberlein_subdiagonal r k ((i.1 + 1) * p) ((m - j.1) * p) hk3 hr_eb
      (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) hts
    have hLji : L j i = normEberlein r k ((i.1 + 1) * p) ((m - j.1) * p) := by
      dsimp only [L, A, eberleinSubmatrix, k]; rw [if_pos hij.le]
    rw [hLji]
    have hch_symm : Nat.choose k ((m - j.1) * p) = Nat.choose k ((j.1 + 1) * p - 1) := by
      have : k - (m - j.1) * p = (j.1 + 1) * p - 1 := by
        dsimp only [k]
        have h1 : (j.1 + 1) + (m - j.1) = m + 1 := by omega
        have h2 : (j.1 + 1) * p + (m - j.1) * p = (m + 1) * p := by rw [← Nat.add_mul, h1]
        have h3 : 1 ≤ (m + 1) * p := by nlinarith
        omega
      rw [← this, Nat.choose_symm (by
        dsimp only [k]
        have h1 : (m - j.1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
        have h2 : m * p + 1 ≤ (m + 1) * p := by rw [Nat.add_mul, one_mul]; omega
        omega)]
    rw [hch_symm] at heb
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) heb.1, heb.2⟩
  have hU_sup_bounds : ∀ j i : Fin m, j.1 < i.1 →
      |U j i| ≤ 2 * (k : ℝ) ^ (2 * ((i.1 - j.1) * p + 1)) /
        ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ) ^ ((i.1 - j.1) * p + 1)) := by
    intro j i hji
    have hts : k + 2 ≤ (i.1 + 1) * p + (m - j.1) * p := by
      dsimp only [k]
      have h1 : (i.1 + 1) + (m - j.1) = (m + 1) + (i.1 - j.1) := by omega
      have h2 : (i.1 + 1) * p + (m - j.1) * p = (m + 1) * p + (i.1 - j.1) * p := by
        rw [← Nat.add_mul, h1, Nat.add_mul]
      have h3 : 2 ≤ (i.1 - j.1) * p := by
        have : 1 ≤ i.1 - j.1 := by omega
        nlinarith
      omega
    have hu0 : (i.1 + 1) * p + (m - j.1) * p - k = (i.1 - j.1) * p + 1 := by
      dsimp only [k]
      have h1 : (i.1 + 1) + (m - j.1) = (m + 1) + (i.1 - j.1) := by omega
      have h2 : (i.1 + 1) * p + (m - j.1) * p = (m + 1) * p + (i.1 - j.1) * p := by
        rw [← Nat.add_mul, h1, Nat.add_mul]
      have h3 : 1 ≤ (m + 1) * p := by nlinarith
      omega
    have hti_le : (i.1 + 1) * p ≤ k := by
      dsimp only [k]
      have h1 : (i.1 + 1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
      have h2 : m * p + 1 ≤ (m + 1) * p := by rw [Nat.add_mul, one_mul]; omega
      omega
    have hsj_le : (m - j.1) * p ≤ k := by
      dsimp only [k]
      have h1 : (m - j.1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
      have h2 : m * p + 1 ≤ (m + 1) * p := by rw [Nat.add_mul, one_mul]; omega
      omega
    have heb := eberlein_superdiagonal r k ((i.1 + 1) * p) ((m - j.1) * p) hk3 hr_eb
      (Nat.mul_pos (by omega) (by omega)) hti_le (Nat.mul_pos (by omega) (by omega)) hsj_le hts
    have hUji : U j i = normEberlein r k ((i.1 + 1) * p) ((m - j.1) * p) := by
      dsimp only [U, A, eberleinSubmatrix, k]; rw [if_pos hji]
    rw [hUji]
    have hch_symm : Nat.choose k ((m - j.1) * p) = Nat.choose k ((j.1 + 1) * p - 1) := by
      have : k - (m - j.1) * p = (j.1 + 1) * p - 1 := by
        dsimp only [k]
        have h1 : (j.1 + 1) + (m - j.1) = m + 1 := by omega
        have h2 : (j.1 + 1) * p + (m - j.1) * p = (m + 1) * p := by rw [← Nat.add_mul, h1]
        have h3 : 1 ≤ (m + 1) * p := by nlinarith
        omega
      rw [← this, Nat.choose_symm hsj_le]
    simpa only [hu0, hch_symm] using heb
  -- Sign conditions on L and U for Lemma 3
  have hL_lower : ∀ j i : Fin m, j.1 < i.1 → L j i = 0 := fun j i h => by
    dsimp only [L]; rw [if_neg (by omega)]
  have hL_diag : ∀ j : Fin m, L j j < 0 := fun j => by
    have h1 := (hL_diag_bounds j).1
    have hpos : 0 < (1 - δ) * ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) /
        ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) := by
      refine mul_pos (by linarith) (div_pos (Nat.cast_pos.mpr ?_) (mul_pos ?_ hr_pos))
      · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
      · exact Nat.cast_pos.mpr (Nat.choose_pos (by
          dsimp only [k]
          have : (j.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega)
          omega))
    linarith
  have hL_off : ∀ j i : Fin m, i.1 < j.1 → 0 ≤ L j i := fun j i hij =>
    le_trans (mul_nonneg (by linarith) (by positivity)) (hL_sub_bounds j i hij).1
  have hU_upper : ∀ j i : Fin m, i.1 ≤ j.1 → U j i = 0 := fun j i h => by
    dsimp only [U]; rw [if_neg (by omega)]
  -- Apply Lemma 3 to A = L + U and Aᵀ = Lᵀ + Uᵀ
  have hM_dual := m_matrix_perturbation L U hL_lower hL_diag hL_off hU_upper
  have hM_primal := m_matrix_perturbation_transpose L U hL_lower hL_diag hL_off hU_upper
  set y₀ : Fin m → ℝ := fwdSolve (-L) (fun _ => 1)
  let L' : Matrix (Fin m) (Fin m) ℝ := fun j i => L i.rev j.rev
  set a₀ : Fin m → ℝ := fun i => fwdSolve (-L') (fun _ => 1) i.rev
  have hy₀_pos : ∀ j : Fin m, 0 < y₀ j := hM_dual.1
  have hy₀_eq : (-L).mulVec y₀ = fun _ => 1 := hM_dual.2.1
  have ha₀_pos : ∀ i : Fin m, 0 < a₀ i := hM_primal.1
  have ha₀_eq : (-Lᵀ).mulVec a₀ = fun _ => 1 := hM_primal.2.1
  -- Helper: h * (m + 1 - h) * p^2 ≤ k^2 for 1 ≤ h ≤ m
  have hquad_le_k2 : ∀ h : ℕ, 1 ≤ h → h ≤ m → ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    intro h h1 hm'
    have hnat : h * (m + 1 - h) * p ^ 2 ≤ k ^ 2 := by
      -- 4 * h * (m + 1 - h) ≤ (m + 1)^2, so h * (m + 1 - h) * p^2 ≤ ((m+1)p)^2 / 4 ≤ ((m+1)p - 1)^2 = k^2
      have h4 : 4 * (h * (m + 1 - h)) ≤ (m + 1) ^ 2 := by
        zify [show h ≤ m + 1 by omega]
        have hsq : ((m + 1 : ℤ) - 2 * (h : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
        linarith only [hsq]
      have hmp : (m + 1) * p = k + 1 := by
        dsimp only [k]; have : 1 ≤ (m + 1) * p := Nat.mul_pos (by omega) (by omega); omega
      have h4k : 4 * (h * (m + 1 - h) * p ^ 2) ≤ (k + 1) ^ 2 := by
        calc 4 * (h * (m + 1 - h) * p ^ 2) = (4 * (h * (m + 1 - h))) * p ^ 2 := by ring
          _ ≤ (m + 1) ^ 2 * p ^ 2 := Nat.mul_le_mul_right _ h4
          _ = ((m + 1) * p) ^ 2 := by ring
          _ = (k + 1) ^ 2 := by rw [hmp]
      have hkk : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith only [hk3]
      exact Nat.le_of_mul_le_mul_left (h4k.trans hkk) (by omega)
    exact_mod_cast hnat
  -- Step 2a: Forward induction for y₀: (1 - ε₀)^(j+1) * yTilde j ≤ y₀ j ≤ (1 + ε₀)^(j+1) * yTilde j
  have hy₀_bounds : ∀ j : Fin m,
      (1 - ε₀) ^ (j.1 + 1) * yTilde r p m j ≤ y₀ j ∧
      y₀ j ≤ (1 + ε₀) ^ (j.1 + 1) * yTilde r p m j := by
    intro j
    induction hj : j.1 using Nat.strong_induction_on generalizing j with
    | _ jn ih =>
      have hLjj_pos : 0 < -L j j := neg_pos.mpr (hL_diag j)
      have hy₀_rec : (-L j j) * y₀ j = 1 + ∑ i : Fin m, if i.1 < j.1 then L j i * y₀ i else 0 := by
        have h1 := congrFun hy₀_eq j
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, neg_mul] at h1
        have hsplit : ∑ i : Fin m, -(L j i * y₀ i) =
            -(L j j * y₀ j) - ∑ i : Fin m, if i.1 < j.1 then L j i * y₀ i else 0 := by
          have h2 : ∑ i : Fin m, L j i * y₀ i =
              L j j * y₀ j + ∑ i : Fin m, if i.1 < j.1 then L j i * y₀ i else 0 := by
            have hdiag_sum : L j j * y₀ j = ∑ i : Fin m, if j = i then L j i * y₀ i else 0 := by simp
            rw [hdiag_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
            · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
              simp [hne, hlt]
            · have : j = i := Fin.ext heq.symm; subst this; simp
            · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hgt
              simp [hne, show ¬ i.1 < j.1 by omega, hL_lower j i hgt]
          rw [Finset.sum_neg_distrib, h2]; ring
        linarith
      rcases jn with _ | jn'
      · -- Base case j.1 = 0
        have hsum0 : (∑ i : Fin m, if i.1 < j.1 then L j i * y₀ i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega)]
        rw [hsum0, add_zero] at hy₀_rec
        have hyT0 : yTilde r p m j =
            ((Nat.choose k (p - 1) : ℝ) * (r : ℝ)) / ((m * p ^ 2 : ℕ) : ℝ) := by
          unfold yTilde; rw [hj]; simp [k]; ring
        have hdiag0 := hL_diag_bounds j
        rw [hj] at hdiag0
        simp only [zero_add, Nat.sub_zero, one_mul] at hdiag0
        have hch_pos : (0 : ℝ) < Nat.choose k (p - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by
          dsimp only [k]; have : 2 * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
        have hmp2_pos : (0 : ℝ) < ((m * p ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by positivity))
        have hprod_id : ((((m * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (p - 1) : ℝ) * (r : ℝ)))) * yTilde r p m j = 1 := by
          rw [hyT0]; field_simp [hch_pos.ne', hr_pos.ne', hmp2_pos.ne']
        simp only [hj, zero_add, pow_one]
        constructor
        · -- (1 - ε₀) * yTilde j ≤ y₀ j
          have h1 : (1 - δ) * yTilde r p m j ≤ y₀ j := by
            have hup := hdiag0.2
            have hmul := mul_le_mul_of_nonneg_right hup (hy₀_pos j).le
            rw [hy₀_rec] at hmul
            have h2 : (1 - δ) ≤ ((((m * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (p - 1) : ℝ) * (r : ℝ)))) * y₀ j := by
              rw [one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hmul
              linarith
            have h3 := mul_le_mul_of_nonneg_right h2 (yTilde_pos r p m hp hm (by omega) j).le
            have h4 : ((((m * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (p - 1) : ℝ) * (r : ℝ)))) * y₀ j * yTilde r p m j = y₀ j := by
              calc _ = ((((m * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (p - 1) : ℝ) * (r : ℝ))) * yTilde r p m j) * y₀ j := by ring
                _ = 1 * y₀ j := by rw [hprod_id]
                _ = y₀ j := one_mul _
            linarith
          nlinarith [yTilde_pos r p m hp hm (by omega) j]
        · -- y₀ j ≤ (1 + ε₀) * yTilde j
          have h1 : y₀ j ≤ (1 / (1 - δ)) * yTilde r p m j := by
            have hlo := hdiag0.1
            have hmul := mul_le_mul_of_nonneg_right hlo (hy₀_pos j).le
            rw [hy₀_rec] at hmul
            have h3 := mul_le_mul_of_nonneg_right hmul (yTilde_pos r p m hp hm (by omega) j).le
            have h4 : (1 - δ) * ((((m * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (p - 1) : ℝ) * (r : ℝ)))) * y₀ j * yTilde r p m j =
                (1 - δ) * y₀ j := by
              calc _ = (1 - δ) * ((((m * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (p - 1) : ℝ) * (r : ℝ))) * yTilde r p m j) * y₀ j := by ring
                _ = (1 - δ) * 1 * y₀ j := by rw [hprod_id]
                _ = (1 - δ) * y₀ j := by ring
            rw [one_mul] at h3
            rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
            linarith
          have hfrac : 1 / (1 - δ) ≤ 1 + ε₀ := by
            rw [div_le_iff₀ (by linarith)]; dsimp only [ε₀]; nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_right hfrac (yTilde_pos r p m hp hm (by omega) j).le)
      · -- Inductive step j.1 = jn' + 1 ≥ 1
        let jprev : Fin m := ⟨jn', by omega⟩
        have hjprev_val : jprev.1 = jn' := rfl
        have hih_prev := ih jn' (by omega) jprev rfl
        have hstep := yTilde_step r p m j (by omega)
        have hjprev_eq : (⟨j.1 - 1, by omega⟩ : Fin m) = jprev := Fin.ext (by simp only [hjprev_val]; omega)
        rw [hjprev_eq] at hstep
        have hdiag_j := hL_diag_bounds j
        have hsub_prev := hL_sub_bounds j jprev (by omega)
        have hch_prev : k - (jprev.1 + 1) * p = (m + 1 - j.1) * p - 1 := by
          dsimp only [k]
          have h1 : (jprev.1 + 1) + (m + 1 - j.1) = m + 1 := by omega
          have h2 : (jprev.1 + 1) * p + (m + 1 - j.1) * p = (m + 1) * p := by rw [← Nat.add_mul, h1]
          have h3 : 1 ≤ (m + 1 - j.1) * p := Nat.mul_pos (by omega) (by omega)
          omega
        have hch_prev_bin : Nat.choose (k - (jprev.1 + 1) * p) ((m - j.1) * p) =
            Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) := by
          rw [hch_prev]
          have hsym : ((m + 1 - j.1) * p - 1) - (m - j.1) * p = p - 1 := by
            have h1 : m + 1 - j.1 = (m - j.1) + 1 := by omega
            rw [h1, Nat.add_mul, one_mul]; omega
          rw [← hsym, Nat.choose_symm (by
            have h1 : m + 1 - j.1 = (m - j.1) + 1 := by omega
            rw [h1, Nat.add_mul, one_mul]; omega)]
        rw [hch_prev_bin] at hsub_prev
        have hch_lj_pos : (0 : ℝ) < Nat.choose k ((j.1 + 1) * p - 1) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by
            dsimp only [k]; have : (j.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
        have hquad_pos : (0 : ℝ) < (((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
        -- Key identity: (choose ((m+1-j)p-1) (p-1) / choose k ℓ_j) * yTilde jprev = (t_j s_j / (choose k ℓ_j * r)) * yTilde j
        have hmain_id :
            ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
              yTilde r p m jprev =
            ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
              yTilde r p m j := by
          rw [hstep]; field_simp [hch_lj_pos.ne', hr_pos.ne', hquad_pos.ne']
        constructor
        · -- Lower bound: keep only i = jprev in hy₀_rec
          have hkeep : L j jprev * y₀ jprev ≤ (-L j j) * y₀ j := by
            rw [hy₀_rec]
            have hterm_le : L j jprev * y₀ jprev ≤
                ∑ i : Fin m, if i.1 < j.1 then L j i * y₀ i else 0 := by
              have h1 : (if jprev.1 < j.1 then L j jprev * y₀ jprev else 0) ≤
                  ∑ i : Fin m, if i.1 < j.1 then L j i * y₀ i else 0 :=
                Finset.single_le_sum (f := fun i : Fin m => if i.1 < j.1 then L j i * y₀ i else 0)
                  (fun i _ => by
                    split_ifs with hlt
                    · exact mul_nonneg (hL_off j i hlt) (hy₀_pos i).le
                    · exact le_rfl) (Finset.mem_univ jprev)
              simpa [hjprev_val, hj] using h1
            linarith
          have hlo1 : (1 - δ) * (1 - ε₀) ^ j.1 *
              ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
              yTilde r p m j ≤ (-L j j) * y₀ j := by
            have h1_ε₀_nn : 0 ≤ 1 - ε₀ := by dsimp only [ε₀]; linarith
            calc (1 - δ) * (1 - ε₀) ^ j.1 *
                  ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
                  yTilde r p m j
                = (1 - δ) * ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                  ((1 - ε₀) ^ (jprev.1 + 1) * yTilde r p m jprev) := by
                    have : jprev.1 + 1 = j.1 := by omega
                    rw [this]; linear_combination (1 - δ) * (1 - ε₀) ^ j.1 * hmain_id.symm
              _ ≤ L j jprev * y₀ jprev :=
                  mul_le_mul hsub_prev.1 hih_prev.1
                    (mul_nonneg (pow_nonneg h1_ε₀_nn _) (yTilde_pos r p m hp hm (by omega) jprev).le)
                    (hL_off j jprev (by omega))
              _ ≤ (-L j j) * y₀ j := hkeep
          have hhi1 : (-L j j) * y₀ j ≤ (1 / (1 - δ)) *
              ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
              y₀ j := mul_le_mul_of_nonneg_right hdiag_j.2 (hy₀_pos j).le
          have hcoeff_pos : 0 < ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) /
              ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) := by positivity
          have hcancel : (1 - δ) ^ 2 * (1 - ε₀) ^ j.1 * yTilde r p m j ≤ y₀ j := by
            have h2 : (1 - δ) * (1 - ε₀) ^ j.1 * yTilde r p m j ≤ (1 / (1 - δ)) * y₀ j := by
              nlinarith [hlo1, hhi1, hcoeff_pos]
            have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - δ)
            have h4 : (1 - δ) * ((1 / (1 - δ)) * y₀ j) = y₀ j := by
              field_simp [(by linarith : 1 - δ ≠ 0)]
            linarith
          have hsq : 1 - ε₀ ≤ (1 - δ) ^ 2 := by dsimp only [ε₀]; nlinarith
          have hpow_ge : (1 - ε₀) ^ (j.1 + 1) ≤ (1 - δ) ^ 2 * (1 - ε₀) ^ j.1 := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right hsq (pow_nonneg (by dsimp only [ε₀]; linarith) j.1)
          simpa only [hj] using (mul_le_mul_of_nonneg_right hpow_ge (yTilde_pos r p m hp hm (by omega) j).le).trans hcancel
        · -- Upper bound: bound 1 + ∑_{i < j} L j i * y₀ i using Step 1 telescoping!
          -- For every i < jprev, ratio ≤ (δ/4)^(j.1 - i.1 - 1)
          have hratio_i : ∀ i : Fin m, i.1 < jprev.1 →
              ((Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) * yTilde r p m i) ≤
              (δ / 4) ^ (jprev.1 - i.1) *
                ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) * yTilde r p m jprev) := by
            intro i hi
            -- Telescoping product from i+1 to j:
            have htel := telescoping_binomial_bound p m (i.1 + 1) (j.1 + 1) hp (by omega) (by omega)
            -- Note: choose (k - (i+1)p) ((m-j)p) = choose ((m - i)p - 1) ((j - i)p - 1)
            have hch_eq : Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) =
                Nat.choose ((m + 1 - (i.1 + 1)) * p - 1) (((j.1 + 1) - (i.1 + 1)) * p - 1) := by
              have h1 : k - (i.1 + 1) * p = (m + 1 - (i.1 + 1)) * p - 1 := by
                dsimp only [k]
                have ha : (i.1 + 1) + (m + 1 - (i.1 + 1)) = m + 1 := by omega
                have hb : (i.1 + 1) * p + (m + 1 - (i.1 + 1)) * p = (m + 1) * p := by rw [← Nat.add_mul, ha]
                have hc : 1 ≤ (m + 1 - (i.1 + 1)) * p := Nat.mul_pos (by omega) (by omega)
                omega
              rw [h1]
              have h2 : ((m + 1 - (i.1 + 1)) * p - 1) - (m - j.1) * p = ((j.1 + 1) - (i.1 + 1)) * p - 1 := by
                have ha : (m - j.1) + ((j.1 + 1) - (i.1 + 1)) = m + 1 - (i.1 + 1) := by omega
                have hb : (m - j.1) * p + ((j.1 + 1) - (i.1 + 1)) * p = (m + 1 - (i.1 + 1)) * p := by
                  rw [← Nat.add_mul, ha]
                have hc : 1 ≤ ((j.1 + 1) - (i.1 + 1)) * p := Nat.mul_pos (by omega) (by omega)
                omega
              rw [← h2, Nat.choose_symm (by
                have ha : m - j.1 < m + 1 - (i.1 + 1) := by omega
                have hb : (m - j.1) * p + p ≤ (m + 1 - (i.1 + 1)) * p := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p ha
                omega)]
            -- Express yTilde jprev / yTilde i
            have hy_ratio : yTilde r p m jprev = yTilde r p m i *
                ((∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                 (∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
                (r : ℝ) ^ (jprev.1 - i.1) := by
              unfold yTilde
              have hsp1 : Finset.Icc 2 (jprev.1 + 1) = Finset.Icc 2 (i.1 + 1) ∪ Finset.Icc (i.1 + 2) (jprev.1 + 1) := by
                ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
              have hd1 : Disjoint (Finset.Icc 2 (i.1 + 1)) (Finset.Icc (i.1 + 2) (jprev.1 + 1)) := by
                rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
              have hsp2 : Finset.Icc 1 (jprev.1 + 1) = Finset.Icc 1 (i.1 + 1) ∪ Finset.Icc (i.1 + 2) (jprev.1 + 1) := by
                ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
              have hd2 : Disjoint (Finset.Icc 1 (i.1 + 1)) (Finset.Icc (i.1 + 2) (jprev.1 + 1)) := by
                rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
              rw [hsp1, Finset.prod_union hd1, hsp2, Finset.prod_union hd2]
              have hpow : (r : ℝ) ^ (jprev.1 + 1) = (r : ℝ) ^ (i.1 + 1) * (r : ℝ) ^ (jprev.1 - i.1) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]; ring
            rw [hy_ratio]
            have htelR : (Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) ≤
                (k : ℝ) ^ (jprev.1 - i.1) *
                  ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                    ∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) := by
              rw [hch_eq]
              have hprod_eq : ∏ h ∈ Finset.Icc (i.1 + 1 + 1) (j.1 + 1),
                    (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) =
                  (Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                    ∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) := by
                have hsp : Finset.Icc (i.1 + 1 + 1) (j.1 + 1) =
                    insert (j.1 + 1) (Finset.Icc (i.1 + 2) (jprev.1 + 1)) := by
                  ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : j.1 + 1 ∉ Finset.Icc (i.1 + 2) (jprev.1 + 1) := by
                  simp only [Finset.mem_Icc]; omega
                rw [hsp, Finset.prod_insert hnot]
                have hsub_j : m + 2 - (j.1 + 1) = m + 1 - j.1 := by omega
                rw [hsub_j]
              have hexp : (j.1 + 1) - (i.1 + 1) - 1 = jprev.1 - i.1 := by dsimp [jprev]; omega
              rw [← hprod_eq, ← hexp]
              have htel' : (Nat.choose ((m + 1 - (i.1 + 1)) * p - 1) (((j.1 + 1) - (i.1 + 1)) * p - 1) : ℝ) ≤
                  (k : ℝ) ^ ((j.1 + 1) - (i.1 + 1) - 1) *
                    ∏ h ∈ Finset.Icc (i.1 + 1 + 1) (j.1 + 1),
                      (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) := by
                simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr htel)
              exact htel'
            have hden_le : (∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) ≤
                ((k : ℝ) ^ 2) ^ (jprev.1 - i.1) := by
              have hcard : (Finset.Icc (i.1 + 2) (jprev.1 + 1)).card = jprev.1 - i.1 := by
                rw [Nat.card_Icc]; omega
              calc ∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)
                  ≤ ∏ _h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), (k : ℝ) ^ 2 :=
                    prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _)
                      (fun h hh => hquad_le_k2 h (by have := Finset.mem_Icc.mp hh; omega)
                        (by have := Finset.mem_Icc.mp hh; omega))
                _ = ((k : ℝ) ^ 2) ^ (jprev.1 - i.1) := by rw [Finset.prod_const, hcard]
            have hden_pos : 0 < ∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) :=
              Finset.prod_pos fun h hh => Nat.cast_pos.mpr (by
                have := Finset.mem_Icc.mp hh
                exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
            have hδ4_eq : δ / 4 = (k : ℝ) ^ 3 / (r : ℝ) := by dsimp only [δ]; ring
            rw [hδ4_eq]
            have hkr_eq : ((k : ℝ) ^ 3 / (r : ℝ)) ^ (jprev.1 - i.1) * (r : ℝ) ^ (jprev.1 - i.1) =
                (k : ℝ) ^ (jprev.1 - i.1) * ((k : ℝ) ^ 2) ^ (jprev.1 - i.1) := by
              rw [div_pow, div_mul_cancel₀ _ (pow_pos hr_pos _).ne', ← mul_pow]
              congr 1; ring
            have hprod_nn : 0 ≤ (Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                ∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            have hyi_pos := (yTilde_pos r p m hp hm (by omega) i).le
            calc (Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) * yTilde r p m i
                ≤ ((k : ℝ) ^ (jprev.1 - i.1) *
                    ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                      ∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ))) *
                    yTilde r p m i := mul_le_mul_of_nonneg_right htelR hyi_pos
              _ ≤ ((k : ℝ) ^ (jprev.1 - i.1) * ((k : ℝ) ^ 2) ^ (jprev.1 - i.1) /
                    (∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
                    ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                      ∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) *
                    yTilde r p m i := by
                    have hge1 : 1 ≤ ((k : ℝ) ^ 2) ^ (jprev.1 - i.1) /
                        (∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) :=
                      (one_le_div hden_pos).mpr hden_le
                    have hmul := mul_le_mul_of_nonneg_left hge1 (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (jprev.1 - i.1)) hprod_nn) hyi_pos)
                    rw [mul_one] at hmul
                    exact hmul.trans_eq (by ring)
              _ = ((k : ℝ) ^ 3 / (r : ℝ)) ^ (jprev.1 - i.1) *
                    ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                      (yTilde r p m i *
                        ((∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                         (∏ h ∈ Finset.Icc (i.1 + 2) (jprev.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
                        (r : ℝ) ^ (jprev.1 - i.1))) := by
                    rw [← hkr_eq]; ring
          -- Also the constant term 1 ≤ (δ/4)^j.1 * (choose ((m+1-j)p-1) (p-1) / choose k ℓ_j) * yTilde jprev
          -- (actually even simpler: 1 ≤ (δ/4) * (choose ((m+1-j)p-1) (p-1) / choose k ℓ_j) * yTilde jprev!)
          have h1_le : (1 : ℝ) ≤ (δ / 4) *
              ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
              yTilde r p m jprev := by
            have htel0 := telescoping_binomial_bound p m 0 (j.1 + 1) hp (by omega) (by omega)
            -- choose k ℓ_j = choose ((m+1)p - 1) ((j+1)p - 1) ≤ k^j * ∏_{h=1}^{j+1} choose ((m+2-h)p-1) (p-1)
            -- and yTilde jprev = (∏_{h=1}^j choose ... / ∏_{h=1}^j quad_h) * r^j
            -- So (choose ((m+1-j)p-1) (p-1) / choose k ℓ_j) * yTilde jprev ≥ (r / k^3)^j ≥ r / k^3 = 4 / δ!
            have htel0R : (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) ≤
                (k : ℝ) ^ j.1 *
                  ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                    (Nat.choose k (p - 1) : ℝ) *
                    ∏ h ∈ Finset.Icc 2 j.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) := by
              have hprod_eq : ∏ h ∈ Finset.Icc 1 (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) =
                  (Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                    (Nat.choose k (p - 1) : ℝ) *
                    ∏ h ∈ Finset.Icc 2 j.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) := by
                have hsp1 : Finset.Icc 1 (j.1 + 1) = insert (j.1 + 1) (Finset.Icc 1 j.1) := by
                  ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot1 : j.1 + 1 ∉ Finset.Icc 1 j.1 := by simp
                have hsp2 : Finset.Icc 1 j.1 = insert 1 (Finset.Icc 2 j.1) := by
                  ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot2 : 1 ∉ Finset.Icc 2 j.1 := by simp
                rw [hsp1, Finset.prod_insert hnot1, hsp2, Finset.prod_insert hnot2]
                have h1' : m + 2 - (j.1 + 1) = m + 1 - j.1 := by omega
                have h2' : m + 2 - 1 = m + 1 := by omega
                rw [h1', h2']; dsimp only [k]; ring
              rw [← hprod_eq]
              simpa [k, Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr htel0)
            have hden_le : ∏ h ∈ Finset.Icc 1 j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) ≤
                ((k : ℝ) ^ 2) ^ j.1 := by
              have hcard : (Finset.Icc 1 j.1).card = j.1 := by rw [Nat.card_Icc]; omega
              calc ∏ h ∈ Finset.Icc 1 j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)
                  ≤ ∏ _h ∈ Finset.Icc 1 j.1, (k : ℝ) ^ 2 :=
                    prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _)
                      (fun h hh => hquad_le_k2 h (Finset.mem_Icc.mp hh).1 (by have := Finset.mem_Icc.mp hh; omega))
                _ = ((k : ℝ) ^ 2) ^ j.1 := by rw [Finset.prod_const, hcard]
            have hden_pos : 0 < ∏ h ∈ Finset.Icc 1 j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) :=
              Finset.prod_pos fun h hh => Nat.cast_pos.mpr (by
                have := Finset.mem_Icc.mp hh
                exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
            have hpow_ge : (4 / δ) ≤ ((r : ℝ) / (k : ℝ) ^ 3) ^ j.1 := by
              have hbase : 1 ≤ (r : ℝ) / (k : ℝ) ^ 3 := by
                rw [one_le_div (by positivity)]
                have : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
                nlinarith
              have hge1 : (r : ℝ) / (k : ℝ) ^ 3 ≤ ((r : ℝ) / (k : ℝ) ^ 3) ^ j.1 := by
                simpa using pow_le_pow_right₀ hbase (show 1 ≤ j.1 by omega)
              have h4δ : 4 / δ = (r : ℝ) / (k : ℝ) ^ 3 := by
                dsimp only [δ]; field_simp [hr_pos.ne', hk_pos.ne']
              rw [h4δ]; exact hge1
            have hy_eq : yTilde r p m jprev =
                ((Nat.choose k (p - 1) : ℝ) *
                  (∏ h ∈ Finset.Icc 2 j.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                  (∏ h ∈ Finset.Icc 1 j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
                (r : ℝ) ^ j.1 := by
              unfold yTilde; have : jprev.1 + 1 = j.1 := by dsimp [jprev]; omega
              rw [this]
            have hprod_pos : 0 < (Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                (Nat.choose k (p - 1) : ℝ) *
                ∏ h ∈ Finset.Icc 2 j.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) := by
              refine mul_pos (mul_pos ?_ ?_) ?_
              · exact Nat.cast_pos.mpr (Nat.choose_pos (by
                  have : p ≤ (m + 1 - j.1) * p := Nat.le_mul_of_pos_left p (by omega); omega))
              · exact Nat.cast_pos.mpr (Nat.choose_pos (by
                  dsimp only [k]; have : 2 * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
              · refine Finset.prod_pos fun h hh => Nat.cast_pos.mpr (Nat.choose_pos (by
                  have := Finset.mem_Icc.mp hh
                  have : p ≤ (m + 2 - h) * p := Nat.le_mul_of_pos_left p (by omega); omega))
            have hratio_ge : ((r : ℝ) / (k : ℝ) ^ 3) ^ j.1 ≤
                ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                yTilde r p m jprev := by
              rw [hy_eq, div_pow]
              have hk3j : ((k : ℝ) ^ 3) ^ j.1 = (k : ℝ) ^ j.1 * ((k : ℝ) ^ 2) ^ j.1 := by
                rw [← mul_pow]; congr 1; ring
              rw [hk3j]
              rw [div_le_iff₀ (by positivity)]
              have hLHS_le : (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) *
                  (∏ h ∈ Finset.Icc 1 j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) ≤
                  ((k : ℝ) ^ j.1 * ((k : ℝ) ^ 2) ^ j.1) *
                    ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                      (Nat.choose k (p - 1) : ℝ) *
                      ∏ h ∈ Finset.Icc 2 j.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) := by
                have := mul_le_mul htel0R hden_le hden_pos.le (by positivity)
                linarith
              have hdiv_ge : 1 ≤ ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) *
                  (Nat.choose k (p - 1) : ℝ) *
                  ∏ h ∈ Finset.Icc 2 j.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) *
                  ((k : ℝ) ^ j.1 * ((k : ℝ) ^ 2) ^ j.1) /
                  ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) *
                    (∏ h ∈ Finset.Icc 1 j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) := by
                rw [one_le_div (mul_pos hch_lj_pos hden_pos)]
                linarith
              have hmul := mul_le_mul_of_nonneg_left hdiv_ge (pow_nonneg hr_pos.le j.1)
              rw [mul_one] at hmul
              convert hmul using 1
              field_simp [hch_lj_pos.ne', hden_pos.ne']
            have hge4 : 4 / δ ≤ ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) /
                (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) * yTilde r p m jprev := hpow_ge.trans hratio_ge
            have := mul_le_mul_of_nonneg_left hge4 (by positivity : 0 ≤ δ / 4)
            have hcancel : (δ / 4) * (4 / δ) = 1 := by field_simp [hδ_pos.ne']
            linarith
          -- Sum all terms i < j plus the constant 1:
          have hsum_upper : 1 + (∑ i : Fin m, if i.1 < j.1 then L j i * y₀ i else 0) ≤
              (1 + ε₀) ^ j.1 * (1 + 3 * δ / 4) *
                ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
                yTilde r p m j := by
            have hfac_eq := hmain_id
            set M_term := ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) /
                (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) * yTilde r p m jprev
            have hM_pos : 0 < M_term := by
              dsimp only [M_term]
              exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by
                have : p ≤ (m + 1 - j.1) * p := Nat.le_mul_of_pos_left p (by omega); omega))) hch_lj_pos)
                (yTilde_pos r p m hp hm (by omega) jprev)
            have hsum_le : ∑ i : Fin m, (if i.1 < j.1 then L j i * y₀ i else 0) ≤
                (1 + ε₀) ^ j.1 * M_term * (1 + ∑ i : Fin m, if i.1 < jprev.1 then (δ / 4) ^ (jprev.1 - i.1) else 0) := by
              -- Split i = jprev and i < jprev
              have hsplit : ∑ i : Fin m, (if i.1 < j.1 then L j i * y₀ i else 0) =
                  L j jprev * y₀ jprev + ∑ i : Fin m, if i.1 < jprev.1 then L j i * y₀ i else 0 := by
                have hjp_sum : L j jprev * y₀ jprev = ∑ i : Fin m, if jprev = i then L j i * y₀ i else 0 := by simp
                rw [hjp_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases heq : jprev = i
                · subst heq; simp [jprev, hj]
                · have hne : i.1 ≠ jprev.1 := fun h => heq (Fin.ext h.symm)
                  by_cases hlt : i.1 < jprev.1
                  · simp [heq, hlt, show i.1 < j.1 by dsimp [jprev] at hlt; omega]
                  · simp [heq, hlt, show ¬ i.1 < j.1 by dsimp [jprev] at hlt hne; omega]
              rw [hsplit, mul_add, mul_one, Finset.mul_sum]
              refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
              · have h1 := hsub_prev.2
                have h2 := hih_prev.2
                have hexp : jprev.1 + 1 = j.1 := by dsimp [jprev]; omega
                rw [hexp] at h2
                calc L j jprev * y₀ jprev
                    ≤ ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                        ((1 + ε₀) ^ j.1 * yTilde r p m jprev) :=
                      mul_le_mul h1 h2 (hy₀_pos jprev).le (by positivity)
                  _ = (1 + ε₀) ^ j.1 * M_term := by dsimp only [M_term]; ring
              · split_ifs with hlt
                · have hsub_i := (hL_sub_bounds j i (by dsimp [jprev] at hlt; omega)).2
                  have hih_i := (ih i.1 (by dsimp [jprev] at hlt; omega) i rfl).2
                  have hpow_le : (1 + ε₀) ^ (i.1 + 1) ≤ (1 + ε₀) ^ j.1 :=
                    pow_le_pow_right₀ (by dsimp only [ε₀]; linarith) (by dsimp [jprev] at hlt; omega)
                  have hri := hratio_i i hlt
                  calc L j i * y₀ i
                      ≤ ((Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                          ((1 + ε₀) ^ j.1 * yTilde r p m i) :=
                        mul_le_mul hsub_i (hih_i.trans (mul_le_mul_of_nonneg_right hpow_le (yTilde_pos r p m hp hm (by omega) i).le))
                          (hy₀_pos i).le (by positivity)
                    _ = (1 + ε₀) ^ j.1 / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) *
                          ((Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) * yTilde r p m i) := by ring
                    _ ≤ (1 + ε₀) ^ j.1 / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) *
                          ((δ / 4) ^ (jprev.1 - i.1) *
                            ((Nat.choose ((m + 1 - j.1) * p - 1) (p - 1) : ℝ) * yTilde r p m jprev)) :=
                        mul_le_mul_of_nonneg_left hri (by positivity)
                    _ = (1 + ε₀) ^ j.1 * M_term * (δ / 4) ^ (jprev.1 - i.1) := by dsimp only [M_term]; ring
                · simp
            -- Geometric tail bound: ∑_{i < jprev} (δ/4)^(jprev - i) ≤ δ / 2
            have hgeom : (∑ i : Fin m, if i.1 < jprev.1 then (δ / 4) ^ (jprev.1 - i.1) else 0) ≤ δ / 2 := by
              have hsum_eq : (∑ i : Fin m, if i.1 < jprev.1 then (δ / 4) ^ (jprev.1 - i.1) else 0) =
                  (δ / 4) * ∑ t ∈ Finset.range jprev.1, (δ / 4) ^ t := by
                rw [Finset.mul_sum, ← Finset.sum_filter]
                refine Finset.sum_bij (fun i _ => jprev.1 - i.1 - 1) ?_ ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  simp only [Finset.mem_range]; omega
                · intro i₁ hi₁ i₂ hi₂ h
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
                  exact Fin.ext (by omega)
                · intro t ht; have ht' := Finset.mem_range.mp ht
                  refine ⟨⟨jprev.1 - 1 - t, by omega⟩, ?_, by simp; omega⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  have hexp : jprev.1 - i.1 = (jprev.1 - i.1 - 1) + 1 := by omega
                  conv_lhs => rw [hexp, pow_succ']
              rw [hsum_eq]
              have hgs : ∑ t ∈ Finset.range jprev.1, (δ / 4) ^ t ≤ 2 := by
                rw [geom_sum_eq (by linarith only [hδ_lt])]
                have h1 : ((δ / 4) ^ jprev.1 - 1) / (δ / 4 - 1) = (1 - (δ / 4) ^ jprev.1) / (1 - δ / 4) := by
                  rw [div_eq_div_iff (by linarith only [hδ_lt]) (by linarith only [hδ_lt])]; ring
                rw [h1, div_le_iff₀ (by linarith only [hδ_lt])]
                have hnn : 0 ≤ (δ / 4) ^ jprev.1 := by positivity
                linarith only [hnn, hδ_lt]
              nlinarith only [hgs, hδ_pos]
            have h1_le' : (1 : ℝ) ≤ (1 + ε₀) ^ j.1 * M_term * (δ / 4) := by
              have hpow1 : (1 : ℝ) ≤ (1 + ε₀) ^ j.1 := one_le_pow₀ (by dsimp only [ε₀]; linarith)
              calc (1 : ℝ) ≤ (δ / 4) * M_term := by dsimp only [M_term]; linarith [h1_le]
                _ ≤ (1 + ε₀) ^ j.1 * ((δ / 4) * M_term) := le_mul_of_one_le_left (by positivity) hpow1
                _ = (1 + ε₀) ^ j.1 * M_term * (δ / 4) := by ring
            have htot : 1 + ∑ i : Fin m, (if i.1 < j.1 then L j i * y₀ i else 0) ≤
                (1 + ε₀) ^ j.1 * (1 + 3 * δ / 4) * M_term := by
              calc 1 + ∑ i : Fin m, (if i.1 < j.1 then L j i * y₀ i else 0)
                  ≤ (1 + ε₀) ^ j.1 * M_term * (δ / 4) +
                      (1 + ε₀) ^ j.1 * M_term * (1 + δ / 2) := by
                    have := mul_le_mul_of_nonneg_left (add_le_add_left hgeom 1) (by positivity : 0 ≤ (1 + ε₀) ^ j.1 * M_term)
                    linarith
                _ = (1 + ε₀) ^ j.1 * (1 + 3 * δ / 4) * M_term := by ring
            calc 1 + ∑ i : Fin m, (if i.1 < j.1 then L j i * y₀ i else 0)
                ≤ (1 + ε₀) ^ j.1 * (1 + 3 * δ / 4) * M_term := htot
              _ = (1 + ε₀) ^ j.1 * (1 + 3 * δ / 4) *
                    ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
                    yTilde r p m j := by dsimp only [M_term]; linear_combination (1 + ε₀) ^ j.1 * (1 + 3 * δ / 4) * hfac_eq
          -- Divide by -L j j ≥ (1 - δ) * (t_j s_j / (choose k ℓ_j * r))
          have hlo_diag := mul_le_mul_of_nonneg_right hdiag_j.1 (hy₀_pos j).le
          rw [hy₀_rec] at hlo_diag
          have hcoeff_pos : 0 < ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) /
              ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) := by positivity
          have hy_le1 : (1 - δ) * y₀ j ≤ (1 + ε₀) ^ j.1 * (1 + 3 * δ / 4) * yTilde r p m j := by
            nlinarith [hlo_diag, hsum_upper, hcoeff_pos]
          have hfrac : (1 + 3 * δ / 4) / (1 - δ) ≤ 1 + ε₀ := by
            rw [div_le_iff₀ (by linarith)]; dsimp only [ε₀]; nlinarith
          have hy_le2 : y₀ j ≤ (1 + ε₀) ^ j.1 * ((1 + 3 * δ / 4) / (1 - δ)) * yTilde r p m j := by
            have h1 : y₀ j ≤ ((1 + ε₀) ^ j.1 * (1 + 3 * δ / 4) * yTilde r p m j) / (1 - δ) :=
              (le_div_iff₀ (by linarith : 0 < 1 - δ)).mpr (by linarith only [hy_le1])
            convert h1 using 1; ring
          calc y₀ j ≤ (1 + ε₀) ^ j.1 * ((1 + 3 * δ / 4) / (1 - δ)) * yTilde r p m j := hy_le2
            _ ≤ (1 + ε₀) ^ j.1 * (1 + ε₀) * yTilde r p m j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by positivity))
                  (yTilde_pos r p m hp hm (by omega) j).le
            _ = (1 + ε₀) ^ (jn' + 1 + 1) * yTilde r p m j := by rw [← hj, pow_succ]
  -- Consequence of Step 2a: (1/2) yTilde j ≤ y₀ j ≤ 2 yTilde j
  have hmε₀ : (m : ℝ) * ε₀ ≤ 1 / 10 := by
    have hm_le_k : (m : ℝ) ≤ (k : ℝ) / 2 := by
      have : 2 * m ≤ k := by
        dsimp only [k]; have : (m + 1) * 2 ≤ (m + 1) * p := Nat.mul_le_mul_left (m + 1) hp; omega
      have hR : 2 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have h1 : (m : ℝ) * ε₀ ≤ 6 * (k : ℝ) ^ 4 / (r : ℝ) := by
      dsimp only [ε₀, δ]
      have : (m : ℝ) * (3 * (4 * (k : ℝ) ^ 3 / (r : ℝ))) = 12 * (m : ℝ) * (k : ℝ) ^ 3 / (r : ℝ) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hk_pos.le 3]) hr_pos.le
    refine h1.trans ?_
    rw [div_le_iff₀ hr_pos]
    have : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  have hy₀_factor2 : ∀ j : Fin m, (1 / 2 : ℝ) * yTilde r p m j ≤ y₀ j ∧ y₀ j ≤ 2 * yTilde r p m j := by
    intro j
    have hbd := hy₀_bounds j
    have hj1_le_m : ((j.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ m)
    have hlo : (1 / 2 : ℝ) ≤ (1 - ε₀) ^ (j.1 + 1) := by
      have h1 := one_sub_pow_ge ε₀ (j.1 + 1) (by dsimp only [ε₀]; linarith) (by dsimp only [ε₀]; linarith)
      nlinarith
    have hhi : (1 + ε₀) ^ (j.1 + 1) ≤ 2 := by
      have h1 := one_add_pow_le ε₀ (j.1 + 1) (by dsimp only [ε₀]; linarith) (by nlinarith)
      nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right hlo (yTilde_pos r p m hp hm (by omega) j).le).trans hbd.1,
           hbd.2.trans (mul_le_mul_of_nonneg_right hhi (yTilde_pos r p m hp hm (by omega) j).le)⟩
  -- Step 3a: Dual M-matrix perturbation η_dual ≤ 8 * k^9 / r ≤ 1/8 < 1/2
  set η_dual : ℝ := ∑ j : Fin m,
    (∑ i : Fin m, if j.1 < i.1 then |U j i| * y₀ i else 0) / (|L j j| * y₀ j)
  have hη_dual_le : η_dual ≤ 8 * (k : ℝ) ^ 9 / (r : ℝ) := by
    -- Bound each term (j < i) by 16 * k^7 / r
    have hpair : ∀ j i : Fin m, j.1 < i.1 →
        (|U j i| * y₀ i) / (|L j j| * y₀ j) ≤ 16 * (k : ℝ) ^ 7 / (r : ℝ) := by
      intro j i hji
      set d := i.1 - j.1
      have hd1 : 1 ≤ d := by omega
      have hU := hU_sup_bounds j i hji
      have hLjj_lo : 1 / (2 * (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ)) ≤ |L j j| := by
        rw [abs_of_neg (hL_diag j)]
        refine le_trans ?_ (hL_diag_bounds j).1
        have h1 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
        have h2 : (1 : ℝ) ≤ (((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) :=
          Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
        have hch_pos : (0 : ℝ) < Nat.choose k ((j.1 + 1) * p - 1) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by
            dsimp only [k]; have : (j.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
        calc 1 / (2 * (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))
            = (1 / 2) * (1 / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) := by ring
          _ ≤ (1 - δ) * ((((j.1 + 1) * (m - j.1) * p ^ 2 : ℕ) : ℝ) /
                ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) :=
              mul_le_mul h1 (div_le_div_of_nonneg_right h2 (by positivity)) (by positivity) (by linarith)
      -- Bound yTilde i / yTilde j ≤ r^d * k^(d*(p-1))
      have hyT_ratio : yTilde r p m i ≤ yTilde r p m j * ((r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1))) := by
        unfold yTilde
        have hsp1 : Finset.Icc 2 (i.1 + 1) = Finset.Icc 2 (j.1 + 1) ∪ Finset.Icc (j.1 + 2) (i.1 + 1) := by
          ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd1' : Disjoint (Finset.Icc 2 (j.1 + 1)) (Finset.Icc (j.1 + 2) (i.1 + 1)) := by
          rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsp2 : Finset.Icc 1 (i.1 + 1) = Finset.Icc 1 (j.1 + 1) ∪ Finset.Icc (j.1 + 2) (i.1 + 1) := by
          ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd2' : Disjoint (Finset.Icc 1 (j.1 + 1)) (Finset.Icc (j.1 + 2) (i.1 + 1)) := by
          rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsp1, Finset.prod_union hd1', hsp2, Finset.prod_union hd2']
        have hpow_r : (r : ℝ) ^ (i.1 + 1) = (r : ℝ) ^ (j.1 + 1) * (r : ℝ) ^ d := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_r]
        have hnum_le : ∏ h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) ≤
            (k : ℝ) ^ (d * (p - 1)) := by
          have hcard : (Finset.Icc (j.1 + 2) (i.1 + 1)).card = d := by rw [Nat.card_Icc]; omega
          calc ∏ h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)
              ≤ ∏ _h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), (k : ℝ) ^ (p - 1) := by
                refine prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _) fun h hh => ?_
                have h1 := choose_le_pow_self ((m + 2 - h) * p - 1) (p - 1)
                have h2 : (m + 2 - h) * p - 1 ≤ k := by
                  dsimp only [k]; have := Finset.mem_Icc.mp hh
                  have : m + 2 - h ≤ m + 1 := by omega
                  have : (m + 2 - h) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p this
                  omega
                exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 (p - 1))
            _ = ((k : ℝ) ^ (p - 1)) ^ d := by rw [Finset.prod_const, hcard]
            _ = (k : ℝ) ^ (d * (p - 1)) := by rw [← pow_mul, mul_comm]
        have hden_ge1 : (1 : ℝ) ≤ ∏ h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) := by
          refine one_le_prod_nn _ _ fun h hh => Nat.one_le_cast.mpr (by
            have := Finset.mem_Icc.mp hh
            exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
        have hfrac_le : (∏ h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
            (∏ h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) ≤
            (k : ℝ) ^ (d * (p - 1)) := by
          rw [div_le_iff₀ (by linarith)]
          calc _ ≤ (k : ℝ) ^ (d * (p - 1)) := hnum_le
            _ = (k : ℝ) ^ (d * (p - 1)) * 1 := (mul_one _).symm
            _ ≤ (k : ℝ) ^ (d * (p - 1)) * _ := mul_le_mul_of_nonneg_left hden_ge1 (by positivity)
        have hbase_nn : 0 ≤ (Nat.choose ((m + 1) * p - 1) (p - 1) : ℝ) *
            (∏ h ∈ Finset.Icc 2 (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
            (∏ h ∈ Finset.Icc 1 (j.1 + 1), ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) * (r : ℝ) ^ (j.1 + 1) := by
          exact (yTilde_pos r p m hp hm (by omega) j).le
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac_le (pow_nonneg hr_pos.le d)) hbase_nn
        convert hmul using 1
        ring
      have hy0_ratio : y₀ i / y₀ j ≤ 4 * (r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1)) := by
        rw [div_le_iff₀ (hy₀_pos j)]
        have h1 := (hy₀_factor2 i).2
        have h2 := (hy₀_factor2 j).1
        calc y₀ i ≤ 2 * yTilde r p m i := h1
          _ ≤ 2 * (yTilde r p m j * ((r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1)))) :=
              mul_le_mul_of_nonneg_left hyT_ratio (by norm_num)
          _ = 4 * (r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1)) * ((1 / 2) * yTilde r p m j) := by ring
          _ ≤ 4 * (r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1)) * y₀ j :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      -- Combine: (|U j i| / |L j j|) * (y₀ i / y₀ j) ≤ 16 * k^2 * (k^5 / r)^(d*(p-1)) ≤ 16 * k^7 / r
      have hch_pos : (0 : ℝ) < Nat.choose k ((j.1 + 1) * p - 1) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by
          dsimp only [k]; have : (j.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
      have hUL_le : |U j i| / |L j j| ≤
          4 * (k : ℝ) ^ (2 * (d * p + 1)) / (r : ℝ) ^ (d * p) := by
        calc |U j i| / |L j j|
            ≤ (2 * (k : ℝ) ^ (2 * (d * p + 1)) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ) ^ (d * p + 1))) /
              (1 / (2 * (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ))) :=
              div_le_div₀ (by positivity) hU (by positivity) hLjj_lo
          _ = 4 * (k : ℝ) ^ (2 * (d * p + 1)) / (r : ℝ) ^ (d * p) := by
              rw [pow_succ]; field_simp [hch_pos.ne', hr_pos.ne']; ring
      have hexp_bound : (k : ℝ) ^ (2 * (d * p + 1)) * (k : ℝ) ^ (d * (p - 1)) / (r : ℝ) ^ (d * (p - 1)) ≤
          (k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ)) ^ (d * (p - 1)) := by
        rw [div_pow, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hr_pos.le _)
        rw [← pow_add, ← pow_mul, ← pow_add]
        refine pow_le_pow_right₀ (by linarith) ?_
        -- 2*(dp + 1) + d*(p - 1) ≤ 2 + 5 * d * (p - 1) since p ≥ 2 → 3p - 1 ≤ 5*(p - 1)
        have h1 : 3 * p - 1 ≤ 5 * (p - 1) := by omega
        have h2 : d * (3 * p - 1) ≤ d * (5 * (p - 1)) := Nat.mul_le_mul_left d h1
        have h2' : d * (5 * (p - 1)) = 5 * (d * (p - 1)) := by ring
        have h3 : 2 * (d * p + 1) + d * (p - 1) = 2 + d * (3 * p - 1) := by
          have : d * (p - 1) + d = d * p := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          have : d * (3 * p - 1) + d = 3 * (d * p) := by
            have h4 : (3 * p - 1) + 1 = 3 * p := by omega
            calc d * (3 * p - 1) + d = d * ((3 * p - 1) + 1) := by ring
              _ = d * (3 * p) := by rw [h4]
              _ = 3 * (d * p) := by ring
          omega
        omega
      have hk5r_le1 : (k : ℝ) ^ 5 / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr_pos]
        have : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
        nlinarith
      have hdp1_ge1 : 1 ≤ d * (p - 1) := by
        have : 1 ≤ p - 1 := by omega
        nlinarith
      have hpow_drop : ((k : ℝ) ^ 5 / (r : ℝ)) ^ (d * (p - 1)) ≤ (k : ℝ) ^ 5 / (r : ℝ) := by
        simpa using pow_le_pow_of_le_one (by positivity) hk5r_le1 hdp1_ge1
      have hr_cancel : (r : ℝ) ^ d / (r : ℝ) ^ (d * p) = 1 / (r : ℝ) ^ (d * (p - 1)) := by
        have h1 : d + d * (p - 1) = d * p := by
          have hp' : 1 + (p - 1) = p := by omega
          calc d + d * (p - 1) = d * (1 + (p - 1)) := by ring
            _ = d * p := by rw [hp']
        rw [← h1, pow_add]
        field_simp [(pow_pos hr_pos d).ne', (pow_pos hr_pos (d * (p - 1))).ne']
      calc (|U j i| * y₀ i) / (|L j j| * y₀ j)
          = (|U j i| / |L j j|) * (y₀ i / y₀ j) := by ring
        _ ≤ (4 * (k : ℝ) ^ (2 * (d * p + 1)) / (r : ℝ) ^ (d * p)) *
              (4 * (r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1))) :=
            mul_le_mul hUL_le hy0_ratio (div_nonneg (hy₀_pos i).le (hy₀_pos j).le) (by positivity)
        _ = 16 * ((k : ℝ) ^ (2 * (d * p + 1)) * (k : ℝ) ^ (d * (p - 1)) * ((r : ℝ) ^ d / (r : ℝ) ^ (d * p))) := by ring
        _ = 16 * ((k : ℝ) ^ (2 * (d * p + 1)) * (k : ℝ) ^ (d * (p - 1)) / (r : ℝ) ^ (d * (p - 1))) := by
            rw [hr_cancel]; ring
        _ ≤ 16 * ((k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ)) ^ (d * (p - 1))) :=
            mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
        _ ≤ 16 * ((k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_drop (by positivity)) (by norm_num)
        _ = 16 * (k : ℝ) ^ 7 / (r : ℝ) := by ring
    -- Sum over all j < i (at most m^2 / 2 ≤ k^2 / 2 pairs)
    have hsum_le : η_dual ≤ (m * (m - 1) / 2 : ℕ) * (16 * (k : ℝ) ^ 7 / (r : ℝ)) := by
      dsimp only [η_dual]
      have h1 : ∀ j : Fin m,
          (∑ i : Fin m, if j.1 < i.1 then |U j i| * y₀ i else 0) / (|L j j| * y₀ j) ≤
          ∑ i : Fin m, if j.1 < i.1 then 16 * (k : ℝ) ^ 7 / (r : ℝ) else 0 := by
        intro j
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hlt
        · exact hpair j i hlt
        · simp
      refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
      have hcount : ∑ j : Fin m, ∑ i : Fin m, (if j.1 < i.1 then (16 * (k : ℝ) ^ 7 / (r : ℝ)) else 0) =
          (((Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1)).card : ℕ) : ℝ) *
            (16 * (k : ℝ) ^ 7 / (r : ℝ)) := by
        rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [hcount]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hcard_le : (Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1)).card ≤ m * (m - 1) / 2 := by
        -- Bijection with powersetCard 2 (Fin m) has card choose m 2 = m * (m - 1) / 2
        have hbij : (Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1)).card =
            (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
          refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
          · intro p hp
            have hp' := (Finset.mem_filter.mp hp).2
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, Finset.card_pair (fun h => by rw [h] at hp'; exact lt_irrefl _ hp')⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
            have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
            rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
            · omega
            · exact Prod.ext h11 h22
            · omega
            · omega
          · intro S hS
            have hS' := (Finset.mem_powersetCard.mp hS).2
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS'
            by_cases hlt : x.1 < y.1
            · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            · have hlt' : y.1 < x.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hxy (Fin.ext h.symm))
              exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, Finset.pair_comm y x⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
      exact_mod_cast hcard_le
    refine hsum_le.trans ?_
    have hm2_le : ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
      have hnat : 2 * (m * (m - 1) / 2) ≤ k ^ 2 := by
        have h1 : 2 * (m * (m - 1) / 2) ≤ m * (m - 1) := Nat.mul_div_le _ 2
        have h2 : m ≤ k := by
          dsimp only [k]; have : (m + 1) * 2 ≤ (m + 1) * p := Nat.mul_le_mul_left (m + 1) hp; omega
        have h3 : m * (m - 1) ≤ k * k := Nat.mul_le_mul h2 (by omega)
        rw [sq]; exact h1.trans h3
      have hR : 2 * ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    calc ((m * (m - 1) / 2 : ℕ) : ℝ) * (16 * (k : ℝ) ^ 7 / (r : ℝ))
        ≤ ((k : ℝ) ^ 2 / 2) * (16 * (k : ℝ) ^ 7 / (r : ℝ)) := mul_le_mul_of_nonneg_right hm2_le (by positivity)
      _ = 8 * (k : ℝ) ^ 9 / (r : ℝ) := by ring
  have hη_dual_lt : η_dual < 1 / 2 := by
    have : 8 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hr_pos]; linarith
    linarith
  -- Apply Lemma 3 to get IsUnit A.det and y solving A *ᵥ y = -1!
  obtain ⟨hA_unit, y, hy_eq, hy_bounds⟩ := hM_dual.2.2 hη_dual_lt
  rw [← hA_eq] at hA_unit hy_eq
  have hy_pos : ∀ j : Fin m, 0 < y j := by
    intro j
    have h1 := (hy_bounds j).1
    have hη8 : η_dual ≤ 1 / 8 := by
      have : 8 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hr_pos]; linarith
      exact hη_dual_le.trans this
    have hfac : 0 < (1 - 2 * η_dual) / (1 - η_dual) := div_pos (by linarith) (by linarith)
    exact lt_of_lt_of_le (mul_pos hfac (hy₀_pos j)) h1
  -- Dual upper bound from JohnsonSchemeSDP: ϑ(Gᶜ) ≤ 1 + ∑ y
  have htheta_le : lovaszTheta (modIntGraph r k p)ᶜ ≤ 1 + ∑ i : Fin m, y i := by
    refine hJSDP.johnson_dual r p m y hp hm (by
      have : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_trans (by linarith) (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ 9))
      have : 2 * (k : ℝ) ≤ (r : ℝ) := by nlinarith
      exact_mod_cast this) (fun i => (hy_pos i).le) (fun j => by
      have := congrFun hy_eq j
      simpa [A, eberleinSubmatrix, k, Matrix.mulVec, dotProduct] using this)
  -- Step 2b + Step 3b + Step 4: Primal vector a solving Aᵀ *ᵥ a = -1 with g(t) ≥ 0
  -- First prove Step 2b: backward induction for a₀
  have ha₀_bounds : ∀ i : Fin m,
      (1 - ε₀) ^ (m - i.1) * aTilde r p m i ≤ a₀ i ∧
      a₀ i ≤ (1 + ε₀) ^ (m - i.1) * aTilde r p m i := by
    intro i
    induction hd : m - 1 - i.1 using Nat.strong_induction_on generalizing i with
    | _ d ih =>
      have hLii_pos : 0 < -L i i := neg_pos.mpr (hL_diag i)
      have ha₀_rec : (-L i i) * a₀ i = 1 + ∑ j : Fin m, if i.1 < j.1 then L j i * a₀ j else 0 := by
        have h1 := congrFun ha₀_eq i
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply, neg_mul] at h1
        have hsplit : ∑ j : Fin m, -(L j i * a₀ j) =
            -(L i i * a₀ i) - ∑ j : Fin m, if i.1 < j.1 then L j i * a₀ j else 0 := by
          have h2 : ∑ j : Fin m, L j i * a₀ j =
              L i i * a₀ i + ∑ j : Fin m, if i.1 < j.1 then L j i * a₀ j else 0 := by
            have hdiag_sum : L i i * a₀ i = ∑ j : Fin m, if i = j then L j i * a₀ j else 0 := by simp
            rw [hdiag_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
            · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
              simp [hne, hlt]
            · have : i = j := Fin.ext heq; subst this; simp
            · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hgt
              simp [hne, show ¬ i.1 < j.1 by omega, hL_lower j i hgt]
          rw [Finset.sum_neg_distrib, h2]; ring
        linarith
      rcases d with _ | d'
      · -- Base case i.1 = m - 1
        have hi_eq : i.1 = m - 1 := by omega
        have hsum0 : (∑ j : Fin m, if i.1 < j.1 then L j i * a₀ j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        rw [hsum0, add_zero] at ha₀_rec
        have haT_last : aTilde r p m i =
            ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ)) /
              (((m * 1 * p ^ 2 : ℕ) : ℝ)) := by
          unfold aTilde
          have hm1 : i.1 + 1 = m := by omega
          have hm2 : m - i.1 = 1 := by omega
          have hempty : Finset.Icc (i.1 + 2) m = ∅ := by ext x; simp; omega
          rw [hempty, Finset.prod_empty, mul_one, hm1, Finset.Icc_self, Finset.prod_singleton, hm2, pow_one]
          have : m + 1 - m = 1 := by omega
          rw [this]
          have hk_eq : (m + 1) * p - 1 = k := rfl
          rw [hk_eq]; ring
        have hdiag_last := hL_diag_bounds i
        have hm1 : i.1 + 1 = m := by omega
        have hm2 : m - i.1 = 1 := by omega
        rw [hm1, hm2] at hdiag_last
        have hch_pos : (0 : ℝ) < Nat.choose k ((i.1 + 1) * p - 1) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by
            dsimp only [k]; rw [hm1]; have : m * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
        have hmp2_pos : (0 : ℝ) < ((m * 1 * p ^ 2 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
        have hprod_id : (((m * 1 * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (m * p - 1) : ℝ) * (r : ℝ))) *
            aTilde r p m i = 1 := by
          have hch_m_pos : (0 : ℝ) < Nat.choose k (m * p - 1) := by rwa [hm1] at hch_pos
          rw [haT_last, hm1]; field_simp [hch_m_pos.ne', hr_pos.ne', hmp2_pos.ne']
        simp only [hm2, pow_one]
        constructor
        · have h1 : (1 - δ) * aTilde r p m i ≤ a₀ i := by
            have hmul := mul_le_mul_of_nonneg_right hdiag_last.2 (ha₀_pos i).le
            rw [ha₀_rec, one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hmul
            have h3 := mul_le_mul_of_nonneg_right hmul (aTilde_pos r p m hp hm (by omega) i).le
            have h4 : ((((m * 1 * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (m * p - 1) : ℝ) * (r : ℝ))) * a₀ i) *
                aTilde r p m i = a₀ i := by
              calc _ = ((((m * 1 * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (m * p - 1) : ℝ) * (r : ℝ))) * aTilde r p m i) * a₀ i := by ring
                _ = 1 * a₀ i := by rw [hprod_id]
                _ = a₀ i := one_mul _
            linarith
          nlinarith [aTilde_pos r p m hp hm (by omega) i]
        · have h1 : a₀ i ≤ (1 / (1 - δ)) * aTilde r p m i := by
            have hmul := mul_le_mul_of_nonneg_right hdiag_last.1 (ha₀_pos i).le
            rw [ha₀_rec] at hmul
            have h3 := mul_le_mul_of_nonneg_right hmul (aTilde_pos r p m hp hm (by omega) i).le
            have h4 : (1 - δ) * ((((m * 1 * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (m * p - 1) : ℝ) * (r : ℝ)))) *
                a₀ i * aTilde r p m i = (1 - δ) * a₀ i := by
              calc _ = (1 - δ) * ((((m * 1 * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k (m * p - 1) : ℝ) * (r : ℝ))) * aTilde r p m i) * a₀ i := by ring
                _ = (1 - δ) * 1 * a₀ i := by rw [hprod_id]
                _ = (1 - δ) * a₀ i := by ring
            rw [one_mul] at h3
            rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
            linarith
          have hfrac : 1 / (1 - δ) ≤ 1 + ε₀ := by
            rw [div_le_iff₀ (by linarith)]; dsimp only [ε₀]; nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_right hfrac (aTilde_pos r p m hp hm (by omega) i).le)
      · -- Inductive step i.1 + 1 < m
        let inext : Fin m := ⟨i.1 + 1, by omega⟩
        have hinext_val : inext.1 = i.1 + 1 := rfl
        have hih_next := ih d' (by omega) inext (by omega)
        have hstep := aTilde_step r p m hp i (by omega)
        have hdiag_i := hL_diag_bounds i
        have hsub_next := hL_sub_bounds inext i (by omega)
        have hch_next_bin : Nat.choose (k - (i.1 + 1) * p) ((m - inext.1) * p) =
            Nat.choose ((m - i.1) * p - 1) (p - 1) := by
          have h1 : k - (i.1 + 1) * p = (m - i.1) * p - 1 := by
            dsimp only [k]
            have ha : (i.1 + 1) + (m - i.1) = m + 1 := by omega
            have hb : (i.1 + 1) * p + (m - i.1) * p = (m + 1) * p := by rw [← Nat.add_mul, ha]
            have hc : 1 ≤ (m - i.1) * p := Nat.mul_pos (by omega) (by omega)
            omega
          rw [h1]
          have h2 : ((m - i.1) * p - 1) - (m - inext.1) * p = p - 1 := by
            have ha : m - i.1 = (m - inext.1) + 1 := by omega
            rw [ha, Nat.add_mul, one_mul]; omega
          rw [← h2, Nat.choose_symm (by
            have ha : m - i.1 = (m - inext.1) + 1 := by omega
            rw [ha, Nat.add_mul, one_mul]; omega)]
        rw [hch_next_bin] at hsub_next
        have hch_li_pos : (0 : ℝ) < Nat.choose k ((i.1 + 1) * p - 1) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by
            dsimp only [k]; have : (i.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
        have hch_lnext_pos : (0 : ℝ) < Nat.choose k ((i.1 + 2) * p - 1) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by
            dsimp only [k]; have : (i.1 + 2) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
        have hquad_pos : (0 : ℝ) < (((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
        have hmain_id :
            ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) / (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) *
              aTilde r p m inext =
            ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
              aTilde r p m i := by
          have hstep' : aTilde r p m i / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ) =
              ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) * (r : ℝ) /
                (((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ)) *
              (aTilde r p m inext / (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) := by
            simpa only [inext] using hstep
          have h1 := congrArg (fun x => x * ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) / (r : ℝ))) hstep'
          have h2 : (aTilde r p m i / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ)) *
              ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) / (r : ℝ)) =
              ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
              aTilde r p m i := by ring
          rw [h2] at h1
          rw [h1]; field_simp [hch_lnext_pos.ne', hr_pos.ne', hquad_pos.ne']
        constructor
        · -- Lower bound: keep only j = inext
          have hkeep : L inext i * a₀ inext ≤ (-L i i) * a₀ i := by
            rw [ha₀_rec]
            have hterm_le : L inext i * a₀ inext ≤
                ∑ j : Fin m, if i.1 < j.1 then L j i * a₀ j else 0 := by
              have h1 : (if i.1 < inext.1 then L inext i * a₀ inext else 0) ≤
                  ∑ j : Fin m, if i.1 < j.1 then L j i * a₀ j else 0 :=
                Finset.single_le_sum (f := fun j : Fin m => if i.1 < j.1 then L j i * a₀ j else 0)
                  (fun j _ => by
                    split_ifs with hlt
                    · exact mul_nonneg (hL_off j i hlt) (ha₀_pos j).le
                    · exact le_rfl) (Finset.mem_univ inext)
              simpa [hinext_val] using h1
            linarith
          have hlo1 : (1 - δ) * (1 - ε₀) ^ (m - inext.1) *
              ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
              aTilde r p m i ≤ (-L i i) * a₀ i := by
            have h1_ε₀_nn : 0 ≤ 1 - ε₀ := by dsimp only [ε₀]; linarith
            have hsub_next' : (1 - δ) * ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) /
                (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) ≤ L inext i := by
              have hval : (inext.1 + 1) * p - 1 = (i.1 + 2) * p - 1 := by rw [hinext_val]
              simpa only [hval] using hsub_next.1
            calc (1 - δ) * (1 - ε₀) ^ (m - inext.1) *
                  ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
                  aTilde r p m i
                = (1 - δ) * ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) / (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) *
                  ((1 - ε₀) ^ (m - inext.1) * aTilde r p m inext) := by
                    linear_combination (1 - δ) * (1 - ε₀) ^ (m - inext.1) * hmain_id.symm
              _ ≤ L inext i * a₀ inext :=
                  mul_le_mul hsub_next' hih_next.1
                    (mul_nonneg (pow_nonneg h1_ε₀_nn _) (aTilde_pos r p m hp hm (by omega) inext).le)
                    (hL_off inext i (by omega))
              _ ≤ (-L i i) * a₀ i := hkeep
          have hhi1 : (-L i i) * a₀ i ≤ (1 / (1 - δ)) *
              ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
              a₀ i := mul_le_mul_of_nonneg_right hdiag_i.2 (ha₀_pos i).le
          have hcoeff_pos : 0 < ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) /
              ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) := by positivity
          have hcancel : (1 - δ) ^ 2 * (1 - ε₀) ^ (m - inext.1) * aTilde r p m i ≤ a₀ i := by
            have h2 : (1 - δ) * (1 - ε₀) ^ (m - inext.1) * aTilde r p m i ≤ (1 / (1 - δ)) * a₀ i := by
              nlinarith [hlo1, hhi1, hcoeff_pos]
            have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - δ)
            have h4 : (1 - δ) * ((1 / (1 - δ)) * a₀ i) = a₀ i := by
              field_simp [(by linarith : 1 - δ ≠ 0)]
            linarith
          have hexp : m - i.1 = (m - inext.1) + 1 := by dsimp [inext]; omega
          have hsq : 1 - ε₀ ≤ (1 - δ) ^ 2 := by dsimp only [ε₀]; nlinarith
          have hpow_ge : (1 - ε₀) ^ (m - i.1) ≤ (1 - δ) ^ 2 * (1 - ε₀) ^ (m - inext.1) := by
            rw [hexp, pow_succ']
            exact mul_le_mul_of_nonneg_right hsq (pow_nonneg (by dsimp only [ε₀]; linarith) _)
          exact (mul_le_mul_of_nonneg_right hpow_ge (aTilde_pos r p m hp hm (by omega) i).le).trans hcancel
        · -- Upper bound: bound 1 + ∑_{j > i} L j i * a₀ j using Step 1 telescoping!
          have hratio_j : ∀ j : Fin m, inext.1 < j.1 →
              ((Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) /
                (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) * aTilde r p m j ≤
              (δ / 4) ^ (j.1 - inext.1) *
                (((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) /
                  (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) * aTilde r p m inext) := by
            intro j hj
            have htel := telescoping_binomial_bound p m (i.1 + 1) (j.1 + 1) hp (by omega) (by omega)
            have hch_eq : Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) =
                Nat.choose ((m + 1 - (i.1 + 1)) * p - 1) (((j.1 + 1) - (i.1 + 1)) * p - 1) := by
              have h1 : k - (i.1 + 1) * p = (m + 1 - (i.1 + 1)) * p - 1 := by
                dsimp only [k]
                have ha : (i.1 + 1) + (m + 1 - (i.1 + 1)) = m + 1 := by omega
                have hb : (i.1 + 1) * p + (m + 1 - (i.1 + 1)) * p = (m + 1) * p := by rw [← Nat.add_mul, ha]
                have hc : 1 ≤ (m + 1 - (i.1 + 1)) * p := Nat.mul_pos (by omega) (by omega)
                omega
              rw [h1]
              have h2 : ((m + 1 - (i.1 + 1)) * p - 1) - (m - j.1) * p = ((j.1 + 1) - (i.1 + 1)) * p - 1 := by
                have ha : (m - j.1) + ((j.1 + 1) - (i.1 + 1)) = m + 1 - (i.1 + 1) := by omega
                have hb : (m - j.1) * p + ((j.1 + 1) - (i.1 + 1)) * p = (m + 1 - (i.1 + 1)) * p := by
                  rw [← Nat.add_mul, ha]
                have hc : 1 ≤ ((j.1 + 1) - (i.1 + 1)) * p := Nat.mul_pos (by omega) (by omega)
                omega
              rw [← h2, Nat.choose_symm (by
                have ha : m - j.1 < m + 1 - (i.1 + 1) := by omega
                have hb : (m - j.1) * p + p ≤ (m + 1 - (i.1 + 1)) * p := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p ha
                omega)]
            -- Cancel choose k ℓ_j in aTilde j / choose k ℓ_j and aTilde inext / choose k ℓ_inext
            have hch_lj_ne : (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by
                dsimp only [k]; have : (j.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega)).ne'
            have haT_j : aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) =
                ((∏ h ∈ Finset.Icc (j.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                 (∏ h ∈ Finset.Icc (j.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) * (r : ℝ) ^ (m - j.1) := by
              unfold aTilde; dsimp only [k] at hch_lj_ne ⊢; field_simp [hch_lj_ne]
            have haT_inext : aTilde r p m inext / (Nat.choose k ((i.1 + 2) * p - 1) : ℝ) =
                ((∏ h ∈ Finset.Icc (i.1 + 3) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                 (∏ h ∈ Finset.Icc (i.1 + 2) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) * (r : ℝ) ^ (m - inext.1) := by
              unfold aTilde; dsimp only [inext, k] at hch_lnext_pos ⊢
              have h1 : i.1 + 1 + 1 = i.1 + 2 := by omega
              have h2 : i.1 + 1 + 2 = i.1 + 3 := by omega
              rw [h1, h2]; field_simp [hch_lnext_pos.ne']
            have hsp_num : Finset.Icc (i.1 + 3) m = Finset.Icc (i.1 + 3) (j.1 + 1) ∪ Finset.Icc (j.1 + 2) m := by
              ext h; simp only [Finset.mem_Icc, Finset.mem_union]; dsimp [inext] at hj; omega
            have hd_num : Disjoint (Finset.Icc (i.1 + 3) (j.1 + 1)) (Finset.Icc (j.1 + 2) m) := by
              rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            have hsp_den : Finset.Icc (i.1 + 2) m = Finset.Icc (i.1 + 2) j.1 ∪ Finset.Icc (j.1 + 1) m := by
              ext h; simp only [Finset.mem_Icc, Finset.mem_union]; dsimp [inext] at hj; omega
            have hd_den : Disjoint (Finset.Icc (i.1 + 2) j.1) (Finset.Icc (j.1 + 1) m) := by
              rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            have haT_ratio : aTilde r p m inext / (Nat.choose k ((i.1 + 2) * p - 1) : ℝ) =
                (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                ((∏ h ∈ Finset.Icc (i.1 + 3) (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                 (∏ h ∈ Finset.Icc (i.1 + 2) j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
                (r : ℝ) ^ (j.1 - inext.1) := by
              rw [haT_j, haT_inext, hsp_num, Finset.prod_union hd_num, hsp_den, Finset.prod_union hd_den]
              have hpow : (r : ℝ) ^ (m - inext.1) = (r : ℝ) ^ (m - j.1) * (r : ℝ) ^ (j.1 - inext.1) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]; ring
            have htelR : (Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) ≤
                (k : ℝ) ^ (j.1 - inext.1) *
                  ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                    ∏ h ∈ Finset.Icc (i.1 + 3) (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) := by
              rw [hch_eq]
              have hprod_eq : ∏ h ∈ Finset.Icc (i.1 + 1 + 1) (j.1 + 1),
                    (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) =
                  (Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                    ∏ h ∈ Finset.Icc (i.1 + 3) (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) := by
                have hsp : Finset.Icc (i.1 + 1 + 1) (j.1 + 1) =
                    insert (i.1 + 2) (Finset.Icc (i.1 + 3) (j.1 + 1)) := by
                  ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp [inext] at hj; omega
                have hnot : i.1 + 2 ∉ Finset.Icc (i.1 + 3) (j.1 + 1) := by simp
                rw [hsp, Finset.prod_insert hnot]
                have hsub_i : m + 2 - (i.1 + 2) = m - i.1 := by omega
                rw [hsub_i]
              have hexp : (j.1 + 1) - (i.1 + 1) - 1 = j.1 - inext.1 := by dsimp [inext]; omega
              rw [← hprod_eq, ← hexp]
              simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr htel)
            have hden_le : ∏ h ∈ Finset.Icc (i.1 + 2) j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) ≤
                ((k : ℝ) ^ 2) ^ (j.1 - inext.1) := by
              have hcard : (Finset.Icc (i.1 + 2) j.1).card = j.1 - inext.1 := by
                rw [Nat.card_Icc]; dsimp [inext]; omega
              calc ∏ h ∈ Finset.Icc (i.1 + 2) j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)
                  ≤ ∏ _h ∈ Finset.Icc (i.1 + 2) j.1, (k : ℝ) ^ 2 :=
                    prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _)
                      (fun h hh => hquad_le_k2 h (by have := Finset.mem_Icc.mp hh; omega)
                        (by have := Finset.mem_Icc.mp hh; omega))
                _ = ((k : ℝ) ^ 2) ^ (j.1 - inext.1) := by rw [Finset.prod_const, hcard]
            have hden_pos : 0 < ∏ h ∈ Finset.Icc (i.1 + 2) j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) :=
              Finset.prod_pos fun h hh => Nat.cast_pos.mpr (by
                have := Finset.mem_Icc.mp hh
                exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
            have hδ4_eq : δ / 4 = (k : ℝ) ^ 3 / (r : ℝ) := by dsimp only [δ]; ring
            have hkr_eq : ((k : ℝ) ^ 3 / (r : ℝ)) ^ (j.1 - inext.1) * (r : ℝ) ^ (j.1 - inext.1) =
                (k : ℝ) ^ (j.1 - inext.1) * ((k : ℝ) ^ 2) ^ (j.1 - inext.1) := by
              rw [div_pow, div_mul_cancel₀ _ (pow_pos hr_pos _).ne', ← mul_pow]
              congr 1; ring
            have hdiv_ge1 : 1 ≤ ((k : ℝ) ^ 2) ^ (j.1 - inext.1) /
                (∏ h ∈ Finset.Icc (i.1 + 2) j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) :=
              (one_le_div hden_pos).mpr hden_le
            have haj_nn : 0 ≤ aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) :=
              div_nonneg (aTilde_pos r p m hp hm (by omega) j).le (Nat.cast_nonneg _)
            have hprod_nn : 0 ≤ (Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                ∏ h ∈ Finset.Icc (i.1 + 3) (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            have hrewrite : ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) /
                  (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) * aTilde r p m inext =
                (Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                  (aTilde r p m inext / (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) := by ring
            rw [hrewrite, haT_ratio, hδ4_eq]
            calc ((Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) /
                    (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) * aTilde r p m j
                = (Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) *
                    (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) := by ring
              _ ≤ ((k : ℝ) ^ (j.1 - inext.1) *
                    ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                      ∏ h ∈ Finset.Icc (i.1 + 3) (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ))) *
                    (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) :=
                  mul_le_mul_of_nonneg_right htelR haj_nn
              _ ≤ ((k : ℝ) ^ (j.1 - inext.1) * ((k : ℝ) ^ 2) ^ (j.1 - inext.1) /
                    (∏ h ∈ Finset.Icc (i.1 + 2) j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
                    ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                      ∏ h ∈ Finset.Icc (i.1 + 3) (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) *
                    (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) := by
                    have hmul := mul_le_mul_of_nonneg_left hdiv_ge1 (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (j.1 - inext.1)) hprod_nn) haj_nn)
                    rw [mul_one] at hmul
                    exact hmul.trans_eq (by ring)
              _ = ((k : ℝ) ^ 3 / (r : ℝ)) ^ (j.1 - inext.1) *
                    ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                      (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) *
                        ((∏ h ∈ Finset.Icc (i.1 + 3) (j.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                         (∏ h ∈ Finset.Icc (i.1 + 2) j.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
                        (r : ℝ) ^ (j.1 - inext.1))) := by
                    rw [← hkr_eq]; ring
          -- Also 1 ≤ (δ/4) * M_term where M_term = (choose ((m-i)p-1) (p-1) / choose k ℓ_inext) * aTilde inext
          set M_term := ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) /
              (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) * aTilde r p m inext
          have h1_le : (1 : ℝ) ≤ (δ / 4) * M_term := by
            -- M_term = (choose ((m-i)p-1) (p-1) * ∏_{h=i+3}^m choose / ∏_{h=i+2}^m quad_h) * r^(m - inext)
            -- ≥ (r / k^2)^(m - inext) ≥ r / k^2 ≥ r / k^3 = 4 / δ!
            have hM_eq : M_term =
                ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                  (∏ h ∈ Finset.Icc (i.1 + 3) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                  (∏ h ∈ Finset.Icc (i.1 + 2) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) *
                (r : ℝ) ^ (m - inext.1) := by
              dsimp only [M_term]; unfold aTilde; dsimp only [inext, k] at hch_lnext_pos ⊢
              have h1 : i.1 + 1 + 1 = i.1 + 2 := by omega
              have h2 : i.1 + 1 + 2 = i.1 + 3 := by omega
              rw [h1, h2]; field_simp [hch_lnext_pos.ne']
            have hnum_ge1 : (1 : ℝ) ≤ (Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                ∏ h ∈ Finset.Icc (i.1 + 3) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) := by
              refine one_le_mul_of_one_le_of_one_le
                (Nat.one_le_cast.mpr (Nat.choose_pos (by
                  have : p ≤ (m - i.1) * p := Nat.le_mul_of_pos_left p (by omega); omega))) ?_
              refine one_le_prod_nn _ _ fun h hh => Nat.one_le_cast.mpr (Nat.choose_pos (by
                have := Finset.mem_Icc.mp hh
                have : p ≤ (m + 2 - h) * p := Nat.le_mul_of_pos_left p (by omega); omega))
            have hden_le : ∏ h ∈ Finset.Icc (i.1 + 2) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) ≤
                ((k : ℝ) ^ 2) ^ (m - inext.1) := by
              have hcard : (Finset.Icc (i.1 + 2) m).card = m - inext.1 := by
                rw [Nat.card_Icc]; dsimp [inext]; omega
              calc ∏ h ∈ Finset.Icc (i.1 + 2) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)
                  ≤ ∏ _h ∈ Finset.Icc (i.1 + 2) m, (k : ℝ) ^ 2 :=
                    prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _)
                      (fun h hh => hquad_le_k2 h (by have := Finset.mem_Icc.mp hh; omega)
                        (Finset.mem_Icc.mp hh).2)
                _ = ((k : ℝ) ^ 2) ^ (m - inext.1) := by rw [Finset.prod_const, hcard]
            have hden_pos : 0 < ∏ h ∈ Finset.Icc (i.1 + 2) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) :=
              Finset.prod_pos fun h hh => Nat.cast_pos.mpr (by
                have := Finset.mem_Icc.mp hh
                exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
            have hM_ge : ((r : ℝ) / (k : ℝ) ^ 2) ^ (m - inext.1) ≤ M_term := by
              rw [hM_eq, div_pow]
              calc (r : ℝ) ^ (m - inext.1) / ((k : ℝ) ^ 2) ^ (m - inext.1)
                  = (1 / ((k : ℝ) ^ 2) ^ (m - inext.1)) * (r : ℝ) ^ (m - inext.1) := by ring
                _ ≤ ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) *
                      ∏ h ∈ Finset.Icc (i.1 + 3) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                      (∏ h ∈ Finset.Icc (i.1 + 2) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) *
                      (r : ℝ) ^ (m - inext.1) :=
                    mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hnum_ge1 hden_pos hden_le) (by positivity)
            have hge4 : 4 / δ ≤ M_term := by
              have hbase : 1 ≤ (r : ℝ) / (k : ℝ) ^ 2 := by
                rw [one_le_div (by positivity)]
                have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
                nlinarith
              have h1 : (r : ℝ) / (k : ℝ) ^ 2 ≤ ((r : ℝ) / (k : ℝ) ^ 2) ^ (m - inext.1) := by
                simpa using pow_le_pow_right₀ hbase (show 1 ≤ m - inext.1 by dsimp [inext]; omega)
              have h2 : 4 / δ ≤ (r : ℝ) / (k : ℝ) ^ 2 := by
                dsimp only [δ]
                rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
                have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
                nlinarith
              exact h2.trans (h1.trans hM_ge)
            have := mul_le_mul_of_nonneg_left hge4 (by positivity : 0 ≤ δ / 4)
            have hcancel : (δ / 4) * (4 / δ) = 1 := by field_simp [hδ_pos.ne']
            linarith
          have hsum_le : ∑ j : Fin m, (if i.1 < j.1 then L j i * a₀ j else 0) ≤
              (1 + ε₀) ^ (m - inext.1) * M_term * (1 + ∑ j : Fin m, if inext.1 < j.1 then (δ / 4) ^ (j.1 - inext.1) else 0) := by
            have hsplit : ∑ j : Fin m, (if i.1 < j.1 then L j i * a₀ j else 0) =
                L inext i * a₀ inext + ∑ j : Fin m, if inext.1 < j.1 then L j i * a₀ j else 0 := by
              have hin_sum : L inext i * a₀ inext = ∑ j : Fin m, if inext = j then L j i * a₀ j else 0 := by simp
              rw [hin_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases heq : inext = j
              · subst heq; simp [inext]
              · have hne : j.1 ≠ inext.1 := fun h => heq (Fin.ext h.symm)
                by_cases hlt : inext.1 < j.1
                · simp [heq, hlt, show i.1 < j.1 by dsimp [inext] at hlt; omega]
                · simp [heq, hlt, show ¬ i.1 < j.1 by dsimp [inext] at hlt hne; omega]
            rw [hsplit, mul_add, mul_one, Finset.mul_sum]
            refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
            · have h1 : L inext i ≤ (Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) /
                  (Nat.choose k ((i.1 + 2) * p - 1) : ℝ) := by simpa [inext] using hsub_next.2
              calc L inext i * a₀ inext
                  ≤ ((Nat.choose ((m - i.1) * p - 1) (p - 1) : ℝ) / (Nat.choose k ((i.1 + 2) * p - 1) : ℝ)) *
                      ((1 + ε₀) ^ (m - inext.1) * aTilde r p m inext) :=
                    mul_le_mul h1 hih_next.2 (ha₀_pos inext).le (by positivity)
                _ = (1 + ε₀) ^ (m - inext.1) * M_term := by dsimp only [M_term]; ring
            · split_ifs with hlt
              · have hsub_j := (hL_sub_bounds j i (by dsimp [inext] at hlt; omega)).2
                have hih_j := (ih (m - 1 - j.1) (by dsimp [inext] at hlt; omega) j rfl).2
                have hpow_le : (1 + ε₀) ^ (m - j.1) ≤ (1 + ε₀) ^ (m - inext.1) :=
                  pow_le_pow_right₀ (by dsimp only [ε₀]; linarith) (by omega)
                have hrj := hratio_j j hlt
                calc L j i * a₀ j
                    ≤ ((Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                        ((1 + ε₀) ^ (m - inext.1) * aTilde r p m j) :=
                      mul_le_mul hsub_j (hih_j.trans (mul_le_mul_of_nonneg_right hpow_le (aTilde_pos r p m hp hm (by omega) j).le))
                        (ha₀_pos j).le (by positivity)
                  _ = (1 + ε₀) ^ (m - inext.1) *
                        (((Nat.choose (k - (i.1 + 1) * p) ((m - j.1) * p) : ℝ) / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                          aTilde r p m j) := by ring
                  _ ≤ (1 + ε₀) ^ (m - inext.1) * ((δ / 4) ^ (j.1 - inext.1) * M_term) :=
                      mul_le_mul_of_nonneg_left hrj (by positivity)
                  _ = (1 + ε₀) ^ (m - inext.1) * M_term * (δ / 4) ^ (j.1 - inext.1) := by ring
              · simp
          have hgeom : (∑ j : Fin m, if inext.1 < j.1 then (δ / 4) ^ (j.1 - inext.1) else 0) ≤ δ / 2 := by
            have hsum_eq : (∑ j : Fin m, if inext.1 < j.1 then (δ / 4) ^ (j.1 - inext.1) else 0) =
                (δ / 4) * ∑ t ∈ Finset.range (m - 1 - inext.1), (δ / 4) ^ t := by
              rw [Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_bij (fun j _ => j.1 - inext.1 - 1) ?_ ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                simp only [Finset.mem_range]; omega
              · intro j₁ hj₁ j₂ hj₂ h
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
                exact Fin.ext (by omega)
              · intro t ht; have ht' := Finset.mem_range.mp ht
                refine ⟨⟨inext.1 + 1 + t, by omega⟩, ?_, by simp; omega⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have hexp : j.1 - inext.1 = (j.1 - inext.1 - 1) + 1 := by omega
                conv_lhs => rw [hexp, pow_succ']
            rw [hsum_eq]
            have hgs : ∑ t ∈ Finset.range (m - 1 - inext.1), (δ / 4) ^ t ≤ 2 := by
              rw [geom_sum_eq (by linarith only [hδ_lt])]
              have h1 : ((δ / 4) ^ (m - 1 - inext.1) - 1) / (δ / 4 - 1) =
                  (1 - (δ / 4) ^ (m - 1 - inext.1)) / (1 - δ / 4) := by
                rw [div_eq_div_iff (by linarith only [hδ_lt]) (by linarith only [hδ_lt])]; ring
              rw [h1, div_le_iff₀ (by linarith only [hδ_lt])]
              have hnn : 0 ≤ (δ / 4) ^ (m - 1 - inext.1) := by positivity
              linarith only [hnn, hδ_lt]
            nlinarith only [hgs, hδ_pos]
          have hM_nn : 0 ≤ M_term := by dsimp only [M_term]; exact mul_nonneg (by positivity) (aTilde_pos r p m hp hm (by omega) inext).le
          have h1_le' : (1 : ℝ) ≤ (1 + ε₀) ^ (m - inext.1) * M_term * (δ / 4) := by
            have hpow1 : (1 : ℝ) ≤ (1 + ε₀) ^ (m - inext.1) := one_le_pow₀ (by dsimp only [ε₀]; linarith)
            calc (1 : ℝ) ≤ (δ / 4) * M_term := h1_le
              _ ≤ (1 + ε₀) ^ (m - inext.1) * ((δ / 4) * M_term) := le_mul_of_one_le_left (by positivity) hpow1
              _ = (1 + ε₀) ^ (m - inext.1) * M_term * (δ / 4) := by ring
          have htot : 1 + ∑ j : Fin m, (if i.1 < j.1 then L j i * a₀ j else 0) ≤
              (1 + ε₀) ^ (m - inext.1) * (1 + 3 * δ / 4) *
                ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
                aTilde r p m i := by
            have htot0 : 1 + ∑ j : Fin m, (if i.1 < j.1 then L j i * a₀ j else 0) ≤
                (1 + ε₀) ^ (m - inext.1) * (1 + 3 * δ / 4) * M_term := by
              have hmul_g : (1 + ε₀) ^ (m - inext.1) * M_term *
                  (1 + ∑ j : Fin m, if inext.1 < j.1 then (δ / 4) ^ (j.1 - inext.1) else 0) ≤
                  (1 + ε₀) ^ (m - inext.1) * M_term * (1 + δ / 2) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hgeom) (by positivity)
              linarith only [h1_le', hsum_le, hmul_g]
            calc 1 + ∑ j : Fin m, (if i.1 < j.1 then L j i * a₀ j else 0)
                ≤ (1 + ε₀) ^ (m - inext.1) * (1 + 3 * δ / 4) * M_term := htot0
              _ = (1 + ε₀) ^ (m - inext.1) * (1 + 3 * δ / 4) *
                    ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) / ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) *
                    aTilde r p m i := by
                  dsimp only [M_term]; linear_combination (1 + ε₀) ^ (m - inext.1) * (1 + 3 * δ / 4) * hmain_id
          have hlo_diag := mul_le_mul_of_nonneg_right hdiag_i.1 (ha₀_pos i).le
          rw [ha₀_rec] at hlo_diag
          have hcoeff_pos : 0 < ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) /
              ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) := by positivity
          have ha_le1 : (1 - δ) * a₀ i ≤ (1 + ε₀) ^ (m - inext.1) * (1 + 3 * δ / 4) * aTilde r p m i := by
            nlinarith only [hlo_diag, htot, hcoeff_pos]
          have hfrac : (1 + 3 * δ / 4) / (1 - δ) ≤ 1 + ε₀ := by
            rw [div_le_iff₀ (by linarith only [hδ_lt])]; dsimp only [ε₀]; nlinarith only [hδ_pos, hδ_lt]
          have ha_le2 : a₀ i ≤ (1 + ε₀) ^ (m - inext.1) * ((1 + 3 * δ / 4) / (1 - δ)) * aTilde r p m i := by
            have h1 : a₀ i ≤ ((1 + ε₀) ^ (m - inext.1) * (1 + 3 * δ / 4) * aTilde r p m i) / (1 - δ) :=
              (le_div_iff₀ (by linarith only [hδ_lt] : 0 < 1 - δ)).mpr (by linarith only [ha_le1])
            convert h1 using 1; ring
          have hexp : m - i.1 = (m - inext.1) + 1 := by dsimp [inext]; omega
          calc a₀ i ≤ (1 + ε₀) ^ (m - inext.1) * ((1 + 3 * δ / 4) / (1 - δ)) * aTilde r p m i := ha_le2
            _ ≤ (1 + ε₀) ^ (m - inext.1) * (1 + ε₀) * aTilde r p m i :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by positivity))
                  (aTilde_pos r p m hp hm (by omega) i).le
            _ = (1 + ε₀) ^ (m - i.1) * aTilde r p m i := by rw [hexp, pow_succ]
  have ha₀_factor2 : ∀ i : Fin m, (1 / 2 : ℝ) * aTilde r p m i ≤ a₀ i ∧ a₀ i ≤ 2 * aTilde r p m i := by
    intro i
    have hbd := ha₀_bounds i
    have hmi_le_m : ((m - i.1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - i.1 ≤ m)
    have hlo : (1 / 2 : ℝ) ≤ (1 - ε₀) ^ (m - i.1) := by
      have h1 := one_sub_pow_ge ε₀ (m - i.1) (by dsimp only [ε₀]; linarith) (by dsimp only [ε₀]; linarith)
      nlinarith
    have hhi : (1 + ε₀) ^ (m - i.1) ≤ 2 := by
      have h1 := one_add_pow_le ε₀ (m - i.1) (by dsimp only [ε₀]; linarith) (by nlinarith)
      nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right hlo (aTilde_pos r p m hp hm (by omega) i).le).trans hbd.1,
           hbd.2.trans (mul_le_mul_of_nonneg_right hhi (aTilde_pos r p m hp hm (by omega) i).le)⟩
  -- Step 3b: Primal M-matrix perturbation η_primal ≤ 8 * k^9 / r ≤ 1/8 < 1/2
  set η_primal : ℝ := ∑ i : Fin m,
    (∑ j : Fin m, if j.1 < i.1 then |U j i| * a₀ j else 0) / (|L i i| * a₀ i)
  -- Helper ratio: (aTilde j / choose k ℓ_j) / (aTilde i / choose k ℓ_i) ≤ r^(i - j) * k^((i - j) * (p - 1)) for j < i
  have haT_ratio_bound : ∀ j i : Fin m, j.1 < i.1 →
      aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) ≤
      (aTilde r p m i / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ)) *
        ((r : ℝ) ^ (i.1 - j.1) * (k : ℝ) ^ ((i.1 - j.1) * (p - 1))) := by
    intro j i hji
    set d := i.1 - j.1
    have hch_lj_ne : (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by
        dsimp only [k]; have : (j.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega)).ne'
    have hch_li_ne : (Nat.choose k ((i.1 + 1) * p - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by
        dsimp only [k]; have : (i.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega)).ne'
    have h1 : aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) =
        ((∏ h ∈ Finset.Icc (j.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
         (∏ h ∈ Finset.Icc (j.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) * (r : ℝ) ^ (m - j.1) := by
      unfold aTilde; dsimp only [k] at hch_lj_ne ⊢; field_simp [hch_lj_ne]
    have h2 : aTilde r p m i / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ) =
        ((∏ h ∈ Finset.Icc (i.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
         (∏ h ∈ Finset.Icc (i.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) * (r : ℝ) ^ (m - i.1) := by
      unfold aTilde; dsimp only [k] at hch_li_ne ⊢; field_simp [hch_li_ne]
    rw [h1, h2]
    have hsp1 : Finset.Icc (j.1 + 2) m = Finset.Icc (j.1 + 2) (i.1 + 1) ∪ Finset.Icc (i.1 + 2) m := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1' : Disjoint (Finset.Icc (j.1 + 2) (i.1 + 1)) (Finset.Icc (i.1 + 2) m) := by
      rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsp2 : Finset.Icc (j.1 + 1) m = Finset.Icc (j.1 + 1) i.1 ∪ Finset.Icc (i.1 + 1) m := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd2' : Disjoint (Finset.Icc (j.1 + 1) i.1) (Finset.Icc (i.1 + 1) m) := by
      rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsp1, Finset.prod_union hd1', hsp2, Finset.prod_union hd2']
    have hpow_r : (r : ℝ) ^ (m - j.1) = (r : ℝ) ^ (m - i.1) * (r : ℝ) ^ d := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_r]
    have hnum_le : ∏ h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) ≤
        (k : ℝ) ^ (d * (p - 1)) := by
      have hcard : (Finset.Icc (j.1 + 2) (i.1 + 1)).card = d := by rw [Nat.card_Icc]; omega
      calc ∏ h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)
          ≤ ∏ _h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), (k : ℝ) ^ (p - 1) := by
            refine prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _) fun h hh => ?_
            have ha := choose_le_pow_self ((m + 2 - h) * p - 1) (p - 1)
            have hb : (m + 2 - h) * p - 1 ≤ k := by
              dsimp only [k]; have := Finset.mem_Icc.mp hh
              have : m + 2 - h ≤ m + 1 := by omega
              have : (m + 2 - h) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p this
              omega
            exact_mod_cast ha.trans (Nat.pow_le_pow_left hb (p - 1))
        _ = ((k : ℝ) ^ (p - 1)) ^ d := by rw [Finset.prod_const, hcard]
        _ = (k : ℝ) ^ (d * (p - 1)) := by rw [← pow_mul, mul_comm]
    have hden_ge1 : (1 : ℝ) ≤ ∏ h ∈ Finset.Icc (j.1 + 1) i.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) :=
      one_le_prod_nn _ _ fun h hh => Nat.one_le_cast.mpr (by
        have := Finset.mem_Icc.mp hh
        exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
    have hfrac_le : (∏ h ∈ Finset.Icc (j.1 + 2) (i.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
        (∏ h ∈ Finset.Icc (j.1 + 1) i.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) ≤
        (k : ℝ) ^ (d * (p - 1)) := by
      rw [div_le_iff₀ (by linarith)]
      calc _ ≤ (k : ℝ) ^ (d * (p - 1)) := hnum_le
        _ = (k : ℝ) ^ (d * (p - 1)) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) ^ (d * (p - 1)) * _ := mul_le_mul_of_nonneg_left hden_ge1 (by positivity)
    have hbase_nn : 0 ≤ ((∏ h ∈ Finset.Icc (i.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
        (∏ h ∈ Finset.Icc (i.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) * (r : ℝ) ^ (m - i.1) := by
      rw [← h2]; exact div_nonneg (aTilde_pos r p m hp hm (by omega) i).le (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac_le (pow_nonneg hr_pos.le d)) hbase_nn
    convert hmul using 1
    ring
  have hη_primal_le : η_primal ≤ 8 * (k : ℝ) ^ 9 / (r : ℝ) := by
    have hpair : ∀ i j : Fin m, j.1 < i.1 →
        (|U j i| * a₀ j) / (|L i i| * a₀ i) ≤ 16 * (k : ℝ) ^ 7 / (r : ℝ) := by
      intro i j hji
      set d := i.1 - j.1
      have hU := hU_sup_bounds j i hji
      have hch_lj_pos : (0 : ℝ) < Nat.choose k ((j.1 + 1) * p - 1) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by
          dsimp only [k]; have : (j.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
      have hch_li_pos : (0 : ℝ) < Nat.choose k ((i.1 + 1) * p - 1) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by
          dsimp only [k]; have : (i.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))
      have hLii_lo : 1 / (2 * (Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ)) ≤ |L i i| := by
        rw [abs_of_neg (hL_diag i)]
        refine le_trans ?_ (hL_diag_bounds i).1
        have h1 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
        have h2 : (1 : ℝ) ≤ (((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) :=
          Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
        calc 1 / (2 * (Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))
            = (1 / 2) * (1 / ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) := by ring
          _ ≤ (1 - δ) * ((((i.1 + 1) * (m - i.1) * p ^ 2 : ℕ) : ℝ) /
                ((Nat.choose k ((i.1 + 1) * p - 1) : ℝ) * (r : ℝ))) :=
              mul_le_mul h1 (div_le_div_of_nonneg_right h2 (by positivity)) (by positivity) (by linarith)
      have ha_ratio : (a₀ j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) /
          (a₀ i / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ)) ≤
          4 * (r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1)) := by
        rw [div_le_iff₀ (div_pos (ha₀_pos i) hch_li_pos)]
        have h1 := (ha₀_factor2 j).2
        have h2 := (ha₀_factor2 i).1
        have h3 := haT_ratio_bound j i hji
        calc a₀ j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)
            ≤ 2 * (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hch_lj_pos.le
          _ ≤ 2 * ((aTilde r p m i / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ)) *
                ((r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1)))) :=
              mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ = 4 * (r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1)) *
                (((1 / 2) * aTilde r p m i) / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ)) := by ring
          _ ≤ 4 * (r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1)) *
                (a₀ i / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hch_li_pos.le) (by positivity)
      have hUL_le : (|U j i| * (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) /
          (|L i i| * (Nat.choose k ((i.1 + 1) * p - 1) : ℝ)) ≤
          4 * (k : ℝ) ^ (2 * (d * p + 1)) / (r : ℝ) ^ (d * p) := by
        have hnum : |U j i| * (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) ≤
            2 * (k : ℝ) ^ (2 * (d * p + 1)) / (r : ℝ) ^ (d * p + 1) := by
          have := mul_le_mul_of_nonneg_right hU hch_lj_pos.le
          dsimp only [d]; convert this using 1; field_simp [hch_lj_pos.ne']
        have hden : 1 / (2 * (r : ℝ)) ≤ |L i i| * (Nat.choose k ((i.1 + 1) * p - 1) : ℝ) := by
          have := mul_le_mul_of_nonneg_right hLii_lo hch_li_pos.le
          convert this using 1; field_simp [hch_li_pos.ne']
        calc _ ≤ (2 * (k : ℝ) ^ (2 * (d * p + 1)) / (r : ℝ) ^ (d * p + 1)) / (1 / (2 * (r : ℝ))) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 4 * (k : ℝ) ^ (2 * (d * p + 1)) / (r : ℝ) ^ (d * p) := by
              rw [pow_succ]; field_simp [hr_pos.ne']; ring
      have hexp_bound : (k : ℝ) ^ (2 * (d * p + 1)) * (k : ℝ) ^ (d * (p - 1)) / (r : ℝ) ^ (d * (p - 1)) ≤
          (k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ)) ^ (d * (p - 1)) := by
        rw [div_pow, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hr_pos.le _)
        rw [← pow_add, ← pow_mul, ← pow_add]
        refine pow_le_pow_right₀ (by linarith) ?_
        have h1 : 3 * p - 1 ≤ 5 * (p - 1) := by omega
        have h2 : d * (3 * p - 1) ≤ d * (5 * (p - 1)) := Nat.mul_le_mul_left d h1
        have h2' : d * (5 * (p - 1)) = 5 * (d * (p - 1)) := by ring
        have h3 : 2 * (d * p + 1) + d * (p - 1) = 2 + d * (3 * p - 1) := by
          have : d * (p - 1) + d = d * p := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          have : d * (3 * p - 1) + d = 3 * (d * p) := by
            have h4 : (3 * p - 1) + 1 = 3 * p := by omega
            calc d * (3 * p - 1) + d = d * ((3 * p - 1) + 1) := by ring
              _ = d * (3 * p) := by rw [h4]
              _ = 3 * (d * p) := by ring
          omega
        omega
      have hk5r_le1 : (k : ℝ) ^ 5 / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr_pos]
        have : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
        nlinarith
      have hpow_drop : ((k : ℝ) ^ 5 / (r : ℝ)) ^ (d * (p - 1)) ≤ (k : ℝ) ^ 5 / (r : ℝ) := by
        simpa using pow_le_pow_of_le_one (by positivity) hk5r_le1 (show 1 ≤ d * (p - 1) by
          have : 1 ≤ d := by omega
          have : 1 ≤ p - 1 := by omega
          nlinarith)
      have hr_cancel : (r : ℝ) ^ d / (r : ℝ) ^ (d * p) = 1 / (r : ℝ) ^ (d * (p - 1)) := by
        have h1 : d + d * (p - 1) = d * p := by
          have hp' : 1 + (p - 1) = p := by omega
          calc d + d * (p - 1) = d * (1 + (p - 1)) := by ring
            _ = d * p := by rw [hp']
        rw [← h1, pow_add]
        field_simp [(pow_pos hr_pos d).ne', (pow_pos hr_pos (d * (p - 1))).ne']
      calc (|U j i| * a₀ j) / (|L i i| * a₀ i)
          = ((|U j i| * (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) /
              (|L i i| * (Nat.choose k ((i.1 + 1) * p - 1) : ℝ))) *
            ((a₀ j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) /
              (a₀ i / (Nat.choose k ((i.1 + 1) * p - 1) : ℝ))) := by
            field_simp [hch_lj_pos.ne', hch_li_pos.ne']
        _ ≤ (4 * (k : ℝ) ^ (2 * (d * p + 1)) / (r : ℝ) ^ (d * p)) *
              (4 * (r : ℝ) ^ d * (k : ℝ) ^ (d * (p - 1))) :=
            mul_le_mul hUL_le ha_ratio
              (div_nonneg (div_nonneg (ha₀_pos j).le hch_lj_pos.le) (div_nonneg (ha₀_pos i).le hch_li_pos.le))
              (by positivity)
        _ = 16 * ((k : ℝ) ^ (2 * (d * p + 1)) * (k : ℝ) ^ (d * (p - 1)) * ((r : ℝ) ^ d / (r : ℝ) ^ (d * p))) := by ring
        _ = 16 * ((k : ℝ) ^ (2 * (d * p + 1)) * (k : ℝ) ^ (d * (p - 1)) / (r : ℝ) ^ (d * (p - 1))) := by
            rw [hr_cancel]; ring
        _ ≤ 16 * ((k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ)) ^ (d * (p - 1))) :=
            mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
        _ ≤ 16 * ((k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_drop (by positivity)) (by norm_num)
        _ = 16 * (k : ℝ) ^ 7 / (r : ℝ) := by ring
    dsimp only [η_primal]
    have h1 : ∀ i : Fin m,
        (∑ j : Fin m, if j.1 < i.1 then |U j i| * a₀ j else 0) / (|L i i| * a₀ i) ≤
        ∑ j : Fin m, if j.1 < i.1 then 16 * (k : ℝ) ^ 7 / (r : ℝ) else 0 := by
      intro i; rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hlt
      · exact hpair i j hlt
      · simp
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    have hcount : ∑ i : Fin m, ∑ j : Fin m, (if j.1 < i.1 then (16 * (k : ℝ) ^ 7 / (r : ℝ)) else 0) =
        (((Finset.univ.filter (fun p : Fin m × Fin m => p.2.1 < p.1.1)).card : ℕ) : ℝ) *
          (16 * (k : ℝ) ^ 7 / (r : ℝ)) := by
      rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hcount]
    have hcard_le : (Finset.univ.filter (fun p : Fin m × Fin m => p.2.1 < p.1.1)).card ≤ m * (m - 1) / 2 := by
      have hswap : (Finset.univ.filter (fun p : Fin m × Fin m => p.2.1 < p.1.1)).card =
          (Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
      rw [hswap]
      -- Same bound ≤ m*(m-1)/2
      have hbij : (Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1)).card =
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
        refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (fun h => by rw [h] at hp'; exact lt_irrefl _ hp')⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
          have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22 <;> first | omega | exact Prod.ext h11 h22
        · intro S hS
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
          by_cases hlt : x.1 < y.1
          · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · have hlt' : y.1 < x.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hxy (Fin.ext h.symm))
            exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, Finset.pair_comm y x⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
    have hm2_le : ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
      have hnat : 2 * (m * (m - 1) / 2) ≤ k ^ 2 := by
        have h1 : 2 * (m * (m - 1) / 2) ≤ m * (m - 1) := Nat.mul_div_le _ 2
        have h2 : m ≤ k := by
          dsimp only [k]; have : (m + 1) * 2 ≤ (m + 1) * p := Nat.mul_le_mul_left (m + 1) hp; omega
        have h3 : m * (m - 1) ≤ k * k := Nat.mul_le_mul h2 (by omega)
        rw [sq]; exact h1.trans h3
      have hR : 2 * ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    calc (((Finset.univ.filter (fun p : Fin m × Fin m => p.2.1 < p.1.1)).card : ℕ) : ℝ) *
            (16 * (k : ℝ) ^ 7 / (r : ℝ))
        ≤ ((m * (m - 1) / 2 : ℕ) : ℝ) * (16 * (k : ℝ) ^ 7 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ ≤ ((k : ℝ) ^ 2 / 2) * (16 * (k : ℝ) ^ 7 / (r : ℝ)) := mul_le_mul_of_nonneg_right hm2_le (by positivity)
      _ = 8 * (k : ℝ) ^ 9 / (r : ℝ) := by ring
  have hη_primal_lt : η_primal < 1 / 2 := by
    have : 8 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hr_pos]; linarith
    linarith
  obtain ⟨_, a, ha_eq, ha_bounds⟩ := hM_primal.2.2 hη_primal_lt
  rw [← hA_eq] at ha_eq
  -- Deduce a_i ∈ [(1/3) aTilde i, 3 aTilde i]
  have ha_3 : ∀ i : Fin m, (1 / 3 : ℝ) * aTilde r p m i ≤ a i ∧ a i ≤ 3 * aTilde r p m i := by
    intro i
    have hη8 : η_primal ≤ 1 / 8 := by
      have : 8 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hr_pos]; linarith
      exact hη_primal_le.trans this
    have hη0 : 0 ≤ η_primal := Finset.sum_nonneg fun i' _ => div_nonneg
      (Finset.sum_nonneg fun j' _ => by
        split_ifs
        · exact mul_nonneg (abs_nonneg _) (ha₀_pos j').le
        · exact le_rfl)
      (mul_nonneg (abs_nonneg _) (ha₀_pos i').le)
    have hlo : (2 / 3 : ℝ) ≤ (1 - 2 * η_primal) / (1 - η_primal) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hhi : 1 / (1 - η_primal) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h1 := (ha_bounds i).1
    have h2 := (ha_bounds i).2
    have hf := ha₀_factor2 i
    constructor
    · calc (1 / 3 : ℝ) * aTilde r p m i = (2 / 3) * ((1 / 2) * aTilde r p m i) := by ring
        _ ≤ ((1 - 2 * η_primal) / (1 - η_primal)) * a₀ i :=
            mul_le_mul hlo hf.1 (mul_nonneg (by norm_num) (aTilde_pos r p m hp hm (by omega) i).le) (by linarith)
        _ ≤ a i := h1
    · calc a i ≤ (1 / (1 - η_primal)) * a₀ i := h2
        _ ≤ (3 / 2) * (2 * aTilde r p m i) := mul_le_mul hhi hf.2 (ha₀_pos i).le (by norm_num)
        _ = 3 * aTilde r p m i := by ring
  -- Duality identity: ∑ a = ∑ y
  have hsum_a_eq_y : ∑ i : Fin m, a i = ∑ i : Fin m, y i := by
    have h1 : dotProduct a (A.mulVec y) = - ∑ i : Fin m, a i := by
      rw [hy_eq]; simp [dotProduct]
    have h2 : dotProduct (Aᵀ.mulVec a) y = - ∑ i : Fin m, y i := by
      rw [ha_eq]; simp [dotProduct]
    have h3 : dotProduct a (A.mulVec y) = dotProduct (Aᵀ.mulVec a) y := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Step 4: Global primal feasibility g(t) = 1 + ∑ j, a j * P_{t, s_j} ≥ 0 for all t ≤ k
  have hg_nonneg : ∀ t ≤ k,
      0 ≤ 1 + ∑ j : Fin m, a j * normEberlein r k t ((m - j.1) * p) := by
    intro t ht
    by_cases ht0 : t = 0
    · -- t = 0: normEberlein r k 0 s = 1
      subst ht0
      have hP0 : ∀ j : Fin m, normEberlein r k 0 ((m - j.1) * p) = 1 := by
        intro j
        unfold normEberlein eberlein johnsonValency
        simp only [Nat.zero_min, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
          Nat.cast_one, one_mul, Nat.sub_zero]
        have hpos : (Nat.choose k ((m - j.1) * p) : ℝ) * (Nat.choose (r - k) ((m - j.1) * p) : ℝ) ≠ 0 := by
          have hsj : (m - j.1) * p ≤ k := by
            dsimp only [k]; have : (m - j.1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
            have : m * p + 1 ≤ (m + 1) * p := by rw [Nat.add_mul, one_mul]; omega
            omega
          exact (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hsj))
            (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).ne'
        exact div_self hpos
      simp_rw [hP0, mul_one]
      have hsum_nn : 0 ≤ ∑ j : Fin m, a j :=
        Finset.sum_nonneg fun j _ => le_trans (mul_nonneg (by norm_num) (aTilde_pos r p m hp hm (by omega) j).le) (ha_3 j).1
      linarith
    · -- t ≥ 1: write t = q * p + τ with τ = t % p
      set q := t / p
      set τ := t % p
      have ht_eq : t = q * p + τ := by
        dsimp only [q, τ]; have hdm := Nat.div_add_mod t p; rw [mul_comm] at hdm; omega
      have hτ_lt : τ < p := Nat.mod_lt t (by omega)
      by_cases hτ0 : τ = 0
      · -- t = q * p with 1 ≤ q ≤ m: g(t) = 0!
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by
          rw [hq0, zero_mul, zero_add] at ht_eq; omega
        have hqm : q ≤ m := by
          have : q * p ≤ k := by omega
          dsimp only [k] at this
          by_contra h; push_neg at h
          have : (m + 1) * p ≤ q * p := Nat.mul_le_mul_right p h
          omega
        let idx : Fin m := ⟨q - 1, by omega⟩
        have htid : (idx.1 + 1) * p = t := by dsimp [idx]; rw [Nat.sub_add_cancel hq1]; omega
        have hzero := congrFun ha_eq idx
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, eberleinSubmatrix, htid] at hzero
        have hsum_eq : ∑ j : Fin m, a j * normEberlein r k t ((m - j.1) * p) = -1 := by
          dsimp only [k]; simpa [mul_comm] using hzero
        linarith
      · -- τ ∈ [1, p - 1]
        have hτ1 : 1 ≤ τ := Nat.pos_of_ne_zero hτ0
        by_cases hqm : q < m
        · -- Case t = i * p + τ with 0 ≤ i < m (here i = q)
          let idx : Fin m := ⟨q, hqm⟩
          -- For j ≥ idx: t + s_j ≤ k, so P_{t, s_j} > 0
          have hge_nn : ∀ j : Fin m, idx.1 ≤ j.1 →
              0 ≤ a j * normEberlein r k t ((m - j.1) * p) := by
            intro j hj
            have hts : t + (m - j.1) * p ≤ k := by
              dsimp only [k, idx] at hj ⊢
              have h1 : q + (m - j.1) ≤ m := by omega
              have h2 : q * p + (m - j.1) * p ≤ m * p := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right p h1
              have h3 : m * p + τ ≤ (m + 1) * p - 1 := by
                rw [Nat.add_mul, one_mul]; omega
              omega
            have heb := (eberlein_subdiagonal r k t ((m - j.1) * p) hk3 hr_eb (by omega)
              (Nat.mul_pos (by omega) (by omega)) hts).1
            have hP_nn : 0 ≤ normEberlein r k t ((m - j.1) * p) :=
              le_trans (mul_nonneg (by linarith) (by positivity)) heb
            exact mul_nonneg (le_trans (mul_nonneg (by norm_num) (aTilde_pos r p m hp hm (by omega) j).le) (ha_3 j).1) hP_nn
          -- Keep j = idx: a_idx * P_{t, s_idx} ≥ (1/4) * (aTilde idx / choose k ℓ_idx) * choose ((m + 1 - q)*p - 1 - τ) (p - 1 - τ)
          have hlead_lo : (1 / 4 : ℝ) * (aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
              (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ) ≤
              a idx * normEberlein r k t ((m - idx.1) * p) := by
            have hts : t + (m - idx.1) * p ≤ k := by
              dsimp only [k, idx]
              have h1 : q * p + (m - q) * p = m * p := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
              have h2 : m * p + τ ≤ (m + 1) * p - 1 := by rw [Nat.add_mul, one_mul]; omega
              omega
            have heb := (eberlein_subdiagonal r k t ((m - idx.1) * p) hk3 hr_eb (by omega)
              (Nat.mul_pos (by omega) (by omega)) hts).1
            have hch_symm1 : Nat.choose k ((m - idx.1) * p) = Nat.choose k ((idx.1 + 1) * p - 1) := by
              have : k - (m - idx.1) * p = (idx.1 + 1) * p - 1 := by
                dsimp only [k, idx]
                have h1 : (q + 1) + (m - q) = m + 1 := by omega
                have h2 : (q + 1) * p + (m - q) * p = (m + 1) * p := by rw [← Nat.add_mul, h1]
                have h3 : 1 ≤ (m + 1) * p := by nlinarith
                omega
              rw [← this, Nat.choose_symm (by
                dsimp only [k, idx]
                have : (m - q) * p ≤ m * p := Nat.mul_le_mul_right p (Nat.sub_le m q)
                have : m * p + 1 ≤ (m + 1) * p := by rw [Nat.add_mul, one_mul]; omega
                omega)]
            have hch_symm2 : Nat.choose (k - t) ((m - idx.1) * p) =
                Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) := by
              have h1 : k - t = (m + 1 - q) * p - 1 - τ := by
                dsimp only [k]
                have ha : q + (m + 1 - q) = m + 1 := by omega
                have hb : q * p + (m + 1 - q) * p = (m + 1) * p := by rw [← Nat.add_mul, ha]
                omega
              rw [h1]
              have h2 : ((m + 1 - q) * p - 1 - τ) - (m - idx.1) * p = p - 1 - τ := by
                dsimp only [idx]
                have ha : m + 1 - q = (m - q) + 1 := by omega
                rw [ha, Nat.add_mul, one_mul]; omega
              rw [← h2, Nat.choose_symm (by
                dsimp only [idx]
                have ha : m + 1 - q = (m - q) + 1 := by omega
                rw [ha, Nat.add_mul, one_mul]; omega)]
            rw [hch_symm1, hch_symm2] at heb
            have h13 : (1 / 4 : ℝ) ≤ (1 / 3) * (1 - 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) := by linarith
            calc (1 / 4 : ℝ) * (aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
                  (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ)
                ≤ ((1 / 3) * aTilde r p m idx) *
                  ((1 - 2 * (k : ℝ) ^ 3 / ((r : ℝ) - 2 * (k : ℝ))) *
                    ((Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ) /
                      (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ))) := by
                    have hnn : 0 ≤ (aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
                        (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ) :=
                      mul_nonneg (div_nonneg (aTilde_pos r p m hp hm (by omega) idx).le (Nat.cast_nonneg _))
                        (Nat.cast_nonneg _)
                    have hmul := mul_le_mul_of_nonneg_right h13 hnn
                    calc (1 / 4 : ℝ) * (aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
                          (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ)
                        = (1 / 4 : ℝ) * ((aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
                          (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ)) := by ring
                      _ ≤ _ := hmul
                      _ = _ := by ring
              _ ≤ a idx * normEberlein r k t ((m - idx.1) * p) :=
                  mul_le_mul (ha_3 idx).1 heb
                    (mul_nonneg (by linarith only [h2k3_le_δ, hδ_lt]) (by positivity))
                    (le_trans (mul_nonneg (by norm_num) (aTilde_pos r p m hp hm (by omega) idx).le) (ha_3 idx).1)
          have hlead_pos : 0 < a idx * normEberlein r k t ((m - idx.1) * p) := by
            refine lt_of_lt_of_le ?_ hlead_lo
            refine mul_pos (mul_pos (by norm_num) (div_pos (aTilde_pos r p m hp hm (by omega) idx)
              (Nat.cast_pos.mpr (Nat.choose_pos (by
                dsimp only [k, idx]; have : (q + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega))))) ?_
            exact Nat.cast_pos.mpr (Nat.choose_pos (by
              have : 1 ≤ m + 1 - q := by omega
              have : p ≤ (m + 1 - q) * p := by nlinarith
              omega))
          -- For j < idx: |a j * P_{t, s_j}| ≤ (24 * k^7 / r) * (a idx * P_{t, s_idx})
          have hsup_j : ∀ j : Fin m, j.1 < idx.1 →
              |a j * normEberlein r k t ((m - j.1) * p)| ≤
              (24 * (k : ℝ) ^ 7 / (r : ℝ)) * (a idx * normEberlein r k t ((m - idx.1) * p)) := by
            intro j hj
            set d := idx.1 - j.1
            have hd1 : 1 ≤ d := by omega
            have hts : k + 2 ≤ t + (m - j.1) * p := by
              dsimp only [k, idx, d] at hj ⊢
              have h1 : q + (m - j.1) = m + (q - j.1) := by omega
              have h2 : q * p + (m - j.1) * p = m * p + (q - j.1) * p := by rw [← Nat.add_mul, h1, Nat.add_mul]
              have h3 : (m + 1) * p ≤ m * p + (q - j.1) * p := by rw [Nat.add_mul, one_mul]; nlinarith
              omega
            have hu0 : t + (m - j.1) * p - k = (d - 1) * p + τ + 1 := by
              dsimp only [k, idx, d] at hj ⊢
              have h1 : q + (m - j.1) = (m + 1) + (q - j.1 - 1) := by omega
              have h2 : q * p + (m - j.1) * p = (m + 1) * p + (q - j.1 - 1) * p := by rw [← Nat.add_mul, h1, Nat.add_mul]
              have h3 : 1 ≤ (m + 1) * p := Nat.mul_pos (by omega) (by omega)
              omega
            have hsj_le : (m - j.1) * p ≤ k := by
              dsimp only [k]
              have : (m - j.1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
              have : m * p + 1 ≤ (m + 1) * p := by rw [Nat.add_mul, one_mul]; omega
              omega
            have heb := eberlein_superdiagonal r k t ((m - j.1) * p) hk3 hr_eb (by omega) ht
              (Nat.mul_pos (by omega) (by omega)) hsj_le hts
            have hch_symm : Nat.choose k ((m - j.1) * p) = Nat.choose k ((j.1 + 1) * p - 1) := by
              have : k - (m - j.1) * p = (j.1 + 1) * p - 1 := by
                dsimp only [k]
                have h1 : (j.1 + 1) + (m - j.1) = m + 1 := by omega
                have h2 : (j.1 + 1) * p + (m - j.1) * p = (m + 1) * p := by rw [← Nat.add_mul, h1]
                have h3 : 1 ≤ (m + 1) * p := Nat.mul_pos (by omega) (by omega)
                omega
              rw [← this, Nat.choose_symm hsj_le]
            rw [hu0, hch_symm] at heb
            set u₀ := (d - 1) * p + τ + 1
            have ha_pos_j : 0 ≤ a j := le_trans (mul_nonneg (by norm_num) (aTilde_pos r p m hp hm (by omega) j).le) (ha_3 j).1
            have h1 : |a j * normEberlein r k t ((m - j.1) * p)| ≤
                6 * (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                  ((k : ℝ) ^ (2 * u₀) / (r : ℝ) ^ u₀) := by
              rw [abs_mul, abs_of_nonneg ha_pos_j]
              calc a j * |normEberlein r k t ((m - j.1) * p)|
                  ≤ (3 * aTilde r p m j) * (2 * (k : ℝ) ^ (2 * u₀) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ) ^ u₀)) :=
                    mul_le_mul (ha_3 j).2 heb (abs_nonneg _) (mul_nonneg (by norm_num) (aTilde_pos r p m hp hm (by omega) j).le)
                _ = 6 * (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                      ((k : ℝ) ^ (2 * u₀) / (r : ℝ) ^ u₀) := by ring
            -- Use haT_ratio_bound j idx hj and choose ((m+1-q)p-1-τ) (p-1-τ) ≥ 1
            have hch_ge1 : (1 : ℝ) ≤ (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ) :=
              Nat.one_le_cast.mpr (Nat.choose_pos (by
                have : 1 ≤ m + 1 - q := by omega
                have : p ≤ (m + 1 - q) * p := by nlinarith
                omega))
            -- Note: we only need (aTilde j / choose k ℓ_j) / (aTilde idx / choose k ℓ_idx) ≤ r^d * k^(d*(p-1))!
            -- Wait: let's check exponent! d*(p-1) + 2*u₀ = d*(p-1) + 2*(d-1)p + 2τ + 2,
            -- and r^(u₀ - d) = r^((d-1)*(p-1) + τ)!
            -- If d*(p-1) is replaced by (d-1)*(p-1) + (p-1), we need the extra k^(p-1) ≤ k^τ * choose(...)!
            -- YES: choose ((m+1-q)p - 1) (p - 1) ≤ k^τ * choose ((m+1-q)p - 1 - τ) (p - 1 - τ)!
            -- Let's prove that 3-line binomial ratio directly:
            have hch_tau : (Nat.choose ((m + 1 - q) * p - 1) (p - 1) : ℝ) ≤
                (k : ℝ) ^ τ * (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ) := by
              have hstep_n : ∀ n r' s : ℕ, s ≤ r' → r' ≤ n → n ≤ k →
                  Nat.choose n r' ≤ k ^ s * Nat.choose (n - s) (r' - s) := by
                intro n r' s hsr hrn hnk
                induction s generalizing n r' with
                | zero => simp
                | succ s' ihs =>
                  have h1 : Nat.choose n r' * r' = n * Nat.choose (n - 1) (r' - 1) := by
                    have hr_eq : (r' - 1) + 1 = r' := by omega
                    have hn_eq : (n - 1) + 1 = n := by omega
                    have hadd := Nat.add_one_mul_choose_eq (n - 1) (r' - 1)
                    rw [hr_eq, hn_eq] at hadd; linarith only [hadd]
                  have h2 : Nat.choose n r' ≤ n * Nat.choose (n - 1) (r' - 1) := by
                    have hle : Nat.choose n r' ≤ Nat.choose n r' * r' := Nat.le_mul_of_pos_right _ (by omega)
                    omega
                  have h3 := ihs (n - 1) (r' - 1) (by omega) (by omega) (by omega)
                  have hsub1 : (n - 1) - s' = n - (s' + 1) := by omega
                  have hsub2 : (r' - 1) - s' = r' - (s' + 1) := by omega
                  rw [hsub1, hsub2] at h3
                  calc Nat.choose n r' ≤ n * Nat.choose (n - 1) (r' - 1) := h2
                    _ ≤ k * (k ^ s' * Nat.choose (n - (s' + 1)) (r' - (s' + 1))) := Nat.mul_le_mul hnk h3
                    _ = k ^ (s' + 1) * Nat.choose (n - (s' + 1)) (r' - (s' + 1)) := by rw [pow_succ']; ring
              exact_mod_cast hstep_n ((m + 1 - q) * p - 1) (p - 1) τ (by omega)
                (by have : p ≤ (m + 1 - q) * p := Nat.le_mul_of_pos_left p (by omega); omega)
                (by dsimp only [k]; have : (m + 1 - q) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (Nat.sub_le _ _); omega)
            -- And tighten haT_ratio_bound by keeping the last factor choose ((m+1-q)p - 1) (p - 1) explicit:
            have haT_tight : aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) ≤
                (aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
                ((r : ℝ) ^ d * (Nat.choose ((m + 1 - q) * p - 1) (p - 1) : ℝ) * (k : ℝ) ^ ((d - 1) * (p - 1))) := by
              -- Split Icc (j+2) (idx+1) = insert (idx+1) (Icc (j+2) idx)
              have hch_lj_ne : (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.choose_pos (by
                  dsimp only [k]; have : (j.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega)).ne'
              have hch_li_ne : (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.choose_pos (by
                  dsimp only [k, idx]; have : (q + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega)).ne'
              have ha1 : aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) =
                  ((∏ h ∈ Finset.Icc (j.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                   (∏ h ∈ Finset.Icc (j.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) * (r : ℝ) ^ (m - j.1) := by
                unfold aTilde; dsimp only [k] at hch_lj_ne ⊢; field_simp [hch_lj_ne]
              have ha2 : aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ) =
                  ((∏ h ∈ Finset.Icc (idx.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                   (∏ h ∈ Finset.Icc (idx.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) * (r : ℝ) ^ (m - idx.1) := by
                unfold aTilde; dsimp only [k] at hch_li_ne ⊢; field_simp [hch_li_ne]
              rw [ha1, ha2]
              have hsp1 : Finset.Icc (j.1 + 2) m = Finset.Icc (j.1 + 2) (idx.1 + 1) ∪ Finset.Icc (idx.1 + 2) m := by
                ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
              have hd1' : Disjoint (Finset.Icc (j.1 + 2) (idx.1 + 1)) (Finset.Icc (idx.1 + 2) m) := by
                rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
              have hsp2 : Finset.Icc (j.1 + 1) m = Finset.Icc (j.1 + 1) idx.1 ∪ Finset.Icc (idx.1 + 1) m := by
                ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
              have hd2' : Disjoint (Finset.Icc (j.1 + 1) idx.1) (Finset.Icc (idx.1 + 1) m) := by
                rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
              rw [hsp1, Finset.prod_union hd1', hsp2, Finset.prod_union hd2']
              have hpow_r : (r : ℝ) ^ (m - j.1) = (r : ℝ) ^ (m - idx.1) * (r : ℝ) ^ d := by
                rw [← pow_add]; congr 1; omega
              rw [hpow_r]
              have hpeel : ∏ h ∈ Finset.Icc (j.1 + 2) (idx.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) =
                  (Nat.choose ((m + 1 - q) * p - 1) (p - 1) : ℝ) *
                    ∏ h ∈ Finset.Icc (j.1 + 2) idx.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) := by
                have hsp : Finset.Icc (j.1 + 2) (idx.1 + 1) = insert (idx.1 + 1) (Finset.Icc (j.1 + 2) idx.1) := by
                  ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : idx.1 + 1 ∉ Finset.Icc (j.1 + 2) idx.1 := by simp
                rw [hsp, Finset.prod_insert hnot]
                have hsub_q : m + 2 - (idx.1 + 1) = m + 1 - q := by dsimp [idx]; omega
                rw [hsub_q]
              have hnum_le : ∏ h ∈ Finset.Icc (j.1 + 2) idx.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) ≤
                  (k : ℝ) ^ ((d - 1) * (p - 1)) := by
                have hcard : (Finset.Icc (j.1 + 2) idx.1).card = d - 1 := by rw [Nat.card_Icc]; omega
                calc ∏ h ∈ Finset.Icc (j.1 + 2) idx.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)
                    ≤ ∏ _h ∈ Finset.Icc (j.1 + 2) idx.1, (k : ℝ) ^ (p - 1) := by
                      refine prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _) fun h hh => ?_
                      have hca := choose_le_pow_self ((m + 2 - h) * p - 1) (p - 1)
                      have hcb : (m + 2 - h) * p - 1 ≤ k := by
                        dsimp only [k]; have := Finset.mem_Icc.mp hh
                        have : m + 2 - h ≤ m + 1 := by omega
                        have : (m + 2 - h) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p this
                        omega
                      exact_mod_cast hca.trans (Nat.pow_le_pow_left hcb (p - 1))
                  _ = ((k : ℝ) ^ (p - 1)) ^ (d - 1) := by rw [Finset.prod_const, hcard]
                  _ = (k : ℝ) ^ ((d - 1) * (p - 1)) := by rw [← pow_mul, mul_comm]
              have hden_ge1 : (1 : ℝ) ≤ ∏ h ∈ Finset.Icc (j.1 + 1) idx.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) :=
                one_le_prod_nn _ _ fun h hh => Nat.one_le_cast.mpr (by
                  have := Finset.mem_Icc.mp hh
                  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
              have hfrac_le : (∏ h ∈ Finset.Icc (j.1 + 2) (idx.1 + 1), (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                  (∏ h ∈ Finset.Icc (j.1 + 1) idx.1, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) ≤
                  (Nat.choose ((m + 1 - q) * p - 1) (p - 1) : ℝ) * (k : ℝ) ^ ((d - 1) * (p - 1)) := by
                rw [hpeel, div_le_iff₀ (by linarith)]
                calc (Nat.choose ((m + 1 - q) * p - 1) (p - 1) : ℝ) *
                      ∏ h ∈ Finset.Icc (j.1 + 2) idx.1, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)
                    ≤ (Nat.choose ((m + 1 - q) * p - 1) (p - 1) : ℝ) * (k : ℝ) ^ ((d - 1) * (p - 1)) :=
                      mul_le_mul_of_nonneg_left hnum_le (Nat.cast_nonneg _)
                  _ = _ * 1 := (mul_one _).symm
                  _ ≤ _ := mul_le_mul_of_nonneg_left hden_ge1 (by positivity)
              have hbase_nn : 0 ≤ ((∏ h ∈ Finset.Icc (idx.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                  (∏ h ∈ Finset.Icc (idx.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) * (r : ℝ) ^ (m - idx.1) := by
                rw [← ha2]; exact div_nonneg (aTilde_pos r p m hp hm (by omega) idx).le (Nat.cast_nonneg _)
              have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac_le (pow_nonneg hr_pos.le d)) hbase_nn
              convert hmul using 1 <;> ring
            -- Now combine h1, haT_tight, hch_tau, and hlead_lo!
            set e := (d - 1) * (p - 1) + τ
            have he1 : 1 ≤ e := by omega
            have hu0_sub : u₀ = d + e := by
              dsimp only [u₀, e]
              have : (d - 1) * (p - 1) + (d - 1) = (d - 1) * p := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
              omega
            have hexp_k : τ + (d - 1) * (p - 1) + 2 * u₀ ≤ 2 + 5 * e := by
              dsimp only [u₀, e]
              have h1 : (d - 1) * p ≤ 2 * ((d - 1) * (p - 1)) := by
                have : p ≤ 2 * (p - 1) := by omega
                calc (d - 1) * p ≤ (d - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left (d - 1) this
                  _ = 2 * ((d - 1) * (p - 1)) := by ring
              omega
            have hpow_bound : (k : ℝ) ^ (τ + (d - 1) * (p - 1) + 2 * u₀) / (r : ℝ) ^ e ≤
                (k : ℝ) ^ 7 / (r : ℝ) := by
              have h1 : (k : ℝ) ^ (τ + (d - 1) * (p - 1) + 2 * u₀) ≤ (k : ℝ) ^ 2 * ((k : ℝ) ^ 5) ^ e := by
                rw [← pow_mul, ← pow_add]
                exact pow_le_pow_right₀ (by linarith) hexp_k
              have hk5r_le1 : (k : ℝ) ^ 5 / (r : ℝ) ≤ 1 := by
                rw [div_le_one hr_pos]
                have : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
                nlinarith
              have hdrop : ((k : ℝ) ^ 5 / (r : ℝ)) ^ e ≤ (k : ℝ) ^ 5 / (r : ℝ) := by
                simpa using pow_le_pow_of_le_one (by positivity) hk5r_le1 he1
              calc (k : ℝ) ^ (τ + (d - 1) * (p - 1) + 2 * u₀) / (r : ℝ) ^ e
                  ≤ (k : ℝ) ^ 2 * ((k : ℝ) ^ 5) ^ e / (r : ℝ) ^ e := div_le_div_of_nonneg_right h1 (by positivity)
                _ = (k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ)) ^ e := by rw [div_pow]; ring
                _ ≤ (k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ)) := mul_le_mul_of_nonneg_left hdrop (by positivity)
                _ = (k : ℝ) ^ 7 / (r : ℝ) := by ring
            have hr_eq : (r : ℝ) ^ d / (r : ℝ) ^ u₀ = 1 / (r : ℝ) ^ e := by
              rw [hu0_sub, pow_add]; field_simp [(pow_pos hr_pos d).ne', (pow_pos hr_pos e).ne']
            calc |a j * normEberlein r k t ((m - j.1) * p)|
                ≤ 6 * (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) *
                    ((k : ℝ) ^ (2 * u₀) / (r : ℝ) ^ u₀) := h1
              _ ≤ 6 * ((aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
                    ((r : ℝ) ^ d * (Nat.choose ((m + 1 - q) * p - 1) (p - 1) : ℝ) * (k : ℝ) ^ ((d - 1) * (p - 1)))) *
                    ((k : ℝ) ^ (2 * u₀) / (r : ℝ) ^ u₀) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haT_tight (by norm_num)) (by positivity)
              _ ≤ 6 * ((aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
                    ((r : ℝ) ^ d * ((k : ℝ) ^ τ * (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ)) *
                      (k : ℝ) ^ ((d - 1) * (p - 1)))) *
                    ((k : ℝ) ^ (2 * u₀) / (r : ℝ) ^ u₀) := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
                  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (aTilde_pos r p m hp hm (by omega) idx).le (Nat.cast_nonneg _))
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch_tau (by positivity)) (by positivity)
              _ = 24 * ((k : ℝ) ^ (τ + (d - 1) * (p - 1) + 2 * u₀) / (r : ℝ) ^ e) *
                    ((1 / 4) * (aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
                      (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ)) := by
                  rw [pow_add, pow_add]
                  have : (r : ℝ) ^ d / (r : ℝ) ^ u₀ = 1 / (r : ℝ) ^ e := hr_eq
                  calc _ = 24 * ((k : ℝ) ^ τ * (k : ℝ) ^ ((d - 1) * (p - 1)) * (k : ℝ) ^ (2 * u₀) * ((r : ℝ) ^ d / (r : ℝ) ^ u₀)) *
                        ((1 / 4) * (aTilde r p m idx / (Nat.choose k ((idx.1 + 1) * p - 1) : ℝ)) *
                          (Nat.choose ((m + 1 - q) * p - 1 - τ) (p - 1 - τ) : ℝ)) := by ring
                    _ = _ := by rw [this]; ring
              _ ≤ 24 * ((k : ℝ) ^ 7 / (r : ℝ)) * (a idx * normEberlein r k t ((m - idx.1) * p)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow_bound (by norm_num)) hlead_lo
                    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (aTilde_pos r p m hp hm (by omega) idx).le (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
                    (by positivity)
              _ = (24 * (k : ℝ) ^ 7 / (r : ℝ)) * (a idx * normEberlein r k t ((m - idx.1) * p)) := by ring
          -- Sum over all j: split into j < idx and j ≥ idx
          have hsplit : ∑ j : Fin m, a j * normEberlein r k t ((m - j.1) * p) =
              (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < idx.1), a j * normEberlein r k t ((m - j.1) * p)) +
              (∑ j ∈ Finset.univ.filter (fun j : Fin m => idx.1 ≤ j.1), a j * normEberlein r k t ((m - j.1) * p)) := by
            rw [← Finset.sum_union]
            · congr 1; ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
              exact lt_or_ge j.1 idx.1
            · rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
          rw [hsplit]
          have hge_sum : a idx * normEberlein r k t ((m - idx.1) * p) ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => idx.1 ≤ j.1), a j * normEberlein r k t ((m - j.1) * p) :=
            Finset.single_le_sum (fun j hj => hge_nn j (Finset.mem_filter.mp hj).2) (by simp)
          have hlt_abs : |∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < idx.1),
                a j * normEberlein r k t ((m - j.1) * p)| ≤
              a idx * normEberlein r k t ((m - idx.1) * p) := by
            calc |∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < idx.1), a j * normEberlein r k t ((m - j.1) * p)|
                ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < idx.1), |a j * normEberlein r k t ((m - j.1) * p)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin m => j.1 < idx.1),
                    (24 * (k : ℝ) ^ 7 / (r : ℝ)) * (a idx * normEberlein r k t ((m - idx.1) * p)) :=
                  Finset.sum_le_sum fun j hj => hsup_j j (Finset.mem_filter.mp hj).2
              _ = (((Finset.univ.filter (fun j : Fin m => j.1 < idx.1)).card : ℕ) : ℝ) *
                    ((24 * (k : ℝ) ^ 7 / (r : ℝ)) * (a idx * normEberlein r k t ((m - idx.1) * p))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (k : ℝ) * ((24 * (k : ℝ) ^ 7 / (r : ℝ)) * (a idx * normEberlein r k t ((m - idx.1) * p))) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have h1 : (Finset.univ.filter (fun j : Fin m => j.1 < idx.1)).card ≤ m := by
                    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
                  have h2 : m ≤ k := by
                    dsimp only [k]; have : (m + 1) * 2 ≤ (m + 1) * p := Nat.mul_le_mul_left (m + 1) hp; omega
                  exact_mod_cast h1.trans h2
              _ = (24 * (k : ℝ) ^ 8 / (r : ℝ)) * (a idx * normEberlein r k t ((m - idx.1) * p)) := by ring
              _ ≤ 1 * (a idx * normEberlein r k t ((m - idx.1) * p)) := by
                  refine mul_le_mul_of_nonneg_right ?_ hlead_pos.le
                  rw [div_le_one hr_pos]
                  have : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
                  nlinarith
              _ = a idx * normEberlein r k t ((m - idx.1) * p) := one_mul _
          linarith [(abs_le.mp hlt_abs).1]
        · -- Case t = m * p + τ (q = m, 1 ≤ τ ≤ p - 1): all j are superdiagonal!
          have hqm_eq : q = m := by
            have : q * p ≤ k := by omega
            dsimp only [k] at this
            by_contra hne
            have hgt : m + 1 ≤ q := by omega
            have : (m + 1) * p ≤ q * p := Nat.mul_le_mul_right p hgt
            omega
          have hterm_j : ∀ j : Fin m, |a j * normEberlein r k t ((m - j.1) * p)| ≤ 6 * (k : ℝ) ^ 7 / (r : ℝ) := by
            intro j
            set d := m - j.1
            have hd1 : 1 ≤ d := by omega
            have hts : k + 2 ≤ t + (m - j.1) * p := by
              dsimp only [k]
              rw [ht_eq, hqm_eq]
              have h1 : m * p + (m - j.1) * p = (m + 1) * p + (m - j.1 - 1) * p := by
                have : m + (m - j.1) = (m + 1) + (m - j.1 - 1) := by omega
                rw [← Nat.add_mul, this, Nat.add_mul]
              omega
            have hu0 : t + (m - j.1) * p - k = (d - 1) * p + τ + 1 := by
              dsimp only [k, d]
              rw [ht_eq, hqm_eq]
              have h1 : m * p + (m - j.1) * p = (m + 1) * p + (m - j.1 - 1) * p := by
                have : m + (m - j.1) = (m + 1) + (m - j.1 - 1) := by omega
                rw [← Nat.add_mul, this, Nat.add_mul]
              have h2 : 1 ≤ (m + 1) * p := Nat.mul_pos (by omega) (by omega)
              omega
            have hsj_le : (m - j.1) * p ≤ k := by
              dsimp only [k]
              have : (m - j.1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
              have : m * p + 1 ≤ (m + 1) * p := by rw [Nat.add_mul, one_mul]; omega
              omega
            have heb := eberlein_superdiagonal r k t ((m - j.1) * p) hk3 hr_eb (by omega) ht
              (Nat.mul_pos (by omega) (by omega)) hsj_le hts
            have hch_symm : Nat.choose k ((m - j.1) * p) = Nat.choose k ((j.1 + 1) * p - 1) := by
              have : k - (m - j.1) * p = (j.1 + 1) * p - 1 := by
                dsimp only [k]
                have h1 : (j.1 + 1) + (m - j.1) = m + 1 := by omega
                have h2 : (j.1 + 1) * p + (m - j.1) * p = (m + 1) * p := by rw [← Nat.add_mul, h1]
                have h3 : 1 ≤ (m + 1) * p := Nat.mul_pos (by omega) (by omega)
                omega
              rw [← this, Nat.choose_symm hsj_le]
            rw [hu0, hch_symm] at heb
            set u₀ := (d - 1) * p + τ + 1
            -- Bound aTilde j / choose k ℓ_j ≤ r^d * k^((d-1)*(p-1))
            have haT_bound : aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) ≤
                (r : ℝ) ^ d * (k : ℝ) ^ ((d - 1) * (p - 1)) := by
              have hch_lj_ne : (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.choose_pos (by
                  dsimp only [k]; have : (j.1 + 1) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega); omega)).ne'
              have h1 : aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ) =
                  ((∏ h ∈ Finset.Icc (j.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                   (∏ h ∈ Finset.Icc (j.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ))) * (r : ℝ) ^ d := by
                unfold aTilde; dsimp only [k, d] at hch_lj_ne ⊢; field_simp [hch_lj_ne]
              rw [h1]
              have hnum_le : ∏ h ∈ Finset.Icc (j.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ) ≤
                  (k : ℝ) ^ ((d - 1) * (p - 1)) := by
                have hcard : (Finset.Icc (j.1 + 2) m).card = d - 1 := by rw [Nat.card_Icc]; omega
                calc ∏ h ∈ Finset.Icc (j.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)
                    ≤ ∏ _h ∈ Finset.Icc (j.1 + 2) m, (k : ℝ) ^ (p - 1) := by
                      refine prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _) fun h hh => ?_
                      have ha' := choose_le_pow_self ((m + 2 - h) * p - 1) (p - 1)
                      have hb' : (m + 2 - h) * p - 1 ≤ k := by
                        dsimp only [k]; have := Finset.mem_Icc.mp hh
                        have : m + 2 - h ≤ m + 1 := by omega
                        have : (m + 2 - h) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p this
                        omega
                      exact_mod_cast ha'.trans (Nat.pow_le_pow_left hb' (p - 1))
                  _ = ((k : ℝ) ^ (p - 1)) ^ (d - 1) := by rw [Finset.prod_const, hcard]
                  _ = (k : ℝ) ^ ((d - 1) * (p - 1)) := by rw [← pow_mul, mul_comm]
              have hden_ge1 : (1 : ℝ) ≤ ∏ h ∈ Finset.Icc (j.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ) :=
                one_le_prod_nn _ _ fun h hh => Nat.one_le_cast.mpr (by
                  have := Finset.mem_Icc.mp hh
                  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
              have hfrac_le : (∏ h ∈ Finset.Icc (j.1 + 2) m, (Nat.choose ((m + 2 - h) * p - 1) (p - 1) : ℝ)) /
                  (∏ h ∈ Finset.Icc (j.1 + 1) m, ((h * (m + 1 - h) * p ^ 2 : ℕ) : ℝ)) ≤
                  (k : ℝ) ^ ((d - 1) * (p - 1)) := by
                rw [div_le_iff₀ (by linarith)]
                calc _ ≤ (k : ℝ) ^ ((d - 1) * (p - 1)) := hnum_le
                  _ = _ * 1 := (mul_one _).symm
                  _ ≤ _ := mul_le_mul_of_nonneg_left hden_ge1 (by positivity)
              calc _ ≤ (k : ℝ) ^ ((d - 1) * (p - 1)) * (r : ℝ) ^ d :=
                    mul_le_mul_of_nonneg_right hfrac_le (by positivity)
                _ = (r : ℝ) ^ d * (k : ℝ) ^ ((d - 1) * (p - 1)) := mul_comm _ _
            set e := (d - 1) * (p - 1) + τ
            have he1 : 1 ≤ e := by omega
            have hu0_sub : u₀ = d + e := by
              dsimp only [u₀, e]
              have : (d - 1) * (p - 1) + (d - 1) = (d - 1) * p := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
              omega
            have hexp_k : (d - 1) * (p - 1) + 2 * u₀ ≤ 2 + 5 * e := by
              dsimp only [u₀, e]
              have h1 : (d - 1) * p ≤ 2 * ((d - 1) * (p - 1)) := by
                have : p ≤ 2 * (p - 1) := by omega
                calc (d - 1) * p ≤ (d - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left (d - 1) this
                  _ = 2 * ((d - 1) * (p - 1)) := by ring
              omega
            have hpow_bound : (k : ℝ) ^ ((d - 1) * (p - 1) + 2 * u₀) / (r : ℝ) ^ e ≤
                (k : ℝ) ^ 7 / (r : ℝ) := by
              have h1 : (k : ℝ) ^ ((d - 1) * (p - 1) + 2 * u₀) ≤ (k : ℝ) ^ 2 * ((k : ℝ) ^ 5) ^ e := by
                rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by linarith) hexp_k
              have hk5r_le1 : (k : ℝ) ^ 5 / (r : ℝ) ≤ 1 := by
                rw [div_le_one hr_pos]
                have : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
                nlinarith
              have hdrop : ((k : ℝ) ^ 5 / (r : ℝ)) ^ e ≤ (k : ℝ) ^ 5 / (r : ℝ) := by
                simpa using pow_le_pow_of_le_one (by positivity) hk5r_le1 he1
              calc _ ≤ (k : ℝ) ^ 2 * ((k : ℝ) ^ 5) ^ e / (r : ℝ) ^ e := div_le_div_of_nonneg_right h1 (by positivity)
                _ = (k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ)) ^ e := by rw [div_pow]; ring
                _ ≤ (k : ℝ) ^ 2 * ((k : ℝ) ^ 5 / (r : ℝ)) := mul_le_mul_of_nonneg_left hdrop (by positivity)
                _ = (k : ℝ) ^ 7 / (r : ℝ) := by ring
            have ha_nn : 0 ≤ a j := le_trans (mul_nonneg (by norm_num) (aTilde_pos r p m hp hm (by omega) j).le) (ha_3 j).1
            rw [abs_mul, abs_of_nonneg ha_nn]
            calc a j * |normEberlein r k t ((m - j.1) * p)|
                ≤ (3 * aTilde r p m j) * (2 * (k : ℝ) ^ (2 * u₀) / ((Nat.choose k ((j.1 + 1) * p - 1) : ℝ) * (r : ℝ) ^ u₀)) :=
                  mul_le_mul (ha_3 j).2 heb (abs_nonneg _) (mul_nonneg (by norm_num) (aTilde_pos r p m hp hm (by omega) j).le)
              _ = 6 * (aTilde r p m j / (Nat.choose k ((j.1 + 1) * p - 1) : ℝ)) * ((k : ℝ) ^ (2 * u₀) / (r : ℝ) ^ u₀) := by ring
              _ ≤ 6 * ((r : ℝ) ^ d * (k : ℝ) ^ ((d - 1) * (p - 1))) * ((k : ℝ) ^ (2 * u₀) / (r : ℝ) ^ u₀) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haT_bound (by norm_num)) (by positivity)
              _ = 6 * ((k : ℝ) ^ ((d - 1) * (p - 1) + 2 * u₀) / (r : ℝ) ^ e) := by
                  rw [hu0_sub, pow_add (r : ℝ) d e, pow_add (k : ℝ) ((d - 1) * (p - 1)) (2 * (d + e))]
                  field_simp [(pow_pos hr_pos d).ne', (pow_pos hr_pos e).ne']
              _ ≤ 6 * ((k : ℝ) ^ 7 / (r : ℝ)) := mul_le_mul_of_nonneg_left hpow_bound (by norm_num)
              _ = 6 * (k : ℝ) ^ 7 / (r : ℝ) := by ring
          have hsum_abs : |∑ j : Fin m, a j * normEberlein r k t ((m - j.1) * p)| ≤ 1 := by
            calc |∑ j : Fin m, a j * normEberlein r k t ((m - j.1) * p)|
                ≤ ∑ j : Fin m, |a j * normEberlein r k t ((m - j.1) * p)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin m, 6 * (k : ℝ) ^ 7 / (r : ℝ) := Finset.sum_le_sum fun j _ => hterm_j j
              _ = (m : ℝ) * (6 * (k : ℝ) ^ 7 / (r : ℝ)) := by simp
              _ ≤ (k : ℝ) * (6 * (k : ℝ) ^ 7 / (r : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (by
                    dsimp only [k]; have : (m + 1) * 2 ≤ (m + 1) * p := Nat.mul_le_mul_left (m + 1) hp; omega : m ≤ k)) (by positivity)
              _ = 6 * (k : ℝ) ^ 8 / (r : ℝ) := by ring
              _ ≤ 1 := by
                  rw [div_le_one hr_pos]
                  have : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
                  nlinarith
          linarith [(abs_le.mp hsum_abs).1]
  -- Primal lower bound from JohnsonSchemeSDP: 1 + ∑ a ≤ ϑ(Gᶜ)
  have htheta_ge : 1 + ∑ j : Fin m, a j ≤ lovaszTheta (modIntGraph r k p)ᶜ :=
    hJSDP.johnson_primal r p m a hp hm (by
      have : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_trans (by linarith) (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ 9))
      have : 2 * (k : ℝ) ≤ (r : ℝ) := by nlinarith
      exact_mod_cast this) hg_nonneg
  have htheta_exact : lovaszTheta (modIntGraph r k p)ᶜ = 1 + ∑ i : Fin m, y i :=
    le_antisymm htheta_le (hsum_a_eq_y ▸ htheta_ge)
  -- Step 5: Two-sided squeeze (1 - 32 k^9 / r) c(k,p) r^m ≤ 1 + ∑ y ≤ (1 + 32 k^9 / r) c(k,p) r^m
  let jlast : Fin m := ⟨m - 1, by omega⟩
  have hylast_eq : yTilde r p m jlast = ckp m p * (r : ℝ) ^ m := yTilde_last r p m hm
  have hylast_pos : 0 < yTilde r p m jlast := yTilde_pos r p m hp hm (by omega) jlast
  have hη_nn : 0 ≤ η_dual := Finset.sum_nonneg fun j _ => div_nonneg
    (Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (hy₀_pos i).le
      · exact le_rfl)
    (mul_nonneg (abs_nonneg _) (hy₀_pos j).le)
  have hη8 : η_dual ≤ 1 / 8 := by
    have : 8 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hr_pos]; linarith
    exact hη_dual_le.trans this
  -- Lower bound: 1 + ∑ y ≥ y jlast ≥ ((1 - 2 η_dual)/(1 - η_dual)) * (1 - ε₀)^m * yTilde jlast
  have hsq_lo : (1 - 17 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m p * (r : ℝ) ^ m ≤ 1 + ∑ i : Fin m, y i := by
    have hsingle : y jlast ≤ 1 + ∑ i : Fin m, y i := by
      have h1 : y jlast ≤ ∑ i : Fin m, y i :=
        Finset.single_le_sum (fun i _ => (hy_pos i).le) (Finset.mem_univ jlast)
      linarith
    have h1 := (hy_bounds jlast).1
    have h2 := (hy₀_bounds jlast).1
    have hm_eq : jlast.1 + 1 = m := by dsimp [jlast]; omega
    rw [hm_eq] at h2
    have h2η : 2 * η_dual ≤ 16 * (k : ℝ) ^ 9 / (r : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hη_dual_le (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hmul, show 2 * (8 * (k : ℝ) ^ 9 / (r : ℝ)) = 16 * (k : ℝ) ^ 9 / (r : ℝ) by ring]
    have hfac1 : 1 - 16 * (k : ℝ) ^ 9 / (r : ℝ) ≤ (1 - 2 * η_dual) / (1 - η_dual) := by
      rw [le_div_iff₀ (by linarith only [hη8])]
      nlinarith only [h2η, hη_nn, hη8]
    have hfac2 : 1 - 12 * (k : ℝ) ^ 4 / (r : ℝ) ≤ (1 - ε₀) ^ m := by
      have h := one_sub_pow_ge ε₀ m (by dsimp only [ε₀]; linarith) (by dsimp only [ε₀]; linarith)
      have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by
        dsimp only [k]; have : (m + 1) * 2 ≤ (m + 1) * p := Nat.mul_le_mul_left (m + 1) hp; omega : m ≤ k)
      have hmε : (m : ℝ) * ε₀ ≤ 12 * (k : ℝ) ^ 4 / (r : ℝ) := by
        dsimp only [ε₀, δ]
        have : (m : ℝ) * (3 * (4 * (k : ℝ) ^ 3 / (r : ℝ))) = 12 * (m : ℝ) * (k : ℝ) ^ 3 / (r : ℝ) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hk_pos.le 3]) hr_pos.le
      linarith
    have hprod_fac : 1 - 17 * (k : ℝ) ^ 9 / (r : ℝ) ≤
        ((1 - 2 * η_dual) / (1 - η_dual)) * (1 - ε₀) ^ m := by
      have h12_le : 12 * (k : ℝ) ^ 4 / (r : ℝ) ≤ (k : ℝ) ^ 9 / (r : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hr_pos.le
        have hpow : (3 : ℝ) ^ 5 ≤ (k : ℝ) ^ 5 :=
          pow_le_pow_left₀ (by norm_num) hk_ge3R 5
        have h12 : (12 : ℝ) ≤ (k : ℝ) ^ 5 := (by norm_num : (12 : ℝ) ≤ 3 ^ 5).trans hpow
        calc 12 * (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 * (k : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right h12 (by positivity)
          _ = (k : ℝ) ^ 9 := by ring
      have h16_nn : 0 ≤ 16 * (k : ℝ) ^ 9 / (r : ℝ) := by positivity
      have h12_nn : 0 ≤ 12 * (k : ℝ) ^ 4 / (r : ℝ) := by positivity
      have h12_le1 : 12 * (k : ℝ) ^ 4 / (r : ℝ) ≤ 1 := by
        have hk9_le : (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 := by
          rw [div_le_one hr_pos]
          linarith
        exact h12_le.trans hk9_le
      have h16_le1 : 16 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; linarith
      calc 1 - 17 * (k : ℝ) ^ 9 / (r : ℝ)
          ≤ (1 - 16 * (k : ℝ) ^ 9 / (r : ℝ)) * (1 - 12 * (k : ℝ) ^ 4 / (r : ℝ)) := by
            have h17 : 17 * (k : ℝ) ^ 9 / (r : ℝ) =
                16 * (k : ℝ) ^ 9 / (r : ℝ) + (k : ℝ) ^ 9 / (r : ℝ) := by ring
            nlinarith only [h12_le, mul_nonneg h16_nn h12_nn, h17]
        _ ≤ ((1 - 2 * η_dual) / (1 - η_dual)) * (1 - ε₀) ^ m :=
            mul_le_mul hfac1 hfac2 (by linarith) (div_nonneg (by linarith) (by linarith))
    calc (1 - 17 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m p * (r : ℝ) ^ m
        = (1 - 17 * (k : ℝ) ^ 9 / (r : ℝ)) * yTilde r p m jlast := by rw [hylast_eq]; ring
      _ ≤ ((1 - 2 * η_dual) / (1 - η_dual)) * (1 - ε₀) ^ m * yTilde r p m jlast :=
          mul_le_mul_of_nonneg_right hprod_fac hylast_pos.le
      _ ≤ ((1 - 2 * η_dual) / (1 - η_dual)) * y₀ jlast := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) (by linarith))
      _ ≤ y jlast := h1
      _ ≤ 1 + ∑ i : Fin m, y i := hsingle
  -- Upper bound: 1 + ∑ y ≤ (1 + 32 k^9 / r) * c(k,p) * r^m
  have hsq_hi : 1 + ∑ i : Fin m, y i ≤ (1 + 32 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m p * (r : ℝ) ^ m := by
    -- Show yTilde j ≤ (k^2 / r)^(m - 1 - j.1) * yTilde jlast for all j
    have hyT_decay : ∀ j : Fin m, yTilde r p m j ≤ ((k : ℝ) ^ 2 / (r : ℝ)) ^ (m - 1 - j.1) * yTilde r p m jlast := by
      intro j
      induction hd : m - 1 - j.1 generalizing j with
      | zero =>
        have : j = jlast := Fin.ext (by dsimp [jlast]; omega)
        subst this; simp
      | succ d ih =>
        let jnext : Fin m := ⟨j.1 + 1, by omega⟩
        have hstep := yTilde_step r p m jnext (by dsimp [jnext]; omega)
        have hj_eq : (⟨jnext.1 - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp [jnext])
        rw [hj_eq] at hstep
        have hch_ge1 : (1 : ℝ) ≤ (Nat.choose ((m + 1 - jnext.1) * p - 1) (p - 1) : ℝ) :=
          Nat.one_le_cast.mpr (Nat.choose_pos (by
            dsimp [jnext]; have : p ≤ (m + 1 - (j.1 + 1)) * p := Nat.le_mul_of_pos_left p (by omega); omega))
        have hquad_le := hquad_le_k2 (jnext.1 + 1) (by omega) (by dsimp [jnext]; omega)
        have hquad_pos : (0 : ℝ) < (((jnext.1 + 1) * (m - jnext.1) * p ^ 2 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by dsimp [jnext]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
        have h1 : yTilde r p m j ≤ ((k : ℝ) ^ 2 / (r : ℝ)) * yTilde r p m jnext := by
          rw [hstep]
          have hfac : ((k : ℝ) ^ 2 / (r : ℝ)) *
              ((Nat.choose ((m + 1 - jnext.1) * p - 1) (p - 1) : ℝ) * (r : ℝ) /
                (((jnext.1 + 1) * (m - jnext.1) * p ^ 2 : ℕ) : ℝ)) ≥ 1 := by
            have hq : (((jnext.1 + 1) * (m - jnext.1) * p ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
              have : m + 1 - (jnext.1 + 1) = m - jnext.1 := by omega
              simpa [this] using hquad_le
            rw [ge_iff_le, div_mul_div_comm, one_le_div (mul_pos hr_pos hquad_pos)]
            calc (r : ℝ) * (((jnext.1 + 1) * (m - jnext.1) * p ^ 2 : ℕ) : ℝ)
                ≤ (r : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq hr_pos.le
              _ = (k : ℝ) ^ 2 * (1 * (r : ℝ)) := by ring
              _ ≤ (k : ℝ) ^ 2 * ((Nat.choose ((m + 1 - jnext.1) * p - 1) (p - 1) : ℝ) * (r : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch_ge1 hr_pos.le) (by positivity)
          have hnn := (yTilde_pos r p m hp hm (by omega) j).le
          calc yTilde r p m j = 1 * yTilde r p m j := (one_mul _).symm
            _ ≤ (((k : ℝ) ^ 2 / (r : ℝ)) *
                  ((Nat.choose ((m + 1 - jnext.1) * p - 1) (p - 1) : ℝ) * (r : ℝ) /
                    (((jnext.1 + 1) * (m - jnext.1) * p ^ 2 : ℕ) : ℝ))) * yTilde r p m j :=
                mul_le_mul_of_nonneg_right hfac hnn
            _ = _ := by ring
        have hih := ih jnext (by dsimp [jnext]; omega)
        calc yTilde r p m j ≤ ((k : ℝ) ^ 2 / (r : ℝ)) * yTilde r p m jnext := h1
          _ ≤ ((k : ℝ) ^ 2 / (r : ℝ)) * (((k : ℝ) ^ 2 / (r : ℝ)) ^ d * yTilde r p m jlast) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
          _ = ((k : ℝ) ^ 2 / (r : ℝ)) ^ (d + 1) * yTilde r p m jlast := by rw [pow_succ']; ring
    -- Bound 1 ≤ (k^2 / r) * yTilde jlast
    have h1_le_ylast : (1 : ℝ) ≤ ((k : ℝ) ^ 2 / (r : ℝ)) * yTilde r p m jlast := by
      -- yTilde jlast = ckp m p * r^m ≥ (r / k^2)^m ≥ r / k^2
      rw [hylast_eq]; unfold ckp
      have hnum_ge1 : (1 : ℝ) ≤ ∏ t ∈ Finset.Icc 2 (m + 1), (Nat.choose (t * p - 1) (p - 1) : ℝ) :=
        one_le_prod_nn _ _ fun t ht => Nat.one_le_cast.mpr (Nat.choose_pos (by
          have := Finset.mem_Icc.mp ht
          have : p ≤ t * p := Nat.le_mul_of_pos_left p (by omega); omega))
      have hden_le : ∏ j ∈ Finset.Icc 1 m, ((j * (m + 1 - j) * p ^ 2 : ℕ) : ℝ) ≤ ((k : ℝ) ^ 2) ^ m := by
        have hcard : (Finset.Icc 1 m).card = m := by rw [Nat.card_Icc]; omega
        calc ∏ j ∈ Finset.Icc 1 m, ((j * (m + 1 - j) * p ^ 2 : ℕ) : ℝ)
            ≤ ∏ _j ∈ Finset.Icc 1 m, (k : ℝ) ^ 2 :=
              prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _)
                (fun j hj => hquad_le_k2 j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
          _ = ((k : ℝ) ^ 2) ^ m := by rw [Finset.prod_const, hcard]
      have hden_pos : 0 < ∏ j ∈ Finset.Icc 1 m, ((j * (m + 1 - j) * p ^ 2 : ℕ) : ℝ) :=
        Finset.prod_pos fun j hj => Nat.cast_pos.mpr (by
          have := Finset.mem_Icc.mp hj
          exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity))
      have hge1 : ((r : ℝ) / (k : ℝ) ^ 2) ^ m ≤
          (∏ t ∈ Finset.Icc 2 (m + 1), (Nat.choose (t * p - 1) (p - 1) : ℝ)) /
          (∏ j ∈ Finset.Icc 1 m, ((j * (m + 1 - j) * p ^ 2 : ℕ) : ℝ)) * (r : ℝ) ^ m := by
        rw [div_pow, div_mul_eq_mul_div]
        calc (r : ℝ) ^ m / ((k : ℝ) ^ 2) ^ m = (1 * (r : ℝ) ^ m) / ((k : ℝ) ^ 2) ^ m := by ring
          _ ≤ ((∏ t ∈ Finset.Icc 2 (m + 1), (Nat.choose (t * p - 1) (p - 1) : ℝ)) * (r : ℝ) ^ m) /
              (∏ j ∈ Finset.Icc 1 m, ((j * (m + 1 - j) * p ^ 2 : ℕ) : ℝ)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum_ge1 (by positivity)) hden_pos hden_le
      have hbase : 1 ≤ (r : ℝ) / (k : ℝ) ^ 2 := by
        rw [one_le_div (by positivity)]
        have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
        nlinarith
      have hpow_ge : (r : ℝ) / (k : ℝ) ^ 2 ≤ ((r : ℝ) / (k : ℝ) ^ 2) ^ m := by
        simpa using pow_le_pow_right₀ hbase hm
      have hmul := mul_le_mul_of_nonneg_left (hpow_ge.trans hge1) (by positivity : 0 ≤ (k : ℝ) ^ 2 / (r : ℝ))
      have hcancel : ((k : ℝ) ^ 2 / (r : ℝ)) * ((r : ℝ) / (k : ℝ) ^ 2) = 1 := by
        field_simp [hr_pos.ne', hk_pos.ne']
      linarith
    -- Sum y j over all j ∈ Fin m:
    have hsum_y : ∑ j : Fin m, y j ≤
        (1 / (1 - η_dual)) * (1 + ε₀) ^ m * (1 + 2 * (k : ℝ) ^ 2 / (r : ℝ)) * yTilde r p m jlast := by
      have hterm : ∀ j : Fin m, y j ≤
          (1 / (1 - η_dual)) * (1 + ε₀) ^ m * ((k : ℝ) ^ 2 / (r : ℝ)) ^ (m - 1 - j.1) * yTilde r p m jlast := by
        intro j
        have h1 := (hy_bounds j).2
        have h2 := (hy₀_bounds j).2
        have hpow : (1 + ε₀) ^ (j.1 + 1) ≤ (1 + ε₀) ^ m :=
          pow_le_pow_right₀ (by dsimp only [ε₀]; linarith) (by omega)
        have h3 := hyT_decay j
        have h1mη_nn : 0 ≤ 1 / (1 - η_dual) := div_nonneg zero_le_one (by linarith only [hη8])
        calc y j ≤ (1 / (1 - η_dual)) * y₀ j := h1
          _ ≤ (1 / (1 - η_dual)) * ((1 + ε₀) ^ (j.1 + 1) * yTilde r p m j) :=
              mul_le_mul_of_nonneg_left h2 h1mη_nn
          _ ≤ (1 / (1 - η_dual)) * ((1 + ε₀) ^ m * (((k : ℝ) ^ 2 / (r : ℝ)) ^ (m - 1 - j.1) * yTilde r p m jlast)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hpow h3 (yTilde_pos r p m hp hm (by omega) j).le (by positivity))
                h1mη_nn
          _ = (1 / (1 - η_dual)) * (1 + ε₀) ^ m * ((k : ℝ) ^ 2 / (r : ℝ)) ^ (m - 1 - j.1) * yTilde r p m jlast := by ring
      have hgeom : ∑ j : Fin m, ((k : ℝ) ^ 2 / (r : ℝ)) ^ (m - 1 - j.1) ≤ 1 + 2 * (k : ℝ) ^ 2 / (r : ℝ) := by
        have hbij : ∑ j : Fin m, ((k : ℝ) ^ 2 / (r : ℝ)) ^ (m - 1 - j.1) =
            ∑ t ∈ Finset.range m, ((k : ℝ) ^ 2 / (r : ℝ)) ^ t := by
          refine Finset.sum_bij (fun j _ => m - 1 - j.1) ?_ ?_ ?_ ?_
          · intro j _; simp only [Finset.mem_range]; omega
          · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
          · intro t ht; have ht' := Finset.mem_range.mp ht
            exact ⟨⟨m - 1 - t, by omega⟩, Finset.mem_univ _, by simp; omega⟩
          · intro j _; rfl
        rw [hbij]
        have hk2r : (k : ℝ) ^ 2 / (r : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hr_pos]
          have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
          nlinarith
        rw [geom_sum_eq (by linarith only [hk2r])]
        have h1 : (((k : ℝ) ^ 2 / (r : ℝ)) ^ m - 1) / ((k : ℝ) ^ 2 / (r : ℝ) - 1) =
            (1 - ((k : ℝ) ^ 2 / (r : ℝ)) ^ m) / (1 - (k : ℝ) ^ 2 / (r : ℝ)) := by
          rw [div_eq_div_iff (by linarith only [hk2r]) (by linarith only [hk2r])]; ring
        rw [h1, div_le_iff₀ (by linarith only [hk2r])]
        have hnn : 0 ≤ ((k : ℝ) ^ 2 / (r : ℝ)) ^ m := by positivity
        have h2x : 2 * (k : ℝ) ^ 2 / (r : ℝ) = 2 * ((k : ℝ) ^ 2 / (r : ℝ)) := by ring
        nlinarith only [hk2r, hnn, h2x, show 0 ≤ (k : ℝ) ^ 2 / (r : ℝ) by positivity]
      calc ∑ j : Fin m, y j
          ≤ ∑ j : Fin m, (1 / (1 - η_dual)) * (1 + ε₀) ^ m * ((k : ℝ) ^ 2 / (r : ℝ)) ^ (m - 1 - j.1) * yTilde r p m jlast :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (1 / (1 - η_dual)) * (1 + ε₀) ^ m * (∑ j : Fin m, ((k : ℝ) ^ 2 / (r : ℝ)) ^ (m - 1 - j.1)) * yTilde r p m jlast := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ (1 / (1 - η_dual)) * (1 + ε₀) ^ m * (1 + 2 * (k : ℝ) ^ 2 / (r : ℝ)) * yTilde r p m jlast :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom
              (mul_nonneg (div_nonneg zero_le_one (by linarith only [hη8])) (by positivity))) hylast_pos.le
    -- Combine: 1 + ∑ y ≤ (k^2/r + (1/(1-η_dual)) * (1+ε₀)^m * (1 + 2 k^2/r)) * yTilde jlast ≤ (1 + 32 k^9/r) * yTilde jlast
    have hfac_tot : (k : ℝ) ^ 2 / (r : ℝ) +
        (1 / (1 - η_dual)) * (1 + ε₀) ^ m * (1 + 2 * (k : ℝ) ^ 2 / (r : ℝ)) ≤
        1 + 32 * (k : ℝ) ^ 9 / (r : ℝ) := by
      have hf1 : 1 / (1 - η_dual) ≤ 1 + 16 * (k : ℝ) ^ 9 / (r : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hη8])]
        have h2η : 2 * η_dual ≤ 16 * (k : ℝ) ^ 9 / (r : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hη_dual_le (by norm_num : (0 : ℝ) ≤ 2)
          linarith only [hmul, show 2 * (8 * (k : ℝ) ^ 9 / (r : ℝ)) = 16 * (k : ℝ) ^ 9 / (r : ℝ) by ring]
        nlinarith only [h2η, hη_nn, hη8]
      have hf2 : (1 + ε₀) ^ m ≤ 1 + 24 * (k : ℝ) ^ 4 / (r : ℝ) := by
        have h := one_add_pow_le ε₀ m (by dsimp only [ε₀]; linarith) (by linarith)
        have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by
        dsimp only [k]; have : (m + 1) * 2 ≤ (m + 1) * p := Nat.mul_le_mul_left (m + 1) hp; omega : m ≤ k)
        have hmε : 2 * (m : ℝ) * ε₀ ≤ 24 * (k : ℝ) ^ 4 / (r : ℝ) := by
          dsimp only [ε₀, δ]
          have : 2 * (m : ℝ) * (3 * (4 * (k : ℝ) ^ 3 / (r : ℝ))) = 24 * (m : ℝ) * (k : ℝ) ^ 3 / (r : ℝ) := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hk_pos.le 3]) hr_pos.le
        linarith
      -- Since k ≥ 3, k^4 ≤ k^9 / 243 and k^2 ≤ k^9 / 2187!
      have hk4_small : 24 * (k : ℝ) ^ 4 / (r : ℝ) ≤ (k : ℝ) ^ 9 / (r : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hr_pos.le
        have h3 : (3 : ℝ) ^ 5 ≤ (k : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hk_ge3R 5
        have hpow : (k : ℝ) ^ 9 = (k : ℝ) ^ 5 * (k : ℝ) ^ 4 := by ring
        rw [hpow]; norm_num at h3; nlinarith [pow_nonneg hk_pos.le 4]
      have hk2_small : (k : ℝ) ^ 2 / (r : ℝ) ≤ (k : ℝ) ^ 9 / (r : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hr_pos.le
        exact pow_le_pow_right₀ (by linarith) (by omega)
      set u := (k : ℝ) ^ 9 / (r : ℝ)
      have hu_nn : 0 ≤ u := by positivity
      have hu_le : u ≤ 1 / 64 := by dsimp only [u]; rw [div_le_iff₀ hr_pos]; linarith
      have hf1' : 1 / (1 - η_dual) ≤ 1 + 16 * u := by
        have h16u : 16 * (k : ℝ) ^ 9 / (r : ℝ) = 16 * u := by dsimp only [u]; ring
        linarith only [hf1, h16u]
      have hf2' : (1 + ε₀) ^ m ≤ 1 + u := hf2.trans (by linarith only [hk4_small])
      have hf3' : 1 + 2 * (k : ℝ) ^ 2 / (r : ℝ) ≤ 1 + 2 * u := by
        have h2k : 2 * (k : ℝ) ^ 2 / (r : ℝ) = 2 * ((k : ℝ) ^ 2 / (r : ℝ)) := by ring
        linarith only [hk2_small, h2k]
      have hprod1 : (1 / (1 - η_dual)) * (1 + ε₀) ^ m ≤ (1 + 16 * u) * (1 + u) :=
        mul_le_mul hf1' hf2' (by positivity) (by linarith)
      have hprod2 : (1 / (1 - η_dual)) * (1 + ε₀) ^ m * (1 + 2 * (k : ℝ) ^ 2 / (r : ℝ)) ≤
          (1 + 16 * u) * (1 + u) * (1 + 2 * u) :=
        mul_le_mul hprod1 hf3' (by positivity) (by nlinarith)
      -- (1 + 16u)(1 + u)(1 + 2u) + u = 1 + 20u + 50u^2 + 32u^3 ≤ 1 + 32u for u ≤ 1/64!
      have hpoly : u + (1 + 16 * u) * (1 + u) * (1 + 2 * u) ≤ 1 + 32 * u := by
        have hu2 : u ^ 2 ≤ u / 64 := by nlinarith only [hu_nn, hu_le]
        have hu3 : u ^ 3 ≤ u / 64 := by nlinarith only [hu2, hu_nn, hu_le]
        have hexp : u + (1 + 16 * u) * (1 + u) * (1 + 2 * u) = 1 + 20 * u + 50 * u ^ 2 + 32 * u ^ 3 := by ring
        linarith only [hexp, hu2, hu3, hu_nn]
      have h32u : 32 * (k : ℝ) ^ 9 / (r : ℝ) = 32 * u := by dsimp only [u]; ring
      linarith only [hk2_small, hprod2, hpoly, h32u]
    calc 1 + ∑ i : Fin m, y i
        ≤ ((k : ℝ) ^ 2 / (r : ℝ)) * yTilde r p m jlast +
          (1 / (1 - η_dual)) * (1 + ε₀) ^ m * (1 + 2 * (k : ℝ) ^ 2 / (r : ℝ)) * yTilde r p m jlast :=
          add_le_add h1_le_ylast hsum_y
      _ = ((k : ℝ) ^ 2 / (r : ℝ) +
          (1 / (1 - η_dual)) * (1 + ε₀) ^ m * (1 + 2 * (k : ℝ) ^ 2 / (r : ℝ))) * yTilde r p m jlast := by ring
      _ ≤ (1 + 32 * (k : ℝ) ^ 9 / (r : ℝ)) * yTilde r p m jlast :=
          mul_le_mul_of_nonneg_right hfac_tot hylast_pos.le
      _ = (1 + 32 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m p * (r : ℝ) ^ m := by rw [hylast_eq]; ring
  exact ⟨hA_unit, hylast_eq ▸ hylast_pos, y, hy_eq, htheta_exact,
    htheta_exact ▸ hsq_lo, htheta_exact ▸ hsq_hi⟩


/-- The original complement-side statement of Theorem 2, for use by downstream estimates. -/
theorem exact_lovasz_theta_modIntGraph (hJSDP : JohnsonSchemeSDP)
    (r p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hr : 64 * ((m + 1) * p - 1) ^ 9 ≤ r) :
    let k := (m + 1) * p - 1
    let A := eberleinSubmatrix r p m
    IsUnit A.det ∧
    ∃ y : Fin m → ℝ,
      A.mulVec y = (fun _ => -1) ∧
      lovaszTheta (modIntGraph r k p)ᶜ = 1 + ∑ i : Fin m, y i ∧
      (1 - 32 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m p * (r : ℝ) ^ m ≤
        lovaszTheta (modIntGraph r k p)ᶜ ∧
      lovaszTheta (modIntGraph r k p)ᶜ ≤
        (1 + 32 * (k : ℝ) ^ 9 / (r : ℝ)) * ckp m p * (r : ℝ) ^ m := by
  intro k A
  obtain ⟨hA, hB, y, hy, htheta, hlo, hhi⟩ :=
    exact_lovasz_theta_modIntGraph_tight hJSDP r p m hp hm hr
  have hle : 17 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 32 * (k : ℝ) ^ 9 / (r : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  refine ⟨hA, y, hy, htheta, ?_, hhi⟩
  rw [mul_assoc] at hlo ⊢
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) hB.le).trans hlo

private theorem reciprocal_ratio_bounds (u N B t : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1 / 64)
    (hN : 0 ≤ N) (hB : 0 < B)
    (hlo : (1 - 17 * u) * B ≤ t) (hhi : t ≤ (1 + 32 * u) * B) :
    (1 - 32 * u) * (N / B) ≤ N / t ∧ N / t ≤ (1 + 32 * u) * (N / B) := by
  have ht : 0 < t := (mul_pos (by linarith) hB).trans_le hlo
  have hx : 0 ≤ 1 - 32 * u := by linarith
  have hy : 0 ≤ 1 + 32 * u := by positivity
  have hu_sq : u ^ 2 ≤ u / 64 := by
    have h := mul_le_mul_of_nonneg_left hu' hu
    nlinarith only [h]
  constructor
  · apply (le_div_iff₀ ht).mpr
    calc
      (1 - 32 * u) * (N / B) * t
          ≤ (1 - 32 * u) * (N / B) * ((1 + 32 * u) * B) :=
        mul_le_mul_of_nonneg_left hhi (mul_nonneg hx (div_nonneg hN hB.le))
      _ = ((1 - 32 * u) * (1 + 32 * u)) * N := by field_simp [hB.ne'] <;> ring
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) hN
      _ = N := one_mul _
  · apply (div_le_iff₀ ht).mpr
    calc
      N = 1 * N := (one_mul _).symm
      _ ≤ ((1 + 32 * u) * (1 - 17 * u)) * N :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hu, hu_sq]) hN
      _ = (1 + 32 * u) * (N / B) * ((1 - 17 * u) * B) := by field_simp [hB.ne'] <;> ring
      _ ≤ (1 + 32 * u) * (N / B) * t :=
        mul_le_mul_of_nonneg_left hlo (mul_nonneg hy (div_nonneg hN hB.le))

/-- Theorem 2 with the inverse-matrix formula and both graph-side relative-error estimates. -/
theorem exact_lovasz_theta_modIntGraph_complete
    (hJSDP : JohnsonSchemeSDP) (hLovasz : LovaszComplementBounds)
    (r p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hr : 64 * ((m + 1) * p - 1) ^ 9 ≤ r) :
    let k := (m + 1) * p - 1
    let G := modIntGraph r k p
    let A := eberleinSubmatrix r p m
    let u := (k : ℝ) ^ 9 / (r : ℝ)
    let B := ckp m p * (r : ℝ) ^ m
    let N := (Nat.choose r k : ℝ)
    IsUnit A.det ∧
    lovaszTheta Gᶜ = 1 + ∑ i : Fin m, ((-A)⁻¹.mulVec (fun _ => 1)) i ∧
    (1 - 32 * u) * B ≤ lovaszTheta Gᶜ ∧
    lovaszTheta Gᶜ ≤ (1 + 32 * u) * B ∧
    lovaszTheta G = N / lovaszTheta Gᶜ ∧
    (1 - 32 * u) * (N / B) ≤ lovaszTheta G ∧
    lovaszTheta G ≤ (1 + 32 * u) * (N / B) := by
  intro k G A u B N
  obtain ⟨hA, hB, y, hy, htheta, hlo, hhi⟩ :=
    exact_lovasz_theta_modIntGraph_tight hJSDP r p m hp hm hr
  have hNeg : IsUnit (-A).det := by
    rw [Matrix.det_neg]
    exact (isUnit_neg_one.pow _).mul hA
  have hyNeg : (-A).mulVec y = (fun _ => 1) := by
    rw [Matrix.neg_mulVec, hy]
    <;> ext i <;> norm_num
  have hyInv : (-A)⁻¹.mulVec (fun _ => 1) = y := by
    rw [← hyNeg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hNeg, Matrix.one_mulVec]
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hrPos : (0 : ℝ) < r := by
    have hk : 3 ≤ k := by
      dsimp only [k]
      have : 4 ≤ (m + 1) * p := by nlinarith
      omega
    have hkPow : 0 < k ^ 9 := pow_pos (by omega : 0 < k) 9
    have hrN : 0 < r := (Nat.mul_pos (by decide : 0 < 64) hkPow).trans_le hr
    exact Nat.cast_pos.mpr hrN
  have hu' : u ≤ 1 / 64 := by
    dsimp only [u]
    rw [div_le_iff₀ hrPos]
    have hrLower : 64 * (k : ℝ) ^ 9 ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hLow : (1 - 17 * u) * B ≤ lovaszTheta Gᶜ := by
    simpa only [u, B, mul_assoc, mul_div_assoc] using hlo
  have hHigh : lovaszTheta Gᶜ ≤ (1 + 32 * u) * B := by
    simpa only [u, B, mul_assoc, mul_div_assoc] using hhi
  have hT : 0 < lovaszTheta Gᶜ := (mul_pos (by linarith) hB).trans_le hLow
  have hProd : lovaszTheta G * lovaszTheta Gᶜ = N :=
    hLovasz.johnson_vt r k (modDistSet k p)
  have hEq : lovaszTheta G = N / lovaszTheta Gᶜ := (eq_div_iff hT.ne').mpr hProd
  obtain ⟨hrecLo, hrecHi⟩ := reciprocal_ratio_bounds u N B (lovaszTheta Gᶜ) hu hu'
    (by dsimp only [N]; positivity) hB hLow hHigh
  refine ⟨hA, ?_, (mul_le_mul_of_nonneg_right (by linarith) hB.le).trans hLow,
    hHigh, hEq, ?_, ?_⟩
  · rw [hyInv]
    exact htheta
  · rw [hEq]
    exact hrecLo
  · rw [hEq]
    exact hrecHi

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  let decl := ``exact_lovasz_theta_modIntGraph_complete
  let axioms ← collectAxioms decl
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for {decl}: {axioms}"
