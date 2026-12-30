import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.CitedInputs
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.LinearSketch
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.SilentOutput
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Simultaneous Linear-Sketch Barriers for Density Estimation (Theorem 3)

Conditional on **Lemma 2** (`SherstovStorozhenkoRankLB`, Sherstov and Storozhenko FOCS 2024 /
arXiv:2410.20094 Thm. 3.15), proves **Theorem 3**:
1. Pure `F₂` `k`-copy simultaneous linear sketches of cost `c = 2km = O(√n)` force `s = Ω(n)`
   for any `k ≥ 3` with `2^k > 4β` (and `k ≥ 4` with `2^k > 9β`, including `k = 4, β = 10/9`
   with error `≤ 5/18 < 1/3` for all `n ≥ 33`, and `(k, β) = (3, 10/9)` or `(4, 2)` for all `n ≥ 33`).
2. Single-copy `F_{2^d}` linear sketches (`d ≥ 3`, `q = 2^d`, `n ≥ 8d + 1`, `m = ⌊√((n-1)/(2d))⌋ ≥ 2`)
   of cost `c = 2dm = O(√n)` with exact density jump `q`, one-sided Markov error bound
   `max(1/τ, βτ/q)`, and exact minimality of `F₈` (`d = 3`, error `< 3/8`) and `F₁₆` (`d = 4`,
   error `≤ 5/18 < 1/3`) at `β = 10/9`, forcing `s = Ω(n)`.
-/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open Finset Real
open scoped BigOperators

/-! ### Generic one-sided subprobability–Markov rank-testing reduction -/

/-- Uniform singleton estimator bound (eq. `eq:uniform-singleton`):
    `E_r[∑_t p_t(x, y)^2 / q_t(x, y, r)] ≤ β` for every `(x, y)` with `|x ∩ y| = 1`. -/
def UniformSingletonBound {n c s : ℕ} (prot : NOFRandProtocol n c) (A : AuxEstimator prot s) (β : ℝ) : Prop :=
  ∀ x y : Fin n → Bool,
    (Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card = 1 →
    ∑ r : prot.R, ENNReal.ofReal (prot.probR.pmf r) *
      ∑ t : Fin c → Bool, sqDivENN (prot.pLeaf x y r t) (A.qVal x y r t) ≤ ENNReal.ofReal β

/-- Generic one-sided subprobability–Markov error analysis:
    Given a finite transcript space `T` of size `N = 2^c`, a probability distribution `P` on `T`,
    a randomized subprobability `q : R → T → ℝ` (`∑_t q r t ≤ 1`, `q r t ≥ 0`), and threshold `τ > 0`:
    1. If `P` is uniform on `T` (`P.pmf t = 1 / N`), then `Pr_{T, r}[q r T > τ / N] ≤ 1 / τ`.
    2. If `P` is uniform on a subset `S ⊆ T` of size `N / J` (`P.pmf t = J / N` on `S`, `0` off `S`)
       and `E_r[∑_t P.pmf t^2 / q r t] ≤ β`, then `Pr_{T, r}[q r T ≤ τ / N] ≤ β * τ / J`. -/
theorem one_sided_markov_full_rank {T R : Type*} [Fintype T] [Nonempty T] [Fintype R]
    (probR : ProbDist R) (q : R → T → ℝ)
    (hq_nn : ∀ r t, 0 ≤ q r t) (hq_sum : ∀ r, ∑ t : T, q r t ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ∑ r : R, probR.pmf r *
      ∑ t : T, (1 / (Fintype.card T : ℝ)) *
        (if q r t > τ / (Fintype.card T : ℝ) then (1 : ℝ) else 0) ≤ 1 / τ := by
  classical
  have hN : (0 : ℝ) < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hper_r : ∀ r : R,
      ∑ t : T, (1 / (Fintype.card T : ℝ)) *
        (if q r t > τ / (Fintype.card T : ℝ) then (1 : ℝ) else 0) ≤ 1 / τ := by
    intro r
    have hpt : ∀ t : T,
        (1 / (Fintype.card T : ℝ)) * (if q r t > τ / (Fintype.card T : ℝ) then (1 : ℝ) else 0) ≤
        q r t / τ := by
      intro t
      split_ifs with hgt
      · rw [mul_one, le_div_iff₀ hτ]
        have := (div_lt_iff₀ hN).mp hgt
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]
        linarith
      · rw [mul_zero]; exact div_nonneg (hq_nn r t) hτ.le
    calc _ ≤ ∑ t : T, q r t / τ := Finset.sum_le_sum fun t _ => hpt t
      _ = (∑ t : T, q r t) / τ := (Finset.sum_div _ _ _).symm
      _ ≤ 1 / τ := div_le_div_of_nonneg_right (hq_sum r) hτ.le
  calc _ ≤ ∑ r : R, probR.pmf r * (1 / τ) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hper_r r) (probR.nonneg r)
    _ = 1 / τ := by rw [← Finset.sum_mul, probR.sum_one, one_mul]

theorem one_sided_markov_deficient_rank {T R : Type*} [Fintype T] [Nonempty T] [Fintype R]
    (probR : ProbDist R) (P : ProbDist T) (q : R → T → ℝ)
    (hq_nn : ∀ r t, 0 ≤ q r t)
    {J β τ : ℝ} (hJ : 0 < J) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (hP_jump : ∀ t : T, P.pmf t = 0 ∨ P.pmf t = J / (Fintype.card T : ℝ))
    (hratio : ∑ r : R, ENNReal.ofReal (probR.pmf r) *
      ∑ t : T, sqDivENN (P.pmf t) (q r t) ≤ ENNReal.ofReal β) :
    ∑ r : R, probR.pmf r *
      ∑ t : T, P.pmf t *
        (if q r t ≤ τ / (Fintype.card T : ℝ) then (1 : ℝ) else 0) ≤ β * τ / J := by
  classical
  have hN : (0 : ℝ) < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Pointwise in ENNReal: ofReal (P.pmf t * 1{q ≤ τ/N}) ≤ ofReal (τ / J) * sqDivENN (P.pmf t) (q r t)
  have hpt : ∀ r t,
      ENNReal.ofReal (P.pmf t * (if q r t ≤ τ / (Fintype.card T : ℝ) then (1 : ℝ) else 0)) ≤
      ENNReal.ofReal (τ / J) * sqDivENN (P.pmf t) (q r t) := by
    intro r t
    rcases hP_jump t with h0 | hval
    · simp [h0]
    · by_cases hle : q r t ≤ τ / (Fintype.card T : ℝ)
      · rw [if_pos hle, mul_one]
        rcases (hq_nn r t).eq_or_lt with hq0 | hq_pos
        · have hne : ENNReal.ofReal (P.pmf t ^ 2) ≠ 0 := by
            rw [ENNReal.ofReal_ne_zero_iff, hval]; positivity
          have htop : sqDivENN (P.pmf t) (q r t) = ⊤ := by
            unfold sqDivENN; rw [← hq0, ENNReal.ofReal_zero, ENNReal.div_zero hne]
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (div_pos hτ hJ))]
          exact le_top
        · unfold sqDivENN
          rw [← ENNReal.ofReal_div_of_pos hq_pos, ← ENNReal.ofReal_mul (div_pos hτ hJ).le]
          apply ENNReal.ofReal_le_ofReal
          have h1 : P.pmf t = (τ / J) * (P.pmf t ^ 2 / (τ / (Fintype.card T : ℝ))) := by
            rw [hval]; field_simp [hJ.ne', hN.ne', hτ.ne']
          calc P.pmf t
              = (τ / J) * (P.pmf t ^ 2 / (τ / (Fintype.card T : ℝ))) := h1
            _ ≤ (τ / J) * (P.pmf t ^ 2 / q r t) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (sq_nonneg _) hq_pos hle) (div_pos hτ hJ).le
      · rw [if_neg hle, mul_zero, ENNReal.ofReal_zero]; exact bot_le
  have hsum_enn :
      ENNReal.ofReal (∑ r : R, probR.pmf r *
        ∑ t : T, P.pmf t * (if q r t ≤ τ / (Fintype.card T : ℝ) then (1 : ℝ) else 0)) ≤
      ENNReal.ofReal (β * τ / J) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (probR.nonneg r)
      (Finset.sum_nonneg fun t _ => mul_nonneg (P.nonneg t) (by split_ifs <;> norm_num)))]
    calc _ = ∑ r : R, ENNReal.ofReal (probR.pmf r) *
              ∑ t : T, ENNReal.ofReal (P.pmf t * (if q r t ≤ τ / (Fintype.card T : ℝ) then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [ENNReal.ofReal_mul (probR.nonneg r), ENNReal.ofReal_sum_of_nonneg
              (fun t _ => mul_nonneg (P.nonneg t) (by split_ifs <;> norm_num))]
      _ ≤ ∑ r : R, ENNReal.ofReal (probR.pmf r) *
              ∑ t : T, (ENNReal.ofReal (τ / J) * sqDivENN (P.pmf t) (q r t)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            gcongr
            exact hpt r _
      _ = ENNReal.ofReal (τ / J) *
            ∑ r : R, ENNReal.ofReal (probR.pmf r) * ∑ t : T, sqDivENN (P.pmf t) (q r t) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ ENNReal.ofReal (τ / J) * ENNReal.ofReal β := by gcongr
      _ = ENNReal.ofReal (β * τ / J) := by
            rw [← ENNReal.ofReal_mul (div_pos hτ hJ).le]; congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_enn

/-! ### Sizing lemmas -/

/-- Sizing constraints for Theorem 3(1): for `k ≥ 3`, `n ≥ 2k² + 1`, and `m = ⌊√((n - 1)/2)⌋`:
    `k ≤ m`, `2m² + 1 ≤ n`, and `2km ≤ n`. -/
theorem f2_sketch_sizing {k n : ℕ} (hk : 3 ≤ k) (hn : 2 * k * k + 1 ≤ n) :
    let m := Nat.sqrt ((n - 1) / 2)
    k ≤ m ∧ 2 * m * m + 1 ≤ n ∧ 2 * k * m ≤ n := by
  dsimp only
  set m := Nat.sqrt ((n - 1) / 2)
  have h1 : k * k ≤ (n - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : k * k * 2 = 2 * k * k := by ring
    omega
  have hkm : k ≤ m := Nat.le_sqrt.mpr h1
  have hm2 : m * m ≤ (n - 1) / 2 := Nat.sqrt_le ((n - 1) / 2)
  have h2m2 : 2 * m * m + 1 ≤ n := by
    have hmul := Nat.mul_le_mul_left 2 hm2
    have hdiv := Nat.mul_div_le (n - 1) 2
    have : 2 * m * m = 2 * (m * m) := by ring
    omega
  -- 2 * k * m ≤ n: (2km)^2 = 4 k^2 m^2 ≤ 2 k^2 (n - 1) ≤ n^2 since n ≥ 2k^2
  have h2km_sq : (2 * k * m) * (2 * k * m) ≤ n * n := by
    have h4 : (2 * k * m) * (2 * k * m) = 2 * k * k * (2 * m * m) := by ring
    rw [h4]
    have hle1 : 2 * k * k * (2 * m * m) ≤ 2 * k * k * n :=
      Nat.mul_le_mul_left _ (by omega)
    have hle2 : 2 * k * k * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    exact hle1.trans hle2
  have h2km : 2 * k * m ≤ n := by
    by_contra hlt
    have : n < 2 * k * m := by omega
    have : n * n < (2 * k * m) * (2 * k * m) := Nat.mul_lt_mul'' this this
    omega
  exact ⟨hkm, h2m2, h2km⟩

/-- Sizing constraints for Theorem 3(2): for `d ≥ 3`, `n ≥ 8d + 1`, and `m = ⌊√((n - 1)/(2d))⌋`:
    `2 ≤ m`, `2dm² + 1 ≤ n`, and `2dm ≤ n`. -/
theorem f2d_sketch_sizing {d n : ℕ} (hd : 3 ≤ d) (hn : 8 * d + 1 ≤ n) :
    let m := Nat.sqrt ((n - 1) / (2 * d))
    2 ≤ m ∧ 2 * d * m * m + 1 ≤ n ∧ 2 * d * m ≤ n := by
  dsimp only
  set m := Nat.sqrt ((n - 1) / (2 * d))
  have hd_pos : 0 < 2 * d := by omega
  have h1 : 2 * 2 ≤ (n - 1) / (2 * d) := by
    rw [Nat.le_div_iff_mul_le hd_pos]; omega
  have hm2 : 2 ≤ m := Nat.le_sqrt.mpr h1
  have hmsq : m * m ≤ (n - 1) / (2 * d) := Nat.sqrt_le _
  have h2dm2 : 2 * d * m * m + 1 ≤ n := by
    have hmul := Nat.mul_le_mul_left (2 * d) hmsq
    have hdiv := Nat.mul_div_le (n - 1) (2 * d)
    have : 2 * d * m * m = 2 * d * (m * m) := by ring
    omega
  have h2dm_sq : (2 * d * m) * (2 * d * m) ≤ n * n := by
    have h4 : (2 * d * m) * (2 * d * m) = (2 * d) * (2 * d * m * m) := by ring
    rw [h4]
    have hle1 : (2 * d) * (2 * d * m * m) ≤ (2 * d) * n :=
      Nat.mul_le_mul_left _ (by omega)
    have hle2 : (2 * d) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    exact hle1.trans hle2
  have h2dm : 2 * d * m ≤ n := by
    by_contra hlt
    have : n < 2 * d * m := by omega
    have : n * n < (2 * d * m) * (2 * d * m) := Nat.mul_lt_mul'' this this
    omega
  exact ⟨hm2, h2dm2, h2dm⟩

/-! ### Generic characteristic-2 `k`-copy linear sketch construction (covers both F₂^k and F_{2^d}^1) -/

/- General characteristic-2 `k`-copy simultaneous linear sketch over a finite field `F`
   with `CharP F 2` and `Fintype.card F = 2^d` (`d ≥ 1`).
   - Setting `F = ZMod 2`, `d = 1`, `k ≥ 3` gives Theorem 3(1) (`c = 2km`).
   - Setting `F = GaloisField 2 d`, `k = 1`, `d ≥ 3` gives Theorem 3(2) (`c = 2dm`). -/
section GenericChar2Sketch

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

/-- Decode an `m × m` matrix over `F` from `n` bits starting at offset `off` (using `d * m * m` bits). -/
private def decodeMat {n d m : ℕ} (eF : F ≃ (Fin d → Bool)) (off : ℕ)
    (hbound : off + d * m * m ≤ n) (x : Fin n → Bool) : Matrix (Fin m) (Fin m) F :=
  fun i j => eF.symm fun b =>
    x ⟨off + (i.1 * m + j.1) * d + b.1, by
      have hi : i.1 < m := i.2
      have hj : j.1 < m := j.2
      have hb : b.1 < d := b.2
      have h1 : i.1 * m + j.1 + 1 ≤ m * m := by
        calc i.1 * m + j.1 + 1 ≤ i.1 * m + m := by omega
          _ = (i.1 + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have h2 : (i.1 * m + j.1) * d + d ≤ m * m * d := by
        calc (i.1 * m + j.1) * d + d = (i.1 * m + j.1 + 1) * d := by ring
          _ ≤ m * m * d := Nat.mul_le_mul_right d h1
      have h3 : m * m * d = d * m * m := by ring
      omega⟩

/-- Embed an `m × m` matrix `A` into bits `0 .. d*m^2 - 1` of `x : Fin n → Bool`,
    setting bit `2 * d * m^2` to `true` and all other bits to `false`. -/
private def embedMatA {n d m : ℕ} (eF : F ≃ (Fin d → Bool)) (hd : 0 < d) (hm : 0 < m)
    (hbound : 2 * d * m * m + 1 ≤ n) (A : Matrix (Fin m) (Fin m) F) : Fin n → Bool :=
  fun idx =>
    if h1 : idx.1 < d * m * m then
      let q := idx.1 / d
      let b : Fin d := ⟨idx.1 % d, Nat.mod_lt _ hd⟩
      let i : Fin m := ⟨q / m, by
        have hq : q < m * m := by
          rw [Nat.div_lt_iff_lt_mul hd]
          have : m * m * d = d * m * m := by ring
          have : 2 * d * m * m = d * m * m + d * m * m := by ring
          omega
        exact Nat.div_lt_of_lt_mul hq⟩
      let j : Fin m := ⟨q % m, Nat.mod_lt _ hm⟩
      eF (A i j) b
    else if idx.1 = 2 * d * m * m then true
    else false

/-- Embed an `m × m` matrix `B` into bits `d*m^2 .. 2*d*m^2 - 1` of `y : Fin n → Bool`,
    setting bit `2 * d * m^2` to `true` and all other bits to `false`. -/
private def embedMatB {n d m : ℕ} (eF : F ≃ (Fin d → Bool)) (hd : 0 < d) (hm : 0 < m)
    (hbound : 2 * d * m * m + 1 ≤ n) (B : Matrix (Fin m) (Fin m) F) : Fin n → Bool :=
  fun idx =>
    if h1 : d * m * m ≤ idx.1 ∧ idx.1 < 2 * d * m * m then
      let rel := idx.1 - d * m * m
      let q := rel / d
      let b : Fin d := ⟨rel % d, Nat.mod_lt _ hd⟩
      let i : Fin m := ⟨q / m, by
        have hq : q < m * m := by
          rw [Nat.div_lt_iff_lt_mul hd]
          have : m * m * d = d * m * m := by ring
          have : 2 * d * m * m = d * m * m + d * m * m := by ring
          omega
        exact Nat.div_lt_of_lt_mul hq⟩
      let j : Fin m := ⟨q % m, Nat.mod_lt _ hm⟩
      eF (B i j) b
    else if idx.1 = 2 * d * m * m then true
    else false

private theorem decodeMat_embedMatA {n d m : ℕ} (eF : F ≃ (Fin d → Bool)) (hd : 0 < d) (hm : 0 < m)
    (hbound : 2 * d * m * m + 1 ≤ n) (A : Matrix (Fin m) (Fin m) F) :
    decodeMat eF 0 (by have h2 : 2 * d * m * m = d * m * m + d * m * m := by ring
                       omega)
      (embedMatA eF hd hm hbound A) = A := by
  ext i j
  unfold decodeMat embedMatA
  have hlt : ∀ b : Fin d, 0 + (i.1 * m + j.1) * d + b.1 < d * m * m := by
    intro b
    have h1 : i.1 * m + j.1 + 1 ≤ m * m := by
      calc i.1 * m + j.1 + 1 ≤ i.1 * m + m := by omega
        _ = (i.1 + 1) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
    have h2 : (i.1 * m + j.1) * d + d ≤ m * m * d := by
      calc (i.1 * m + j.1) * d + d = (i.1 * m + j.1 + 1) * d := by ring
        _ ≤ m * m * d := Nat.mul_le_mul_right d h1
    have h3 : m * m * d = d * m * m := by ring
    omega
  have hfun : (fun b : Fin d =>
      (if h1 : 0 + (i.1 * m + j.1) * d + b.1 < d * m * m then
        let q := (0 + (i.1 * m + j.1) * d + b.1) / d
        let b' : Fin d := ⟨(0 + (i.1 * m + j.1) * d + b.1) % d, Nat.mod_lt _ hd⟩
        let i' : Fin m := ⟨q / m, by
          have hq : q < m * m := by
            rw [Nat.div_lt_iff_lt_mul hd]
            have : m * m * d = d * m * m := by ring
            have : 2 * d * m * m = d * m * m + d * m * m := by ring
            omega
          exact Nat.div_lt_of_lt_mul hq⟩
        let j' : Fin m := ⟨q % m, Nat.mod_lt _ hm⟩
        eF (A i' j') b'
      else if 0 + (i.1 * m + j.1) * d + b.1 = 2 * d * m * m then true else false)) =
      eF (A i j) := by
    funext b
    rw [dif_pos (hlt b)]
    have hq : (0 + (i.1 * m + j.1) * d + b.1) / d = i.1 * m + j.1 := by
      rw [zero_add, add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b.2, zero_add]
    have hb : (0 + (i.1 * m + j.1) * d + b.1) % d = b.1 := by
      rw [zero_add, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]
    have hi' : (i.1 * m + j.1) / m = i.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
    have hj' : (i.1 * m + j.1) % m = j.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    have hkey : ∀ (i' j' : Fin m) (b' : Fin d), i'.1 = i.1 → j'.1 = j.1 → b'.1 = b.1 →
        eF (A i' j') b' = eF (A i j) b := by
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ rfl rfl rfl; rfl
    exact hkey _ _ _ (by dsimp only; rw [hq, hi']) (by dsimp only; rw [hq, hj']) hb
  dsimp only
  rw [hfun, Equiv.symm_apply_apply]

private theorem decodeMat_embedMatB {n d m : ℕ} (eF : F ≃ (Fin d → Bool)) (hd : 0 < d) (hm : 0 < m)
    (hbound : 2 * d * m * m + 1 ≤ n) (B : Matrix (Fin m) (Fin m) F) :
    decodeMat eF (d * m * m) (by have h2 : 2 * d * m * m = d * m * m + d * m * m := by ring
                                 omega)
      (embedMatB eF hd hm hbound B) = B := by
  ext i j
  unfold decodeMat embedMatB
  have hlt : ∀ b : Fin d, (i.1 * m + j.1) * d + b.1 < d * m * m := by
    intro b
    have h1 : i.1 * m + j.1 + 1 ≤ m * m := by
      calc i.1 * m + j.1 + 1 ≤ i.1 * m + m := by omega
        _ = (i.1 + 1) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
    have h2 : (i.1 * m + j.1) * d + d ≤ m * m * d := by
      calc (i.1 * m + j.1) * d + d = (i.1 * m + j.1 + 1) * d := by ring
        _ ≤ m * m * d := Nat.mul_le_mul_right d h1
    have h3 : m * m * d = d * m * m := by ring
    omega
  have hfun : (fun b : Fin d =>
      (if h1 : d * m * m ≤ d * m * m + (i.1 * m + j.1) * d + b.1 ∧
          d * m * m + (i.1 * m + j.1) * d + b.1 < 2 * d * m * m then
        let rel := d * m * m + (i.1 * m + j.1) * d + b.1 - d * m * m
        let q := rel / d
        let b' : Fin d := ⟨rel % d, Nat.mod_lt _ hd⟩
        let i' : Fin m := ⟨q / m, by
          have hq : q < m * m := by
            rw [Nat.div_lt_iff_lt_mul hd]
            have : m * m * d = d * m * m := by ring
            have : 2 * d * m * m = d * m * m + d * m * m := by ring
            omega
          exact Nat.div_lt_of_lt_mul hq⟩
        let j' : Fin m := ⟨q % m, Nat.mod_lt _ hm⟩
        eF (B i' j') b'
      else if d * m * m + (i.1 * m + j.1) * d + b.1 = 2 * d * m * m then true else false)) =
      eF (B i j) := by
    funext b
    have hcond : d * m * m ≤ d * m * m + (i.1 * m + j.1) * d + b.1 ∧
        d * m * m + (i.1 * m + j.1) * d + b.1 < 2 * d * m * m := by
      have := hlt b
      have h2 : 2 * d * m * m = d * m * m + d * m * m := by ring
      omega
    rw [dif_pos hcond]
    have hrel : d * m * m + (i.1 * m + j.1) * d + b.1 - d * m * m = (i.1 * m + j.1) * d + b.1 := by omega
    have hq : ((i.1 * m + j.1) * d + b.1) / d = i.1 * m + j.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b.2, zero_add]
    have hb : ((i.1 * m + j.1) * d + b.1) % d = b.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]
    have hi' : (i.1 * m + j.1) / m = i.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
    have hj' : (i.1 * m + j.1) % m = j.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    have hkey : ∀ (i' j' : Fin m) (b' : Fin d), i'.1 = i.1 → j'.1 = j.1 → b'.1 = b.1 →
        eF (B i' j') b' = eF (B i j) b := by
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ rfl rfl rfl; rfl
    exact hkey _ _ _ (by dsimp only; rw [hrel, hq, hi']) (by dsimp only; rw [hrel, hq, hj'])
      (by dsimp only; rw [hrel, hb])
  dsimp only
  rw [hfun, Equiv.symm_apply_apply]

private theorem embedMat_singleton {n d m : ℕ} (eF : F ≃ (Fin d → Bool)) (hd : 0 < d) (hm : 0 < m)
    (hbound : 2 * d * m * m + 1 ≤ n) (A B : Matrix (Fin m) (Fin m) F) :
    (Finset.univ.filter fun idx : Fin n =>
      embedMatA eF hd hm hbound A idx = true ∧ embedMatB eF hd hm hbound B idx = true).card = 1 := by
  let p : Fin n := ⟨2 * d * m * m, by omega⟩
  have hset : (Finset.univ.filter fun idx : Fin n =>
      embedMatA eF hd hm hbound A idx = true ∧ embedMatB eF hd hm hbound B idx = true) = {p} := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, p]
    unfold embedMatA embedMatB
    constructor
    · rintro ⟨hA, hB⟩
      have h2eq : 2 * d * m * m = d * m * m + d * m * m := by ring
      by_cases h1 : idx.1 < d * m * m
      · rw [dif_neg (by omega), if_neg (by omega)] at hB; exact Bool.noConfusion hB
      · rw [dif_neg h1] at hA
        by_cases h2 : idx.1 = 2 * d * m * m
        · exact h2
        · rw [if_neg h2] at hA; exact Bool.noConfusion hA
    · intro heq
      have h2eq : 2 * d * m * m = d * m * m + d * m * m := by ring
      have hpos : 0 < d * m * m := Nat.mul_pos (Nat.mul_pos hd hm) hm
      constructor
      · rw [dif_neg (by omega), if_pos heq]
      · rw [dif_neg (by omega), if_pos heq]
  rw [hset, Finset.card_singleton]

/-- Fixed-width field coordinates, ordered by the vector index and then the bit index. -/
private def bitsEquivVec {d m : ℕ} (eF : F ≃ (Fin d → Bool)) :
    (Fin (d * m) → Bool) ≃ (Fin m → F) :=
  let indices : Fin m × Fin d ≃ Fin (d * m) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm m d))
  (Equiv.arrowCongr indices.symm (Equiv.refl Bool)).trans <|
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => eF.symm)

/-- Pack copies by indexing the vector bits within each copy. -/
private def bitsEquivCopies {k d m : ℕ} (eF : F ≃ (Fin d → Bool)) :
    (Fin (k * (d * m)) → Bool) ≃ (Fin k → Fin m → F) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans <|
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => bitsEquivVec eF)

/-- Split the input bits into the two batches and pair the corresponding copies. -/
private def bitsEquivUV {k d m : ℕ} (eF : F ≃ (Fin d → Bool)) :
    (Fin (2 * k * d * m) → Bool) ≃ (Fin k → (Fin m → F) × (Fin m → F)) :=
  let c₁ := k * (d * m)
  let indices : Fin c₁ ⊕ Fin c₁ ≃ Fin (2 * k * d * m) :=
    finSumFinEquiv.trans (finCongr (by dsimp [c₁]; ring))
  (Equiv.arrowCongr indices.symm (Equiv.refl Bool)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
      ((bitsEquivCopies eF).prodCongr (bitsEquivCopies eF)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _).symm

/-- The deterministic silent-output-player `k`-copy simultaneous `F`-linear sketch protocol
    of total cost `c = (k * (d * m)) + (k * (d * m)) = 2 * k * d * m` bits. -/
noncomputable def char2RankSketchProtocol {n k d m : ℕ} (eF : F ≃ (Fin d → Bool))
    (h2dm2 : 2 * d * m * m + 1 ≤ n) (h2kdm : 2 * k * d * m ≤ n) :
    NOFRandProtocol n (k * (d * m) + k * (d * m)) where
  R := Unit
  probR := ProbDist.uniform
  tree := fun _ =>
    let getUV : (Fin n → Bool) → (Fin k → (Fin m → F) × (Fin m → F)) :=
      fun z => bitsEquivUV eF (fun i => z ⟨i.1, lt_of_lt_of_le i.2 h2kdm⟩)
    NOFDetTree.ofSimultaneous
      (fun y z =>
        let B := decodeMat eF (d * m * m)
          (by have h2 : 2 * d * m * m = d * m * m + d * m * m := by ring
              omega) y
        let uv := getUV z
        (bitsEquivCopies eF).symm fun j => B.mulVecLin (uv j).1 + (uv j).2)
      (fun x z =>
        let A := decodeMat eF 0
          (by have h2 : 2 * d * m * m = d * m * m + d * m * m := by ring
              omega) x
        let uv := getUV z
        (bitsEquivCopies eF).symm fun j => A.mulVecLin (uv j).1 + (uv j).2)
  decide := fun _ _ _ _ => false

theorem char2RankSketchProtocol_silent {n k d m : ℕ} (eF : F ≃ (Fin d → Bool))
    (h2dm2 : 2 * d * m * m + 1 ≤ n) (h2kdm : 2 * k * d * m ≤ n) :
    (char2RankSketchProtocol eF h2dm2 h2kdm).IsSilentP3 :=
  fun _ => NOFDetTree.ofSimultaneous_silent _ _

/-- Attach the estimator's independent public coins without changing the sketch tree. -/
noncomputable def char2RankSketchWithCoins {R : Type} [Fintype R] {n k d m : ℕ}
    (probR : ProbDist R) (eF : F ≃ (Fin d → Bool))
    (h2dm2 : 2 * d * m * m + 1 ≤ n) (h2kdm : 2 * k * d * m ≤ n) :
    NOFRandProtocol n (k * (d * m) + k * (d * m)) where
  R := R
  probR := probR
  tree := fun _ => (char2RankSketchProtocol eF h2dm2 h2kdm).tree ()
  decide := fun _ _ _ _ => false

/-- Exact transcript distribution of `char2RankSketchProtocol` on embedded `(A, B)`:
    uniform on a support of size `|F|^{k * (m + rank(A + B))}`.
    In particular:
    - If `rank(A + B) = m`, `p_t = 1 / N` for all `t`.
    - If `rank(A + B) = m - 1`, `p_t ∈ {0, |F|^k / N}` for all `t`. -/
theorem char2RankSketch_leaf_law {n k d m : ℕ} (eF : F ≃ (Fin d → Bool))
    (hd : 0 < d) (hm : 1 ≤ m)
    (h2dm2 : 2 * d * m * m + 1 ≤ n) (h2kdm : 2 * k * d * m ≤ n)
    (A B : Matrix (Fin m) (Fin m) F) :
    let prot := char2RankSketchProtocol eF h2dm2 h2kdm
    let x := embedMatA eF hd hm h2dm2 A
    let y := embedMatB eF hd hm h2dm2 B
    let N : ℝ := (Fintype.card (Fin (k * (d * m) + k * (d * m)) → Bool) : ℝ)
    ((A + B).rank = m → ∀ t, prot.pLeaf x y () t = 1 / N) ∧
    ((A + B).rank = m - 1 → ∀ t, prot.pLeaf x y () t = 0 ∨
      prot.pLeaf x y () t = ((Fintype.card F : ℝ) ^ k) / N) := by
  classical
  dsimp only
  let prot := char2RankSketchProtocol eF h2dm2 h2kdm
  let x := embedMatA eF hd hm h2dm2 A
  let y := embedMatB eF hd hm h2dm2 B
  let c₁ := k * (d * m)
  let N : ℝ := (Fintype.card (Fin (c₁ + c₁) → Bool) : ℝ)
  have hcardF : Fintype.card F = 2 ^ d := by
    rw [Fintype.card_congr eF]; simp [Fintype.card_fun, Fintype.card_bool]
  have hN_eq : N = (Fintype.card F : ℝ) ^ (2 * k * m) := by
    dsimp [N, c₁]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hcardF, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_mul]
    congr 1; ring
  -- Lemma 5 for one copy
  obtain ⟨W, hW_card, hW_pmf⟩ := characteristic_two_rank_sketch_distribution hm A B
  -- Equivalence from transcript space `Fin (c₁ + c₁) → Bool` to `Fin k → (Fin m → F) × (Fin m → F)`
  let eOut : (Fin (c₁ + c₁) → Bool) ≃ (Fin k → (Fin m → F) × (Fin m → F)) :=
    { toFun := fun t j =>
        (bitsEquivCopies eF (fun i => t (Fin.natAdd c₁ i)) j,
         bitsEquivCopies eF (fun i => t (Fin.castAdd c₁ i)) j)
      invFun := fun f =>
        Fin.append ((bitsEquivCopies eF).symm fun j => (f j).2)
                   ((bitsEquivCopies eF).symm fun j => (f j).1)
      left_inv := fun t => by
        ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [Fin.append_left]
          exact congrFun ((bitsEquivCopies eF).symm_apply_apply (fun i => t (Fin.castAdd c₁ i))) a
        · simp only [Fin.append_right]
          exact congrFun ((bitsEquivCopies eF).symm_apply_apply (fun i => t (Fin.natAdd c₁ i))) b
      right_inv := fun f => by
        funext j; apply Prod.ext
        · dsimp only
          have hR : (fun i : Fin c₁ =>
              Fin.append ((bitsEquivCopies eF).symm fun j => (f j).2)
                         ((bitsEquivCopies eF).symm fun j => (f j).1) (Fin.natAdd c₁ i)) =
              (bitsEquivCopies eF).symm fun j => (f j).1 := by
            ext i; exact Fin.append_right _ _ i
          rw [hR, Equiv.apply_symm_apply]
        · dsimp only
          have hL : (fun i : Fin c₁ =>
              Fin.append ((bitsEquivCopies eF).symm fun j => (f j).2)
                         ((bitsEquivCopies eF).symm fun j => (f j).1) (Fin.castAdd c₁ i)) =
              (bitsEquivCopies eF).symm fun j => (f j).2 := by
            ext i; exact Fin.append_left _ _ i
          rw [hL, Equiv.apply_symm_apply] }
  -- Show `prot.pLeaf x y () t = ∏ j : Fin k, (if eOut t j ∈ W then 1 / |W| else 0)`
  have hpmf_prod : ∀ t : Fin (c₁ + c₁) → Bool,
      prot.pLeaf x y () t =
        ∏ j : Fin k, if eOut t j ∈ W then 1 / (Nat.card W : ℝ) else 0 := by
    intro t
    -- Split `z : Fin n → Bool` into first `2kdm` bits and remaining `n - 2kdm` bits
    let eZ : (Fin n → Bool) ≃ ((Fin (2 * k * d * m) → Bool) × (Fin (n - 2 * k * d * m) → Bool)) :=
      { toFun := fun z =>
          (fun i => z ⟨i.1, lt_of_lt_of_le i.2 h2kdm⟩,
           fun i => z ⟨2 * k * d * m + i.1, by omega⟩)
        invFun := fun p i =>
          if h : i.1 < 2 * k * d * m then p.1 ⟨i.1, h⟩
          else p.2 ⟨i.1 - 2 * k * d * m, by omega⟩
        left_inv := fun z => by
          ext i; dsimp only; split_ifs with h
          · rfl
          · congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨p₁, p₂⟩ => by
          apply Prod.ext
          · ext i; simp [i.2]
          · ext i; simp [show ¬(2 * k * d * m + i.1 < 2 * k * d * m) by omega] }
    have hcardZ : (Fintype.card (Fin n → Bool) : ℝ) =
        (Fintype.card (Fin (2 * k * d * m) → Bool) : ℝ) *
        (Fintype.card (Fin (n - 2 * k * d * m) → Bool) : ℝ) := by
      rw [Fintype.card_congr eZ, Fintype.card_prod, Nat.cast_mul]
    -- Evaluate `prot.pLeaf x y () t`
    unfold NOFRandProtocol.pLeaf ProbDist.map ProbDist.uniform
    dsimp only [prot, char2RankSketchProtocol]
    rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type]
    have htr_eq : ∀ p₁ p₂,
        ((NOFDetTree.ofSimultaneous
            (fun y' z => (bitsEquivCopies eF).symm fun j =>
              (decodeMat eF (d * m * m)
                (by have h2 : 2 * d * m * m = d * m * m + d * m * m := by ring
                    omega) y').mulVecLin
                ((bitsEquivUV eF fun i => z ⟨i.1, lt_of_lt_of_le i.2 h2kdm⟩) j).1 +
                ((bitsEquivUV eF fun i => z ⟨i.1, lt_of_lt_of_le i.2 h2kdm⟩) j).2)
            (fun x' z => (bitsEquivCopies eF).symm fun j =>
              (decodeMat eF 0
                (by have h2 : 2 * d * m * m = d * m * m + d * m * m := by ring
                    omega) x').mulVecLin
                ((bitsEquivUV eF fun i => z ⟨i.1, lt_of_lt_of_le i.2 h2kdm⟩) j).1 +
                ((bitsEquivUV eF fun i => z ⟨i.1, lt_of_lt_of_le i.2 h2kdm⟩) j).2)).transcript
          x y (eZ.symm (p₁, p₂)) = t) ↔
        ∀ j : Fin k,
          (A.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2,
           B.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2) = eOut t j := by
      intro p₁ p₂
      rw [← NOFDetTree.runSplit_diag, NOFDetTree.ofSimultaneous_runSplit]
      have hprefix : (fun i : Fin (2 * k * d * m) =>
          (eZ.symm (p₁, p₂)) ⟨i.1, lt_of_lt_of_le i.2 h2kdm⟩) = p₁ := by
        ext i; simp [eZ, i.2]
      rw [hprefix, decodeMat_embedMatA, decodeMat_embedMatB]
      rw [← eOut.apply_eq_iff_eq, funext_iff]
      refine forall_congr' fun j => ?_
      have hlhs : eOut (Fin.append
          ((bitsEquivCopies eF).symm fun j => B.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2)
          ((bitsEquivCopies eF).symm fun j => A.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2)) j =
          (A.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2,
           B.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2) := by
        dsimp only [eOut, Equiv.coe_fn_mk]
        have h1 : (fun i : Fin c₁ => Fin.append
            ((bitsEquivCopies eF).symm fun j => B.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2)
            ((bitsEquivCopies eF).symm fun j => A.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2)
            (Fin.natAdd c₁ i)) =
            (bitsEquivCopies eF).symm fun j => A.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2 := by
          ext i; exact Fin.append_right _ _ i
        have h2 : (fun i : Fin c₁ => Fin.append
            ((bitsEquivCopies eF).symm fun j => B.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2)
            ((bitsEquivCopies eF).symm fun j => A.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2)
            (Fin.castAdd c₁ i)) =
            (bitsEquivCopies eF).symm fun j => B.mulVecLin ((bitsEquivUV eF p₁) j).1 + ((bitsEquivUV eF p₁) j).2 := by
          ext i; exact Fin.append_left _ _ i
        rw [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hlhs]
    simp_rw [htr_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, mul_comm, hcardZ, ← Equiv.sum_comp (bitsEquivUV eF).symm]
    simp only [Equiv.apply_symm_apply]
    have hcardUV : (Fintype.card (Fin (2 * k * d * m) → Bool) : ℝ) =
        ∏ _j : Fin k, (Fintype.card ((Fin m → F) × (Fin m → F)) : ℝ) := by
      rw [Fintype.card_congr (bitsEquivUV eF), Fintype.card_fun, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    have hrem_ne : (Fintype.card (Fin (n - 2 * k * d * m) → Bool) : ℝ) ≠ 0 := by positivity
    have hsum_simp :
        (∑ uv : Fin k → (Fin m → F) × (Fin m → F),
          if ∀ j : Fin k, (A.mulVecLin (uv j).1 + (uv j).2, B.mulVecLin (uv j).1 + (uv j).2) = eOut t j
          then 1 / ((Fintype.card (Fin (2 * k * d * m) → Bool) : ℝ) *
            (Fintype.card (Fin (n - 2 * k * d * m) → Bool) : ℝ)) else 0) *
          (Fintype.card (Fin (n - 2 * k * d * m) → Bool) : ℝ) =
        ∑ uv : Fin k → (Fin m → F) × (Fin m → F),
          ∏ j : Fin k,
            if (A.mulVecLin (uv j).1 + (uv j).2, B.mulVecLin (uv j).1 + (uv j).2) = eOut t j
            then 1 / (Fintype.card ((Fin m → F) × (Fin m → F)) : ℝ) else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun uv _ => ?_
      by_cases hall : ∀ j : Fin k, (A.mulVecLin (uv j).1 + (uv j).2, B.mulVecLin (uv j).1 + (uv j).2) = eOut t j
      · rw [if_pos hall, hcardUV]
        have hprod1 : ∏ j : Fin k,
            (if (A.mulVecLin (uv j).1 + (uv j).2, B.mulVecLin (uv j).1 + (uv j).2) = eOut t j
             then 1 / (Fintype.card ((Fin m → F) × (Fin m → F)) : ℝ) else 0) =
            1 / ∏ _j : Fin k, (Fintype.card ((Fin m → F) × (Fin m → F)) : ℝ) := by
          rw [Finset.prod_congr rfl (fun j _ => if_pos (hall j)), Finset.prod_div_distrib,
            Finset.prod_const_one]
        rw [hprod1]
        have hne1 : (∏ _j : Fin k, (Fintype.card ((Fin m → F) × (Fin m → F)) : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
        field_simp [hrem_ne, hne1]
      · rw [if_neg hall, zero_mul]
        push_neg at hall
        obtain ⟨j₀, hj₀⟩ := hall
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
    rw [hsum_simp]
    have hpi := Finset.sum_prod_piFinset (Finset.univ : Finset ((Fin m → F) × (Fin m → F)))
      (fun (j : Fin k) (uv : (Fin m → F) × (Fin m → F)) =>
        if (A.mulVecLin uv.1 + uv.2, B.mulVecLin uv.1 + uv.2) = eOut t j
        then 1 / (Fintype.card ((Fin m → F) × (Fin m → F)) : ℝ) else 0)
    simp only [Fintype.piFinset_univ] at hpi
    rw [hpi]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hw := hW_pmf (eOut t j)
    unfold ProbDist.map ProbDist.uniform at hw
    dsimp only at hw
    rw [← hw]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : (A.mulVecLin a.1 + a.2, B.mulVecLin a.1 + a.2) = eOut t j <;> simp [h]
  -- Now specialize to rank m and rank m - 1
  constructor
  · intro hrank t
    have hW_full : Nat.card W = Fintype.card ((Fin m → F) × (Fin m → F)) := by
      rw [hW_card, hrank, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    have hW_top : ∀ w : (Fin m → F) × (Fin m → F), w ∈ W := by
      -- Since `Nat.card W = Fintype.card ((Fin m → F) × (Fin m → F))`, `W = ⊤`
      have hcard_eq : Fintype.card W = Fintype.card ((Fin m → F) × (Fin m → F)) := by
        rw [← Nat.card_eq_fintype_card]; exact hW_full
      have hsub : (Finset.univ.filter fun w : (Fin m → F) × (Fin m → F) => w ∈ W) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [← Fintype.card_subtype]; exact hcard_eq
      intro w
      have hw : w ∈ Finset.univ.filter (fun w : (Fin m → F) × (Fin m → F) => w ∈ W) := by
        rw [hsub]; exact Finset.mem_univ w
      exact (Finset.mem_filter.mp hw).2
    rw [hpmf_prod t]
    have h1 : ∏ j : Fin k, (if eOut t j ∈ W then 1 / (Nat.card W : ℝ) else 0) =
        1 / ((Nat.card W : ℝ) ^ k) := by
      rw [Finset.prod_congr rfl (fun j _ => if_pos (hW_top (eOut t j))), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, one_div_pow]
    rw [h1, hW_card, hrank]
    change 1 / ((Fintype.card F ^ (m + m) : ℕ) : ℝ) ^ k = 1 / N
    rw [hN_eq]
    simp only [Nat.cast_pow, ← pow_mul]
    congr 2; ring
  · intro hrank t
    rw [hpmf_prod t]
    by_cases hall : ∀ j : Fin k, eOut t j ∈ W
    · right
      have h1 : ∏ j : Fin k, (if eOut t j ∈ W then 1 / (Nat.card W : ℝ) else 0) =
          1 / ((Nat.card W : ℝ) ^ k) := by
        rw [Finset.prod_congr rfl (fun j _ => if_pos (hall j)), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, one_div_pow]
      rw [h1, hW_card, hrank]
      change 1 / ((Fintype.card F ^ (m + (m - 1)) : ℕ) : ℝ) ^ k = ((Fintype.card F : ℝ) ^ k) / N
      rw [hN_eq]
      simp only [Nat.cast_pow, ← pow_mul]
      have hposF : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hexp : (m + (m - 1)) * k + k = 2 * k * m := by
        have h1' : m + (m - 1) + 1 = 2 * m := by omega
        calc (m + (m - 1)) * k + k = (m + (m - 1) + 1) * k := by ring
          _ = (2 * m) * k := by rw [h1']
          _ = 2 * k * m := by ring
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
      rw [mul_comm ((Fintype.card F : ℝ) ^ k), ← pow_add, hexp]
    · left
      push_neg at hall
      obtain ⟨j₀, hj₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)

/-- Construct the `(2kdm + s)`-bit two-party rank-testing protocol from any `s`-bit auxiliary
    randomized estimator `A_est` for the rank sketch, with one-sided error `≤ max(1/τ, βτ / |F|^k)`. -/
theorem char2RankSketch_reduction {R : Type} [Fintype R] {n k d m s : ℕ}
    (probR : ProbDist R) (eF : F ≃ (Fin d → Bool))
    (hd : 0 < d) (hm : 1 ≤ m)
    (h2dm2 : 2 * d * m * m + 1 ≤ n) (h2kdm : 2 * k * d * m ≤ n)
    {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ)
    (A_est : AuxEstimator (char2RankSketchWithCoins probR eF h2dm2 h2kdm) s)
    (hbound : UniformSingletonBound (char2RankSketchWithCoins probR eF h2dm2 h2kdm) A_est β) :
    ∃ P : TwoPartyRandProtocol (Matrix (Fin m) (Fin m) F) (Matrix (Fin m) (Fin m) F) Bool
        ((k * (d * m) + k * (d * m)) + s),
      SolvesRankPromise (m - 1) (max (1 / τ) (β * τ / (Fintype.card F : ℝ) ^ k)) P := by
  classical
  let prot := char2RankSketchProtocol eF h2dm2 h2kdm
  let c₁ := k * (d * m)
  let N : ℝ := (Fintype.card (Fin (c₁ + c₁) → Bool) : ℝ)
  let fA : (Fin n → Bool) → Matrix (Fin m) (Fin m) F → Fin c₁ → Bool := fun z A =>
    let uv := bitsEquivUV eF (fun i => z ⟨i.1, lt_of_lt_of_le i.2 h2kdm⟩)
    (bitsEquivCopies eF).symm fun j => A.mulVecLin (uv j).1 + (uv j).2
  let fB : (Fin n → Bool) → Matrix (Fin m) (Fin m) F → Fin c₁ → Bool := fun z B =>
    let uv := bitsEquivUV eF (fun i => z ⟨i.1, lt_of_lt_of_le i.2 h2kdm⟩)
    (bitsEquivCopies eF).symm fun j => B.mulVecLin (uv j).1 + (uv j).2
  -- Note order in `prot.tree ()`: P1 sends `fB z B` (first `c₁` bits), P2 sends `fA z A` (second `c₁` bits)
  let tree1 : (Fin n → Bool) → TwoPartyDetTree (Matrix (Fin m) (Fin m) F) (Matrix (Fin m) (Fin m) F) (c₁ + c₁) :=
    fun z => (TwoPartyDetTree.ofBob (fB z)).bind (fun _ => TwoPartyDetTree.ofAlice (fA z))
  have htree1_tr : ∀ z A B,
      (tree1 z).transcript A B =
        (prot.tree ()).transcript (embedMatA eF hd hm h2dm2 A) (embedMatB eF hd hm h2dm2 B) z := by
    intro z A B
    dsimp only [tree1, prot, char2RankSketchProtocol]
    rw [TwoPartyDetTree.bind_transcript, TwoPartyDetTree.ofBob_transcript,
      TwoPartyDetTree.ofAlice_transcript, ← NOFDetTree.runSplit_diag,
      NOFDetTree.ofSimultaneous_runSplit, decodeMat_embedMatA, decodeMat_embedMatB]
  let P : TwoPartyRandProtocol (Matrix (Fin m) (Fin m) F) (Matrix (Fin m) (Fin m) F) Bool ((c₁ + c₁) + s) :=
    { R := (Fin n → Bool) × R
      probR := (ProbDist.uniform : ProbDist (Fin n → Bool)).prod probR
      tree := fun zr =>
        (tree1 zr.1).bind fun t =>
          (A_est.proto zr.2 t).comap (embedMatA eF hd hm h2dm2) (embedMatB eF hd hm h2dm2)
      output := fun zr τ_full =>
        let t : Fin (c₁ + c₁) → Bool := fun i => τ_full (Fin.castAdd s i)
        let τ_est : Fin s → Bool := fun i => τ_full (Fin.natAdd (c₁ + c₁) i)
        decide (A_est.q zr.2 t τ_est ≤ τ / N) }
  refine ⟨P, fun A B => ?_⟩
  let x := embedMatA eF hd hm h2dm2 A
  let y := embedMatB eF hd hm h2dm2 B
  have hout (z : Fin n → Bool) (r : R) :
      P.output (z, r) ((P.tree (z, r)).transcript A B) =
        decide (A_est.qVal x y r ((prot.tree ()).transcript x y z) ≤ τ / N) := by
    dsimp only [P, AuxEstimator.qVal, x, y]
    rw [TwoPartyDetTree.bind_transcript, TwoPartyDetTree.comap_transcript, htree1_tr]
    let t0 := (prot.tree ()).transcript (embedMatA eF hd hm h2dm2 A) (embedMatB eF hd hm h2dm2 B) z
    have h1 : (fun i : Fin (c₁ + c₁) =>
        Fin.append t0
          ((A_est.proto r t0).transcript (embedMatA eF hd hm h2dm2 A) (embedMatB eF hd hm h2dm2 B))
          (Fin.castAdd s i)) = t0 := by
      ext i; exact Fin.append_left _ _ i
    have h2 : (fun i : Fin s =>
        Fin.append t0
          ((A_est.proto r t0).transcript (embedMatA eF hd hm h2dm2 A) (embedMatB eF hd hm h2dm2 B))
          (Fin.natAdd (c₁ + c₁) i)) =
        (A_est.proto r t0).transcript (embedMatA eF hd hm h2dm2 A) (embedMatB eF hd hm h2dm2 B) := by
      ext i; exact Fin.append_right _ _ i
    change decide (A_est.q r
      (fun i : Fin (c₁ + c₁) => Fin.append t0
        ((A_est.proto r t0).transcript (embedMatA eF hd hm h2dm2 A) (embedMatB eF hd hm h2dm2 B))
        (Fin.castAdd s i))
      (fun i : Fin s => Fin.append t0
        ((A_est.proto r t0).transcript (embedMatA eF hd hm h2dm2 A) (embedMatB eF hd hm h2dm2 B))
        (Fin.natAdd (c₁ + c₁) i)) ≤ τ / N) =
      decide (A_est.q r t0
        ((A_est.proto r t0).transcript (embedMatA eF hd hm h2dm2 A) (embedMatB eF hd hm h2dm2 B)) ≤ τ / N)
    rw [h1, h2]
  let P_leaf : ProbDist (Fin (c₁ + c₁) → Bool) :=
    (ProbDist.uniform : ProbDist (Fin n → Bool)).map fun z => (prot.tree ()).transcript x y z
  have hpush (g : (Fin (c₁ + c₁) → Bool) → ℝ) :
      ∑ z : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf z *
        g ((prot.tree ()).transcript x y z) =
      ∑ t : Fin (c₁ + c₁) → Bool, P_leaf.pmf t * g t := by
    unfold P_leaf ProbDist.map
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single ((prot.tree ()).transcript x y z)]
    · simp
    · intro t _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have herr (loss : Bool → ℝ) :
      ∑ zr : P.R, P.probR.pmf zr * loss (P.output zr ((P.tree zr).transcript A B)) =
      ∑ r : R, probR.pmf r * ∑ t, P_leaf.pmf t *
        loss (decide (A_est.qVal x y r t ≤ τ / N)) := by
    change (∑ zr : (Fin n → Bool) × R, _ * _) = _
    rw [Fintype.sum_prod_type]
    simp_rw [hout]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hpush (fun t => loss (decide (A_est.qVal x y r t ≤ τ / N))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by dsimp [P, ProbDist.prod]; ring
  have hlaw := char2RankSketch_leaf_law eF hd hm h2dm2 h2kdm A B
  constructor
  · intro hrank
    rw [herr (fun output => if output = true then (0 : ℝ) else 1)]
    have hloss (r : R) (t : Fin (c₁ + c₁) → Bool) :
        (if decide (A_est.qVal x y r t ≤ τ / N) = true then (0 : ℝ) else 1) =
        (if A_est.qVal x y r t > τ / N then (1 : ℝ) else 0) := by
      by_cases h : A_est.qVal x y r t ≤ τ / N
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    simp_rw [hloss, show ∀ t, P_leaf.pmf t = 1 / N from hlaw.1 hrank]
    have hle := one_sided_markov_full_rank probR
      (fun r t => A_est.qVal x y r t) (fun r t => A_est.q_nonneg r t _)
      (fun r => A_est.subprob r x y) hτ
    exact hle.trans (le_max_left _ _)
  · intro hrank
    rw [herr (fun output => if output = false then (0 : ℝ) else 1)]
    have hloss (r : R) (t : Fin (c₁ + c₁) → Bool) :
        (if decide (A_est.qVal x y r t ≤ τ / N) = false then (0 : ℝ) else 1) =
        (if A_est.qVal x y r t ≤ τ / N then (1 : ℝ) else 0) := by
      by_cases h : A_est.qVal x y r t ≤ τ / N <;> simp [h]
    simp_rw [hloss]
    have hratio : ∑ r : R, ENNReal.ofReal (probR.pmf r) *
        ∑ t : Fin (c₁ + c₁) → Bool, sqDivENN (P_leaf.pmf t) (A_est.qVal x y r t) ≤
          ENNReal.ofReal β :=
      hbound x y (embedMat_singleton eF hd hm h2dm2 A B)
    have hle := one_sided_markov_deficient_rank probR P_leaf
      (fun r t => A_est.qVal x y r t) (fun r t => A_est.q_nonneg r t _)
      (J := (Fintype.card F : ℝ) ^ k) (by positivity) hβ hτ (hlaw.2 hrank) hratio
    exact hle.trans (le_max_right _ _)

end GenericChar2Sketch

/-! ### Theorem 3(1): Pure `F₂` `k`-copy linear-sketch barrier -/

/-- Monotonicity of `SolvesRankPromise` in the error parameter. -/
private theorem solvesRankPromise_mono {F : Type} [Field F] [Fintype F] {m c r₀ : ℕ}
    {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂)
    {P : TwoPartyRandProtocol (Matrix (Fin m) (Fin m) F) (Matrix (Fin m) (Fin m) F) Bool c}
    (hP : SolvesRankPromise r₀ ε₁ P) : SolvesRankPromise r₀ ε₂ P :=
  fun A B => ⟨fun hm => ((hP A B).1 hm).trans h, fun hr => ((hP A B).2 hr).trans h⟩

/-- Bijection `ZMod 2 ≃ (Fin 1 → Bool)`. -/
private def zmod2EquivBit : ZMod 2 ≃ (Fin 1 → Bool) where
  toFun := fun x _ => zmod2ToBool x
  invFun := fun v => boolToZMod2 (v 0)
  left_inv := fun x => boolToZMod2_zmod2ToBool x
  right_inv := fun v => by ext i; fin_cases i; exact zmod2ToBool_boolToZMod2 (v 0)

/-- The coordinates of a binary vector-space basis of the extension field. -/
noncomputable def galoisFieldBinaryCoordinates (d : ℕ) (hd : d ≠ 0) :
    GaloisField 2 d ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
  (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 d) (GaloisField.finrank 2 hd)).equivFun

/-- Encode binary basis coordinates using the ordinary Boolean representation of `ZMod 2`. -/
noncomputable def galoisFieldBinaryEncoding (d : ℕ) (hd : d ≠ 0) :
    GaloisField 2 d ≃ (Fin d → Bool) :=
  (galoisFieldBinaryCoordinates d hd).toEquiv.trans <|
    Equiv.piCongrRight fun _ =>
      { toFun := zmod2ToBool
        invFun := boolToZMod2
        left_inv := boolToZMod2_zmod2ToBool
        right_inv := zmod2ToBool_boolToZMod2 }

/-- Reading each Boolean coordinate back gives the coordinates of the binary basis. -/
theorem galoisFieldBinaryEncoding_coordinates (d : ℕ) (hd : d ≠ 0)
    (x : GaloisField 2 d) :
    (fun i => boolToZMod2 (galoisFieldBinaryEncoding d hd x i)) =
      galoisFieldBinaryCoordinates d hd x :=
  funext fun _ => boolToZMod2_zmod2ToBool _

/-- The single-copy binary-basis protocol has the stated density jump at every degree `d ≥ 3`. -/
theorem f2d_single_copy_density_jump {d n : ℕ} [Fintype (GaloisField 2 d)]
    (hd : 3 ≤ d) (hn : 8 * d + 1 ≤ n) :
    let m := Nat.sqrt ((n - 1) / (2 * d))
    have hsiz := f2d_sketch_sizing hd hn
    let encoding := galoisFieldBinaryEncoding d (by omega)
    let prot := char2RankSketchProtocol encoding (k := 1) (m := m)
      (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
    ∀ A B : Matrix (Fin m) (Fin m) (GaloisField 2 d),
      let x := embedMatA encoding (by omega) (by have := hsiz.1; omega) hsiz.2.1 A
      let y := embedMatB encoding (by omega) (by have := hsiz.1; omega) hsiz.2.1 B
      let N : ℝ := (Fintype.card (Fin (1 * (d * m) + 1 * (d * m)) → Bool) : ℝ)
      ((A + B).rank = m → ∀ t, prot.pLeaf x y () t = 1 / N) ∧
      ((A + B).rank = m - 1 → ∀ t, prot.pLeaf x y () t = 0 ∨
        prot.pLeaf x y () t = (2 : ℝ) ^ d / N) := by
  intro m hsiz encoding prot A B x y N
  have hcard : (Fintype.card (GaloisField 2 d) : ℝ) = (2 : ℝ) ^ d := by
    exact_mod_cast (show Fintype.card (GaloisField 2 d) = 2 ^ d from
      (Nat.card_eq_fintype_card.symm).trans (GaloisField.card 2 d (by omega)))
  have h := char2RankSketch_leaf_law (k := 1) encoding (by omega)
    (by have := hsiz.1; omega) (by simpa [mul_one] using hsiz.2.1)
    (by simpa [mul_one] using hsiz.2.2) A B
  refine ⟨h.1, fun hrank t => ?_⟩
  rcases h.2 hrank t with hzero | heq
  · exact Or.inl hzero
  · right
    rw [pow_one, hcard] at heq
    exact heq

/-- Apply the cited rank lower bound once the one-sided error threshold clears it. -/
private theorem f2_rank_bound_of_threshold (hSS : SherstovStorozhenkoRankLB)
    {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 3 ≤ k) :
    ∀ (n s : ℕ) (hn : 2 * k * k + 1 ≤ n) (τ : ℝ), 0 < τ →
    let m := Nat.sqrt ((n - 1) / 2)
    max (1 / τ) (β * τ / (2 : ℝ) ^ k) ≤ (1 / 2 : ℝ) - (1 / 4 : ℝ) * (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3) →
    ∀ (R : Type) [Fintype R] (probR : ProbDist R),
    have hsiz := f2_sketch_sizing hk hn
    let prot := char2RankSketchWithCoins probR zmod2EquivBit
      (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
    ∀ (A_est : AuxEstimator prot s),
      UniformSingletonBound prot A_est β →
      hSS.c₀ * (1 + ((m - 1 : ℕ) : ℝ) ^ 2) ≤ ((k * (1 * m) + k * (1 * m) + s : ℕ) : ℝ) := by
  have hlog2_2 : log2 (Fintype.card (ZMod 2) : ℝ) = 1 := by
    unfold log2; rw [ZMod.card]; norm_num
  intro n s hn τ hτ m herr_le R instR probR hsiz prot A_est hbound
  have hm1 : 1 ≤ m := by have := hsiz.1; omega
  obtain ⟨P, hP⟩ := char2RankSketch_reduction probR zmod2EquivBit (by norm_num) hm1
    (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
    hβ hτ A_est hbound
  have hP' : SolvesRankPromise (m - 1)
      ((1 / 2 : ℝ) - (1 / 4 : ℝ) * ((Fintype.card (ZMod 2) : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3))) P := by
    refine solvesRankPromise_mono ?_ hP
    simpa only [ZMod.card, Nat.cast_ofNat] using herr_le
  have hlb := hSS.lower_bound (ZMod 2) m (m - 1) ((k * (1 * m) + k * (1 * m)) + s) (by omega) P hP'
  rwa [hlog2_2, mul_one] at hlb

set_option maxHeartbeats 400000 in
/-- **Theorem 3(1) (Pure `F₂` `k`-copy Simultaneous Linear-Sketch Barrier).**
    Conditional on Lemma 2 (`hSS : SherstovStorozhenkoRankLB`):
    - For any `β ≥ 1` and `k ≥ 3` with `2^k > 4β`, for all `n ≥ 2k² + 1` and
      `m = ⌊√((n - 1)/2)⌋`, the deterministic silent-output-player `F₂`-linear sketch
      `Π_rk` of cost `2km` achieves worst-case rank-testing error `≤ √(β / 2^k) < 1/2`
      at balanced threshold `τ* = √(2^k / β)` (and `≤ 5/18 < 1/3` for `k = 4, β = 10/9, τ = 4`),
      clearing Lemma 2 and forcing `2km + s ≥ c₀ (1 + (m - 1)²)` and hence `s = Ω(n)` for all
      sufficiently large `n` (and for ALL `n ≥ 2k² + 1` whenever `2^k > 9β`, as well as all
      `n ≥ 33` when `(k, β) = (3, 10/9)` or `(4, 2)`). -/
theorem f2_multicopy_rank_barrier (hSS : SherstovStorozhenkoRankLB)
    {β : ℝ} (hβ : 1 ≤ β) {k : ℕ} (hk : 3 ≤ k) (h4β : 4 * β < (2 : ℝ) ^ k) :
    -- (a) General balanced-threshold error bound & asymptotic `s = Ω(n)`
    (∃ N₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (n s : ℕ) (hn : max (2 * k * k + 1) N₀ ≤ n),
        ∀ (R : Type) [Fintype R] (probR : ProbDist R),
        let m := Nat.sqrt ((n - 1) / 2)
        have hsiz := f2_sketch_sizing hk (le_trans (le_max_left _ _) hn)
        let prot := char2RankSketchWithCoins probR zmod2EquivBit
          (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
        ∀ (A_est : AuxEstimator prot s),
          UniformSingletonBound prot A_est β →
          hSS.c₀ * (1 + ((m - 1 : ℕ) : ℝ) ^ 2) ≤ ((k * (1 * m) + k * (1 * m) + s : ℕ) : ℝ) ∧
          κ * (n : ℝ) ≤ (s : ℝ)) ∧
    -- (b) Whenever `2^k > 9β` (forcing `k ≥ 4`), Lemma 2 clears for ALL `n ≥ 2k² + 1` with `τ = 3`
    ((9 * β < (2 : ℝ) ^ k) →
      ∀ (n s : ℕ) (hn : 2 * k * k + 1 ≤ n),
        ∀ (R : Type) [Fintype R] (probR : ProbDist R),
        let m := Nat.sqrt ((n - 1) / 2)
        have hsiz := f2_sketch_sizing hk hn
        let prot := char2RankSketchWithCoins probR zmod2EquivBit
          (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
        ∀ (A_est : AuxEstimator prot s),
          UniformSingletonBound prot A_est β →
          hSS.c₀ * (1 + ((m - 1 : ℕ) : ℝ) ^ 2) ≤ ((k * (1 * m) + k * (1 * m) + s : ℕ) : ℝ)) := by
  have hclear := f2_rank_bound_of_threshold hSS (by linarith : 0 ≤ β) hk
  constructor
  · -- Part (a): balanced threshold τ* = √(2^k / β), error = √(β / 2^k) < 1/2
    let errB : ℝ := Real.sqrt (β / (2 : ℝ) ^ k)
    have herrB_lt : errB < 1 / 2 := by
      dsimp [errB]
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_lt_sqrt (by positivity)
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hgap : 0 < 1 / 2 - errB := by linarith
    -- Choose m₀ large enough that (1/4) * 2^{-(m₀-1)/3} ≤ 1/2 - errB AND
    -- c₀ * (m₀ - 1)^2 ≥ 4 * k * m₀ (so s ≥ (c₀ / 2) * (m - 1)^2 ≥ κ * n!)
    let m₁ : ℕ := Nat.ceil (3 * Real.log (1 / (4 * (1 / 2 - errB))) / Real.log 2) + 2
    let m₂ : ℕ := Nat.ceil (8 * (k : ℝ) / hSS.c₀) + 4
    let m₀ : ℕ := max 4 (max m₁ m₂)
    let N₀ : ℕ := 2 * m₀ * m₀ + 1
    let κ : ℝ := hSS.c₀ / 12
    refine ⟨N₀, κ, by dsimp [κ]; linarith [hSS.hc₀], ?_⟩
    intro n s hn R instR probR m hsiz prot A_est hbound
    have hm_ge_m₀ : m₀ ≤ m := Nat.le_sqrt.mpr (by
      have : N₀ ≤ n := le_trans (le_max_right _ _) hn
      dsimp [N₀] at this
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : m₀ * m₀ * 2 = 2 * m₀ * m₀ := by ring
      omega)
    have hm_ge_4 : 4 ≤ m := le_trans (le_max_left _ _) hm_ge_m₀
    have hm_ge_m1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge_m₀
    have hm_ge_m2 : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge_m₀
    let τ : ℝ := Real.sqrt ((2 : ℝ) ^ k / β)
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
    have hmax_eq : max (1 / τ) (β * τ / (2 : ℝ) ^ k) = errB := by
      have h1 : 1 / τ = errB := by
        dsimp [τ, errB]
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), one_div_div]
      have h2 : β * τ / (2 : ℝ) ^ k = errB := by
        dsimp [τ, errB]
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
        have hsβ : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt (by linarith)
        have hs2 : Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
          Real.mul_self_sqrt (by positivity)
        have hne1 : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have hne2 : Real.sqrt ((2 : ℝ) ^ k) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hne1, hne2]
        nlinarith [hsβ, hs2]
      rw [h1, h2, max_self]
    have htail : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3) ≤ 1 / 2 - errB := by
      have hm_sub : 3 * Real.log (1 / (4 * (1 / 2 - errB))) / Real.log 2 ≤ ((m - 1 : ℕ) : ℝ) := by
        have h1 : (Nat.ceil (3 * Real.log (1 / (4 * (1 / 2 - errB))) / Real.log 2) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show Nat.ceil _ ≤ m - 1 by dsimp [m₁] at hm_ge_m1; omega)
        exact (Nat.le_ceil _).trans h1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_le : Real.log (1 / (4 * (1 / 2 - errB))) ≤ (((m - 1 : ℕ) : ℝ) / 3) * Real.log 2 := by
        have hdiv : Real.log (1 / (4 * (1 / 2 - errB))) / Real.log 2 ≤ ((m - 1 : ℕ) : ℝ) / 3 := by
          rw [mul_div_assoc] at hm_sub; linarith
        exact (div_le_iff₀ hlog2_pos).mp hdiv
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity)] at hexp
      have h2rpow : (2 : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 3) = Real.exp ((((m - 1 : ℕ) : ℝ) / 3) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [← h2rpow] at hexp
      have hneg : (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3) = ((2 : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 3))⁻¹ := by
        rw [neg_div, Real.rpow_neg (by norm_num)]
      rw [hneg]
      have hpos2 : 0 < (2 : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
      rw [show (1 / 4 : ℝ) * ((2 : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 3))⁻¹ =
          (4 * (2 : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 3))⁻¹ by ring]
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (1 / 2 - errB))).mp hexp
      nlinarith
    have hlb := hclear n s (le_trans (le_max_left _ _) hn) τ hτ_pos (by rw [hmax_eq]; linarith)
      R probR A_est hbound
    refine ⟨hlb, ?_⟩
    -- Deduce κ * n ≤ s from `c₀ * (1 + (m - 1)^2) ≤ 2km + s` and `m ≥ m₂`
    have hm_r : (m : ℝ) ≥ 4 := by exact_mod_cast hm_ge_4
    have hm1_r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
    have hn_le : (n : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 + 1 := by
      have hlt : (n - 1) / 2 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
      have hnat : n ≤ 2 * ((m + 1) * (m + 1)) + 1 := by omega
      have hcast : (n : ℝ) ≤ ((2 * ((m + 1) * (m + 1)) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    -- For m ≥ 4: (m - 1)^2 ≥ (9/16) m^2 and (m + 1)^2 ≤ (25/16) m^2, so n ≤ 4 m^2 and (m-1)^2 ≥ n / 4?
    -- Check: for m ≥ 4: 2*(m+1)^2 + 1 ≤ 2*(25/16) m^2 + (1/16) m^2 = (51/16) m^2 ≤ 4 m^2,
    -- and (m - 1)^2 ≥ (9/16) m^2 ≥ (9/64) n > (1/8) n? Wait: we also subtract 2km!
    -- Since m ≥ m₂ ≥ 8k / c₀ + 4, 2km ≤ (c₀ / 4) * m^2 ≤ (c₀ / 2) * (m - 1)^2!
    -- So s ≥ (c₀ / 2) * (m - 1)^2 ≥ (c₀ / 2) * (9/16) m^2 = (9 c₀ / 32) m^2 ≥ (9 c₀ / 128) n?
    -- Wait: 9/128 < 1/8 = 16/128! Check: (m-1)^2 / (2(m+1)^2 + 1) at m = 4 is 9 / 51 = 3/17 ≈ 0.176,
    -- so (c₀ / 2) * (3/17) = (3/34) c₀ ≈ 0.088 c₀, whereas c₀ / 8 = 0.125 c₀!
    -- Fix: make m₀ ≥ max 10 (max m₁ m₂)! At m ≥ 10: (m-1)^2 ≥ 81/100 m^2, 2(m+1)^2 + 1 ≤ 243/100 m^2 ≤ 3 m^2,
    -- so (c₀ / 2) * (m - 1)^2 ≥ (c₀ / 2) * (81/300) n > (c₀ / 8) n!
    -- Even better: just use `κ = hSS.c₀ / 16`! At m ≥ 4: (c₀ / 2) * (9/64) n = (9/128) c₀ n > (1/16) c₀ n (since 9 > 8)!
    have h2km_le : 2 * (k : ℝ) * (m : ℝ) ≤ (hSS.c₀ / 2) * ((m : ℝ) - 1) ^ 2 := by
      have hm_ge_8k : 8 * (k : ℝ) / hSS.c₀ ≤ (m : ℝ) := by
        have h1 : (Nat.ceil (8 * (k : ℝ) / hSS.c₀) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (show Nat.ceil (8 * (k : ℝ) / hSS.c₀) ≤ m by dsimp [m₂] at hm_ge_m2; omega)
        exact (Nat.le_ceil _).trans h1
      have h8k : 8 * (k : ℝ) ≤ (m : ℝ) * hSS.c₀ := (div_le_iff₀ hSS.hc₀).mp hm_ge_8k
      have hsq : (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) - 1) ^ 2 := by nlinarith
      nlinarith [hSS.hc₀]
    rw [hm1_r] at hlb
    have hcost : ((k * (1 * m) + k * (1 * m) + s : ℕ) : ℝ) = 2 * (k : ℝ) * (m : ℝ) + (s : ℝ) := by
      push_cast; ring
    rw [hcost] at hlb
    have hs_ge : (hSS.c₀ / 2) * ((m : ℝ) - 1) ^ 2 ≤ (s : ℝ) := by nlinarith [hSS.hc₀]
    have hmn : (n : ℝ) ≤ 6 * ((m : ℝ) - 1) ^ 2 := by nlinarith
    dsimp [κ]
    nlinarith [hSS.hc₀]
  · -- Part (b): 9 * β < 2^k forces k ≥ 4 and m ≥ 4, so τ = 3 gives error ≤ 1/3 ≤ 3/8 ≤ Lemma 2
    intro h9β n s hn R instR probR m hsiz prot A_est hbound
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have hk3 : k = 3 := by omega
      subst hk3; norm_num at h9β; linarith
    have hm4 : 4 ≤ m := le_trans hk4 hsiz.1
    have hpow_le : (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3) ≤ 1 / 2 := by
      have hexp : -((m - 1 : ℕ) : ℝ) / 3 ≤ -1 := by
        have : (3 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m - 1 by omega)
        linarith
      calc (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
    have hmax_le : max (1 / (3 : ℝ)) (β * 3 / (2 : ℝ) ^ k) ≤ 1 / 3 := by
      apply max_le le_rfl
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hclear n s hn 3 (by norm_num) (by linarith) R probR A_est hbound

/-- The two printed small-copy cases meet the cited rank threshold for every `n ≥ 33`. -/
theorem f2_two_finite_rank_cases (hSS : SherstovStorozhenkoRankLB)
    {R : Type} [Fintype R] (probR : ProbDist R) {n s k : ℕ} (hn : 33 ≤ n) {β : ℝ}
    (hcase : (k = 3 ∧ β = 10 / 9) ∨ (k = 4 ∧ β = 2)) :
    let m := Nat.sqrt ((n - 1) / 2)
    have hk : 3 ≤ k := by rcases hcase with h | h <;> omega
    have hn' : 2 * k * k + 1 ≤ n := by rcases hcase with h | h <;> rw [h.1] <;> omega
    have hsiz := f2_sketch_sizing hk hn'
    let prot := char2RankSketchWithCoins probR zmod2EquivBit
      (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
    ∀ A_est : AuxEstimator prot s, UniformSingletonBound prot A_est β →
      hSS.c₀ * (1 + ((m - 1 : ℕ) : ℝ) ^ 2) ≤ ((k * (1 * m) + k * (1 * m) + s : ℕ) : ℝ) := by
  intro m hk hn' hsiz prot A_est hbound
  have hm : 4 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm1 : (3 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m - 1 by omega)
  have hpow : (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
  have hβ : 0 ≤ β := by rcases hcase with h | h <;> rw [h.2] <;> norm_num
  have herr : max (1 / (8 / 3 : ℝ)) (β * (8 / 3) / (2 : ℝ) ^ k) ≤ 3 / 8 := by
    rcases hcase with h | h <;> rw [h.1, h.2] <;> norm_num
  exact f2_rank_bound_of_threshold hSS hβ hk n s hn' (8 / 3) (by norm_num)
    (herr.trans (by linarith)) R probR A_est hbound

/-- Explicit rational error bound in Theorem 3(1): for `k = 4, β = 10/9, n ≥ 33`,
    threshold `τ = 4` achieves worst-case rank-testing error `≤ 5/18 < 1/3`. -/
theorem f2_four_copy_explicit_error {R : Type} [Fintype R] {n s : ℕ}
    (probR : ProbDist R) (hn : 33 ≤ n) :
    let m := Nat.sqrt ((n - 1) / 2)
    let prot := char2RankSketchWithCoins probR zmod2EquivBit (k := 4) (d := 1) (m := m)
      (by simpa [mul_one] using (f2_sketch_sizing (k := 4) (n := n) (by norm_num) (by omega)).2.1)
      (by simpa [mul_one] using (f2_sketch_sizing (k := 4) (n := n) (by norm_num) (by omega)).2.2)
    ∀ (A_est : AuxEstimator prot s),
      UniformSingletonBound prot A_est (10 / 9 : ℝ) →
      ∃ P : TwoPartyRandProtocol (Matrix (Fin m) (Fin m) (ZMod 2))
          (Matrix (Fin m) (Fin m) (ZMod 2)) Bool ((4 * (1 * m) + 4 * (1 * m)) + s),
        SolvesRankPromise (m - 1) (5 / 18 : ℝ) P := by
  intro m prot A_est hbound
  have hsiz := f2_sketch_sizing (k := 4) (n := n) (by norm_num) (by omega)
  obtain ⟨P, hP⟩ := char2RankSketch_reduction probR zmod2EquivBit (by norm_num) (by have := hsiz.1; omega)
    (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
    (β := 10 / 9) (τ := 4) (by norm_num) (by norm_num) A_est hbound
  refine ⟨P, solvesRankPromise_mono ?_ hP⟩
  rw [ZMod.card]; norm_num

/-! ### Theorem 3(2): Single-copy `F_{2^d}` linear-sketch barrier and one-sided Markov thresholds -/

/-- **Theorem 3(2) (Single-Copy `F_{2^d}` Linear-Sketch Barrier & One-Sided Markov Thresholds).**
    Conditional on Lemma 2 (`hSS : SherstovStorozhenkoRankLB`):
    - For `d ≥ 3`, `q = 2^d`, `n ≥ 8d + 1`, `m = ⌊√((n - 1)/(2d))⌋ ≥ 2`, the single-copy
      `F_{2^d}`-linear sketch of cost `2dm` has exact density jump `q` and one-sided Markov
      error bound `max(1/τ, βτ/q)` (minimized at `√(β/q)`).
    - At `β = 10/9`:
      * `q = 2` (`F₂`) and `q = 4` (`F₄`) have `√(β/q) > 1/2`;
      * `F₈` (`d = 3`, `q = 8`) is the minimal characteristic-2 field with `√(β/q) < 1/2`,
        achieving error `√(5/36) < 3/8` and clearing Lemma 2 for ALL `m ≥ 2` (`n ≥ 25`),
        yielding `6m + s ≥ c₀ (1 + 3(m - 1)²)` and `s = Ω(n)`;
      * `F₁₆` (`d = 4`, `q = 16`, `n ≥ 33`) is the minimal characteristic-2 field with
        `√(β/q) < 1/3`, achieving error `≤ 5/18 < 1/3` at `τ = 4` and yielding
        `8m + s ≥ c₀ (1 + 4(m - 1)²)` and `s = Ω(n)`. -/
theorem f2d_single_copy_rank_barrier (hSS : SherstovStorozhenkoRankLB) :
    -- (1) Minimality thresholds at β = 10/9
    (1 / 2 < Real.sqrt ((10 / 9 : ℝ) / 2) ∧
     1 / 2 < Real.sqrt ((10 / 9 : ℝ) / 4) ∧
     Real.sqrt ((10 / 9 : ℝ) / 8) < 3 / 8 ∧
     1 / 3 < Real.sqrt ((10 / 9 : ℝ) / 8) ∧
     Real.sqrt ((10 / 9 : ℝ) / 16) < 1 / 3) ∧
    -- (2) F₈ (d = 3, n ≥ 25): clears Lemma 2 for all m ≥ 2 and forces s = Ω(n)
    (∃ N₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (n s : ℕ) (hn : 25 ≤ n),
        ∀ (R : Type) [Fintype R] (probR : ProbDist R),
        let m := Nat.sqrt ((n - 1) / 6)
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        letI : Fintype (GaloisField 2 3) := Fintype.ofFinite _
        have hsiz := f2d_sketch_sizing (d := 3) (n := n) (by norm_num) (by omega)
        let eF8 := galoisFieldBinaryEncoding 3 (by norm_num)
        let prot := char2RankSketchWithCoins probR eF8 (k := 1) (d := 3) (m := m)
          (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
        ∀ (A_est : AuxEstimator prot s),
          UniformSingletonBound prot A_est (10 / 9 : ℝ) →
          hSS.c₀ * (1 + 3 * ((m - 1 : ℕ) : ℝ) ^ 2) ≤ ((1 * (3 * m) + 1 * (3 * m) + s : ℕ) : ℝ) ∧
          (N₀ ≤ n → κ * (n : ℝ) ≤ (s : ℝ))) ∧
    -- (3) F₁₆ (d = 4, n ≥ 33): error ≤ 5/18 < 1/3 at τ = 4, forces 8m + s ≥ c₀(1 + 4(m-1)²) and s = Ω(n)
    (∃ N₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (n s : ℕ) (hn : 33 ≤ n),
        ∀ (R : Type) [Fintype R] (probR : ProbDist R),
        let m := Nat.sqrt ((n - 1) / 8)
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        letI : Fintype (GaloisField 2 4) := Fintype.ofFinite _
        have hsiz := f2d_sketch_sizing (d := 4) (n := n) (by norm_num) (by omega)
        let eF16 := galoisFieldBinaryEncoding 4 (by norm_num)
        let prot := char2RankSketchWithCoins probR eF16 (k := 1) (d := 4) (m := m)
          (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
        ∀ (A_est : AuxEstimator prot s),
          UniformSingletonBound prot A_est (10 / 9 : ℝ) →
          hSS.c₀ * (1 + 4 * ((m - 1 : ℕ) : ℝ) ^ 2) ≤ ((1 * (4 * m) + 1 * (4 * m) + s : ℕ) : ℝ) ∧
          (N₀ ≤ n → κ * (n : ℝ) ≤ (s : ℝ))) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsqrt14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt964 : (3 / 8 : ℝ) = Real.sqrt (9 / 64) := by
    rw [show (9 / 64 : ℝ) = (3 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt19 : (1 / 3 : ℝ) = Real.sqrt (1 / 9) := by
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · -- Minimality inequalities
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsqrt14]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [hsqrt14]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [hsqrt964]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [hsqrt19]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [hsqrt19]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · -- F₈ (d = 3)
    let m₀ : ℕ := max 4 (Nat.ceil (8 / hSS.c₀) + 4)
    let N₀ : ℕ := 6 * m₀ * m₀ + 1
    let κ : ℝ := hSS.c₀ / 12
    refine ⟨N₀, κ, by dsimp [κ]; linarith [hSS.hc₀], ?_⟩
    intro n s hn R instR probR m hsiz eF8 prot A_est hbound
    letI : Fintype (GaloisField 2 3) := Fintype.ofFinite _
    have hm2 : 2 ≤ m := hsiz.1
    have hcard8 : Fintype.card (GaloisField 2 3) = 8 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by norm_num)]; norm_num
    have hlog8 : log2 (Fintype.card (GaloisField 2 3) : ℝ) = 3 := by
      unfold log2; rw [hcard8, Nat.cast_ofNat, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hl]; norm_num
    let τ : ℝ := Real.sqrt (8 / (10 / 9 : ℝ))
    have hτ : 0 < τ := Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨P, hP⟩ := char2RankSketch_reduction probR eF8 (by norm_num) (by omega)
      (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
      (β := 10 / 9) (τ := τ) (by norm_num) hτ A_est hbound
    have herr_le : max (1 / τ) ((10 / 9 : ℝ) * τ / (Fintype.card (GaloisField 2 3) : ℝ) ^ 1) ≤
        (1 / 2 : ℝ) - (1 / 4 : ℝ) * ((Fintype.card (GaloisField 2 3) : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3)) := by
      rw [hcard8, Nat.cast_ofNat, pow_one]
      have hmax : max (1 / τ) ((10 / 9 : ℝ) * τ / 8) = Real.sqrt ((10 / 9 : ℝ) / 8) := by
        have h1 : 1 / τ = Real.sqrt ((10 / 9 : ℝ) / 8) := by
          dsimp [τ]
          refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        have h2 : (10 / 9 : ℝ) * τ / 8 = Real.sqrt ((10 / 9 : ℝ) / 8) := by
          dsimp [τ]
          refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        rw [h1, h2, max_self]
      rw [hmax]
      have hlt38 : Real.sqrt ((10 / 9 : ℝ) / 8) < 3 / 8 := by
        rw [hsqrt964]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h8pow : (8 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3) ≤ 1 / 2 := by
        have hexp : -((m - 1 : ℕ) : ℝ) / 3 ≤ -(1 / 3 : ℝ) := by
          have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
          linarith
        calc (8 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3)
            ≤ (8 : ℝ) ^ (-(1 / 3 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 1 / 2 := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]
              norm_num [Real.rpow_neg_one]
      linarith
    have hlb := hSS.lower_bound (GaloisField 2 3) m (m - 1) ((1 * (3 * m) + 1 * (3 * m)) + s)
      (by omega) P (solvesRankPromise_mono herr_le hP)
    rw [hlog8] at hlb
    have hlb' : hSS.c₀ * (1 + 3 * ((m - 1 : ℕ) : ℝ) ^ 2) ≤ ((1 * (3 * m) + 1 * (3 * m) + s : ℕ) : ℝ) := by
      linarith
    refine ⟨hlb', fun hn0 => ?_⟩
    have hm_ge : m₀ ≤ m := Nat.le_sqrt.mpr (by
      dsimp [N₀] at hn0
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : m₀ * m₀ * 6 = 6 * m₀ * m₀ := by ring
      omega)
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hm_ge)
    have hm1_r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
    have hcost : ((1 * (3 * m) + 1 * (3 * m) + s : ℕ) : ℝ) = 6 * (m : ℝ) + (s : ℝ) := by push_cast; ring
    rw [hm1_r, hcost] at hlb'
    have h6m_le : 6 * (m : ℝ) ≤ (3 / 2 : ℝ) * hSS.c₀ * ((m : ℝ) - 1) ^ 2 := by
      have hm_ge_8 : 8 / hSS.c₀ ≤ (m : ℝ) := by
        have h1 : (Nat.ceil (8 / hSS.c₀) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (show Nat.ceil (8 / hSS.c₀) ≤ m by have := le_trans (le_max_right _ _) hm_ge; omega)
        exact (Nat.le_ceil _).trans h1
      have h8 : 8 ≤ (m : ℝ) * hSS.c₀ := (div_le_iff₀ hSS.hc₀).mp hm_ge_8
      have hsq : (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) - 1) ^ 2 := by nlinarith
      nlinarith [hSS.hc₀]
    have hn_le : (n : ℝ) ≤ 18 * ((m : ℝ) - 1) ^ 2 := by
      have hlt : (n - 1) / 6 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
      have hnat : n ≤ 6 * ((m + 1) * (m + 1)) + 1 := by omega
      have hcast : (n : ℝ) ≤ ((6 * ((m + 1) * (m + 1)) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      nlinarith
    dsimp [κ]
    nlinarith [hSS.hc₀]
  · -- F₁₆ (d = 4)
    let m₀ : ℕ := max 4 (Nat.ceil (8 / hSS.c₀) + 4)
    let N₀ : ℕ := 8 * m₀ * m₀ + 1
    let κ : ℝ := hSS.c₀ / 12
    refine ⟨N₀, κ, by dsimp [κ]; linarith [hSS.hc₀], ?_⟩
    intro n s hn R instR probR m hsiz eF16 prot A_est hbound
    letI : Fintype (GaloisField 2 4) := Fintype.ofFinite _
    have hm2 : 2 ≤ m := hsiz.1
    have hcard16 : Fintype.card (GaloisField 2 4) = 16 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by norm_num)]; norm_num
    have hlog16 : log2 (Fintype.card (GaloisField 2 4) : ℝ) = 4 := by
      unfold log2; rw [hcard16, Nat.cast_ofNat, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hl]; norm_num
    obtain ⟨P, hP⟩ := char2RankSketch_reduction probR eF16 (by norm_num) (by omega)
      (by simpa [mul_one] using hsiz.2.1) (by simpa [mul_one] using hsiz.2.2)
      (β := 10 / 9) (τ := 4) (by norm_num) (by norm_num) A_est hbound
    have herr_le : max (1 / (4 : ℝ)) ((10 / 9 : ℝ) * 4 / (Fintype.card (GaloisField 2 4) : ℝ) ^ 1) ≤
        (1 / 2 : ℝ) - (1 / 4 : ℝ) * ((Fintype.card (GaloisField 2 4) : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3)) := by
      rw [hcard16, Nat.cast_ofNat, pow_one]
      have hmax : max (1 / (4 : ℝ)) ((10 / 9 : ℝ) * 4 / 16) = 5 / 18 := by norm_num
      rw [hmax]
      have h16pow : (16 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3) ≤ 1 / 2 := by
        have hexp : -((m - 1 : ℕ) : ℝ) / 3 ≤ -(1 / 3 : ℝ) := by
          have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
          linarith
        calc (16 : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 3)
            ≤ (16 : ℝ) ^ (-(1 / 3 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ ≤ (8 : ℝ) ^ (-(1 / 3 : ℝ)) := by
              rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
          _ = 1 / 2 := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]
              norm_num [Real.rpow_neg_one]
      linarith
    have hlb := hSS.lower_bound (GaloisField 2 4) m (m - 1) ((1 * (4 * m) + 1 * (4 * m)) + s)
      (by omega) P (solvesRankPromise_mono herr_le hP)
    rw [hlog16] at hlb
    have hlb' : hSS.c₀ * (1 + 4 * ((m - 1 : ℕ) : ℝ) ^ 2) ≤ ((1 * (4 * m) + 1 * (4 * m) + s : ℕ) : ℝ) := by
      linarith
    refine ⟨hlb', fun hn0 => ?_⟩
    have hm_ge : m₀ ≤ m := Nat.le_sqrt.mpr (by
      dsimp [N₀] at hn0
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : m₀ * m₀ * 8 = 8 * m₀ * m₀ := by ring
      omega)
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hm_ge)
    have hm1_r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
    have hcost : ((1 * (4 * m) + 1 * (4 * m) + s : ℕ) : ℝ) = 8 * (m : ℝ) + (s : ℝ) := by push_cast; ring
    rw [hm1_r, hcost] at hlb'
    have h8m_le : 8 * (m : ℝ) ≤ 2 * hSS.c₀ * ((m : ℝ) - 1) ^ 2 := by
      have hm_ge_8 : 8 / hSS.c₀ ≤ (m : ℝ) := by
        have h1 : (Nat.ceil (8 / hSS.c₀) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (show Nat.ceil (8 / hSS.c₀) ≤ m by have := le_trans (le_max_right _ _) hm_ge; omega)
        exact (Nat.le_ceil _).trans h1
      have h8 : 8 ≤ (m : ℝ) * hSS.c₀ := (div_le_iff₀ hSS.hc₀).mp hm_ge_8
      have hsq : (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) - 1) ^ 2 := by nlinarith
      nlinarith [hSS.hc₀]
    have hn_le : (n : ℝ) ≤ 24 * ((m : ℝ) - 1) ^ 2 := by
      have hlt : (n - 1) / 8 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
      have hnat : n ≤ 8 * ((m + 1) * (m + 1)) + 1 := by omega
      have hcast : (n : ℝ) ≤ ((8 * ((m + 1) * (m + 1)) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      -- 24*(m-1)^2 - (8*(m+1)^2 + 1) = 16*m^2 - 64*m + 15 = 16*m*(m - 4) + 15 > 0 for m ≥ 4!
      nlinarith
    dsimp [κ]
    nlinarith [hSS.hc₀]

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
