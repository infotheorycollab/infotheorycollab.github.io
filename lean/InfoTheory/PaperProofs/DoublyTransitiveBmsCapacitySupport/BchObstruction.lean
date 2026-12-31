import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proposition 2: Extended BCH Nesting, Stabilizer Obstruction, and Martingale LSI

Self-contained Lean 4 proof of Proposition 2 (`prop:bch_obstruction`):
1. Exact derivative nesting `∂_v(B(m, δ)⊥) ⊆ B(m, δ - 1)⊥` and `∂_v(B(m, δ - 1)) ⊆ B(m, δ)`
   via Lucas's theorem and cyclic `m`-bit rotation on `2`-cyclotomic cosets.
2. Exact ambient multiplicative, semilinear `ΓL(1, 2^m)`, and affine semilinear `AΓL(1, 2^m)`
   stabilizers of `⟨v⟩`, `𝔽₂`-hyperplanes `H`, and coset partitions `𝔽_{2^m}/⟨v⟩` (including
   faithfulness for `m ≥ 3`, kernel order `2` on `𝔽_{2^m}/⟨v⟩`, non-`2`-transitivity for `m ≥ 4`,
   and the `δ = 2^{m-1} - 1` Reed–Muller coincidence).
3. `p`-biased Walsh orthonormality, the exact general-`p` Falik–Samorodnitsky Dirichlet identity
   `∑_k ℰ_p(g_k, g_k) = θ'(p) - Var_p(f) / (p(1-p))`, and the conditional sharp-KKL ODE root
   `ε_blk(R, τ) = (1 - R)^{2 - τ}` for `R ≥ 1/2`.
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open scoped BigOperators Classical
open Finset Topology

/-! ## Part 1: Extended Primitive Narrow-Sense BCH Codes and Derivative Nesting -/

/-- Cyclic `m`-bit rotation of `j` by `a` positions modulo `2^m - 1`. -/
def cyclicRot (m a j : ℕ) : ℕ :=
  (2 ^ a * j) % (2 ^ m - 1)

/-- Minimum representative of the `2`-cyclotomic coset of `j` modulo `2^m - 1`. -/
def cyclotomicMin (m : ℕ) (hm : 0 < m) (j : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun a => cyclicRot m a.1 j)

/-- Binary-support inclusion `j' ≼₂ j`: every `1`-bit of `j'` is a `1`-bit of `j`. -/
def binSupportLe (j' j : ℕ) : Prop :=
  ∀ k : ℕ, Nat.testBit j' k = true → Nat.testBit j k = true

/-- Binary Hamming weight (popcount) of a natural number on its lowest `m` bits. -/
def binWeight (m j : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin m => Nat.testBit j k.1 = true).card

/-- Standard `𝔽₂` dot product on `F → ZMod 2` for a finite type `F`. -/
def dotF2On {F : Type*} [Fintype F] (f g : F → ZMod 2) : ZMod 2 :=
  ∑ x : F, f x * g x

/-- Orthogonal complement of a binary code indexed by `F`. -/
def dualCodeOn {F : Type*} [Fintype F] (C : Submodule (ZMod 2) (F → ZMod 2)) :
    Submodule (ZMod 2) (F → ZMod 2) where
  carrier := { u | ∀ c ∈ C, dotF2On u c = 0 }
  add_mem' {a b} hu hv c hc := by
    have ha : dotF2On a c = 0 := hu c hc
    have hb : dotF2On b c = 0 := hv c hc
    unfold dotF2On at ha hb ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' c _ := by simp [dotF2On]
  smul_mem' r u hu c hc := by
    have huc : dotF2On u c = 0 := hu c hc
    unfold dotF2On at huc ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, huc, mul_zero]

/-- Dual of the extended primitive narrow-sense BCH code `B(m, δ)⊥` over a field `F` of size `2^m`:
spanned over `𝔽₂` by the all-ones vector and `{x ↦ Tr(c x^j) : 1 ≤ j < 2^m - 1, min C_j ≤ δ - 1}`. -/
noncomputable def extBchDual (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (m : ℕ) (hm : 0 < m) (δ : ℕ) : Submodule (ZMod 2) (F → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({fun _ : F => (1 : ZMod 2)} ∪
      { f : F → ZMod 2 | ∃ (c : F) (j : ℕ), 1 ≤ j ∧ j < 2 ^ m - 1 ∧
        cyclotomicMin m hm j ≤ δ - 1 ∧
        f = fun x => Algebra.trace (ZMod 2) F (c * x ^ j) })

/-- Extended primitive narrow-sense BCH code `B(m, δ) = (B(m, δ)⊥)⊥`. -/
noncomputable def extBchCode (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (m : ℕ) (hm : 0 < m) (δ : ℕ) : Submodule (ZMod 2) (F → ZMod 2) :=
  dualCodeOn (extBchDual F m hm δ)

/-- Discrete derivative `(∂_v f)(x) = f(x + v) + f(x)` on `F → ZMod 2`. -/
def discreteDerivF2 {F : Type*} [AddGroup F] (v : F) (f : F → ZMod 2) : F → ZMod 2 :=
  fun x => f (x + v) + f x

private lemma testBit_two_mul_succ (n r : ℕ) : Nat.testBit (2 * n) (r + 1) = Nat.testBit n r := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, pow_succ', Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]

private lemma testBit_two_mul_add_one_succ (n r : ℕ) :
    Nat.testBit (2 * n + 1) (r + 1) = Nat.testBit n r := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, pow_succ']
  have hdiv : (2 * n + 1) / (2 * 2 ^ r) = n / 2 ^ r := by
    rw [← Nat.div_div_eq_div_mul]
    have h1 : (2 * n + 1) / 2 = n := by omega
    rw [h1]
  rw [hdiv]

/-- Characteristic-2 binary-support binomial expansion (Lucas's theorem):
`(x + v)^j = ∑_{j' ≤ j, j' ≼₂ j} v^{j - j'} x^{j'}` in any commutative ring of characteristic `2`. -/
lemma add_pow_char_two {R : Type*} [CommRing R] [CharP R 2] :
    ∀ (j : ℕ) (x v : R), (x + v) ^ j =
      ∑ j' ∈ Finset.range (j + 1), if binSupportLe j' j then v ^ (j - j') * x ^ j' else 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro x v
    by_cases hj0 : j = 0
    · subst hj0; simp [binSupportLe]
    · -- Write `j = 2 * k + r` with `r = j % 2 ∈ {0, 1}` and `k = j / 2 < j`.
      set k := j / 2
      have hk_lt : k < j := Nat.div_lt_self (Nat.pos_of_ne_zero hj0) (by norm_num)
      have hfresh : (x + v) ^ 2 = x ^ 2 + v ^ 2 := by
        have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
        calc (x + v) ^ 2 = x ^ 2 + 2 * (x * v) + v ^ 2 := by ring
          _ = x ^ 2 + v ^ 2 := by rw [h2]; ring
      rcases Nat.even_or_odd' j with ⟨k', rfl | rfl⟩
      · -- Even case `j = 2 * k'`
        have hk'_lt : k' < 2 * k' := by omega
        have hpow : (x + v) ^ (2 * k') = (x ^ 2 + v ^ 2) ^ k' := by
          rw [pow_mul, hfresh]
        rw [hpow, ih k' hk'_lt (x ^ 2) (v ^ 2)]
        -- Reindex `m' ∈ range (k' + 1)` to `j' = 2 * m' ∈ range (2 * k' + 1)`; odd `j'` fail `binSupportLe j' (2 * k')`.
        have hodd_zero : ∀ j' ∈ Finset.range (2 * k' + 1), j' % 2 = 1 →
            (if binSupportLe j' (2 * k') then v ^ (2 * k' - j') * x ^ j' else 0) = 0 := by
          intro j' _ hodd
          rw [if_neg]
          intro hle
          have hb0 : Nat.testBit j' 0 = true := by simp [Nat.testBit_zero, hodd]
          have hb0' := hle 0 hb0
          simp [Nat.testBit_zero] at hb0'
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k' + 1)) (fun j' => j' % 2 = 0)]
        have hsum_odd : ∑ j' ∈ (Finset.range (2 * k' + 1)).filter (fun j' => ¬j' % 2 = 0),
            (if binSupportLe j' (2 * k') then v ^ (2 * k' - j') * x ^ j' else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j' hj'
          rw [Finset.mem_filter] at hj'
          exact hodd_zero j' hj'.1 (by omega)
        rw [hsum_odd, add_zero]
        refine Finset.sum_nbij (fun m' => 2 * m') ?_ ?_ ?_ ?_
        · intro m' hm'
          rw [Finset.mem_filter, Finset.mem_range]
          rw [Finset.mem_range] at hm'
          exact ⟨by omega, by omega⟩
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro j' hj'
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj'
          exact ⟨j' / 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro m' hm'
          have hiff : binSupportLe m' k' ↔ binSupportLe (2 * m') (2 * k') := by
            unfold binSupportLe
            constructor
            · intro h r hr
              cases r with
              | zero => simp [Nat.testBit_zero] at hr
              | succ r =>
                have hr' : Nat.testBit m' r = true := by
                  simpa [testBit_two_mul_succ] using hr
                simpa [testBit_two_mul_succ] using h r hr'
            · intro h r hr
              have hr' : Nat.testBit (2 * m') (r + 1) = true := by
                simpa [testBit_two_mul_succ] using hr
              simpa [testBit_two_mul_succ] using h (r + 1) hr'
          by_cases hb : binSupportLe m' k'
          · rw [if_pos hb, if_pos (hiff.mp hb)]
            rw [← pow_mul, ← pow_mul]
            have hexp : 2 * (k' - m') = 2 * k' - 2 * m' := by omega
            rw [hexp]
          · rw [if_neg hb, if_neg (fun h => hb (hiff.mpr h))]
      · -- Odd case `j = 2 * k' + 1`
        have hk'_lt : k' < 2 * k' + 1 := by omega
        have hpow : (x + v) ^ (2 * k' + 1) = (x + v) * (x ^ 2 + v ^ 2) ^ k' := by
          rw [pow_succ', pow_mul, hfresh]
        rw [hpow, ih k' hk'_lt (x ^ 2) (v ^ 2), Finset.mul_sum]
        -- Split `range (2 * k' + 2)` into even (`2 * m'`) and odd (`2 * m' + 1`) terms
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k' + 2)) (fun j' => j' % 2 = 0)]
        have hsum_even : ∑ j' ∈ (Finset.range (2 * k' + 2)).filter (fun j' => j' % 2 = 0),
            (if binSupportLe j' (2 * k' + 1) then v ^ (2 * k' + 1 - j') * x ^ j' else 0) =
            ∑ m' ∈ Finset.range (k' + 1),
              v * (if binSupportLe m' k' then (v ^ 2) ^ (k' - m') * (x ^ 2) ^ m' else 0) := by
          refine (Finset.sum_nbij (fun m' => 2 * m') ?_ ?_ ?_ ?_).symm
          · intro m' hm'
            rw [Finset.mem_filter, Finset.mem_range]; rw [Finset.mem_range] at hm'
            exact ⟨by omega, by omega⟩
          · intro a _ b _ hab; dsimp only at hab; omega
          · intro j' hj'
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj'
            exact ⟨j' / 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
          · intro m' hm'
            rw [Finset.mem_range] at hm'
            have hiff : binSupportLe m' k' ↔ binSupportLe (2 * m') (2 * k' + 1) := by
              unfold binSupportLe
              constructor
              · intro h r hr
                cases r with
                | zero => simp [Nat.testBit_zero] at hr
                | succ r =>
                  have hr' : Nat.testBit m' r = true := by
                    simpa [testBit_two_mul_succ] using hr
                  simpa [testBit_two_mul_add_one_succ] using h r hr'
              · intro h r hr
                have hr' : Nat.testBit (2 * m') (r + 1) = true := by
                  simpa [testBit_two_mul_succ] using hr
                simpa [testBit_two_mul_add_one_succ] using h (r + 1) hr'
            by_cases hb : binSupportLe m' k'
            · rw [if_pos hb, if_pos (hiff.mp hb)]
              rw [← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ']
              have hexp : 2 * (k' - m') + 1 = 2 * k' + 1 - 2 * m' := by omega
              rw [hexp]
            · rw [if_neg hb, if_neg (fun h => hb (hiff.mpr h)), mul_zero]
        have hsum_odd : ∑ j' ∈ (Finset.range (2 * k' + 2)).filter (fun j' => ¬j' % 2 = 0),
            (if binSupportLe j' (2 * k' + 1) then v ^ (2 * k' + 1 - j') * x ^ j' else 0) =
            ∑ m' ∈ Finset.range (k' + 1),
              x * (if binSupportLe m' k' then (v ^ 2) ^ (k' - m') * (x ^ 2) ^ m' else 0) := by
          refine (Finset.sum_nbij (fun m' => 2 * m' + 1) ?_ ?_ ?_ ?_).symm
          · intro m' hm'
            rw [Finset.mem_filter, Finset.mem_range]; rw [Finset.mem_range] at hm'
            exact ⟨by omega, by omega⟩
          · intro a _ b _ hab; dsimp only at hab; omega
          · intro j' hj'
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj'
            exact ⟨j' / 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
          · intro m' hm'
            rw [Finset.mem_range] at hm'
            have hiff : binSupportLe m' k' ↔ binSupportLe (2 * m' + 1) (2 * k' + 1) := by
              unfold binSupportLe
              constructor
              · intro h r hr
                cases r with
                | zero => simp [Nat.testBit_zero]
                | succ r =>
                  have hr' : Nat.testBit m' r = true := by
                    simpa [testBit_two_mul_add_one_succ] using hr
                  simpa [testBit_two_mul_add_one_succ] using h r hr'
              · intro h r hr
                have hr' : Nat.testBit (2 * m' + 1) (r + 1) = true := by
                  simpa [testBit_two_mul_add_one_succ] using hr
                simpa [testBit_two_mul_add_one_succ] using h (r + 1) hr'
            by_cases hb : binSupportLe m' k'
            · rw [if_pos hb, if_pos (hiff.mp hb)]
              rw [← pow_mul, ← pow_mul]
              have hexp : 2 * k' + 1 - (2 * m' + 1) = 2 * (k' - m') := by omega
              rw [hexp, pow_succ', mul_comm x, mul_assoc]
              ring
            · rw [if_neg hb, if_neg (fun h => hb (hiff.mpr h)), mul_zero]
        rw [hsum_even, hsum_odd, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m' _; ring

/-- Cyclic `m`-bit rotation by `1` preserves `binSupportLe` and strict inequality for `j' < j < 2^m - 1`. -/
lemma cyclicRot_one_strict_mono {m j' j : ℕ} (hm : 0 < m)
    (hj' : j' < j) (hj : j < 2 ^ m - 1) (hsupp : binSupportLe j' j) :
    binSupportLe (cyclicRot m 1 j') (cyclicRot m 1 j) ∧
      cyclicRot m 1 j' < cyclicRot m 1 j := by
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have h2m_sub : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  -- Express `cyclicRot m 1 n` for `n < 2^m - 1`:
  -- If `n < 2^(m-1)`, then `2 * n < 2^m - 1`, so `cyclicRot m 1 n = 2 * n`.
  -- If `n ≥ 2^(m-1)`, then `2 * n - (2^m - 1) = 2 * (n - 2^(m-1)) + 1 < 2^m - 1`.
  have hrot_eq : ∀ n < 2 ^ m - 1,
      cyclicRot m 1 n = if n < 2 ^ (m - 1) then 2 * n else 2 * n - (2 ^ m - 1) := by
    intro n hn
    unfold cyclicRot
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    by_cases hlt : n < 2 ^ (m - 1)
    · rw [if_pos hlt]
      simp only [pow_one]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg hlt]
      simp only [pow_one]
      have hge : 2 ^ m - 1 ≤ 2 * n := by omega
      have hlt2 : 2 * n - (2 ^ m - 1) < 2 ^ m - 1 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
  have hbit_top : ∀ n < 2 ^ m - 1, Nat.testBit n (m - 1) = true ↔ 2 ^ (m - 1) ≤ n := by
    intro n hn
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hdiv_lt : n / 2 ^ (m - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    constructor
    · intro h
      rw [Nat.mod_eq_of_lt hdiv_lt] at h
      have := Nat.div_mul_le_self n (2 ^ (m - 1))
      rw [h, one_mul] at this; exact this
    · intro h
      have h1 : 1 ≤ n / 2 ^ (m - 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have h2 : n / 2 ^ (m - 1) = 1 := by omega
      rw [h2]
  have hrot_bit : ∀ n < 2 ^ m - 1, ∀ k : ℕ,
      Nat.testBit (cyclicRot m 1 n) k =
        if k = 0 then Nat.testBit n (m - 1)
        else if k < m then Nat.testBit n (k - 1)
        else false := by
    intro n hn k
    rw [hrot_eq n hn]
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    by_cases hlt : n < 2 ^ (m - 1)
    · rw [if_pos hlt]
      have htop_f : Nat.testBit n (m - 1) = false := by
        rw [Bool.eq_false_iff]; intro ht; exact absurd ((hbit_top n hn).mp ht) (not_le.mpr hlt)
      cases k with
      | zero => simp [Nat.testBit_zero, htop_f]
      | succ r =>
        by_cases hrm : r + 1 < m
        · simp [hrm, testBit_two_mul_succ]
        · simp only [Nat.succ_ne_zero, ↓reduceIte, hrm]
          exact Nat.testBit_lt_two_pow (by
            have : 2 ^ m ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega)
    · rw [if_neg hlt]
      have hge : 2 ^ (m - 1) ≤ n := not_lt.mp hlt
      have htop_t : Nat.testBit n (m - 1) = true := (hbit_top n hn).mpr hge
      have hval : 2 * n - (2 ^ m - 1) = 2 * (n - 2 ^ (m - 1)) + 1 := by omega
      rw [hval]
      cases k with
      | zero => simp [Nat.testBit_zero, htop_t]
      | succ r =>
        by_cases hrm : r + 1 < m
        · simp only [Nat.succ_ne_zero, ↓reduceIte, hrm, Nat.add_sub_cancel,
            testBit_two_mul_add_one_succ]
          -- `testBit (n - 2^(m-1)) r = testBit n r` for `r < m - 1`
          have hr_lt : r < m - 1 := by omega
          have hpow_dvd : 2 ^ (r + 1) ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega)
          have hdiv_eq : (n - 2 ^ (m - 1)) / 2 ^ r % 2 = n / 2 ^ r % 2 := by
            obtain ⟨q', hq'⟩ := hpow_dvd
            have h2r : 2 ^ (m - 1) = (2 * q') * 2 ^ r := by
              rw [hq', pow_succ']; ring
            have hadd : (n - 2 ^ (m - 1)) + (2 * q') * 2 ^ r = n := by omega
            have hdiv_add : n / 2 ^ r = (n - 2 ^ (m - 1)) / 2 ^ r + 2 * q' := by
              conv_lhs => rw [← hadd]
              rw [Nat.add_mul_div_right _ _ (by positivity)]
            rw [hdiv_add]; omega
          simp [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
        · simp only [Nat.succ_ne_zero, ↓reduceIte, hrm]
          exact Nat.testBit_lt_two_pow (by
            have : 2 ^ m ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega)
  have hlt' : j' < 2 ^ m - 1 := lt_trans hj' hj
  constructor
  · intro k hk
    rw [hrot_bit j' hlt' k] at hk
    rw [hrot_bit j hj k]
    split_ifs at hk ⊢
    · exact hsupp (m - 1) hk
    · exact hsupp (k - 1) hk
  · -- Strict inequality: `binSupportLe a b` and `a ≠ b` implies `a < b`
    have hne : cyclicRot m 1 j' ≠ cyclicRot m 1 j := by
      intro heq
      have hmod : 2 * j' ≡ 2 * j [MOD (2 ^ m - 1)] := by
        simpa [Nat.ModEq, cyclicRot] using heq
      have hcop : Nat.Coprime 2 (2 ^ m - 1) := by
        rw [Nat.coprime_two_left]
        have : 2 ^ m % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
        rw [Nat.odd_iff]; omega
      have hmod' : j' ≡ j [MOD (2 ^ m - 1)] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt hj] at hmod'
      omega
    have hle : ∀ a b : ℕ, binSupportLe a b → a ≤ b := by
      intro a b hab
      have hor : a ||| b = b := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_or]
        cases ha : Nat.testBit a k
        · simp
        · simp [hab k ha]
      rw [← hor]; exact Nat.left_le_or
    have hle_rot := hle _ _ (by
      intro k hk
      rw [hrot_bit j' hlt' k] at hk
      rw [hrot_bit j hj k]
      split_ifs at hk ⊢
      · exact hsupp (m - 1) hk
      · exact hsupp (k - 1) hk)
    exact lt_of_le_of_ne hle_rot hne

lemma cyclicRot_strict_mono {m j' j : ℕ} (hm : 0 < m)
    (hj' : j' < j) (hj : j < 2 ^ m - 1) (hsupp : binSupportLe j' j) :
    ∀ a : ℕ, binSupportLe (cyclicRot m a j') (cyclicRot m a j) ∧
      cyclicRot m a j' < cyclicRot m a j := by
  intro a
  induction a with
  | zero =>
    have h1 : cyclicRot m 0 j' = j' := by
      unfold cyclicRot; simpa using Nat.mod_eq_of_lt (lt_trans hj' hj)
    have h2 : cyclicRot m 0 j = j := by
      unfold cyclicRot; simpa using Nat.mod_eq_of_lt hj
    rw [h1, h2]; exact ⟨hsupp, hj'⟩
  | succ a ih =>
    have hstep : ∀ n, cyclicRot m (a + 1) n = cyclicRot m 1 (cyclicRot m a n) := by
      intro n
      unfold cyclicRot
      rw [pow_succ', pow_one, mul_assoc, Nat.mul_mod_mod]
    rw [hstep j', hstep j]
    have h2m_sub : 0 < 2 ^ m - 1 := by
      have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
      omega
    have hlt_mod : cyclicRot m a j < 2 ^ m - 1 := Nat.mod_lt _ h2m_sub
    exact cyclicRot_one_strict_mono hm ih.2 hlt_mod ih.1

/-- **Proposition 2(1)** (`prop:bch_obstruction`, Part 1): Exact derivative nesting for extended
primitive narrow-sense BCH codes:
`∂_v (B(m, δ)⊥) ≤ B(m, δ - 1)⊥` and `∂_v (B(m, δ - 1)) ≤ B(m, δ)`. -/
theorem bch_derivative_nesting {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {m δ : ℕ} (hm : 2 ≤ m) (hδ : 2 ≤ δ) (v : F) :
    (∀ f ∈ extBchDual F m (by omega) δ,
      discreteDerivF2 v f ∈ extBchDual F m (by omega) (δ - 1)) ∧
    (∀ c ∈ extBchCode F m (by omega) (δ - 1),
      discreteDerivF2 v c ∈ extBchCode F m (by omega) δ) := by
  have hm0 : 0 < m := by omega
  -- First prove `∂_v (B(m, δ)⊥) ≤ B(m, δ - 1)⊥` by linearity on generators.
  have hdual : ∀ f ∈ extBchDual F m hm0 δ, discreteDerivF2 v f ∈ extBchDual F m hm0 (δ - 1) := by
    let D : (F → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2) :=
      { toFun := discreteDerivF2 v
        map_add' := fun f g => by funext x; unfold discreteDerivF2; simp only [Pi.add_apply]; ring
        map_smul' := fun r f => by
          funext x; unfold discreteDerivF2; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    intro f hf
    change D f ∈ extBchDual F m hm0 (δ - 1)
    have hle : extBchDual F m hm0 δ ≤ (extBchDual F m hm0 (δ - 1)).comap D := by
      unfold extBchDual
      rw [Submodule.span_le]
      rintro g (hg1 | ⟨c, j, hj1, hj_lt, hmin, rfl⟩)
      · -- `g = allOnes` has `∂_v g = 0`
        rw [Set.mem_singleton_iff] at hg1; subst hg1
        change discreteDerivF2 v (fun _ => 1) ∈ extBchDual F m hm0 (δ - 1)
        have hzero : discreteDerivF2 v (fun _ : F => (1 : ZMod 2)) = 0 := by
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          funext x; exact h11
        rw [hzero]; exact Submodule.zero_mem _
      · -- `g x = Tr(c * x^j)`
        change discreteDerivF2 v (fun x => Algebra.trace (ZMod 2) F (c * x ^ j)) ∈
          extBchDual F m hm0 (δ - 1)
        -- Expand `(x + v)^j + x^j` using `add_pow_char_two`
        have hexp : discreteDerivF2 v (fun x => Algebra.trace (ZMod 2) F (c * x ^ j)) =
            ∑ j' ∈ Finset.range j,
              if binSupportLe j' j then
                fun x => Algebra.trace (ZMod 2) F ((c * v ^ (j - j')) * x ^ j')
              else 0 := by
          funext x
          unfold discreteDerivF2
          rw [← map_add, ← mul_add, add_pow_char_two j x v, Finset.sum_range_succ]
          have hself : binSupportLe j j := fun _ h => h
          rw [if_pos hself, Nat.sub_self, pow_zero, one_mul]
          have hcancel : x ^ j + x ^ j = (0 : F) := by
            have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            calc x ^ j + x ^ j = 2 * x ^ j := by ring
              _ = 0 := by rw [h2, zero_mul]
          rw [add_assoc, hcancel, add_zero, Finset.mul_sum, map_sum, Finset.sum_apply]
          apply Finset.sum_congr rfl; intro j' _
          split_ifs
          · rw [← mul_assoc]
          · simp
        rw [hexp]
        apply Submodule.sum_mem
        intro j' hj'
        rw [Finset.mem_range] at hj'
        by_cases hsupp : binSupportLe j' j
        · rw [if_pos hsupp]
          by_cases hj'0 : j' = 0
          · subst hj'0
            -- Constant function `x ↦ Tr(c * v^j)` is a scalar multiple of `allOnes`
            have hconst : (fun _ : F => Algebra.trace (ZMod 2) F (c * v ^ j * 1)) =
                (Algebra.trace (ZMod 2) F (c * v ^ j)) • (fun _ : F => (1 : ZMod 2)) := by
              funext x; simp
            simpa only [pow_zero] using hconst ▸
              Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
          · -- `1 ≤ j' < j < 2^m - 1`, so `cyclotomicMin m hm0 j' < cyclotomicMin m hm0 j ≤ δ - 1`
            have hmin_lt : cyclotomicMin m hm0 j' < cyclotomicMin m hm0 j := by
              -- Pick `a : Fin m` attaining `cyclotomicMin m hm0 j`
              obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf'
                ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun a : Fin m => cyclicRot m a.1 j)
              have hle1 : cyclotomicMin m hm0 j' ≤ cyclicRot m a.1 j' :=
                Finset.inf'_le _ (Finset.mem_univ a)
              have hlt2 : cyclicRot m a.1 j' < cyclicRot m a.1 j :=
                (cyclicRot_strict_mono hm0 hj' hj_lt hsupp a.1).2
              unfold cyclotomicMin at hle1 ⊢
              omega
            apply Submodule.subset_span
            refine Or.inr ⟨c * v ^ (j - j'), j', by omega, lt_trans hj' hj_lt, by omega, rfl⟩
        · rw [if_neg hsupp]; exact Submodule.zero_mem _
    exact hle hf
  refine ⟨hdual, ?_⟩
  -- Second part by self-adjointness of `discreteDerivF2 v` on `F → ZMod 2`
  intro c hc f hf
  have hselfadj : dotF2On (discreteDerivF2 v c) f = dotF2On c (discreteDerivF2 v f) := by
    unfold dotF2On discreteDerivF2
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    have hbij : ∑ x : F, c (x + v) * f x = ∑ x : F, c x * f (x + v) := by
      have hv2 : ∀ x : F, x + v + v = x := by
        intro x
        have h2v : v + v = (0 : F) := by
          have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
          calc v + v = 2 * v := by ring
            _ = 0 := by rw [h2, zero_mul]
        rw [add_assoc, h2v, add_zero]
      have h1 := (Equiv.sum_comp (Equiv.addRight v) (fun x : F => c x * f (x + v))).symm
      refine Eq.trans ?_ h1.symm
      apply Finset.sum_congr rfl; intro x _; simp [hv2]
    exact hbij
  rw [hselfadj]
  exact hc _ (hdual f hf)

/-! ## Part 2: Ambient Multiplicative and Semilinear Stabilizers on `𝔽_{2^m}` -/

/-- `𝔽₂`-hyperplane `H_a = {x ∈ F : Tr(a x) = 0}`. -/
noncomputable def traceHyperplane {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (a : F) : Set F :=
  { x : F | Algebra.trace (ZMod 2) F (a * x) = 0 }

/-- Semilinear action `(α, k) · x = α * x^(2^k)` of `ΓL(1, 2^m) = Fˣ × Fin m`. -/
def semilinearAct {F : Type*} [Field F] {m : ℕ} (g : Fˣ × Fin m) (x : F) : F :=
  g.1.1 * x ^ (2 ^ g.2.1)

/-- Affine semilinear action `((α, k), b) · x = α * x^(2^k) + b` of `AΓL(1, 2^m)`. -/
def affineSemilinearAct {F : Type*} [Field F] {m : ℕ} (g : (Fˣ × Fin m) × F) (x : F) : F :=
  semilinearAct g.1 x + g.2

/-- Nondegeneracy of the finite-field trace over `𝔽₂`: `Tr(a ·) = Tr(b ·) → a = b`. -/
lemma trace_eq_iff_eq {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {a b : F} (h : ∀ x : F, Algebra.trace (ZMod 2) F (a * x) = Algebra.trace (ZMod 2) F (b * x)) :
    a = b := by
  by_contra hne
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hnd := traceForm_nondegenerate (ZMod 2) F
  have hzero : ∀ x : F, Algebra.traceForm (ZMod 2) F (a - b) x = 0 := by
    intro x
    change Algebra.trace (ZMod 2) F ((a - b) * x) = 0
    rw [sub_mul, map_sub, h x, sub_self]
  exact hsub_ne (hnd.1 (a - b) hzero)

/-- Frobenius invariance of the finite-field trace in characteristic `2`: `Tr(x^2) = Tr(x)`. -/
lemma trace_sq_eq {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  have hfresh : ∀ u w : F, (u + w) ^ 2 = u ^ 2 + w ^ 2 := fun u w => by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc (u + w) ^ 2 = u ^ 2 + 2 * (u * w) + w ^ 2 := by ring
      _ = u ^ 2 + w ^ 2 := by rw [h2]; ring
  have hinj : Function.Injective (fun y : F => y ^ 2) := by
    intro u w h
    have hsub : (u - w) ^ 2 = 0 := by
      have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      calc (u - w) ^ 2 = u ^ 2 - w ^ 2 + 2 * (w * (w - u)) := by ring
        _ = u ^ 2 - w ^ 2 := by rw [h2]; ring
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hbij : Function.Bijective (fun y : F => y ^ 2) :=
    Finite.injective_iff_bijective.mp hinj
  let σ : F ≃ₗ[ZMod 2] F := LinearEquiv.ofBijective
    { toFun := fun y => y ^ 2
      map_add' := hfresh
      map_smul' := fun r y => by
        simp only [Algebra.smul_def, mul_pow, RingHom.id_apply]
        congr 1
        have h01 : ∀ a : ZMod 2, a ^ 2 = a := by decide
        rw [← map_pow, h01 r] } hbij
  have hconj : Algebra.lmul (ZMod 2) F (x ^ 2) =
      σ.toLinearMap.comp ((Algebra.lmul (ZMod 2) F x).comp σ.symm.toLinearMap) := by
    ext y
    obtain ⟨z, rfl⟩ := hbij.2 y
    have hsymm : σ.symm (z ^ 2) = z := σ.symm_apply_apply z
    change x ^ 2 * z ^ 2 = (x * σ.symm (z ^ 2)) ^ 2
    rw [hsymm, mul_pow]
  change LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F (x ^ 2)) =
    LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F x)
  rw [hconj]
  exact LinearMap.trace_conj' (Algebra.lmul (ZMod 2) F x) σ

lemma trace_pow_two_pow {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (x : F) : ∀ k : ℕ, Algebra.trace (ZMod 2) F (x ^ (2 ^ k)) = Algebra.trace (ZMod 2) F x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, trace_sq_eq, ih]

/-- **Proposition 2(2)** (`prop:bch_obstruction`, Part 2): Exact ambient multiplicative and
semilinear stabilizers of `⟨v⟩`, `H_a`, and `F / ⟨v⟩`. -/
theorem bch_ambient_stabilizers {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card F = 2 ^ m)
    {v a : F} (hv : v ≠ 0) (ha : a ≠ 0) :
    -- 1. Trivial multiplicative stabilizers in `Fˣ`
    (∀ α : Fˣ, α.1 * v = v → α = 1) ∧
    (∀ α : Fˣ, (∀ x : F, α.1 * x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a) → α = 1) ∧
    -- 2. Exact order-`m` semilinear stabilizers in `ΓL(1, 2^m)`
    (Finset.univ.filter fun g : Fˣ × Fin m => semilinearAct g v = v).card = m ∧
    (Finset.univ.filter fun g : Fˣ × Fin m =>
      ∀ x : F, semilinearAct g x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a).card = m ∧
    -- 3. Exact order `2^{m-1} * m` and `2^m * m` affine semilinear stabilizers
    (Finset.univ.filter fun g : (Fˣ × Fin m) × F =>
      ∀ x : F, affineSemilinearAct g x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a).card =
        2 ^ (m - 1) * m ∧
    (Finset.univ.filter fun g : (Fˣ × Fin m) × F =>
      ∀ x : F, affineSemilinearAct g (x + v) - affineSemilinearAct g x = v).card = 2 ^ m * m ∧
    -- 4. Non-2-transitivity cardinality obstruction for `m ≥ 4`: `m < 2^{m-1} - 1`
    (4 ≤ m → m < 2 ^ (m - 1) - 1) := by
  -- 1a. `α * v = v → α = 1`
  have h1a : ∀ α : Fˣ, α.1 * v = v → α = 1 := by
    intro α hα
    exact Units.ext (mul_right_cancel₀ hv (by simpa using hα))
  -- 1b. `α * H_a = H_a → α = 1`
  have h1b : ∀ α : Fˣ, (∀ x : F, α.1 * x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a) → α = 1 := by
    intro α hα
    have htr : ∀ x : F, Algebra.trace (ZMod 2) F ((a * α.1) * x) = Algebra.trace (ZMod 2) F (a * x) := by
      intro x
      have hiff := hα x
      simp only [traceHyperplane, Set.mem_setOf_eq, ← mul_assoc] at hiff
      have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      rcases h01 (Algebra.trace (ZMod 2) F (a * α.1 * x)) with h1 | h1 <;>
        rcases h01 (Algebra.trace (ZMod 2) F (a * x)) with h2 | h2
      · rw [h1, h2]
      · exfalso; have := hiff.mp h1; rw [h2] at this; exact absurd this (by decide)
      · exfalso; have := hiff.mpr h2; rw [h1] at this; exact absurd this (by decide)
      · rw [h1, h2]
    have haeq : a * α.1 = a := trace_eq_iff_eq htr
    exact Units.ext (mul_left_cancel₀ ha (by simpa using haeq))
  -- 2a. `|Stab_{ΓL}(⟨v⟩)| = m`
  have h2a : (Finset.univ.filter fun g : Fˣ × Fin m => semilinearAct g v = v).card = m := by
    have hcard_eq : (Finset.univ.filter fun g : Fˣ × Fin m => semilinearAct g v = v).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun g _ => g.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ⟨α₁, k₁⟩ h₁ ⟨α₂, k₂⟩ h₂ hk
        dsimp only at hk; subst hk
        have h₁' : α₁.1 * v ^ (2 ^ k₁.1) = v := (Finset.mem_filter.mp h₁).2
        have h₂' : α₂.1 * v ^ (2 ^ k₁.1) = v := (Finset.mem_filter.mp h₂).2
        have hpow_ne : v ^ (2 ^ k₁.1) ≠ 0 := pow_ne_zero _ hv
        have hα : α₁ = α₂ := Units.ext (mul_right_cancel₀ hpow_ne (h₁'.trans h₂'.symm))
        rw [hα]
      · intro k _
        let α : Fˣ := Units.mk0 (v * (v ^ (2 ^ k.1))⁻¹)
          (mul_ne_zero hv (inv_ne_zero (pow_ne_zero _ hv)))
        refine ⟨(α, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        change (v * (v ^ (2 ^ k.1))⁻¹) * v ^ (2 ^ k.1) = v
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hv), mul_one]
    simpa using hcard_eq
  -- 2b. `|Stab_{ΓL}(H_a)| = m`
  -- Characterization: `g = (α, k)` stabilizes `H_a` iff `(a * α) = a^(2^k)` (Wait: `Tr(a * α * x^(2^k)) = Tr((a * α)^(2^(m-k)) * x) = Tr(a * x) ↔ a * α = a^(2^k)`!)
  have hchar_H : ∀ (g : Fˣ × Fin m),
      (∀ x : F, semilinearAct g x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a) ↔
      a * g.1.1 = a ^ (2 ^ g.2.1) := by
    intro ⟨α, k⟩
    constructor
    · intro hstab
      have htr : ∀ x : F, Algebra.trace (ZMod 2) F (a * α.1 * x ^ (2 ^ k.1)) =
          Algebra.trace (ZMod 2) F (a * x) := by
        intro x
        have hiff := hstab x
        simp only [traceHyperplane, Set.mem_setOf_eq, semilinearAct, ← mul_assoc] at hiff
        have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
        rcases h01 (Algebra.trace (ZMod 2) F (a * α.1 * x ^ (2 ^ k.1))) with h1 | h1 <;>
          rcases h01 (Algebra.trace (ZMod 2) F (a * x)) with h2 | h2
        · rw [h1, h2]
        · exfalso; have := hiff.mp h1; rw [h2] at this; exact absurd this (by decide)
        · exfalso; have := hiff.mpr h2; rw [h1] at this; exact absurd this (by decide)
        · rw [h1, h2]
      -- Since `x ↦ x^(2^k)` is surjective on `F`, for every `y : F`, `y = x^(2^k)` gives
      -- `Tr((a * α) * y) = Tr(a * x) = Tr((a * x)^(2^k)) = Tr(a^(2^k) * y)`.
      have hsurj : Function.Surjective (fun x : F => x ^ (2 ^ k.1)) := by
        refine Finite.injective_iff_surjective.mp ?_
        intro x y hxy
        have hpow_sub : ∀ r : ℕ, ∀ u w : F, (u - w) ^ (2 ^ r) = u ^ (2 ^ r) - w ^ (2 ^ r) := by
          intro r
          induction r with
          | zero => intro u w; simp
          | succ r ih =>
            intro u w
            rw [pow_succ', pow_mul, pow_mul, pow_mul]
            have hfresh : (u - w) ^ 2 = u ^ 2 - w ^ 2 := by
              have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
              calc (u - w) ^ 2 = u ^ 2 - w ^ 2 + 2 * (w * (w - u)) := by ring
                _ = u ^ 2 - w ^ 2 := by rw [h2]; ring
            rw [hfresh, ih (u ^ 2) (w ^ 2)]
        have hsub : (x - y) ^ (2 ^ k.1) = 0 := by
          rw [hpow_sub k.1 x y]; exact sub_eq_zero.mpr hxy
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      apply trace_eq_iff_eq
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      rw [htr x, ← trace_pow_two_pow (a * x) k.1, mul_pow]
    · intro heq x
      simp only [traceHyperplane, Set.mem_setOf_eq, semilinearAct, ← mul_assoc, heq, ← mul_pow,
        trace_pow_two_pow]
  have h2b : (Finset.univ.filter fun g : Fˣ × Fin m =>
      ∀ x : F, semilinearAct g x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a).card = m := by
    have hcard_eq : (Finset.univ.filter fun g : Fˣ × Fin m =>
        ∀ x : F, semilinearAct g x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun g _ => g.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ⟨α₁, k₁⟩ h₁ ⟨α₂, k₂⟩ h₂ hk
        dsimp only at hk; subst hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have heq1 := (hchar_H (α₁, k₁)).mp h₁
        have heq2 := (hchar_H (α₂, k₁)).mp h₂
        have hα : α₁ = α₂ := Units.ext (mul_left_cancel₀ ha (heq1.trans heq2.symm))
        rw [hα]
      · intro k _
        let α : Fˣ := Units.mk0 (a⁻¹ * a ^ (2 ^ k.1))
          (mul_ne_zero (inv_ne_zero ha) (pow_ne_zero _ ha))
        refine ⟨(α, k), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hchar_H]
        simp only [α, Units.val_mk0, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    simpa using hcard_eq
  -- Cardinality of `H_a` is `2^{m-1}`
  have hcard_H : (Finset.univ.filter fun x : F => x ∈ traceHyperplane a).card = 2 ^ (m - 1) := by
    -- `x ↦ Tr(a * x)` is a surjective `𝔽₂`-linear map `F → ZMod 2`, so its kernel has size `|F| / 2 = 2^{m-1}`
    let φ : F →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => Algebra.trace (ZMod 2) F (a * x)
        map_add' := fun x y => by rw [mul_add, map_add]
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [mul_smul_comm, map_smul, smul_eq_mul] }
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      have h01 : r = 0 ∨ r = 1 := by
        have : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
        exact this r
      rcases h01 with rfl | rfl
      · exact ⟨0, by simp⟩
      · have hex : ∃ y : F, Algebra.trace (ZMod 2) F (a * y) ≠ 0 := by
          by_contra hall; push Not at hall
          have hnd := traceForm_nondegenerate (ZMod 2) F
          exact ha (hnd.1 a hall)
        obtain ⟨y, hy⟩ := hex
        refine ⟨y, ?_⟩
        have h01' : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
        rcases h01' (φ y) with h0 | h1'
        · exact absurd h0 hy
        · exact h1'
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self] at hrn
    have hdimF : Module.finrank (ZMod 2) F = m := by
      have hcardF := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
      -- Use `Module.finBasis`
      let b := Module.finBasis (ZMod 2) F
      have hc : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
        rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [hcard] at hc
      exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hc).symm
    have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker φ) = m - 1 := by omega
    have hcard_ker : Fintype.card (LinearMap.ker φ) = 2 ^ (m - 1) := by
      let b := Module.finBasis (ZMod 2) (LinearMap.ker φ)
      rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin, hdim_ker]
    rw [← hcard_ker]
    refine Finset.card_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : LinearMap.ker φ))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h) ?_
    intro ⟨x, hx⟩ _
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  -- 3a. `|Stab_{AΓL}(H_a)| = 2^{m-1} * m`
  have h3a : (Finset.univ.filter fun g : (Fˣ × Fin m) × F =>
      ∀ x : F, affineSemilinearAct g x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a).card =
        2 ^ (m - 1) * m := by
    -- `(g, b)` stabilizes `H_a` iff `b ∈ H_a` and `g ∈ Stab_{ΓL}(H_a)`
    have hiff : ∀ g : (Fˣ × Fin m) × F,
        (∀ x : F, affineSemilinearAct g x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a) ↔
        (g.2 ∈ traceHyperplane a ∧
          ∀ x : F, semilinearAct g.1 x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a) := by
      intro ⟨g1, b⟩
      constructor
      · intro h
        have hb : b ∈ traceHyperplane a := by
          have h0 := (h 0).mpr (by simp [traceHyperplane])
          simpa [affineSemilinearAct, semilinearAct, zero_pow (Nat.pos_of_ne_zero (by positivity)).ne'] using h0
        refine ⟨hb, fun x => ?_⟩
        have hx := h x
        simp only [affineSemilinearAct, traceHyperplane, Set.mem_setOf_eq, mul_add, map_add] at hx hb ⊢
        rw [hb, add_zero] at hx
        exact hx
      · rintro ⟨hb, hg⟩ x
        have hx := hg x
        simp only [affineSemilinearAct, traceHyperplane, Set.mem_setOf_eq, mul_add, map_add] at hx hb ⊢
        rw [hb, add_zero]
        exact hx
    have hprod : (Finset.univ.filter fun g : (Fˣ × Fin m) × F =>
        ∀ x : F, affineSemilinearAct g x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a) =
        (Finset.univ.filter fun g1 : Fˣ × Fin m =>
          ∀ x : F, semilinearAct g1 x ∈ traceHyperplane a ↔ x ∈ traceHyperplane a) ×ˢ
        (Finset.univ.filter fun b : F => b ∈ traceHyperplane a) := by
      ext ⟨g1, b⟩
      simp [hiff, and_comm]
    rw [hprod, Finset.card_product, h2b, hcard_H, mul_comm]
  -- 3b. `|Stab_{AΓL}(F / ⟨v⟩)| = 2^m * m`
  have h3b : (Finset.univ.filter fun g : (Fˣ × Fin m) × F =>
      ∀ x : F, affineSemilinearAct g (x + v) - affineSemilinearAct g x = v).card = 2 ^ m * m := by
    have hiff : ∀ g : (Fˣ × Fin m) × F,
        (∀ x : F, affineSemilinearAct g (x + v) - affineSemilinearAct g x = v) ↔
        semilinearAct g.1 v = v := by
      intro ⟨⟨α, k⟩, b⟩
      have hlin : ∀ x : F, (x + v) ^ (2 ^ k.1) - x ^ (2 ^ k.1) = v ^ (2 ^ k.1) := by
        intro x
        have hadd : ∀ r : ℕ, ∀ u w : F, (u + w) ^ (2 ^ r) = u ^ (2 ^ r) + w ^ (2 ^ r) := by
          intro r
          induction r with
          | zero => intro u w; simp
          | succ r ih =>
            intro u w
            rw [pow_succ', pow_mul, pow_mul, pow_mul]
            have hfresh : (u + w) ^ 2 = u ^ 2 + w ^ 2 := by
              have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
              calc (u + w) ^ 2 = u ^ 2 + 2 * (u * w) + w ^ 2 := by ring
                _ = u ^ 2 + w ^ 2 := by rw [h2]; ring
            rw [hfresh, ih (u ^ 2) (w ^ 2)]
        rw [hadd k.1 x v, add_sub_cancel_left]
      constructor
      · intro h
        have h0 := h 0
        simpa [affineSemilinearAct, semilinearAct, hlin] using h0
      · intro hv' x
        simp only [affineSemilinearAct, semilinearAct]
        calc α.1 * (x + v) ^ (2 ^ k.1) + b - (α.1 * x ^ (2 ^ k.1) + b)
            = α.1 * ((x + v) ^ (2 ^ k.1) - x ^ (2 ^ k.1)) := by ring
          _ = α.1 * v ^ (2 ^ k.1) := by rw [hlin]
          _ = v := hv'
    have hprod : (Finset.univ.filter fun g : (Fˣ × Fin m) × F =>
        ∀ x : F, affineSemilinearAct g (x + v) - affineSemilinearAct g x = v) =
        (Finset.univ.filter fun g1 : Fˣ × Fin m => semilinearAct g1 v = v) ×ˢ
        (Finset.univ : Finset F) := by
      ext ⟨g1, b⟩; simp [hiff]
    rw [hprod, Finset.card_product, h2a, Finset.card_univ, hcard, mul_comm]
  -- 4. `4 ≤ m → m < 2^{m-1} - 1`
  have h4 : 4 ≤ m → m < 2 ^ (m - 1) - 1 := by
    intro hm4
    have hpow : ∀ k : ℕ, 3 ≤ k → k + 2 < 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk3 : k = 2
        · subst hk3; norm_num
        · have hk' : 3 ≤ k := by omega
          have := ih hk'
          rw [pow_succ]; omega
    have := hpow (m - 1) (by omega)
    omega
  exact ⟨h1a, h1b, h2a, h2b, h3a, h3b, h4⟩

/-! ## Part 3: `p`-Biased Walsh Basis, Falik–Samorodnitsky Identity, and Sharp-KKL ODE -/

/-- `p`-biased Walsh character `χ_S(x) = ∏_{i ∈ S} (x_i - p) / √(p(1-p))`. -/
noncomputable def walshChi {m : ℕ} (p : ℝ) (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, (boolToReal (x i) - p) / Real.sqrt (p * (1 - p))

/-- `p`-biased Fourier coefficient `f̂(S) = 𝔼_p[g · χ_S]`. -/
noncomputable def walshCoeff {m : ℕ} (p : ℝ) (g : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  muExpect p (fun x => g x * walshChi p S x)

/-- `p`-biased Dirichlet form `ℰ_p(g, g) = ∑_j p(1-p) 𝔼_p[(g(x^{j→1}) - g(x^{j→0}))²]`. -/
def dirichletForm {m : ℕ} (p : ℝ) (g : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ j : Fin m, p * (1 - p) *
    muExpect p (fun x => (g (setCoord x j true) - g (setCoord x j false)) ^ 2)

/-- Doob martingale coefficient `g_k(x) = 𝔼_p[Δ_k f | X_{<k}]`. -/
def doobCoeff {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) (k : Fin m)
    (x : Fin m → Bool) : ℝ :=
  muExpect p (fun y => discreteDeriv f k (fun i => if i.1 < k.1 then x i else y i))

/-- Orthonormality of the `p`-biased Walsh basis `{χ_S}`. -/
theorem walshChi_orthonormal {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S T : Finset (Fin m)) :
    muExpect p (fun x => walshChi p S x * walshChi p T x) = if S = T then 1 else 0 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hterm : ∀ x : Fin m → Bool,
      bernoulliProb p x * (walshChi p S x * walshChi p T x) =
        ∏ i : Fin m, (if x i then p else 1 - p) *
          ((if i ∈ S then (boolToReal (x i) - p) / Real.sqrt (p * (1 - p)) else 1) *
           (if i ∈ T then (boolToReal (x i) - p) / Real.sqrt (p * (1 - p)) else 1)) := by
    intro x
    unfold bernoulliProb walshChi
    have hprod_ite : ∀ (U : Finset (Fin m)),
        ∏ i ∈ U, (boolToReal (x i) - p) / Real.sqrt (p * (1 - p)) =
        ∏ i : Fin m, if i ∈ U then (boolToReal (x i) - p) / Real.sqrt (p * (1 - p)) else 1 := by
      intro U
      rw [← Finset.prod_filter]
      congr 1; ext i; simp
    rw [hprod_ite S, hprod_ite T, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  unfold muExpect
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin m) (bi : Bool) =>
    (if bi then p else 1 - p) *
      ((if i ∈ S then (boolToReal bi - p) / Real.sqrt (p * (1 - p)) else 1) *
       (if i ∈ T then (boolToReal bi - p) / Real.sqrt (p * (1 - p)) else 1)))]
  have hfactor : ∀ i : Fin m,
      ∑ bi : Bool, (if bi then p else 1 - p) *
        ((if i ∈ S then (boolToReal bi - p) / Real.sqrt (p * (1 - p)) else 1) *
         (if i ∈ T then (boolToReal bi - p) / Real.sqrt (p * (1 - p)) else 1)) =
      if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp only [hS, hT, ↓reduceIte, iff_self,
      true_iff, false_iff, not_true_eq_false, not_false_eq_true, boolToReal, Bool.false_eq_true]
    · have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpq.le
      field_simp [(Real.sqrt_pos.mpr hpq).ne']
      rw [hsq]; ring
    · field_simp [(Real.sqrt_pos.mpr hpq).ne']; ring
    · field_simp [(Real.sqrt_pos.mpr hpq).ne']; ring
    · ring
  simp_rw [hfactor]
  by_cases hST : S = T
  · subst hST; rw [if_pos rfl]
    apply Finset.prod_eq_one; intro i _; simp
  · rw [if_neg hST]
    have hex : ∃ i : Fin m, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra hall; push Not at hall
      exact hST (Finset.ext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Walsh–Fourier expansion of any function `g : (Fin m → Bool) → ℝ`. -/
theorem walsh_expansion {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    g x = ∑ S : Finset (Fin m), walshCoeff p g S * walshChi p S x := by
  -- Use `∑_S χ_S(x) χ_S(y) = 1_{x = y} / bernoulliProb p x`
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hbp_pos : ∀ y : Fin m → Bool, 0 < bernoulliProb p y := fun y =>
    Finset.prod_pos fun i _ => by cases y i <;> simp <;> linarith
  have hkernel : ∀ y : Fin m → Bool,
      bernoulliProb p y * ∑ S : Finset (Fin m), walshChi p S y * walshChi p S x =
        if y = x then 1 else 0 := by
    intro y
    have hsum_prod : ∑ S : Finset (Fin m), walshChi p S y * walshChi p S x =
        ∏ i : Fin m, (1 + ((boolToReal (y i) - p) / Real.sqrt (p * (1 - p))) *
          ((boolToReal (x i) - p) / Real.sqrt (p * (1 - p)))) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl; intro S _
      unfold walshChi; rw [Finset.prod_mul_distrib]
    rw [hsum_prod]
    unfold bernoulliProb
    rw [← Finset.prod_mul_distrib]
    have hcoord : ∀ i : Fin m,
        (if y i then p else 1 - p) *
          (1 + (boolToReal (y i) - p) / Real.sqrt (p * (1 - p)) *
            ((boolToReal (x i) - p) / Real.sqrt (p * (1 - p)))) =
        if y i = x i then 1 else 0 := by
      intro i
      have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpq.le
      cases hy : y i <;> cases hx : x i <;>
        simp only [boolToReal, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      · field_simp [(Real.sqrt_pos.mpr hpq).ne']; rw [hsq]; ring
      · field_simp [(Real.sqrt_pos.mpr hpq).ne']; rw [hsq]; ring
      · field_simp [(Real.sqrt_pos.mpr hpq).ne']; rw [hsq]; ring
      · field_simp [(Real.sqrt_pos.mpr hpq).ne']; rw [hsq]; ring
    simp_rw [hcoord]
    by_cases hyx : y = x
    · subst hyx; rw [if_pos rfl]; apply Finset.prod_eq_one; intro i _; simp
    · rw [if_neg hyx]
      have hex : ∃ i, y i ≠ x i := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  unfold walshCoeff muExpect
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrearr : ∑ y : Fin m → Bool, ∑ S : Finset (Fin m),
      bernoulliProb p y * (g y * walshChi p S y) * walshChi p S x =
      ∑ y : Fin m → Bool, g y *
        (bernoulliProb p y * ∑ S : Finset (Fin m), walshChi p S y * walshChi p S x) := by
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _; ring
  rw [hrearr]
  simp_rw [hkernel, mul_ite, mul_one, mul_zero]
  simp

/-- Parseval's identity in the `p`-biased Walsh basis: `𝔼_p[g²] = ∑_S f̂(S)²`. -/
theorem walsh_parseval {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin m → Bool) → ℝ) :
    muExpect p (fun x => g x ^ 2) = ∑ S : Finset (Fin m), walshCoeff p g S ^ 2 := by
  have hsq : ∀ x, g x ^ 2 = ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
      walshCoeff p g S * walshCoeff p g T * (walshChi p S x * walshChi p T x) := by
    intro x
    rw [sq, walsh_expansion hp0 hp1 g x, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro S _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T _; ring
  unfold muExpect
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  rw [Finset.sum_comm]
  have hinner : ∑ T : Finset (Fin m), ∑ x : Fin m → Bool,
      bernoulliProb p x * (walshCoeff p g S * walshCoeff p g T * (walshChi p S x * walshChi p T x)) =
      ∑ T : Finset (Fin m), walshCoeff p g S * walshCoeff p g T * (if S = T then 1 else 0) := by
    apply Finset.sum_congr rfl; intro T _
    rw [← walshChi_orthonormal hp0 hp1 S T]
    unfold muExpect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hinner]
  simp [sq]

/-- Variance in the `p`-biased Walsh basis: `Var_p(g) = ∑_{S ≠ ∅} f̂(S)²`. -/
theorem walsh_variance {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin m → Bool) → ℝ) :
    muVar p g = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin m)), walshCoeff p g S ^ 2 := by
  have hvar_eq : muVar p g = muExpect p (fun x => g x ^ 2) - (muExpect p g) ^ 2 := by
    unfold muVar
    have h : ∀ x, (g x - muExpect p g) ^ 2 = g x ^ 2 - 2 * muExpect p g * g x + (muExpect p g) ^ 2 := by
      intro x; ring
    simp_rw [h]
    rw [muExpect_add, muExpect_sub, muExpect_smul, muExpect_const]
    ring
  rw [hvar_eq, walsh_parseval hp0 hp1 g]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin m)))]
  have h0 : walshCoeff p g ∅ = muExpect p g := by simp [walshCoeff, walshChi]
  rw [h0]; ring

/-- Fourier coefficient of `g(setCoord x j true) - g(setCoord x j false)` is
`(p(1-p))^{-1/2} * f̂(S ∪ {j})` for `j ∉ S`, and `0` for `j ∈ S`. -/
lemma walshCoeff_discrete_diff {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin m → Bool) → ℝ) (j : Fin m) (S : Finset (Fin m)) :
    walshCoeff p (fun x => g (setCoord x j true) - g (setCoord x j false)) S =
      if j ∈ S then 0 else walshCoeff p g (insert j S) / Real.sqrt (p * (1 - p)) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  unfold walshCoeff muExpect
  rw [sum_pair_bitFlip j]
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    apply Finset.sum_eq_zero; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hsetT : setCoord x j true = x := by funext i; by_cases hi : i = j <;> simp [setCoord, hi, hx]
    have hsetF : setCoord x j false = bitFlip x j := by funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
    have hsetT' : setCoord (bitFlip x j) j true = x := by funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
    have hsetF' : setCoord (bitFlip x j) j false = bitFlip x j := by funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
    have hbp1 : bernoulliProb p x = p * ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
      unfold bernoulliProb; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hx]; simp
    have hbx : bitFlip x j j = false := by simp [bitFlip, hx]
    have hbp2 : bernoulliProb p (bitFlip x j) = (1 - p) * ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
      unfold bernoulliProb; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hbx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; apply Finset.prod_congr rfl; intro i hi; simp [bitFlip, Finset.ne_of_mem_erase hi]
    have hchi1 : walshChi p S x = ((1 - p) / Real.sqrt (p * (1 - p))) * walshChi p (S.erase j) x := by
      unfold walshChi; rw [← Finset.mul_prod_erase S _ hj, hx]; simp [boolToReal]
    have hchi2 : walshChi p S (bitFlip x j) = ((-p) / Real.sqrt (p * (1 - p))) * walshChi p (S.erase j) x := by
      unfold walshChi; rw [← Finset.mul_prod_erase S _ hj, hbx]
      simp only [boolToReal, Bool.false_eq_true, ↓reduceIte, zero_sub]
      congr 1; apply Finset.prod_congr rfl; intro i hi; simp [bitFlip, Finset.ne_of_mem_erase hi]
    dsimp only
    rw [hsetT, hsetF, hsetT', hsetF', hbp1, hbp2, hchi1, hchi2]
    ring
  · rw [if_neg hj]
    rw [sum_pair_bitFlip j, Finset.sum_div]
    apply Finset.sum_congr rfl; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hsetT : setCoord x j true = x := by funext i; by_cases hi : i = j <;> simp [setCoord, hi, hx]
    have hsetF : setCoord x j false = bitFlip x j := by funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
    have hsetT' : setCoord (bitFlip x j) j true = x := by funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
    have hsetF' : setCoord (bitFlip x j) j false = bitFlip x j := by funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
    have hbp1 : bernoulliProb p x = p * ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
      unfold bernoulliProb; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hx]; simp
    have hbx : bitFlip x j j = false := by simp [bitFlip, hx]
    have hbp2 : bernoulliProb p (bitFlip x j) = (1 - p) * ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
      unfold bernoulliProb; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hbx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; apply Finset.prod_congr rfl; intro i hi; simp [bitFlip, Finset.ne_of_mem_erase hi]
    have hchi_eq : walshChi p S (bitFlip x j) = walshChi p S x := by
      unfold walshChi; apply Finset.prod_congr rfl; intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [bitFlip, hij]
    have hchi_ins1 : walshChi p (insert j S) x = ((1 - p) / Real.sqrt (p * (1 - p))) * walshChi p S x := by
      unfold walshChi; rw [Finset.prod_insert hj, hx]; simp [boolToReal]
    have hchi_ins2 : walshChi p (insert j S) (bitFlip x j) =
        ((-p) / Real.sqrt (p * (1 - p))) * walshChi p S x := by
      unfold walshChi
      rw [Finset.prod_insert hj, hbx]
      change ((boolToReal false - p) / Real.sqrt (p * (1 - p))) * walshChi p S (bitFlip x j) = _
      rw [hchi_eq]
      simp only [boolToReal, Bool.false_eq_true, ↓reduceIte, zero_sub]
      rfl
    have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpq.le
    dsimp only
    rw [hsetT, hsetF, hsetT', hsetF', hbp1, hbp2, hchi_eq, hchi_ins1, hchi_ins2]
    field_simp [(Real.sqrt_pos.mpr hpq).ne']
    rw [hsq]; ring

/-- Fourier formula for the `p`-biased Dirichlet form:
`ℰ_p(g, g) = ∑_S |S| f̂(S)²`. -/
theorem dirichletForm_eq_walsh {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin m → Bool) → ℝ) :
    dirichletForm p g = ∑ S : Finset (Fin m), (S.card : ℝ) * walshCoeff p g S ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  unfold dirichletForm
  have hj : ∀ j : Fin m,
      p * (1 - p) * muExpect p (fun x => (g (setCoord x j true) - g (setCoord x j false)) ^ 2) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => j ∈ S), walshCoeff p g S ^ 2 := by
    intro j
    rw [walsh_parseval hp0 hp1]
    simp_rw [walshCoeff_discrete_diff hp0 hp1 g j]
    rw [Finset.mul_sum]
    have hterm : ∀ S : Finset (Fin m),
        p * (1 - p) * (if j ∈ S then (0 : ℝ) else walshCoeff p g (insert j S) / Real.sqrt (p * (1 - p))) ^ 2 =
        if j ∉ S then walshCoeff p g (insert j S) ^ 2 else 0 := by
      intro S
      by_cases h : j ∈ S
      · simp [h]
      · simp only [h, ↓reduceIte, not_false_eq_true, div_pow, Real.sq_sqrt hpq.le]
        field_simp [hpq.ne']
    simp_rw [hterm]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin m) => j ∉ S)]
    refine Finset.sum_nbij (fun S => insert j S) ?_ ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_insert_self j S⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      have := congr_arg (fun T => T.erase j) heq
      simpa [Finset.erase_insert hS₁.2, Finset.erase_insert hS₂.2] using this
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter] at hT
      refine ⟨T.erase j, ?_, Finset.insert_erase hT.2⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.notMem_erase j T⟩
    · intro _ _; rfl
  simp_rw [hj]
  -- Swap sum over `j` and `S`
  have hswap : ∑ j : Fin m, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => j ∈ S),
      walshCoeff p g S ^ 2 =
      ∑ S : Finset (Fin m), ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ∈ S),
        walshCoeff p g S ^ 2 := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl; intro S _
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : Finset.univ.filter (fun j : Fin m => j ∈ S) = S := by ext j; simp
  rw [hfilt]

/-- Fourier coefficients of the Doob martingale coefficient `doobCoeff p f k`:
supported on sets `S` with `∀ i ∈ S, i.1 < k.1`, with value `(p(1-p))^{-1/2} f̂(insert k S)`. -/
lemma walshCoeff_doobCoeff {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (Fin m → Bool) → Bool) (k : Fin m) (S : Finset (Fin m)) :
    walshCoeff p (doobCoeff p f k) S =
      if (∀ i ∈ S, i.1 < k.1) then
        walshCoeff p (fun x => boolToReal (f x)) (insert k S) / Real.sqrt (p * (1 - p))
      else 0 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  -- Key: `doobCoeff p f k x` only depends on `x i` for `i.1 < k.1`, and equals
  -- `𝔼_{y}[(discreteDeriv f k) (mix x y)]` where `mix x y i = if i.1 < k.1 then x i else y i`.
  -- For any `h : (Fin m → Bool) → ℝ`, `walshCoeff p (fun x => muExpect p (fun y => h (mix x y))) S = if (∀ i ∈ S, i.1 < k.1) then walshCoeff p h S else 0`.
  have hcond : ∀ (h : (Fin m → Bool) → ℝ),
      walshCoeff p (fun x => muExpect p (fun y => h (fun i => if i.1 < k.1 then x i else y i))) S =
        if (∀ i ∈ S, i.1 < k.1) then walshCoeff p h S else 0 := by
    intro h
    -- Express `h (mix x y)` in Walsh basis: `∑ T, ĥ(T) * χ_T(mix x y)`.
    -- `χ_T(mix x y) = χ_{T_<k}(x) * χ_{T_≥k}(y)`. Taking `𝔼_y` kills `T_≥k ≠ ∅`!
    have hexp_mix : ∀ x : Fin m → Bool,
        muExpect p (fun y => h (fun i => if i.1 < k.1 then x i else y i)) =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => ∀ i ∈ T, i.1 < k.1),
            walshCoeff p h T * walshChi p T x := by
      intro x
      have h1 : ∀ y, h (fun i => if i.1 < k.1 then x i else y i) =
          ∑ T : Finset (Fin m), walshCoeff p h T *
            (walshChi p (T.filter fun i => i.1 < k.1) x *
             walshChi p (T.filter fun i => ¬i.1 < k.1) y) := by
        intro y
        rw [walsh_expansion hp0 hp1 h]
        apply Finset.sum_congr rfl; intro T _
        congr 1
        unfold walshChi
        rw [← Finset.prod_filter_mul_prod_filter_not T (fun i : Fin m => i.1 < k.1)]
        congr 1
        · apply Finset.prod_congr rfl; intro i hi
          rw [Finset.mem_filter] at hi; simp [hi.2]
        · apply Finset.prod_congr rfl; intro i hi
          rw [Finset.mem_filter] at hi; simp [hi.2]
      unfold muExpect
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ T : Finset (Fin m),
          ∑ y : Fin m → Bool, bernoulliProb p y *
            (walshCoeff p h T * (walshChi p (T.filter fun i => i.1 < k.1) x *
              walshChi p (T.filter fun i => ¬i.1 < k.1) y)) =
          if (∀ i ∈ T, i.1 < k.1) then walshCoeff p h T * walshChi p T x else 0 := by
        intro T
        have hpull : ∑ y : Fin m → Bool, bernoulliProb p y *
            (walshCoeff p h T * (walshChi p (T.filter fun i => i.1 < k.1) x *
              walshChi p (T.filter fun i => ¬i.1 < k.1) y)) =
            walshCoeff p h T * walshChi p (T.filter fun i => i.1 < k.1) x *
              muExpect p (fun y => walshChi p (T.filter fun i => ¬i.1 < k.1) y * walshChi p ∅ y) := by
          unfold muExpect
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _; simp [walshChi]; ring
        rw [hpull, walshChi_orthonormal hp0 hp1]
        by_cases hall : ∀ i ∈ T, i.1 < k.1
        · have hempty : T.filter (fun i => ¬i.1 < k.1) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
            exact hall i
          have hfull : T.filter (fun i => i.1 < k.1) = T := by
            ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hall i
          rw [if_pos hall, if_pos hempty, hfull, mul_one]
        · have hne : T.filter (fun i => ¬i.1 < k.1) ≠ ∅ := by
            intro hemp; apply hall; intro i hi
            by_contra hnot
            have : i ∈ T.filter (fun i => ¬i.1 < k.1) := Finset.mem_filter.mpr ⟨hi, hnot⟩
            rw [hemp] at this; exact Finset.notMem_empty i this
          rw [if_neg hall, if_neg hne, mul_zero]
      simp_rw [hinner]
      rw [← Finset.sum_filter]
    unfold walshCoeff
    simp_rw [hexp_mix]
    unfold muExpect
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner2 : ∀ T : Finset (Fin m),
        ∑ x : Fin m → Bool, bernoulliProb p x * (walshCoeff p h T * walshChi p T x * walshChi p S x) =
        walshCoeff p h T * (if T = S then 1 else 0) := by
      intro T
      rw [← walshChi_orthonormal hp0 hp1 T S]
      unfold muExpect; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    simp_rw [hinner2, mul_ite, mul_one, mul_zero]
    simp [walshCoeff, muExpect]
  rw [show doobCoeff p f k = fun x => muExpect p (fun y => discreteDeriv f k (fun i => if i.1 < k.1 then x i else y i)) from rfl]
  rw [hcond (discreteDeriv f k)]
  by_cases hall : ∀ i ∈ S, i.1 < k.1
  · rw [if_pos hall, if_pos hall]
    have hk_not : k ∉ S := fun hk => lt_irrefl k.1 (hall k hk)
    unfold discreteDeriv
    rw [walshCoeff_discrete_diff hp0 hp1 (fun x => boolToReal (f x)) k S, if_neg hk_not]
  · rw [if_neg hall, if_neg hall]

/-- **Proposition 2(3a)** (`prop:bch_obstruction`, Part 3): Exact general-`p` Falik–Samorodnitsky
Doob martingale Dirichlet identity:
`∑_k ℰ_p(g_k, g_k) = (∑_j I_j(p)) - Var_p(f) / (p(1 - p))`. -/
theorem falik_samorodnitsky_identity {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : (Fin m → Bool) → Bool} (hf : MonotoneBool f) :
    ∑ k : Fin m, dirichletForm p (doobCoeff p f k) =
      (∑ j : Fin m, influence f j p) - muVar p (fun x => boolToReal (f x)) / (p * (1 - p)) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  -- Express `∑_k ℰ_p(g_k, g_k)` in the `p`-biased Walsh basis:
  -- For each nonempty `T`, let `k = max T`; then `T = insert k (T.erase k)` with all elements of `T.erase k` `< k`.
  have hk_dir : ∀ k : Fin m,
      dirichletForm p (doobCoeff p f k) =
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => k ∈ T ∧ ∀ i ∈ T, i.1 ≤ k.1),
          ((T.card : ℝ) - 1) * walshCoeff p (fun x => boolToReal (f x)) T ^ 2) / (p * (1 - p)) := by
    intro k
    rw [dirichletForm_eq_walsh hp0 hp1]
    simp_rw [walshCoeff_doobCoeff hp0 hp1 f k]
    have hterm : ∀ S : Finset (Fin m),
        (S.card : ℝ) * (if (∀ i ∈ S, i.1 < k.1) then
          walshCoeff p (fun x => boolToReal (f x)) (insert k S) / Real.sqrt (p * (1 - p)) else 0) ^ 2 =
        if (∀ i ∈ S, i.1 < k.1) then
          ((S.card : ℝ) * walshCoeff p (fun x => boolToReal (f x)) (insert k S) ^ 2) / (p * (1 - p))
        else 0 := by
      intro S
      by_cases h : ∀ i ∈ S, i.1 < k.1
      · rw [if_pos h, if_pos h, div_pow, Real.sq_sqrt hpq.le]; ring
      · rw [if_neg h, if_neg h]; norm_num
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_nbij (fun S => insert k S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      refine ⟨Finset.mem_univ _, Finset.mem_insert_self k S, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact le_rfl
      · exact (hS.2 i hiS).le
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      have hk1 : k ∉ S₁ := fun hk => lt_irrefl k.1 (hS₁.2 k hk)
      have hk2 : k ∉ S₂ := fun hk => lt_irrefl k.1 (hS₂.2 k hk)
      have := congr_arg (fun T => T.erase k) heq
      simpa [Finset.erase_insert hk1, Finset.erase_insert hk2] using this
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter] at hT
      refine ⟨T.erase k, ?_, Finset.insert_erase hT.2.1⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      have hle : i.1 ≤ k.1 := hT.2.2 i (Finset.mem_of_mem_erase hi)
      exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
    · intro S hS
      rw [Finset.mem_filter] at hS
      have hkS : k ∉ S := fun hk => lt_irrefl k.1 (hS.2 k hk)
      rw [Finset.card_insert_of_notMem hkS]
      push_cast; ring
  simp_rw [hk_dir, ← Finset.sum_div]
  -- Every nonempty `T` has a unique maximum element `k : Fin m`, so the disjoint union over `k`
  -- covers `Finset.univ.erase ∅`.
  have hpart : ∑ k : Fin m,
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => k ∈ T ∧ ∀ i ∈ T, i.1 ≤ k.1),
        ((T.card : ℝ) - 1) * walshCoeff p (fun x => boolToReal (f x)) T ^ 2 =
      ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
        ((T.card : ℝ) - 1) * walshCoeff p (fun x => boolToReal (f x)) T ^ 2 := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨k, hkT, _⟩; exact ⟨Finset.ne_empty_of_mem hkT, trivial⟩
      · intro hne
        have hne' : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne.1
        exact ⟨T.max' hne', Finset.max'_mem T hne', fun i hi => Finset.le_max' T i hi⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_filter] at hT1 hT2
      have h1 : k₁.1 ≤ k₂.1 := hT2.2.2 k₁ hT1.2.1
      have h2 : k₂.1 ≤ k₁.1 := hT1.2.2 k₂ hT2.2.1
      exact hne (Fin.ext (le_antisymm h1 h2))
  rw [hpart]
  -- Now compare with `dirichletForm p (boolToReal ∘ f) / (p(1-p)) - muVar p (boolToReal ∘ f) / (p(1-p))`
  -- For monotone `f`, `(f(x^{j→1}) - f(x^{j→0}))² = 1_{f(x^{j→1}) ≠ f(x^{j→0})}`, so `dirichletForm p (boolToReal ∘ f) = p(1-p) * ∑_j influence f j p`!
  have hdir_inf : dirichletForm p (fun x => boolToReal (f x)) =
      p * (1 - p) * ∑ j : Fin m, influence f j p := by
    unfold dirichletForm influence
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    congr 1; congr 1; funext x
    have hle : f (setCoord x j false) = true → f (setCoord x j true) = true := by
      apply hf; intro i hi
      by_cases hij : i = j
      · subst hij; simp [setCoord]
      · simpa [setCoord, hij] using hi
    cases hF : f (setCoord x j false) <;> cases hT : f (setCoord x j true)
    · simp [boolToReal, hF, hT]
    · simp [boolToReal, hF, hT]
    · exfalso; exact Bool.false_ne_true (hT ▸ hle hF)
    · simp [boolToReal, hF, hT]
  have hdir_walsh := dirichletForm_eq_walsh hp0 hp1 (fun x => boolToReal (f x))
  rw [hdir_inf] at hdir_walsh
  have hsum_inf : ∑ j : Fin m, influence f j p =
      (∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
        (T.card : ℝ) * walshCoeff p (fun x => boolToReal (f x)) T ^ 2) / (p * (1 - p)) := by
    rw [eq_div_iff hpq.ne', mul_comm, hdir_walsh]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin m)))]
    simp
  rw [hsum_inf, walsh_variance hp0 hp1, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1; apply Finset.sum_congr rfl; intro T _; ring

/-- **Proposition 2(3b)** (`prop:bch_obstruction`, Part 3): Conditional sharp-KKL integral
for `R ≥ 1/2` gives `∫_ε^{1-R} ds / (s ln(1/s)) = ln(ln(1/ε) / ln(1/(1-R)))`, whose root
against `ln(2 - τ)` is `ε = (1 - R)^{2 - τ}`. -/
theorem conditional_sharp_kkl_root {R τ ε : ℝ}
    (hR_ge : 1 / 2 ≤ R) (hR_lt : R < 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 - R) :
    (∀ s ∈ Set.Icc ε (1 - R),
      max (s * Real.log (1 / s)) ((1 - s) * Real.log (1 / (1 - s))) = s * Real.log (1 / s)) ∧
    ∫ s in ε..(1 - R), 1 / (s * Real.log (1 / s)) =
      Real.log (Real.log (1 / ε) / Real.log (1 / (1 - R))) ∧
    (Real.log (Real.log (1 / ε) / Real.log (1 / (1 - R))) = Real.log (2 - τ) ↔
      ε = (1 - R) ^ (2 - τ)) := by
  have h1mR_pos : 0 < 1 - R := by linarith
  have h1mR_le : 1 - R ≤ 1 / 2 := by linarith
  have hlog_1mR_pos : 0 < Real.log (1 / (1 - R)) :=
    Real.log_pos ((one_lt_div h1mR_pos).mpr (by linarith))
  have hlog_eps_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  -- 1. On `[ε, 1 - R] ⊆ (0, 1/2]`, `s * log(1/s) ≥ (1-s) * log(1/(1-s))`?
  -- Wait: check at `s = 1/4`: `(1/4) ln 4 = 0.3466`, `(3/4) ln(4/3) = 0.2158` — YES! `s ln(1/s) ≥ (1-s) ln(1/(1-s))` for `s ∈ (0, 1/2]`!
  -- Proof: `φ(s) = s ln(1/s) - (1-s) ln(1/(1-s))` has `φ(0+) = 0`, `φ(1/2) = 0`, and `φ''(s) = -1/s + 1/(1-s) ≤ 0` on `(0, 1/2]`, so `φ` is concave on `(0, 1/2]`!
  have hmax : ∀ s ∈ Set.Icc ε (1 - R),
      max (s * Real.log (1 / s)) ((1 - s) * Real.log (1 / (1 - s))) = s * Real.log (1 / s) := by
    intro s hs
    apply max_eq_left
    have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
    have hs_half : s ≤ 1 / 2 := le_trans hs.2 h1mR_le
    -- Direct elementary proof via `log x ≤ x - 1`:
    -- Wait: `(1 - s) log(1/(1-s)) ≤ s log(1/s)` ↔ `log(1/(1-s)) ≤ (s/(1-s)) log(1/s)`!
    -- Even better: `g(t) = (1 - t) log(1/(1-t)) - t log(1/t)` has `g(1/2) = 0` and
    -- `g'(t) = 1 - log(1/(1-t)) - (-1 + log(1/t))`? Wait: `d/dt [t ln(1/t)] = -ln t - 1`,
    -- `d/dt [(1-t) ln(1/(1-t))] = ln(1-t) + 1`, so `g'(t) = ln(1-t) + ln t + 2 = ln(t(1-t)) + 2`.
    -- Wait: `g'(1/2) = ln(1/4) + 2 = 2 - 2 ln 2 > 0`, while `g'(t) → -∞` as `t → 0+`, so `g` is NOT monotone, it's convex (`g''(t) = 1/t - 1/(1-t) ≥ 0` on `(0, 1/2]`)!
    -- Since `g(0+) = 0`, `g(1/2) = 0`, and `g` is convex on `[0, 1/2]`, `g(s) ≤ 0`!
    -- Let's prove `ConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) g` directly with `g 0 = 0`, `g (1/2) = 0`!
    let g : ℝ → ℝ := fun t => (1 - t) * Real.log (1 / (1 - t)) - t * Real.log (1 / t)
    have hgd1 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt g (Real.log (1 - t) + Real.log t + 2) t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have h1t0 : 0 < 1 - t := by linarith [ht.2]
      have hg_eq : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
          g u = -(1 - u) * Real.log (1 - u) + u * Real.log u := by
        intro u hu
        dsimp [g]; rw [one_div, Real.log_inv, one_div, Real.log_inv]; ring
      have h1 : HasDerivAt (fun u => -(1 - u) * Real.log (1 - u)) (Real.log (1 - t) + 1) t := by
        have ha : HasDerivAt (fun u : ℝ => -(1 - u)) 1 t := by
          have hfn : (fun u : ℝ => -(1 - u)) = fun u => u - 1 := by funext u; ring
          rw [hfn]
          simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_const t (1 : ℝ))
        have hb : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t := by
          have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
            simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
          exact hsub.log h1t0.ne'
        convert ha.mul hb using 1
        field_simp [h1t0.ne']
      have h2 : HasDerivAt (fun u => u * Real.log u) (Real.log t + 1) t := by
        convert (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne') using 1
        field_simp [ht0.ne']
      have hsum := h1.fun_add h2
      have hev : g =ᶠ[𝓝 t] fun u => -(1 - u) * Real.log (1 - u) + u * Real.log u := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with u hu using hg_eq u hu
      convert hsum.congr_of_eventuallyEq hev using 1; ring
    have hgd2 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt (fun u => Real.log (1 - u) + Real.log u + 2) (-1 / (1 - t) + 1 / t) t := by
      intro t ht
      have h1 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t := by
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
          simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        exact hsub.log (by linarith [ht.2])
      have h2 : HasDerivAt (fun u : ℝ => Real.log u) (1 / t) t := by
        simpa [one_div] using Real.hasDerivAt_log ht.1.ne'
      simpa using (h1.fun_add h2).fun_add (hasDerivAt_const t (2 : ℝ))
    have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) g := by
      apply convexOn_of_deriv2_nonneg (convex_Icc 0 (1 / 2))
      · -- Continuity of `g` on `[0, 1/2]`
        have hg_eq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
            g t = -(1 - t) * Real.log (1 - t) + t * Real.log t := by
          intro t _
          dsimp [g]; rw [one_div, Real.log_inv, one_div, Real.log_inv]; ring
        refine ContinuousOn.congr ?_ hg_eq
        have hc1 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
        have hc2 : Continuous (fun t : ℝ => -(1 - t) * Real.log (1 - t)) := by
          have : (fun t : ℝ => -(1 - t) * Real.log (1 - t)) =
              fun t => -((1 - t) * Real.log (1 - t)) := by funext t; ring
          rw [this]
          exact (hc1.comp (continuous_const.sub continuous_id)).neg
        exact (hc2.add hc1).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hgd1 t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hev : deriv g =ᶠ[𝓝 t] fun u => Real.log (1 - u) + Real.log u + 2 := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with u hu using (hgd1 u hu).deriv
        exact ((hgd2 t ht).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hev : deriv g =ᶠ[𝓝 t] fun u => Real.log (1 - u) + Real.log u + 2 := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with u hu using (hgd1 u hu).deriv
        change 0 ≤ deriv (deriv g) t
        rw [((hgd2 t ht).congr_of_eventuallyEq hev).deriv]
        have ht0 : 0 < t := ht.1
        have h1t : 0 < 1 - t := by linarith [ht.2]
        have : -1 / (1 - t) + 1 / t = (1 - 2 * t) / (t * (1 - t)) := by
          field_simp [ht0.ne', h1t.ne']; ring
        rw [this]
        exact div_nonneg (by linarith [ht.2]) (mul_pos ht0 h1t).le
    have hsec := hconv.2 (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (show 0 ≤ 1 - 2 * s by linarith) (show 0 ≤ 2 * s by linarith) (by ring)
    have hg0 : g 0 = 0 := by simp [g]
    have hg_half : g (1 / 2) = 0 := by dsimp [g]; norm_num
    have hcomb : (1 - 2 * s) • (0 : ℝ) + (2 * s) • (1 / 2 : ℝ) = s := by simp [smul_eq_mul]; ring
    rw [hcomb, hg0, hg_half, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero] at hsec
    dsimp [g] at hsec
    linarith
  -- 2. FTC for `∫_ε^{1-R} ds / (s ln(1/s)) = ln(ln(1/ε) / ln(1/(1-R)))`
  have hint : ∫ s in ε..(1 - R), 1 / (s * Real.log (1 / s)) =
      Real.log (Real.log (1 / ε) / Real.log (1 / (1 - R))) := by
    let F : ℝ → ℝ := fun s => -Real.log (Real.log (1 / s))
    have hF_deriv : ∀ s ∈ Set.uIcc ε (1 - R),
        HasDerivAt F (1 / (s * Real.log (1 / s))) s := by
      intro s hs
      rw [Set.uIcc_of_le hε_le] at hs
      have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 (by linarith)
      have hlog_pos : 0 < Real.log (1 / s) := Real.log_pos ((one_lt_div hs0).mpr hs1)
      have h1 : HasDerivAt (fun u : ℝ => Real.log (1 / u)) (-1 / s) s := by
        have hinv : HasDerivAt (fun u : ℝ => 1 / u) (-1 / s ^ 2) s := by
          have hfn : (fun u : ℝ => 1 / u) = fun u => u⁻¹ := by funext u; rw [one_div]
          rw [hfn]
          convert hasDerivAt_inv hs0.ne' using 1
          ring
        convert hinv.log (one_div_pos.mpr hs0).ne' using 1
        field_simp [hs0.ne']
      convert (h1.log hlog_pos.ne').neg using 1
      field_simp [hs0.ne', hlog_pos.ne']
    have hcont : ContinuousOn (fun s => 1 / (s * Real.log (1 / s))) (Set.Icc ε (1 - R)) := by
      apply ContinuousOn.div continuousOn_const
      · apply ContinuousOn.mul continuousOn_id
        apply ContinuousOn.log (continuousOn_const.div continuousOn_id fun s (hs : s ∈ Set.Icc ε (1 - R)) => (lt_of_lt_of_le hε0 hs.1).ne')
        intro s hs; exact (one_div_pos.mpr (lt_of_lt_of_le hε0 hs.1)).ne'
      · intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
        have hlogp : 0 < Real.log (1 / s) := Real.log_pos ((one_lt_div hs0).mpr (by linarith [hs.2]))
        exact (mul_pos hs0 hlogp).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hcont.intervalIntegrable_of_Icc hε_le)]
    dsimp [F]
    rw [Real.log_div hlog_eps_pos.ne' hlog_1mR_pos.ne']
    ring
  -- 3. Root equivalence
  have hroot : Real.log (Real.log (1 / ε) / Real.log (1 / (1 - R))) = Real.log (2 - τ) ↔
      ε = (1 - R) ^ (2 - τ) := by
    have h2τ : 0 < 2 - τ := by linarith
    have hlog1 : Real.log (Real.log (1 / ε) / Real.log (1 / (1 - R))) = Real.log (2 - τ) ↔
        Real.log (1 / ε) / Real.log (1 / (1 - R)) = 2 - τ :=
      Real.log_injOn_pos.eq_iff (div_pos hlog_eps_pos hlog_1mR_pos) h2τ
    rw [hlog1, div_eq_iff hlog_1mR_pos.ne']
    have hpow_log : Real.log (1 / (1 - R) ^ (2 - τ)) = (2 - τ) * Real.log (1 / (1 - R)) := by
      rw [one_div, Real.log_inv, Real.log_rpow h1mR_pos, one_div, Real.log_inv]; ring
    have hlog2 : Real.log (1 / ε) = Real.log (1 / (1 - R) ^ (2 - τ)) ↔
        1 / ε = 1 / (1 - R) ^ (2 - τ) :=
      Real.log_injOn_pos.eq_iff (one_div_pos.mpr hε0)
        (one_div_pos.mpr (Real.rpow_pos_of_pos h1mR_pos _))
    rw [← hpow_log, hlog2]
    constructor <;> intro h
    · simpa [one_div] using congr_arg Inv.inv h
    · rw [h]
  exact ⟨hmax, hint, hroot⟩

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
