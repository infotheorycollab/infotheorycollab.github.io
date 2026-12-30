import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.AcyclicBrooks
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas

/-!
# Theorem 6, Part 2: Characteristic-`p` Negacyclic FHLT Family

Formalizes `thm:sparse-packing` (Part 2) and Appendix B.1 from
`paper/sperner-capacity-directed-graphs/main.tex`:
- Bi-infinite sequence `fhltSeq p s : ℤ → ZMod p` for prime `p ≥ 2` and `s ≥ 1` with
  `q = p^s`, `r = q + 1`, `m = q * r + 1`, satisfying `f(0) = 1`, `f(1) = ... = f(r-1) = 0`,
  `f(j + r) = f(j + 1) - f(j)`, and `f(j + m) = -f(j)` (via Frobenius in char `p`).
- Exact block structure induction, fooling property `M_{ij} M_{ji} = 0` (`i ≠ j`),
  exact rank `r`, and Lucas's theorem uniform row/column weight `(p(p+1)/2)^s + 1`.
- Strict monotonicity of `θ_p = ln p / ln(p(p+1)/2)` for primes `p ≥ 2`, certified
  decimal intervals for `θ_2, θ_3, θ_5`, and `θ_p → 1/2`.
-/

noncomputable section

open scoped BigOperators Classical Matrix

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory

section NegacyclicRecurrence

variable (p s : ℕ) [Fact (Nat.Prime p)]

/-- Forward recurrence `fNat p s : ℕ → ZMod p` with `r = p^s + 1`:
    `f(0) = 1`, `f(k) = 0` for `1 ≤ k < r`, `f(j + r) = f(j + 1) - f(j)`. -/
def fhltNat (n : ℕ) : ZMod p :=
  let r := p ^ s + 1
  if n = 0 then 1
  else if n < r then 0
  else fhltNat (n - r + 1) - fhltNat (n - r)
termination_by n
decreasing_by
  all_goals
    have hr : 2 ≤ p ^ s + 1 := by
      have hp : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
      have hps : 1 ≤ p ^ s := Nat.one_le_pow s p hp
      omega
    omega

theorem fhltNat_zero : fhltNat p s 0 = 1 := by
  rw [fhltNat]
  simp

theorem fhltNat_init {k : ℕ} (hk0 : 1 ≤ k) (hkr : k < p ^ s + 1) :
    fhltNat p s k = 0 := by
  rw [fhltNat]
  have h0 : k ≠ 0 := by omega
  simp [h0, hkr]

theorem fhltNat_rec (j : ℕ) :
    fhltNat p s (j + (p ^ s + 1)) = fhltNat p s (j + 1) - fhltNat p s j := by
  conv_lhs => rw [fhltNat]
  have h1 : j + (p ^ s + 1) ≠ 0 := by omega
  have h2 : ¬ j + (p ^ s + 1) < p ^ s + 1 := by omega
  simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]

/-- Exact block structure of `fhltNat p s` for `0 ≤ j < p^s`:
    - `f(j r) = (-1)^j`
    - `f(j r + a) = 0` for `1 ≤ a ≤ r - 1 - j`
    - `f(j r + r - i) = (-1)^{j - i + 1} * C(j, i)` for `1 ≤ i ≤ j`. -/
theorem fhltNat_block_structure (hs : 1 ≤ s) :
    let q := p ^ s
    let r := q + 1
    ∀ j : ℕ, j < q →
      fhltNat p s (j * r) = (-1 : ZMod p) ^ j ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ r - 1 - j → fhltNat p s (j * r + a) = 0) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ j →
        fhltNat p s (j * r + r - i) = (-1 : ZMod p) ^ (j - i + 1) * (Nat.choose j i : ZMod p)) := by
  intro q r j
  induction j with
  | zero =>
    intro _
    refine ⟨by simpa using fhltNat_zero p s, ?_, ?_⟩
    · intro a ha1 ha2
      simpa using fhltNat_init p s ha1 (by omega)
    · intro i hi1 hi0
      omega
  | succ j ih =>
    intro hj1
    have hj : j < q := by omega
    obtain ⟨h0, hzero, hbinom⟩ := ih hj
    have hrec_eq : (j + 1) * r = j * r + r := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec_eq, fhltNat_rec, hzero 1 le_rfl (by omega), h0]
      simp [pow_succ]
    · intro a ha1 ha2
      have hidx : (j + 1) * r + a = (j * r + a) + r := by ring
      rw [hidx, fhltNat_rec]
      have hz1 : fhltNat p s (j * r + a + 1) = 0 := by
        have := hzero (a + 1) (by omega) (by omega)
        simpa [add_assoc] using this
      have hz2 : fhltNat p s (j * r + a) = 0 := hzero a ha1 (by omega)
      rw [hz1, hz2, sub_self]
    · intro i hi1 hij1
      have hidx : (j + 1) * r + r - i = (j * r + r - i) + r := by omega
      rw [hidx, fhltNat_rec]
      by_cases hi_eq1 : i = 1
      · subst hi_eq1
        have hstep1 : j * r + r - 1 + 1 = (j + 1) * r := by omega
        rw [hstep1, hrec_eq, fhltNat_rec, hzero 1 le_rfl (by omega), h0]
        by_cases hj0 : j = 0
        · subst hj0
          rw [show 0 * r + r - 1 = r - 1 by omega]
          have hzr : fhltNat p s (r - 1) = 0 := by
            have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
            have hq2 : 2 ≤ q := by
              calc 2 ≤ p := hp
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs
            exact fhltNat_init p s (by omega) (by omega)
          rw [hzr]
          simp
        · have hj1' : 1 ≤ j := by omega
          rw [hbinom 1 le_rfl hj1']
          simp only [Nat.choose_one_right, Nat.sub_self, zero_add, pow_one, Nat.cast_add, Nat.cast_one]
          have hpow : (-1 : ZMod p) ^ (j - 1 + 1) = (-1 : ZMod p) ^ j := by
            congr 1; omega
          rw [hpow, show (0 : ZMod p) - (-1 : ZMod p) ^ j = (-1 : ZMod p) ^ (j + 1) by
            rw [pow_succ]; ring]
          rw [show j + 1 - 1 + 1 = j + 1 by omega, pow_succ]
          ring
      · by_cases hij : i ≤ j
        · have hstep1 : j * r + r - i + 1 = j * r + r - (i - 1) := by omega
          rw [hstep1, hbinom (i - 1) (by omega) (by omega), hbinom i hi1 hij]
          have hcho : (Nat.choose (j + 1) i : ZMod p) =
              (Nat.choose j (i - 1) : ZMod p) + (Nat.choose j i : ZMod p) := by
            have h : Nat.choose (j + 1) i = Nat.choose j (i - 1) + Nat.choose j i := by
              have := Nat.choose_succ_succ j (i - 1)
              simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hi1] at this
              exact this
            rw [h, Nat.cast_add]
          rw [hcho]
          have he1 : j - (i - 1) + 1 = j + 1 - i + 1 := by omega
          have he2 : j + 1 - i + 1 = (j - i + 1) + 1 := by omega
          rw [he1, he2, pow_succ]
          ring
        · have hi_eq : i = j + 1 := by omega
          subst hi_eq
          have hstep1 : j * r + r - (j + 1) + 1 = j * r + r - j := by omega
          have hstep2 : j * r + r - (j + 1) = j * r + (r - 1 - j) := by omega
          rw [hstep1, hstep2]
          have hz : fhltNat p s (j * r + (r - 1 - j)) = 0 :=
            hzero (r - 1 - j) (by omega) le_rfl
          rw [hz, sub_zero]
          have hj1' : 1 ≤ j := by omega
          rw [hbinom j hj1' le_rfl]
          simp [Nat.choose_self]

/-- Value at `k = q * r`: `fhltNat p s (q * r) = (-1)^q`. -/
theorem fhltNat_qr (hs : 1 ≤ s) :
    let q := p ^ s
    let r := q + 1
    fhltNat p s (q * r) = (-1 : ZMod p) ^ q := by
  intro q r
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hq2 : 2 ≤ q := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs
  have hblock := fhltNat_block_structure p s hs (q - 1) (by omega)
  have hqr : q * r = (q - 1) * r + r := by
    have : q = (q - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [hqr, fhltNat_rec, hblock.2.1 1 le_rfl (by omega), hblock.1]
  have hq' : q = (q - 1) + 1 := by omega
  conv_rhs => rw [hq']
  rw [pow_succ]
  ring

/-- Negacyclic period `m = q * r + 1`: `fhltNat p s (j + m) = - fhltNat p s j` for all `j : ℕ`,
    proved directly via Frobenius on the shift recurrence (matching Appendix B.1). -/
theorem fhltNat_negacyclic (hs : 1 ≤ s) :
    let q := p ^ s
    let r := q + 1
    let m := q * r + 1
    ∀ j : ℕ, fhltNat p s (j + m) = - fhltNat p s j := by
  intro q r m
  -- Prove first on the initial `r` positions `0 ≤ j < r` using the block structure,
  -- then extend to all `j : ℕ` by strong induction using the linear recurrence!
  have hinit : ∀ j : ℕ, j < r → fhltNat p s (j + m) = - fhltNat p s j := by
    intro j hj
    have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have hq2 : 2 ≤ q := by
      calc 2 ≤ p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs
    have hqr := fhltNat_qr p s hs
    have hblock := fhltNat_block_structure p s hs (q - 1) (by omega)
    by_cases hj0 : j = 0
    · subst hj0
      rw [zero_add, fhltNat_zero]
      -- `m = q * r + 1 = ((q - 1) * r + 1) + r`
      have hm_eq : m = ((q - 1) * r + 1) + r := by
        have hqr_eq : q * r = (q - 1) * r + r := by
          have : q = (q - 1) + 1 := by omega
          conv_lhs => rw [this]; ring
        dsimp [m]; omega
      rw [hm_eq, fhltNat_rec]
      have h1 : (q - 1) * r + 1 + 1 = (q - 1) * r + r - (q - 1) := by omega
      rw [h1, hblock.2.2 (q - 1) (by omega) le_rfl, hblock.2.1 1 le_rfl (by omega)]
      simp [Nat.choose_self]
    · -- For `1 ≤ j < r`, `fhltNat p s j = 0`, so we need `fhltNat p s (j + m) = 0`.
      rw [fhltNat_init p s (by omega) hj, neg_zero]
      -- `j + m = (q - 1) * r + (j + 1) + r`
      have hidx : j + m = ((q - 1) * r + (j + 1)) + r := by
        have hqr_eq : q * r = (q - 1) * r + r := by
          have : q = (q - 1) + 1 := by omega
          conv_lhs => rw [this]; ring
        dsimp [m]; omega
      rw [hidx, fhltNat_rec]
      by_cases hjq : j < q
      · -- Both `(q - 1) * r + j + 1` and `(q - 1) * r + j + 2` lie in the binomial region of block `q - 1`
        -- (or the second one is `q * r` when `j = q - 1`).
        -- Wait: `C(q - 1, i) ≡ (-1)^i (mod p)` for all `0 ≤ i ≤ q - 1` because `q = p^s`!
        have hchoose_qm1 : ∀ i : ℕ, i ≤ q - 1 →
            (Nat.choose (q - 1) i : ZMod p) = (-1 : ZMod p) ^ i := by
          intro i hi
          induction i with
          | zero => simp
          | succ i ihi =>
            have hadd : (Nat.choose (q - 1) i : ZMod p) + (Nat.choose (q - 1) (i + 1) : ZMod p) =
                (Nat.choose q (i + 1) : ZMod p) := by
              have h : Nat.choose q (i + 1) = Nat.choose (q - 1) i + Nat.choose (q - 1) (i + 1) := by
                have := Nat.choose_succ_succ (q - 1) i
                simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ q by omega)] at this
                exact this
              rw [h, Nat.cast_add]
            -- `C(p^s, i + 1) = 0` in `ZMod p` for `0 < i + 1 < p^s`!
            have hzero_q : (Nat.choose q (i + 1) : ZMod p) = 0 := by
              have hdvd : p ∣ Nat.choose (p ^ s) (i + 1) :=
                Nat.Prime.dvd_choose_pow (Fact.out : Nat.Prime p) (by omega) (by omega)
              exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
            rw [hzero_q, ihi (by omega)] at hadd
            have hsol : (Nat.choose (q - 1) (i + 1) : ZMod p) = -((-1 : ZMod p) ^ i) :=
              eq_neg_of_add_eq_zero_right hadd
            rw [hsol, pow_succ]
            ring
        have hterm2 : fhltNat p s ((q - 1) * r + (j + 1)) = (-1 : ZMod p) ^ q := by
          have hrew : (q - 1) * r + (j + 1) = (q - 1) * r + r - (q - j) := by omega
          rw [hrew, hblock.2.2 (q - j) (by omega) (by omega), hchoose_qm1 (q - j) (by omega)]
          rw [← pow_add]
          congr 1
          omega
        by_cases hj_last : j = q - 1
        · have hterm1 : (q - 1) * r + (j + 1) + 1 = q * r := by omega
          rw [hterm1, hqr, hterm2, sub_self]
        · have hterm1 : fhltNat p s ((q - 1) * r + (j + 1) + 1) = (-1 : ZMod p) ^ q := by
            have hrew : (q - 1) * r + (j + 1) + 1 = (q - 1) * r + r - (q - j - 1) := by omega
            rw [hrew, hblock.2.2 (q - j - 1) (by omega) (by omega), hchoose_qm1 (q - j - 1) (by omega)]
            rw [← pow_add]
            congr 1
            omega
          rw [hterm1, hterm2, sub_self]
      · -- `j = q`: `q + m = (q * r + 1) + q = (q * r) + r`.
        have hj_eq : j = q := by omega
        subst hj_eq
        have h1 : (q - 1) * r + (q + 1) + 1 = q * r + 1 := by omega
        have h2 : (q - 1) * r + (q + 1) = q * r := by omega
        rw [h1, h2, hqr]
        -- `fhltNat p s (q * r + 1) = fhltNat p s m = -1`? Wait: `m = q * r + 1`, so `fhltNat p s (q * r + 1) = -1`!
        -- Wait: for `p = 2`, `(-1)^q = 1 = -1` in `ZMod 2`; for odd `p`, `q = p^s` is odd, so `(-1)^q = -1`!
        -- In BOTH cases `(-1 : ZMod p)^q = -1`!
        have hm_val : fhltNat p s (q * r + 1) = -1 := by
          have hm_eq : q * r + 1 = ((q - 1) * r + 1) + r := by
            have hqr_eq : q * r = (q - 1) * r + r := by
              have : q = (q - 1) + 1 := by omega
              conv_lhs => rw [this]; ring
            omega
          rw [hm_eq, fhltNat_rec]
          have h1' : (q - 1) * r + 1 + 1 = (q - 1) * r + r - (q - 1) := by omega
          rw [h1', hblock.2.2 (q - 1) (by omega) le_rfl, hblock.2.1 1 le_rfl (by omega)]
          simp [Nat.choose_self]
        rw [hm_val]
        have hneg_pow : (-1 : ZMod p) ^ q = -1 := by
          rcases Nat.Prime.eq_two_or_odd (Fact.out : Nat.Prime p) with hp2 | hpodd
          · subst hp2
            change (-1 : ZMod 2) ^ (2 ^ s) = -1
            rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
          · have hqodd : Odd q := Odd.pow (Nat.odd_iff.mpr hpodd)
            exact Odd.neg_one_pow hqodd
        rw [hneg_pow, sub_self]
  have hr2 : 2 ≤ r := by
    have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have hq1 : 1 ≤ q := Nat.one_le_pow s p (by omega)
    omega
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < r
    · exact hinit j hj
    · have hjr : j = (j - r) + r := by omega
      have h1 : j + m = ((j - r) + m) + r := by omega
      have h2 : j - r + 1 + m = (j - r) + m + 1 := by omega
      rw [h1, fhltNat_rec, ← h2, ih (j - r + 1) (by omega), ih (j - r) (by omega)]
      conv_rhs => rw [hjr, fhltNat_rec]
      ring

/-- Bi-infinite negacyclic FHLT sequence `f : ℤ → ZMod p`. -/
def fhltSeq (z : ℤ) : ZMod p :=
  let m : ℕ := p ^ s * (p ^ s + 1) + 1
  let k : ℕ := (z % (2 * (m : ℤ))).toNat
  if k < m then fhltNat p s k else -fhltNat p s (k - m)

theorem fhltSeq_nat (hs : 1 ≤ s) (n : ℕ) : fhltSeq p s (n : ℤ) = fhltNat p s n := by
  set q := p ^ s
  set r := q + 1
  set m := q * r + 1
  have hm_pos : 0 < m := by omega
  have hneg := fhltNat_negacyclic p s hs
  have hper : ∀ t : ℕ, fhltNat p s (t + 2 * m) = fhltNat p s t := by
    intro t
    rw [show t + 2 * m = (t + m) + m by omega, hneg, hneg, neg_neg]
  have hmod : ∀ t : ℕ, fhltNat p s t = fhltNat p s (t % (2 * m)) := by
    intro t
    have hdiv := Nat.div_add_mod t (2 * m)
    conv_lhs => rw [← hdiv]
    induction (t / (2 * m)) with
    | zero => simp
    | succ d ihd =>
      rw [show 2 * m * (d + 1) + t % (2 * m) = (2 * m * d + t % (2 * m)) + 2 * m by ring,
        hper, ihd]
  unfold fhltSeq
  change (if ((n : ℤ) % (2 * (m : ℤ))).toNat < m then
      fhltNat p s ((n : ℤ) % (2 * (m : ℤ))).toNat
    else -fhltNat p s (((n : ℤ) % (2 * (m : ℤ))).toNat - m)) = fhltNat p s n
  have hcast : ((n : ℤ) % (2 * (m : ℤ))).toNat = n % (2 * m) := by
    have h1 : (n : ℤ) % (2 * (m : ℤ)) = ((n % (2 * m) : ℕ) : ℤ) := by
      exact_mod_cast (Int.natCast_emod n (2 * m)).symm
    rw [h1, Int.toNat_natCast]
  rw [hcast]
  split_ifs with hlt
  · exact (hmod n).symm
  · have hlt2 : n % (2 * m) < 2 * m := Nat.mod_lt n (by omega)
    have heq : n % (2 * m) = (n % (2 * m) - m) + m := by omega
    rw [hmod n, heq]
    have hn1 := hneg (n % (2 * m) - m)
    dsimp [m, q, r] at hn1 ⊢
    rw [Nat.add_sub_cancel]
    exact hn1.symm

theorem fhltSeq_negacyclic (hs : 1 ≤ s) (z : ℤ) :
    fhltSeq p s (z + (p ^ s * (p ^ s + 1) + 1 : ℕ)) = -fhltSeq p s z := by
  set m : ℕ := p ^ s * (p ^ s + 1) + 1
  have hm_pos : 0 < m := by omega
  have h2m : (0 : ℤ) < 2 * (m : ℤ) := by omega
  set k := (z % (2 * (m : ℤ))).toNat
  have hk_lt : k < 2 * m := by
    have h1 := Int.emod_lt_of_pos z h2m
    have h0 := Int.emod_nonneg z h2m.ne'
    omega
  have hk_eq : (z % (2 * (m : ℤ))) = (k : ℤ) := (Int.toNat_of_nonneg (Int.emod_nonneg z h2m.ne')).symm
  have hadd_mod : ((z + (m : ℤ)) % (2 * (m : ℤ))).toNat = if k < m then k + m else k - m := by
    have h1 : (z + (m : ℤ)) % (2 * (m : ℤ)) = ((z % (2 * (m : ℤ))) + (m : ℤ)) % (2 * (m : ℤ)) := by
      rw [Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (m : ℤ)) (by omega : (m : ℤ) < 2 * (m : ℤ))]
    rw [h1, hk_eq]
    split_ifs with hlt
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have hsub : ((k : ℤ) + (m : ℤ)) % (2 * (m : ℤ)) = ((k - m : ℕ) : ℤ) := by
        have hrew : (k : ℤ) + (m : ℤ) = ((k - m : ℕ) : ℤ) + 1 * (2 * (m : ℤ)) := by omega
        rw [hrew, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hsub, Int.toNat_natCast]
  unfold fhltSeq
  change (if ((z + (m : ℤ)) % (2 * (m : ℤ))).toNat < m then
      fhltNat p s ((z + (m : ℤ)) % (2 * (m : ℤ))).toNat
    else -fhltNat p s (((z + (m : ℤ)) % (2 * (m : ℤ))).toNat - m)) =
    -(if k < m then fhltNat p s k else -fhltNat p s (k - m))
  rw [hadd_mod]
  by_cases hkm : k < m
  · have hnot : ¬ k + m < m := by omega
    simp [hkm, hnot, Nat.add_sub_cancel]
  · have hlt' : k - m < m := by omega
    simp [hkm, hlt']

/-- The `m × m` characteristic-`p` negacyclic FHLT matrix `M^{(p,s)}_{ij} = f(i - j)`. -/
def fhltMatrix : Matrix (Fin (p ^ s * (p ^ s + 1) + 1)) (Fin (p ^ s * (p ^ s + 1) + 1)) (ZMod p) :=
  fun i j => fhltSeq p s ((i.1 : ℤ) - (j.1 : ℤ))

/-- `M^{(p,s)}` is a fooling matrix over `F_p`. -/
theorem fhltMatrix_isFooling (hs : 1 ≤ s) : IsFoolingMatrix (fhltMatrix p s) := by
  set q := p ^ s
  set r := q + 1
  set m := q * r + 1
  have hneg := fhltSeq_negacyclic p s hs
  have hblock := fhltNat_block_structure p s hs
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hq2 : 2 ≤ q := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs
  refine ⟨?_, ?_⟩
  · intro v
    simp only [fhltMatrix, sub_self]
    rw [show (0 : ℤ) = (0 : ℕ) by rfl, fhltSeq_nat p s hs, fhltNat_zero]
    exact one_ne_zero
  · intro i j hij
    -- Suffices to show `fhltNat p s k * fhltNat p s (m - k) = 0` for `1 ≤ k < m`.
    have hprod_zero : ∀ k : ℕ, 1 ≤ k → k < m → fhltNat p s k * fhltNat p s (m - k) = 0 := by
      intro k hk1 hkm
      by_cases hkqr : k = q * r
      · subst hkqr
        have hm1 : m - q * r = 1 := by omega
        rw [hm1, fhltNat_init p s le_rfl (by omega), mul_zero]
      · have hlt : k < q * r := by omega
        set b := k / r
        set a := k % r
        have hb : b < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have ha : a < r := Nat.mod_lt k (by omega)
        have hk_eq : k = b * r + a := by rw [mul_comm]; exact (Nat.div_add_mod k r).symm
        by_cases ha0 : a = 0
        · have hb1 : 1 ≤ b := by
            by_cases hb0 : b = 0
            · rw [hb0, ha0, zero_mul, add_zero] at hk_eq
              omega
            · exact Nat.pos_of_ne_zero hb0
          have hmk : m - k = (q - b) * r + 1 := by
            have hkr : k = b * r := by omega
            have hqb : (q - b) * r + b * r = q * r := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hb)]
            dsimp [m]; omega
          rw [hmk, (hblock (q - b) (by omega)).2.1 1 le_rfl (by omega), mul_zero]
        · by_cases haz : a ≤ r - 1 - b
          · rw [hk_eq, (hblock b hb).2.1 a (by omega) haz, zero_mul]
          · -- `a = r - i` with `1 ≤ i ≤ b`
            set c := r - a
            have hc1 : 1 ≤ c := by omega
            have hcb : c ≤ b := by omega
            have hmk : m - k = (q - 1 - b) * r + (c + 1) := by
              have hqb : (q - 1 - b) * r + (b + 1) * r = q * r := by
                rw [← Nat.add_mul, show q - 1 - b + (b + 1) = q by omega]
              have hbr : (b + 1) * r = b * r + r := by ring
              omega
            rw [hmk, (hblock (q - 1 - b) (by omega)).2.1 (c + 1) (by omega) (by omega), mul_zero]
    -- Reduce `M i j * M j i` to `± fhltNat p s k * fhltNat p s (m - k)`.
    unfold fhltMatrix
    have hi_lt : i.1 < m := i.2
    have hj_lt : j.1 < m := j.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · set k := j.1 - i.1
      have hji : (j.1 : ℤ) - (i.1 : ℤ) = (k : ℤ) := by omega
      have hij' : (i.1 : ℤ) - (j.1 : ℤ) + (m : ℕ) = ((m - k : ℕ) : ℤ) := by omega
      have h1 : fhltSeq p s ((i.1 : ℤ) - (j.1 : ℤ)) = -fhltNat p s (m - k) := by
        have h := hneg ((i.1 : ℤ) - (j.1 : ℤ))
        rw [hij', fhltSeq_nat p s hs] at h
        rw [h, neg_neg]
      rw [h1, hji, fhltSeq_nat p s hs]
      have hz := hprod_zero k (by omega) (by omega)
      rw [neg_mul, mul_comm, hz, neg_zero]
    · set k := i.1 - j.1
      have hij' : (i.1 : ℤ) - (j.1 : ℤ) = (k : ℤ) := by omega
      have hji' : (j.1 : ℤ) - (i.1 : ℤ) + (m : ℕ) = ((m - k : ℕ) : ℤ) := by omega
      have h2 : fhltSeq p s ((j.1 : ℤ) - (i.1 : ℤ)) = -fhltNat p s (m - k) := by
        have h := hneg ((j.1 : ℤ) - (i.1 : ℤ))
        rw [hji', fhltSeq_nat p s hs] at h
        rw [h, neg_neg]
      rw [hij', fhltSeq_nat p s hs, h2, mul_neg, hprod_zero k (by omega) (by omega), neg_zero]

/-- Exact rank of `M^{(p,s)}` over `F_p` is `r = p^s + 1`. -/
theorem fhltMatrix_rank (hs : 1 ≤ s) :
    (fhltMatrix p s).rank = p ^ s + 1 := by
  set q := p ^ s
  set r := q + 1
  set m := q * r + 1
  have hr_le_m : r ≤ m := by
    have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have hq1 : 1 ≤ q := Nat.one_le_pow s p (by omega)
    have h1 : 1 * r ≤ q * r := Nat.mul_le_mul_right r hq1
    dsimp [m]; omega
  -- Step 1: Lower bound `r ≤ rank` via the leading `r × r` upper-triangular submatrix with `1`s on diagonal.
  have hlower : r ≤ (fhltMatrix p s).rank := by
    let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.1 < r)
    have hScard : S.card = r := by
      have hbij : S = Finset.univ.image (fun j : Fin r => (⟨j.1, lt_of_lt_of_le j.2 hr_le_m⟩ : Fin m)) := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
      have hinj : Function.Injective (fun j : Fin r => (⟨j.1, lt_of_lt_of_le j.2 hr_le_m⟩ : Fin m)) :=
        fun a b h => Fin.ext (congrArg (fun x : Fin m => x.1) h)
      rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hacyc : IsAcyclic (inducedSubdigraph (supportDiGraph (fhltMatrix p s)) S) := by
      refine ⟨fun x => x.1.1, ?_⟩
      intro x y hxy'
      rcases hxy' with ⟨hne, hxy⟩
      have hx : x.1.1 < r := (Finset.mem_filter.mp x.2).2
      have hy : y.1.1 < r := (Finset.mem_filter.mp y.2).2
      by_contra hge
      push_neg at hge
      have hgt : y.1.1 < x.1.1 := lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
      have hdiff : (x.1.1 : ℤ) - (y.1.1 : ℤ) = ((x.1.1 - y.1.1 : ℕ) : ℤ) := by omega
      apply hxy
      simp only [fhltMatrix, hdiff, fhltSeq_nat p s hs]
      exact fhltNat_init p s (by omega) (by omega)
    rw [← hScard]
    exact card_le_rank_of_isAcyclic (fhltMatrix_isFooling p s hs).1 hacyc
  -- Step 2: Upper bound `rank ≤ r` since every row lies in the span of the first `r` rows.
  have hupper : (fhltMatrix p s).rank ≤ r := by
    rw [← Matrix.rank_transpose]
    -- Show `range (Mᵀ).mulVecLin ≤ span F { rows 0..r-1 }`.
    let firstRows : Set (Fin m → ZMod p) :=
      Set.range (fun i : Fin r => (fhltMatrix p s) ⟨i.1, lt_of_lt_of_le i.2 hr_le_m⟩)
    -- Recurrence for `fhltSeq`: `f(z + r) = f(z + 1) - f(z)` for all `z : ℤ`.
    have hseq_rec : ∀ z : ℤ,
        fhltSeq p s (z + (r : ℕ)) = fhltSeq p s (z + 1) - fhltSeq p s z := by
      intro z
      -- Shift by a large multiple of `2 * m` so all arguments are nonnegative integers!
      set K : ℕ := (Int.natAbs z + 1)
      have hper_z : ∀ w : ℤ, fhltSeq p s (w + (2 * m : ℕ)) = fhltSeq p s w := by
        intro w
        have h1 := fhltSeq_negacyclic p s hs w
        have h2 := fhltSeq_negacyclic p s hs (w + (m : ℕ))
        have heq : w + (m : ℕ) + (m : ℕ) = w + (2 * m : ℕ) := by push_cast; ring
        rw [heq] at h2
        rw [h2, h1, neg_neg]
      have hper_mul : ∀ w : ℤ, ∀ t : ℕ, fhltSeq p s (w + (t * (2 * m) : ℕ)) = fhltSeq p s w := by
        intro w t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [show w + ((t + 1) * (2 * m) : ℕ) = (w + (t * (2 * m) : ℕ)) + (2 * m : ℕ) by
            push_cast; ring, hper_z, iht]
      have hnonneg : 0 ≤ z + (K * (2 * m) : ℕ) := by
        have hm1 : 1 ≤ m := by omega
        have hK : Int.natAbs z ≤ K * (2 * m) := by
          have : 1 ≤ 2 * m := by omega
          calc Int.natAbs z ≤ K := by dsimp [K]; omega
            _ = K * 1 := (mul_one K).symm
            _ ≤ K * (2 * m) := Nat.mul_le_mul_left K this
        have hKz : (Int.natAbs z : ℤ) ≤ (K * (2 * m) : ℕ) := by exact_mod_cast hK
        omega
      set n0 : ℕ := (z + (K * (2 * m) : ℕ)).toNat
      have hn0 : (n0 : ℤ) = z + (K * (2 * m) : ℕ) := Int.toNat_of_nonneg hnonneg
      rw [← hper_mul (z + (r : ℕ)) K, ← hper_mul (z + 1) K, ← hper_mul z K]
      have ha : z + (r : ℕ) + (K * (2 * m) : ℕ) = ((n0 + r : ℕ) : ℤ) := by
        rw [Nat.cast_add n0 r, hn0]; ring
      have hb : z + 1 + (K * (2 * m) : ℕ) = ((n0 + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one, hn0]; ring
      rw [ha, hb, ← hn0, fhltSeq_nat p s hs, fhltSeq_nat p s hs, fhltSeq_nat p s hs]
      exact fhltNat_rec p s n0
    have hr2 : 2 ≤ r := by
      have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      have hq1 : 1 ≤ q := Nat.one_le_pow s p (by omega)
      omega
    have hrow_mem : ∀ i : Fin m, (fhltMatrix p s) i ∈ Submodule.span (ZMod p) firstRows := by
      intro i
      rcases i with ⟨i, hi⟩
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        by_cases hir : i < r
        · exact Submodule.subset_span ⟨⟨i, hir⟩, rfl⟩
        · have hi1 : i - r + 1 < m := by omega
          have hi0 : i - r < m := by omega
          have hrow_eq : (fhltMatrix p s) ⟨i, hi⟩ =
              (fhltMatrix p s) ⟨i - r + 1, hi1⟩ - (fhltMatrix p s) ⟨i - r, hi0⟩ := by
            ext j
            simp only [fhltMatrix, Pi.sub_apply]
            have h1 : ((i : ℤ) - (j.1 : ℤ)) = ((i - r : ℕ) : ℤ) - (j.1 : ℤ) + (r : ℕ) := by omega
            have h2 : ((i - r + 1 : ℕ) : ℤ) - (j.1 : ℤ) = ((i - r : ℕ) : ℤ) - (j.1 : ℤ) + 1 := by omega
            rw [h1, h2]
            exact hseq_rec (((i - r : ℕ) : ℤ) - (j.1 : ℤ))
          rw [hrow_eq]
          exact Submodule.sub_mem _ (ih (i - r + 1) (by omega) hi1)
            (ih (i - r) (by omega) hi0)
    have hrange_le : LinearMap.range (fhltMatrix p s)ᵀ.mulVecLin ≤
        Submodule.span (ZMod p) firstRows := by
      rintro v ⟨x, rfl⟩
      have hsum : (fhltMatrix p s)ᵀ.mulVecLin x = ∑ i : Fin m, x i • (fhltMatrix p s) i := by
        ext j
        simp [Matrix.vecMul, dotProduct]
        rfl
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hrow_mem i)
    calc
      (fhltMatrix p s)ᵀ.rank
          = Module.finrank (ZMod p) (LinearMap.range (fhltMatrix p s)ᵀ.mulVecLin) := rfl
      _ ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) firstRows) :=
            Submodule.finrank_mono hrange_le
      _ ≤ Fintype.card (Fin r) := by
            let f : Fin r → (Fin m → ZMod p) := fun i => (fhltMatrix p s) ⟨i.1, lt_of_lt_of_le i.2 hr_le_m⟩
            change Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range f)) ≤ Fintype.card (Fin r)
            exact (finrank_span_le_card (Set.range f)).trans (by
              rw [Set.toFinset_card]; exact Fintype.card_range_le f)
      _ = r := Fintype.card_fin r
  exact le_antisymm hupper hlower

/-- Lucas-theorem count of nonzero entries in `fhltNat p s` on `{0, ..., m - 1}`:
    exact value `(p * (p + 1) / 2)^s + 1`. -/
theorem fhltNat_support_card (hs : 1 ≤ s) :
    let m := p ^ s * (p ^ s + 1) + 1
    ((Finset.range m).filter (fun k => fhltNat p s k ≠ 0)).card =
      (p * (p + 1) / 2) ^ s + 1 := by
  intro m
  set q := p ^ s
  set r := q + 1
  have hblock := fhltNat_block_structure p s hs
  have hqr := fhltNat_qr p s hs
  -- Split `Finset.range m` into `Finset.range (q * r)` and `{q * r}`.
  have hsplit : ((Finset.range m).filter (fun k => fhltNat p s k ≠ 0)).card =
      ((Finset.range (q * r)).filter (fun k => fhltNat p s k ≠ 0)).card + 1 := by
    have hm : m = q * r + 1 := rfl
    rw [hm, Finset.range_add_one, Finset.filter_insert]
    have hqr_ne : fhltNat p s (q * r) ≠ 0 := by
      rw [hqr]
      exact pow_ne_zero q (neg_ne_zero.mpr one_ne_zero)
    rw [if_pos hqr_ne, Finset.card_insert_of_notMem (by simp)]
  rw [hsplit]
  congr 1
  -- Partition `range (q * r)` into `q` blocks `j * r + a` (`0 ≤ j < q`, `0 ≤ a < r`).
  -- In block `j`, the nonzero entries are `a = 0` (`f(jr) = (-1)^j ≠ 0`) and `a = r - i`
  -- (`1 ≤ i ≤ j`) with `C(j, i) ≠ 0 (mod p)`. Together that is `|{0 ≤ i ≤ j : ¬ p ∣ C(j, i)}|`.
  have hblock_count : ∀ j : ℕ, j < q →
      ((Finset.range r).filter (fun a => fhltNat p s (j * r + a) ≠ 0)).card =
        ((Finset.range (j + 1)).filter (fun i => ¬ p ∣ Nat.choose j i)).card := by
    intro j hj
    obtain ⟨h0, hz, hb⟩ := hblock j hj
    refine Finset.card_bij (fun a _ => if a = 0 then 0 else r - a) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨har, hne⟩
      have har' : a < r := Finset.mem_range.mp har
      by_cases ha0 : a = 0
      · subst ha0
        simp [Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)]
      · simp only [ha0, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
        have hnotz : ¬ a ≤ r - 1 - j := fun hle => hne (hz a (by omega) hle)
        refine ⟨by omega, ?_⟩
        have hrew : j * r + a = j * r + r - (r - a) := by omega
        rw [hrew, hb (r - a) (by omega) (by omega)] at hne
        intro hdvd
        apply hne
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, mul_zero]
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ < r := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
      have h2 : a₂ < r := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
      by_cases h10 : a₁ = 0 <;> by_cases h20 : a₂ = 0
      · exact h10.trans h20.symm
      · simp only [h10, h20, ↓reduceIte] at heq; omega
      · simp only [h10, h20, ↓reduceIte] at heq; omega
      · simp only [h10, h20, ↓reduceIte] at heq; omega
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hndvd⟩
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by simp⟩
        rw [add_zero, h0]
        exact pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)
      · refine ⟨r - i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · have hrew : j * r + (r - i) = j * r + r - i := by omega
          rw [hrew, hb i (by omega) hij]
          exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
            (mt (ZMod.natCast_eq_zero_iff _ _).mp hndvd)
        · have hne0 : r - i ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          omega
  -- Sum over `j ∈ range q`.
  have hsum_blocks : ((Finset.range (q * r)).filter (fun k => fhltNat p s k ≠ 0)).card =
      ∑ j ∈ Finset.range q, ((Finset.range (j + 1)).filter (fun i => ¬ p ∣ Nat.choose j i)).card := by
    have hpart : ((Finset.range (q * r)).filter (fun k => fhltNat p s k ≠ 0)).card =
        ∑ j ∈ Finset.range q, ((Finset.range r).filter (fun a => fhltNat p s (j * r + a) ≠ 0)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun k _ => ⟨k / r, k % r⟩) ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkr, hne⟩
        have hkr' : k < q * r := Finset.mem_range.mp hkr
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
        refine ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt k (by omega), ?_⟩
        rwa [mul_comm, Nat.div_add_mod]
      · intro k₁ _ k₂ _ heq
        have h1 : k₁ / r = k₂ / r := congrArg Sigma.fst heq
        have h2 : k₁ % r = k₂ % r := congrArg Sigma.snd heq
        rw [← Nat.div_add_mod k₁ r, ← Nat.div_add_mod k₂ r, h1, h2]
      · intro ⟨j, a⟩ hja
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hja
        refine ⟨j * r + a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hja.2.2⟩, ?_⟩
        · have : j + 1 ≤ q := hja.1
          nlinarith
        · refine Sigma.ext ?_ ?_
          · simp [mul_comm j r, Nat.mul_add_div (show 0 < r by omega), Nat.div_eq_of_lt hja.2.1]
          · exact heq_of_eq (by simp [mul_comm j r, Nat.mul_add_mod, Nat.mod_eq_of_lt hja.2.1])
    rw [hpart]
    exact Finset.sum_congr rfl fun j hj => hblock_count j (Finset.mem_range.mp hj)
  rw [hsum_blocks]
  -- By induction on `s`, `∑_{j < p^s} |{i ≤ j : ¬ p ∣ C(j, i)}| = (p*(p+1)/2)^s` via Lucas's theorem!
  dsimp [q]
  clear hsplit hsum_blocks hblock_count hblock hqr hs q r m
  induction s with
  | zero =>
    rw [pow_zero, pow_zero, Finset.range_one, Finset.sum_singleton, Finset.range_one,
      Finset.filter_singleton, if_pos (by simpa using (Fact.out : Nat.Prime p).not_dvd_one),
      Finset.card_singleton]
  | succ t iht =>
    have hp : 0 < p := (Fact.out : Nat.Prime p).pos
    have hprime : Nat.Prime p := Fact.out
    -- Write `j = j' * p + d` (`0 ≤ j' < p^t`, `0 ≤ d < p`).
    -- By Lucas's theorem, `C(j' * p + d, i' * p + e) ≡ C(j', i') * C(d, e) (mod p)`.
    have hlucas_row : ∀ j' d : ℕ, d < p →
        ((Finset.range (j' * p + d + 1)).filter (fun i => ¬ p ∣ Nat.choose (j' * p + d) i)).card =
          (d + 1) * ((Finset.range (j' + 1)).filter (fun i' => ¬ p ∣ Nat.choose j' i')).card := by
      intro j' d hd
      rw [← Finset.card_range (d + 1), ← Finset.card_product]
      refine Finset.card_bij (fun i _ => (i % p, i / p)) ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hir, hndvd⟩
        have hlt : i ≤ j' * p + d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
        have hmod_eq := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := j' * p + d) (k := i)
        have hjdiv : (j' * p + d) / p = j' := by
          rw [mul_comm j' p, Nat.mul_add_div hp, Nat.div_eq_of_lt hd, add_zero]
        have hjmod : (j' * p + d) % p = d := by
          rw [mul_comm j' p, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
        rw [hjmod, hjdiv] at hmod_eq
        have hndvd_prod : ¬ p ∣ Nat.choose d (i % p) * Nat.choose j' (i / p) := by
          intro hdv
          exact hndvd (Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hmod_eq (Nat.dvd_iff_mod_eq_zero.mp hdv)))
        have hndvd1 : ¬ p ∣ Nat.choose d (i % p) := fun h => hndvd_prod (dvd_mul_of_dvd_left h _)
        have hndvd2 : ¬ p ∣ Nat.choose j' (i / p) := fun h => hndvd_prod (dvd_mul_of_dvd_right h _)
        have himod_le : i % p ≤ d := by
          by_contra hgt
          push_neg at hgt
          exact hndvd1 (by rw [Nat.choose_eq_zero_of_lt hgt]; exact dvd_zero p)
        have hidiv_le : i / p ≤ j' := by
          by_contra hgt
          push_neg at hgt
          exact hndvd2 (by rw [Nat.choose_eq_zero_of_lt hgt]; exact dvd_zero p)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hndvd2⟩⟩
      · intro i₁ _ i₂ _ heq
        have h1 : i₁ % p = i₂ % p := congrArg Prod.fst heq
        have h2 : i₁ / p = i₂ / p := congrArg Prod.snd heq
        rw [← Nat.div_add_mod i₁ p, ← Nat.div_add_mod i₂ p, h1, h2]
      · intro ⟨e, i'⟩ hei
        rcases Finset.mem_product.mp hei with ⟨he, hi'⟩
        rcases Finset.mem_filter.mp hi' with ⟨hi'r, hndvd2⟩
        have hed : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
        have hi'j : i' ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi'r)
        have hep : e < p := lt_of_le_of_lt hed hd
        refine ⟨i' * p + e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · nlinarith
        · have hmod_eq := Choose.choose_modEq_choose_mod_mul_choose_div_nat
            (p := p) (n := j' * p + d) (k := i' * p + e)
          have hjdiv : (j' * p + d) / p = j' := by
            rw [mul_comm j' p, Nat.mul_add_div hp, Nat.div_eq_of_lt hd, add_zero]
          have hjmod : (j' * p + d) % p = d := by
            rw [mul_comm j' p, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
          have hidiv : (i' * p + e) / p = i' := by
            rw [mul_comm i' p, Nat.mul_add_div hp, Nat.div_eq_of_lt hep, add_zero]
          have himod : (i' * p + e) % p = e := by
            rw [mul_comm i' p, Nat.mul_add_mod, Nat.mod_eq_of_lt hep]
          rw [hjmod, hjdiv, himod, hidiv] at hmod_eq
          intro hdvd
          have hdvd_prod : p ∣ Nat.choose d e * Nat.choose j' i' := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have h0 : (j' * p + d).choose (i' * p + e) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
            exact Eq.trans hmod_eq.symm h0
          rcases hprime.dvd_mul.mp hdvd_prod with hd1 | hd2
          · -- `p ∣ C(d, e)` is impossible since `e ≤ d < p`!
            have hfact_mul : Nat.choose d e * e.factorial * (d - e).factorial = d.factorial :=
              Nat.choose_mul_factorial_mul_factorial hed
            have hpdvd_dfact : p ∣ d.factorial := by
              rw [← hfact_mul, mul_assoc]
              exact dvd_mul_of_dvd_left hd1 _
            have hle_fact : ∀ n : ℕ, p ∣ n.factorial → p ≤ n := by
              intro n
              induction n with
              | zero => intro h; exact absurd h hprime.not_dvd_one
              | succ m ihm =>
                intro h
                rw [Nat.factorial_succ] at h
                rcases hprime.dvd_mul.mp h with h1 | h2
                · exact Nat.le_of_dvd (Nat.succ_pos m) h1
                · exact Nat.le_succ_of_le (ihm h2)
            have hle := hle_fact d hpdvd_dfact
            omega
          · exact hndvd2 hd2
        · ext
          · simp [mul_comm i' p, Nat.mul_add_mod, Nat.mod_eq_of_lt hep]
          · simp [mul_comm i' p, Nat.mul_add_div hp, Nat.div_eq_of_lt hep]
    -- Reindex `∑_{j < p^{t+1}}` as `∑_{j' < p^t} ∑_{d < p}`.
    have hsplit_sum :
        ∑ j ∈ Finset.range (p ^ (t + 1)),
          ((Finset.range (j + 1)).filter (fun i => ¬ p ∣ Nat.choose j i)).card =
        ∑ j' ∈ Finset.range (p ^ t), ∑ d ∈ Finset.range p,
          ((Finset.range (j' * p + d + 1)).filter (fun i => ¬ p ∣ Nat.choose (j' * p + d) i)).card := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun j _ => (j / p, j % p)) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : j < p ^ (t + 1) := Finset.mem_range.mp hj
        rw [pow_succ] at hlt
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
          Finset.mem_range.mpr (Nat.mod_lt j hp)⟩
      · intro j₁ _ j₂ _ heq
        have h1 : j₁ / p = j₂ / p := congrArg Prod.fst heq
        have h2 : j₁ % p = j₂ % p := congrArg Prod.snd heq
        rw [← Nat.div_add_mod j₁ p, ← Nat.div_add_mod j₂ p, h1, h2]
      · intro ⟨j', d⟩ hjd
        rcases Finset.mem_product.mp hjd with ⟨hj', hd⟩
        have hj'lt : j' < p ^ t := Finset.mem_range.mp hj'
        have hdlt : d < p := Finset.mem_range.mp hd
        refine ⟨j' * p + d, Finset.mem_range.mpr ?_, ?_⟩
        · rw [pow_succ]; nlinarith
        · ext
          · simp [mul_comm j' p, Nat.mul_add_div hp, Nat.div_eq_of_lt hdlt]
          · simp [mul_comm j' p, Nat.mul_add_mod, Nat.mod_eq_of_lt hdlt]
      · intro j _
        have heq : j / p * p + j % p = j := by rw [mul_comm]; exact Nat.div_add_mod j p
        simp [heq]
    rw [hsplit_sum]
    have hinner : ∀ j' ∈ Finset.range (p ^ t),
        ∑ d ∈ Finset.range p,
          ((Finset.range (j' * p + d + 1)).filter (fun i => ¬ p ∣ Nat.choose (j' * p + d) i)).card =
        (p * (p + 1) / 2) *
          ((Finset.range (j' + 1)).filter (fun i' => ¬ p ∣ Nat.choose j' i')).card := by
      intro j' _
      calc
        ∑ d ∈ Finset.range p,
            ((Finset.range (j' * p + d + 1)).filter (fun i => ¬ p ∣ Nat.choose (j' * p + d) i)).card
            = ∑ d ∈ Finset.range p,
                (d + 1) * ((Finset.range (j' + 1)).filter (fun i' => ¬ p ∣ Nat.choose j' i')).card :=
              Finset.sum_congr rfl fun d hd => hlucas_row j' d (Finset.mem_range.mp hd)
        _ = (∑ d ∈ Finset.range p, (d + 1)) *
              ((Finset.range (j' + 1)).filter (fun i' => ¬ p ∣ Nat.choose j' i')).card :=
              (Finset.sum_mul _ _ _).symm
        _ = (p * (p + 1) / 2) *
              ((Finset.range (j' + 1)).filter (fun i' => ¬ p ∣ Nat.choose j' i')).card := by
              congr 1
              have hsum := Finset.sum_range_id (p + 1)
              have h1 : ∑ d ∈ Finset.range p, (d + 1) = ∑ d ∈ Finset.range (p + 1), d := by
                rw [Finset.sum_range_succ', add_zero]
              rw [h1, hsum]
              have hmul : (p + 1) * p = p * (p + 1) := mul_comm _ _
              simp [hmul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, iht, pow_succ']

/-- Uniform row and column weights of `M^{(p,s)}` equal `(p(p+1)/2)^s + 1`. -/
theorem fhltMatrix_weights (hs : 1 ≤ s) :
    (∀ i, rowWeight (fhltMatrix p s) i = (p * (p + 1) / 2) ^ s + 1) ∧
    (∀ j, colWeight (fhltMatrix p s) j = (p * (p + 1) / 2) ^ s + 1) ∧
    maxRowWeight (fhltMatrix p s) = (p * (p + 1) / 2) ^ s + 1 ∧
    maxColWeight (fhltMatrix p s) = (p * (p + 1) / 2) ^ s + 1 := by
  set m := p ^ s * (p ^ s + 1) + 1
  have hsupp := fhltNat_support_card p s hs
  have hneg := fhltSeq_negacyclic p s hs
  have hrow : ∀ i : Fin m, rowWeight (fhltMatrix p s) i = (p * (p + 1) / 2) ^ s + 1 := by
    intro i
    rw [← hsupp]
    unfold rowWeight
    refine Finset.card_bij (fun j _ => if j.1 ≤ i.1 then i.1 - j.1 else m + i.1 - j.1) ?_ ?_ ?_
    · intro j hj
      have hne : fhltSeq p s ((i.1 : ℤ) - (j.1 : ℤ)) ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj
      split_ifs with hle
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have heq : (i.1 : ℤ) - (j.1 : ℤ) = ((i.1 - j.1 : ℕ) : ℤ) := by omega
        rwa [heq, fhltSeq_nat p s hs] at hne
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have heq : (i.1 : ℤ) - (j.1 : ℤ) + (m : ℕ) = ((m + i.1 - j.1 : ℕ) : ℤ) := by omega
        have h := hneg ((i.1 : ℤ) - (j.1 : ℤ))
        rw [heq, fhltSeq_nat p s hs] at h
        intro hz
        rw [hz] at h
        exact hne (neg_eq_zero.mp h.symm)
    · intro j₁ _ j₂ _ heq
      split_ifs at heq with h1 h2 h3
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkm, hne⟩
      have hkm' : k < m := Finset.mem_range.mp hkm
      by_cases hki : k ≤ i.1
      · refine ⟨⟨i.1 - k, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change fhltSeq p s ((i.1 : ℤ) - ((i.1 - k : ℕ) : ℤ)) ≠ 0
          have heq : (i.1 : ℤ) - ((i.1 - k : ℕ) : ℤ) = (k : ℤ) := by omega
          rwa [heq, fhltSeq_nat p s hs]
        · simp [show i.1 - k ≤ i.1 by omega]; omega
      · refine ⟨⟨m + i.1 - k, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change fhltSeq p s ((i.1 : ℤ) - ((m + i.1 - k : ℕ) : ℤ)) ≠ 0
          have heq : (i.1 : ℤ) - ((m + i.1 - k : ℕ) : ℤ) + (m : ℕ) = (k : ℤ) := by omega
          have h := hneg ((i.1 : ℤ) - ((m + i.1 - k : ℕ) : ℤ))
          rw [heq, fhltSeq_nat p s hs] at h
          intro hz; rw [hz, neg_zero] at h; exact hne h
        · have hnot : ¬ m + i.1 - k ≤ i.1 := by omega
          simp [hnot]; omega
  have hcol : ∀ j : Fin m, colWeight (fhltMatrix p s) j = (p * (p + 1) / 2) ^ s + 1 := by
    intro j
    rw [← hsupp]
    unfold colWeight
    refine Finset.card_bij (fun i _ => if j.1 ≤ i.1 then i.1 - j.1 else m + i.1 - j.1) ?_ ?_ ?_
    · intro i hi
      have hne : fhltSeq p s ((i.1 : ℤ) - (j.1 : ℤ)) ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      split_ifs with hle
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have heq : (i.1 : ℤ) - (j.1 : ℤ) = ((i.1 - j.1 : ℕ) : ℤ) := by omega
        rwa [heq, fhltSeq_nat p s hs] at hne
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have heq : (i.1 : ℤ) - (j.1 : ℤ) + (m : ℕ) = ((m + i.1 - j.1 : ℕ) : ℤ) := by omega
        have h := hneg ((i.1 : ℤ) - (j.1 : ℤ))
        rw [heq, fhltSeq_nat p s hs] at h
        intro hz
        rw [hz] at h
        exact hne (neg_eq_zero.mp h.symm)
    · intro i₁ _ i₂ _ heq
      split_ifs at heq with h1 h2 h3
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkm, hne⟩
      have hkm' : k < m := Finset.mem_range.mp hkm
      by_cases hkj : j.1 + k < m
      · refine ⟨⟨j.1 + k, hkj⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change fhltSeq p s (((j.1 + k : ℕ) : ℤ) - (j.1 : ℤ)) ≠ 0
          have heq : ((j.1 + k : ℕ) : ℤ) - (j.1 : ℤ) = (k : ℤ) := by omega
          rwa [heq, fhltSeq_nat p s hs]
        · simp [show j.1 ≤ j.1 + k by omega]
      · refine ⟨⟨j.1 + k - m, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change fhltSeq p s (((j.1 + k - m : ℕ) : ℤ) - (j.1 : ℤ)) ≠ 0
          have heq : ((j.1 + k - m : ℕ) : ℤ) - (j.1 : ℤ) + (m : ℕ) = (k : ℤ) := by omega
          have h := hneg (((j.1 + k - m : ℕ) : ℤ) - (j.1 : ℤ))
          rw [heq, fhltSeq_nat p s hs] at h
          intro hz; rw [hz, neg_zero] at h; exact hne h
        · have hnot : ¬ j.1 ≤ j.1 + k - m := by omega
          simp [hnot]; omega
  refine ⟨hrow, hcol, ?_, ?_⟩
  · unfold maxRowWeight
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact le_antisymm (Finset.sup_le fun i _ => (hrow i).le)
      ((hrow ⟨0, by omega⟩).symm.le.trans (Finset.le_sup (Finset.mem_univ _)))
  · unfold maxColWeight
    exact le_antisymm (Finset.sup_le fun j _ => (hcol j).le)
      ((hcol ⟨0, by omega⟩).symm.le.trans (Finset.le_sup (Finset.mem_univ _)))

end NegacyclicRecurrence

/-! ### Asymptotic packing exponent `θ_p`, strict monotonicity, and certified intervals -/

/-- Asymptotic FHLT packing exponent `θ(x) = ln x / ln(x(x+1)/2)`. -/
def fhltTheta (x : ℝ) : ℝ :=
  Real.log x / Real.log (x * (x + 1) / 2)

/-- `θ(x)` is strictly decreasing for `x ≥ 2` (Appendix B.1). -/
theorem fhltTheta_strictAnti : StrictAntiOn fhltTheta (Set.Ici (2 : ℝ)) := by
  -- Use derivative: `d/dx θ(x) = g(x) / (x (x + 1) (ln(x(x+1)/2))^2)` where
  -- `g(x) = (x+1) ln((x+1)/2) - x ln x < 0` on `[2, ∞)`.
  have hg_neg : ∀ x : ℝ, 2 ≤ x → (x + 1) * Real.log ((x + 1) / 2) - x * Real.log x < 0 := by
    intro x hx
    -- Show `g` is strictly decreasing on `[2, ∞)` since `g'(t) = ln((t+1)/(2t)) < 0`,
    -- and `g(2) = 3 ln(3/2) - 2 ln 2 = ln(27/32) < 0`.
    let g : ℝ → ℝ := fun t => (t + 1) * Real.log ((t + 1) / 2) - t * Real.log t
    have hg_deriv : ∀ t ∈ Set.Ici (2 : ℝ),
        HasDerivAt g (Real.log ((t + 1) / (2 * t))) t := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have hd1 : HasDerivAt (fun u => u + 1) 1 t := (hasDerivAt_id t).add_const 1
      have hd2 : HasDerivAt (fun u => Real.log ((u + 1) / 2)) (1 / (t + 1)) t := by
        have h := (hd1.div_const 2).log (by positivity)
        convert h using 1
        field_simp
      have hd3 : HasDerivAt (fun u => (u + 1) * Real.log ((u + 1) / 2))
          (1 * Real.log ((t + 1) / 2) + (t + 1) * (1 / (t + 1))) t := hd1.mul hd2
      have hd4 : HasDerivAt (fun u => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
      convert hd3.sub hd4 using 1
      have hlog : Real.log ((t + 1) / (2 * t)) = Real.log ((t + 1) / 2) - Real.log t := by
        rw [show (t + 1) / (2 * t) = ((t + 1) / 2) / t by ring,
          Real.log_div (by positivity) ht0]
      rw [hlog]
      field_simp [ht0, ht1]
      ring
    have hg_anti : StrictAntiOn g (Set.Ici (2 : ℝ)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici 2)
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        have ht2 : 2 < t := by simpa [interior_Ici] using ht
        rw [(hg_deriv t (le_of_lt ht2)).deriv]
        apply Real.log_neg (by positivity)
        rw [div_lt_one (by positivity)]
        linarith
    have hg2 : g 2 < 0 := by
      dsimp [g]
      have h1 : (2 + 1 : ℝ) * Real.log ((2 + 1) / 2) - 2 * Real.log 2 =
          Real.log (27 / 32 : ℝ) := by
        rw [show (2 + 1 : ℝ) = 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
          show (27 / 32 : ℝ) = 3 ^ 3 / 2 ^ 5 by norm_num,
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [h1]
      exact Real.log_neg (by norm_num) (by norm_num)
    by_cases h2x : 2 = x
    · rwa [← h2x]
    · exact (hg_anti (Set.mem_Ici.mpr le_rfl) hx (lt_of_le_of_ne hx h2x)).trans hg2
  have htheta_deriv : ∀ x ∈ Set.Ici (2 : ℝ),
      HasDerivAt fhltTheta
        (((x + 1) * Real.log ((x + 1) / 2) - x * Real.log x) /
          (x * (x + 1) * (Real.log (x * (x + 1) / 2)) ^ 2)) x := by
    intro x hx
    have hx2 : 2 ≤ x := Set.mem_Ici.mp hx
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x + 1 ≠ 0 := by linarith
    have hprod_gt1 : 1 < x * (x + 1) / 2 := by nlinarith
    have hlog_ne : Real.log (x * (x + 1) / 2) ≠ 0 := (Real.log_pos hprod_gt1).ne'
    have hd_num : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have hd_poly : HasDerivAt (fun u : ℝ => u * (u + 1) / 2) ((2 * x + 1) / 2) x := by
      have h1 : HasDerivAt (fun u : ℝ => u * (u + 1)) (1 * (x + 1) + x * 1) x :=
        (hasDerivAt_id x).mul ((hasDerivAt_id x).add_const 1)
      convert h1.div_const 2 using 1; ring
    have hd_den : HasDerivAt (fun u : ℝ => Real.log (u * (u + 1) / 2))
        ((2 * x + 1) / (x * (x + 1))) x := by
      have h := hd_poly.log (by positivity)
      convert h using 1
      field_simp [hx0, hx1]
    have hdiv : HasDerivAt fhltTheta
        ((x⁻¹ * Real.log (x * (x + 1) / 2) - Real.log x * ((2 * x + 1) / (x * (x + 1)))) /
          (Real.log (x * (x + 1) / 2)) ^ 2) x := hd_num.div hd_den hlog_ne
    convert hdiv using 1
    have hlog_split : Real.log (x * (x + 1) / 2) = Real.log x + Real.log ((x + 1) / 2) := by
      rw [show x * (x + 1) / 2 = x * ((x + 1) / 2) by ring,
        Real.log_mul hx0 (by positivity)]
    rw [hlog_split]
    field_simp [hx0, hx1]
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ici 2)
  · exact fun x hx => (htheta_deriv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx2 : 2 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    rw [(htheta_deriv x hx2).deriv]
    apply div_neg_of_neg_of_pos (hg_neg x hx2)
    have hprod_gt1 : 1 < x * (x + 1) / 2 := by nlinarith
    have hlog_pos : 0 < Real.log (x * (x + 1) / 2) := Real.log_pos hprod_gt1
    positivity

/-- Certified decimal intervals for `θ_2 = log₃ 2`, `θ_3 = log₆ 3`, `θ_5 = log₁₅ 5`. -/
theorem fhltTheta_certified_intervals :
    (0.630929 < fhltTheta 2 ∧ fhltTheta 2 < 0.630930) ∧
    (0.613147 < fhltTheta 3 ∧ fhltTheta 3 < 0.613148) ∧
    (0.594316 < fhltTheta 5 ∧ fhltTheta 5 < 0.594317) := by
  have h2 : fhltTheta 2 = Real.log 2 / Real.log 3 := by unfold fhltTheta; norm_num
  have h3 : fhltTheta 3 = Real.log 3 / Real.log 6 := by unfold fhltTheta; norm_num
  have h5 : fhltTheta 5 = Real.log 5 / Real.log 15 := by unfold fhltTheta; norm_num
  rw [h2, h3, h5]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ hlog3]; linarith [Real.log_two_gt_d9, log_three_bounds.2]
  · rw [div_lt_iff₀ hlog3]; linarith [Real.log_two_lt_d9, log_three_bounds.1]
  · rw [lt_div_iff₀ hlog6, h6]; linarith [Real.log_two_lt_d9, log_three_bounds.1]
  · rw [div_lt_iff₀ hlog6, h6]; linarith [Real.log_two_gt_d9, log_three_bounds.2]
  · rw [lt_div_iff₀ hlog15, h15]; linarith [log_three_bounds.2, log_five_bounds.1]
  · rw [div_lt_iff₀ hlog15, h15]; linarith [log_three_bounds.1, log_five_bounds.2]

/-- `θ(x) → 1/2` as `x → ∞`. -/
theorem fhltTheta_tendsto_half :
    Filter.Tendsto fhltTheta Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hrew : ∀ᶠ x : ℝ in Filter.atTop,
      fhltTheta x = 1 / (2 + Real.log ((x + 1) / (2 * x)) / Real.log x) := by
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
    unfold fhltTheta
    have hx0 : 0 < x := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hsplit : Real.log (x * (x + 1) / 2) = 2 * Real.log x + Real.log ((x + 1) / (2 * x)) := by
      rw [show x * (x + 1) / 2 = x ^ 2 * ((x + 1) / (2 * x)) by field_simp,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    rw [hsplit]
    field_simp
  rw [Filter.tendsto_congr' hrew]
  have h1 : Filter.Tendsto (fun x : ℝ => (x + 1) / (2 * x)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    have h2 := h.div_const (2 : ℝ)
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log ((x + 1) / (2 * x))) Filter.atTop
      (nhds (Real.log (1 / 2 : ℝ))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp h1
  have h3 : Filter.Tendsto (fun x : ℝ => Real.log ((x + 1) / (2 * x)) / Real.log x)
      Filter.atTop (nhds 0) :=
    h2.div_atTop Real.tendsto_log_atTop
  have h4 := (tendsto_const_nhds (x := (2 : ℝ))).add h3
  rw [add_zero] at h4
  exact tendsto_const_nhds.div h4 (by norm_num)

/-- **Theorem 6, Part 2 (Asymptotic Packing Exponent Limit):**
    For every prime `p ≥ 2`, `lim_{s → ∞} θ_{M^{(p,s)}} = θ_p = ln p / ln(p(p+1)/2)`. -/
theorem fhltMatrix_packingExponent_tendsto (p : ℕ) [Fact (Nat.Prime p)] :
    Filter.Tendsto (fun s : ℕ => packingExponent (fhltMatrix p s)) Filter.atTop
      (nhds (fhltTheta (p : ℝ))) := by
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set c : ℕ := p * (p + 1) / 2
  have hc_eq : (c : ℝ) = (p : ℝ) * ((p : ℝ) + 1) / 2 := by
    have hdvd : 2 ∣ p * (p + 1) := by
      rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    have hmul : (c : ℝ) * 2 = (p : ℝ) * ((p : ℝ) + 1) := by
      have : c * 2 = p * (p + 1) := Nat.div_mul_cancel hdvd
      exact_mod_cast this
    linarith
  have hc_gt1 : (1 : ℝ) < (c : ℝ) := by rw [hc_eq]; nlinarith
  have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos hc_gt1
  have hrew : ∀ᶠ s : ℕ in Filter.atTop,
      packingExponent (fhltMatrix p s) =
        (Real.log (p : ℝ) + Real.log (1 + 1 / (((p : ℝ) ^ s) * ((p : ℝ) ^ s + 1))) / (s : ℝ)) /
        (Real.log (c : ℝ) + Real.log (1 + 1 / ((c : ℝ) ^ s)) / (s : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with s hs
    have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hrank := fhltMatrix_rank p s hs
    have hW := fhltMatrix_weights p s hs
    unfold packingExponent
    rw [hrank, hW.2.2.1, hW.2.2.2]
    have hcard : Fintype.card (Fin (p ^ s * (p ^ s + 1) + 1)) = p ^ s * (p ^ s + 1) + 1 :=
      Fintype.card_fin _
    rw [hcard]
    have hps_pos : (0 : ℝ) < (p : ℝ) ^ s := pow_pos (by linarith) s
    have hcs_pos : (0 : ℝ) < (c : ℝ) ^ s := pow_pos (by linarith) s
    have hsq : (((c ^ s + 1 : ℕ) : ℝ) * ((c ^ s + 1 : ℕ) : ℝ)) = (((c ^ s + 1 : ℕ) : ℝ)) ^ 2 := by ring
    rw [hsq, Real.log_pow]
    push_cast
    have hnum_eq : ((p : ℝ) ^ s * ((p : ℝ) ^ s + 1) + 1) / ((p : ℝ) ^ s + 1) =
        (p : ℝ) ^ s * (1 + 1 / ((p : ℝ) ^ s * ((p : ℝ) ^ s + 1))) := by
      have h1 : (p : ℝ) ^ s + 1 ≠ 0 := by linarith
      field_simp [hps_pos.ne', h1]
    have hden_eq : (c : ℝ) ^ s + 1 = (c : ℝ) ^ s * (1 + 1 / (c : ℝ) ^ s) := by
      field_simp [hcs_pos.ne']
    rw [hnum_eq, hden_eq,
      Real.log_mul hps_pos.ne' (by positivity), Real.log_pow,
      Real.log_mul hcs_pos.ne' (by positivity), Real.log_pow]
    have hden_ne : (s : ℝ) * Real.log (c : ℝ) + Real.log (1 + 1 / (c : ℝ) ^ s) ≠ 0 := by
      have h1 : 0 < (s : ℝ) * Real.log (c : ℝ) := mul_pos hsR hlogc_pos
      have h2 : 0 ≤ Real.log (1 + 1 / (c : ℝ) ^ s) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      linarith
    field_simp [hsR.ne', hden_ne]
  rw [Filter.tendsto_congr' hrew]
  have h1 : Filter.Tendsto (fun s : ℕ => 1 + 1 / (((p : ℝ) ^ s) * ((p : ℝ) ^ s + 1)))
      Filter.atTop (nhds (1 : ℝ)) := by
    have hp_atTop : Filter.Tendsto (fun s : ℕ => (p : ℝ) ^ s) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by linarith)
    have hp_inv : Filter.Tendsto (fun s : ℕ => ((p : ℝ) ^ s) * ((p : ℝ) ^ s + 1))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun s => ?_) hp_atTop
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hp_inv)
  have h1log : Filter.Tendsto (fun s : ℕ => Real.log (1 + 1 / (((p : ℝ) ^ s) * ((p : ℝ) ^ s + 1))) / (s : ℝ))
      Filter.atTop (nhds 0) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).div_atTop tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun s : ℕ => 1 + 1 / ((c : ℝ) ^ s)) Filter.atTop (nhds (1 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hc_gt1))
  have h2log : Filter.Tendsto (fun s : ℕ => Real.log (1 + 1 / ((c : ℝ) ^ s)) / (s : ℝ))
      Filter.atTop (nhds 0) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).div_atTop tendsto_natCast_atTop_atTop
  have hnum := (tendsto_const_nhds (x := Real.log (p : ℝ))).add h1log
  have hden := (tendsto_const_nhds (x := Real.log (c : ℝ))).add h2log
  rw [add_zero] at hnum hden
  have hdiv := hnum.div hden hlogc_pos.ne'
  change Filter.Tendsto (fun s : ℕ =>
      (Real.log (p : ℝ) + Real.log (1 + 1 / (((p : ℝ) ^ s) * ((p : ℝ) ^ s + 1))) / (s : ℝ)) /
      (Real.log (c : ℝ) + Real.log (1 + 1 / ((c : ℝ) ^ s)) / (s : ℝ)))
    Filter.atTop (nhds (Real.log (p : ℝ) / Real.log (c : ℝ))) at hdiv
  simpa only [fhltTheta, hc_eq] using hdiv

/-- **Theorem 6, Part 2 (Bundled):** Characteristic-`p` negacyclic FHLT family. -/
theorem thm6_part2_fhlt_family (p s : ℕ) [Fact (Nat.Prime p)] (hs : 1 ≤ s) :
    let m := p ^ s * (p ^ s + 1) + 1
    let r := p ^ s + 1
    (∀ j : ℤ, fhltSeq p s (j + (m : ℕ)) = -fhltSeq p s j) ∧
    IsFoolingMatrix (fhltMatrix p s) ∧
    (fhltMatrix p s).rank = r ∧
    maxRowWeight (fhltMatrix p s) = (p * (p + 1) / 2) ^ s + 1 ∧
    maxColWeight (fhltMatrix p s) = (p * (p + 1) / 2) ^ s + 1 :=
  ⟨fhltSeq_negacyclic p s hs, fhltMatrix_isFooling p s hs, fhltMatrix_rank p s hs,
    (fhltMatrix_weights p s hs).2.2.1, (fhltMatrix_weights p s hs).2.2.2⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
