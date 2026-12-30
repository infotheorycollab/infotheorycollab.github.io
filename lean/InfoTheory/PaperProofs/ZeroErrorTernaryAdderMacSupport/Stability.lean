import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import InfoTheory.Bridge.Mathlib
import InfoTheory.Bridge.Coding
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Defs
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Constants

/-!
# Linear Stability of `C_Sh^{(3)}` and Even-Support Corner Converse (Theorem 2)

Formalizes Theorem 2 (`thm:stability`) of
"Two-Sided Bounds and Small-Blocklength Optima for the Zero-Error Ternary Adder Channel":
- Part (a):
  - Optimal ternary output distribution `rStar` on `Fin 5`, discrete convolution `conv3 p q`,
    and reflection-symmetrized distribution `symDist5 r`.
  - Gibbs cross-entropy identity and Pythagorean KL split `D(r ‖ r*) = D(r ‖ r_sym) + D(r_sym ‖ r*)`.
  - Gibbs–Pinsker inequality (5):
    `H(p * q) ≤ C_Sh^{(3)} - (1/2) p_1 q_1 - D(r_sym ‖ r*) - (1/(2 ln 2) - 1/2) max(0, (p_0 - p_2)(q_0 - q_2))`,
    with exact equality iff `(p, q) = (p*, q*)` or `(q*, p*)`.
  - Linear stability inequality (6): `H(p * q) ≤ C_Sh^{(3)} - (1/8) min(p_1, q_1)`.
- Part (b):
  - Even-support corner converse (7): given `HasBinaryCornerBound β₀`, any sequence of ternary
    UD pairs `(A_n, B_n)` with `A_n ⊆ {0, 2}^n` and `|A_n| ≥ 2^{(1 - ε_n)n}` (`ε_n → 0`)
    satisfies `limsup (log₂(|A_n|·|B_n|) / n) ≤ log₂(2^{1 + β₀} + 2)`.
  - Instantiation with `β₀ = 0.4228` (Austrin et al. 2018): `< 2.226834 < C_Sh^{(3)}`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac

/-! ### Distributions on `Fin 3` and `Fin 5` -/

/-- Discrete convolution `p * q` on `{0, 1, 2, 3, 4}` for `p, q : ProbDist (Fin 3)`. -/
def conv3 (p q : ProbDist (Fin 3)) : ProbDist (Fin 5) where
  pmf
    | ⟨0, _⟩ => p.pmf 0 * q.pmf 0
    | ⟨1, _⟩ => p.pmf 0 * q.pmf 1 + p.pmf 1 * q.pmf 0
    | ⟨2, _⟩ => p.pmf 0 * q.pmf 2 + p.pmf 1 * q.pmf 1 + p.pmf 2 * q.pmf 0
    | ⟨3, _⟩ => p.pmf 1 * q.pmf 2 + p.pmf 2 * q.pmf 1
    | ⟨4, _⟩ => p.pmf 2 * q.pmf 2
  nonneg := by
    intro k
    have hp0 := p.nonneg 0; have hp1 := p.nonneg 1; have hp2 := p.nonneg 2
    have hq0 := q.nonneg 0; have hq1 := q.nonneg 1; have hq2 := q.nonneg 2
    fin_cases k <;> dsimp <;> positivity
  sum_one := by
    rw [Fin.sum_univ_five]
    have hp := p.sum_one; rw [Fin.sum_univ_three] at hp
    have hq := q.sum_one; rw [Fin.sum_univ_three] at hq
    dsimp
    nlinarith

/-- Reflection-symmetrized distribution `r_sym(k) = (r_k + r_{4-k}) / 2` on `Fin 5`. -/
noncomputable def symDist5 (r : ProbDist (Fin 5)) : ProbDist (Fin 5) where
  pmf k := (r.pmf k + r.pmf (Fin.rev k)) / 2
  nonneg k := by have := r.nonneg k; have := r.nonneg (Fin.rev k); linarith
  sum_one := by
    rw [Fin.sum_univ_five]
    have hr := r.sum_one; rw [Fin.sum_univ_five] at hr
    simp only [Fin.rev]
    dsimp
    linarith

/-- Optimal ternary output distribution `r* = 1/(2+2√2) · (1/√2, 1, √2, 1, 1/√2)`. -/
noncomputable def rStar : ProbDist (Fin 5) where
  pmf
    | ⟨0, _⟩ => (1 / Real.sqrt 2) / (2 + 2 * Real.sqrt 2)
    | ⟨1, _⟩ => 1 / (2 + 2 * Real.sqrt 2)
    | ⟨2, _⟩ => Real.sqrt 2 / (2 + 2 * Real.sqrt 2)
    | ⟨3, _⟩ => 1 / (2 + 2 * Real.sqrt 2)
    | ⟨4, _⟩ => (1 / Real.sqrt 2) / (2 + 2 * Real.sqrt 2)
  nonneg k := by fin_cases k <;> dsimp <;> positivity
  sum_one := by
    rw [Fin.sum_univ_five]
    dsimp
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hden : 2 + 2 * Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith [hsq2]

/-- Optimal even-support input `p* = (1/2, 0, 1/2)`. -/
noncomputable def pStar : ProbDist (Fin 3) where
  pmf
    | ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1 / 2
  nonneg k := by fin_cases k <;> norm_num
  sum_one := by rw [Fin.sum_univ_three]; norm_num

/-- Optimal full-support input `q* = 1/(2 + √2) · (1, √2, 1)`. -/
noncomputable def qStar : ProbDist (Fin 3) where
  pmf
    | ⟨0, _⟩ => 1 / (2 + Real.sqrt 2)
    | ⟨1, _⟩ => Real.sqrt 2 / (2 + Real.sqrt 2)
    | ⟨2, _⟩ => 1 / (2 + Real.sqrt 2)
  nonneg k := by fin_cases k <;> dsimp <;> positivity
  sum_one := by
    rw [Fin.sum_univ_three]; dsimp
    have hden : 2 + Real.sqrt 2 ≠ 0 := by positivity
    field_simp; ring

lemma rStar_pos (k : Fin 5) : 0 < rStar.pmf k := by
  fin_cases k <;> dsimp [rStar] <;> positivity

lemma rStar_rev (k : Fin 5) : rStar.pmf (Fin.rev k) = rStar.pmf k := by
  fin_cases k <;> rfl

lemma absCont_rStar (r : ProbDist (Fin 5)) : AbsCont r rStar :=
  fun k hk => (ne_of_gt (rStar_pos k) hk).elim

lemma absCont_symDist5 (r : ProbDist (Fin 5)) : AbsCont r (symDist5 r) := by
  intro k hk
  dsimp [symDist5] at hk
  have h1 := r.nonneg k; have h2 := r.nonneg (Fin.rev k)
  linarith

/-! ### Gibbs cross-entropy and Pythagorean identities -/

lemma neg_log2_rStar :
    -log2 (rStar.pmf 0) = Csh3 + 1 / 2 ∧
    -log2 (rStar.pmf 1) = Csh3 ∧
    -log2 (rStar.pmf 2) = Csh3 - 1 / 2 ∧
    -log2 (rStar.pmf 3) = Csh3 ∧
    -log2 (rStar.pmf 4) = Csh3 + 1 / 2 := by
  have hden : (0 : ℝ) < 2 + 2 * Real.sqrt 2 := by positivity
  have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hlog_sq : log2 (Real.sqrt 2) = 1 / 2 := by
    unfold log2
    rw [Real.log_sqrt (by norm_num)]
    have h2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
    field_simp
  have hlog_div : ∀ a b : ℝ, 0 < a → 0 < b → log2 (a / b) = log2 a - log2 b := fun a b ha hb => by
    unfold log2; rw [Real.log_div ha.ne' hb.ne', sub_div]
  have hlog1 : log2 1 = 0 := by unfold log2; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change -log2 ((1 / Real.sqrt 2) / (2 + 2 * Real.sqrt 2)) = Csh3 + 1 / 2
    rw [hlog_div _ _ (by positivity) hden, hlog_div _ _ (by norm_num) hsq, hlog1, hlog_sq]
    unfold Csh3; ring
  · change -log2 (1 / (2 + 2 * Real.sqrt 2)) = Csh3
    rw [hlog_div _ _ (by norm_num) hden, hlog1]
    unfold Csh3; ring
  · change -log2 (Real.sqrt 2 / (2 + 2 * Real.sqrt 2)) = Csh3 - 1 / 2
    rw [hlog_div _ _ hsq hden, hlog_sq]
    unfold Csh3; ring
  · change -log2 (1 / (2 + 2 * Real.sqrt 2)) = Csh3
    rw [hlog_div _ _ (by norm_num) hden, hlog1]
    unfold Csh3; ring
  · change -log2 ((1 / Real.sqrt 2) / (2 + 2 * Real.sqrt 2)) = Csh3 + 1 / 2
    rw [hlog_div _ _ (by positivity) hden, hlog_div _ _ (by norm_num) hsq, hlog1, hlog_sq]
    unfold Csh3; ring

/-- Gibbs cross-entropy identity: `H(r) + D(r ‖ r*) = C_Sh^{(3)} + (1/2) (r_0 + r_4 - r_2)`. -/
lemma gibbs_cross_entropy_rStar (r : ProbDist (Fin 5)) :
    shannonEntropy r + klDivergence r rStar =
      Csh3 + (1 / 2 : ℝ) * (r.pmf 0 + r.pmf 4 - r.pmf 2) := by
  have hcomb : shannonEntropy r + klDivergence r rStar =
      ∑ k : Fin 5, r.pmf k * (-log2 (rStar.pmf k)) := by
    unfold shannonEntropy klDivergence negPLogP
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : r.pmf k ≤ 0
    · have hk0 : r.pmf k = 0 := le_antisymm hk (r.nonneg k)
      simp [hk, hk0]
    · rw [if_neg hk, if_neg hk]
      have hpos : 0 < r.pmf k := lt_of_not_ge hk
      have hqpos : 0 < rStar.pmf k := rStar_pos k
      have hdiv : log2 (r.pmf k / rStar.pmf k) = log2 (r.pmf k) - log2 (rStar.pmf k) := by
        unfold log2; rw [Real.log_div hpos.ne' hqpos.ne', sub_div]
      rw [hdiv]; ring
  rw [hcomb, Fin.sum_univ_five]
  obtain ⟨h0, h1, h2, h3, h4⟩ := neg_log2_rStar
  rw [h0, h1, h2, h3, h4]
  have hr := r.sum_one; rw [Fin.sum_univ_five] at hr
  have hrew : r.pmf 0 * (Csh3 + 1 / 2) + r.pmf 1 * Csh3 + r.pmf 2 * (Csh3 - 1 / 2) +
      r.pmf 3 * Csh3 + r.pmf 4 * (Csh3 + 1 / 2) =
      (r.pmf 0 + r.pmf 1 + r.pmf 2 + r.pmf 3 + r.pmf 4) * Csh3 +
      (1 / 2) * (r.pmf 0 + r.pmf 4 - r.pmf 2) := by ring
  rw [hrew, hr, one_mul]

/-- Pythagorean identity: `D(r ‖ r*) = D(r ‖ r_sym) + D(r_sym ‖ r*)`. -/
lemma klDivergence_pythagorean_rStar (r : ProbDist (Fin 5)) :
    klDivergence r rStar = klDivergence r (symDist5 r) + klDivergence (symDist5 r) rStar := by
  -- First show `klDivergence r rStar - klDivergence r (symDist5 r) = ∑ k, r_k log2 (r_sym k / r* k)`
  have hdiff : klDivergence r rStar - klDivergence r (symDist5 r) =
      ∑ k : Fin 5, if r.pmf k ≤ 0 then 0 else r.pmf k * log2 ((symDist5 r).pmf k / rStar.pmf k) := by
    unfold klDivergence
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : r.pmf k ≤ 0
    · simp [hk]
    · rw [if_neg hk, if_neg hk, if_neg hk]
      have hrp : 0 < r.pmf k := lt_of_not_ge hk
      have hsp : 0 < (symDist5 r).pmf k := by
        dsimp [symDist5]; linarith [r.nonneg (Fin.rev k)]
      have hqp : 0 < rStar.pmf k := rStar_pos k
      have hlog : log2 (r.pmf k / rStar.pmf k) - log2 (r.pmf k / (symDist5 r).pmf k) =
          log2 ((symDist5 r).pmf k / rStar.pmf k) := by
        unfold log2
        rw [Real.log_div hrp.ne' hqp.ne', Real.log_div hrp.ne' hsp.ne', Real.log_div hsp.ne' hqp.ne']
        ring
      rw [← mul_sub, hlog]
  -- Pair `k` with `Fin.rev k` using `rStar_rev` and `(symDist5 r).pmf (Fin.rev k) = (symDist5 r).pmf k`
  have hsym_eq :
      (∑ k : Fin 5, if r.pmf k ≤ 0 then 0 else r.pmf k * log2 ((symDist5 r).pmf k / rStar.pmf k)) =
      klDivergence (symDist5 r) rStar := by
    unfold klDivergence
    have hterm : ∀ k : Fin 5,
        (if r.pmf k ≤ 0 then 0 else r.pmf k * log2 ((symDist5 r).pmf k / rStar.pmf k)) =
        r.pmf k * (if (symDist5 r).pmf k ≤ 0 then 0 else log2 ((symDist5 r).pmf k / rStar.pmf k)) := by
      intro k
      by_cases hk : r.pmf k ≤ 0
      · have hk0 : r.pmf k = 0 := le_antisymm hk (r.nonneg k)
        simp [hk, hk0]
      · have hsp : 0 < (symDist5 r).pmf k := by
          dsimp [symDist5]; linarith [lt_of_not_ge hk, r.nonneg (Fin.rev k)]
        rw [if_neg hk, if_neg (not_le_of_gt hsp)]
    simp_rw [hterm]
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    have hs04 : (symDist5 r).pmf 0 = (symDist5 r).pmf 4 := by dsimp [symDist5, Fin.rev]; ring
    have hs13 : (symDist5 r).pmf 1 = (symDist5 r).pmf 3 := by dsimp [symDist5, Fin.rev]; ring
    have hr04 : rStar.pmf 0 = rStar.pmf 4 := rStar_rev 4
    have hr13 : rStar.pmf 1 = rStar.pmf 3 := rStar_rev 3
    have hd0 : (symDist5 r).pmf 0 = (r.pmf 0 + r.pmf 4) / 2 := rfl
    have hd1 : (symDist5 r).pmf 1 = (r.pmf 1 + r.pmf 3) / 2 := rfl
    have hd2 : (symDist5 r).pmf 2 = r.pmf 2 := by dsimp [symDist5, Fin.rev]; ring
    rw [← hs04, ← hs13, ← hr04, ← hr13]
    have hpull : ∀ (s c : ℝ), (if s ≤ 0 then 0 else s * c) = s * (if s ≤ 0 then 0 else c) :=
      fun s c => by split_ifs <;> ring
    simp_rw [hpull]
    rw [hd0, hd1, hd2]; ring
  linarith

/-! ### Binary Pinsker bound and lower bound on `D(r ‖ r_sym)` -/

/-- Binary Pinsker inequality from `InfoTheory.Bridge.Coding.pinsker_bool`:
    `1 - h₂(x) ≥ (2x - 1)² / (2 ln 2)` for `x ∈ [0, 1]`. -/
lemma one_sub_binaryEntropy_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 * x - 1) ^ 2 / (2 * Real.log 2) ≤ 1 - binaryEntropy x := by
  let P := ProbDist.bernoulli x hx0 hx1
  let Q := ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)
  have hac : AbsCont P Q := fun b hb => by cases b <;> norm_num [Q, ProbDist.bernoulli] at hb
  have hp := pinsker_bool P Q hac
  have hkl : klDivergence P Q = 1 - binaryEntropy x := by
    unfold klDivergence binaryEntropy negPLogP P Q ProbDist.bernoulli
    rw [Fintype.sum_bool]
    dsimp
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hlog2 : log2 (1 / 2 : ℝ) = -1 := by
      unfold log2
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, neg_div,
        div_self (ne_of_gt ln2_pos)]
    have hterm : ∀ t : ℝ, 0 ≤ t →
        (if t ≤ 0 then 0 else t * log2 (t / (1 / 2))) = t - (if t ≤ 0 then 0 else -t * log2 t) := by
      intro t ht
      by_cases ht0 : t ≤ 0
      · have : t = 0 := le_antisymm ht0 ht; simp [ht0, this]
      · rw [if_neg ht0, if_neg ht0]
        have hpos : 0 < t := lt_of_not_ge ht0
        have hdiv : log2 (t / (1 / 2)) = log2 t - log2 (1 / 2) := by
          unfold log2; rw [Real.log_div hpos.ne' (by norm_num), sub_div]
        rw [hdiv, hlog2]; ring
    rw [hterm x hx0, hterm (1 - x) (by linarith)]
    ring
  rw [hkl] at hp
  dsimp [P, Q, ProbDist.bernoulli] at hp
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)]
  have hsq : (2 * x - 1) ^ 2 = 4 * (x - 1 / 2) ^ 2 := by ring
  linarith

/-- Binary KL divergence lower bound via `pinsker_bool`:
    `D(Bern(s) ‖ Bern(s*)) ≥ (2 / ln 2) * (s - s*)²` for `s ∈ [0, 1]`, `s* ∈ (0, 1)`. -/
lemma klDivergence_bernoulli_ge {s s' : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs'0 : 0 < s') (hs'1 : s' < 1) :
    (2 / Real.log 2) * (s - s') ^ 2 ≤
      klDivergence (ProbDist.bernoulli s hs0 hs1) (ProbDist.bernoulli s' hs'0.le hs'1.le) := by
  have hac : AbsCont (ProbDist.bernoulli s hs0 hs1) (ProbDist.bernoulli s' hs'0.le hs'1.le) := by
    intro b hb; cases b <;> dsimp [ProbDist.bernoulli] at hb <;> linarith
  have hp := pinsker_bool (ProbDist.bernoulli s hs0 hs1) (ProbDist.bernoulli s' hs'0.le hs'1.le) hac
  dsimp [ProbDist.bernoulli] at hp
  rw [div_mul_eq_mul_div, div_le_iff₀ ln2_pos, mul_comm (klDivergence _ _)]
  exact hp

/-- Lower bound on `D(r ‖ r_sym)` from the `{0, 4}` pair alone:
    if `r_0 + r_4 > 0`, then `D(r ‖ r_sym) ≥ (r_0 - r_4)² / (2 ln 2 · (r_0 + r_4))`. -/
lemma klDivergence_symDist5_ge_pair04 (r : ProbDist (Fin 5)) (hpos : 0 < r.pmf 0 + r.pmf 4) :
    (r.pmf 0 - r.pmf 4) ^ 2 / (2 * Real.log 2 * (r.pmf 0 + r.pmf 4)) ≤
      klDivergence r (symDist5 r) := by
  -- Drop the nonnegative `{1, 3}` and `{2}` contributions from `klDivergence r (symDist5 r)`
  have hterm13 : 0 ≤
      (if r.pmf 1 ≤ 0 then 0 else r.pmf 1 * log2 (r.pmf 1 / (symDist5 r).pmf 1)) +
      (if r.pmf 3 ≤ 0 then 0 else r.pmf 3 * log2 (r.pmf 3 / (symDist5 r).pmf 3)) := by
    by_cases h13 : r.pmf 1 + r.pmf 3 = 0
    · have h1 : r.pmf 1 = 0 := by linarith [r.nonneg 1, r.nonneg 3]
      have h3 : r.pmf 3 = 0 := by linarith [r.nonneg 1, r.nonneg 3]
      simp [h1, h3]
    · have h13pos : 0 < r.pmf 1 + r.pmf 3 := lt_of_le_of_ne (by linarith [r.nonneg 1, r.nonneg 3]) (Ne.symm h13)
      let x := r.pmf 1 / (r.pmf 1 + r.pmf 3)
      have hx0 : 0 ≤ x := div_nonneg (r.nonneg 1) h13pos.le
      have hx1 : x ≤ 1 := by rw [div_le_one h13pos]; linarith [r.nonneg 3]
      have h1mx : 1 - x = r.pmf 3 / (r.pmf 1 + r.pmf 3) := by
        dsimp [x]; field_simp; ring
      have heq :
          (if r.pmf 1 ≤ 0 then 0 else r.pmf 1 * log2 (r.pmf 1 / (symDist5 r).pmf 1)) +
          (if r.pmf 3 ≤ 0 then 0 else r.pmf 3 * log2 (r.pmf 3 / (symDist5 r).pmf 3)) =
          (r.pmf 1 + r.pmf 3) * (1 - binaryEntropy x) := by
        have hs1 : (symDist5 r).pmf 1 = (r.pmf 1 + r.pmf 3) / 2 := rfl
        have hs3 : (symDist5 r).pmf 3 = (r.pmf 1 + r.pmf 3) / 2 := by dsimp [symDist5, Fin.rev]; ring
        rw [hs1, hs3]
        unfold binaryEntropy negPLogP
        have hpart : ∀ a : ℝ, 0 ≤ a →
            (if a ≤ 0 then 0 else a * log2 (a / ((r.pmf 1 + r.pmf 3) / 2))) =
            (r.pmf 1 + r.pmf 3) * ((a / (r.pmf 1 + r.pmf 3)) -
              (if a / (r.pmf 1 + r.pmf 3) ≤ 0 then 0 else -(a / (r.pmf 1 + r.pmf 3)) * log2 (a / (r.pmf 1 + r.pmf 3)))) := by
          intro a ha
          by_cases ha0 : a ≤ 0
          · have hae : a = 0 := le_antisymm ha0 ha; simp [ha0, hae]
          · have hap : 0 < a := lt_of_not_ge ha0
            have hdp : 0 < a / (r.pmf 1 + r.pmf 3) := div_pos hap h13pos
            rw [if_neg ha0, if_neg (not_le_of_gt hdp)]
            have hlog : log2 (a / ((r.pmf 1 + r.pmf 3) / 2)) = log2 (a / (r.pmf 1 + r.pmf 3)) + 1 := by
              unfold log2
              have harg : a / ((r.pmf 1 + r.pmf 3) / 2) = (a / (r.pmf 1 + r.pmf 3)) * 2 := by field_simp
              rw [harg, Real.log_mul hdp.ne' (by norm_num), add_div, div_self (ne_of_gt ln2_pos)]
            rw [hlog]; field_simp; ring
        rw [hpart (r.pmf 1) (r.nonneg 1), hpart (r.pmf 3) (r.nonneg 3), ← h1mx]
        dsimp [x]; ring
      rw [heq]
      have hge := one_sub_binaryEntropy_ge hx0 hx1
      have hnn : 0 ≤ 1 - binaryEntropy x := le_trans (by positivity) hge
      exact mul_nonneg h13pos.le hnn
  have hterm2 : (if r.pmf 2 ≤ 0 then 0 else r.pmf 2 * log2 (r.pmf 2 / (symDist5 r).pmf 2)) = 0 := by
    have hs2 : (symDist5 r).pmf 2 = r.pmf 2 := by dsimp [symDist5, Fin.rev]; ring
    rw [hs2]
    by_cases h2 : r.pmf 2 ≤ 0
    · simp [h2]
    · rw [if_neg h2, div_self (ne_of_gt (lt_of_not_ge h2))]
      unfold log2; simp
  -- Exact identity for the `{0, 4}` contribution: `(r_0 + r_4) * (1 - h_2(r_0 / (r_0 + r_4)))`
  let x := r.pmf 0 / (r.pmf 0 + r.pmf 4)
  have hx0 : 0 ≤ x := div_nonneg (r.nonneg 0) hpos.le
  have hx1 : x ≤ 1 := by rw [div_le_one hpos]; linarith [r.nonneg 4]
  have h1mx : 1 - x = r.pmf 4 / (r.pmf 0 + r.pmf 4) := by dsimp [x]; field_simp; ring
  have hterm04 :
      (if r.pmf 0 ≤ 0 then 0 else r.pmf 0 * log2 (r.pmf 0 / (symDist5 r).pmf 0)) +
      (if r.pmf 4 ≤ 0 then 0 else r.pmf 4 * log2 (r.pmf 4 / (symDist5 r).pmf 4)) =
      (r.pmf 0 + r.pmf 4) * (1 - binaryEntropy x) := by
    have hs0 : (symDist5 r).pmf 0 = (r.pmf 0 + r.pmf 4) / 2 := rfl
    have hs4 : (symDist5 r).pmf 4 = (r.pmf 0 + r.pmf 4) / 2 := by dsimp [symDist5, Fin.rev]; ring
    rw [hs0, hs4]
    unfold binaryEntropy negPLogP
    have hpart : ∀ a : ℝ, 0 ≤ a →
        (if a ≤ 0 then 0 else a * log2 (a / ((r.pmf 0 + r.pmf 4) / 2))) =
        (r.pmf 0 + r.pmf 4) * ((a / (r.pmf 0 + r.pmf 4)) -
          (if a / (r.pmf 0 + r.pmf 4) ≤ 0 then 0 else -(a / (r.pmf 0 + r.pmf 4)) * log2 (a / (r.pmf 0 + r.pmf 4)))) := by
      intro a ha
      by_cases ha0 : a ≤ 0
      · have hae : a = 0 := le_antisymm ha0 ha; simp [ha0, hae]
      · have hap : 0 < a := lt_of_not_ge ha0
        have hdp : 0 < a / (r.pmf 0 + r.pmf 4) := div_pos hap hpos
        rw [if_neg ha0, if_neg (not_le_of_gt hdp)]
        have hlog : log2 (a / ((r.pmf 0 + r.pmf 4) / 2)) = log2 (a / (r.pmf 0 + r.pmf 4)) + 1 := by
          unfold log2
          have harg : a / ((r.pmf 0 + r.pmf 4) / 2) = (a / (r.pmf 0 + r.pmf 4)) * 2 := by field_simp
          rw [harg, Real.log_mul hdp.ne' (by norm_num), add_div, div_self (ne_of_gt ln2_pos)]
        rw [hlog]; field_simp; ring
    rw [hpart (r.pmf 0) (r.nonneg 0), hpart (r.pmf 4) (r.nonneg 4), ← h1mx]
    dsimp [x]; ring
  have hkl_ge : (r.pmf 0 + r.pmf 4) * (1 - binaryEntropy x) ≤ klDivergence r (symDist5 r) := by
    unfold klDivergence
    rw [Fin.sum_univ_five]
    linarith [hterm04, hterm13, hterm2]
  have hpinsk := mul_le_mul_of_nonneg_left (one_sub_binaryEntropy_ge hx0 hx1) hpos.le
  have hsimp : (r.pmf 0 + r.pmf 4) * ((2 * x - 1) ^ 2 / (2 * Real.log 2)) =
      (r.pmf 0 - r.pmf 4) ^ 2 / (2 * Real.log 2 * (r.pmf 0 + r.pmf 4)) := by
    dsimp [x]; field_simp; ring
  rw [hsimp] at hpinsk
  exact hpinsk.trans hkl_ge

/-! ### Theorem 2(a): Gibbs–Pinsker inequality, equality case, and linear stability -/

/-- Theorem 2(a) part 1: Gibbs–Pinsker inequality (5) for all `p, q : ProbDist (Fin 3)`. -/
theorem gibbs_pinsker_ternary (p q : ProbDist (Fin 3)) :
    shannonEntropy (conv3 p q) ≤
      Csh3 - (1 / 2 : ℝ) * (p.pmf 1 * q.pmf 1) - klDivergence (symDist5 (conv3 p q)) rStar -
      (1 / (2 * Real.log 2) - 1 / 2) * max 0 ((p.pmf 0 - p.pmf 2) * (q.pmf 0 - q.pmf 2)) := by
  set r := conv3 p q
  have hgibbs := gibbs_cross_entropy_rStar r
  have hpyth := klDivergence_pythagorean_rStar r
  have hdiff_id : r.pmf 0 + r.pmf 4 - r.pmf 2 =
      (p.pmf 0 - p.pmf 2) * (q.pmf 0 - q.pmf 2) - p.pmf 1 * q.pmf 1 := by
    dsimp [r, conv3]; ring
  -- We need: (1/2) * αβ - D(r ‖ r_sym) ≤ -(1/(2 ln 2) - 1/2) * max 0 (αβ)
  set u := p.pmf 0 + p.pmf 2
  set α := p.pmf 0 - p.pmf 2
  set v := q.pmf 0 + q.pmf 2
  set β := q.pmf 0 - q.pmf 2
  have hsym_nonneg : 0 ≤ klDivergence r (symDist5 r) :=
    klDivergence_nonneg r (symDist5 r) (absCont_symDist5 r)
  have hkey : (1 / 2 : ℝ) * (α * β) - klDivergence r (symDist5 r) ≤
      -(1 / (2 * Real.log 2) - 1 / 2) * max 0 (α * β) := by
    by_cases hαβ : α * β ≤ 0
    · rw [max_eq_left hαβ]; linarith
    · push_neg at hαβ
      rw [max_eq_right hαβ.le]
      -- Here αβ > 0, so u > 0, v > 0, and r_0 + r_4 = (uv + αβ)/2 > 0
      have hu0 : 0 ≤ u := by dsimp [u]; linarith [p.nonneg 0, p.nonneg 2]
      have hv0 : 0 ≤ v := by dsimp [v]; linarith [q.nonneg 0, q.nonneg 2]
      have hα_le : |α| ≤ u := by
        dsimp [α, u]; rw [abs_le]; constructor <;> linarith [p.nonneg 0, p.nonneg 2]
      have hβ_le : |β| ≤ v := by
        dsimp [β, v]; rw [abs_le]; constructor <;> linarith [q.nonneg 0, q.nonneg 2]
      have huv_ge : α * β ≤ u * v := by
        calc α * β ≤ |α * β| := le_abs_self _
          _ = |α| * |β| := abs_mul α β
          _ ≤ u * v := mul_le_mul hα_le hβ_le (abs_nonneg β) hu0
      have hr04 : r.pmf 0 + r.pmf 4 = (u * v + α * β) / 2 := by dsimp [r, conv3, u, α, v, β]; ring
      have hr04_diff : r.pmf 0 - r.pmf 4 = (u * β + v * α) / 2 := by dsimp [r, conv3, u, α, v, β]; ring
      have hpos : 0 < r.pmf 0 + r.pmf 4 := by linarith
      have hpair := klDivergence_symDist5_ge_pair04 r hpos
      -- AM-GM: (uβ + vα)² ≥ 4 u v α β (since αβ > 0, uβ and vα have the same sign!)
      have hamgm : 4 * (u * v) * (α * β) ≤ (u * β + v * α) ^ 2 := by
        have : 0 ≤ (u * β - v * α) ^ 2 := sq_nonneg _
        linarith
      -- Therefore (r_0 - r_4)² / (2 ln 2 * (r_0 + r_4)) = (uβ + vα)² / (4 ln 2 * (uv + αβ))
      -- ≥ 4 u v α β / (4 ln 2 * 2 u v) = α β / (2 ln 2)
      have hbound : α * β / (2 * Real.log 2) ≤
          (r.pmf 0 - r.pmf 4) ^ 2 / (2 * Real.log 2 * (r.pmf 0 + r.pmf 4)) := by
        rw [hr04, hr04_diff]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hcore : α * β * ((u * v + α * β) / 2) ≤ ((u * β + v * α) / 2) ^ 2 := by
          have h1 : α * β * ((u * v + α * β) / 2) ≤ α * β * (u * v) := by nlinarith
          linarith [hamgm, show ((u * β + v * α) / 2) ^ 2 = (u * β + v * α) ^ 2 / 4 by ring]
        have hmul := mul_le_mul_of_nonneg_right hcore (by positivity : (0 : ℝ) ≤ 2 * Real.log 2)
        linarith
      have hkl_ge : α * β / (2 * Real.log 2) ≤ klDivergence r (symDist5 r) := hbound.trans hpair
      have hrew : (1 / (2 * Real.log 2) - 1 / 2) * (α * β) = α * β / (2 * Real.log 2) - (1 / 2) * (α * β) := by ring
      linarith
  linarith

set_option maxHeartbeats 800000 in
/-- Theorem 2(a) part 2: Equality in (5) holds iff `(p, q) = (p*, q*)` or `(p, q) = (q*, p*)`. -/
theorem shannonEntropy_conv3_eq_Csh3_iff (p q : ProbDist (Fin 3)) :
    shannonEntropy (conv3 p q) = Csh3 ↔ (p = pStar ∧ q = qStar) ∨ (p = qStar ∧ q = pStar) := by
  constructor
  · intro heq
    set r := conv3 p q
    have hgibbs := gibbs_cross_entropy_rStar r
    have hpyth := klDivergence_pythagorean_rStar r
    have hgp := gibbs_pinsker_ternary p q
    have hkl_sym_nn : 0 ≤ klDivergence (symDist5 r) rStar :=
      klDivergence_nonneg (symDist5 r) rStar (absCont_rStar _)
    have hkl_r_nn : 0 ≤ klDivergence r (symDist5 r) :=
      klDivergence_nonneg r (symDist5 r) (absCont_symDist5 r)
    have hp1q1_nn : 0 ≤ p.pmf 1 * q.pmf 1 := mul_nonneg (p.nonneg 1) (q.nonneg 1)
    have hcoeff_pos : 0 < 1 / (2 * Real.log 2) - 1 / 2 := by
      have := ln2_lt_06932
      rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hmax_nn : 0 ≤ max 0 ((p.pmf 0 - p.pmf 2) * (q.pmf 0 - q.pmf 2)) := le_max_left _ _
    -- Equality forces all four nonnegative deficit terms to be 0!
    have hp1q1 : p.pmf 1 * q.pmf 1 = 0 := by nlinarith
    have hkl_sym_zero : klDivergence (symDist5 r) rStar = 0 := by nlinarith
    have hmax_zero : max 0 ((p.pmf 0 - p.pmf 2) * (q.pmf 0 - q.pmf 2)) = 0 := by nlinarith
    have hαβ_le : (p.pmf 0 - p.pmf 2) * (q.pmf 0 - q.pmf 2) ≤ 0 := by
      have := le_max_right (0 : ℝ) ((p.pmf 0 - p.pmf 2) * (q.pmf 0 - q.pmf 2))
      linarith
    have hdiff_id : r.pmf 0 + r.pmf 4 - r.pmf 2 =
        (p.pmf 0 - p.pmf 2) * (q.pmf 0 - q.pmf 2) - p.pmf 1 * q.pmf 1 := by
      dsimp [r, conv3]; ring
    have hkl_r_zero : klDivergence r (symDist5 r) = 0 := by linarith
    have hrsym_eq : symDist5 r = rStar :=
      (klDivergence_eq_zero_iff (symDist5 r) rStar (absCont_rStar _)).mp hkl_sym_zero
    have hr_eq_sym : r = symDist5 r :=
      (klDivergence_eq_zero_iff r (symDist5 r) (absCont_symDist5 _)).mp hkl_r_zero
    have hr_eq : r = rStar := hr_eq_sym.trans hrsym_eq
    -- Extract coordinate equations from `r = rStar`
    have hr0 : p.pmf 0 * q.pmf 0 = rStar.pmf 0 := congrArg (fun d => d.pmf 0) hr_eq
    have hr1 : p.pmf 0 * q.pmf 1 + p.pmf 1 * q.pmf 0 = rStar.pmf 1 := congrArg (fun d => d.pmf 1) hr_eq
    have hr3 : p.pmf 1 * q.pmf 2 + p.pmf 2 * q.pmf 1 = rStar.pmf 3 := congrArg (fun d => d.pmf 3) hr_eq
    have hr4 : p.pmf 2 * q.pmf 2 = rStar.pmf 4 := congrArg (fun d => d.pmf 4) hr_eq
    have hr1_pos : 0 < rStar.pmf 1 := rStar_pos 1
    have hr13 : rStar.pmf 1 = rStar.pmf 3 := rStar_rev 3
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2sq : (2 + Real.sqrt 2) * Real.sqrt 2 = 2 + 2 * Real.sqrt 2 := by nlinarith
    have hden_ne : 2 + 2 * Real.sqrt 2 ≠ 0 := by positivity
    have hden2_ne : 2 + Real.sqrt 2 ≠ 0 := by positivity
    rcases mul_eq_zero.mp hp1q1 with hp1 | hq1
    · left
      rw [hp1, zero_mul, add_zero] at hr1
      rw [hp1, zero_mul, zero_add] at hr3
      have hq1_ne : q.pmf 1 ≠ 0 := by intro h; rw [h, mul_zero] at hr1; linarith
      have hp0_eq_p2 : p.pmf 0 = p.pmf 2 := mul_right_cancel₀ hq1_ne (by linarith)
      have hp_sum := p.sum_one; rw [Fin.sum_univ_three] at hp_sum
      have hp0 : p.pmf 0 = 1 / 2 := by linarith
      have hp2 : p.pmf 2 = 1 / 2 := by linarith
      have hp_eq : p = pStar := by
        have hext : ∀ {P Q : ProbDist (Fin 3)}, (∀ k, P.pmf k = Q.pmf k) → P = Q := by
          intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
        apply hext; intro k; fin_cases k <;> assumption
      have hq0 : q.pmf 0 = 1 / (2 + Real.sqrt 2) := by
        rw [hp0] at hr0; dsimp [rStar] at hr0
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        rw [eq_div_iff hden2_ne]
        have hr0' : q.pmf 0 * ((2 + 2 * Real.sqrt 2) * Real.sqrt 2) = 2 := by
          have := congrArg (fun t => t * (2 * ((2 + 2 * Real.sqrt 2) * Real.sqrt 2))) hr0
          field_simp at this; linarith
        have hfactor : (2 + 2 * Real.sqrt 2) * Real.sqrt 2 = 2 * (2 + Real.sqrt 2) := by nlinarith [hsq]
        rw [hfactor] at hr0'; linarith
      have hq1' : q.pmf 1 = Real.sqrt 2 / (2 + Real.sqrt 2) := by
        rw [hp0] at hr1; dsimp [rStar] at hr1
        rw [eq_div_iff hden2_ne]
        have hr1' : q.pmf 1 * (2 + 2 * Real.sqrt 2) = 2 := by
          have := congrArg (fun t => t * (2 * (2 + 2 * Real.sqrt 2))) hr1
          field_simp at this; linarith
        have hfactor : q.pmf 1 * (2 + Real.sqrt 2) * Real.sqrt 2 = q.pmf 1 * (2 + 2 * Real.sqrt 2) := by
          nlinarith [h2sq]
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        exact mul_right_cancel₀ hsq_ne (by linarith [hsq])
      have hq2 : q.pmf 2 = 1 / (2 + Real.sqrt 2) := by
        rw [hp2] at hr4; dsimp [rStar] at hr4
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        rw [eq_div_iff hden2_ne]
        have hr4' : q.pmf 2 * ((2 + 2 * Real.sqrt 2) * Real.sqrt 2) = 2 := by
          have := congrArg (fun t => t * (2 * ((2 + 2 * Real.sqrt 2) * Real.sqrt 2))) hr4
          field_simp at this; linarith
        have hfactor : (2 + 2 * Real.sqrt 2) * Real.sqrt 2 = 2 * (2 + Real.sqrt 2) := by nlinarith [hsq]
        rw [hfactor] at hr4'; linarith
      have hq_eq : q = qStar := by
        have hext : ∀ {P Q : ProbDist (Fin 3)}, (∀ k, P.pmf k = Q.pmf k) → P = Q := by
          intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
        apply hext; intro k; fin_cases k <;> assumption
      exact ⟨hp_eq, hq_eq⟩
    · right
      rw [hq1, mul_zero, zero_add] at hr1
      rw [hq1, mul_zero, add_zero] at hr3
      have hp1_ne : p.pmf 1 ≠ 0 := by intro h; rw [h, zero_mul] at hr1; linarith
      have hq0_eq_q2 : q.pmf 0 = q.pmf 2 := mul_left_cancel₀ hp1_ne (by linarith)
      have hq_sum := q.sum_one; rw [Fin.sum_univ_three] at hq_sum
      have hq0 : q.pmf 0 = 1 / 2 := by linarith
      have hq2 : q.pmf 2 = 1 / 2 := by linarith
      have hq_eq : q = pStar := by
        have hext : ∀ {P Q : ProbDist (Fin 3)}, (∀ k, P.pmf k = Q.pmf k) → P = Q := by
          intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
        apply hext; intro k; fin_cases k <;> assumption
      have hp0 : p.pmf 0 = 1 / (2 + Real.sqrt 2) := by
        rw [hq0] at hr0; dsimp [rStar] at hr0
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        rw [eq_div_iff hden2_ne]
        have hr0' : p.pmf 0 * ((2 + 2 * Real.sqrt 2) * Real.sqrt 2) = 2 := by
          have := congrArg (fun t => t * (2 * ((2 + 2 * Real.sqrt 2) * Real.sqrt 2))) hr0
          field_simp at this; linarith
        have hfactor : (2 + 2 * Real.sqrt 2) * Real.sqrt 2 = 2 * (2 + Real.sqrt 2) := by nlinarith [hsq]
        rw [hfactor] at hr0'; linarith
      have hp1' : p.pmf 1 = Real.sqrt 2 / (2 + Real.sqrt 2) := by
        rw [hq0] at hr1; dsimp [rStar] at hr1
        rw [eq_div_iff hden2_ne]
        have hr1' : p.pmf 1 * (2 + 2 * Real.sqrt 2) = 2 := by
          have := congrArg (fun t => t * (2 * (2 + 2 * Real.sqrt 2))) hr1
          field_simp at this; linarith
        have hfactor : p.pmf 1 * (2 + Real.sqrt 2) * Real.sqrt 2 = p.pmf 1 * (2 + 2 * Real.sqrt 2) := by
          nlinarith [h2sq]
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        exact mul_right_cancel₀ hsq_ne (by linarith [hsq])
      have hp2 : p.pmf 2 = 1 / (2 + Real.sqrt 2) := by
        rw [hq2] at hr4; dsimp [rStar] at hr4
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        rw [eq_div_iff hden2_ne]
        have hr4' : p.pmf 2 * ((2 + 2 * Real.sqrt 2) * Real.sqrt 2) = 2 := by
          have := congrArg (fun t => t * (2 * ((2 + 2 * Real.sqrt 2) * Real.sqrt 2))) hr4
          field_simp at this; linarith
        have hfactor : (2 + 2 * Real.sqrt 2) * Real.sqrt 2 = 2 * (2 + Real.sqrt 2) := by nlinarith [hsq]
        rw [hfactor] at hr4'; linarith
      have hp_eq : p = qStar := by
        have hext : ∀ {P Q : ProbDist (Fin 3)}, (∀ k, P.pmf k = Q.pmf k) → P = Q := by
          intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
        apply hext; intro k; fin_cases k <;> assumption
      exact ⟨hp_eq, hq_eq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hconv : conv3 pStar qStar = rStar := by
        have hext : ∀ {P Q : ProbDist (Fin 5)}, (∀ k, P.pmf k = Q.pmf k) → P = Q := by
          intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
        apply hext; intro k
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        have h1 : 2 + Real.sqrt 2 ≠ 0 := by positivity
        have h2 : 2 + 2 * Real.sqrt 2 ≠ 0 := by positivity
        fin_cases k <;> dsimp [conv3, pStar, qStar, rStar] <;> field_simp <;> nlinarith
      have hgibbs := gibbs_cross_entropy_rStar rStar
      have hkl0 : klDivergence rStar rStar = 0 :=
        (klDivergence_eq_zero_iff rStar rStar (absCont_rStar _)).mpr rfl
      have hbal : rStar.pmf 0 + rStar.pmf 4 - rStar.pmf 2 = 0 := by
        dsimp [rStar]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        have h2 : 2 + 2 * Real.sqrt 2 ≠ 0 := by positivity
        field_simp; nlinarith
      rw [hconv]; linarith
    · have hconv : conv3 qStar pStar = rStar := by
        have hext : ∀ {P Q : ProbDist (Fin 5)}, (∀ k, P.pmf k = Q.pmf k) → P = Q := by
          intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
        apply hext; intro k
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        have h1 : 2 + Real.sqrt 2 ≠ 0 := by positivity
        have h2 : 2 + 2 * Real.sqrt 2 ≠ 0 := by positivity
        fin_cases k <;> dsimp [conv3, pStar, qStar, rStar] <;> field_simp <;> nlinarith
      have hgibbs := gibbs_cross_entropy_rStar rStar
      have hkl0 : klDivergence rStar rStar = 0 :=
        (klDivergence_eq_zero_iff rStar rStar (absCont_rStar _)).mpr rfl
      have hbal : rStar.pmf 0 + rStar.pmf 4 - rStar.pmf 2 = 0 := by
        dsimp [rStar]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
        have h2 : 2 + 2 * Real.sqrt 2 ≠ 0 := by positivity
        field_simp; nlinarith
      rw [hconv]; linarith

set_option maxHeartbeats 800000 in
/-- Theorem 2(a) part 3: Linear stability inequality (6):
    `H(p * q) ≤ C_Sh^{(3)} - (1/8) min(p_1, q_1)`. -/
theorem linear_stability_ternary (p q : ProbDist (Fin 3)) :
    shannonEntropy (conv3 p q) ≤ Csh3 - (1 / 8 : ℝ) * min (p.pmf 1) (q.pmf 1) := by
  set t := min (p.pmf 1) (q.pmf 1)
  set M := max (p.pmf 1) (q.pmf 1)
  have ht0 : 0 ≤ t := le_min (p.nonneg 1) (q.nonneg 1)
  have hgp := gibbs_pinsker_ternary p q
  have hkl_nn : 0 ≤ klDivergence (symDist5 (conv3 p q)) rStar :=
    klDivergence_nonneg _ _ (absCont_rStar _)
  have hcoeff_nn : 0 ≤ (1 / (2 * Real.log 2) - 1 / 2) *
      max 0 ((p.pmf 0 - p.pmf 2) * (q.pmf 0 - q.pmf 2)) := by
    have := ln2_lt_06932
    have h1 : 0 ≤ 1 / (2 * Real.log 2) - 1 / 2 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact mul_nonneg h1 (le_max_left _ _)
  by_cases ht_zero : t = 0
  · rw [ht_zero, mul_zero, sub_zero]
    have hp1q1 : 0 ≤ p.pmf 1 * q.pmf 1 := mul_nonneg (p.nonneg 1) (q.nonneg 1)
    linarith
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
  have htM : t ≤ M := min_le_max
  have hM0 : 0 ≤ M := le_trans ht0 htM
  have hp1_le : p.pmf 1 ≤ 1 := by
    have := p.sum_one; rw [Fin.sum_univ_three] at this; linarith [p.nonneg 0, p.nonneg 2]
  have hq1_le : q.pmf 1 ≤ 1 := by
    have := q.sum_one; rw [Fin.sum_univ_three] at this; linarith [q.nonneg 0, q.nonneg 2]
  have hM1 : M ≤ 1 := max_le hp1_le hq1_le
  have hprod : p.pmf 1 * q.pmf 1 = t * M := by
    dsimp [t, M]; rcases le_total (p.pmf 1) (q.pmf 1) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  -- Odd-output indicator map `oddMap : Fin 5 → Bool`
  let oddMap : Fin 5 → Bool := fun k => k.val == 1 || k.val == 3
  set r := conv3 p q
  set s := r.pmf 1 + r.pmf 3
  have hs_eq : s = M + t * (1 - 2 * M) := by
    have hp_sum := p.sum_one; rw [Fin.sum_univ_three] at hp_sum
    have hq_sum := q.sum_one; rw [Fin.sum_univ_three] at hq_sum
    have hp02 : p.pmf 0 + p.pmf 2 = 1 - p.pmf 1 := by linarith
    have hq02 : q.pmf 0 + q.pmf 2 = 1 - q.pmf 1 := by linarith
    have h1 : s = p.pmf 1 * (1 - q.pmf 1) + q.pmf 1 * (1 - p.pmf 1) := by
      dsimp [s, r, conv3]
      rw [show p.pmf 0 * q.pmf 1 + p.pmf 1 * q.pmf 0 + (p.pmf 1 * q.pmf 2 + p.pmf 2 * q.pmf 1) =
          p.pmf 1 * (q.pmf 0 + q.pmf 2) + q.pmf 1 * (p.pmf 0 + p.pmf 2) by ring, hp02, hq02]
    have hsum : p.pmf 1 + q.pmf 1 = t + M := by
      dsimp [t, M]; rcases le_total (p.pmf 1) (q.pmf 1) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, add_comm]
    nlinarith [h1, hsum, hprod]
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [r.nonneg 1, r.nonneg 3]
  have hs1 : s ≤ 1 := by
    have hr := r.sum_one; rw [Fin.sum_univ_five] at hr
    dsimp [s]; linarith [r.nonneg 0, r.nonneg 2, r.nonneg 4]
  have ha0 : 0 < aStar := by linarith [aStar_gt]
  have ha1 : aStar < 1 := by linarith [aStar_lt]
  -- DPI: `D(Bern(s) ‖ Bern(a*)) ≤ D(r_sym ‖ r*)`
  have hmap_sym : (symDist5 r).map oddMap = ProbDist.bernoulli s hs0 hs1 := by
    have hext : ∀ {P Q : ProbDist Bool}, (∀ b, P.pmf b = Q.pmf b) → P = Q := by
      intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
    apply hext; intro b; dsimp [ProbDist.map, ProbDist.bernoulli]; rw [Fin.sum_univ_five]
    have hr := r.sum_one; rw [Fin.sum_univ_five] at hr
    cases b <;> simp [oddMap, symDist5, Fin.rev, s] <;> linarith
  have hmap_star : rStar.map oddMap = ProbDist.bernoulli aStar ha0.le ha1.le := by
    have hext : ∀ {P Q : ProbDist Bool}, (∀ b, P.pmf b = Q.pmf b) → P = Q := by
      intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
    apply hext; intro b; dsimp [ProbDist.map, ProbDist.bernoulli]; rw [Fin.sum_univ_five]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcube : Real.sqrt 2 * Real.sqrt 2 ^ 2 = 2 * Real.sqrt 2 := by rw [hsq2]; ring
    have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hden : 2 + 2 * Real.sqrt 2 ≠ 0 := by positivity
    cases b <;> simp [oddMap, rStar, aStar] <;> field_simp
    · have : Real.sqrt 2 * 2 * (1 + Real.sqrt 2) * (1 - (Real.sqrt 2 - 1)) =
          4 * Real.sqrt 2 + 2 * Real.sqrt 2 ^ 2 - 2 * (Real.sqrt 2 * Real.sqrt 2 ^ 2) := by ring
      rw [this, hsq2]; ring
    · nlinarith [hsq]
  have hdpi : (2 / Real.log 2) * (s - aStar) ^ 2 ≤ klDivergence (symDist5 r) rStar := by
    calc (2 / Real.log 2) * (s - aStar) ^ 2
        ≤ klDivergence (ProbDist.bernoulli s hs0 hs1) (ProbDist.bernoulli aStar ha0.le ha1.le) :=
          klDivergence_bernoulli_ge hs0 hs1 ha0 ha1
      _ = klDivergence ((symDist5 r).map oddMap) (rStar.map oddMap) := by rw [hmap_sym, hmap_star]
      _ ≤ klDivergence (symDist5 r) rStar := klDivergence_map_le oddMap (symDist5 r) rStar (absCont_rStar _)
  -- Hence Csh3 - H(p*q) ≥ (1/2) t M + (2 / ln 2) (s - aStar)^2
  suffices hcase : (1 / 8 : ℝ) * t ≤ (1 / 2 : ℝ) * (t * M) + (2 / Real.log 2) * (s - aStar) ^ 2 by
    linarith [hgp, hprod, hdpi, hcoeff_nn]
  -- Three-case analysis on M
  by_cases hM_ge : (1 / 4 : ℝ) ≤ M
  · -- Case 1: M ≥ 1/4
    have : 0 ≤ (2 / Real.log 2) * (s - aStar) ^ 2 := by positivity
    nlinarith
  push_neg at hM_ge
  have hs_le : s ≤ 2 * M * (1 - M) := by
    rw [hs_eq]
    have : 0 < 1 - 2 * M := by linarith
    nlinarith
  have ha_lo := aStar_gt
  have hln2_hi := ln2_lt_0693148
  by_cases hM_mid : (22 : ℝ) / 100 ≤ M
  · -- Case 2: 0.22 ≤ M < 1/4
    have hs_lt : s < 3 / 8 := by nlinarith
    have hdiff : (39213 : ℝ) / 1000000 < aStar - s := by linarith
    have hsq_diff : ((39213 : ℝ) / 1000000) ^ 2 < (s - aStar) ^ 2 := by nlinarith
    have hinv_ln2 : (2 : ℝ) / ((693148 : ℝ) / 1000000) < 2 / Real.log 2 :=
      div_lt_div_of_pos_left (by norm_num) ln2_pos hln2_hi
    have hterm : (2 / ((693148 : ℝ) / 1000000)) * ((39213 : ℝ) / 1000000) ^ 2 <
        (2 / Real.log 2) * (s - aStar) ^ 2 :=
      mul_lt_mul'' hinv_ln2 hsq_diff (by positivity) (by positivity)
    -- Divide by t < 1/4: (1/2)*M*t + (2/ln 2)*(s-a*)^2 ≥ (0.11 + (2/0.693148)*0.039213^2 / 0.25) * t > (1/8) * t
    have hnum : (1 / 8 : ℝ) < (11 : ℝ) / 100 +
        (2 / ((693148 : ℝ) / 1000000)) * ((39213 : ℝ) / 1000000) ^ 2 * 4 := by norm_num
    nlinarith
  · -- Case 3: 0 < M < 0.22
    push_neg at hM_mid
    have hs_lt : s < (3432 : ℝ) / 10000 := by
      have : 2 * M * (1 - M) < 2 * ((22 : ℝ) / 100) * (1 - (22 : ℝ) / 100) := by nlinarith
      linarith
    have hdiff : (71013 : ℝ) / 1000000 < aStar - s := by linarith
    -- AM-GM: (1/2) t M + (2 / ln 2) (s - a*)^2 ≥ 2 * sqrt((1/2) t M * (2 / ln 2) (s - a*)^2)
    -- = (2 * (a* - s) / sqrt(ln 2)) * sqrt(t * M) ≥ (2 * (a* - s) / sqrt(ln 2)) * t
    -- Even simpler without sqrt: ((1/2) M * t + (2 / ln 2) (s - a*)^2) ≥ (1/8) t
    -- because (1/2) t M + (2 / ln 2) (a* - s)^2 ≥ (1/2) t^2 + (2 / ln 2) (a* - s)^2
    -- and by AM-GM: (1/2) t^2 + (2 / ln 2) (a* - s)^2 ≥ (2 / sqrt(ln 2)) (a* - s) * t!
    -- Squaring: (1/2) * t^2 * (2 / ln 2) * (a* - s)^2 = (a* - s)^2 / ln 2 * t^2 > (1/16)^2 * t^2!
    have hnum : ((1 : ℝ) / 16) ^ 2 < ((71013 : ℝ) / 1000000) ^ 2 / ((693148 : ℝ) / 1000000) := by
      norm_num
    have hdiv : ((71013 : ℝ) / 1000000) ^ 2 / ((693148 : ℝ) / 1000000) < (s - aStar) ^ 2 / Real.log 2 := by
      have hsq_diff : ((71013 : ℝ) / 1000000) ^ 2 < (s - aStar) ^ 2 := by nlinarith
      have h1 : ((71013 : ℝ) / 1000000) ^ 2 / ((693148 : ℝ) / 1000000) <
          ((71013 : ℝ) / 1000000) ^ 2 / Real.log 2 :=
        div_lt_div_of_pos_left (by positivity) ln2_pos hln2_hi
      have h2 : ((71013 : ℝ) / 1000000) ^ 2 / Real.log 2 < (s - aStar) ^ 2 / Real.log 2 :=
        div_lt_div_of_pos_right hsq_diff ln2_pos
      linarith
    -- (t/2 - (1/8))^2 ≥ 0 isn't tight; use (t / sqrt 2 - sqrt(2/ln 2)*(a* - s))^2 ≥ 0, i.e.,
    -- for any a, b ≥ 0, a + b ≥ 2*c whenever a*b ≥ c^2!
    have ha_nn : 0 ≤ (1 / 2 : ℝ) * (t * M) := by positivity
    have hb_nn : 0 ≤ (2 / Real.log 2) * (s - aStar) ^ 2 := by positivity
    have hprod_ge : ((1 / 16 : ℝ) * t) ^ 2 ≤ ((1 / 2 : ℝ) * (t * M)) * ((2 / Real.log 2) * (s - aStar) ^ 2) := by
      have h1 : (1 / 2 : ℝ) * (t * t) ≤ (1 / 2 : ℝ) * (t * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htM ht0) (by norm_num)
      have h2 : ((1 / 2 : ℝ) * (t * t)) * ((2 / Real.log 2) * (s - aStar) ^ 2) =
          t ^ 2 * ((s - aStar) ^ 2 / Real.log 2) := by ring
      have h3 : ((1 / 16 : ℝ) * t) ^ 2 = t ^ 2 * ((1 : ℝ) / 16) ^ 2 := by ring
      have h4 : ((1 : ℝ) / 16) ^ 2 ≤ (s - aStar) ^ 2 / Real.log 2 := le_of_lt (lt_trans hnum hdiv)
      calc ((1 / 16 : ℝ) * t) ^ 2
          = t ^ 2 * ((1 : ℝ) / 16) ^ 2 := h3
        _ ≤ t ^ 2 * ((s - aStar) ^ 2 / Real.log 2) := mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
        _ = ((1 / 2 : ℝ) * (t * t)) * ((2 / Real.log 2) * (s - aStar) ^ 2) := h2.symm
        _ ≤ ((1 / 2 : ℝ) * (t * M)) * ((2 / Real.log 2) * (s - aStar) ^ 2) := mul_le_mul_of_nonneg_right h1 hb_nn
    have hsq_sum : ((1 / 8 : ℝ) * t) ^ 2 ≤ ((1 / 2 : ℝ) * (t * M) + (2 / Real.log 2) * (s - aStar) ^ 2) ^ 2 := by
      have hdiff_sq := sq_nonneg ((1 / 2 : ℝ) * (t * M) - (2 / Real.log 2) * (s - aStar) ^ 2)
      have hid : ((1 / 2 : ℝ) * (t * M) + (2 / Real.log 2) * (s - aStar) ^ 2) ^ 2 =
          ((1 / 2 : ℝ) * (t * M) - (2 / Real.log 2) * (s - aStar) ^ 2) ^ 2 +
          4 * (((1 / 2 : ℝ) * (t * M)) * ((2 / Real.log 2) * (s - aStar) ^ 2)) := by ring
      linarith [show ((1 / 8 : ℝ) * t) ^ 2 = 4 * ((1 / 16 : ℝ) * t) ^ 2 by ring]
    by_contra hlt; push_neg at hlt
    have hlt_sq := pow_lt_pow_left₀ hlt (add_nonneg ha_nn hb_nn) (by norm_num : 2 ≠ 0)
    exact absurd hlt_sq (not_lt_of_ge hsq_sum)

/-! ### Theorem 2(b): Even-support corner converse -/

/-- Elementary binomial tail bound: for `0 < p ≤ 1/2`, the number of subsets of `Fin n`
    of size `≤ p * n` is at most `2^(n * h₂(p))`. -/
lemma card_powerset_le_two_pow_binaryEntropy {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    ((Finset.univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) ≤ p * (n : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * binaryEntropy p) := by
  have hp_lt1 : p < 1 := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have hratio : p / (1 - p) ≤ 1 := by rw [div_le_one h1mp_pos]; linarith
  -- Sum `p^|S| * (1-p)^(n - |S|)` over all `S ⊆ Fin n` equals `(p + (1-p))^n = 1`
  have htotal : ∑ S : Finset (Fin n), p ^ S.card * (1 - p) ^ (n - S.card) = 1 := by
    have hfib : ∑ S : Finset (Fin n), p ^ S.card * (1 - p) ^ (n - S.card) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
      have hmem : ∀ S : Finset (Fin n), S.card ∈ Finset.range (n + 1) := fun S =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1)) (fun S _ => hmem S)]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)).card = Nat.choose n k := by
        have : Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) =
            (Finset.univ : Finset (Fin n)).powersetCard k := by ext S; simp [Finset.mem_powersetCard]
        rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcnt, mul_assoc]
    rw [hfib]
    have hbin := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hbin
    trans (∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (Nat.choose n m : ℝ))
    · apply Finset.sum_congr rfl; intro k _; ring
    · exact hbin.symm
  -- For every `S` with `|S| ≤ p * n`, `p^|S| * (1-p)^(n - |S|) ≥ 2^(-n * h_2(p))`
  have hterm_ge : ∀ S : Finset (Fin n), (S.card : ℝ) ≤ p * (n : ℝ) →
      (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy p)) ≤ p ^ S.card * (1 - p) ^ (n - S.card) := by
    intro S hS
    have hcard_le : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hbase : (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy p)) =
        p ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le_of_gt hp0), if_neg (not_le_of_gt h1mp_pos)]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos h1mp_pos, ← Real.exp_add]
      congr 1
      have hln2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
      field_simp; ring
    rw [hbase]
    have hrewrite : p ^ S.card * (1 - p) ^ (n - S.card) =
        (p / (1 - p)) ^ (S.card : ℝ) * (1 - p) ^ (n : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, div_pow]
      have hsub : (1 - p) ^ n = (1 - p) ^ S.card * (1 - p) ^ (n - S.card) := by
        rw [← pow_add, Nat.add_sub_cancel' hcard_le]
      rw [hsub]
      have hne : (1 - p) ^ S.card ≠ 0 := pow_ne_zero _ h1mp_pos.ne'
      field_simp
    have hrewrite2 : p ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) =
        (p / (1 - p)) ^ (p * (n : ℝ)) * (1 - p) ^ (n : ℝ) := by
      rw [Real.div_rpow hp0.le h1mp_pos.le]
      have hadd : (1 - p) ^ (n : ℝ) = (1 - p) ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) := by
        rw [← Real.rpow_add h1mp_pos]; congr 1; ring
      rw [hadd]
      have hne : (1 - p) ^ (p * (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1mp_pos _).ne'
      field_simp
    rw [hrewrite, hrewrite2]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h1mp_pos.le _)
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hp0 h1mp_pos) hratio hS
  -- Sum over the filtered set
  set F := Finset.univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) ≤ p * (n : ℝ))
  have hsum_le : (F.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy p)) ≤ 1 := by
    calc (F.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy p))
        = ∑ _S ∈ F, (2 : ℝ) ^ (-((n : ℝ) * binaryEntropy p)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ F, p ^ S.card * (1 - p) ^ (n - S.card) :=
          Finset.sum_le_sum (fun S hS => hterm_ge S (Finset.mem_filter.mp hS).2)
      _ ≤ ∑ S : Finset (Fin n), p ^ S.card * (1 - p) ^ (n - S.card) :=
          Finset.sum_le_univ_sum_of_nonneg (fun S => mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg h1mp_pos.le _))
      _ = 1 := htotal
  have hpos2 : 0 < (2 : ℝ) ^ ((n : ℝ) * binaryEntropy p) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hsum_le hpos2.le
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Continuity of `binaryEntropy` at `0` from the right: `binaryEntropy t → 0` as `t → 0⁺`. -/
lemma binaryEntropy_tendsto_zero :
    Filter.Tendsto binaryEntropy (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  -- Use `0 ≤ binaryEntropy t ≤ -t * log2 t + (1 - t) * (t / ((1 - t) * ln 2)) = t * (1 - log t) / ln 2`
  -- Actually simpler: `Real.continuous_mul_log` directly gives `t * Real.log t → 0`!
  have h1 : Filter.Tendsto (fun t : ℝ => -t * Real.log t / Real.log 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ => -(t * Real.log t) / Real.log 2) :=
      (Real.continuous_mul_log.neg).div_const _
    have h0 : (-(0 * Real.log 0) / Real.log 2 : ℝ) = 0 := by simp
    have ht := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [h0] at ht
    exact ht.congr (fun t => by ring)
  have h2 : Filter.Tendsto (fun t : ℝ => -(1 - t) * Real.log (1 - t) / Real.log 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ => -((1 - t) * Real.log (1 - t)) / Real.log 2) :=
      ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg).div_const _
    have h0 : (-((1 - 0) * Real.log (1 - 0)) / Real.log 2 : ℝ) = 0 := by simp
    have ht := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [h0] at ht
    exact ht.congr (fun t => by ring)
  have hsum : Filter.Tendsto (fun t : ℝ => -t * Real.log t / Real.log 2 + -(1 - t) * Real.log (1 - t) / Real.log 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  unfold binaryEntropy negPLogP log2
  rw [if_neg (not_le_of_gt ht.1), if_neg (not_le_of_gt (by linarith [ht.2] : 0 < 1 - t))]
  ring

set_option maxHeartbeats 800000 in
/-- Theorem 2(b): Unconditional even-support corner converse (7).
    For any `β₀` satisfying `HasBinaryCornerBound β₀` and any sequence of ternary UD pairs
    `(A_n, B_n)` with `A_n ⊆ {0, 2}^n` and `|A_n| ≥ 2^{(1 - ε_n)n}` (`ε_n → 0`, `ε_n ≥ 0`),
    for every `δ > 0` eventually `log₂(|A_n|·|B_n|) / n ≤ log₂(2^{1 + β₀} + 2) + δ`. -/
theorem even_support_corner_converse {β₀ : ℝ} (hCorner : HasBinaryCornerBound β₀)
    (A B : (n : ℕ) → Finset (Fin n → Fin 3))
    (ε : ℕ → ℝ)
    (hUD : ∀ n ≥ 1, IsUD 3 n (A n) (B n))
    (hEven : ∀ n ≥ 1, ∀ a ∈ A n, ∀ i : Fin n, (a i).val = 0 ∨ (a i).val = 2)
    (hε_nn : ∀ n ≥ 1, 0 ≤ ε n)
    (hA_size : ∀ n ≥ 1, (2 : ℝ) ^ ((1 - ε n) * (n : ℝ)) ≤ ((A n).card : ℝ))
    (hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      log2 (((A n).card * (B n).card : ℕ) : ℝ) / (n : ℝ) ≤ log2 ((2 : ℝ) ^ (1 + β₀) + 2) + δ := by
  classical
  rcases hCorner with ⟨hβ0, hβ1, hBin⟩
  intro δ hδ
  -- Choose `τ > 0` small enough that `log2 (2^(1 + β₀ + τ) + 2) ≤ log2 (2^(1 + β₀) + 2) + δ / 2`
  have hcont : Continuous (fun t : ℝ => log2 ((2 : ℝ) ^ (1 + β₀ + t) + 2)) := by
    unfold log2
    have hpow : Continuous (fun t : ℝ => (2 : ℝ) ^ (1 + β₀ + t)) :=
      continuous_const.rpow (continuous_const.add continuous_id) (fun _ => Or.inl (by norm_num))
    exact ((hpow.add continuous_const).log
      (fun t => ne_of_gt (add_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)))).div_const _
  have htend : Filter.Tendsto (fun t : ℝ => log2 ((2 : ℝ) ^ (1 + β₀ + t) + 2))
      (nhds 0) (nhds (log2 ((2 : ℝ) ^ (1 + β₀) + 2))) := by
    have h0 := (hcont.continuousAt (x := 0)).tendsto
    simpa [add_zero] using h0
  obtain ⟨τ, hτ_pos, hτ_bound⟩ : ∃ τ : ℝ, 0 < τ ∧
      log2 ((2 : ℝ) ^ (1 + β₀ + τ) + 2) ≤ log2 ((2 : ℝ) ^ (1 + β₀) + 2) + δ / 2 := by
    have hmem := htend.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < δ / 2))
    rw [Metric.eventually_nhds_iff] at hmem
    rcases hmem with ⟨r, hr_pos, hr⟩
    refine ⟨r / 2, by linarith, ?_⟩
    have hball := hr (y := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq] at hball
    linarith [(abs_lt.mp hball).2]
  -- Obtain `(ε₀, m₀)` from `hBin τ hτ_pos`
  obtain ⟨ε₀, hε₀_pos, m₀, hm₀_pos, hBin_bound⟩ := hBin τ hτ_pos
  -- Define `η n = max (Real.sqrt (ε n)) (1 / Real.sqrt n)` and show `η n → 0` and `η n + h₂(η n) → 0`
  let η : ℕ → ℝ := fun n => max (Real.sqrt (ε n)) (1 / Real.sqrt (n : ℝ))
  have hsqrt_tendsto : Filter.Tendsto (fun n : ℕ => Real.sqrt (ε n)) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hε_tendsto
    rw [Real.sqrt_zero] at h; exact h
  have hη_tendsto : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr (fun b => ⟨Nat.ceil (b ^ 2), fun n hn => by
          have hb : b ≤ Real.sqrt (n : ℝ) := by
            rcases le_or_gt b 0 with hb0 | hb0
            · exact hb0.trans (Real.sqrt_nonneg _)
            · rw [Real.le_sqrt hb0.le (Nat.cast_nonneg n)]
              exact (Nat.le_ceil (b ^ 2)).trans (by exact_mod_cast hn)
          exact hb⟩)
      exact tendsto_const_nhds.div_atTop hsq
    simpa [η] using hsqrt_tendsto.max h2
  -- `2^(1 + β₀ + τ) + 2 > 2`, so `log2 (2^(1 + β₀ + τ) + 2) > 1`
  have hlog_gt1 : 1 < log2 ((2 : ℝ) ^ (1 + β₀ + τ) + 2) := by
    unfold log2
    rw [lt_div_iff₀ ln2_pos, one_mul]
    exact Real.log_lt_log (by norm_num) (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 + β₀ + τ)])
  -- Pick `N₀` large enough so all asymptotic conditions hold
  have hev_η_half : ∀ᶠ n in Filter.atTop, η n ≤ 1 / 2 :=
    hη_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_sqrt_ε : ∀ᶠ n in Filter.atTop, Real.sqrt (ε n) ≤ ε₀ :=
    hsqrt_tendsto.eventually (Iic_mem_nhds hε₀_pos)
  have hev_ent : ∀ᶠ n in Filter.atTop, 1 + η n + binaryEntropy (η n) ≤ log2 ((2 : ℝ) ^ (1 + β₀ + τ) + 2) := by
    have hη_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < η n := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      exact lt_of_lt_of_le (one_div_pos.mpr hnpos) (le_max_right _ _)
    have hη_nhds : Filter.Tendsto η Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_tendsto hη_pos
    have hsum_t : Filter.Tendsto (fun n => 1 + η n + binaryEntropy (η n)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add hη_tendsto).add (binaryEntropy_tendsto_zero.comp hη_nhds)
    exact hsum_t.eventually (Iic_mem_nhds hlog_gt1)
  have hev_inv : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / (n : ℝ) ≤ δ / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 / δ) + 1)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hnpos]
    have h1 : 2 / δ < (n : ℝ) := by
      have : (Nat.ceil (2 / δ) : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith [Nat.le_ceil (2 / δ)]
    have h2 := mul_lt_mul_of_pos_right h1 hδ
    rw [div_mul_cancel₀ _ hδ.ne'] at h2
    linarith
  have hev_m0 : ∀ᶠ n : ℕ in Filter.atTop, m₀ ^ 2 ≤ n := Filter.eventually_ge_atTop (m₀ ^ 2)
  have hev_1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hall := hev_η_half.and (hev_sqrt_ε.and (hev_ent.and (hev_inv.and (hev_m0.and hev_1))))
  rw [Filter.eventually_atTop] at hall
  rcases hall with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  rcases hN₀ n hn with ⟨hη_half, hsqrt_ε, hent, hinv, hm0_sq, hn1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hη_pos : 0 < η n := lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr hn_pos)) (le_max_right _ _)
  -- Partition `B n` by 1-support `supp1 b = {i : (b i).val = 1}`
  let supp1 (b : Fin n → Fin 3) : Finset (Fin n) := Finset.univ.filter (fun i => (b i).val = 1)
  let B_S (S : Finset (Fin n)) : Finset (Fin n → Fin 3) := (B n).filter (fun b => supp1 b = S)
  have hB_part : ((B n).card : ℝ) = ∑ S : Finset (Fin n), ((B_S S).card : ℝ) := by
    have : (B n).card = ∑ S : Finset (Fin n), (B_S S).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext b; simp [B_S]
      · intro S₁ _ S₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro b h1 h2
        simp only [B_S, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    exact_mod_cast this
  -- Bound 1: For `|S| ≤ (1 - η n) * n`, `|B_S S| ≤ 2^((β₀ + τ) * (n - |S|))`
  have hsmall_S : ∀ S : Finset (Fin n), (S.card : ℝ) ≤ (1 - η n) * (n : ℝ) →
      ((B_S S).card : ℝ) ≤ (2 : ℝ) ^ ((β₀ + τ) * ((n - S.card : ℕ) : ℝ)) := by
    intro S hS_card
    by_cases hBempty : (B_S S).Nonempty
    · set m := n - S.card
      have hS_le_n : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hm_real : (m : ℝ) = (n : ℝ) - (S.card : ℝ) := Nat.cast_sub hS_le_n
      have hm_ge_ηn : η n * (n : ℝ) ≤ (m : ℝ) := by linarith
      have hm_ge_sqrt : Real.sqrt (n : ℝ) ≤ (m : ℝ) := by
        have h1 : (1 / Real.sqrt (n : ℝ)) * (n : ℝ) ≤ η n * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hn_pos.le
        have h2 : (1 / Real.sqrt (n : ℝ)) * (n : ℝ) = Real.sqrt (n : ℝ) := by
          have hsq := Real.mul_self_sqrt hn_pos.le
          have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp; linarith
        linarith
      have hm_ge_m0 : m₀ ≤ m := by
        have : (m₀ : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
          exact_mod_cast hm0_sq
        exact_mod_cast (this.trans hm_ge_sqrt)
      -- Averaging over `a_S : {i // i ∈ S} → Bool` finds a fiber `A_fib` of size `≥ |A n| / 2^|S|`
      let projS (a : Fin n → Fin 3) : {i : Fin n // i ∈ S} → Bool := fun i => (a i.1).val == 2
      have havg : ∃ f : {i : Fin n // i ∈ S} → Bool,
          ((A n).card : ℝ) / (2 : ℝ) ^ S.card ≤ (((A n).filter (fun a => projS a = f)).card : ℝ) := by
        by_contra hnone; push_neg at hnone
        have hsum_fib : ((A n).card : ℝ) =
            ∑ f : {i : Fin n // i ∈ S} → Bool, (((A n).filter (fun a => projS a = f)).card : ℝ) := by
          have : (A n).card = ∑ f : {i : Fin n // i ∈ S} → Bool, ((A n).filter (fun a => projS a = f)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext a; simp
            · intro f₁ _ f₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro a h1 h2
              simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
          exact_mod_cast this
        have hlt : ∑ f : {i : Fin n // i ∈ S} → Bool, (((A n).filter (fun a => projS a = f)).card : ℝ) <
            ∑ _f : {i : Fin n // i ∈ S} → Bool, ((A n).card : ℝ) / (2 : ℝ) ^ S.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hnone f)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)] at hlt
        linarith
      obtain ⟨f, hf_card⟩ := havg
      set A_fib := (A n).filter (fun a => projS a = f)
      -- Project `A_fib` and `B_S S` onto `S^c` (of size `m`) dividing by 2
      let eSc : Fin m ≃ {i : Fin n // i ∉ S} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])).symm
      let toBin (w : Fin n → Fin 3) : Fin m → Fin 2 := fun k => ⟨(w (eSc k).1).val / 2, by
        have := (w (eSc k).1).isLt; omega⟩
      have htoBin_A_inj : Set.InjOn toBin (A_fib : Set _) := by
        intro a₁ ha₁ a₂ ha₂ heq
        simp only [A_fib, Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
        funext i; ext
        have he1 := hEven n hn1 a₁ ha₁.1 i
        have he2 := hEven n hn1 a₂ ha₂.1 i
        by_cases hi : i ∈ S
        · have hfi := congr_fun (ha₁.2.trans ha₂.2.symm) ⟨i, hi⟩
          simp only [projS, beq_iff_eq] at hfi
          rcases he1 with h0 | h2 <;> rcases he2 with h0' | h2' <;> simp_all
        · have hki := congrArg Fin.val (congr_fun heq (eSc.symm ⟨i, hi⟩))
          simp only [toBin, Equiv.apply_symm_apply] at hki
          omega
      have htoBin_B_inj : Set.InjOn toBin (B_S S : Set _) := by
        intro b₁ hb₁ b₂ hb₂ heq
        simp only [B_S, Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
        funext i; ext
        have h1i : (b₁ i).val = 1 ↔ i ∈ S := by
          have := Finset.ext_iff.mp hb₁.2 i; simpa [supp1] using this
        have h2i : (b₂ i).val = 1 ↔ i ∈ S := by
          have := Finset.ext_iff.mp hb₂.2 i; simpa [supp1] using this
        have hb1lt := (b₁ i).isLt; have hb2lt := (b₂ i).isLt
        by_cases hi : i ∈ S
        · rw [h1i.mpr hi, h2i.mpr hi]
        · have hki := congrArg Fin.val (congr_fun heq (eSc.symm ⟨i, hi⟩))
          simp only [toBin, Equiv.apply_symm_apply] at hki
          have hne1 : (b₁ i).val ≠ 1 := fun h => hi (h1i.mp h)
          have hne2 : (b₂ i).val ≠ 1 := fun h => hi (h2i.mp h)
          omega
      let U := A_fib.image toBin
      let V := (B_S S).image toBin
      have hA_fib_ne : A_fib.Nonempty := by
        have hpos : (0 : ℝ) < (A_fib.card : ℝ) :=
          lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (hUD n hn1).1.card_pos) (by positivity)) hf_card
        exact Finset.card_pos.mp (by exact_mod_cast hpos)
      have hUV_UD : IsUD 2 m U V := by
        refine ⟨hA_fib_ne.image _, hBempty.image _, ?_⟩
        intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hsum
        rcases Finset.mem_image.mp hu₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨a₂, ha₂, rfl⟩
        rcases Finset.mem_image.mp hv₁ with ⟨b₁, hb₁, rfl⟩
        rcases Finset.mem_image.mp hv₂ with ⟨b₂, hb₂, rfl⟩
        simp only [A_fib, B_S, Finset.mem_filter] at ha₁ ha₂ hb₁ hb₂
        have hfull : ∀ i : Fin n, (a₁ i).val + (b₁ i).val = (a₂ i).val + (b₂ i).val := by
          intro i
          have he1 := hEven n hn1 a₁ ha₁.1 i
          have he2 := hEven n hn1 a₂ ha₂.1 i
          have h1i : (b₁ i).val = 1 ↔ i ∈ S := by
            have := Finset.ext_iff.mp hb₁.2 i; simpa [supp1] using this
          have h2i : (b₂ i).val = 1 ↔ i ∈ S := by
            have := Finset.ext_iff.mp hb₂.2 i; simpa [supp1] using this
          by_cases hi : i ∈ S
          · have hfi := congr_fun (ha₁.2.trans ha₂.2.symm) ⟨i, hi⟩
            simp only [projS, beq_iff_eq] at hfi
            have ha_eq : (a₁ i).val = (a₂ i).val := by
              rcases he1 with h0 | h2 <;> rcases he2 with h0' | h2' <;> simp_all
            rw [ha_eq, h1i.mpr hi, h2i.mpr hi]
          · have hki := hsum (eSc.symm ⟨i, hi⟩)
            simp only [toBin, Equiv.apply_symm_apply] at hki
            have hne1 : (b₁ i).val ≠ 1 := fun h => hi (h1i.mp h)
            have hne2 : (b₂ i).val ≠ 1 := fun h => hi (h2i.mp h)
            have hb1lt := (b₁ i).isLt; have hb2lt := (b₂ i).isLt
            omega
        obtain ⟨ha_eq, hb_eq⟩ := (hUD n hn1).2.2 a₁ ha₁.1 a₂ ha₂.1 b₁ hb₁.1 b₂ hb₂.1 hfull
        exact ⟨congrArg toBin ha_eq, congrArg toBin hb_eq⟩
      have hU_card : (U.card : ℝ) = (A_fib.card : ℝ) := by
        exact_mod_cast Finset.card_image_of_injOn htoBin_A_inj
      have hV_card : (V.card : ℝ) = ((B_S S).card : ℝ) := by
        exact_mod_cast Finset.card_image_of_injOn htoBin_B_inj
      -- Check `2^((1 - ε₀) * m) ≤ |U|`
      have hU_ge : (2 : ℝ) ^ ((1 - ε₀) * (m : ℝ)) ≤ (U.card : ℝ) := by
        rw [hU_card]
        have hstep1 : (2 : ℝ) ^ ((m : ℝ) - ε n * (n : ℝ)) ≤ ((A n).card : ℝ) / (2 : ℝ) ^ S.card := by
          calc (2 : ℝ) ^ ((m : ℝ) - ε n * (n : ℝ))
              = (2 : ℝ) ^ ((1 - ε n) * (n : ℝ)) / (2 : ℝ) ^ (S.card : ℝ) := by
                  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; linarith
            _ = (2 : ℝ) ^ ((1 - ε n) * (n : ℝ)) / (2 : ℝ) ^ S.card := by rw [Real.rpow_natCast]
            _ ≤ ((A n).card : ℝ) / (2 : ℝ) ^ S.card :=
                  div_le_div_of_nonneg_right (hA_size n hn1) (by positivity)
        have hexp : (1 - ε₀) * (m : ℝ) ≤ (m : ℝ) - ε n * (n : ℝ) := by
          -- ε n * n ≤ sqrt(ε n) * (η n * n) ≤ ε₀ * m
          have hε_sq : ε n = Real.sqrt (ε n) * Real.sqrt (ε n) := (Real.mul_self_sqrt (hε_nn n hn1)).symm
          have h1 : Real.sqrt (ε n) ≤ η n := le_max_left _ _
          have h2 : ε n * (n : ℝ) ≤ Real.sqrt (ε n) * (η n * (n : ℝ)) := by
            conv_lhs => rw [hε_sq]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hn_pos.le) (Real.sqrt_nonneg _)
          have h3 : Real.sqrt (ε n) * (η n * (n : ℝ)) ≤ ε₀ * (m : ℝ) :=
            mul_le_mul hsqrt_ε hm_ge_ηn (by positivity) hε₀_pos.le
          linarith
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans (hstep1.trans hf_card)
      rw [← hV_card]
      exact hBin_bound m hm_ge_m0 U V hUV_UD hU_ge
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBempty]; simp; positivity
  -- Sum over `|S| ≤ (1 - η n) * n` via binomial theorem: `≤ (2^(β₀ + τ) + 1)^n`
  set S_small := Finset.univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) ≤ (1 - η n) * (n : ℝ))
  set S_large := Finset.univ.filter (fun S : Finset (Fin n) => (1 - η n) * (n : ℝ) < (S.card : ℝ))
  have hsum_small : ∑ S ∈ S_small, ((B_S S).card : ℝ) ≤ ((2 : ℝ) ^ (β₀ + τ) + 1) ^ n := by
    calc ∑ S ∈ S_small, ((B_S S).card : ℝ)
        ≤ ∑ S ∈ S_small, (2 : ℝ) ^ ((β₀ + τ) * ((n - S.card : ℕ) : ℝ)) :=
          Finset.sum_le_sum (fun S hS => hsmall_S S (Finset.mem_filter.mp hS).2)
      _ ≤ ∑ S : Finset (Fin n), (2 : ℝ) ^ ((β₀ + τ) * ((n - S.card : ℕ) : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      _ = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * ((2 : ℝ) ^ (β₀ + τ)) ^ (n - k) := by
          have hmem : ∀ S : Finset (Fin n), S.card ∈ Finset.range (n + 1) := fun S =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1)) (fun S _ => hmem S)]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_congr rfl (fun S hS => by
            rw [(Finset.mem_filter.mp hS).2, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast])]
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcnt : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)).card = Nat.choose n k := by
            have : Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) =
                (Finset.univ : Finset (Fin n)).powersetCard k := by ext S; simp [Finset.mem_powersetCard]
            rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [hcnt]
      _ = ((2 : ℝ) ^ (β₀ + τ) + 1) ^ n := by
          rw [add_comm ((2 : ℝ) ^ (β₀ + τ)) 1, add_pow]
          apply Finset.sum_congr rfl
          intro k _; rw [one_pow, one_mul]; ring
  -- Bound 2: For `|S| > (1 - η n) * n`, `|B_S S| ≤ 2^(n - |S|) ≤ 2^(η n * n)` and `|S_large| ≤ 2^(n * h₂(η n))`
  have hsum_large : ∑ S ∈ S_large, ((B_S S).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (η n + binaryEntropy (η n))) := by
    have hB_triv : ∀ S ∈ S_large, ((B_S S).card : ℝ) ≤ (2 : ℝ) ^ (η n * (n : ℝ)) := by
      intro S hS
      have hS_gt : (1 - η n) * (n : ℝ) < (S.card : ℝ) := (Finset.mem_filter.mp hS).2
      have hS_le_n : S.card ≤ n := by simpa using Finset.card_le_univ S
      -- `B_S S` injects into `{i // i ∉ S} → Bool` (0 or 2 on `S^c`), so `|B_S S| ≤ 2^(n - |S|)`
      let projSc (b : Fin n → Fin 3) : {i : Fin n // i ∉ S} → Bool := fun i => (b i.1).val == 2
      have hinj : Set.InjOn projSc (B_S S : Set _) := by
        intro b₁ hb₁ b₂ hb₂ heq
        simp only [B_S, Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
        funext i; ext
        have h1i : (b₁ i).val = 1 ↔ i ∈ S := by
          have := Finset.ext_iff.mp hb₁.2 i; simpa [supp1] using this
        have h2i : (b₂ i).val = 1 ↔ i ∈ S := by
          have := Finset.ext_iff.mp hb₂.2 i; simpa [supp1] using this
        by_cases hi : i ∈ S
        · rw [h1i.mpr hi, h2i.mpr hi]
        · have hfi := congr_fun heq ⟨i, hi⟩
          have hb12 : (b₁ i).val = 2 ↔ (b₂ i).val = 2 := by
            simpa [projSc] using congrArg (· = true) hfi
          have hne1 : (b₁ i).val ≠ 1 := fun h => hi (h1i.mp h)
          have hne2 : (b₂ i).val ≠ 1 := fun h => hi (h2i.mp h)
          have hb1lt := (b₁ i).isLt; have hb2lt := (b₂ i).isLt
          omega
      have hcard_le : (B_S S).card ≤ 2 ^ (n - S.card) := by
        calc (B_S S).card = ((B_S S).image projSc).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card ({i : Fin n // i ∉ S} → Bool) := Finset.card_le_univ _
          _ = 2 ^ (n - S.card) := by
              rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
                Fintype.card_fin, Fintype.card_coe]
      calc ((B_S S).card : ℝ) ≤ ((2 ^ (n - S.card) : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ = (2 : ℝ) ^ ((n - S.card : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ (η n * (n : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [Nat.cast_sub hS_le_n]; linarith
    have hcard_large : (S_large.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy (η n)) := by
      -- Map `S ↦ Sᶜ` into `{T : |T| ≤ η n * n}`
      have hle_compl : S_large.card ≤
          (Finset.univ.filter (fun T : Finset (Fin n) => (T.card : ℝ) ≤ η n * (n : ℝ))).card := by
        apply Finset.card_le_card_of_injOn (fun S => Sᶜ)
        · intro S hS
          simp only [S_large, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          have hS_le_n : S.card ≤ n := by simpa using Finset.card_le_univ S
          rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hS_le_n]
          linarith
        · intro S₁ _ S₂ _ h; exact compl_injective h
      exact (Nat.cast_le.mpr hle_compl).trans (card_powerset_le_two_pow_binaryEntropy hη_pos hη_half)
    calc ∑ S ∈ S_large, ((B_S S).card : ℝ)
        ≤ ∑ _S ∈ S_large, (2 : ℝ) ^ (η n * (n : ℝ)) := Finset.sum_le_sum hB_triv
      _ = (S_large.card : ℝ) * (2 : ℝ) ^ (η n * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy (η n)) * (2 : ℝ) ^ (η n * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_large (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) * (η n + binaryEntropy (η n))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  -- Combine `|A n| ≤ 2^n` with `|B n| = sum_small + sum_large`
  have hA_le : ((A n).card : ℝ) ≤ (2 : ℝ) ^ n := by
    let toBool (a : Fin n → Fin 3) : Fin n → Bool := fun i => (a i).val == 2
    have hinj : Set.InjOn toBool (A n : Set _) := by
      intro a₁ ha₁ a₂ ha₂ heq
      funext i; ext
      have h1 := hEven n hn1 a₁ ha₁ i; have h2 := hEven n hn1 a₂ ha₂ i
      have hi := congr_fun heq i; simp only [toBool, beq_iff_eq] at hi
      rcases h1 with h0 | h2' <;> rcases h2 with h0' | h2'' <;> simp_all
    have hcard : (A n).card ≤ 2 ^ n := by
      calc (A n).card = ((A n).image toBool).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    exact_mod_cast hcard
  have hB_split : ((B n).card : ℝ) = ∑ S ∈ S_small, ((B_S S).card : ℝ) + ∑ S ∈ S_large, ((B_S S).card : ℝ) := by
    rw [hB_part, ← Finset.sum_union]
    · congr 1; ext S; simp only [S_small, S_large, Finset.mem_univ, Finset.mem_union,
        Finset.mem_filter, true_and]; exact ⟨fun _ => le_or_gt _ _, fun _ => trivial⟩
    · rw [Finset.disjoint_left]; intro S h1 h2; simp only [S_small, S_large, Finset.mem_filter] at h1 h2; linarith
  have hprod_le : (((A n).card * (B n).card : ℕ) : ℝ) ≤
      2 * ((2 : ℝ) ^ (1 + β₀ + τ) + 2) ^ n := by
    have h1 : (2 : ℝ) ^ n * ((2 : ℝ) ^ (β₀ + τ) + 1) ^ n = ((2 : ℝ) ^ (1 + β₀ + τ) + 2) ^ n := by
      rw [← mul_pow]
      congr 1
      have : (2 : ℝ) ^ (1 + β₀ + τ) = 2 * (2 : ℝ) ^ (β₀ + τ) := by
        rw [show (1 + β₀ + τ : ℝ) = 1 + (β₀ + τ) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      linarith
    have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) * (η n + binaryEntropy (η n))) ≤
        ((2 : ℝ) ^ (1 + β₀ + τ) + 2) ^ n := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : (n : ℝ) + (n : ℝ) * (η n + binaryEntropy (η n)) =
          (n : ℝ) * (1 + η n + binaryEntropy (η n)) := by ring
      rw [hexp]
      calc (2 : ℝ) ^ ((n : ℝ) * (1 + η n + binaryEntropy (η n)))
          ≤ (2 : ℝ) ^ ((n : ℝ) * log2 ((2 : ℝ) ^ (1 + β₀ + τ) + 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hent hn_pos.le)
        _ = ((2 : ℝ) ^ (1 + β₀ + τ) + 2) ^ n := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            unfold log2
            have hpos : 0 < (2 : ℝ) ^ (1 + β₀ + τ) + 2 := by positivity
            have hln2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
            rw [show Real.log 2 * ((n : ℝ) * (Real.log ((2 : ℝ) ^ (1 + β₀ + τ) + 2) / Real.log 2)) =
                (n : ℝ) * Real.log ((2 : ℝ) ^ (1 + β₀ + τ) + 2) by field_simp]
            rw [← Real.log_pow, Real.exp_log (pow_pos hpos n)]
    rw [Nat.cast_mul]
    calc ((A n).card : ℝ) * ((B n).card : ℝ)
        ≤ (2 : ℝ) ^ n * (((2 : ℝ) ^ (β₀ + τ) + 1) ^ n + (2 : ℝ) ^ ((n : ℝ) * (η n + binaryEntropy (η n)))) := by
          apply mul_le_mul hA_le (by linarith [hB_split, hsum_small, hsum_large]) (Nat.cast_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ (1 + β₀ + τ) + 2) ^ n + (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) * (η n + binaryEntropy (η n))) := by
          rw [mul_add, h1]
      _ ≤ 2 * ((2 : ℝ) ^ (1 + β₀ + τ) + 2) ^ n := by linarith
  -- Take `log2` and divide by `n`
  have hpos_AB : (0 : ℝ) < (((A n).card * (B n).card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (hUD n hn1).1.card_pos (hUD n hn1).2.1.card_pos)
  have hlog_le : log2 (((A n).card * (B n).card : ℕ) : ℝ) ≤
      1 + (n : ℝ) * log2 ((2 : ℝ) ^ (1 + β₀ + τ) + 2) := by
    unfold log2
    have h1 : Real.log (((A n).card * (B n).card : ℕ) : ℝ) ≤
        Real.log (2 * ((2 : ℝ) ^ (1 + β₀ + τ) + 2) ^ n) := Real.log_le_log hpos_AB hprod_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    rw [div_le_iff₀ ln2_pos]
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
    have h2 : (1 + (n : ℝ) * (Real.log ((2 : ℝ) ^ (1 + β₀ + τ) + 2) / Real.log 2)) * Real.log 2 =
        Real.log 2 + (n : ℝ) * Real.log ((2 : ℝ) ^ (1 + β₀ + τ) + 2) := by field_simp
    linarith
  rw [div_le_iff₀ hn_pos]
  calc log2 (((A n).card * (B n).card : ℕ) : ℝ)
      ≤ 1 + (n : ℝ) * log2 ((2 : ℝ) ^ (1 + β₀ + τ) + 2) := hlog_le
    _ ≤ (δ / 2) * (n : ℝ) + (n : ℝ) * (log2 ((2 : ℝ) ^ (1 + β₀) + 2) + δ / 2) := by
        have h1 : (1 : ℝ) ≤ (δ / 2) * (n : ℝ) := by rwa [div_le_iff₀ hn_pos] at hinv
        nlinarith [hτ_bound]
    _ = (log2 ((2 : ℝ) ^ (1 + β₀) + 2) + δ) * (n : ℝ) := by ring

/-- Corollary of Theorem 2(b) instantiated with Austrin–Kaski–Koivisto–Nederlof (2018),
    `β₀ = 0.4228`: eventually `log₂(|A_n|·|B_n|) / n < 2.226834 < C_Sh^{(3)}`. -/
theorem even_support_corner_akkn
    (hAustrin : HasBinaryCornerBound ((4228 : ℝ) / 10000))
    (A B : (n : ℕ) → Finset (Fin n → Fin 3))
    (ε : ℕ → ℝ)
    (hUD : ∀ n ≥ 1, IsUD 3 n (A n) (B n))
    (hEven : ∀ n ≥ 1, ∀ a ∈ A n, ∀ i : Fin n, (a i).val = 0 ∨ (a i).val = 2)
    (hε_nn : ∀ n ≥ 1, 0 ≤ ε n)
    (hA_size : ∀ n ≥ 1, (2 : ℝ) ^ ((1 - ε n) * (n : ℝ)) ≤ ((A n).card : ℝ))
    (hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      log2 (((A n).card * (B n).card : ℕ) : ℝ) / (n : ℝ) < (2226834 : ℝ) / 1000000 := by
  have hlt := corner_akkn_lt
  have hgap : 0 < ((2226834 : ℝ) / 1000000 - log2 ((2 : ℝ) ^ ((14228 : ℝ) / 10000) + 2)) / 2 := by
    linarith
  obtain ⟨N₀, hN₀⟩ := even_support_corner_converse hAustrin A B ε hUD hEven hε_nn hA_size hε_tendsto _ hgap
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  have h14228 : (1 : ℝ) + (4228 : ℝ) / 10000 = (14228 : ℝ) / 10000 := by norm_num
  rw [h14228] at h1
  linarith

end InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac
