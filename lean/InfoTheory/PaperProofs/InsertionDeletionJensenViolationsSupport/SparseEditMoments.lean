import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SparseEditSupport
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.WindowTransfer
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.BlockPartition

/-!
# Moment, Entropy, and Local-Degeneracy Bounds for the Sparse-Edit Converse

Provides the analytical ingredients shared by Theorem 2 (Appendix A) and Theorem 3 (Appendix B):
* `ternary_entropy_le_negPLogP_add`: for any `Q : ProbDist (Option Edit)` with `Q(some K) = 0`
  and `p := 1 - Q(none)`, `H(Q) ≤ negPLogP p + 3 * p`.
* `sum_negPLogP_le_mul_avg`: concavity of `negPLogP`:
  `∑ i : Fin N, negPLogP (p i) ≤ N * negPLogP ((∑ i, p i) / N)`.
* `negPLogP_mono_on_quarter`: `negPLogP` is monotone increasing on `[0, 1/4]`.
* `shannonEntropy_pi_le_sum`: coordinate subadditivity `H(Z^N) ≤ ∑ j, H(Z_j)`.
* `condEntropy_le_add_sideInfo`: `H(E | X, Y) ≤ H(Z₁) + H(Z₂) + H(E | X, Y, f(Z₁, Z₂))`.
* `K0_const` and `log2_E_localCompat_rpow_le`: Gibbs moment bound
  `(1 / β) * log₂(E_{Q}[M_loc^β]) ≤ c_const + K0_const * β` for `β ∈ (0, 1/2]`,
  plus `E_localCompat_log2_le_c_const`: `E_Q[log₂ M_loc] ≤ c_const`.
* `badEvent_uniform_prob_le`: `Pr_{U_{2W+1} × U_2}(badRun1 ∨ badPeriod2) ≤ 3 * (1/2)^W`.
-/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ### Entropy inequalities: ternary entropy, concavity of `negPLogP`, subadditivity -/

lemma negPLogP_one_sub_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    negPLogP (1 - p) ≤ 2 * p := by
  unfold negPLogP
  split_ifs with h
  · linarith
  · have hpos : 0 < 1 - p := lt_of_not_ge h
    have hlog_inv : Real.log (1 / (1 - p)) ≤ 1 / (1 - p) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hneg_log : -Real.log (1 - p) = Real.log (1 / (1 - p)) := by
      rw [one_div, Real.log_inv]
    have hmul : -((1 - p) * Real.log (1 - p)) ≤ p := by
      have h1 : -((1 - p) * Real.log (1 - p)) = (1 - p) * Real.log (1 / (1 - p)) := by
        rw [← hneg_log]; ring
      rw [h1]
      have h2 : (1 - p) * (1 / (1 - p) - 1) = p := by
        have hne : 1 - p ≠ 0 := ne_of_gt hpos
        field_simp; ring
      calc (1 - p) * Real.log (1 / (1 - p))
          ≤ (1 - p) * (1 / (1 - p) - 1) := mul_le_mul_of_nonneg_left hlog_inv (le_of_lt hpos)
        _ = p := h2
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [log2]
    have hneg : -((1 - p) * (Real.log (1 - p) / Real.log 2)) =
        -((1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
    rw [neg_mul]
    rw [hneg, div_le_iff₀ hlog2_pos]
    nlinarith

lemma negPLogP_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP a + negPLogP b ≤ negPLogP (a + b) + (a + b) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, negPLogP]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    let P : ProbDist Bool :=
      { pmf := fun c => if c then a / (a + b) else b / (a + b)
        nonneg := fun c => by split_ifs <;> positivity
        sum_one := by
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          rw [← add_div, div_self (ne_of_gt hab_pos)] }
    have hH : shannonEntropy P ≤ 1 := by
      have h := klDivergence_nonneg P ProbDist.uniform (absCont_uniform P)
      rw [klDivergence_uniform] at h
      simp only [Fintype.card_bool, Nat.cast_ofNat] at h
      have hlog2 : log2 2 = 1 := by
        rw [log2, div_self (ne_of_gt (Real.log_pos one_lt_two))]
      rw [hlog2] at h
      linarith
    have hscale : ∀ x : ℝ, 0 ≤ x →
        negPLogP x = (a + b) * negPLogP (x / (a + b)) + x * (-log2 (a + b)) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0, negPLogP]
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hdivpos : 0 < x / (a + b) := div_pos hxpos hab_pos
        simp only [negPLogP, not_le.mpr hxpos, not_le.mpr hdivpos, ↓reduceIte, log2]
        rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hab_pos)]
        have hne : a + b ≠ 0 := ne_of_gt hab_pos
        field_simp; ring
    have hPa : negPLogP a + negPLogP b = (a + b) * shannonEntropy P + negPLogP (a + b) := by
      rw [hscale a ha, hscale b hb]
      unfold shannonEntropy
      simp only [Fintype.sum_bool, P, ↓reduceIte, Bool.false_eq_true, negPLogP,
        not_le.mpr hab_pos]
      ring
    rw [hPa]
    nlinarith

/-- For any `Q : ProbDist (Option Edit)` with `Q.pmf (some Edit.K) = 0` and `p := 1 - Q.pmf none`,
`shannonEntropy Q ≤ negPLogP p + 3 * p`. -/
lemma ternary_entropy_le_negPLogP_add (Q : ProbDist (Option Edit))
    (hK : Q.pmf (some Edit.K) = 0) :
    shannonEntropy Q ≤ negPLogP (1 - Q.pmf none) + 3 * (1 - Q.pmf none) := by
  have huniv : (Finset.univ : Finset (Option Edit)) = {none, some Edit.D, some Edit.K, some Edit.I} := by
    decide
  have hsum : Q.pmf none + Q.pmf (some Edit.D) + Q.pmf (some Edit.I) = 1 := by
    have h1 := Q.sum_one
    rw [huniv] at h1
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      Option.some.injEq, Edit.noConfusion, or_self, not_false_eq_true, Finset.sum_singleton, hK] at h1
    linarith
  have hS : shannonEntropy Q = negPLogP (Q.pmf none) + negPLogP (Q.pmf (some Edit.D)) +
      negPLogP (Q.pmf (some Edit.I)) := by
    unfold shannonEntropy
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      Option.some.injEq, Edit.noConfusion, or_self, not_false_eq_true, Finset.sum_singleton, hK]
    simp only [negPLogP, le_refl, ↓reduceIte, add_zero]
    ring
  set p := 1 - Q.pmf none
  have hp0 : 0 ≤ p := by
    have : Q.pmf (some Edit.D) + Q.pmf (some Edit.I) = p := by linarith
    linarith [Q.nonneg (some Edit.D), Q.nonneg (some Edit.I)]
  have hp1 : p ≤ 1 := by linarith [Q.nonneg none]
  have hnone : Q.pmf none = 1 - p := by ring
  have hDI : Q.pmf (some Edit.D) + Q.pmf (some Edit.I) = p := by linarith
  have h1 := negPLogP_one_sub_le p hp0 hp1
  have h2 := negPLogP_add_le (Q.pmf (some Edit.D)) (Q.pmf (some Edit.I))
    (Q.nonneg (some Edit.D)) (Q.nonneg (some Edit.I))
  rw [hS, hnone]
  rw [hDI] at h2
  linarith

/-- Concavity of `negPLogP`: for `p : Fin N → ℝ` with `0 ≤ p i`,
`∑ i, negPLogP (p i) ≤ N * negPLogP ((∑ i, p i) / N)`. -/
lemma sum_negPLogP_le_mul_avg {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∑ i : Fin N, negPLogP (p i) ≤ (N : ℝ) * negPLogP ((∑ i : Fin N, p i) / (N : ℝ)) := by
  set S := ∑ i : Fin N, p i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hp i
  by_cases hS : S = 0
  · have hpi : ∀ i, p i = 0 := fun i =>
      le_antisymm (by
        have h1 := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
        linarith) (hp i)
    simp [hpi, hS, negPLogP]
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let P : ProbDist (Fin N) :=
      { pmf := fun i => p i / S
        nonneg := fun i => div_nonneg (hp i) (le_of_lt hSpos)
        sum_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hSpos) }
    have hkl : 0 ≤ klDivergence P ProbDist.uniform :=
      klDivergence_nonneg P ProbDist.uniform (absCont_uniform P)
    rw [klDivergence_uniform] at hkl
    simp only [Fintype.card_fin] at hkl
    have hpt : ∀ i : Fin N, negPLogP (p i) = S * negPLogP (p i / S) - p i * log2 S := by
      intro i
      by_cases hi : p i = 0
      · simp [hi, negPLogP]
      · have hipos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hi)
        have hdivpos : 0 < p i / S := div_pos hipos hSpos
        simp only [negPLogP, not_le.mpr hipos, not_le.mpr hdivpos, ↓reduceIte, log2]
        rw [Real.log_div (ne_of_gt hipos) (ne_of_gt hSpos)]
        have hSne : S ≠ 0 := ne_of_gt hSpos
        field_simp; ring
    have hscale : ∑ i : Fin N, negPLogP (p i) = S * shannonEntropy P - S * log2 S := by
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    have hrhs : (N : ℝ) * negPLogP (S / (N : ℝ)) = S * log2 (N : ℝ) - S * log2 S := by
      have hdivpos : 0 < S / (N : ℝ) := div_pos hSpos hNpos
      simp only [negPLogP, not_le.mpr hdivpos, ↓reduceIte, log2]
      rw [Real.log_div (ne_of_gt hSpos) (ne_of_gt hNpos)]
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp; ring
    rw [hscale, hrhs]
    have hH : shannonEntropy P ≤ log2 (N : ℝ) := by linarith
    nlinarith

/-- `negPLogP` is monotone increasing on `[0, 1/4]`. -/
lemma negPLogP_mono_on_quarter {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 4) :
    negPLogP x ≤ negPLogP y := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [negPLogP, le_refl, ↓reduceIte]
    by_cases hy0 : y ≤ 0
    · simp [hy0]
    · simp only [hy0, ↓reduceIte, log2]
      have hypos : 0 < y := lt_of_not_ge hy0
      have hlog : Real.log y ≤ 0 := Real.log_nonpos (le_of_lt hypos) (by linarith)
      have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have : y * (Real.log y / Real.log 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hypos) (div_nonpos_of_nonpos_of_nonneg hlog (le_of_lt h2))
      linarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    simp only [negPLogP, not_le.mpr hxpos, not_le.mpr hypos, ↓reduceIte, log2]
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdiv' : -(x * (Real.log x / Real.log 2)) ≤ -(y * (Real.log y / Real.log 2)) ↔
        y * Real.log y ≤ x * Real.log x := by
      have h1 : -(x * (Real.log x / Real.log 2)) = -(x * Real.log x) / Real.log 2 := by ring
      have h2' : -(y * (Real.log y / Real.log 2)) = -(y * Real.log y) / Real.log 2 := by ring
      rw [h1, h2', div_le_div_iff_of_pos_right h2]
      constructor <;> intro h <;> linarith
    rw [← neg_mul, ← neg_mul] at hdiv'
    rw [hdiv']
    have hlog_yx : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
    have hxlog : x * Real.log (y / x) ≤ y - x := by
      calc x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hlog_yx (le_of_lt hxpos)
        _ = y - x := by field_simp
    have hlogy : Real.log y ≤ -1 := by
      have h1 : Real.log y ≤ Real.log (1 / 4) := Real.log_le_log hypos hy
      have h2' : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
        push_cast; ring
      have h3 := half_le_log_two
      linarith
    have hsplit : y * Real.log y - x * Real.log x = (y - x) * Real.log y + x * Real.log (y / x) := by
      rw [Real.log_div (ne_of_gt hypos) (ne_of_gt hxpos)]; ring
    have hterm1 : (y - x) * Real.log y ≤ (y - x) * (-1) :=
      mul_le_mul_of_nonneg_left hlogy (by linarith)
    linarith

private lemma probDist_map_comp'' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (R : ProbDist α) (f : α → β) (g : β → γ) : (R.map f).map g = R.map (g ∘ f) := by
  refine probDist_ext fun c => ?_
  unfold ProbDist.map; dsimp only
  have : ∀ b, (if g b = c then ∑ a, if f a = b then R.pmf a else 0 else 0) =
      ∑ a, if g b = c ∧ f a = b then R.pmf a else 0 := by
    intro b; split_ifs with hb
    · refine Finset.sum_congr rfl fun a _ => ?_; simp [hb]
    · symm; refine Finset.sum_eq_zero fun a _ => ?_; simp [hb]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- Coordinate subadditivity for `ProbDist (Fin N → α)`:
`H(Z^N) ≤ ∑ j : Fin N, H(Z_j)`. -/
lemma shannonEntropy_pi_le_sum {α : Type*} [Fintype α] :
    ∀ (N : ℕ) (P : ProbDist (Fin N → α)),
      shannonEntropy P ≤ ∑ j : Fin N, shannonEntropy (P.map (fun z => z j))
  | 0, P => by
    have h0 : shannonEntropy P ≤ 0 := by
      have h := klDivergence_nonneg P ProbDist.uniform (absCont_uniform P)
      rw [klDivergence_uniform] at h
      simp only [Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, log2, Real.log_one,
        zero_div] at h
      linarith
    simpa using h0
  | N + 1, P => by
    let e : (Fin (N + 1) → α) ≃ α × (Fin N → α) :=
      { toFun := fun z => (z 0, fun i => z i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun z => by funext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun ⟨a, f⟩ => rfl }
    let Q := P.map e
    have hQ : shannonEntropy Q = shannonEntropy P := shannonEntropy_map_equiv P e
    have hsub := shannonEntropy_le_fst_add_snd Q
    have hfst : Q.fst = P.map (fun z => z 0) := by
      have h1 : Q.fst = Q.map Prod.fst := probDist_ext fun a => by
        unfold ProbDist.fst ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]; dsimp only [Q]; rw [probDist_map_comp'']; rfl
    have hsnd : Q.snd = P.map (fun z i => z i.succ) := by
      have h1 : Q.snd = Q.map Prod.snd := probDist_ext fun b => by
        unfold ProbDist.snd ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; refine Finset.sum_eq_zero fun a _ => ?_; simp [hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]; dsimp only [Q]; rw [probDist_map_comp'']; rfl
    have hih := shannonEntropy_pi_le_sum N Q.snd
    have hih_rw : ∑ i : Fin N, shannonEntropy (Q.snd.map (fun z => z i)) =
        ∑ i : Fin N, shannonEntropy (P.map (fun z => z i.succ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsnd, probDist_map_comp'']; rfl
    rw [hih_rw] at hih
    rw [Fin.sum_univ_succ, ← hQ, ← hfst]
    linarith

private lemma shannonEntropy_map_le {δ₁ δ₂ : Type*} [Fintype δ₁] [Fintype δ₂]
    (R : ProbDist δ₁) (g : δ₁ → δ₂) : shannonEntropy (R.map g) ≤ shannonEntropy R := by
  let Q := R.map (fun a => (a, g a))
  have hH : condEntropy Q ≥ 0 := condEntropy_nonneg Q
  have hQ : shannonEntropy Q = shannonEntropy R := by
    unfold Q shannonEntropy ProbDist.map
    dsimp only
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : δ₁, ∑ b : δ₂, negPLogP (∑ x : δ₁, if (x, g x) = (a, b) then R.pmf x else 0) =
        negPLogP (R.pmf a) := by
      intro a
      rw [Finset.sum_eq_single (g a)]
      · congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        have h0 : (∑ x : δ₁, if (x, g x) = (a, b) then R.pmf x else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [if_neg]; intro h
          have h1 := (Prod.mk.inj h).1; subst h1
          exact hb (Prod.mk.inj h).2.symm
        rw [h0]; simp [negPLogP]
      · intro h; exact absurd (Finset.mem_univ _) h
    change _ = ∑ a : δ₁, negPLogP (R.pmf a)
    exact Finset.sum_congr rfl fun a _ => by convert hinner a
  have hsnd : Q.snd = R.map g := probDist_ext fun b => by
    unfold Q ProbDist.snd ProbDist.map; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold condEntropy at hH
  rw [hQ, hsnd] at hH
  linarith

/-- Side-information chain-rule bound:
for any joint law `P` on `Ω` and maps `E, B, Z₁, Z₂, Z` where `Z = f(Z₁, Z₂)`,
`H(E | B) ≤ H(Z₁) + H(Z₂) + H(E | B, Z)`. -/
lemma condEntropy_le_add_sideInfo {Ω α β γ₁ γ₂ γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂] [Fintype γ]
    (P : ProbDist Ω) (E : Ω → α) (B : Ω → β) (Z₁ : Ω → γ₁) (Z₂ : Ω → γ₂)
    (f : γ₁ → γ₂ → γ) :
    condEntropy (P.map (fun ω => (E ω, B ω))) ≤
      shannonEntropy (P.map Z₁) + shannonEntropy (P.map Z₂) +
      condEntropy (P.map (fun ω => (E ω, (B ω, f (Z₁ ω) (Z₂ ω))))) := by
  let Z : Ω → γ := fun ω => f (Z₁ ω) (Z₂ ω)
  have h1 : shannonEntropy (P.map (fun ω => (E ω, B ω))) ≤
      shannonEntropy (P.map (fun ω => (E ω, (B ω, Z ω)))) := by
    have h := shannonEntropy_map_le (P.map (fun ω => (E ω, (B ω, Z ω)))) (fun p => (p.1, p.2.1))
    rw [probDist_map_comp''] at h; exact h
  have h2 : shannonEntropy (P.map (fun ω => (B ω, Z ω))) ≤
      shannonEntropy (P.map B) + shannonEntropy (P.map Z) := by
    have h := shannonEntropy_le_fst_add_snd (P.map (fun ω => (B ω, Z ω)))
    have hf : (P.map (fun ω => (B ω, Z ω))).fst = P.map B := probDist_ext fun b => by
      unfold ProbDist.fst ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (Z ω)]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hs : (P.map (fun ω => (B ω, Z ω))).snd = P.map Z := probDist_ext fun z => by
      unfold ProbDist.snd ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (B ω)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hf, hs] at h; exact h
  have h3 : shannonEntropy (P.map Z) ≤ shannonEntropy (P.map Z₁) + shannonEntropy (P.map Z₂) := by
    have hZ := shannonEntropy_map_le (P.map (fun ω => (Z₁ ω, Z₂ ω))) (fun p => f p.1 p.2)
    rw [probDist_map_comp''] at hZ
    have hsub := shannonEntropy_le_fst_add_snd (P.map (fun ω => (Z₁ ω, Z₂ ω)))
    have hf : (P.map (fun ω => (Z₁ ω, Z₂ ω))).fst = P.map Z₁ := probDist_ext fun z1 => by
      unfold ProbDist.fst ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (Z₂ ω)]
      · simp
      · intro z2 _ hz2; simp [Ne.symm hz2]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hs : (P.map (fun ω => (Z₁ ω, Z₂ ω))).snd = P.map Z₂ := probDist_ext fun z2 => by
      unfold ProbDist.snd ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (Z₁ ω)]
      · simp
      · intro z1 _ hz1; simp [Ne.symm hz1]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hf, hs] at hsub
    exact le_trans hZ hsub
  have hsnd1 : (P.map (fun ω => (E ω, B ω))).snd = P.map B := probDist_ext fun b => by
    unfold ProbDist.snd ProbDist.map; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (E ω)]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hsnd2 : (P.map (fun ω => (E ω, (B ω, Z ω)))).snd = P.map (fun ω => (B ω, Z ω)) :=
    probDist_ext fun bz => by
      unfold ProbDist.snd ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (E ω)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h'; exact absurd (Finset.mem_univ _) h'
  unfold condEntropy
  rw [hsnd1, hsnd2]
  linarith

/-! ### Gibbs moment bound for `M_loc` under uniform window distribution -/

/-- Elementary Taylor bound: for all `t ≥ 0`, `exp t ≤ 1 + t + (t^2 / 2) * exp t`. -/
lemma exp_le_one_add_add_half_sq_mul_exp {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t ≤ 1 + t + (t ^ 2 / 2) * Real.exp t := by
  have hsum : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using NormedSpace.expSeries_div_hasSum_exp t
  have hshift : HasSum (fun k : ℕ => t ^ (k + 2) / ((k + 2).factorial : ℝ)) (Real.exp t - (1 + t)) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr hsum
    simpa [Finset.sum_range_succ, Nat.factorial] using h2
  have hdom : HasSum (fun k : ℕ => (t ^ 2 / 2) * (t ^ k / (k.factorial : ℝ))) ((t ^ 2 / 2) * Real.exp t) :=
    hsum.mul_left (t ^ 2 / 2)
  have hle : ∀ k : ℕ, t ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
      (t ^ 2 / 2) * (t ^ k / (k.factorial : ℝ)) := by
    intro k
    have hfact : (2 * k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      have hnat : 2 * k.factorial ≤ (k + 2).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
        have h1 : 2 ≤ (k + 2) * (k + 1) := by nlinarith
        exact Nat.mul_le_mul_right k.factorial h1
      exact_mod_cast hnat
    have hpow : t ^ (k + 2) = t ^ 2 * t ^ k := by rw [pow_add]; ring
    rw [hpow, ← mul_div_mul_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
  have htsum_le := hasSum_le hle hshift hdom
  linarith

/-- For all `m ≥ 1` and `β ∈ [0, 1/2]`,
`m ^ β ≤ 1 + β * log m + (β ^ 2 / 2) * (log m) ^ 2 * m ^ (1 / 2)`. -/
lemma rpow_le_taylor_half {m : ℝ} (hm : 1 ≤ m) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) :
    m ^ β ≤ 1 + β * Real.log m + (β ^ 2 / 2) * (Real.log m) ^ 2 * m ^ (1 / 2 : ℝ) := by
  have hm_pos : 0 < m := by linarith
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm
  have ht : 0 ≤ β * Real.log m := mul_nonneg hβ0 hlog_nn
  have hexp := exp_le_one_add_add_half_sq_mul_exp ht
  have hrpow : m ^ β = Real.exp (β * Real.log m) := by
    rw [Real.rpow_def_of_pos hm_pos, mul_comm]
  have hmono : m ^ β ≤ m ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm hβ1
  rw [← hrpow] at hexp
  have hsq : ((β * Real.log m) ^ 2 / 2) = (β ^ 2 / 2) * (Real.log m) ^ 2 := by ring
  rw [hsq] at hexp
  have hcoeff_nn : 0 ≤ (β ^ 2 / 2) * (Real.log m) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmono hcoeff_nn
  linarith

/-- The `m`-th term of the Gibbs constant `K₀`. -/
noncomputable def K0Term (m : ℕ) : ℝ :=
  if m = 0 then 0 else ((m : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (m : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)

/-- The Gibbs constant `K₀ = (1 / (2 ln 2)) * ∑' m, m^{3/2} (ln m)^2 2^{-(m+1)}`. -/
noncomputable def K0_const : ℝ := (1 / (2 * Real.log 2)) * ∑' m : ℕ, K0Term m

lemma K0Term_nonneg (m : ℕ) : 0 ≤ K0Term m := by
  unfold K0Term; split_ifs <;> positivity

lemma K0Term_summable : Summable K0Term := by
  have hdom : Summable (fun m : ℕ => ((m : ℝ) ^ 4) * (1 / 2 : ℝ) ^ m) := by
    refine summable_of_ratio_test_tendsto_lt_one (l := (1 / 2 : ℝ)) (by norm_num) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      positivity
    · have hratio : ∀ᶠ m : ℕ in Filter.atTop,
          ‖(((m + 1 : ℕ) : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (m + 1))‖ /
            ‖((m : ℝ) ^ 4 * (1 / 2 : ℝ) ^ m)‖ =
          ((1 + 1 / (m : ℝ)) ^ 4) * (1 / 2 : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
        push_cast
        have h1 : (m : ℝ) + 1 = (m : ℝ) * (1 + 1 / (m : ℝ)) := by field_simp
        rw [h1, mul_pow]
        have h2ne : (1 / 2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
        ring
      refine Filter.Tendsto.congr' (hratio.mono fun _ h => h.symm) ?_
      have hinv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h1 : Filter.Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) ^ 4 * (1 / 2 : ℝ)) Filter.atTop
          (nhds ((1 + 0) ^ 4 * (1 / 2 : ℝ))) :=
        ((tendsto_const_nhds.add hinv).pow 4).mul tendsto_const_nhds
      simpa using h1
  refine Summable.of_nonneg_of_le K0Term_nonneg (fun m => ?_) hdom
  unfold K0Term
  split_ifs with hm
  · positivity
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have h1 : (m : ℝ) ^ (3 / 2 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
      calc (m : ℝ) ^ (3 / 2 : ℝ) ≤ (m : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        _ = (m : ℝ) ^ (2 : ℕ) := Real.rpow_natCast (m : ℝ) 2
    have hlog : Real.log (m : ℝ) ≤ (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (m : ℝ))
      linarith
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have h2 : (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    have h3 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
    have hprod : (m : ℝ) ^ (3 / 2 : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 4 := by
      have h4 : (m : ℝ) ^ 2 * (m : ℝ) ^ 2 = (m : ℝ) ^ 4 := by ring
      have hmul := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      linarith
    exact mul_le_mul hprod h3 (by positivity) (by positivity)

lemma K0_const_pos : 0 < K0_const := by
  unfold K0_const
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2_pos : 0 < K0Term 2 := by
    unfold K0Term; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hle : K0Term 2 ≤ ∑' m : ℕ, K0Term m :=
    K0Term_summable.le_tsum 2 (fun m _ => K0Term_nonneg m)
  have hsum_pos : 0 < ∑' m : ℕ, K0Term m := lt_of_lt_of_le h2_pos hle
  positivity

/-- Exact weight sum: `∑' m : ℕ, (m : ℝ) * (1 / 2) ^ (m + 1) = 1`. -/
lemma sum_m_two_pow_eq_one : ∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) = 1 := by
  have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num
  -- `∑' k, (k + 1) * (1/2)^(k + 2) = (1/4) * ∑' k, (k + 1) * (1/2)^k = (1/4) * 4 = 1`.
  have hsum_k : Summable (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) := by
    refine summable_of_ratio_test_tendsto_lt_one (l := (1 / 2 : ℝ)) (by norm_num) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      exact ne_of_gt (by positivity)
    · have hr : ∀ᶠ m : ℕ in Filter.atTop,
          ‖(((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1 + 1))‖ /
            ‖((m : ℝ) * (1 / 2 : ℝ) ^ (m + 1))‖ = (1 + 1 / (m : ℝ)) * (1 / 2 : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
        push_cast
        have hne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
        have h2ne : (1 / 2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        field_simp
      refine Filter.Tendsto.congr' (hr.mono fun _ h => h.symm) ?_
      have h1 : Filter.Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) * (1 / 2 : ℝ)) Filter.atTop
          (nhds ((1 + 0) * (1 / 2 : ℝ))) :=
        (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).mul tendsto_const_nhds
      simpa using h1
  set S := ∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1)
  have hshift : S = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
    dsimp only [S]
    rw [hsum_k.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
  have hsplit : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2) =
      (1 / 2 : ℝ) * S + (1 / 4 : ℝ) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by
    have h1 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2) =
        (1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      intro k; push_cast; rw [pow_succ, pow_succ]; ring
    simp_rw [h1]
    rw [Summable.tsum_add (hsum_k.mul_left _) (hgeom.summable.mul_left _), tsum_mul_left, tsum_mul_left]
  rw [hgeom.tsum_eq] at hsplit
  linarith

/-- Stochastic domination: for any nondecreasing `f : ℕ → ℝ` with `0 ≤ f` and `f(m) * m * 2^{-(m+1)}` summable,
`E_{U_n}[f(M_D n X j)] ≤ ∑' m, m * (1/2)^(m+1) * f m`. -/
lemma expectation_M_D_le_tsum (n : ℕ) (j : Fin n) (f : ℕ → ℝ)
    (hf0 : ∀ m, 0 ≤ f m) (hfmono : Monotone f)
    (hsumm : Summable (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * f m)) :
    (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * f (M_D n x j)) ≤
      ∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * f m := by
  have hlaw : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * f (M_D n x j)) =
      ∑ p : Fin (j.1 + 1) × Fin (n - 1 - j.1 + 1),
        truncGeomPMF j.1 p.1 * truncGeomPMF (n - 1 - j.1) p.2 * f (1 + p.1.1 + p.2.1) := by
    have hfib : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * f (M_D n x j)) =
        ∑ m ∈ Finset.range (n + 1),
          (∑ x : Fin n → Bool, if M_D n x j = m then (1 / 2 : ℝ) ^ n else 0) * f m := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (M_D n x j)]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hm
        exfalso; apply hm
        rw [Finset.mem_range]
        have hle : M_D n x j ≤ n := by
          unfold M_D
          exact le_trans (Finset.card_le_univ _) (by simp)
        omega
    rw [hfib]
    simp_rw [M_D_law n j]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (1 + p.1.1 + p.2.1)]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · intro hm
      exfalso; apply hm
      rw [Finset.mem_range]
      have h1 := p.1.isLt; have h2 := p.2.isLt; have hj := j.isLt; omega
  rw [hlaw]
  -- Expand each `truncGeomPMF a r` as a tsum over `u : ℕ` with `min u a = r`, then apply `hfmono`!
  have htrunc_sum : ∀ (a : ℕ) (r : Fin (a + 1)),
      truncGeomPMF a r = ∑' u : ℕ, if min u a = r.1 then (1 / 2 : ℝ) ^ (u + 1) else 0 := by
    intro a r
    unfold truncGeomPMF
    split_ifs with hr
    · have hsingle : ∀ u : ℕ, (if min u a = r.1 then (1 / 2 : ℝ) ^ (u + 1) else 0) =
          if u = r.1 then (1 / 2 : ℝ) ^ (r.1 + 1) else 0 := by
        intro u; by_cases hu : u = r.1
        · subst hu; simp [Nat.min_eq_left (le_of_lt hr)]
        · have hne : min u a ≠ r.1 := by omega
          simp [hu, hne]
      simp_rw [hsingle, tsum_ite_eq]
    · have htail : ∀ u : ℕ, (if min u a = r.1 then (1 / 2 : ℝ) ^ (u + 1) else 0) =
          if a ≤ u then (1 / 2 : ℝ) ^ (u + 1) else 0 := by
        intro u
        have hra : r.1 = a := by have := r.isLt; omega
        rw [hra]
        by_cases hu : a ≤ u
        · simp [hu, Nat.min_eq_right hu]
        · have hne : min u a ≠ a := by omega
          simp [hu, hne]
      simp_rw [htail]
      have hshift : (∑' u : ℕ, if a ≤ u then (1 / 2 : ℝ) ^ (u + 1) else 0) =
          ∑' k : ℕ, (1 / 2 : ℝ) ^ (a + k + 1) := by
        have hgeom : Summable (fun u : ℕ => (1 / 2 : ℝ) ^ (u + 1)) := by
          simpa [pow_succ] using (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (1 / 2 : ℝ)
        have h1 : (∑' u : ℕ, if a ≤ u then (1 / 2 : ℝ) ^ (u + 1) else 0) =
            (∑' u : ℕ, (1 / 2 : ℝ) ^ (u + 1)) - ∑ u ∈ Finset.range a, (1 / 2 : ℝ) ^ (u + 1) := by
          have hadd := hgeom.sum_add_tsum_nat_add a
          have hsub : (∑' u : ℕ, if a ≤ u then (1 / 2 : ℝ) ^ (u + 1) else 0) =
              ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + a + 1) := by
            have h0 : ∑' u : ℕ, (if a ≤ u then (1 / 2 : ℝ) ^ (u + 1) else 0) =
                (∑ u ∈ Finset.range a, if a ≤ u then (1 / 2 : ℝ) ^ (u + 1) else 0) +
                ∑' k : ℕ, (if a ≤ k + a then (1 / 2 : ℝ) ^ (k + a + 1) else 0) :=
              (Summable.of_nonneg_of_le (fun u => by split_ifs <;> positivity)
                (fun u => by split_ifs; exact le_rfl; positivity) hgeom).sum_add_tsum_nat_add a |>.symm
            rw [h0]
            have hz : ∑ u ∈ Finset.range a, (if a ≤ u then (1 / 2 : ℝ) ^ (u + 1) else 0) = 0 := by
              refine Finset.sum_eq_zero fun u hu => ?_
              rw [Finset.mem_range] at hu; simp [not_le.mpr hu]
            rw [hz, zero_add]
            congr 1; funext k; simp
          rw [hsub]; linarith
        have h2 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (a + k + 1) =
            (1 / 2 : ℝ) ^ (a + 1) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
          rw [← tsum_mul_left]; congr 1; funext k; rw [← pow_add]; congr 1; omega
        have h3 : (∑' u : ℕ, (1 / 2 : ℝ) ^ (u + 1)) - ∑ u ∈ Finset.range a, (1 / 2 : ℝ) ^ (u + 1) =
            ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + a + 1) := by
          linarith [hgeom.sum_add_tsum_nat_add a]
        rw [h1, h3]
        congr 1; funext k; congr 1; omega
      rw [hshift]
      have h2 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (a + k + 1) =
          (1 / 2 : ℝ) ^ (a + 1) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
        rw [← tsum_mul_left]; congr 1; funext k; rw [← pow_add]; congr 1; omega
      have hgeom : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by
        have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        rw [h.tsum_eq]; norm_num
      rw [h2, hgeom, pow_succ]; ring
  -- Bound the finite sum by `∑_{m=1}^{N_max}` via the `(u, v)` coupling, then by the `tsum`!
  -- Actually, even cleaner: for ANY `M ≥ n`, the finite sum equals
  -- `∑ p, truncGeomPMF j p.1 * truncGeomPMF (n-1-j) p.2 * f (1 + p.1 + p.2)`
  -- and we can bound directly using `∑_{r₁=0}^j ∑_{r₂=0}^{n-1-j} ...` via `M_trunc`!
  -- Specifically, for any `K ≥ n`, truncate `u, v < K`:
  have hfin : ∀ K : ℕ, n ≤ K →
      (∑ u ∈ Finset.range K, ∑ v ∈ Finset.range K,
        (1 / 2 : ℝ) ^ (u + 1) * (1 / 2 : ℝ) ^ (v + 1) * f (1 + min u j.1 + min v (n - 1 - j.1))) ≤
      ∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * f m := by
    intro K _
    have h1 : (∑ u ∈ Finset.range K, ∑ v ∈ Finset.range K,
        (1 / 2 : ℝ) ^ (u + 1) * (1 / 2 : ℝ) ^ (v + 1) * f (1 + min u j.1 + min v (n - 1 - j.1))) ≤
        ∑ u ∈ Finset.range K, ∑ v ∈ Finset.range K,
          (1 / 2 : ℝ) ^ (u + 1) * (1 / 2 : ℝ) ^ (v + 1) * f (1 + u + v) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      refine mul_le_mul_of_nonneg_left (hfmono ?_) (by positivity)
      have := Nat.min_le_left u j.1
      have := Nat.min_le_left v (n - 1 - j.1)
      omega
    have h2 : (∑ u ∈ Finset.range K, ∑ v ∈ Finset.range K,
        (1 / 2 : ℝ) ^ (u + 1) * (1 / 2 : ℝ) ^ (v + 1) * f (1 + u + v)) ≤
        ∑ m ∈ Finset.range (2 * K + 1), (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * f m := by
      have hgroup : (∑ u ∈ Finset.range K, ∑ v ∈ Finset.range K,
          (1 / 2 : ℝ) ^ (u + 1) * (1 / 2 : ℝ) ^ (v + 1) * f (1 + u + v)) =
          ∑ m ∈ Finset.range (2 * K + 1),
            ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => 1 + p.1 + p.2 = m),
              (1 / 2 : ℝ) ^ (m + 1) * f m := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => 1 + p.1 + p.2)
          (t := Finset.range (2 * K + 1))]
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p hp => ?_
          have hm : 1 + p.1 + p.2 = m := (Finset.mem_filter.mp hp).2
          rw [← pow_add, hm]; congr 2; omega
        · intro p hp
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          rw [Finset.mem_range]; omega
      rw [hgroup]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range K ×ˢ Finset.range K).filter (fun p => 1 + p.1 + p.2 = m)).card ≤ m := by
        have hsub : ((Finset.range K ×ˢ Finset.range K).filter (fun p => 1 + p.1 + p.2 = m)).image Prod.fst ⊆
            Finset.range m := by
          intro u hu
          rw [Finset.mem_image] at hu
          obtain ⟨p, hp, rfl⟩ := hu
          have hm := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_range]; omega
        have hinj : Set.InjOn Prod.fst (((Finset.range K ×ˢ Finset.range K).filter (fun p => 1 + p.1 + p.2 = m)) : Set (ℕ × ℕ)) := by
          intro p1 h1 p2 h2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
          exact Prod.ext heq (by omega)
        calc ((Finset.range K ×ˢ Finset.range K).filter (fun p => 1 + p.1 + p.2 = m)).card
            = (((Finset.range K ×ˢ Finset.range K).filter (fun p => 1 + p.1 + p.2 = m)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range m).card := Finset.card_le_card hsub
          _ = m := Finset.card_range m
      have hcard' : (((Finset.range K ×ˢ Finset.range K).filter (fun p => 1 + p.1 + p.2 = m)).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hcard
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) * f m := mul_nonneg (by positivity) (hf0 m)
      have := mul_le_mul_of_nonneg_right hcard' hnn
      linarith
    have h3 : ∑ m ∈ Finset.range (2 * K + 1), (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * f m ≤
        ∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * f m :=
      hsumm.sum_le_tsum _ (fun m _ => mul_nonneg (by positivity) (hf0 m))
    exact le_trans (le_trans h1 h2) h3
  -- Now let `K → ∞`: the LHS of `hfin K` converges to our finite sum over `Fin (j+1) × Fin (n-1-j+1)`!
  have htend : Filter.Tendsto
      (fun K : ℕ => ∑ u ∈ Finset.range K, ∑ v ∈ Finset.range K,
        (1 / 2 : ℝ) ^ (u + 1) * (1 / 2 : ℝ) ^ (v + 1) * f (1 + min u j.1 + min v (n - 1 - j.1)))
      Filter.atTop
      (nhds (∑ p : Fin (j.1 + 1) × Fin (n - 1 - j.1 + 1),
        truncGeomPMF j.1 p.1 * truncGeomPMF (n - 1 - j.1) p.2 * f (1 + p.1.1 + p.2.1))) := by
    have hrewrite : ∀ K : ℕ,
        (∑ u ∈ Finset.range K, ∑ v ∈ Finset.range K,
          (1 / 2 : ℝ) ^ (u + 1) * (1 / 2 : ℝ) ^ (v + 1) * f (1 + min u j.1 + min v (n - 1 - j.1))) =
        ∑ p : Fin (j.1 + 1) × Fin (n - 1 - j.1 + 1),
          (∑ u ∈ Finset.range K, if min u j.1 = p.1.1 then (1 / 2 : ℝ) ^ (u + 1) else 0) *
          (∑ v ∈ Finset.range K, if min v (n - 1 - j.1) = p.2.1 then (1 / 2 : ℝ) ^ (v + 1) else 0) *
          f (1 + p.1.1 + p.2.1) := by
      intro K
      have hinner : ∀ p : Fin (j.1 + 1) × Fin (n - 1 - j.1 + 1),
          (∑ u ∈ Finset.range K, if min u j.1 = p.1.1 then (1 / 2 : ℝ) ^ (u + 1) else 0) *
          (∑ v ∈ Finset.range K, if min v (n - 1 - j.1) = p.2.1 then (1 / 2 : ℝ) ^ (v + 1) else 0) *
          f (1 + p.1.1 + p.2.1) =
          ∑ u ∈ Finset.range K, ∑ v ∈ Finset.range K,
            if (⟨min u j.1, by omega⟩, ⟨min v (n - 1 - j.1), by omega⟩) = p
            then (1 / 2 : ℝ) ^ (u + 1) * (1 / 2 : ℝ) ^ (v + 1) * f (1 + min u j.1 + min v (n - 1 - j.1))
            else 0 := by
        intro p
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h1 : min u j.1 = p.1.1 <;> by_cases h2 : min v (n - 1 - j.1) = p.2.1
        · have heq : (⟨min u j.1, by omega⟩, ⟨min v (n - 1 - j.1), by omega⟩) = p :=
            Prod.ext (Fin.ext h1) (Fin.ext h2)
          simp [h1, h2, heq]
        · have hne : (⟨min u j.1, by omega⟩, ⟨min v (n - 1 - j.1), by omega⟩) ≠ p :=
            fun h => h2 (congrArg (fun q : Fin (j.1 + 1) × Fin (n - 1 - j.1 + 1) => q.2.1) h)
          rw [if_neg hne]; simp [h1, h2]
        · have hne : (⟨min u j.1, by omega⟩, ⟨min v (n - 1 - j.1), by omega⟩) ≠ p :=
            fun h => h1 (congrArg (fun q : Fin (j.1 + 1) × Fin (n - 1 - j.1 + 1) => q.1.1) h)
          rw [if_neg hne]; simp [h1, h2]
        · have hne : (⟨min u j.1, by omega⟩, ⟨min v (n - 1 - j.1), by omega⟩) ≠ p :=
            fun h => h1 (congrArg (fun q : Fin (j.1 + 1) × Fin (n - 1 - j.1 + 1) => q.1.1) h)
          rw [if_neg hne]; simp [h1, h2]
      symm
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single (⟨min u j.1, by omega⟩, ⟨min v (n - 1 - j.1), by omega⟩)]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrewrite]
    have hpt_tend : ∀ p : Fin (j.1 + 1) × Fin (n - 1 - j.1 + 1),
        Filter.Tendsto
          (fun K : ℕ =>
            (∑ u ∈ Finset.range K, if min u j.1 = p.1.1 then (1 / 2 : ℝ) ^ (u + 1) else 0) *
            (∑ v ∈ Finset.range K, if min v (n - 1 - j.1) = p.2.1 then (1 / 2 : ℝ) ^ (v + 1) else 0) *
            f (1 + p.1.1 + p.2.1))
          Filter.atTop
          (nhds (truncGeomPMF j.1 p.1 * truncGeomPMF (n - 1 - j.1) p.2 * f (1 + p.1.1 + p.2.1))) := by
      intro p
      have hgeom : Summable (fun u : ℕ => (1 / 2 : ℝ) ^ (u + 1)) := by
        simpa [pow_succ] using (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (1 / 2 : ℝ)
      have hS1 : Summable (fun u : ℕ => if min u j.1 = p.1.1 then (1 / 2 : ℝ) ^ (u + 1) else 0) :=
        Summable.of_nonneg_of_le (fun u => by split_ifs <;> positivity)
          (fun u => by split_ifs; exact le_rfl; positivity) hgeom
      have hS2 : Summable (fun v : ℕ => if min v (n - 1 - j.1) = p.2.1 then (1 / 2 : ℝ) ^ (v + 1) else 0) :=
        Summable.of_nonneg_of_le (fun v => by split_ifs <;> positivity)
          (fun v => by split_ifs; exact le_rfl; positivity) hgeom
      have ht1 : Filter.Tendsto (fun K : ℕ => ∑ u ∈ Finset.range K, if min u j.1 = p.1.1 then (1 / 2 : ℝ) ^ (u + 1) else 0)
          Filter.atTop (nhds (truncGeomPMF j.1 p.1)) := by
        rw [htrunc_sum]; exact hS1.hasSum.tendsto_sum_nat
      have ht2 : Filter.Tendsto (fun K : ℕ => ∑ v ∈ Finset.range K, if min v (n - 1 - j.1) = p.2.1 then (1 / 2 : ℝ) ^ (v + 1) else 0)
          Filter.atTop (nhds (truncGeomPMF (n - 1 - j.1) p.2)) := by
        rw [htrunc_sum]; exact hS2.hasSum.tendsto_sum_nat
      exact (ht1.mul ht2).mul tendsto_const_nhds
    have hsum_tend : ∀ T : Finset (Fin (j.1 + 1) × Fin (n - 1 - j.1 + 1)),
        Filter.Tendsto
          (fun K : ℕ => ∑ p ∈ T,
            (∑ u ∈ Finset.range K, if min u j.1 = p.1.1 then (1 / 2 : ℝ) ^ (u + 1) else 0) *
            (∑ v ∈ Finset.range K, if min v (n - 1 - j.1) = p.2.1 then (1 / 2 : ℝ) ^ (v + 1) else 0) *
            f (1 + p.1.1 + p.2.1))
          Filter.atTop
          (nhds (∑ p ∈ T, truncGeomPMF j.1 p.1 * truncGeomPMF (n - 1 - j.1) p.2 * f (1 + p.1.1 + p.2.1))) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hpt_tend a).add ih
    exact hsum_tend Finset.univ
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, hfin⟩)

/-- Under uniform window law, `E_{U_n}[log₂ M_D n X j] ≤ c_const`. -/
lemma expectation_log2_M_D_le_c_const (n : ℕ) (j : Fin n) :
    (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * log2 (M_D n x j : ℝ)) ≤ c_const := by
  have h := expectation_M_D_le_tsum n j (fun m => if m = 0 then 0 else Real.logb 2 (m : ℝ))
    (fun m => by split_ifs; exact le_rfl; exact Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.pos_of_ne_zero ‹_›))
    (fun a b hab => by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.pos_of_ne_zero hb)
      · omega
      · exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hab))
    (by
      refine Summable.congr cTerm_summable (fun m => ?_)
      unfold cTerm; split_ifs with hm
      · simp [hm]
      · rfl)
  have hlhs : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * log2 (M_D n x j : ℝ)) =
      ∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * (if M_D n x j = 0 then 0 else Real.logb 2 (M_D n x j : ℝ)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpos : 0 < M_D n x j := by
      unfold M_D delCompat
      exact Finset.card_pos.mpr ⟨j, by simp⟩
    simp [Nat.ne_of_gt hpos, log2, Real.logb]
  have hrhs : (∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (if m = 0 then 0 else Real.logb 2 (m : ℝ))) =
      c_const := by
    unfold c_const; congr 1; funext m; unfold cTerm; split_ifs with hm <;> simp [hm]
  rw [hlhs, ← hrhs]; exact h

/-- **Gibbs moment bound for `M_D` (and `M_I` via `expectation_M_I_eq_M_D`):**
For any `β ∈ (0, 1/2]`, `(1 / β) * log₂(E_{U_n}[(M_D n X j)^β]) ≤ c_const + K0_const * β`. -/
theorem log2_expectation_M_D_rpow_le (n : ℕ) (j : Fin n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    log2 (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * (M_D n x j : ℝ) ^ β) / β ≤
      c_const + K0_const * β := by
  have hf_summ : Summable (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (if m = 0 then 0 else (m : ℝ) ^ β)) := by
    have hdom2 : Summable (fun m : ℕ => (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) := by
      refine summable_of_ratio_test_tendsto_lt_one (l := (1 / 2 : ℝ)) (by norm_num) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        positivity
      · have hr : ∀ᶠ m : ℕ in Filter.atTop,
            ‖(((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m + 1))‖ /
              ‖((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m)‖ = (1 + 1 / (m : ℝ)) ^ 2 * (1 / 2 : ℝ) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with m hm
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
          push_cast
          have h1 : (m : ℝ) + 1 = (m : ℝ) * (1 + 1 / (m : ℝ)) := by field_simp
          rw [h1, mul_pow]
          have h2ne : (1 / 2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp; ring
        refine Filter.Tendsto.congr' (hr.mono fun _ h => h.symm) ?_
        have h1 : Filter.Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) ^ 2 * (1 / 2 : ℝ)) Filter.atTop
            (nhds ((1 + 0) ^ 2 * (1 / 2 : ℝ))) :=
          ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow 2).mul tendsto_const_nhds
        simpa using h1
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_) hdom2
    split_ifs with hm
    · simp [hm]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have h1 : (m : ℝ) ^ β ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      rw [Real.rpow_one] at h1
      have h3 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
      have h4 : (m : ℝ) * (m : ℝ) ^ β ≤ (m : ℝ) ^ 2 := by nlinarith
      have h5 := mul_le_mul h4 h3 (by positivity) (by positivity)
      linarith
  have hdom := expectation_M_D_le_tsum n j (fun m => if m = 0 then 0 else (m : ℝ) ^ β)
    (fun m => by split_ifs <;> positivity)
    (fun a b hab => by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · positivity
      · omega
      · exact Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) (le_of_lt hβ0))
    hf_summ
  have hlhs_eq : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * (M_D n x j : ℝ) ^ β) =
      ∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * (if M_D n x j = 0 then 0 else (M_D n x j : ℝ) ^ β) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpos : 0 < M_D n x j := by unfold M_D delCompat; exact Finset.card_pos.mpr ⟨j, by simp⟩
    simp [Nat.ne_of_gt hpos]
  rw [hlhs_eq]
  -- Bound the tsum using `rpow_le_taylor_half`:
  have hsum1 : Summable (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) := by
    refine summable_of_ratio_test_tendsto_lt_one (l := (1 / 2 : ℝ)) (by norm_num) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      exact ne_of_gt (by positivity)
    · have hr : ∀ᶠ m : ℕ in Filter.atTop,
          ‖(((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1 + 1))‖ /
            ‖((m : ℝ) * (1 / 2 : ℝ) ^ (m + 1))‖ = (1 + 1 / (m : ℝ)) * (1 / 2 : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
        push_cast; have hne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
        have h2ne : (1 / 2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        field_simp
      refine Filter.Tendsto.congr' (hr.mono fun _ h => h.symm) ?_
      simpa using ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).mul tendsto_const_nhds :
        Filter.Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) * (1 / 2 : ℝ)) Filter.atTop (nhds ((1 + 0) * (1 / 2 : ℝ))))
  have hsum2 : Summable (fun m : ℕ => β * Real.log 2 * cTerm m) := cTerm_summable.mul_left _
  have hsum3 : Summable (fun m : ℕ => (β ^ 2 / 2) * K0Term m) := K0Term_summable.mul_left _
  have hpt_le : ∀ m : ℕ,
      (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (if m = 0 then 0 else (m : ℝ) ^ β) ≤
      (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) + β * Real.log 2 * cTerm m + (β ^ 2 / 2) * K0Term m := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [cTerm, K0Term]
    · simp only [hm, ↓reduceIte]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have ht := rpow_le_taylor_half hm1 (le_of_lt hβ0) hβ1
      have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1))
      have hc : (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (β * Real.log (m : ℝ)) =
          β * Real.log 2 * cTerm m := by
        unfold cTerm; rw [Real.logb]
        have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
        field_simp
      have hk : (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * ((β ^ 2 / 2) * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ)) =
          (β ^ 2 / 2) * K0Term m := by
        unfold K0Term; simp only [hm, ↓reduceIte]
        have hpow : (m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (3 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add (by linarith)]
          norm_num
        calc (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * ((β ^ 2 / 2) * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ))
            = (β ^ 2 / 2) * (((m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (m : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) := by ring
          _ = (β ^ 2 / 2) * ((m : ℝ) ^ (3 / 2 : ℝ) * (Real.log (m : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) := by rw [hpow]
      linarith
  have htsum_bound : (∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (if m = 0 then 0 else (m : ℝ) ^ β)) ≤
      1 + β * Real.log 2 * c_const + β ^ 2 * Real.log 2 * K0_const := by
    have hle := Summable.tsum_le_tsum hpt_le hf_summ ((hsum1.add hsum2).add hsum3)
    rw [Summable.tsum_add (hsum1.add hsum2) hsum3, Summable.tsum_add hsum1 hsum2,
      sum_m_two_pow_eq_one, tsum_mul_left, tsum_mul_left] at hle
    have hK0 : (β ^ 2 / 2) * ∑' m : ℕ, K0Term m = β ^ 2 * Real.log 2 * K0_const := by
      unfold K0_const
      have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      field_simp
    rw [hK0] at hle
    exact hle
  have hE_le : (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * (if M_D n x j = 0 then 0 else (M_D n x j : ℝ) ^ β)) ≤
      1 + β * Real.log 2 * c_const + β ^ 2 * Real.log 2 * K0_const :=
    le_trans hdom htsum_bound
  have hE_pos : 0 < ∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * (if M_D n x j = 0 then 0 else (M_D n x j : ℝ) ^ β) := by
    have hterm : ∀ x : Fin n → Bool, (1 / 2 : ℝ) ^ n ≤
        (1 / 2 : ℝ) ^ n * (if M_D n x j = 0 then 0 else (M_D n x j : ℝ) ^ β) := by
      intro x
      have hpos : 0 < M_D n x j := by unfold M_D delCompat; exact Finset.card_pos.mpr ⟨j, by simp⟩
      simp only [Nat.ne_of_gt hpos, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ (M_D n x j : ℝ) ^ β :=
        Real.one_le_rpow (by exact_mod_cast hpos) (le_of_lt hβ0)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul] at hsum
    have h1 : ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = 1 := by push_cast; rw [one_div_pow]; field_simp
    linarith
  have hlog_le : Real.log (∑ x : Fin n → Bool, (1 / 2 : ℝ) ^ n * (if M_D n x j = 0 then 0 else (M_D n x j : ℝ) ^ β)) ≤
      β * Real.log 2 * c_const + β ^ 2 * Real.log 2 * K0_const := by
    have h1 := Real.log_le_log hE_pos hE_le
    have h2 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le hE_pos hE_le)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold log2
  rw [div_le_iff₀ hβ0, div_le_iff₀ hlog2_pos]
  linarith

/-! ### Uniform probability bound for local degeneracy `badRun1 ∨ badPeriod2` -/

/-- Local degeneracy predicate on a `(2W + 1)`-bit window `w` and replacement pair `r` for edit type `T`. -/
def localBadRun1 (W : ℕ) (T : Edit) (w : Fin (2 * W + 1) → Bool) (r : Bool × Bool) : Prop :=
  if hW : 1 ≤ W then
    match T with
    | Edit.D => ∀ t : Fin (W + 1), w ⟨t.1, by omega⟩ = w ⟨0, by omega⟩
    | Edit.I => r.1 = w ⟨0, by omega⟩ ∧ r.2 = w ⟨1, by omega⟩ ∧
                ∀ t : Fin (W - 1), w ⟨1 + t.1, by omega⟩ = w ⟨1, by omega⟩
    | Edit.K => False
  else True

def localBadPeriod2 (W : ℕ) (w : Fin (2 * W + 1) → Bool) : Prop :=
  ∀ i : Fin (2 * W + 1), W + 2 ≤ i.1 → w i = w ⟨i.1 - 2, by omega⟩

/-- Under uniform `(w, r) ~ U_{2W+1} × U_2`, for `2 ≤ W` and any `T ∈ {D, I}`,
`Pr(localBadRun1 W T w r ∨ localBadPeriod2 W w) ≤ 3 * (1/2)^W`. -/
theorem localBad_uniform_prob_le (W : ℕ) (hW : 2 ≤ W) (T : Edit) :
    (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
      if localBadRun1 W T p.1 p.2 ∨ localBadPeriod2 W p.1
      then ((ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).prod
            (ProbDist.uniform : ProbDist (Bool × Bool))).pmf p
      else 0) ≤ 3 * (1 / 2 : ℝ) ^ W := by
  have hpmf : ∀ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
      ((ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).prod
        (ProbDist.uniform : ProbDist (Bool × Bool))).pmf p =
      (1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ) := by
    intro p
    unfold ProbDist.prod ProbDist.uniform
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
    push_cast; ring
  have hunion : (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
      if localBadRun1 W T p.1 p.2 ∨ localBadPeriod2 W p.1 then (1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ) else 0) ≤
      (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
        if localBadRun1 W T p.1 p.2 then (1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ) else 0) +
      (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
        if localBadPeriod2 W p.1 then (1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h1 : localBadRun1 W T p.1 p.2 <;> by_cases h2 : localBadPeriod2 W p.1 <;>
      simp [h1, h2] <;> positivity
  -- Bound 1: `Pr(localBadRun1) ≤ (1/2)^W`
  have hB1 : (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
      if localBadRun1 W T p.1 p.2 then (1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ W := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun p : (Fin (2 * W + 1) → Bool) × (Bool × Bool) =>
        localBadRun1 W T p.1 p.2)).card ≤ 4 * 2 ^ (W + 1) := by
      cases T with
      | K =>
        have hempty : Finset.univ.filter (fun p : (Fin (2 * W + 1) → Bool) × (Bool × Bool) =>
            localBadRun1 W Edit.K p.1 p.2) = ∅ := by
          ext p; simp [localBadRun1, show 1 ≤ W by omega]
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      | D =>
        -- Injection into `Bool × (Fin W → Bool) × (Bool × Bool)` via `(w 0, fun i => w (W + 1 + i), r)`
        let φ : (Fin (2 * W + 1) → Bool) × (Bool × Bool) → Bool × (Fin W → Bool) × (Bool × Bool) :=
          fun p => (p.1 ⟨0, by omega⟩, fun i => p.1 ⟨W + 1 + i.1, by omega⟩, p.2)
        have hinj : Set.InjOn φ ↑(Finset.univ.filter (fun p : (Fin (2 * W + 1) → Bool) × (Bool × Bool) =>
            localBadRun1 W Edit.D p.1 p.2)) := by
          intro p1 h1 p2 h2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
          have h1' := h1.2; have h2' := h2.2
          simp only [localBadRun1, show 1 ≤ W by omega, ↓reduceDIte] at h1' h2'
          have h0 : p1.1 ⟨0, by omega⟩ = p2.1 ⟨0, by omega⟩ := (Prod.mk.inj heq).1
          have htail : ∀ i : Fin W, p1.1 ⟨W + 1 + i.1, by omega⟩ = p2.1 ⟨W + 1 + i.1, by omega⟩ :=
            congrFun (Prod.mk.inj (Prod.mk.inj heq).2).1
          have hr : p1.2 = p2.2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
          apply Prod.ext _ hr
          funext k
          by_cases hk : k.1 < W + 1
          · have hk1 := h1' ⟨k.1, hk⟩
            have hk2 := h2' ⟨k.1, hk⟩
            exact hk1.trans (h0.trans hk2.symm)
          · have hti := htail ⟨k.1 - (W + 1), by omega⟩
            have hidx : (⟨W + 1 + (k.1 - (W + 1)), by omega⟩ : Fin (2 * W + 1)) = k :=
              Fin.ext (by dsimp; omega)
            rwa [hidx] at hti
        have hle := Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
          Fintype.card_fin] at hle
        calc _ ≤ 2 * (2 ^ W * (2 * 2)) := hle
          _ = 4 * 2 ^ (W + 1) := by rw [pow_succ]; ring
      | I =>
        -- Injection into `Bool × Bool × (Fin (W + 1) → Bool)` via `(w 0, w 1, fun i => w (W + i))`
        let φ : (Fin (2 * W + 1) → Bool) × (Bool × Bool) → Bool × Bool × (Fin (W + 1) → Bool) :=
          fun p => (p.1 ⟨0, by omega⟩, p.1 ⟨1, by omega⟩, fun i => p.1 ⟨W + i.1, by omega⟩)
        have hinj : Set.InjOn φ ↑(Finset.univ.filter (fun p : (Fin (2 * W + 1) → Bool) × (Bool × Bool) =>
            localBadRun1 W Edit.I p.1 p.2)) := by
          intro p1 h1 p2 h2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
          have h1' := h1.2; have h2' := h2.2
          simp only [localBadRun1, show 1 ≤ W by omega, ↓reduceDIte] at h1' h2'
          have h0 : p1.1 ⟨0, by omega⟩ = p2.1 ⟨0, by omega⟩ := (Prod.mk.inj heq).1
          have h1b : p1.1 ⟨1, by omega⟩ = p2.1 ⟨1, by omega⟩ := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have htail : ∀ i : Fin (W + 1), p1.1 ⟨W + i.1, by omega⟩ = p2.1 ⟨W + i.1, by omega⟩ :=
            congrFun (Prod.mk.inj (Prod.mk.inj heq).2).2
          apply Prod.ext
          · funext k
            by_cases hk0 : k.1 = 0
            · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]; exact h0
            · by_cases hkW : k.1 < W
              · have hk1 := h1'.2.2 ⟨k.1 - 1, by omega⟩
                have hk2 := h2'.2.2 ⟨k.1 - 1, by omega⟩
                have hidx : (⟨1 + (k.1 - 1), by omega⟩ : Fin (2 * W + 1)) = k := Fin.ext (by dsimp; omega)
                rw [hidx] at hk1 hk2
                exact hk1.trans (h1b.trans hk2.symm)
              · have hti := htail ⟨k.1 - W, by omega⟩
                have hidx : (⟨W + (k.1 - W), by omega⟩ : Fin (2 * W + 1)) = k := Fin.ext (by dsimp; omega)
                rwa [hidx] at hti
          · exact Prod.ext (h1'.1.trans (h0.trans h2'.1.symm)) (h1'.2.1.trans (h1b.trans h2'.2.1.symm))
        have hle := Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
          Fintype.card_fin] at hle
        calc _ ≤ 2 * (2 * 2 ^ (W + 1)) := hle
          _ = 4 * 2 ^ (W + 1) := by ring
    have hcard' : ((Finset.univ.filter (fun p : (Fin (2 * W + 1) → Bool) × (Bool × Bool) =>
        localBadRun1 W T p.1 p.2)).card : ℝ) ≤ 4 * (2 : ℝ) ^ (W + 1) := by exact_mod_cast hcard
    have hmul := mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ (1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ))
    have heq : 4 * (2 : ℝ) ^ (W + 1) * ((1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ)) = (1 / 2 : ℝ) ^ W := by
      have hpow : (2 : ℝ) ^ (2 * W + 1) = (2 : ℝ) ^ (W + 1) * (2 : ℝ) ^ W := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, one_div_pow]
      have h1 : (2 : ℝ) ^ (W + 1) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ W ≠ 0 := by positivity
      field_simp
    linarith
  -- Bound 2: `Pr(localBadPeriod2) ≤ 2 * (1/2)^W`
  have hB2 : (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
      if localBadPeriod2 W p.1 then (1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ) else 0) ≤
      2 * (1 / 2 : ℝ) ^ W := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    let φ : (Fin (2 * W + 1) → Bool) × (Bool × Bool) → (Fin (W + 2) → Bool) × (Bool × Bool) :=
      fun p => (fun i => p.1 ⟨i.1, by omega⟩, p.2)
    have hinj : Set.InjOn φ ↑(Finset.univ.filter (fun p : (Fin (2 * W + 1) → Bool) × (Bool × Bool) =>
        localBadPeriod2 W p.1)) := by
      intro p1 h1 p2 h2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have hpre : ∀ i : Fin (W + 2), p1.1 ⟨i.1, by omega⟩ = p2.1 ⟨i.1, by omega⟩ :=
        congrFun (Prod.mk.inj heq).1
      have hr : p1.2 = p2.2 := (Prod.mk.inj heq).2
      apply Prod.ext _ hr
      have hall : ∀ n : ℕ, (hn : n < 2 * W + 1) → p1.1 ⟨n, hn⟩ = p2.1 ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro hn
          by_cases hlt : n < W + 2
          · exact hpre ⟨n, hlt⟩
          · have hge : W + 2 ≤ n := not_lt.mp hlt
            have e1 := h1.2 ⟨n, hn⟩ hge
            have e2 := h2.2 ⟨n, hn⟩ hge
            have ih2 := ih (n - 2) (by omega) (by omega)
            exact e1.trans (ih2.trans e2.symm)
      funext k; exact hall k.1 k.isLt
    have hcard := Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_fin] at hcard
    have hcard' : ((Finset.univ.filter (fun p : (Fin (2 * W + 1) → Bool) × (Bool × Bool) =>
        localBadPeriod2 W p.1)).card : ℝ) ≤ (2 : ℝ) ^ (W + 2) * 4 := by
      have : 2 ^ (W + 2) * (2 * 2) = 2 ^ (W + 2) * 4 := by ring
      rw [this] at hcard
      exact_mod_cast hcard
    have hmul := mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ (1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ))
    have heq : (2 : ℝ) ^ (W + 2) * 4 * ((1 / (2 : ℝ) ^ (2 * W + 1)) * (1 / 4 : ℝ)) = 2 * (1 / 2 : ℝ) ^ W := by
      have hpow : (2 : ℝ) ^ (2 * W + 1) = (2 : ℝ) ^ (W + 1) * (2 : ℝ) ^ W := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : (2 : ℝ) ^ (W + 2) = 2 * (2 : ℝ) ^ (W + 1) := by rw [pow_succ]; ring
      rw [hpow, hpow2, one_div_pow]
      have h1 : (2 : ℝ) ^ (W + 1) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ W ≠ 0 := by positivity
      field_simp
    linarith
  simp_rw [hpmf]
  linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
