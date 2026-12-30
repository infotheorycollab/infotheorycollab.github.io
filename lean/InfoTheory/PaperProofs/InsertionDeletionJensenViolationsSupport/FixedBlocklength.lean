import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.FixedBlocklengthPart1
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SubadditivityAndBracket

/-!
# Fixed-Blocklength Jensen Violations and Sign Reversal (Theorem 1)

Formalizes Theorem 1 of *Fixed-Blocklength Jensen Violations, Exact Asymptotics, and Boundary
Convexity for the Insertion--Deletion Channel*:
- Layer decomposition `I_P(X^n; Y) = ∑_ℓ Pr(L = ℓ) I_P(X^n; Y | L = ℓ)`
- Layer-by-layer `O(t^2)` asymptotics (`|ℓ - n| ≥ 2`, `ℓ = n ± 1`, `ℓ = n`)
- Pinsker neighborhood reduction `J_n(td, ti) = I_{U_n}(td, ti) + O(t^2)`
- `thm1_uniform_expansion`: eq. (9) for `I_{U_n}(X^n; Y)`
- `thm1_maxMI_expansion`: eq. (9) for `J_n(td, ti)`
- `thm1_jensen_gap`: eq. (11) Jensen gap expansion
- `thm1_strict_violation` and `thm1_strict_satisfaction`: strict sign assertions for all `n ≥ 2`
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ## Elementary analytic helpers -/

/-- `negPLogP p ≤ 4 * √p` for all `p ∈ [0, 1]`. -/
lemma negPLogP_le_four_sqrt {p : ℝ} (hp0 : 0 ≤ p) : negPLogP p ≤ 4 * Real.sqrt p := by
  unfold negPLogP
  split_ifs with h
  · positivity
  · have hp_pos : 0 < p := lt_of_not_ge h
    have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hln2_pos : 0 < Real.log 2 := by linarith
    rw [log2_eq_logb, Real.logb]
    have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hlog_inv : Real.log (1 / Real.sqrt p) ≤ 1 / Real.sqrt p := by
      have := Real.log_le_sub_one_of_pos (div_pos one_pos hsq_pos); linarith
    have hlog_p : -Real.log p = 2 * Real.log (1 / Real.sqrt p) := by
      rw [one_div, Real.log_inv, Real.log_sqrt (le_of_lt hp_pos)]; ring
    have hnum : -p * Real.log p ≤ 2 * Real.sqrt p := by
      have hp_eq : p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt (le_of_lt hp_pos)).symm
      calc -p * Real.log p
          = p * (-Real.log p) := by ring
        _ = (Real.sqrt p * Real.sqrt p) * (2 * Real.log (1 / Real.sqrt p)) := by rw [← hp_eq, hlog_p]
        _ ≤ (Real.sqrt p * Real.sqrt p) * (2 * (1 / Real.sqrt p)) := by
            have : 0 ≤ Real.sqrt p * Real.sqrt p := by positivity
            nlinarith
        _ = 2 * Real.sqrt p := by
            have hne : Real.sqrt p ≠ 0 := ne_of_gt hsq_pos
            field_simp
    have hdiv : -p * (Real.log p / Real.log 2) = (-p * Real.log p) / Real.log 2 := by ring
    rw [hdiv, div_le_iff₀ hln2_pos]
    nlinarith [Real.sqrt_nonneg p]

/-- `negPLogP (1 - u) ≤ 2 * u` for all `u ∈ [0, 1]`. -/
lemma negPLogP_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : negPLogP (1 - u) ≤ 2 * u := by
  unfold negPLogP
  split_ifs with h
  · linarith
  · have h1mu_pos : 0 < 1 - u := lt_of_not_ge h
    have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hln2_pos : 0 < Real.log 2 := by linarith
    rw [log2_eq_logb, Real.logb]
    have hlog_inv : Real.log (1 / (1 - u)) ≤ u / (1 - u) := by
      have := Real.log_le_sub_one_of_pos (div_pos one_pos h1mu_pos)
      have hsub : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp; ring
      linarith
    have hnum : -(1 - u) * Real.log (1 - u) ≤ u := by
      have h1 : -(1 - u) * Real.log (1 - u) = (1 - u) * Real.log (1 / (1 - u)) := by
        rw [one_div, Real.log_inv]; ring
      rw [h1]
      calc (1 - u) * Real.log (1 / (1 - u))
          ≤ (1 - u) * (u / (1 - u)) := mul_le_mul_of_nonneg_left hlog_inv (le_of_lt h1mu_pos)
        _ = u := by field_simp
    have hdiv : -(1 - u) * (Real.log (1 - u) / Real.log 2) = (-(1 - u) * Real.log (1 - u)) / Real.log 2 := by ring
    rw [hdiv, div_le_iff₀ hln2_pos]
    nlinarith

/-- `binaryEntropy p ≤ 6 * √p` for all `p ∈ [0, 1]`. -/
lemma binaryEntropy_le_six_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 6 * Real.sqrt p := by
  unfold binaryEntropy
  have h1 := negPLogP_le_four_sqrt hp0
  have h2 := negPLogP_one_sub_le hp0 hp1
  have hple : p ≤ Real.sqrt p := by
    have : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
    have hp_eq : p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0).symm
    nlinarith [Real.sqrt_nonneg p]
  linarith

/-- `t * log2(1/t) ≤ 4` for all `t ∈ (0, 1]`. -/
lemma mul_logb_inv_le_four {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t * Real.logb 2 (1 / t) ≤ 4 := by
  have h := negPLogP_le_four_sqrt (le_of_lt ht0)
  unfold negPLogP at h
  rw [if_neg (not_le.mpr ht0), log2_eq_logb] at h
  have hrew : t * Real.logb 2 (1 / t) = -t * Real.logb 2 t := by
    rw [one_div, Real.logb_inv]; ring
  rw [hrew]
  have hsq : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  linarith

/-- Pinsker entropy deficit from `U_n`:
`shannonEntropy P ≤ n - (1 / (2 * Real.log 2)) * (∑ x, |P.pmf x - U_n.pmf x|)^2`. -/
lemma shannonEntropy_le_sub_l1_sq (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    shannonEntropy P ≤
      (n : ℝ) - (1 / (2 * Real.log 2)) * (∑ x : Fin n → Bool,
        |P.pmf x - (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x|) ^ 2 := by
  set U : ProbDist (Fin n → Bool) := ProbDist.uniform
  have hac : AbsCont P U := by
    intro x hU
    exfalso
    simp only [U, ProbDist.uniform, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hU
    exact (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n).ne' hU
  have hpinsk := pinsker_inequality P U hac
  have hkl : klDivergence P U = (n : ℝ) - shannonEntropy P := by
    unfold klDivergence shannonEntropy
    have hUpmf : ∀ x : Fin n → Bool, U.pmf x = (1 / (2 : ℝ) ^ n) := by
      intro x
      simp only [U, ProbDist.uniform, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hterm : ∀ x : Fin n → Bool,
        (if P.pmf x ≤ 0 then 0 else P.pmf x * log2 (P.pmf x / U.pmf x)) =
        P.pmf x * (n : ℝ) - negPLogP (P.pmf x) := by
      intro x
      unfold negPLogP
      split_ifs with h
      · have hx0 : P.pmf x = 0 := le_antisymm h (P.nonneg x); simp [hx0]
      · have hx_pos : 0 < P.pmf x := lt_of_not_ge h
        rw [hUpmf x, log2_eq_logb, log2_eq_logb, Real.logb_div (ne_of_gt hx_pos) (by positivity),
            one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
  have htv : tvDistance P U = (1 / 2 : ℝ) * ∑ x : Fin n → Bool, |P.pmf x - U.pmf x| := rfl
  rw [hkl, htv] at hpinsk
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : 2 * ((1 / 2 : ℝ) * ∑ x : Fin n → Bool, |P.pmf x - U.pmf x|) ^ 2 =
      (1 / 2 : ℝ) * (∑ x : Fin n → Bool, |P.pmf x - U.pmf x|) ^ 2 := by ring
  rw [hsq] at hpinsk
  have hdiv : (1 / (2 * Real.log 2)) * (∑ x : Fin n → Bool, |P.pmf x - U.pmf x|) ^ 2 ≤
      (n : ℝ) - shannonEntropy P := by
    rw [show (1 / (2 * Real.log 2)) * (∑ x : Fin n → Bool, |P.pmf x - U.pmf x|) ^ 2 =
        ((1 / 2 : ℝ) * (∑ x : Fin n → Bool, |P.pmf x - U.pmf x|) ^ 2) / Real.log 2 by ring]
    rw [div_le_iff₀ hln2_pos]
    linarith
  linarith

/-! ## Layer decomposition of `idsMI` -/

lemma shannonEntropy_neg_sum {α : Type*} [Fintype α] (R : ProbDist α) :
    shannonEntropy R = -∑ a : α, R.pmf a * Real.logb 2 (R.pmf a) := by
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold negPLogP
  split_ifs with h
  · have ha0 : R.pmf a = 0 := le_antisymm h (R.nonneg a); simp [ha0]
  · rw [log2_eq_logb]; ring

private lemma sum_idsProb_layer {n : ℕ} (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (ℓ : Fin (2 * n + 1)) (x : Fin n → Bool) :
    ∑ y : Fin ℓ.val → Bool, idsProb pd pi (List.ofFn x) (List.ofFn y) =
      (lengthDist pd pi hpd hpi hp n).pmf ℓ := by
  have h1 : ∀ y : Fin ℓ.val → Bool,
      idsProb pd pi (List.ofFn x) (List.ofFn y) =
        ∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e *
          ∑ r : Fin n → Bool × Bool, (replDist n).pmf r *
            if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y then 1 else 0 := by
    intro y
    rw [idsProb_eq_sum_edit_repl pd pi n x (List.ofFn y)]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hr : (replDist n).pmf r = ((1 : ℝ) / 4) ^ n := by
      simp only [replDist, iidDist, ProbDist.uniform, Fintype.card_prod, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num; rw [one_div, inv_pow]
    rw [hr]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp only [lengthDist, ProbDist.map]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hlen : (⟨∑ j : Fin n, editLen (e j), by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
          (fun j _ => show editLen (e j) ≤ 2 by cases e j <;> decide)
        simp at this; omega⟩ : Fin (2 * n + 1)) = ℓ ↔
      ∑ j : Fin n, editLen (e j) = ℓ.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  by_cases h : ∑ j : Fin n, editLen (e j) = ℓ.val
  · rw [if_pos (hlen.mpr h)]
    have hinner : ∀ r : Fin n → Bool × Bool,
        (∑ y : Fin ℓ.val → Bool, (replDist n).pmf r *
          if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y then 1 else 0) =
        (replDist n).pmf r := by
      intro r
      rw [← Finset.mul_sum]
      have hl : (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)).length = ℓ.val := by
        rw [idsOutList_length_eq_sum]; exact h
      let y0 : Fin ℓ.val → Bool := fun i =>
        (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r))[i.val]'(by rw [hl]; exact i.isLt)
      rw [Finset.sum_eq_single y0]
      · have hy0 : idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y0 := by
          rw [List.ext_getElem_iff]
          refine ⟨by rw [hl, List.length_ofFn], fun i hi _ => ?_⟩
          rw [hl] at hi; rw [List.getElem_ofFn]
        simp only [hy0, ↓reduceIte, mul_one]
      · intro y _ hy
        have hne : idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) ≠ List.ofFn y := by
          intro heq; apply hy; ext i
          have := congrArg (fun l => l[i.val]?) heq
          rw [List.getElem?_eq_getElem (by rw [hl]; exact i.isLt),
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), Option.some.injEq,
              List.getElem_ofFn] at this
          exact this.symm
        simp only [hne, ↓reduceIte]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner, (replDist n).sum_one, mul_one]
  · rw [if_neg (fun heq => h (hlen.mp heq))]
    have hzero : ∀ r : Fin n → Bool × Bool,
        (∑ y : Fin ℓ.val → Bool, (replDist n).pmf r *
          if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y then 1 else 0) = 0 := by
      intro r
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have hne : idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) ≠ List.ofFn y := by
        intro heq
        have hl := congrArg List.length heq
        rw [idsOutList_length_eq_sum, List.length_ofFn] at hl
        exact h hl
      simp only [hne, ↓reduceIte, mul_zero]
    simp_rw [hzero, Finset.sum_const_zero, mul_zero]

/-- Conditional output channel on layer `ℓ` when `Pr(L = ℓ) > 0`. -/
noncomputable def layerChannel (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (ℓ : Fin (2 * n + 1)) (hpos : 0 < (lengthDist pd pi hpd hpi hp n).pmf ℓ)
    (x : Fin n → Bool) : ProbDist (Fin ℓ.val → Bool) where
  pmf y := idsProb pd pi (List.ofFn x) (List.ofFn y) / (lengthDist pd pi hpd hpi hp n).pmf ℓ
  nonneg y := div_nonneg (idsProb_nonneg hpd hpi hp _ _) (le_of_lt hpos)
  sum_one := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (ne_of_gt hpos)]
    exact sum_idsProb_layer pd pi hpd hpi hp ℓ x

/-- Exact layer decomposition:
`idsMI pd pi n P = ∑ ℓ, Pr(L = ℓ) * I_P(X^n; Y | L = ℓ)`. -/
theorem idsMI_eq_sum_layers (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    idsMI pd pi n P =
      ∑ ℓ : Fin (2 * n + 1),
        if hpos : 0 < (lengthDist pd pi hpd hpi hp n).pmf ℓ then
          (lengthDist pd pi hpd hpi hp n).pmf ℓ *
            mutualInfo (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
        else 0 := by
  set Ldist := lengthDist pd pi hpd hpi hp n
  rw [idsMI_eq_mutualInfo pd pi hpd hpi hp n P]
  set Wfull : (Fin n → Bool) → ProbDist (OutType n) := fun x =>
    { pmf := fun y => idsProb pd pi (List.ofFn x) (List.ofFn y.2)
      nonneg := fun y => idsProb_nonneg hpd hpi hp _ _
      sum_one := idsProb_sum_one pd pi n x }
  have hQ_eq : idsXYDist pd pi hpd hpi hp n P = channelJointDist P Wfull := by
    have hpmf : ∀ p, (idsXYDist pd pi hpd hpi hp n P).pmf p = (channelJointDist P Wfull).pmf p := by
      rintro ⟨x, y⟩; exact idsXYDist_pmf pd pi hpd hpi hp n P x y
    cases h1 : idsXYDist pd pi hpd hpi hp n P
    cases h2 : channelJointDist P Wfull
    congr 1; funext p
    have := hpmf p
    rw [h1, h2] at this; exact this
  rw [hQ_eq, mutualInfo_channelJoint]
  have hW_pmf : ∀ (x : Fin n → Bool) (ℓ : Fin (2 * n + 1)) (y : Fin ℓ.val → Bool),
      idsProb pd pi (List.ofFn x) (List.ofFn y) =
        if hpos : 0 < Ldist.pmf ℓ then Ldist.pmf ℓ * (layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y else 0 := by
    intro x ℓ y
    by_cases hpos : 0 < Ldist.pmf ℓ
    · have hne : Ldist.pmf ℓ ≠ 0 := ne_of_gt hpos
      simp only [hpos, ↓reduceDIte, layerChannel]
      exact (mul_div_cancel₀ _ hne).symm
    · simp only [hpos, ↓reduceDIte]
      have h0 : Ldist.pmf ℓ = 0 := le_antisymm (not_lt.mp hpos) (Ldist.nonneg ℓ)
      have hsum : ∑ y' : Fin ℓ.val → Bool, idsProb pd pi (List.ofFn x) (List.ofFn y') = 0 := by
        rw [sum_idsProb_layer pd pi hpd hpi hp ℓ x]; exact h0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => idsProb_nonneg hpd hpi hp _ _)).mp hsum y (Finset.mem_univ y)
  have hHY : shannonEntropy (channelJointDist P Wfull).snd =
      shannonEntropy Ldist + ∑ ℓ : Fin (2 * n + 1),
        if hpos : 0 < Ldist.pmf ℓ then
          Ldist.pmf ℓ * shannonEntropy (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd
        else 0 := by
    rw [shannonEntropy_neg_sum, shannonEntropy_neg_sum]
    simp_rw [shannonEntropy_neg_sum]
    rw [Fintype.sum_sigma, ← Finset.sum_neg_distrib]
    have hsplit : ∀ ℓ : Fin (2 * n + 1),
        (-∑ y : Fin ℓ.val → Bool,
          (channelJointDist P Wfull).snd.pmf ⟨ℓ, y⟩ *
          Real.logb 2 ((channelJointDist P Wfull).snd.pmf ⟨ℓ, y⟩)) =
        -(Ldist.pmf ℓ * Real.logb 2 (Ldist.pmf ℓ)) +
        if hpos : 0 < Ldist.pmf ℓ then
          Ldist.pmf ℓ * (-∑ y : Fin ℓ.val → Bool,
            (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.pmf y *
            Real.logb 2 ((channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.pmf y))
        else 0 := by
      intro ℓ
      by_cases hpos : 0 < Ldist.pmf ℓ
      · simp only [hpos, ↓reduceDIte]
        have hsnd_pmf : ∀ y : Fin ℓ.val → Bool,
            (channelJointDist P Wfull).snd.pmf ⟨ℓ, y⟩ =
            Ldist.pmf ℓ * (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.pmf y := by
          intro y
          simp only [ProbDist.snd, channelJointDist, Wfull, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hW_pmf x ℓ y, dif_pos hpos]; ring
        simp_rw [hsnd_pmf]
        have hterm : ∀ y : Fin ℓ.val → Bool,
            Ldist.pmf ℓ * (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.pmf y *
              Real.logb 2 (Ldist.pmf ℓ * (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.pmf y) =
            Ldist.pmf ℓ * Real.logb 2 (Ldist.pmf ℓ) *
              (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.pmf y +
            Ldist.pmf ℓ * ((channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.pmf y *
              Real.logb 2 ((channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.pmf y)) := by
          intro y
          set q := (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.pmf y
          by_cases hq : q = 0
          · simp [hq]
          · have hq_pos : 0 < q := lt_of_le_of_ne ((channelJointDist P _).snd.nonneg y) (Ne.symm hq)
            rw [Real.logb_mul (ne_of_gt hpos) (ne_of_gt hq_pos)]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).snd.sum_one]
        ring
      · simp only [hpos, ↓reduceDIte, add_zero]
        have h0 : Ldist.pmf ℓ = 0 := le_antisymm (not_lt.mp hpos) (Ldist.nonneg ℓ)
        rw [h0, zero_mul, neg_zero, neg_eq_zero]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        have hpmf0 : (channelJointDist P Wfull).snd.pmf ⟨ℓ, y⟩ = 0 := by
          simp only [ProbDist.snd, channelJointDist, Wfull]
          refine Finset.sum_eq_zero (fun x _ => by rw [hW_pmf x ℓ y, dif_neg hpos, mul_zero])
        simp [hpmf0]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hHYX : (∑ x : Fin n → Bool, P.pmf x * shannonEntropy (Wfull x)) =
      shannonEntropy Ldist + ∑ ℓ : Fin (2 * n + 1),
        if hpos : 0 < Ldist.pmf ℓ then
          Ldist.pmf ℓ * ∑ x : Fin n → Bool, P.pmf x * shannonEntropy (layerChannel pd pi hpd hpi hp n ℓ hpos x)
        else 0 := by
    have hHx : ∀ x : Fin n → Bool,
        shannonEntropy (Wfull x) =
        shannonEntropy Ldist + ∑ ℓ : Fin (2 * n + 1),
          if hpos : 0 < Ldist.pmf ℓ then
            Ldist.pmf ℓ * shannonEntropy (layerChannel pd pi hpd hpi hp n ℓ hpos x)
          else 0 := by
      intro x
      rw [shannonEntropy_neg_sum, shannonEntropy_neg_sum]
      simp_rw [shannonEntropy_neg_sum]
      rw [Fintype.sum_sigma, ← Finset.sum_neg_distrib]
      have hsplit : ∀ ℓ : Fin (2 * n + 1),
          (-∑ y : Fin ℓ.val → Bool,
            idsProb pd pi (List.ofFn x) (List.ofFn y) *
            Real.logb 2 (idsProb pd pi (List.ofFn x) (List.ofFn y))) =
          -(Ldist.pmf ℓ * Real.logb 2 (Ldist.pmf ℓ)) +
          if hpos : 0 < Ldist.pmf ℓ then
            Ldist.pmf ℓ * (-∑ y : Fin ℓ.val → Bool,
              (layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y *
              Real.logb 2 ((layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y))
          else 0 := by
        intro ℓ
        by_cases hpos : 0 < Ldist.pmf ℓ
        · simp only [hpos, ↓reduceDIte]
          have hterm : ∀ y : Fin ℓ.val → Bool,
              idsProb pd pi (List.ofFn x) (List.ofFn y) *
                Real.logb 2 (idsProb pd pi (List.ofFn x) (List.ofFn y)) =
              Ldist.pmf ℓ * Real.logb 2 (Ldist.pmf ℓ) * (layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y +
              Ldist.pmf ℓ * ((layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y *
                Real.logb 2 ((layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y)) := by
            intro y
            rw [hW_pmf x ℓ y, dif_pos hpos]
            set q := (layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y
            by_cases hq : q = 0
            · simp [hq]
            · have hq_pos : 0 < q := lt_of_le_of_ne ((layerChannel pd pi hpd hpi hp n ℓ hpos x).nonneg y) (Ne.symm hq)
              rw [Real.logb_mul (ne_of_gt hpos) (ne_of_gt hq_pos)]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            (layerChannel pd pi hpd hpi hp n ℓ hpos x).sum_one]
          ring
        · simp only [hpos, ↓reduceDIte, add_zero]
          have h0 : Ldist.pmf ℓ = 0 := le_antisymm (not_lt.mp hpos) (Ldist.nonneg ℓ)
          rw [h0, zero_mul, neg_zero, neg_eq_zero]
          refine Finset.sum_eq_zero (fun y _ => by rw [hW_pmf x ℓ y, dif_neg hpos, zero_mul])
      simp_rw [Wfull, hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    simp_rw [hHx, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    by_cases hpos : 0 < Ldist.pmf ℓ
    · simp only [hpos, ↓reduceDIte, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    · simp only [hpos, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
  rw [hHY, hHYX]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  split_ifs with hpos
  · rw [← mul_sub, mutualInfo_channelJoint]
  · ring

/-! ## Edit-count helpers and probability bounds for `(td, ti)` -/

/-- Number of deletions in an edit pattern `e : Fin n → Edit`. -/
def kDel {n : ℕ} (e : Fin n → Edit) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => e j = Edit.D)).card

/-- Number of insertions (2-bit replacements) in an edit pattern `e : Fin n → Edit`. -/
def kIns {n : ℕ} (e : Fin n → Edit) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => e j = Edit.I)).card

lemma editLenSum_eq {n : ℕ} (e : Fin n → Edit) :
    (∑ j : Fin n, editLen (e j)) + kDel e = n + kIns e := by
  have hsum : ∀ j : Fin n, editLen (e j) + (if e j = Edit.D then 1 else 0) =
      1 + (if e j = Edit.I then 1 else 0) := by
    intro j; cases e j <;> simp [editLen]
  have htot := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hsum j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_filter] at htot
  simpa [kDel, kIns] using htot

lemma editDist_pmf_eq {n : ℕ} (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (e : Fin n → Edit) :
    (editDist pd pi hpd hpi hp n).pmf e =
      pd ^ (kDel e) * pi ^ (kIns e) * (1 - pd - pi) ^ (n - kDel e - kIns e) := by
  simp only [editDist, iidDist]
  have hpart : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter (fun j => e j = Edit.D)) ∪
      ((Finset.univ.filter (fun j => e j = Edit.I)) ∪ (Finset.univ.filter (fun j => e j = Edit.K))) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    cases e j <;> simp
  have hd1 : Disjoint (Finset.univ.filter (fun j : Fin n => e j = Edit.D))
      ((Finset.univ.filter (fun j => e j = Edit.I)) ∪ (Finset.univ.filter (fun j => e j = Edit.K))) := by
    rw [Finset.disjoint_union_right]
    constructor <;> rw [Finset.disjoint_filter] <;> intro j _ h1 h2 <;> rw [h1] at h2 <;> cases h2
  have hd2 : Disjoint (Finset.univ.filter (fun j : Fin n => e j = Edit.I))
      (Finset.univ.filter (fun j => e j = Edit.K)) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; cases h2
  have hcardK : (Finset.univ.filter (fun j : Fin n => e j = Edit.K)).card = n - kDel e - kIns e := by
    have htot := congrArg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2] at htot
    unfold kDel kIns; omega
  rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2]
  have hD : ∏ j ∈ Finset.univ.filter (fun j : Fin n => e j = Edit.D), (editDist1 pd pi hpd hpi hp).pmf (e j) =
      pd ^ (kDel e) := by
    trans ∏ _ ∈ Finset.univ.filter (fun j : Fin n => e j = Edit.D), pd
    · refine Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl)
    · rw [Finset.prod_const]; rfl
  have hI : ∏ j ∈ Finset.univ.filter (fun j : Fin n => e j = Edit.I), (editDist1 pd pi hpd hpi hp).pmf (e j) =
      pi ^ (kIns e) := by
    trans ∏ _ ∈ Finset.univ.filter (fun j : Fin n => e j = Edit.I), pi
    · refine Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl)
    · rw [Finset.prod_const]; rfl
  have hK : ∏ j ∈ Finset.univ.filter (fun j : Fin n => e j = Edit.K), (editDist1 pd pi hpd hpi hp).pmf (e j) =
      (1 - pd - pi) ^ (n - kDel e - kIns e) := by
    trans ∏ _ ∈ Finset.univ.filter (fun j : Fin n => e j = Edit.K), (1 - pd - pi)
    · refine Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl)
    · rw [Finset.prod_const, hcardK]
  rw [hD, hI, hK]; ring

lemma editDist_pmf_le_pow {n : ℕ} (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (e : Fin n → Edit) (r : ℕ) (hr : r ≤ kDel e + kIns e) :
    (editDist pd pi hpd hpi hp n).pmf e ≤ (pd + pi) ^ r := by
  rw [editDist_pmf_eq]
  have h1 : pd ^ kDel e ≤ (pd + pi) ^ kDel e := pow_le_pow_left₀ hpd (by linarith) _
  have h2 : pi ^ kIns e ≤ (pd + pi) ^ kIns e := pow_le_pow_left₀ hpi (by linarith) _
  have h3 : (1 - pd - pi) ^ (n - kDel e - kIns e) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hprod : pd ^ kDel e * pi ^ kIns e ≤ (pd + pi) ^ (kDel e + kIns e) := by
    rw [pow_add]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpow_le : (pd + pi) ^ (kDel e + kIns e) ≤ (pd + pi) ^ r :=
    pow_le_pow_of_le_one (by linarith) hp hr
  calc pd ^ kDel e * pi ^ kIns e * (1 - pd - pi) ^ (n - kDel e - kIns e)
      ≤ pd ^ kDel e * pi ^ kIns e * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = pd ^ kDel e * pi ^ kIns e := mul_one _
    _ ≤ (pd + pi) ^ (kDel e + kIns e) := hprod
    _ ≤ (pd + pi) ^ r := hpow_le

lemma editDist_tail_le {n : ℕ} (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1) (r : ℕ) :
    (∑ e : Fin n → Edit, if r ≤ kDel e + kIns e then (editDist pd pi hpd hpi hp n).pmf e else 0) ≤
      (3 : ℝ) ^ n * (pd + pi) ^ r := by
  have hsum_nn : 0 ≤ pd + pi := by linarith
  calc ∑ e : Fin n → Edit, (if r ≤ kDel e + kIns e then (editDist pd pi hpd hpi hp n).pmf e else 0)
      ≤ ∑ _ : Fin n → Edit, (pd + pi) ^ r := by
        refine Finset.sum_le_sum (fun e _ => ?_)
        split_ifs with h
        · exact editDist_pmf_le_pow pd pi hpd hpi hp e r h
        · positivity
    _ = (3 : ℝ) ^ n * (pd + pi) ^ r := by
        have hcard : Fintype.card Edit = 3 := by decide
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, hcard, Finset.prod_const,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

lemma lengthDist_pmf_eq_sum_edit {n : ℕ} (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (ℓ : Fin (2 * n + 1)) :
    (lengthDist pd pi hpd hpi hp n).pmf ℓ =
      ∑ e : Fin n → Edit, if ∑ j : Fin n, editLen (e j) = ℓ.val then (editDist pd pi hpd hpi hp n).pmf e else 0 := by
  simp only [lengthDist, ProbDist.map]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hiff : (⟨∑ j : Fin n, editLen (e j), by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
          (fun j _ => show editLen (e j) ≤ 2 by cases e j <;> decide)
        simp at this; omega⟩ : Fin (2 * n + 1)) = ℓ ↔ ∑ j : Fin n, editLen (e j) = ℓ.val :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  by_cases h1 : (⟨∑ j : Fin n, editLen (e j), by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
          (fun j _ => show editLen (e j) ≤ 2 by cases e j <;> decide)
        simp at this; omega⟩ : Fin (2 * n + 1)) = ℓ
  · rw [if_pos h1, if_pos (hiff.mp h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]

lemma one_sub_pow_approx (m : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |(1 - a) ^ m - (1 - (m : ℝ) * a)| ≤ (m : ℝ) ^ 2 * a ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hdiff : (1 - a) ^ (k + 1) - (1 - ((k + 1 : ℕ) : ℝ) * a) =
        (1 - a) * ((1 - a) ^ k - (1 - (k : ℝ) * a)) + (k : ℝ) * a ^ 2 := by
      push_cast; rw [pow_succ]; ring
    rw [hdiff]
    calc |(1 - a) * ((1 - a) ^ k - (1 - (k : ℝ) * a)) + (k : ℝ) * a ^ 2|
        ≤ |(1 - a) * ((1 - a) ^ k - (1 - (k : ℝ) * a))| + |(k : ℝ) * a ^ 2| := abs_add_le _ _
      _ = (1 - a) * |(1 - a) ^ k - (1 - (k : ℝ) * a)| + (k : ℝ) * a ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg a))]
      _ ≤ 1 * ((k : ℝ) ^ 2 * a ^ 2) + (k : ℝ) * a ^ 2 := by
          have h1 : (1 - a) * |(1 - a) ^ k - (1 - (k : ℝ) * a)| ≤ 1 * ((k : ℝ) ^ 2 * a ^ 2) :=
            mul_le_mul (by linarith) ih (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * a ^ 2 := by push_cast; nlinarith [sq_nonneg a]

lemma one_sub_pow_sub_one_abs (m : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |(1 - a) ^ m - 1| ≤ (m : ℝ) * a := by
  have h1 : (1 - a) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h2 : 1 - (m : ℝ) * a ≤ (1 - a) ^ m := by
    clear h1
    induction m with
    | zero => simp
    | succ k ih =>
      push_cast; rw [pow_succ]
      have : (1 - (k : ℝ) * a) * (1 - a) ≤ (1 - a) ^ k * (1 - a) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      nlinarith [sq_nonneg a]
  rw [abs_le]; constructor <;> linarith

/-! ## Edit pattern classifications and `idsProb` decomposition -/

private lemma kDel_one_kIns_zero_iff {n : ℕ} (e : Fin n → Edit) :
    (kDel e = 1 ∧ kIns e = 0) ↔ ∃ j : Fin n, e = Function.update (fun _ => Edit.K) j Edit.D := by
  constructor
  · rintro ⟨hD, hI⟩
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hD
    refine ⟨j, ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij
      have hmem : i ∈ Finset.univ.filter (fun k : Fin n => e k = Edit.D) := by rw [hj]; simp
      rw [Function.update_self]; exact (Finset.mem_filter.mp hmem).2
    · rw [Function.update_of_ne hij]
      have hnotD : e i ≠ Edit.D := fun h => hij (Finset.mem_singleton.mp (by rw [← hj]; simp [h]))
      have hnotI : e i ≠ Edit.I := fun h => by
        have : 0 < kIns e := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
      cases he : e i <;> [exact absurd he hnotD; rfl; exact absurd he hnotI]
  · rintro ⟨j, rfl⟩
    constructor
    · unfold kDel
      have hfilt : Finset.univ.filter (fun i : Fin n => Function.update (fun _ => Edit.K) j Edit.D i = Edit.D) = {j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; simp [hij]
      rw [hfilt]; simp
    · unfold kIns
      have hfilt : Finset.univ.filter (fun i : Fin n => Function.update (fun _ => Edit.K) j Edit.D i = Edit.I) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; simp
      rw [hfilt]; simp

lemma kDel_zero_kIns_one_iff {n : ℕ} (e : Fin n → Edit) :
    (kDel e = 0 ∧ kIns e = 1) ↔ ∃ j : Fin n, e = Function.update (fun _ => Edit.K) j Edit.I := by
  constructor
  · rintro ⟨hD, hI⟩
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hI
    refine ⟨j, ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij
      have hmem : i ∈ Finset.univ.filter (fun k : Fin n => e k = Edit.I) := by rw [hj]; simp
      rw [Function.update_self]; exact (Finset.mem_filter.mp hmem).2
    · rw [Function.update_of_ne hij]
      have hnotI : e i ≠ Edit.I := fun h => hij (Finset.mem_singleton.mp (by rw [← hj]; simp [h]))
      have hnotD : e i ≠ Edit.D := fun h => by
        have : 0 < kDel e := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
      cases he : e i <;> [exact absurd he hnotD; rfl; exact absurd he hnotI]
  · rintro ⟨j, rfl⟩
    constructor
    · unfold kDel
      have hfilt : Finset.univ.filter (fun i : Fin n => Function.update (fun _ => Edit.K) j Edit.I i = Edit.D) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; simp
      rw [hfilt]; simp
    · unfold kIns
      have hfilt : Finset.univ.filter (fun i : Fin n => Function.update (fun _ => Edit.K) j Edit.I i = Edit.I) = {j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; simp [hij]
      rw [hfilt]; simp

lemma kDel_zero_kIns_zero_iff {n : ℕ} (e : Fin n → Edit) :
    (kDel e = 0 ∧ kIns e = 0) ↔ e = fun _ => Edit.K := by
  constructor
  · rintro ⟨hD, hI⟩
    ext i
    have hnotD : e i ≠ Edit.D := fun h => by
      have : 0 < kDel e := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      omega
    have hnotI : e i ≠ Edit.I := fun h => by
      have : 0 < kIns e := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      omega
    cases he : e i <;> [exact absurd he hnotD; rfl; exact absurd he hnotI]
  · rintro rfl; simp [kDel, kIns]

lemma kDel_one_kIns_one_iff {n : ℕ} (e : Fin n → Edit) :
    (kDel e = 1 ∧ kIns e = 1) ↔
      ∃ a b : Fin n, a ≠ b ∧ e = Function.update (Function.update (fun _ => Edit.K) a Edit.D) b Edit.I := by
  constructor
  · rintro ⟨hD, hI⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hD
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hI
    have ha_eq : e a = Edit.D :=
      (Finset.mem_filter.mp (show a ∈ Finset.univ.filter (fun j : Fin n => e j = Edit.D) by rw [ha]; simp)).2
    have hb_eq : e b = Edit.I :=
      (Finset.mem_filter.mp (show b ∈ Finset.univ.filter (fun j : Fin n => e j = Edit.I) by rw [hb]; simp)).2
    have hab : a ≠ b := fun h => by rw [h, hb_eq] at ha_eq; cases ha_eq
    refine ⟨a, b, hab, ?_⟩
    ext i
    by_cases hib : i = b
    · subst hib; simp [hb_eq]
    · rw [Function.update_of_ne hib]
      by_cases hia : i = a
      · subst hia; simp [ha_eq]
      · rw [Function.update_of_ne hia]
        have hnotD : e i ≠ Edit.D := fun h => hia (Finset.mem_singleton.mp (by rw [← ha]; simp [h]))
        have hnotI : e i ≠ Edit.I := fun h => hib (Finset.mem_singleton.mp (by rw [← hb]; simp [h]))
        cases he : e i <;> [exact absurd he hnotD; rfl; exact absurd he hnotI]
  · rintro ⟨a, b, hab, rfl⟩
    constructor
    · unfold kDel
      have hfilt : Finset.univ.filter (fun i : Fin n =>
          Function.update (Function.update (fun _ => Edit.K) a Edit.D) b Edit.I i = Edit.D) = {a} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hib : i = b
        · subst hib; simp [hab.symm]
        · rw [Function.update_of_ne hib]
          by_cases hia : i = a
          · subst hia; simp
          · rw [Function.update_of_ne hia]; simp [hia]
      rw [hfilt]; simp
    · unfold kIns
      have hfilt : Finset.univ.filter (fun i : Fin n =>
          Function.update (Function.update (fun _ => Edit.K) a Edit.D) b Edit.I i = Edit.I) = {b} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hib : i = b
        · subst hib; simp
        · rw [Function.update_of_ne hib]
          by_cases hia : i = a
          · subst hia; simp [hib]
          · rw [Function.update_of_ne hia]; simp [hib]
      rw [hfilt]; simp

/-- Helper: `idsOutList` only depends on `r` at positions where `e i = Edit.I`. -/
private lemma idsOutList_congr_repl {n : ℕ} (x : Fin n → Bool) (e : Fin n → Edit)
    (r1 r2 : Fin n → Bool × Bool) (hr : ∀ i : Fin n, e i = Edit.I → r1 i = r2 i) :
    idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r1) =
    idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r2) := by
  induction n with
  | zero => simp [idsOutList]
  | succ m ih =>
    simp only [List.ofFn_succ, idsOutList]
    have h0 : editOut (x 0) (e 0) (r1 0) = editOut (x 0) (e 0) (r2 0) := by
      cases he : e 0 with
      | D => rfl
      | K => rfl
      | I => simp [editOut, hr 0 he]
    rw [h0]; congr 1
    exact ih (fun i => x i.succ) (fun i => e i.succ) (fun i => r1 i.succ) (fun i => r2 i.succ)
      (fun i hi => hr i.succ hi)

/-- Per-edit-pattern conditional output probability `∑ r, replDist.pmf r * 1_{idsOutList x e r = y}`. -/
noncomputable def editOutProb {n : ℕ} (x : Fin n → Bool) (e : Fin n → Edit) (y : List Bool) : ℝ :=
  ∑ r : Fin n → Bool × Bool, (replDist n).pmf r *
    if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = y then 1 else 0

lemma editOutProb_nonneg {n : ℕ} (x : Fin n → Bool) (e : Fin n → Edit) (y : List Bool) :
    0 ≤ editOutProb x e y :=
  Finset.sum_nonneg (fun r _ => mul_nonneg ((replDist n).nonneg r) (by split_ifs <;> norm_num))

lemma editOutProb_eq_zero_of_len_ne {n : ℕ} (x : Fin n → Bool) (e : Fin n → Edit) (y : List Bool)
    (hne : ∑ j : Fin n, editLen (e j) ≠ y.length) :
    editOutProb x e y = 0 := by
  unfold editOutProb
  refine Finset.sum_eq_zero (fun r _ => ?_)
  have hne' : idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) ≠ y := fun h => by
    have hl := congrArg List.length h
    rw [idsOutList_length_eq_sum] at hl
    exact hne hl
  simp [hne']

lemma sum_editOutProb_eq_one {n : ℕ} (x : Fin n → Bool) (e : Fin n → Edit)
    (ℓ : Fin (2 * n + 1)) (hlen : ∑ j : Fin n, editLen (e j) = ℓ.val) :
    ∑ y : Fin ℓ.val → Bool, editOutProb x e (List.ofFn y) = 1 := by
  unfold editOutProb
  rw [Finset.sum_comm]
  have h1 : ∀ r : Fin n → Bool × Bool,
      (∑ y : Fin ℓ.val → Bool, (replDist n).pmf r *
        if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y then 1 else 0) =
      (replDist n).pmf r := by
    intro r
    rw [← Finset.mul_sum]
    have hlen' : (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)).length = ℓ.val := by
      rw [idsOutList_length_eq_sum]; exact hlen
    let y0 : Fin ℓ.val → Bool := fun i =>
      (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r))[i.val]'(by rw [hlen']; exact i.isLt)
    rw [Finset.sum_eq_single y0]
    · have hy0 : idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y0 := by
        rw [List.ext_getElem_iff]
        refine ⟨by rw [hlen', List.length_ofFn], fun i hi _ => ?_⟩
        rw [hlen'] at hi; rw [List.getElem_ofFn]
      simp only [hy0, ↓reduceIte, mul_one]
    · intro y _ hy
      have hne : idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) ≠ List.ofFn y := by
        intro heq; apply hy; ext i
        have := congrArg (fun l => l[i.val]?) heq
        rw [List.getElem?_eq_getElem (by rw [hlen']; exact i.isLt),
            List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), Option.some.injEq,
            List.getElem_ofFn] at this
        exact this.symm
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  exact (replDist n).sum_one

lemma idsProb_eq_sum_editOutProb {n : ℕ} (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi)
    (hp : pd + pi ≤ 1) (x : Fin n → Bool) (y : List Bool) :
    idsProb pd pi (List.ofFn x) y =
      ∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e y := by
  rw [idsProb_eq_sum_edit_repl pd pi n x y]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold editOutProb
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hr : (replDist n).pmf r = ((1 : ℝ) / 4) ^ n := by
    simp only [replDist, iidDist, ProbDist.uniform, Fintype.card_prod, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num; rw [one_div, inv_pow]
  rw [hr]

lemma editOutProb_allK {n : ℕ} (x : Fin n → Bool) (y : List Bool) :
    editOutProb x (fun _ => Edit.K) y = if List.ofFn x = y then 1 else 0 := by
  unfold editOutProb
  have hcongr : ∀ r : Fin n → Bool × Bool,
      idsOutList (List.ofFn x) (List.ofFn (fun _ : Fin n => Edit.K)) (List.ofFn r) = List.ofFn x := by
    intro r
    have h1 := idsOutList_congr_repl x (fun _ => Edit.K) r (fun _ => (false, false)) (fun i hi => by cases hi)
    rw [h1]
    clear h1 r
    induction n with
    | zero => simp [idsOutList]
    | succ m ih =>
      simp only [List.ofFn_succ, idsOutList, editOut, List.singleton_append]
      congr 1; exact ih (fun i => x i.succ)
  simp_rw [hcongr, ← Finset.sum_mul, (replDist n).sum_one, one_mul]

private lemma editOutProb_singleDel {n : ℕ} (x : Fin n → Bool) (j : Fin n) (y : List Bool) :
    editOutProb x (Function.update (fun _ => Edit.K) j Edit.D) y =
      if delOutList x j = y then 1 else 0 := by
  unfold editOutProb
  have hcongr : ∀ r : Fin n → Bool × Bool,
      idsOutList (List.ofFn x) (List.ofFn (Function.update (fun _ => Edit.K) j Edit.D)) (List.ofFn r) =
      delOutList x j := by
    intro r
    refine idsOutList_congr_repl x _ r (fun _ => (false, false)) (fun i hi => ?_)
    exfalso
    by_cases hij : i = j
    · subst hij; simp at hi
    · rw [Function.update_of_ne hij] at hi; cases hi
  simp_rw [hcongr, ← Finset.sum_mul, (replDist n).sum_one, one_mul]

private lemma replDist_coord_marginal {n : ℕ} (j : Fin n) (p : Bool × Bool) :
    (∑ r : Fin n → Bool × Bool, if r j = p then (replDist n).pmf r else 0) = 1 / 4 := by
  have hpmf : ∀ r : Fin n → Bool × Bool, (replDist n).pmf r = (1 / 4 : ℝ) ^ n := by
    intro r
    simp only [replDist, iidDist, ProbDist.uniform, Fintype.card_prod, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num; rw [one_div, inv_pow]
  simp_rw [hpmf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let e : (Fin n → Bool × Bool) ≃ (Bool × Bool) × (Fin (n - 1) → Bool × Bool) :=
    { toFun := fun r => (r j, fun i => if h : i.val < j.val then r ⟨i.val, by omega⟩ else r ⟨i.val + 1, by omega⟩)
      invFun := fun q i =>
        if h1 : i.val < j.val then q.2 ⟨i.val, by omega⟩
        else if h2 : i.val = j.val then q.1
        else q.2 ⟨i.val - 1, by omega⟩
      left_inv := fun r => by
        funext i; dsimp only
        by_cases h1 : i.val < j.val
        · simp [h1]
        · by_cases h2 : i.val = j.val
          · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact congrArg r (Fin.ext h2.symm)
          · simp only [h1, h2, ↓reduceDIte]
            have h3 : ¬ (i.val - 1 < j.val) := by omega
            simp only [h3, ↓reduceDIte]
            exact congrArg r (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨q0, q1⟩ => by
        refine Prod.ext (by dsimp only; simp) (by
          funext i; dsimp only
          by_cases h1 : i.val < j.val
          · simp [h1]
          · simp only [h1, ↓reduceDIte]
            have h2 : ¬ (i.val + 1 < j.val) := by omega
            have h3 : ¬ (i.val + 1 = j.val) := by omega
            simp only [h2, h3, ↓reduceDIte]
            exact congrArg q1 (Fin.ext (Nat.add_sub_cancel i.val 1))) }
  have hcard : (Finset.univ.filter (fun r : Fin n → Bool × Bool => r j = p)).card = 4 ^ (n - 1) := by
    have himg : Finset.univ.filter (fun r : Fin n → Bool × Bool => r j = p) =
        (Finset.univ : Finset (Fin (n - 1) → Bool × Bool)).image (fun z => e.symm (p, z)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hr; exact ⟨(e r).2, by rw [← hr]; exact e.symm_apply_apply r⟩
      · rintro ⟨z, rfl⟩; have := e.apply_symm_apply (p, z); exact congrArg Prod.fst this
    rw [himg, Finset.card_image_of_injective _ (fun z1 z2 h => by
      have := congrArg e h; simp at this; exact this)]
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_prod, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin]
  rw [hcard]; push_cast
  cases n with
  | zero => exact j.elim0
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    have : (4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    calc (4 : ℝ) ^ m * ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ))
        = ((4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) := by ring
      _ = 1 / 4 := by rw [this, one_mul]

lemma editOutProb_singleIns {n : ℕ} (x : Fin n → Bool) (j : Fin n) (y : List Bool) :
    editOutProb x (Function.update (fun _ => Edit.K) j Edit.I) y =
      (1 / 4 : ℝ) * ∑ p : Bool × Bool, if insOutList x j p.1 p.2 = y then 1 else 0 := by
  unfold editOutProb
  have hcongr : ∀ r : Fin n → Bool × Bool,
      idsOutList (List.ofFn x) (List.ofFn (Function.update (fun _ => Edit.K) j Edit.I)) (List.ofFn r) =
      insOutList x j (r j).1 (r j).2 := by
    intro r
    refine idsOutList_congr_repl x _ r (fun _ => (r j)) (fun i hi => ?_)
    by_cases hij : i = j
    · subst hij; rfl
    · rw [Function.update_of_ne hij] at hi; cases hi
  simp_rw [hcongr]
  have hpart : ∀ r : Fin n → Bool × Bool,
      ((replDist n).pmf r * if insOutList x j (r j).1 (r j).2 = y then 1 else 0) =
      ∑ p : Bool × Bool, (if r j = p then (replDist n).pmf r else 0) *
        (if insOutList x j p.1 p.2 = y then 1 else 0) := by
    intro r
    rw [Finset.sum_eq_single (r j)]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, replDist_coord_marginal j, ← Finset.mul_sum]

lemma editOutProb_delIns {n : ℕ} (x : Fin n → Bool) (a b : Fin n) (hab : a ≠ b) (y : List Bool) :
    editOutProb x (Function.update (Function.update (fun _ => Edit.K) a Edit.D) b Edit.I) y =
      (1 / 4 : ℝ) * ∑ p : Bool × Bool, if delInsOutList x a b p.1 p.2 = y then 1 else 0 := by
  unfold editOutProb
  have hcongr : ∀ r : Fin n → Bool × Bool,
      idsOutList (List.ofFn x)
        (List.ofFn (Function.update (Function.update (fun _ => Edit.K) a Edit.D) b Edit.I)) (List.ofFn r) =
      delInsOutList x a b (r b).1 (r b).2 := by
    intro r
    refine idsOutList_congr_repl x _ r (fun _ => r b) (fun i hi => ?_)
    by_cases hib : i = b
    · subst hib; rfl
    · rw [Function.update_of_ne hib] at hi
      by_cases hia : i = a
      · subst hia; simp at hi
      · rw [Function.update_of_ne hia] at hi; cases hi
  simp_rw [hcongr]
  have hpart : ∀ r : Fin n → Bool × Bool,
      ((replDist n).pmf r * if delInsOutList x a b (r b).1 (r b).2 = y then 1 else 0) =
      ∑ p : Bool × Bool, (if r b = p then (replDist n).pmf r else 0) *
        (if delInsOutList x a b p.1 p.2 = y then 1 else 0) := by
    intro r
    rw [Finset.sum_eq_single (r b)]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, replDist_coord_marginal b, ← Finset.mul_sum]

/-! ## Layer `n - 1` and Layer `n + 1` approximations -/

/-- Helper: TV distance between `channelJointDist P W1` and `channelJointDist P W2` is bounded by
`max_x tvDistance (W1 x) (W2 x)`. -/
lemma tvDistance_channelJoint_le {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W1 W2 : α → ProbDist β) {δ : ℝ} (hδ : ∀ a, tvDistance (W1 a) (W2 a) ≤ δ) :
    tvDistance (channelJointDist P W1) (channelJointDist P W2) ≤ δ := by
  change (1 / 2 : ℝ) * ∑ p : α × β, |(channelJointDist P W1).pmf p - (channelJointDist P W2).pmf p| ≤ δ
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : α, (1 / 2 : ℝ) * ∑ b : β, |P.pmf a * (W1 a).pmf b - P.pmf a * (W2 a).pmf b| =
      P.pmf a * tvDistance (W1 a) (W2 a) := by
    intro a
    have hterm : ∀ b : β, |P.pmf a * (W1 a).pmf b - P.pmf a * (W2 a).pmf b| =
        P.pmf a * |(W1 a).pmf b - (W2 a).pmf b| := by
      intro b; rw [← mul_sub, abs_mul, abs_of_nonneg (P.nonneg a)]
    simp_rw [hterm, ← Finset.mul_sum]; unfold tvDistance; ring
  calc (1 / 2 : ℝ) * ∑ a : α, ∑ b : β, |P.pmf a * (W1 a).pmf b - P.pmf a * (W2 a).pmf b|
      = ∑ a : α, P.pmf a * tvDistance (W1 a) (W2 a) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => hinner a)
    _ ≤ ∑ a : α, P.pmf a * δ := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hδ a) (P.nonneg a))
    _ = δ := by rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- Layer `n - 1` contribution is `n * t * d * D_n(P) + O(t^2)` uniformly over `P`. -/
lemma layer_sub_one_approx (n : ℕ) (hn : 2 ≤ n) (d i : ℝ) (hd : 0 ≤ d) (hi : 0 ≤ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t) (hsum : t * d + t * i ≤ 1 / 2)
      (P : ProbDist (Fin n → Bool)),
      |(if hpos : 0 < (lengthDist (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
            (mul_nonneg (le_of_lt ht) hi) (by linarith) n).pmf ⟨n - 1, by omega⟩ then
          (lengthDist (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
            (mul_nonneg (le_of_lt ht) hi) (by linarith) n).pmf ⟨n - 1, by omega⟩ *
          mutualInfo (channelJointDist P (layerChannel (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
            (mul_nonneg (le_of_lt ht) hi) (by linarith) n ⟨n - 1, by omega⟩ hpos))
        else 0) -
       (n : ℝ) * t * d * D_n n (by omega) P| ≤ C * t ^ 2 := by
  by_cases hd0 : d = 0
  · refine ⟨0, le_rfl, fun t ht hsum P => ?_⟩
    subst hd0
    have hL0 : (lengthDist (t * 0) (t * i) (by positivity) (by positivity) (by linarith) n).pmf ⟨n - 1, by omega⟩ = 0 := by
      rw [lengthDist_pmf_eq_sum_edit]
      refine Finset.sum_eq_zero (fun e _ => ?_)
      split_ifs with hlen
      · rw [editDist_pmf_eq]
        have hlen' := editLenSum_eq e
        dsimp only at hlen
        have hkD : 1 ≤ kDel e := by omega
        rw [mul_zero, zero_pow (by omega : kDel e ≠ 0), zero_mul, zero_mul]
      · rfl
    rw [dif_neg (by linarith)]; simp
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    set a : ℝ := d + i
    have ha_pos : 0 < a := by linarith
    set Ctail2 : ℝ := (3 : ℝ) ^ n * a ^ 2
    set Ctail3 : ℝ := (3 : ℝ) ^ n * a ^ 3
    set Ktv : ℝ := Ctail3 / ((n : ℝ) * d * (1 / 2 : ℝ) ^ (n - 1))
    set C1 : ℝ := (n : ℝ) * d * (n : ℝ) * a + Ctail2
    set C2 : ℝ := ((n : ℝ) * d + C1 / (2 * a)) * (2 * Ktv * (n : ℝ) / (2 * a) + 24 * Real.sqrt Ktv)
    refine ⟨C1 * (n : ℝ) + C2, by positivity, fun t ht hsum P => ?_⟩
    have hta : t * a ≤ 1 / 2 := by linarith
    have ht_le : t ≤ 1 / (2 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
    set pd := t * d
    set pi := t * i
    have hpd : 0 ≤ pd := by positivity
    have hpi : 0 ≤ pi := by positivity
    have hp : pd + pi ≤ 1 := by linarith
    set Ldist := lengthDist pd pi hpd hpi hp n
    set ℓ : Fin (2 * n + 1) := ⟨n - 1, by omega⟩
    set p_main : ℝ := (n : ℝ) * pd * (1 - pd - pi) ^ (n - 1)
    set Rtail := ∑ e : Fin n → Edit,
      if (∑ j : Fin n, editLen (e j) = n - 1) ∧ 3 ≤ kDel e + kIns e then
        (editDist pd pi hpd hpi hp n).pmf e
      else 0
    have hL_split : Ldist.pmf ℓ = p_main + Rtail := by
      rw [lengthDist_pmf_eq_sum_edit]
      have hpart : ∀ e : Fin n → Edit,
          (if ∑ j : Fin n, editLen (e j) = n - 1 then (editDist pd pi hpd hpi hp n).pmf e else 0) =
          (if kDel e = 1 ∧ kIns e = 0 then (editDist pd pi hpd hpi hp n).pmf e else 0) +
          (if (∑ j : Fin n, editLen (e j) = n - 1) ∧ 3 ≤ kDel e + kIns e then
            (editDist pd pi hpd hpi hp n).pmf e else 0) := by
        intro e
        have hlen := editLenSum_eq e
        by_cases h1 : ∑ j : Fin n, editLen (e j) = n - 1
        · by_cases hk : kIns e = 0
          · have hkD : kDel e = 1 := by omega
            have hnot3 : ¬ (3 ≤ kDel e + kIns e) := by omega
            simp [h1, hkD, hk, hnot3]
          · have h3 : 3 ≤ kDel e + kIns e := by omega
            have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 0) := fun ⟨_, hI⟩ => hk hI
            rw [if_pos h1, if_neg hnot1, if_pos ⟨h1, h3⟩, zero_add]
        · have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 0) := fun ⟨hD, hI⟩ => h1 (by omega)
          rw [if_neg h1, if_neg hnot1, if_neg (fun h => h1 h.1), add_zero]
      rw [Finset.sum_congr rfl (fun e _ => hpart e), Finset.sum_add_distrib]
      congr 1
      have hsingle : (∑ e : Fin n → Edit, if kDel e = 1 ∧ kIns e = 0 then (editDist pd pi hpd hpi hp n).pmf e else 0) =
          ∑ j : Fin n, (editDist pd pi hpd hpi hp n).pmf (Function.update (fun _ => Edit.K) j Edit.D) := by
        rw [← Finset.sum_filter]
        have hset : Finset.univ.filter (fun e : Fin n → Edit => kDel e = 1 ∧ kIns e = 0) =
            Finset.univ.image (fun j : Fin n => Function.update (fun _ => Edit.K) j Edit.D) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, kDel_one_kIns_zero_iff]
          exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
        rw [hset, Finset.sum_image]
        intro j1 _ j2 _ h
        by_contra hne
        have h1 := congrFun h j1
        dsimp only at h1
        rw [Function.update_self, Function.update_of_ne hne] at h1; cases h1
      rw [hsingle]
      have hterm : ∀ j : Fin n,
          (editDist pd pi hpd hpi hp n).pmf (Function.update (fun _ => Edit.K) j Edit.D) =
          pd * (1 - pd - pi) ^ (n - 1) := by
        intro j
        rw [editDist_pmf_eq]
        have h10 := (kDel_one_kIns_zero_iff (Function.update (fun _ => Edit.K) j Edit.D)).mpr ⟨j, rfl⟩
        rw [h10.1, h10.2]; simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [p_main]; ring
    have hRtail_nn : 0 ≤ Rtail := Finset.sum_nonneg (fun e _ => by
      split_ifs
      · exact (editDist _ _ _ _ _ _).nonneg e
      · exact le_rfl)
    have hRtail_le3 : Rtail ≤ Ctail3 * t ^ 3 := by
      calc Rtail
          ≤ ∑ e : Fin n → Edit, if 3 ≤ kDel e + kIns e then (editDist pd pi hpd hpi hp n).pmf e else 0 := by
            refine Finset.sum_le_sum (fun e _ => ?_)
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.2 h2
            · exact (editDist _ _ _ _ _ _).nonneg e
            · exact le_rfl
        _ ≤ (3 : ℝ) ^ n * (pd + pi) ^ 3 := editDist_tail_le pd pi hpd hpi hp 3
        _ = Ctail3 * t ^ 3 := by simp only [Ctail3, pd, pi, a]; ring
    have hRtail_le2 : Rtail ≤ Ctail2 * t ^ 2 := by
      calc Rtail ≤ Ctail3 * t ^ 3 := hRtail_le3
        _ = Ctail2 * (t * a) * t ^ 2 := by simp only [Ctail2, Ctail3]; ring
        _ ≤ Ctail2 * 1 * t ^ 2 := by nlinarith [show 0 ≤ Ctail2 * t ^ 2 by positivity]
        _ = Ctail2 * t ^ 2 := by ring
    have hL_lower : (n : ℝ) * pd * (1 / 2 : ℝ) ^ (n - 1) ≤ Ldist.pmf ℓ := by
      rw [hL_split]
      have hpow : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 - pd - pi) ^ (n - 1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) _
      have h1 : (n : ℝ) * pd * (1 / 2 : ℝ) ^ (n - 1) ≤ p_main :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith
    have hpos : 0 < Ldist.pmf ℓ := lt_of_lt_of_le (by positivity) hL_lower
    rw [dif_pos hpos]
    -- Bound `|Ldist.pmf ℓ - n * t * d| ≤ C1 * t^2`
    have hL_approx : |Ldist.pmf ℓ - (n : ℝ) * t * d| ≤ C1 * t ^ 2 := by
      rw [hL_split]
      have h1 : |p_main - (n : ℝ) * t * d| ≤ (n : ℝ) * d * (n : ℝ) * a * t ^ 2 := by
        have hsub : p_main - (n : ℝ) * t * d = (n : ℝ) * t * d * ((1 - (pd + pi)) ^ (n - 1) - 1) := by
          simp only [p_main, pd]; ring
        rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
        have hp1 := one_sub_pow_sub_one_abs (n - 1) (a := pd + pi) (by linarith) hp
        have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hpdpi : pd + pi = t * a := by simp only [pd, pi, a]; ring
        calc (n : ℝ) * t * d * |(1 - (pd + pi)) ^ (n - 1) - 1|
            ≤ (n : ℝ) * t * d * (((n - 1 : ℕ) : ℝ) * (pd + pi)) := mul_le_mul_of_nonneg_left hp1 (by positivity)
          _ ≤ (n : ℝ) * t * d * ((n : ℝ) * (t * a)) := by
              rw [hpdpi]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1 (by positivity)) (by positivity)
          _ = (n : ℝ) * d * (n : ℝ) * a * t ^ 2 := by ring
      calc |p_main + Rtail - (n : ℝ) * t * d|
          = |(p_main - (n : ℝ) * t * d) + Rtail| := by ring_nf
        _ ≤ |p_main - (n : ℝ) * t * d| + |Rtail| := abs_add_le _ _
        _ = |p_main - (n : ℝ) * t * d| + Rtail := by rw [abs_of_nonneg hRtail_nn]
        _ ≤ C1 * t ^ 2 := by simp only [C1]; nlinarith
    -- Bound TV distance between `layerChannel ℓ x` and `delChannel n x` by `Rtail / Ldist.pmf ℓ ≤ Ktv * t^2`
    have htv_x : ∀ x : Fin n → Bool,
        tvDistance (layerChannel pd pi hpd hpi hp n ℓ hpos x) (delChannel n (by omega) x) ≤ Ktv * t ^ 2 := by
      intro x
      -- Decompose `idsProb pd pi (List.ofFn x) (List.ofFn y) = p_main * (delChannel n x).pmf y + Rtail_xy`
      have hdecomp : ∀ y : Fin (n - 1) → Bool,
          idsProb pd pi (List.ofFn x) (List.ofFn y) =
            p_main * (delChannel n (by omega) x).pmf y +
            ∑ e : Fin n → Edit,
              if (∑ j : Fin n, editLen (e j) = n - 1) ∧ 3 ≤ kDel e + kIns e then
                (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
              else 0 := by
        intro y
        rw [idsProb_eq_sum_editOutProb pd pi hpd hpi hp]
        have hpart : ∀ e : Fin n → Edit,
            (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) =
            (if kDel e = 1 ∧ kIns e = 0 then (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) else 0) +
            (if (∑ j : Fin n, editLen (e j) = n - 1) ∧ 3 ≤ kDel e + kIns e then
              (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) else 0) := by
          intro e
          have hlen := editLenSum_eq e
          by_cases h1 : ∑ j : Fin n, editLen (e j) = n - 1
          · by_cases hk : kIns e = 0
            · have hkD : kDel e = 1 := by omega
              have hnot3 : ¬ (3 ≤ kDel e + kIns e) := by omega
              simp [h1, hkD, hk, hnot3]
            · have h3 : 3 ≤ kDel e + kIns e := by omega
              have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 0) := fun ⟨_, hI⟩ => hk hI
              rw [if_neg hnot1, if_pos ⟨h1, h3⟩, zero_add]
          · have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 0) := fun ⟨hD, hI⟩ => h1 (by omega)
            have h0 : editOutProb x e (List.ofFn y) = 0 :=
              editOutProb_eq_zero_of_len_ne x e (List.ofFn y) (by rw [List.length_ofFn]; exact h1)
            rw [h0, mul_zero, if_neg hnot1, if_neg (fun h => h1 h.1), add_zero]
        rw [Finset.sum_congr rfl (fun e _ => hpart e), Finset.sum_add_distrib]
        congr 1
        have hsingle : (∑ e : Fin n → Edit, if kDel e = 1 ∧ kIns e = 0 then
              (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) else 0) =
            ∑ j : Fin n, (editDist pd pi hpd hpi hp n).pmf (Function.update (fun _ => Edit.K) j Edit.D) *
              editOutProb x (Function.update (fun _ => Edit.K) j Edit.D) (List.ofFn y) := by
          rw [← Finset.sum_filter]
          have hset : Finset.univ.filter (fun e : Fin n → Edit => kDel e = 1 ∧ kIns e = 0) =
              Finset.univ.image (fun j : Fin n => Function.update (fun _ => Edit.K) j Edit.D) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, kDel_one_kIns_zero_iff]
            exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
          rw [hset, Finset.sum_image]
          intro j1 _ j2 _ h
          by_contra hne
          have h1 := congrFun h j1; dsimp only at h1
          rw [Function.update_self, Function.update_of_ne hne] at h1; cases h1
        rw [hsingle]
        simp_rw [editOutProb_singleDel]
        have hterm : ∀ j : Fin n,
            (editDist pd pi hpd hpi hp n).pmf (Function.update (fun _ => Edit.K) j Edit.D) =
            pd * (1 - pd - pi) ^ (n - 1) := by
          intro j
          rw [editDist_pmf_eq]
          have h10 := (kDel_one_kIns_zero_iff (Function.update (fun _ => Edit.K) j Edit.D)).mpr ⟨j, rfl⟩
          rw [h10.1, h10.2]; simp
        simp_rw [hterm, ← Finset.mul_sum]
        simp only [delChannel, p_main]
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp
      change (1 / 2 : ℝ) * ∑ y : Fin (n - 1) → Bool,
        |(layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y - (delChannel n (by omega) x).pmf y| ≤ Ktv * t ^ 2
      have hterm_le : ∀ y : Fin (n - 1) → Bool,
          |(layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y - (delChannel n (by omega) x).pmf y| ≤
          (Rtail / Ldist.pmf ℓ) * (delChannel n (by omega) x).pmf y +
          (∑ e : Fin n → Edit,
            if (∑ j : Fin n, editLen (e j) = n - 1) ∧ 3 ≤ kDel e + kIns e then
              (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
            else 0) / Ldist.pmf ℓ := by
        intro y
        simp only [layerChannel]
        rw [hdecomp y, add_div]
        set Rxy := ∑ e : Fin n → Edit,
          if (∑ j : Fin n, editLen (e j) = n - 1) ∧ 3 ≤ kDel e + kIns e then
            (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
          else 0
        have hRxy_nn : 0 ≤ Rxy := Finset.sum_nonneg (fun e _ => by
          split_ifs
          · exact mul_nonneg ((editDist _ _ _ _ _ _).nonneg e) (editOutProb_nonneg x e _)
          · exact le_rfl)
        have hdiff : p_main * (delChannel n (by omega) x).pmf y / Ldist.pmf ℓ + Rxy / Ldist.pmf ℓ -
              (delChannel n (by omega) x).pmf y =
            -(Rtail / Ldist.pmf ℓ) * (delChannel n (by omega) x).pmf y + Rxy / Ldist.pmf ℓ := by
          have hLne : Ldist.pmf ℓ ≠ 0 := ne_of_gt hpos
          rw [hL_split] at hLne ⊢; field_simp; ring
        rw [hdiff]
        calc |-(Rtail / Ldist.pmf ℓ) * (delChannel n (by omega) x).pmf y + Rxy / Ldist.pmf ℓ|
            ≤ |-(Rtail / Ldist.pmf ℓ) * (delChannel n (by omega) x).pmf y| + |Rxy / Ldist.pmf ℓ| := abs_add_le _ _
          _ = (Rtail / Ldist.pmf ℓ) * (delChannel n (by omega) x).pmf y + Rxy / Ldist.pmf ℓ := by
              rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hRtail_nn (le_of_lt hpos)),
                  abs_of_nonneg ((delChannel n (by omega) x).nonneg y),
                  abs_of_nonneg (div_nonneg hRxy_nn (le_of_lt hpos))]
      have hsum_Rxy : (∑ y : Fin (n - 1) → Bool, ∑ e : Fin n → Edit,
            if (∑ j : Fin n, editLen (e j) = n - 1) ∧ 3 ≤ kDel e + kIns e then
              (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
            else 0) = Rtail := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        split_ifs with h
        · rw [← Finset.mul_sum, sum_editOutProb_eq_one x e ℓ h.1, mul_one]
        · simp
      calc (1 / 2 : ℝ) * ∑ y : Fin (n - 1) → Bool,
            |(layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y - (delChannel n (by omega) x).pmf y|
          ≤ (1 / 2 : ℝ) * ∑ y : Fin (n - 1) → Bool,
              ((Rtail / Ldist.pmf ℓ) * (delChannel n (by omega) x).pmf y +
              (∑ e : Fin n → Edit,
                if (∑ j : Fin n, editLen (e j) = n - 1) ∧ 3 ≤ kDel e + kIns e then
                  (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
                else 0) / Ldist.pmf ℓ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => hterm_le y)) (by norm_num)
        _ = Rtail / Ldist.pmf ℓ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, (delChannel n (by omega) x).sum_one,
                mul_one, ← Finset.sum_div, hsum_Rxy]; ring
        _ ≤ (Ctail3 * t ^ 3) / ((n : ℝ) * pd * (1 / 2 : ℝ) ^ (n - 1)) :=
            div_le_div₀ (by positivity) hRtail_le3 (by positivity) hL_lower
        _ = Ktv * t ^ 2 := by
            simp only [Ktv, pd]
            have htne : t ≠ 0 := ne_of_gt ht
            have hden : (n : ℝ) * d * (1 / 2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
            field_simp
    -- Apply `mutualInfo_continuity` to bound `|I_P(X; Y | L = n - 1) - D_n(P)|`
    have htv_joint : tvDistance (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
        (channelJointDist P (delChannel n (by omega))) ≤ Ktv * t ^ 2 :=
      tvDistance_channelJoint_le P _ _ htv_x
    have hmi_diff : |mutualInfo (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)) -
        D_n n (by omega) P| ≤ (2 * Ktv * (n : ℝ) / (2 * a) + 24 * Real.sqrt Ktv) * t := by
      unfold D_n
      have hcont := mutualInfo_continuity
        (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
        (channelJointDist P (delChannel n (by omega)))
      set T := tvDistance (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
        (channelJointDist P (delChannel n (by omega)))
      have hT_nn : 0 ≤ T := by
        unfold T tvDistance; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have hT_le1 : T ≤ 1 := by
        -- TV distance ≤ 1
        unfold T tvDistance
        have hle : ∑ p, |(channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).pmf p -
            (channelJointDist P (delChannel n (by omega))).pmf p| ≤ 2 := by
          calc ∑ p, |(channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).pmf p -
                (channelJointDist P (delChannel n (by omega))).pmf p|
              ≤ ∑ p, ((channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).pmf p +
                (channelJointDist P (delChannel n (by omega))).pmf p) :=
                Finset.sum_le_sum (fun p _ => by
                  calc |(channelJointDist P _).pmf p - (channelJointDist P _).pmf p|
                      ≤ |(channelJointDist P _).pmf p| + |(channelJointDist P _).pmf p| := abs_sub _ _
                    _ = _ := by rw [abs_of_nonneg ((channelJointDist P _).nonneg p),
                                    abs_of_nonneg ((channelJointDist P _).nonneg p)])
            _ = 2 := by rw [Finset.sum_add_distrib, (channelJointDist P _).sum_one, (channelJointDist P _).sum_one]; norm_num
        linarith
      have hcard : Real.logb 2 (Fintype.card (Fin n → Bool) : ℝ) = (n : ℝ) := by
        simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [hcard] at hcont
      have hbin := binaryEntropy_le_six_sqrt (p := T / (1 + T)) (by positivity)
        (by rw [div_le_one (by linarith)]; linarith)
      have hsq : Real.sqrt (T / (1 + T)) ≤ Real.sqrt Ktv * t := by
        have h1 : T / (1 + T) ≤ Ktv * t ^ 2 := by
          calc T / (1 + T) ≤ T := div_le_self hT_nn (by linarith)
            _ ≤ Ktv * t ^ 2 := htv_joint
        calc Real.sqrt (T / (1 + T))
            ≤ Real.sqrt (Ktv * t ^ 2) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt Ktv * Real.sqrt (t ^ 2) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt Ktv * t := by rw [Real.sqrt_sq (le_of_lt ht)]
      have h1T : 1 + T ≤ 2 := by linarith
      have hterm1 : 2 * T * (n : ℝ) ≤ (2 * Ktv * (n : ℝ) / (2 * a)) * t := by
        calc 2 * T * (n : ℝ)
            ≤ 2 * (Ktv * t ^ 2) * (n : ℝ) := by nlinarith
          _ = (2 * Ktv * (n : ℝ)) * t * t := by ring
          _ ≤ (2 * Ktv * (n : ℝ)) * (1 / (2 * a)) * t := by
              have hnn : 0 ≤ 2 * Ktv * (n : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le hnn) (le_of_lt ht)
          _ = (2 * Ktv * (n : ℝ) / (2 * a)) * t := by ring
      have hterm2 : 2 * (1 + T) * binaryEntropy (T / (1 + T)) ≤ 24 * Real.sqrt Ktv * t := by
        calc 2 * (1 + T) * binaryEntropy (T / (1 + T))
            ≤ 2 * 2 * (6 * Real.sqrt (T / (1 + T))) := by
              have hnn : 0 ≤ binaryEntropy (T / (1 + T)) := by
                unfold binaryEntropy
                have h1 := negPLogP_nonneg (p := T / (1 + T)) (by rw [div_le_one (by linarith)]; linarith)
                have h2 := negPLogP_nonneg (p := 1 - T / (1 + T)) (by linarith [show 0 ≤ T / (1 + T) by positivity])
                linarith
              nlinarith
          _ ≤ 24 * (Real.sqrt Ktv * t) := by linarith
          _ = 24 * Real.sqrt Ktv * t := by ring
      linarith
    -- Combine `hL_approx` and `hmi_diff`!
    have hn0 : 0 < n := by omega
    have hDn_le : |D_n n hn0 P| ≤ (n : ℝ) := by
      unfold D_n
      have hnn := mutualInfo_nonneg (channelJointDist P (delChannel n hn0))
      have hle : mutualInfo (channelJointDist P (delChannel n hn0)) ≤ (n : ℝ) := by
        rw [mutualInfo_channelJoint]
        have hcond_nn : 0 ≤ ∑ x : Fin n → Bool, P.pmf x * shannonEntropy (delChannel n hn0 x) :=
          Finset.sum_nonneg (fun x _ => mul_nonneg (P.nonneg x) (shannonEntropy_nonneg _))
        have hcard := shannonEntropy_le_log2_card (channelJointDist P (delChannel n hn0)).snd
        rw [log2_eq_logb] at hcard
        simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcard
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hcard
        have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        linarith
      rw [abs_of_nonneg hnn]; exact hle
    have hL_le : Ldist.pmf ℓ ≤ ((n : ℝ) * d + C1 / (2 * a)) * t := by
      have h1 : Ldist.pmf ℓ ≤ (n : ℝ) * t * d + C1 * t ^ 2 := by
        have := (abs_le.mp hL_approx).2; linarith
      calc Ldist.pmf ℓ ≤ (n : ℝ) * t * d + C1 * t * t := by linarith
        _ ≤ (n : ℝ) * t * d + C1 * (1 / (2 * a)) * t := by
            have hnn : 0 ≤ C1 := by positivity
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le hnn) (le_of_lt ht)
            linarith
        _ = ((n : ℝ) * d + C1 / (2 * a)) * t := by ring
    set MI_layer := mutualInfo (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
    set MI_del := D_n n hn0 P
    calc |Ldist.pmf ℓ * MI_layer - (n : ℝ) * t * d * MI_del|
        = |(Ldist.pmf ℓ - (n : ℝ) * t * d) * MI_del + Ldist.pmf ℓ * (MI_layer - MI_del)| := by ring_nf
      _ ≤ |(Ldist.pmf ℓ - (n : ℝ) * t * d) * MI_del| + |Ldist.pmf ℓ * (MI_layer - MI_del)| := abs_add_le _ _
      _ = |Ldist.pmf ℓ - (n : ℝ) * t * d| * |MI_del| + Ldist.pmf ℓ * |MI_layer - MI_del| := by
          rw [abs_mul, abs_mul, abs_of_pos hpos]
      _ ≤ (C1 * t ^ 2) * (n : ℝ) +
          (((n : ℝ) * d + C1 / (2 * a)) * t) * ((2 * Ktv * (n : ℝ) / (2 * a) + 24 * Real.sqrt Ktv) * t) := by
          have hmul1 : |Ldist.pmf ℓ - (n : ℝ) * t * d| * |MI_del| ≤ (C1 * t ^ 2) * (n : ℝ) :=
            mul_le_mul hL_approx hDn_le (abs_nonneg _) (by positivity)
          have hmul2 : Ldist.pmf ℓ * |MI_layer - MI_del| ≤
              (((n : ℝ) * d + C1 / (2 * a)) * t) * ((2 * Ktv * (n : ℝ) / (2 * a) + 24 * Real.sqrt Ktv) * t) :=
            mul_le_mul hL_le hmi_diff (abs_nonneg _) (by positivity)
          linarith
      _ = (C1 * (n : ℝ) + C2) * t ^ 2 := by simp only [C2]; ring

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
