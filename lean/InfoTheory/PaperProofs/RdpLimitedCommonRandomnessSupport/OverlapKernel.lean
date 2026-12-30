import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteCore
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.Mathlib

/-!
# Overlap-Kernel Converse for Unnormalized Block Total Variation (`thm:tv`)

Exact finite-alphabet formalization of the four-property overlap indicator `E ∈ Bool`
used in the converse of Theorem 4 (`thm:tv`), plus the exact TV-mixing achievability bound:
- For any finite-alphabet joint law `J` on `α × L × β` with `X - L - Y`, `P_X = P`,
  and `τ := TV(P, P_Y) < 1`, define `P(E = false | Y = y) := min(1, P(y) / P_Y(y))`
  (conditionally independent of `(X, L)` given `Y`). Then:
  1. `P(E = false) = 1 - τ` and `P(E = true) = τ`.
  2. `X - L - Y` holds conditionally given `E = false`, and (when `τ > 0`) given `E = true`.
  3. Pointwise domination `P_{Y | E = false} ≤ (1 - τ)⁻¹ P`, `P_{X | E = false} ≤ (1 - τ)⁻¹ P`,
     and `P_{X | E = true} ≤ τ⁻¹ P` (when `τ > 0`), yielding exact KL bounds:
     - `D(P_{Y | E = false} ‖ P) ≤ log₂(1 / (1 - τ))`
     - `D(P_{X | E = false} ‖ P) ≤ log₂(1 / (1 - τ))`
     - `D(P_{X | E = true} ‖ P) ≤ log₂(1 / τ)` (for `τ > 0`).
  4. `tv_mixture_achievability`: mixing `Q₀` (`TV(P, Q₀) ≤ ε`) and `Q₁` at weight `t ∈ [0, 1]`
     yields `TV(P, (1 - t) Q₀ + t Q₁) ≤ (1 - t) ε + t`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

private lemma probDist_ext_ok {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

private lemma probDist_map_pmf_ok {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = ∑ a : α, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map; dsimp only
  try exact Finset.sum_congr rfl fun a _ => by by_cases h : f a = b <;> simp [h]

private lemma klDivergence_eq_sum_ok {α : Type*} [Fintype α] (P Q : ProbDist α) :
    klDivergence P Q = ∑ a : α, P.pmf a * log2 (P.pmf a / Q.pmf a) := by
  unfold klDivergence
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · have h0 : P.pmf a = 0 := le_antisymm h (P.nonneg a); simp [h0]
  · rfl

/-- Elementary identity `∑_y min(P(y), Q(y)) = 1 - TV(P, Q)` for finite distributions. -/
lemma sum_min_eq_one_sub_tv {α : Type*} [Fintype α] (P Q : ProbDist α) :
    ∑ y : α, min (P.pmf y) (Q.pmf y) = 1 - tvDistance P Q := by
  have hpoint : ∀ y : α, min (P.pmf y) (Q.pmf y) =
      (P.pmf y + Q.pmf y - |P.pmf y - Q.pmf y|) / 2 := fun y => by
    rcases le_total (P.pmf y) (Q.pmf y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [hpoint, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    P.sum_one, Q.sum_one]
  unfold tvDistance; ring

/-- Overlap acceptance probability `α(y) := min(1, P(y) / Q(y))` (0 when `Q(y) = 0`). -/
noncomputable def overlapProb {α : Type*} [Fintype α] (P Q : ProbDist α) (y : α) : ℝ :=
  if Q.pmf y = 0 then 0 else min 1 (P.pmf y / Q.pmf y)

lemma overlapProb_mem_Icc {α : Type*} [Fintype α] (P Q : ProbDist α) (y : α) :
    overlapProb P Q y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold overlapProb; split_ifs with h
  · exact ⟨le_rfl, by norm_num⟩
  · have hQ : 0 < Q.pmf y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm h)
    exact ⟨le_min (by norm_num) (div_nonneg (P.nonneg y) hQ.le), min_le_left _ _⟩

lemma overlapProb_mul_pmf {α : Type*} [Fintype α] (P Q : ProbDist α) (y : α) :
    Q.pmf y * overlapProb P Q y = min (P.pmf y) (Q.pmf y) := by
  unfold overlapProb; split_ifs with h
  · rw [h, zero_mul, min_eq_right (P.nonneg y)]
  · have hQ : 0 < Q.pmf y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm h)
    rw [mul_min_of_nonneg _ _ hQ.le, mul_one, mul_div_cancel₀ _ h, min_comm]

/-- Joint law on `(α × L × α) × Bool` attaching the binary overlap indicator `E`
conditionally independent of `(X, L)` given `Y` (`E = false` is the good overlap event). -/
noncomputable def attachOverlap {α L : Type*} [Fintype α] [Fintype L]
    (J : ProbDist (α × L × α)) (P : ProbDist α) : ProbDist ((α × L × α) × Bool) :=
  let PY := J.map (fun t => t.2.2)
  { pmf := fun ⟨t, e⟩ => J.pmf t * (if e then 1 - overlapProb P PY t.2.2 else overlapProb P PY t.2.2)
    nonneg := fun ⟨t, e⟩ => mul_nonneg (J.nonneg t) (by
      have hm := overlapProb_mem_Icc P PY t.2.2
      cases e <;> simp <;> linarith [hm.1, hm.2])
    sum_one := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      calc ∑ t : α × L × α, (J.pmf t * (1 - overlapProb P PY t.2.2) + J.pmf t * overlapProb P PY t.2.2)
          = ∑ t : α × L × α, J.pmf t := Finset.sum_congr rfl fun t _ => by ring
        _ = 1 := J.sum_one }

/-- KL bound under pointwise domination `Q(a) ≤ C · P(a)` (`C > 0`): `D(Q ‖ P) ≤ log₂ C`. -/
lemma klDivergence_le_log2_of_dom {α : Type*} [Fintype α] (Q P : ProbDist α) {C : ℝ}
    (hC : 0 < C) (hdom : ∀ a, Q.pmf a ≤ C * P.pmf a) :
    klDivergence Q P ≤ log2 C := by
  rw [klDivergence_eq_sum_ok]
  calc ∑ a : α, Q.pmf a * log2 (Q.pmf a / P.pmf a)
      ≤ ∑ a : α, Q.pmf a * log2 C := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hQ : 0 < Q.pmf a
        · apply mul_le_mul_of_nonneg_left _ hQ.le
          have hP : 0 < P.pmf a := by
            by_contra hnp
            have h0 : P.pmf a = 0 := le_antisymm (not_lt.mp hnp) (P.nonneg a)
            have := hdom a; rw [h0, mul_zero] at this; linarith
          unfold log2
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (div_pos hQ hP) ((div_le_iff₀ hP).mpr (hdom a)))
            (Real.log_pos one_lt_two).le
        · have h0 : Q.pmf a = 0 := le_antisymm (not_lt.mp hQ) (Q.nonneg a)
          simp [h0]
    _ = log2 C := by rw [← Finset.sum_mul, Q.sum_one, one_mul]

/-- **Theorem 4(i) (`thm:tv`, overlap-kernel properties 1, 2, 3):**
Given a finite-alphabet joint law `J` on `α × L × α` with `X - L - Y`, `P_X = P`,
and `τ := TV(P, P_Y) < 1`, the conditioned law `Q₀ := P_{· | E = false}` satisfies:
1. `P(E = false) = 1 - τ > 0` and `P(E = true) = τ`,
2. `X - L - Y` holds under `Q₀`,
3. `D(Q₀,X ‖ P) ≤ log₂(1 / (1 - τ))` and `D(Q₀,Y ‖ P) ≤ log₂(1 / (1 - τ))`,
4. Whenever `τ > 0`, `Q₁ := P_{· | E = true}` also satisfies `X - L - Y` and
   `D(Q₁,X ‖ P) ≤ log₂(1 / τ)`. -/
theorem overlap_kernel_properties {α L : Type*} [Fintype α] [Fintype L]
    (J : ProbDist (α × L × α)) (P : ProbDist α)
    (hX : J.map (fun t => t.1) = P)
    (hMC : IsMarkovChain J)
    (hτ : tvDistance P (J.map (fun t => t.2.2)) < 1) :
    let PY := J.map (fun t => t.2.2)
    let τ := tvDistance P PY
    let JE := attachOverlap J P
    let p0 := (JE.map Prod.snd).pmf false
    let p1 := (JE.map Prod.snd).pmf true
    p0 = 1 - τ ∧ p1 = τ ∧
    (∃ (Q0 : ProbDist (α × L × α)),
      (∀ t, Q0.pmf t = JE.pmf (t, false) / (1 - τ)) ∧
      IsMarkovChain Q0 ∧
      klDivergence (Q0.map (fun t => t.1)) P ≤ log2 (1 / (1 - τ)) ∧
      klDivergence (Q0.map (fun t => t.2.2)) P ≤ log2 (1 / (1 - τ))) ∧
    (0 < τ → ∃ (Q1 : ProbDist (α × L × α)),
      (∀ t, Q1.pmf t = JE.pmf (t, true) / τ) ∧
      IsMarkovChain Q1 ∧
      klDivergence (Q1.map (fun t => t.1)) P ≤ log2 (1 / τ)) := by
  intro PY τ JE p0 p1
  have h1mτ_pos : 0 < 1 - τ := by linarith
  have hp0_eq : p0 = 1 - τ := by
    trans ∑ t : α × L × α, J.pmf t * overlapProb P PY t.2.2
    · change (JE.map Prod.snd).pmf false = _
      rw [probDist_map_pmf_ok, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => by
        rw [Fintype.sum_bool]; simp [JE, attachOverlap, PY]
    · calc ∑ t : α × L × α, J.pmf t * overlapProb P PY t.2.2
          = ∑ y : α, (∑ x : α, ∑ l : L, J.pmf (x, l, y)) * overlapProb P PY y := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type, Finset.sum_mul]
            trans ∑ x : α, ∑ y : α, ∑ l : L, J.pmf (x, l, y) * overlapProb P PY y
            · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
            · rw [Finset.sum_comm]
        _ = ∑ y : α, PY.pmf y * overlapProb P PY y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            rw [show PY.pmf y = ∑ t : α × L × α, if t.2.2 = y then J.pmf t else 0 from
              probDist_map_pmf_ok J (fun t => t.2.2) y]
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by simp
        _ = ∑ y : α, min (P.pmf y) (PY.pmf y) := Finset.sum_congr rfl fun y _ => overlapProb_mul_pmf P PY y
        _ = 1 - τ := sum_min_eq_one_sub_tv P PY
  have hp1_eq : p1 = τ := by
    have hs := (JE.map Prod.snd).sum_one
    rw [Fintype.sum_bool] at hs
    change p1 + p0 = 1 at hs; linarith
  -- Factorization helper from `X - L - Y`
  let QX := J.map (fun t => (t.1, t.2.1))
  let QY := J.map (fun t => (t.2.2, t.2.1))
  have hJ_fact : ∀ x y : α, ∀ l : L,
      J.pmf (x, l, y) = if QY.snd.pmf l = 0 then 0 else QX.pmf (x, l) * QY.pmf (y, l) / QY.snd.pmf l := by
    intro x y l
    let Q := J.map (fun t => (t.1, t.2.2, t.2.1))
    have hci := (condMutualInfo_eq_zero_iff Q).mp hMC
    have hQpmf : Q.pmf (x, y, l) = J.pmf (x, l, y) := by
      unfold Q; rw [probDist_map_pmf_ok, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro l' _ hne; exact Finset.sum_eq_zero fun y' _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun y' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hxz : Q.map (fun t => (t.1, t.2.2)) = QX := by unfold Q QX; rw [map_comp_eq]; congr 1
    have hyz : Q.map (fun t => (t.2.1, t.2.2)) = QY := by unfold Q QY; rw [map_comp_eq]; congr 1
    have hz : Q.map (fun t => t.2.2) = QY.snd := by
      apply probDist_ext_ok; intro l'
      rw [probDist_map_pmf_ok]
      change _ = ∑ y' : α, QY.pmf (y', l')
      rw [← hyz]
      simp_rw [probDist_map_pmf_ok]
      rw [Finset.sum_comm]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ =>
        Finset.sum_congr rfl fun l'' _ => ?_
      by_cases hl : l'' = l' <;> simp [hl]
    have := congrArg (fun d => d.pmf (x, y, l)) hci
    rw [hQpmf] at this
    change J.pmf (x, l, y) = if (Q.map (fun t => t.2.2)).pmf l = 0 then 0 else
      (Q.map (fun t => (t.1, t.2.2))).pmf (x, l) * (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, l) /
      (Q.map (fun t => t.2.2)).pmf l at this
    rwa [hxz, hyz, hz] at this
  -- Generic Markov chain preservation when multiplying by a function `w(y) ≥ 0`
  have hmc_reweight : ∀ (w : α → ℝ) (hw : ∀ y, 0 ≤ w y) (Z : ℝ) (hZ : 0 < Z)
      (hsum : ∑ t : α × L × α, J.pmf t * w t.2.2 = Z),
      IsMarkovChain
        { pmf := fun t => J.pmf t * w t.2.2 / Z
          nonneg := fun t => div_nonneg (mul_nonneg (J.nonneg t) (hw t.2.2)) hZ.le
          sum_one := by rw [← Finset.sum_div, hsum, div_self (ne_of_gt hZ)] } := by
    intro w hw Z hZ hsum
    let R : ProbDist (α × L × α) :=
      { pmf := fun t => J.pmf t * w t.2.2 / Z
        nonneg := fun t => div_nonneg (mul_nonneg (J.nonneg t) (hw t.2.2)) hZ.le
        sum_one := by rw [← Finset.sum_div, hsum, div_self (ne_of_gt hZ)] }
    change IsMarkovChain R
    unfold IsMarkovChain
    rw [condMutualInfo_eq_zero_iff]
    let QR := R.map (fun t => (t.1, t.2.2, t.2.1))
    apply probDist_ext_ok; rintro ⟨x, y, l⟩
    have hQR_pmf : ∀ x' y' l', QR.pmf (x', y', l') = R.pmf (x', l', y') := by
      intro x' y' l'
      unfold QR; rw [probDist_map_pmf_ok, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single l']
        · rw [Finset.sum_eq_single y']
          · simp
          · intro y'' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro l'' _ hne; exact Finset.sum_eq_zero fun y'' _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x'' _ hne; exact Finset.sum_eq_zero fun l'' _ => Finset.sum_eq_zero fun y'' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_xz : (QR.map (fun t => (t.1, t.2.2))).pmf (x, l) = ∑ y' : α, R.pmf (x, l, y') := by
      rw [probDist_map_pmf_ok, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, hQR_pmf]
      rw [Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun y' _ => by simp
      · intro x' _ hne; exact Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun l' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_yz : (QR.map (fun t => (t.2.1, t.2.2))).pmf (y, l) = ∑ x' : α, R.pmf (x', l, y) := by
      rw [probDist_map_pmf_ok, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, hQR_pmf]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne; exact Finset.sum_eq_zero fun l' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_z : (QR.map (fun t => t.2.2)).pmf l = ∑ x' : α, ∑ y' : α, R.pmf (x', l, y') := by
      rw [probDist_map_pmf_ok, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, hQR_pmf]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by simp
    have hsum_x_QX : ∑ x' : α, QX.pmf (x', l) = QY.snd.pmf l := by
      have h1 : QX.snd = QY.snd := by
        apply probDist_ext_ok; intro l'
        change ∑ x' : α, QX.pmf (x', l') = ∑ y' : α, QY.pmf (y', l')
        have hx' : ∑ x' : α, QX.pmf (x', l') = ∑ t : α × L × α, if t.2.1 = l' then J.pmf t else 0 := by
          unfold QX; simp_rw [probDist_map_pmf_ok]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by
            by_cases h : t.2.1 = l' <;> simp [h]
        have hy' : ∑ y' : α, QY.pmf (y', l') = ∑ t : α × L × α, if t.2.1 = l' then J.pmf t else 0 := by
          unfold QY; simp_rw [probDist_map_pmf_ok]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by
            by_cases h : t.2.1 = l' <;> simp [h]
        rw [hx', hy']
      exact congrArg (fun d => d.pmf l) h1
    rw [hQR_pmf]
    change R.pmf (x, l, y) = if (QR.map (fun t => t.2.2)).pmf l = 0 then 0 else
      (QR.map (fun t => (t.1, t.2.2))).pmf (x, l) * (QR.map (fun t => (t.2.1, t.2.2))).pmf (y, l) /
      (QR.map (fun t => t.2.2)).pmf l
    rw [hR_xz, hR_yz, hR_z]
    dsimp only [R]
    by_cases hl : QY.snd.pmf l = 0
    · simp [hJ_fact, hl]
    · set S := ∑ y' : α, QY.pmf (y', l) * w y'
      have hxz_eq : ∑ y' : α, J.pmf (x, l, y') * w y' / Z = QX.pmf (x, l) * S / (QY.snd.pmf l * Z) := by
        simp_rw [hJ_fact, ite_eq_right hl]
        dsimp only [S]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun y' _ => by ring
      have hyz_eq : ∑ x' : α, J.pmf (x', l, y) * w y / Z = QY.pmf (y, l) * w y / Z := by
        simp_rw [hJ_fact, ite_eq_right hl]
        rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, hsum_x_QX]
        field_simp
      have hz_eq : ∑ x' : α, ∑ y' : α, J.pmf (x', l, y') * w y' / Z = S / Z := by
        have hstep : ∀ x' : α, ∑ y' : α, J.pmf (x', l, y') * w y' / Z =
            QX.pmf (x', l) * S / (QY.snd.pmf l * Z) := fun x' => by
          simp_rw [hJ_fact, ite_eq_right hl]
          dsimp only [S]
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun y' _ => by ring
        simp_rw [hstep, ← Finset.sum_div, ← Finset.sum_mul, hsum_x_QX]
        field_simp
      rw [hxz_eq, hyz_eq, hz_eq, hJ_fact, ite_eq_right hl]
      by_cases hS : S = 0
      · have hqy_w0 : QY.pmf (y, l) * w y = 0 :=
          le_antisymm
            ((Finset.single_le_sum (fun y' _ => mul_nonneg (QY.nonneg (y', l)) (hw y')) (Finset.mem_univ y)).trans hS.le)
            (mul_nonneg (QY.nonneg (y, l)) (hw y))
        simp only [hS, zero_div, ite_true]
        calc QX.pmf (x, l) * QY.pmf (y, l) / QY.snd.pmf l * w y / Z
            = QX.pmf (x, l) * (QY.pmf (y, l) * w y) / (QY.snd.pmf l * Z) := by ring
          _ = 0 := by rw [hqy_w0]; ring
      · have hSZ : S / Z ≠ 0 := div_ne_zero hS (ne_of_gt hZ)
        rw [ite_eq_right hSZ]
        field_simp
  -- Instantiate Q₀
  have hQ0_sum : ∑ t : α × L × α, J.pmf t * overlapProb P PY t.2.2 = 1 - τ := by
    have : p0 = ∑ t : α × L × α, J.pmf t * overlapProb P PY t.2.2 := by
      change (JE.map Prod.snd).pmf false = _
      rw [probDist_map_pmf_ok, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => by
        rw [Fintype.sum_bool]; simp [JE, attachOverlap, PY]
    linarith
  let Q0 : ProbDist (α × L × α) :=
    { pmf := fun t => J.pmf t * overlapProb P PY t.2.2 / (1 - τ)
      nonneg := fun t => div_nonneg (mul_nonneg (J.nonneg t) (overlapProb_mem_Icc P PY t.2.2).1) h1mτ_pos.le
      sum_one := by rw [← Finset.sum_div, hQ0_sum, div_self (ne_of_gt h1mτ_pos)] }
  have hQ0_mc : IsMarkovChain Q0 :=
    hmc_reweight (overlapProb P PY) (fun y => (overlapProb_mem_Icc P PY y).1) (1 - τ) h1mτ_pos hQ0_sum
  have hQ0_kl_x : klDivergence (Q0.map (fun t => t.1)) P ≤ log2 (1 / (1 - τ)) := by
    refine klDivergence_le_log2_of_dom _ _ (by positivity) fun x => ?_
    calc (Q0.map (fun t => t.1)).pmf x
        = ∑ t : α × L × α, if t.1 = x then J.pmf t * overlapProb P PY t.2.2 / (1 - τ) else 0 :=
          probDist_map_pmf_ok Q0 (fun t => t.1) x
      _ ≤ ∑ t : α × L × α, if t.1 = x then J.pmf t / (1 - τ) else 0 :=
          Finset.sum_le_sum fun t _ => by
            split_ifs
            · exact div_le_div_of_nonneg_right
                (mul_le_of_le_one_right (J.nonneg t) (overlapProb_mem_Icc P PY t.2.2).2) h1mτ_pos.le
            · exact le_rfl
      _ = (1 / (1 - τ)) * (J.map (fun t => t.1)).pmf x := by
          rw [probDist_map_pmf_ok, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      _ = (1 / (1 - τ)) * P.pmf x := by rw [hX]
  have hQ0_kl_y : klDivergence (Q0.map (fun t => t.2.2)) P ≤ log2 (1 / (1 - τ)) := by
    refine klDivergence_le_log2_of_dom _ _ (by positivity) fun y => ?_
    have hQy_eq : (Q0.map (fun t => t.2.2)).pmf y = min (P.pmf y) (PY.pmf y) / (1 - τ) := by
      calc (Q0.map (fun t => t.2.2)).pmf y
          = (∑ t : α × L × α, if t.2.2 = y then J.pmf t else 0) * overlapProb P PY y / (1 - τ) := by
            rw [probDist_map_pmf_ok, Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun t _ => by
              by_cases h : t.2.2 = y
              · simp [Q0, h]
              · simp [h]
        _ = PY.pmf y * overlapProb P PY y / (1 - τ) := by rw [← probDist_map_pmf_ok]
        _ = min (P.pmf y) (PY.pmf y) / (1 - τ) := by rw [overlapProb_mul_pmf]
    rw [hQy_eq]
    calc min (P.pmf y) (PY.pmf y) / (1 - τ)
        ≤ P.pmf y / (1 - τ) := div_le_div_of_nonneg_right (min_le_left _ _) h1mτ_pos.le
      _ = (1 / (1 - τ)) * P.pmf y := by ring
  refine ⟨hp0_eq, hp1_eq, ⟨Q0, fun t => rfl, hQ0_mc, hQ0_kl_x, hQ0_kl_y⟩, ?_⟩
  intro hτ_pos
  have hQ1_sum : ∑ t : α × L × α, J.pmf t * (1 - overlapProb P PY t.2.2) = τ := by
    have : ∑ t : α × L × α, J.pmf t * (1 - overlapProb P PY t.2.2) =
        ∑ t : α × L × α, J.pmf t - ∑ t : α × L × α, J.pmf t * overlapProb P PY t.2.2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [this, J.sum_one, hQ0_sum]; ring
  let Q1 : ProbDist (α × L × α) :=
    { pmf := fun t => J.pmf t * (1 - overlapProb P PY t.2.2) / τ
      nonneg := fun t => div_nonneg (mul_nonneg (J.nonneg t) (by linarith [(overlapProb_mem_Icc P PY t.2.2).2])) hτ_pos.le
      sum_one := by rw [← Finset.sum_div, hQ1_sum, div_self (ne_of_gt hτ_pos)] }
  have hQ1_mc : IsMarkovChain Q1 :=
    hmc_reweight (fun y => 1 - overlapProb P PY y)
      (fun y => by linarith [(overlapProb_mem_Icc P PY y).2]) τ hτ_pos hQ1_sum
  have hQ1_kl_x : klDivergence (Q1.map (fun t => t.1)) P ≤ log2 (1 / τ) := by
    refine klDivergence_le_log2_of_dom _ _ (by positivity) fun x => ?_
    calc (Q1.map (fun t => t.1)).pmf x
        = ∑ t : α × L × α, if t.1 = x then J.pmf t * (1 - overlapProb P PY t.2.2) / τ else 0 :=
          probDist_map_pmf_ok Q1 (fun t => t.1) x
      _ ≤ ∑ t : α × L × α, if t.1 = x then J.pmf t / τ else 0 :=
          Finset.sum_le_sum fun t _ => by
            split_ifs
            · exact div_le_div_of_nonneg_right
                (mul_le_of_le_one_right (J.nonneg t) (by linarith [(overlapProb_mem_Icc P PY t.2.2).1])) hτ_pos.le
            · exact le_rfl
      _ = (1 / τ) * (J.map (fun t => t.1)).pmf x := by
          rw [probDist_map_pmf_ok, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      _ = (1 / τ) * P.pmf x := by rw [hX]
  exact ⟨Q1, fun t => rfl, hQ1_mc, hQ1_kl_x⟩

/-- **Theorem 4 (`thm:tv`, TV-mixing achievability bound):**
For any `t ∈ [0, 1]` and distributions `P, Q₀, Q₁` on a finite alphabet,
the mixture `M := (1 - t) Q₀ + t Q₁` satisfies `TV(P, M) ≤ (1 - t) TV(P, Q₀) + t`. -/
theorem tv_mixture_achievability {α : Type*} [Fintype α] (P Q0 Q1 : ProbDist α)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let M : ProbDist α :=
      { pmf := fun a => (1 - t) * Q0.pmf a + t * Q1.pmf a
        nonneg := fun a => add_nonneg (mul_nonneg (by linarith) (Q0.nonneg a)) (mul_nonneg ht0 (Q1.nonneg a))
        sum_one := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Q0.sum_one, Q1.sum_one]; ring }
    tvDistance P M ≤ (1 - t) * tvDistance P Q0 + t := by
  intro M
  have htv_Q1 : tvDistance P Q1 ≤ 1 := by
    unfold tvDistance
    have h1 : ∑ a : α, |P.pmf a - Q1.pmf a| ≤ ∑ a : α, (P.pmf a + Q1.pmf a) :=
      Finset.sum_le_sum fun a _ => by
        calc |P.pmf a - Q1.pmf a| ≤ |P.pmf a| + |Q1.pmf a| := abs_sub _ _
          _ = P.pmf a + Q1.pmf a := by rw [abs_of_nonneg (P.nonneg a), abs_of_nonneg (Q1.nonneg a)]
    rw [Finset.sum_add_distrib, P.sum_one, Q1.sum_one] at h1; linarith
  have hconv : tvDistance P M ≤ (1 - t) * tvDistance P Q0 + t * tvDistance P Q1 := by
    unfold tvDistance
    have htri : ∀ a : α, |P.pmf a - M.pmf a| ≤
        (1 - t) * |P.pmf a - Q0.pmf a| + t * |P.pmf a - Q1.pmf a| := fun a => by
      have : P.pmf a - M.pmf a = (1 - t) * (P.pmf a - Q0.pmf a) + t * (P.pmf a - Q1.pmf a) := by
        dsimp only [M]; ring
      rw [this]
      calc |(1 - t) * (P.pmf a - Q0.pmf a) + t * (P.pmf a - Q1.pmf a)|
          ≤ |(1 - t) * (P.pmf a - Q0.pmf a)| + |t * (P.pmf a - Q1.pmf a)| := abs_add_le _ _
        _ = (1 - t) * |P.pmf a - Q0.pmf a| + t * |P.pmf a - Q1.pmf a| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => htri a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    linarith
  nlinarith

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
