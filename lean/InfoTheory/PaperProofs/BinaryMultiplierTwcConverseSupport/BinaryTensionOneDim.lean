import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.HwClosedFormAndDual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# One-Dimensional Gibbs–Hölder & Log-Concavity Engine for Theorem 1

Proves Steps 2 and 3 of Theorem 1 (`thm:binary_tension`) in `paper/binary-multiplier-twc-converse/main.tex`:
For any `θ, φ ∈ (0, 1)` and any strictly positive `2 × 2` matrix `C : Bool × Bool → ℝ`, the tilted
entropy functional (in nats)
`J(p) = H_nat(p) - θ H_nat(p_A) - φ H_nat(p_D) + ∑_{i,j} p_{ij} ln C_{ij}`
has at most two global maximizers on `ProbDist (Bool × Bool)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

/-! ### Shannon Entropy in Nats and Gibbs's Inequality -/

/-- Shannon entropy in nats: `H_nat(P) = (ln 2) * shannonEntropy P = ∑ a, Real.negMulLog (P.pmf a)`. -/
noncomputable def shannonEntropyNat {α : Type*} [Fintype α] (P : ProbDist α) : ℝ :=
  ∑ a : α, Real.negMulLog (P.pmf a)

lemma shannonEntropyNat_eq {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropyNat P = Real.log 2 * shannonEntropy P := by
  unfold shannonEntropyNat shannonEntropy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [negPLogP_eq_div_log2, max_eq_left (P.nonneg a)]
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hl2]

/-- Gibbs's inequality in nats for nonnegative weights `w` with positive sum `Z = ∑ w > 0`,
assuming `∀ a, P.pmf a > 0 → w a > 0`:
`H_nat(P) + ∑_{P a > 0} P a * ln(w a) ≤ ln(∑ w)`, with equality iff `∀ a, P a = w a / Z`. -/
lemma gibbs_nat_le {α : Type*} [Fintype α] (P : ProbDist α) (w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hZ : 0 < ∑ a, w a) (hac : ∀ a, 0 < P.pmf a → 0 < w a) :
    shannonEntropyNat P + ∑ a, (if P.pmf a = 0 then 0 else P.pmf a * Real.log (w a)) ≤
      Real.log (∑ a, w a) := by
  set Z := ∑ a, w a
  have hterm : ∀ a, Real.negMulLog (P.pmf a) +
      (if P.pmf a = 0 then 0 else P.pmf a * Real.log (w a)) - P.pmf a * Real.log Z ≤
      w a / Z - P.pmf a := by
    intro a
    by_cases hp : P.pmf a = 0
    · simp only [hp, Real.negMulLog_zero, ↓reduceIte, zero_mul, add_zero, sub_zero]
      exact div_nonneg (hw0 a) hZ.le
    · have hp_pos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hp)
      have hw_pos : 0 < w a := hac a hp_pos
      simp only [hp, ↓reduceIte, Real.negMulLog]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hw_pos (mul_pos hp_pos hZ))
      rw [Real.log_div hw_pos.ne' (mul_pos hp_pos hZ).ne', Real.log_mul hp_pos.ne' hZ.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hrhs : P.pmf a * (w a / (P.pmf a * Z) - 1) = w a / Z - P.pmf a := by
        field_simp [hp_pos.ne', hZ.ne']
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul,
    ← Finset.sum_div] at hsum
  change (∑ a, Real.negMulLog (P.pmf a)) + (∑ a, if P.pmf a = 0 then 0 else P.pmf a * Real.log (w a)) -
    Real.log Z ≤ Z / Z - 1 at hsum
  rw [div_self hZ.ne', sub_self] at hsum
  unfold shannonEntropyNat
  change (∑ a, Real.negMulLog (P.pmf a)) + _ ≤ Real.log Z
  linarith

/-- Equality case of Gibbs's inequality in nats. -/
lemma gibbs_nat_eq_iff {α : Type*} [Fintype α] (P : ProbDist α) (w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hZ : 0 < ∑ a, w a) (hac : ∀ a, 0 < P.pmf a → 0 < w a) :
    shannonEntropyNat P + ∑ a, (if P.pmf a = 0 then 0 else P.pmf a * Real.log (w a)) =
      Real.log (∑ a, w a) ↔ ∀ a, P.pmf a = w a / ∑ b, w b := by
  set Z := ∑ a, w a
  constructor
  · intro heq
    have hterm_le : ∀ a, 0 ≤ (w a / Z - P.pmf a) -
        (Real.negMulLog (P.pmf a) + (if P.pmf a = 0 then 0 else P.pmf a * Real.log (w a)) -
          P.pmf a * Real.log Z) := by
      intro a
      by_cases hp : P.pmf a = 0
      · simp only [hp, Real.negMulLog_zero, ↓reduceIte, zero_mul, add_zero, sub_zero]
        exact div_nonneg (hw0 a) hZ.le
      · have hp_pos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hp)
        have hw_pos : 0 < w a := hac a hp_pos
        simp only [hp, ↓reduceIte, Real.negMulLog]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hw_pos (mul_pos hp_pos hZ))
        rw [Real.log_div hw_pos.ne' (mul_pos hp_pos hZ).ne', Real.log_mul hp_pos.ne' hZ.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have hrhs : P.pmf a * (w a / (P.pmf a * Z) - 1) = w a / Z - P.pmf a := by
          field_simp [hp_pos.ne', hZ.ne']
        linarith
    have hsum0 : ∑ a : α, ((w a / Z - P.pmf a) -
        (Real.negMulLog (P.pmf a) + (if P.pmf a = 0 then 0 else P.pmf a * Real.log (w a)) -
          P.pmf a * Real.log Z)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one,
        one_mul, ← Finset.sum_div]
      change Z / Z - 1 - ((∑ a, Real.negMulLog (P.pmf a)) +
        (∑ a, if P.pmf a = 0 then 0 else P.pmf a * Real.log (w a)) - Real.log Z) = 0
      rw [div_self hZ.ne', sub_self]
      unfold shannonEntropyNat at heq
      change (∑ a, Real.negMulLog (P.pmf a)) + _ = Real.log Z at heq
      linarith
    intro a
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm_le b)).mp hsum0 a (Finset.mem_univ a)
    by_cases hp : P.pmf a = 0
    · simp only [hp, Real.negMulLog_zero, ↓reduceIte, zero_mul, add_zero, sub_zero] at ha0
      rw [hp]
      change 0 = w a / Z
      linarith
    · have hp_pos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hp)
      have hw_pos : 0 < w a := hac a hp_pos
      simp only [hp, ↓reduceIte, Real.negMulLog] at ha0
      have hlog_eq : Real.log (w a / (P.pmf a * Z)) = w a / (P.pmf a * Z) - 1 := by
        rw [Real.log_div hw_pos.ne' (mul_pos hp_pos hZ).ne', Real.log_mul hp_pos.ne' hZ.ne']
        have hrhs : P.pmf a * (w a / (P.pmf a * Z) - 1) = w a / Z - P.pmf a := by
          field_simp [hp_pos.ne', hZ.ne']
        have hmul : P.pmf a * (Real.log (w a) - (Real.log (P.pmf a) + Real.log Z)) =
            P.pmf a * (w a / (P.pmf a * Z) - 1) := by linarith
        exact mul_left_cancel₀ hp_pos.ne' hmul
      have hratio : w a / (P.pmf a * Z) = 1 := by
        by_contra hne
        exact (Real.log_lt_sub_one_of_pos (div_pos hw_pos (mul_pos hp_pos hZ)) hne).ne hlog_eq
      rw [div_eq_iff (mul_pos hp_pos hZ).ne', one_mul] at hratio
      rw [eq_div_iff hZ.ne']; linarith
  · intro hall
    have hsum : ∑ a : α, (Real.negMulLog (P.pmf a) +
        (if P.pmf a = 0 then 0 else P.pmf a * Real.log (w a))) =
        ∑ a : α, P.pmf a * Real.log Z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hp : P.pmf a = 0
      · simp [hp]
      · have hp_pos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hp)
        have hw_pos : 0 < w a := hac a hp_pos
        simp only [hp, ↓reduceIte, Real.negMulLog]
        rw [hall a, Real.log_div hw_pos.ne' hZ.ne']
        rw [← hall a]
        ring
    unfold shannonEntropyNat
    rw [← Finset.sum_add_distrib, hsum, ← Finset.sum_mul, P.sum_one, one_mul]

/-! ### Tilted Functional `J_nat` and Gibbs–Hölder Reduction -/

/-- Tilted entropy functional in nats:
`J_nat θ φ C p = H_nat(p) - θ H_nat(p_A) - φ H_nat(p_D) + ∑_{i,j} p_{ij} ln C_{ij}`. -/
noncomputable def J_nat (θ φ : ℝ) (C : Bool × Bool → ℝ) (p : ProbDist (Bool × Bool)) : ℝ :=
  shannonEntropyNat p - θ * shannonEntropyNat p.fst - φ * shannonEntropyNat p.snd +
    ∑ x : Bool × Bool, p.pmf x * Real.log (C x)

/-- Two-variable objective `Φ(r, s) = ∑_{i,j} C_{ij} r_i^θ s_j^φ`. -/
noncomputable def Phi_rs (θ φ : ℝ) (C : Bool × Bool → ℝ) (r s : ProbDist Bool) : ℝ :=
  ∑ x : Bool × Bool, C x * (r.pmf x.1) ^ θ * (s.pmf x.2) ^ φ

lemma Phi_rs_pos {θ φ : ℝ} (hθ : 0 < θ) (hφ : 0 < φ) {C : Bool × Bool → ℝ}
    (hC : ∀ x, 0 < C x) (r s : ProbDist Bool) : 0 < Phi_rs θ φ C r s := by
  have hr : ∃ i, 0 < r.pmf i := by
    by_contra hall; push_neg at hall
    have h0 : ∑ i : Bool, r.pmf i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (r.nonneg i)
    linarith [r.sum_one]
  have hs : ∃ j, 0 < s.pmf j := by
    by_contra hall; push_neg at hall
    have h0 : ∑ j : Bool, s.pmf j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (s.nonneg j)
    linarith [s.sum_one]
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hs
  unfold Phi_rs
  refine Finset.sum_pos' (fun x _ => ?_) ⟨(i, j), Finset.mem_univ _, ?_⟩
  · exact mul_nonneg (mul_nonneg (hC x).le (Real.rpow_nonneg (r.nonneg x.1) θ))
      (Real.rpow_nonneg (s.nonneg x.2) φ)
  · exact mul_pos (mul_pos (hC (i, j)) (Real.rpow_pos_of_pos hi θ)) (Real.rpow_pos_of_pos hj φ)

/-- Induced Gibbs distribution `p(r, s)` with `p_{ij} = C_{ij} r_i^θ s_j^φ / Φ(r, s)`. -/
noncomputable def gibbsDist {θ φ : ℝ} (hθ : 0 < θ) (hφ : 0 < φ) {C : Bool × Bool → ℝ}
    (hC : ∀ x, 0 < C x) (r s : ProbDist Bool) : ProbDist (Bool × Bool) where
  pmf := fun x => C x * (r.pmf x.1) ^ θ * (s.pmf x.2) ^ φ / Phi_rs θ φ C r s
  nonneg := fun x => div_nonneg
    (mul_nonneg (mul_nonneg (hC x).le (Real.rpow_nonneg (r.nonneg x.1) θ))
      (Real.rpow_nonneg (s.nonneg x.2) φ))
    (Phi_rs_pos hθ hφ hC r s).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (Phi_rs_pos hθ hφ hC r s).ne'

/-- Key upper bound: `J_nat θ φ C p ≤ ln Φ(p.fst, p.snd)`, with equality iff
`p = gibbsDist hθ hφ hC p.fst p.snd`. -/
lemma J_nat_le_log_Phi {θ φ : ℝ} (hθ : 0 < θ) (hφ : 0 < φ) {C : Bool × Bool → ℝ}
    (hC : ∀ x, 0 < C x) (p : ProbDist (Bool × Bool)) :
    J_nat θ φ C p ≤ Real.log (Phi_rs θ φ C p.fst p.snd) := by
  let w : Bool × Bool → ℝ := fun x => C x * (p.fst.pmf x.1) ^ θ * (p.snd.pmf x.2) ^ φ
  have hw0 : ∀ x, 0 ≤ w x := fun x =>
    mul_nonneg (mul_nonneg (hC x).le (Real.rpow_nonneg (p.fst.nonneg x.1) θ))
      (Real.rpow_nonneg (p.snd.nonneg x.2) φ)
  have hZ : 0 < ∑ x, w x := Phi_rs_pos hθ hφ hC p.fst p.snd
  have hac : ∀ x, 0 < p.pmf x → 0 < w x := by
    intro ⟨i, j⟩ hp
    have hi : 0 < p.fst.pmf i := lt_of_lt_of_le hp (pmf_le_fst p i j)
    have hj : 0 < p.snd.pmf j := lt_of_lt_of_le hp (pmf_le_snd p i j)
    exact mul_pos (mul_pos (hC (i, j)) (Real.rpow_pos_of_pos hi θ)) (Real.rpow_pos_of_pos hj φ)
  have hgibbs := gibbs_nat_le p w hw0 hZ hac
  -- Show LHS of `hgibbs` equals `J_nat θ φ C p`
  have hlhs : shannonEntropyNat p + ∑ x, (if p.pmf x = 0 then 0 else p.pmf x * Real.log (w x)) =
      J_nat θ φ C p := by
    have hsplit : ∑ x : Bool × Bool, (if p.pmf x = 0 then 0 else p.pmf x * Real.log (w x)) =
        (∑ x : Bool × Bool, p.pmf x * Real.log (C x)) +
        θ * (∑ x : Bool × Bool, if p.fst.pmf x.1 = 0 then 0 else p.pmf x * Real.log (p.fst.pmf x.1)) +
        φ * (∑ x : Bool × Bool, if p.snd.pmf x.2 = 0 then 0 else p.pmf x * Real.log (p.snd.pmf x.2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      by_cases hp : p.pmf (i, j) = 0
      · simp [hp]
      · have hp_pos : 0 < p.pmf (i, j) := lt_of_le_of_ne (p.nonneg (i, j)) (Ne.symm hp)
        have hi : 0 < p.fst.pmf i := lt_of_lt_of_le hp_pos (pmf_le_fst p i j)
        have hj : 0 < p.snd.pmf j := lt_of_lt_of_le hp_pos (pmf_le_snd p i j)
        simp only [hp, hi.ne', hj.ne', ↓reduceIte, w]
        rw [Real.log_mul (mul_pos (hC (i, j)) (Real.rpow_pos_of_pos hi θ)).ne'
            (Real.rpow_pos_of_pos hj φ).ne',
          Real.log_mul (hC (i, j)).ne' (Real.rpow_pos_of_pos hi θ).ne',
          Real.log_rpow hi, Real.log_rpow hj]
        ring
    have hfst_sum : ∑ x : Bool × Bool,
        (if p.fst.pmf x.1 = 0 then 0 else p.pmf x * Real.log (p.fst.pmf x.1)) =
        -shannonEntropyNat p.fst := by
      rw [Fintype.sum_prod_type]
      unfold shannonEntropyNat
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : p.fst.pmf i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, ← Finset.sum_mul]
        change p.fst.pmf i * Real.log (p.fst.pmf i) = -Real.negMulLog (p.fst.pmf i)
        unfold Real.negMulLog; ring
    have hsnd_sum : ∑ x : Bool × Bool,
        (if p.snd.pmf x.2 = 0 then 0 else p.pmf x * Real.log (p.snd.pmf x.2)) =
        -shannonEntropyNat p.snd := by
      rw [Fintype.sum_prod_type_right]
      unfold shannonEntropyNat
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : p.snd.pmf j = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte, ← Finset.sum_mul]
        change p.snd.pmf j * Real.log (p.snd.pmf j) = -Real.negMulLog (p.snd.pmf j)
        unfold Real.negMulLog; ring
    rw [hsplit, hfst_sum, hsnd_sum]
    unfold J_nat; ring
  rw [← hlhs]
  exact hgibbs

/-- Key lower bound: `Real.log (Phi_rs θ φ C r s) ≤ J_nat θ φ C (gibbsDist hθ hφ hC r s)`. -/
lemma log_Phi_le_J_nat_gibbs {θ φ : ℝ} (hθ : 0 < θ) (hφ : 0 < φ) {C : Bool × Bool → ℝ}
    (hC : ∀ x, 0 < C x) (r s : ProbDist Bool) :
    Real.log (Phi_rs θ φ C r s) ≤ J_nat θ φ C (gibbsDist hθ hφ hC r s) := by
  set p := gibbsDist hθ hφ hC r s
  let w : Bool × Bool → ℝ := fun x => C x * (r.pmf x.1) ^ θ * (s.pmf x.2) ^ φ
  have hw0 : ∀ x, 0 ≤ w x := fun x =>
    mul_nonneg (mul_nonneg (hC x).le (Real.rpow_nonneg (r.nonneg x.1) θ))
      (Real.rpow_nonneg (s.nonneg x.2) φ)
  have hZ : 0 < ∑ x, w x := Phi_rs_pos hθ hφ hC r s
  have hac : ∀ x, 0 < p.pmf x → 0 < w x := by
    intro x hp
    have hpeq : p.pmf x = w x / ∑ y, w y := rfl
    rw [hpeq, div_pos_iff_of_pos_right hZ] at hp
    exact hp
  have heq : shannonEntropyNat p + ∑ x, (if p.pmf x = 0 then 0 else p.pmf x * Real.log (w x)) =
      Real.log (Phi_rs θ φ C r s) :=
    (gibbs_nat_eq_iff p w hw0 hZ hac).mpr (fun _ => rfl)
  -- Also `-H_nat(p.fst) ≥ ∑ p_{i+} ln r_i` and `-H_nat(p.snd) ≥ ∑ p_{+j} ln s_j` by Gibbs!
  have hr_ac : ∀ i, 0 < p.fst.pmf i → 0 < r.pmf i := by
    intro i hi
    by_contra h0
    have hr0 : r.pmf i = 0 := le_antisymm (not_lt.mp h0) (r.nonneg i)
    have hp0 : p.fst.pmf i = 0 := by
      simp only [ProbDist.fst, p, gibbsDist, hr0, Real.zero_rpow hθ.ne', mul_zero, zero_mul,
        zero_div, Finset.sum_const_zero]
    linarith
  have hs_ac : ∀ j, 0 < p.snd.pmf j → 0 < s.pmf j := by
    intro j hj
    by_contra h0
    have hs0 : s.pmf j = 0 := le_antisymm (not_lt.mp h0) (s.nonneg j)
    have hp0 : p.snd.pmf j = 0 := by
      simp only [ProbDist.snd, p, gibbsDist, hs0, Real.zero_rpow hφ.ne', mul_zero, zero_div,
        Finset.sum_const_zero]
    linarith
  have hr_gibbs := gibbs_nat_le p.fst r.pmf r.nonneg (by rw [r.sum_one]; exact one_pos) hr_ac
  have hs_gibbs := gibbs_nat_le p.snd s.pmf s.nonneg (by rw [s.sum_one]; exact one_pos) hs_ac
  rw [r.sum_one, Real.log_one] at hr_gibbs
  rw [s.sum_one, Real.log_one] at hs_gibbs
  -- Expand `∑ x, if p x = 0 then 0 else p x * log (w x)`
  have hsplit : ∑ x : Bool × Bool, (if p.pmf x = 0 then 0 else p.pmf x * Real.log (w x)) =
      (∑ x : Bool × Bool, p.pmf x * Real.log (C x)) +
      θ * (∑ i : Bool, if p.fst.pmf i = 0 then 0 else p.fst.pmf i * Real.log (r.pmf i)) +
      φ * (∑ j : Bool, if p.snd.pmf j = 0 then 0 else p.snd.pmf j * Real.log (s.pmf j)) := by
    have hr_sum : ∑ x : Bool × Bool, (if p.pmf x = 0 then 0 else p.pmf x * Real.log (r.pmf x.1)) =
        ∑ i : Bool, if p.fst.pmf i = 0 then 0 else p.fst.pmf i * Real.log (r.pmf i) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : p.fst.pmf i = 0
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hp0 : p.pmf (i, j) = 0 := le_antisymm (by linarith [pmf_le_fst p i j]) (p.nonneg (i, j))
        simp [hp0]
      · simp only [hi, ↓reduceIte]
        have heq_j : ∀ j, (if p.pmf (i, j) = 0 then 0 else p.pmf (i, j) * Real.log (r.pmf i)) =
            p.pmf (i, j) * Real.log (r.pmf i) := fun j => by
          by_cases hp : p.pmf (i, j) = 0 <;> simp [hp]
        simp_rw [heq_j, ← Finset.sum_mul]; rfl
    have hs_sum : ∑ x : Bool × Bool, (if p.pmf x = 0 then 0 else p.pmf x * Real.log (s.pmf x.2)) =
        ∑ j : Bool, if p.snd.pmf j = 0 then 0 else p.snd.pmf j * Real.log (s.pmf j) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : p.snd.pmf j = 0
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hp0 : p.pmf (i, j) = 0 := le_antisymm (by linarith [pmf_le_snd p i j]) (p.nonneg (i, j))
        simp [hp0]
      · simp only [hj, ↓reduceIte]
        have heq_i : ∀ i, (if p.pmf (i, j) = 0 then 0 else p.pmf (i, j) * Real.log (s.pmf j)) =
            p.pmf (i, j) * Real.log (s.pmf j) := fun i => by
          by_cases hp : p.pmf (i, j) = 0 <;> simp [hp]
        simp_rw [heq_i, ← Finset.sum_mul]; rfl
    rw [← hr_sum, ← hs_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
    by_cases hp : p.pmf (i, j) = 0
    · simp [hp]
    · have hp_pos : 0 < p.pmf (i, j) := lt_of_le_of_ne (p.nonneg (i, j)) (Ne.symm hp)
      have hri : 0 < r.pmf i := hr_ac i (lt_of_lt_of_le hp_pos (pmf_le_fst p i j))
      have hsj : 0 < s.pmf j := hs_ac j (lt_of_lt_of_le hp_pos (pmf_le_snd p i j))
      simp only [hp, ↓reduceIte, w]
      rw [Real.log_mul (mul_pos (hC (i, j)) (Real.rpow_pos_of_pos hri θ)).ne'
          (Real.rpow_pos_of_pos hsj φ).ne',
        Real.log_mul (hC (i, j)).ne' (Real.rpow_pos_of_pos hri θ).ne',
        Real.log_rpow hri, Real.log_rpow hsj]
      ring
  unfold J_nat
  nlinarith

/-- Any global maximizer `p` of `J_nat θ φ C` is determined as `gibbsDist hθ hφ hC p.fst p.snd`
and its marginals `(p.fst, p.snd)` globally maximize `Phi_rs θ φ C`. -/
lemma J_nat_maximizer_eq_gibbs {θ φ : ℝ} (hθ : 0 < θ) (hφ : 0 < φ) {C : Bool × Bool → ℝ}
    (hC : ∀ x, 0 < C x) {p : ProbDist (Bool × Bool)}
    (hmax : ∀ q : ProbDist (Bool × Bool), J_nat θ φ C q ≤ J_nat θ φ C p) :
    p = gibbsDist hθ hφ hC p.fst p.snd ∧
      ∀ r s : ProbDist Bool, Phi_rs θ φ C r s ≤ Phi_rs θ φ C p.fst p.snd := by
  have hPhi_max : ∀ r s : ProbDist Bool, Phi_rs θ φ C r s ≤ Phi_rs θ φ C p.fst p.snd := by
    intro r s
    have hlog : Real.log (Phi_rs θ φ C r s) ≤ Real.log (Phi_rs θ φ C p.fst p.snd) :=
      (log_Phi_le_J_nat_gibbs hθ hφ hC r s).trans
        ((hmax (gibbsDist hθ hφ hC r s)).trans (J_nat_le_log_Phi hθ hφ hC p))
    exact (Real.log_le_log_iff (Phi_rs_pos hθ hφ hC r s) (Phi_rs_pos hθ hφ hC p.fst p.snd)).mp hlog
  refine ⟨?_, hPhi_max⟩
  have hJ_eq : J_nat θ φ C p = Real.log (Phi_rs θ φ C p.fst p.snd) :=
    le_antisymm (J_nat_le_log_Phi hθ hφ hC p)
      ((log_Phi_le_J_nat_gibbs hθ hφ hC p.fst p.snd).trans (hmax _))
  -- Apply `gibbs_nat_eq_iff` to `p` and `w x = C x * p.fst(x.1)^θ * p.snd(x.2)^φ`
  let w : Bool × Bool → ℝ := fun x => C x * (p.fst.pmf x.1) ^ θ * (p.snd.pmf x.2) ^ φ
  have hw0 : ∀ x, 0 ≤ w x := fun x =>
    mul_nonneg (mul_nonneg (hC x).le (Real.rpow_nonneg (p.fst.nonneg x.1) θ))
      (Real.rpow_nonneg (p.snd.nonneg x.2) φ)
  have hZ : 0 < ∑ x, w x := Phi_rs_pos hθ hφ hC p.fst p.snd
  have hac : ∀ x, 0 < p.pmf x → 0 < w x := fun ⟨i, j⟩ hp =>
    mul_pos (mul_pos (hC (i, j)) (Real.rpow_pos_of_pos (lt_of_lt_of_le hp (pmf_le_fst p i j)) θ))
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hp (pmf_le_snd p i j)) φ)
  have hlhs : shannonEntropyNat p + ∑ x, (if p.pmf x = 0 then 0 else p.pmf x * Real.log (w x)) =
      Real.log (∑ x, w x) := by
    change shannonEntropyNat p + _ = Real.log (Phi_rs θ φ C p.fst p.snd)
    rw [← hJ_eq]
    -- Same identity as in `J_nat_le_log_Phi`
    have hsplit : ∑ x : Bool × Bool, (if p.pmf x = 0 then 0 else p.pmf x * Real.log (w x)) =
        (∑ x : Bool × Bool, p.pmf x * Real.log (C x)) -
        θ * shannonEntropyNat p.fst - φ * shannonEntropyNat p.snd := by
      have hf : ∑ x : Bool × Bool, (if p.fst.pmf x.1 = 0 then 0 else p.pmf x * Real.log (p.fst.pmf x.1)) =
          -shannonEntropyNat p.fst := by
        rw [Fintype.sum_prod_type]; unfold shannonEntropyNat; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : p.fst.pmf i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte, ← Finset.sum_mul]
          change p.fst.pmf i * Real.log (p.fst.pmf i) = -Real.negMulLog (p.fst.pmf i)
          unfold Real.negMulLog; ring
      have hs : ∑ x : Bool × Bool, (if p.snd.pmf x.2 = 0 then 0 else p.pmf x * Real.log (p.snd.pmf x.2)) =
          -shannonEntropyNat p.snd := by
        rw [Fintype.sum_prod_type_right]; unfold shannonEntropyNat; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : p.snd.pmf j = 0
        · simp [hj]
        · simp only [hj, ↓reduceIte, ← Finset.sum_mul]
          change p.snd.pmf j * Real.log (p.snd.pmf j) = -Real.negMulLog (p.snd.pmf j)
          unfold Real.negMulLog; ring
      have heq' : (∑ x : Bool × Bool, p.pmf x * Real.log (C x)) -
          θ * shannonEntropyNat p.fst - φ * shannonEntropyNat p.snd =
          (∑ x : Bool × Bool, p.pmf x * Real.log (C x)) +
          θ * (∑ x : Bool × Bool, if p.fst.pmf x.1 = 0 then 0 else p.pmf x * Real.log (p.fst.pmf x.1)) +
          φ * (∑ x : Bool × Bool, if p.snd.pmf x.2 = 0 then 0 else p.pmf x * Real.log (p.snd.pmf x.2)) := by
        rw [hf, hs]; ring
      rw [heq', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      by_cases hp : p.pmf (i, j) = 0
      · simp [hp]
      · have hp_pos : 0 < p.pmf (i, j) := lt_of_le_of_ne (p.nonneg (i, j)) (Ne.symm hp)
        have hi : 0 < p.fst.pmf i := lt_of_lt_of_le hp_pos (pmf_le_fst p i j)
        have hj : 0 < p.snd.pmf j := lt_of_lt_of_le hp_pos (pmf_le_snd p i j)
        simp only [hp, hi.ne', hj.ne', ↓reduceIte, w]
        rw [Real.log_mul (mul_pos (hC (i, j)) (Real.rpow_pos_of_pos hi θ)).ne'
            (Real.rpow_pos_of_pos hj φ).ne',
          Real.log_mul (hC (i, j)).ne' (Real.rpow_pos_of_pos hi θ).ne',
          Real.log_rpow hi, Real.log_rpow hj]
        ring
    rw [hsplit]; unfold J_nat; ring
  exact probDist_ext ((gibbs_nat_eq_iff p w hw0 hZ hac).mp hlhs)

/-! ### Interiority and One-Dimensional Reduction `F(t)` -/

/-- Helper: for `0 < θ < 1` and `u ≥ 0`, `u^θ ≤ θ u + (1 - θ)` with equality iff `u = 1`. -/
lemma rpow_le_linear_and_eq_iff {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : 0 ≤ u) :
    u ^ θ ≤ θ * u + (1 - θ) ∧ (u ^ θ = θ * u + (1 - θ) → u = 1) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  by_cases hu0 : u = 0
  · subst hu0
    rw [Real.zero_rpow hθ0.ne', mul_zero, zero_add]
    exact ⟨h1θ.le, fun h => by linarith⟩
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ.le hu zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at hgm
    refine ⟨hgm, fun heq => ?_⟩
    by_contra hne
    have hS : 0 < θ * u + (1 - θ) := by positivity
    have hy_pos : 0 < u / (θ * u + (1 - θ)) := div_pos hup hS
    have hy_ne : u / (θ * u + (1 - θ)) ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq hS.ne'] at h; apply hne; nlinarith
    have hz_pos : 0 < 1 / (θ * u + (1 - θ)) := div_pos one_pos hS
    have hz_ne : 1 / (θ * u + (1 - θ)) ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq hS.ne'] at h; apply hne; nlinarith
    have hly : Real.log (u / (θ * u + (1 - θ))) < u / (θ * u + (1 - θ)) - 1 :=
      Real.log_lt_sub_one_of_pos hy_pos hy_ne
    have hlz : Real.log (1 / (θ * u + (1 - θ))) < 1 / (θ * u + (1 - θ)) - 1 :=
      Real.log_lt_sub_one_of_pos hz_pos hz_ne
    rw [Real.log_div hup.ne' hS.ne'] at hly
    rw [Real.log_div one_ne_zero hS.ne', Real.log_one, zero_sub] at hlz
    have hsum : θ * (u / (θ * u + (1 - θ)) - 1) + (1 - θ) * (1 / (θ * u + (1 - θ)) - 1) = 0 := by
      field_simp [hS.ne']; ring
    have hlt : θ * Real.log u < Real.log (θ * u + (1 - θ)) := by
      nlinarith
    have hpow : Real.log (u ^ θ) = θ * Real.log u := Real.log_rpow hup θ
    rw [heq] at hpow
    linarith

/-- For `A₀, A₁ > 0` and `0 < θ < 1`, the unique maximizer of `r ↦ A₀ r^θ + A₁ (1 - r)^θ` on `[0, 1]`
is `r* = A₀^k / (A₀^k + A₁^k)` with `k = 1 / (1 - θ)`, giving maximum `(A₀^k + A₁^k)^{1/k}`. -/
lemma power_sum_max_unique {A₀ A₁ θ : ℝ} (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let k := 1 / (1 - θ)
    let rStar := A₀ ^ k / (A₀ ^ k + A₁ ^ k)
    0 < rStar ∧ rStar < 1 ∧
    A₀ * rStar ^ θ + A₁ * (1 - rStar) ^ θ = (A₀ ^ k + A₁ ^ k) ^ (1 / k) ∧
    ∀ r ∈ Set.Icc (0 : ℝ) 1,
      A₀ * r ^ θ + A₁ * (1 - r) ^ θ ≤ (A₀ ^ k + A₁ ^ k) ^ (1 / k) ∧
      (A₀ * r ^ θ + A₁ * (1 - r) ^ θ = (A₀ ^ k + A₁ ^ k) ^ (1 / k) → r = rStar) := by
  intro k rStar
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hk_pos : 0 < k := div_pos one_pos h1θ
  have hAk0 : 0 < A₀ ^ k := Real.rpow_pos_of_pos hA₀ k
  have hAk1 : 0 < A₁ ^ k := Real.rpow_pos_of_pos hA₁ k
  have hS : 0 < A₀ ^ k + A₁ ^ k := add_pos hAk0 hAk1
  have hr0 : 0 < rStar := div_pos hAk0 hS
  have hr1 : rStar < 1 := by rw [div_lt_one hS]; linarith
  have h1r : 1 - rStar = A₁ ^ k / (A₀ ^ k + A₁ ^ k) := by
    dsimp only [rStar]; field_simp [hS.ne']; ring
  have hkθ : 1 + k * θ = k := by dsimp only [k]; field_simp [h1θ.ne']; ring
  have h1k : 1 - θ = 1 / k := by dsimp only [k]; field_simp [h1θ.ne']
  have hval : A₀ * rStar ^ θ + A₁ * (1 - rStar) ^ θ = (A₀ ^ k + A₁ ^ k) ^ (1 / k) := by
    rw [h1r]
    dsimp only [rStar]
    rw [Real.div_rpow hAk0.le hS.le, Real.div_rpow hAk1.le hS.le,
      ← Real.rpow_mul hA₀.le, ← Real.rpow_mul hA₁.le]
    have h1 : A₀ * (A₀ ^ (k * θ) / (A₀ ^ k + A₁ ^ k) ^ θ) =
        A₀ ^ k / (A₀ ^ k + A₁ ^ k) ^ θ := by
      rw [mul_div_assoc', ← Real.rpow_one_add' hA₀.le (by linarith), hkθ]
    have h2 : A₁ * (A₁ ^ (k * θ) / (A₀ ^ k + A₁ ^ k) ^ θ) =
        A₁ ^ k / (A₀ ^ k + A₁ ^ k) ^ θ := by
      rw [mul_div_assoc', ← Real.rpow_one_add' hA₁.le (by linarith), hkθ]
    calc A₀ * (A₀ ^ (k * θ) / (A₀ ^ k + A₁ ^ k) ^ θ) + A₁ * (A₁ ^ (k * θ) / (A₀ ^ k + A₁ ^ k) ^ θ)
        = A₀ ^ k / (A₀ ^ k + A₁ ^ k) ^ θ + A₁ ^ k / (A₀ ^ k + A₁ ^ k) ^ θ := by rw [h1, h2]
      _ = (A₀ ^ k + A₁ ^ k) / (A₀ ^ k + A₁ ^ k) ^ θ := (add_div _ _ _).symm
      _ = (A₀ ^ k + A₁ ^ k) ^ (1 - θ) := by
          rw [Real.rpow_sub hS, Real.rpow_one]
      _ = (A₀ ^ k + A₁ ^ k) ^ (1 / k) := by rw [h1k]
  refine ⟨hr0, hr1, hval, ?_⟩
  intro r ⟨hr_lo, hr_hi⟩
  have h1r_pos : 0 < 1 - rStar := sub_pos.mpr hr1
  have hu1 := rpow_le_linear_and_eq_iff hθ0 hθ1 (div_nonneg hr_lo hr0.le)
  have hu2 := rpow_le_linear_and_eq_iff hθ0 hθ1 (div_nonneg (sub_nonneg.mpr hr_hi) h1r_pos.le)
  have hA0r : A₀ * rStar ^ θ = (A₀ ^ k + A₁ ^ k) ^ (1 / k) * rStar := by
    have h1 : A₀ * rStar ^ θ = A₀ ^ k / (A₀ ^ k + A₁ ^ k) ^ θ := by
      dsimp only [rStar]
      rw [Real.div_rpow hAk0.le hS.le, ← Real.rpow_mul hA₀.le, mul_div_assoc',
        ← Real.rpow_one_add' hA₀.le (by linarith), hkθ]
    rw [h1]; dsimp only [rStar]
    rw [← h1k, Real.rpow_sub hS, Real.rpow_one]
    field_simp [hS.ne', (Real.rpow_pos_of_pos hS θ).ne']
  have hA1r : A₁ * (1 - rStar) ^ θ = (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (1 - rStar) := by
    linarith
  have hc1 : A₀ * r ^ θ ≤ (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (θ * r + (1 - θ) * rStar) := by
    have hrew : A₀ * r ^ θ = (A₀ * rStar ^ θ) * (r / rStar) ^ θ := by
      rw [Real.div_rpow hr_lo hr0.le]; field_simp [(Real.rpow_pos_of_pos hr0 θ).ne']
    rw [hrew, hA0r]
    have hSθ : 0 ≤ (A₀ ^ k + A₁ ^ k) ^ (1 / k) := (Real.rpow_pos_of_pos hS (1 / k)).le
    have := mul_le_mul_of_nonneg_left hu1.1 (mul_nonneg hSθ hr0.le)
    calc (A₀ ^ k + A₁ ^ k) ^ (1 / k) * rStar * (r / rStar) ^ θ
        ≤ (A₀ ^ k + A₁ ^ k) ^ (1 / k) * rStar * (θ * (r / rStar) + (1 - θ)) := this
      _ = (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (θ * r + (1 - θ) * rStar) := by
          field_simp [hr0.ne']
  have hc2 : A₁ * (1 - r) ^ θ ≤ (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (θ * (1 - r) + (1 - θ) * (1 - rStar)) := by
    have hrew : A₁ * (1 - r) ^ θ = (A₁ * (1 - rStar) ^ θ) * ((1 - r) / (1 - rStar)) ^ θ := by
      rw [Real.div_rpow (sub_nonneg.mpr hr_hi) h1r_pos.le]
      field_simp [(Real.rpow_pos_of_pos h1r_pos θ).ne']
    rw [hrew, hA1r]
    have hSθ : 0 ≤ (A₀ ^ k + A₁ ^ k) ^ (1 / k) := (Real.rpow_pos_of_pos hS (1 / k)).le
    have := mul_le_mul_of_nonneg_left hu2.1 (mul_nonneg hSθ h1r_pos.le)
    calc (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (1 - rStar) * ((1 - r) / (1 - rStar)) ^ θ
        ≤ (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (1 - rStar) * (θ * ((1 - r) / (1 - rStar)) + (1 - θ)) := this
      _ = (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (θ * (1 - r) + (1 - θ) * (1 - rStar)) := by
          field_simp [h1r_pos.ne']
  have hsum_rhs : (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (θ * r + (1 - θ) * rStar) +
      (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (θ * (1 - r) + (1 - θ) * (1 - rStar)) =
      (A₀ ^ k + A₁ ^ k) ^ (1 / k) := by ring
  refine ⟨by linarith, fun heq => ?_⟩
  have heq1 : A₀ * r ^ θ = (A₀ ^ k + A₁ ^ k) ^ (1 / k) * (θ * r + (1 - θ) * rStar) := by linarith
  have hu1_eq : (r / rStar) ^ θ = θ * (r / rStar) + (1 - θ) := by
    have hrew : A₀ * r ^ θ = (A₀ * rStar ^ θ) * (r / rStar) ^ θ := by
      rw [Real.div_rpow hr_lo hr0.le]; field_simp [(Real.rpow_pos_of_pos hr0 θ).ne']
    rw [hrew, hA0r] at heq1
    have hpos : 0 < (A₀ ^ k + A₁ ^ k) ^ (1 / k) * rStar :=
      mul_pos (Real.rpow_pos_of_pos hS (1 / k)) hr0
    have hmul : (A₀ ^ k + A₁ ^ k) ^ (1 / k) * rStar * (r / rStar) ^ θ =
        (A₀ ^ k + A₁ ^ k) ^ (1 / k) * rStar * (θ * (r / rStar) + (1 - θ)) := by
      rw [heq1]; field_simp [hr0.ne']
    exact mul_left_cancel₀ hpos.ne' hmul
  have hdiv1 := hu1.2 hu1_eq
  rw [div_eq_one_iff_eq hr0.ne'] at hdiv1
  exact hdiv1

/-! ### One-Dimensional Function `F(t)` and At Most Two Global Maximizers -/

/-- One-dimensional objective `F(t) = ((a + bt)^k + (c + dt)^k) / (1 + t^{1/φ})^{kφ}` on `(0, ∞)`. -/
noncomputable def F_1d (a b c d k φ t : ℝ) : ℝ :=
  ((a + b * t) ^ k + (c + d * t) ^ k) / (1 + t ^ (1 / φ)) ^ (k * φ)

/-- Auxiliary ratio `M(t) = (b + d w^j) / (a + c w^j)` where `w = (c + dt)/(a + bt)` and `j = k - 1`. -/
noncomputable def M_1d (a b c d j t : ℝ) : ℝ :=
  let w := (c + d * t) / (a + b * t)
  (b + d * w ^ j) / (a + c * w ^ j)

/-- Critical equation function `g(t) = ln M(t) - (1/φ - 1) ln t`. -/
noncomputable def g_1d (a b c d j φ t : ℝ) : ℝ :=
  Real.log (M_1d a b c d j t) - (1 / φ - 1) * Real.log t

/-- Derivative of `ln F_1d`: `(ln F_1d)'(t) = k * (M(t) - t^{1/φ - 1}) / ((1 + t M(t))(1 + t^{1/φ}))`. -/
lemma hasDerivAt_log_F_1d {a b c d k φ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hk : 1 < k) (hφ0 : 0 < φ) (ht : 0 < t) :
    HasDerivAt (fun x => Real.log (F_1d a b c d k φ x))
      (k * (M_1d a b c d (k - 1) t - t ^ (1 / φ - 1)) /
        ((1 + t * M_1d a b c d (k - 1) t) * (1 + t ^ (1 / φ)))) t := by
  have hab : 0 < a + b * t := by positivity
  have hcd : 0 < c + d * t := by positivity
  have hnum : 0 < (a + b * t) ^ k + (c + d * t) ^ k :=
    add_pos (Real.rpow_pos_of_pos hab k) (Real.rpow_pos_of_pos hcd k)
  have hden0 : 0 < 1 + t ^ (1 / φ) := add_pos one_pos (Real.rpow_pos_of_pos ht (1 / φ))
  -- Rewrite `log (F_1d ... x) = log ((a+bx)^k + (c+dx)^k) - k * φ * log (1 + x^(1/φ))` locally
  have hev : (fun x => Real.log (F_1d a b c d k φ x)) =ᶠ[nhds t]
      fun x => Real.log ((a + b * x) ^ k + (c + d * x) ^ k) -
        (k * φ) * Real.log (1 + x ^ (1 / φ)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have h1 : 0 < a + b * x := add_pos ha (mul_pos hb hx)
    have h2 : 0 < c + d * x := add_pos hc (mul_pos hd hx)
    have h3 : 0 < (a + b * x) ^ k + (c + d * x) ^ k :=
      add_pos (Real.rpow_pos_of_pos h1 k) (Real.rpow_pos_of_pos h2 k)
    have h4 : 0 < 1 + x ^ (1 / φ) := add_pos one_pos (Real.rpow_pos_of_pos hx (1 / φ))
    unfold F_1d
    rw [Real.log_div h3.ne' (Real.rpow_pos_of_pos h4 (k * φ)).ne', Real.log_rpow h4]
  have hd1 : HasDerivAt (fun x => (a + b * x) ^ k) (k * (a + b * t) ^ (k - 1) * b) t := by
    have hlin : HasDerivAt (fun x => a + b * x) b t := by
      simpa using ((hasDerivAt_id t).const_mul b).const_add a
    have hr := (Real.hasDerivAt_rpow_const (p := k) (Or.inl hab.ne')).comp t hlin
    simpa [Function.comp_def] using hr
  have hd2 : HasDerivAt (fun x => (c + d * x) ^ k) (k * (c + d * t) ^ (k - 1) * d) t := by
    have hlin : HasDerivAt (fun x => c + d * x) d t := by
      simpa using ((hasDerivAt_id t).const_mul d).const_add c
    have hr := (Real.hasDerivAt_rpow_const (p := k) (Or.inl hcd.ne')).comp t hlin
    simpa [Function.comp_def] using hr
  have hd_num : HasDerivAt (fun x => Real.log ((a + b * x) ^ k + (c + d * x) ^ k))
      ((k * (a + b * t) ^ (k - 1) * b + k * (c + d * t) ^ (k - 1) * d) /
        ((a + b * t) ^ k + (c + d * t) ^ k)) t := by
    have h := (Real.hasDerivAt_log hnum.ne').comp t (hd1.add hd2)
    simpa [Function.comp_def, div_eq_inv_mul] using h
  have hd_den : HasDerivAt (fun x => (k * φ) * Real.log (1 + x ^ (1 / φ)))
      ((k * φ) * ((1 / φ * t ^ (1 / φ - 1)) / (1 + t ^ (1 / φ)))) t := by
    have hr : HasDerivAt (fun x => 1 + x ^ (1 / φ)) (1 / φ * t ^ (1 / φ - 1)) t := by
      simpa using (Real.hasDerivAt_rpow_const (p := 1 / φ) (Or.inl ht.ne')).const_add 1
    have hlog := (Real.hasDerivAt_log hden0.ne').comp t hr
    have hmul := hlog.const_mul (k * φ)
    simpa [Function.comp_def, div_eq_inv_mul] using hmul
  have hsub := (hd_num.sub hd_den).congr_of_eventuallyEq hev
  refine hsub.congr_deriv ?_
  -- Algebraic simplification of the derivative into `M_1d` form
  set j := k - 1
  set w := (c + d * t) / (a + b * t)
  have hw_pos : 0 < w := div_pos hcd hab
  have hM_den : 0 < a + c * w ^ j := by positivity
  have hM_num : 0 < b + d * w ^ j := by positivity
  have h1tM : 0 < 1 + t * M_1d a b c d j t := by
    unfold M_1d; dsimp only; positivity
  have hpow_k : (a + b * t) ^ k = (a + b * t) ^ j * (a + b * t) := by
    rw [← Real.rpow_add_one hab.ne']; congr 1; dsimp only [j]; ring
  have hpow_cd_k : (c + d * t) ^ k = (c + d * t) ^ j * (c + d * t) := by
    rw [← Real.rpow_add_one hcd.ne']; congr 1; dsimp only [j]; ring
  have hpow_cd_j : (c + d * t) ^ j = (a + b * t) ^ j * w ^ j := by
    dsimp only [w]
    rw [Real.div_rpow hcd.le hab.le]
    field_simp [(Real.rpow_pos_of_pos hab j).ne']
  have htpow : t ^ (1 / φ) = t * t ^ (1 / φ - 1) := by
    rw [← Real.rpow_one_add' ht.le (by rw [add_sub_cancel]; exact (one_div_pos.mpr hφ0).ne')]
    congr 1; ring
  have hfrac1 : (k * (a + b * t) ^ j * b + k * (c + d * t) ^ j * d) /
      ((a + b * t) ^ k + (c + d * t) ^ k) =
      k * M_1d a b c d j t / (1 + t * M_1d a b c d j t) := by
    change (k * (a + b * t) ^ j * b + k * (c + d * t) ^ j * d) /
        ((a + b * t) ^ k + (c + d * t) ^ k) =
        k * ((b + d * w ^ j) / (a + c * w ^ j)) / (1 + t * ((b + d * w ^ j) / (a + c * w ^ j)))
    rw [hpow_k, hpow_cd_k, hpow_cd_j]
    have habj : (a + b * t) ^ j ≠ 0 := (Real.rpow_pos_of_pos hab j).ne'
    have hdenom : (a + c * w ^ j) + t * (b + d * w ^ j) ≠ 0 := by positivity
    field_simp [habj, hM_den.ne', hdenom]
    ring
  have hfrac2 : k * φ * (1 / φ * t ^ (1 / φ - 1) / (1 + t ^ (1 / φ))) =
      k * t ^ (1 / φ - 1) / (1 + t ^ (1 / φ)) := by
    field_simp [hφ0.ne', hden0.ne']
  rw [hfrac1, hfrac2, div_sub_div _ _ h1tM.ne' hden0.ne', htpow]
  ring

/-- Strictly concave log-derivative `ψ(z)` on `(ln(c/a), ln(d/b))` has at most 2 solutions to `ψ(z) = C`. -/
lemma strictConcaveOn_at_most_two_eq {I : Set ℝ} {ψ : ℝ → ℝ} (hconv : StrictConcaveOn ℝ I ψ) (C : ℝ) :
    ∀ z₁ ∈ I, ∀ z₂ ∈ I, ∀ z₃ ∈ I, z₁ < z₂ → z₂ < z₃ →
      ψ z₁ = C → ψ z₂ = C → ψ z₃ = C → False := by
  intro z₁ hz₁ z₂ hz₂ z₃ hz₃ h12 h23 h1 h2 h3
  have h13 : 0 < z₃ - z₁ := by linarith
  set lam := (z₂ - z₁) / (z₃ - z₁)
  have hlam0 : 0 < lam := div_pos (by linarith) h13
  have hlam1 : lam < 1 := by rw [div_lt_one h13]; linarith
  have hcomb : (1 - lam) • z₁ + lam • z₃ = z₂ := by
    simp only [smul_eq_mul, lam]; field_simp [h13.ne']; ring
  have hstrict := hconv.2 hz₁ hz₃ (by linarith) (sub_pos.mpr hlam1) hlam0 (by ring)
  rw [hcomb, h1, h2, h3] at hstrict
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Derivative of `g_1d` when `Δ = ad - bc > 0`: `t * g_1d'(t) = d ln M / d ln t - (1/φ - 1)`. -/
lemma hasDerivAt_g_1d {a b c d j φ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hj : 0 < j) (_hΔ : 0 < a * d - b * c) (ht : 0 < t) :
    let w := (c + d * t) / (a + b * t)
    HasDerivAt (g_1d a b c d j φ)
      ((j * (a * w - c) * (d - b * w) * w ^ (j - 1) / ((a + c * w ^ j) * (b + d * w ^ j)) -
        (1 / φ - 1)) / t) t := by
  intro w
  have hab : 0 < a + b * t := by positivity
  have hcd : 0 < c + d * t := by positivity
  have hw_pos : 0 < w := div_pos hcd hab
  have hA : 0 < a + c * w ^ j := by positivity
  have hB : 0 < b + d * w ^ j := by positivity
  have hM : 0 < M_1d a b c d j t := div_pos hB hA
  -- Derivative of `w(x) = (c + dx)/(a + bx)` is `Δ / (a + bt)²`
  have hw_deriv : HasDerivAt (fun x => (c + d * x) / (a + b * x))
      ((a * d - b * c) / (a + b * t) ^ 2) t := by
    have h1 : HasDerivAt (fun x => c + d * x) d t := by
      simpa using ((hasDerivAt_id t).const_mul d).const_add c
    have h2 : HasDerivAt (fun x => a + b * x) b t := by
      simpa using ((hasDerivAt_id t).const_mul b).const_add a
    convert h1.div h2 hab.ne' using 1; ring
  -- Derivative of `u ↦ ln((b + d u^j)/(a + c u^j))` at `w` is `j Δ w^{j-1} / ((a + c w^j)(b + d w^j))`
  have hlogM_u : HasDerivAt (fun u => Real.log ((b + d * u ^ j) / (a + c * u ^ j)))
      (j * (a * d - b * c) * w ^ (j - 1) / ((a + c * w ^ j) * (b + d * w ^ j))) w := by
    have hev : (fun u => Real.log ((b + d * u ^ j) / (a + c * u ^ j))) =ᶠ[nhds w]
        fun u => Real.log (b + d * u ^ j) - Real.log (a + c * u ^ j) := by
      filter_upwards [Ioi_mem_nhds hw_pos] with u hu
      have h1 : 0 < b + d * u ^ j := add_pos hb (mul_pos hd (Real.rpow_pos_of_pos hu j))
      have h2 : 0 < a + c * u ^ j := add_pos ha (mul_pos hc (Real.rpow_pos_of_pos hu j))
      exact Real.log_div h1.ne' h2.ne'
    have hr : HasDerivAt (fun u : ℝ => u ^ j) (j * w ^ (j - 1)) w := by
      simpa using (hasDerivAt_id w).rpow_const (p := j) (Or.inl hw_pos.ne')
    have h1 : HasDerivAt (fun u : ℝ => Real.log (b + d * u ^ j))
        ((d * (j * w ^ (j - 1))) / (b + d * w ^ j)) w :=
      ((hr.const_mul d).const_add b).log hB.ne'
    have h2 : HasDerivAt (fun u : ℝ => Real.log (a + c * u ^ j))
        ((c * (j * w ^ (j - 1))) / (a + c * w ^ j)) w :=
      ((hr.const_mul c).const_add a).log hA.ne'
    have hsub := (h1.sub h2).congr_of_eventuallyEq hev
    refine hsub.congr_deriv ?_
    field_simp [hA.ne', hB.ne']; ring
  have hlogM_t : HasDerivAt (fun x => Real.log (M_1d a b c d j x))
      ((j * (a * d - b * c) * w ^ (j - 1) / ((a + c * w ^ j) * (b + d * w ^ j))) *
        ((a * d - b * c) / (a + b * t) ^ 2)) t := by
    have hcomp := hlogM_u.comp t hw_deriv
    simpa [Function.comp_def, M_1d] using hcomp
  have hlogt : HasDerivAt (fun x => (1 / φ - 1) * Real.log x) ((1 / φ - 1) / t) t := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht.ne').const_mul (1 / φ - 1)
  refine (hlogM_t.sub hlogt).congr_deriv ?_
  -- Key identity: `j * (a * w - c) * (d - b * w) = j * t * (a * d - b * c)² / (a + b * t)²`
  have hkey : j * (a * w - c) * (d - b * w) = j * t * (a * d - b * c) ^ 2 / (a + b * t) ^ 2 := by
    dsimp only [w]; field_simp [hab.ne']; ring
  rw [hkey]
  field_simp [ht.ne', hab.ne', hA.ne', hB.ne']

/-- Strict concavity (at most 2 solutions to `ψ(z) = C`) of
`ψ(z) = ln(j (a e^z - c)(d - b e^z) e^{(j-1)z} / ((a + c e^{jz})(b + d e^{jz})))`
on `I = (ln(c/a), ln(d/b))`. -/
lemma psi_at_most_two_eq {a b c d j : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hj : 0 < j) (_hΔ : 0 < a * d - b * c) (C : ℝ) :
    let I := Set.Ioo (Real.log (c / a)) (Real.log (d / b))
    let ψ : ℝ → ℝ := fun z =>
      Real.log j + Real.log (a * Real.exp z - c) + Real.log (d - b * Real.exp z) +
      (j - 1) * z - Real.log (a + c * Real.exp (j * z)) - Real.log (b + d * Real.exp (j * z))
    ∀ z₁ ∈ I, ∀ z₂ ∈ I, ∀ z₃ ∈ I, z₁ < z₂ → z₂ < z₃ →
      ψ z₁ = C → ψ z₂ = C → ψ z₃ = C → False := by
  intro I ψ z₁ hz₁ z₂ hz₂ z₃ hz₃ h12 h23 heq1 heq2 heq3
  have hpos_factors : ∀ z ∈ I,
      0 < a * Real.exp z - c ∧ 0 < d - b * Real.exp z ∧
      0 < a + c * Real.exp (j * z) ∧ 0 < b + d * Real.exp (j * z) := by
    intro z hz
    have he1 : c / a < Real.exp z := by
      rw [← Real.exp_log (div_pos hc ha)]; exact Real.exp_lt_exp.mpr hz.1
    have he2 : Real.exp z < d / b := by
      rw [← Real.exp_log (div_pos hd hb)]; exact Real.exp_lt_exp.mpr hz.2
    refine ⟨?_, ?_, by positivity, by positivity⟩
    · rw [div_lt_iff₀ ha] at he1; linarith
    · rw [lt_div_iff₀ hb] at he2; linarith
  let ψ' : ℝ → ℝ := fun z =>
    a * Real.exp z / (a * Real.exp z - c) - b * Real.exp z / (d - b * Real.exp z) +
    (j - 1) - j * c * Real.exp (j * z) / (a + c * Real.exp (j * z)) -
    j * d * Real.exp (j * z) / (b + d * Real.exp (j * z))
  let ψ'' : ℝ → ℝ := fun z =>
    -(a * c * Real.exp z) / (a * Real.exp z - c) ^ 2 -
    (b * d * Real.exp z) / (d - b * Real.exp z) ^ 2 -
    (j ^ 2 * a * c * Real.exp (j * z)) / (a + c * Real.exp (j * z)) ^ 2 -
    (j ^ 2 * b * d * Real.exp (j * z)) / (b + d * Real.exp (j * z)) ^ 2
  have hψ1 : ∀ z ∈ I, HasDerivAt ψ (ψ' z) z := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hpos_factors z hz
    have de : HasDerivAt Real.exp (Real.exp z) z := Real.hasDerivAt_exp z
    have dej : HasDerivAt (fun x : ℝ => Real.exp (j * x)) (Real.exp (j * z) * j) z :=
      ((hasDerivAt_id z).const_mul j).exp.congr_deriv (by simp [id, mul_comm])
    have d1 : HasDerivAt (fun x : ℝ => Real.log (a * Real.exp x - c))
        (a * Real.exp z / (a * Real.exp z - c)) z :=
      ((de.const_mul a).sub_const c).log h1.ne'
    have d2 : HasDerivAt (fun x : ℝ => Real.log (d - b * Real.exp x))
        (-(b * Real.exp z / (d - b * Real.exp z))) z :=
      (((de.const_mul b).const_sub d).log h2.ne').congr_deriv (by ring)
    have d3 : HasDerivAt (fun x : ℝ => (j - 1) * x) (j - 1) z := by
      simpa using (hasDerivAt_id z).const_mul (j - 1)
    have d4 : HasDerivAt (fun x : ℝ => Real.log (a + c * Real.exp (j * x)))
        (j * c * Real.exp (j * z) / (a + c * Real.exp (j * z))) z :=
      (((dej.const_mul c).const_add a).log h3.ne').congr_deriv (by ring)
    have d5 : HasDerivAt (fun x : ℝ => Real.log (b + d * Real.exp (j * x)))
        (j * d * Real.exp (j * z) / (b + d * Real.exp (j * z))) z :=
      (((dej.const_mul d).const_add b).log h4.ne').congr_deriv (by ring)
    have hall := (((((hasDerivAt_const z (Real.log j)).add d1).add d2).add d3).sub d4).sub d5
    refine hall.congr_deriv ?_; dsimp only [ψ']; ring
  have hψ2 : ∀ z ∈ I, HasDerivAt ψ' (ψ'' z) z := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hpos_factors z hz
    have de : HasDerivAt Real.exp (Real.exp z) z := Real.hasDerivAt_exp z
    have dej : HasDerivAt (fun x : ℝ => Real.exp (j * x)) (Real.exp (j * z) * j) z :=
      ((hasDerivAt_id z).const_mul j).exp.congr_deriv (by simp [id, mul_comm])
    have d1 : HasDerivAt (fun x : ℝ => a * Real.exp x / (a * Real.exp x - c))
        (-(a * c * Real.exp z) / (a * Real.exp z - c) ^ 2) z :=
      ((de.const_mul a).div ((de.const_mul a).sub_const c) h1.ne').congr_deriv (by ring)
    have d2 : HasDerivAt (fun x : ℝ => b * Real.exp x / (d - b * Real.exp x))
        ((b * d * Real.exp z) / (d - b * Real.exp z) ^ 2) z :=
      ((de.const_mul b).div ((de.const_mul b).const_sub d) h2.ne').congr_deriv (by ring)
    have d4 : HasDerivAt (fun x : ℝ => j * c * Real.exp (j * x) / (a + c * Real.exp (j * x)))
        ((j ^ 2 * a * c * Real.exp (j * z)) / (a + c * Real.exp (j * z)) ^ 2) z :=
      ((dej.const_mul (j * c)).div ((dej.const_mul c).const_add a) h3.ne').congr_deriv (by ring)
    have d5 : HasDerivAt (fun x : ℝ => j * d * Real.exp (j * x) / (b + d * Real.exp (j * x)))
        ((j ^ 2 * b * d * Real.exp (j * z)) / (b + d * Real.exp (j * z)) ^ 2) z :=
      ((dej.const_mul (j * d)).div ((dej.const_mul d).const_add b) h4.ne').congr_deriv (by ring)
    have hall := (((d1.sub d2).add (hasDerivAt_const z (j - 1))).sub d4).sub d5
    refine hall.congr_deriv ?_; dsimp only [ψ'']; ring
  have hψ2_neg : ∀ z ∈ I, ψ'' z < 0 := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hpos_factors z hz
    dsimp only [ψ'']
    have t1 : 0 < a * c * Real.exp z / (a * Real.exp z - c) ^ 2 := by positivity
    have t2 : 0 < b * d * Real.exp z / (d - b * Real.exp z) ^ 2 := by positivity
    have t3 : 0 < j ^ 2 * a * c * Real.exp (j * z) / (a + c * Real.exp (j * z)) ^ 2 := by positivity
    have t4 : 0 < j ^ 2 * b * d * Real.exp (j * z) / (b + d * Real.exp (j * z)) ^ 2 := by positivity
    linarith [show -(a * c * Real.exp z) / (a * Real.exp z - c) ^ 2 =
        -(a * c * Real.exp z / (a * Real.exp z - c) ^ 2) by ring]
  have hanti : StrictAntiOn ψ' I := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro z hz; exact (hψ2 z hz).continuousAt.continuousWithinAt
    · intro z hz; rw [interior_Ioo] at hz; rw [(hψ2 z hz).deriv]; exact hψ2_neg z hz
  have hsub1 : Set.Icc z₁ z₂ ⊆ I := fun x hx => ⟨lt_of_lt_of_le hz₁.1 hx.1, lt_of_le_of_lt hx.2 hz₂.2⟩
  have hsub2 : Set.Icc z₂ z₃ ⊆ I := fun x hx => ⟨lt_of_lt_of_le hz₂.1 hx.1, lt_of_le_of_lt hx.2 hz₃.2⟩
  obtain ⟨u₁, hu₁, hdu₁⟩ := exists_deriv_eq_zero h12
    (fun x hx => (hψ1 x (hsub1 hx)).continuousAt.continuousWithinAt) (by rw [heq1, heq2])
  obtain ⟨u₂, hu₂, hdu₂⟩ := exists_deriv_eq_zero h23
    (fun x hx => (hψ1 x (hsub2 hx)).continuousAt.continuousWithinAt) (by rw [heq2, heq3])
  have hu₁_I : u₁ ∈ I := hsub1 ⟨hu₁.1.le, hu₁.2.le⟩
  have hu₂_I : u₂ ∈ I := hsub2 ⟨hu₂.1.le, hu₂.2.le⟩
  rw [(hψ1 u₁ hu₁_I).deriv] at hdu₁
  rw [(hψ1 u₂ hu₂_I).deriv] at hdu₂
  have hlt := hanti hu₁_I hu₂_I (lt_trans hu₁.2 hu₂.1)
  linarith

/-- `F_1d` has at most two global maximizers on `(0, ∞)` when `ad ≥ bc`. -/
lemma F_1d_at_most_two_maximizers_ge {a b c d k φ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hk : 1 < k) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hΔ : 0 ≤ a * d - b * c) :
    ∀ t₁ t₂ t₃ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < t₃ →
      (∀ t > 0, F_1d a b c d k φ t ≤ F_1d a b c d k φ t₁) →
      (∀ t > 0, F_1d a b c d k φ t ≤ F_1d a b c d k φ t₂) →
      (∀ t > 0, F_1d a b c d k φ t ≤ F_1d a b c d k φ t₃) → False := by
  intro t₁ t₂ t₃ ht₁ h12 h23 hm₁ hm₂ hm₃
  have ht₂ : 0 < t₂ := lt_trans ht₁ h12
  have ht₃ : 0 < t₃ := lt_trans ht₂ h23
  have hj : 0 < k - 1 := by linarith
  have hφ_inv : 0 < 1 / φ - 1 := by
    rw [sub_pos, one_lt_div hφ0]; exact hφ1
  have hF_pos : ∀ t > 0, 0 < F_1d a b c d k φ t := fun t ht => by
    unfold F_1d
    have h1 : 0 < a + b * t := by positivity
    have h2 : 0 < c + d * t := by positivity
    have h3 : 0 < 1 + t ^ (1 / φ) := add_pos one_pos (Real.rpow_pos_of_pos ht (1 / φ))
    exact div_pos (add_pos (Real.rpow_pos_of_pos h1 k) (Real.rpow_pos_of_pos h2 k))
      (Real.rpow_pos_of_pos h3 (k * φ))
  -- Derivative of `ln F_1d` vanishes iff `g_1d = 0`
  have hderiv_zero_iff : ∀ t > 0,
      deriv (fun x => Real.log (F_1d a b c d k φ x)) t = 0 ↔ g_1d a b c d (k - 1) φ t = 0 := by
    intro t ht
    rw [(hasDerivAt_log_F_1d ha hb hc hd hk hφ0 ht).deriv]
    have hM_pos : 0 < M_1d a b c d (k - 1) t := by
      unfold M_1d; dsimp only
      have hw : 0 < (c + d * t) / (a + b * t) := div_pos (by positivity) (by positivity)
      exact div_pos (by positivity) (by positivity)
    have hden_pos : 0 < (1 + t * M_1d a b c d (k - 1) t) * (1 + t ^ (1 / φ)) :=
      mul_pos (add_pos one_pos (mul_pos ht hM_pos)) (add_pos one_pos (Real.rpow_pos_of_pos ht _))
    rw [div_eq_zero_iff]
    simp only [hden_pos.ne', or_false, mul_eq_zero, (show k ≠ 0 by linarith), false_or, sub_eq_zero]
    unfold g_1d
    rw [sub_eq_zero, ← Real.log_rpow ht]
    exact ⟨fun h => by rw [h], fun h => Real.log_injOn_pos hM_pos (Real.rpow_pos_of_pos ht _) h⟩
  -- At any global maximizer `t > 0` of `F_1d`, `g_1d t = 0`
  have hmax_zero : ∀ t > 0, (∀ x > 0, F_1d a b c d k φ x ≤ F_1d a b c d k φ t) →
      g_1d a b c d (k - 1) φ t = 0 := by
    intro t ht hmt
    have hloc : IsLocalMax (fun x => Real.log (F_1d a b c d k φ x)) t := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact Real.log_le_log (hF_pos x hx) (hmt x hx)
    exact (hderiv_zero_iff t ht).mp hloc.deriv_eq_zero
  -- First, handle `Δ = 0`: `g_1d` is strictly decreasing, so `t₁ < t₂` cannot both be zeros!
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · have hM_const : ∀ t > 0, M_1d a b c d (k - 1) t = b / a := by
      intro t ht
      unfold M_1d; dsimp only
      have hab : 0 < a + b * t := by positivity
      have hw : (c + d * t) / (a + b * t) = c / a := by
        rw [div_eq_div_iff hab.ne' ha.ne']; linear_combination -t * hΔ0
      rw [hw]
      have hden : 0 < a + c * (c / a) ^ (k - 1) := by positivity
      rw [div_eq_div_iff hden.ne' ha.ne']
      have : a * d = b * c := by linarith
      linear_combination ((c / a) ^ (k - 1)) * this
    have hz1 := hmax_zero t₁ ht₁ hm₁
    have hz2 := hmax_zero t₂ ht₂ hm₂
    unfold g_1d at hz1 hz2
    rw [hM_const t₁ ht₁] at hz1
    rw [hM_const t₂ ht₂] at hz2
    have hlt : Real.log t₁ < Real.log t₂ := Real.log_lt_log ht₁ h12
    nlinarith
  -- Case `Δ > 0`: show `g_1d` has at most 3 zeros on `(0, ∞)`
  have hg_at_most_3 : ∀ x₁ x₂ x₃ x₄ : ℝ, 0 < x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < x₄ →
      g_1d a b c d (k - 1) φ x₁ = 0 → g_1d a b c d (k - 1) φ x₂ = 0 →
      g_1d a b c d (k - 1) φ x₃ = 0 → g_1d a b c d (k - 1) φ x₄ = 0 → False := by
    intro x₁ x₂ x₃ x₄ hx₁ h12' h23' h34' hz1 hz2 hz3 hz4
    have hcont : ∀ u v : ℝ, 0 < u → u < v → ContinuousOn (g_1d a b c d (k - 1) φ) (Set.Icc u v) :=
      fun u v hu _ x hx => (hasDerivAt_g_1d ha hb hc hd hj hΔpos (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_deriv_eq_zero h12' (hcont x₁ x₂ hx₁ h12') (by rw [hz1, hz2])
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_deriv_eq_zero h23' (hcont x₂ x₃ (lt_trans hx₁ h12') h23') (by rw [hz2, hz3])
    obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := exists_deriv_eq_zero h34' (hcont x₃ x₄ (lt_trans (lt_trans hx₁ h12') h23') h34') (by rw [hz3, hz4])
    -- `c₁ < c₂ < c₃` are three zeros of `g_1d'` on `(0, ∞)`.
    -- Map via `z(t) = ln w(t) ∈ (ln(c/a), ln(d/b))`: strictly increasing, and `ψ(z(cᵢ)) = ln(1/φ - 1)`.
    let I := Set.Ioo (Real.log (c / a)) (Real.log (d / b))
    let ψ : ℝ → ℝ := fun z =>
      Real.log (k - 1) + Real.log (a * Real.exp z - c) + Real.log (d - b * Real.exp z) +
      ((k - 1) - 1) * z - Real.log (a + c * Real.exp ((k - 1) * z)) -
      Real.log (b + d * Real.exp ((k - 1) * z))
    have hsc := psi_at_most_two_eq ha hb hc hd hj hΔpos (Real.log (1 / φ - 1))
    have hw_strict : ∀ u v : ℝ, 0 < u → u < v →
        (c + d * u) / (a + b * u) < (c + d * v) / (a + b * v) := by
      intro u v hu huv
      rw [div_lt_div_iff₀ (add_pos ha (mul_pos hb hu)) (add_pos ha (mul_pos hb (lt_trans hu huv)))]
      nlinarith
    have hw_mem : ∀ u > 0, Real.log ((c + d * u) / (a + b * u)) ∈ I := by
      intro u hu
      have h1 : c / a < (c + d * u) / (a + b * u) := by
        rw [div_lt_div_iff₀ ha (add_pos ha (mul_pos hb hu))]; nlinarith
      have h2 : (c + d * u) / (a + b * u) < d / b := by
        rw [div_lt_div_iff₀ (add_pos ha (mul_pos hb hu)) hb]; nlinarith
      exact ⟨Real.log_lt_log (div_pos hc ha) h1,
        Real.log_lt_log (div_pos (add_pos hc (mul_pos hd hu)) (add_pos ha (mul_pos hb hu))) h2⟩
    have hψ_eq : ∀ u > 0, deriv (g_1d a b c d (k - 1) φ) u = 0 →
        ψ (Real.log ((c + d * u) / (a + b * u))) = Real.log (1 / φ - 1) := by
      intro u hu hdu
      rw [(hasDerivAt_g_1d ha hb hc hd hj hΔpos hu).deriv] at hdu
      set w := (c + d * u) / (a + b * u)
      have hw_pos : 0 < w := div_pos (by positivity) (by positivity)
      rw [div_eq_zero_iff] at hdu
      have hnum : (k - 1) * (a * w - c) * (d - b * w) * w ^ ((k - 1) - 1) /
          ((a + c * w ^ (k - 1)) * (b + d * w ^ (k - 1))) = 1 / φ - 1 := by
        rcases hdu with h | h
        · linarith
        · exact absurd h hu.ne'
      have h1 : 0 < a * w - c := by
        have := (hw_mem u hu).1
        have hlt : c / a < w := (Real.log_lt_log_iff (div_pos hc ha) hw_pos).mp this
        rw [div_lt_iff₀ ha] at hlt; linarith
      have h2 : 0 < d - b * w := by
        have := (hw_mem u hu).2
        have hlt : w < d / b := (Real.log_lt_log_iff hw_pos (div_pos hd hb)).mp this
        rw [lt_div_iff₀ hb] at hlt; linarith
      have h3 : 0 < a + c * w ^ (k - 1) := by positivity
      have h4 : 0 < b + d * w ^ (k - 1) := by positivity
      rw [← hnum]
      dsimp only [ψ]
      have hexp : Real.exp (Real.log w) = w := Real.exp_log hw_pos
      have hexpj : Real.exp ((k - 1) * Real.log w) = w ^ (k - 1) := by
        rw [Real.rpow_def_of_pos hw_pos, mul_comm]
      rw [hexp, hexpj]
      have hwp : 0 < w ^ ((k - 1) - 1) := Real.rpow_pos_of_pos hw_pos _
      rw [Real.log_div (mul_pos (mul_pos (mul_pos hj h1) h2) hwp).ne' (mul_pos h3 h4).ne',
        Real.log_mul (mul_pos (mul_pos hj h1) h2).ne' hwp.ne',
        Real.log_mul (mul_pos hj h1).ne' h2.ne',
        Real.log_mul hj.ne' h1.ne',
        Real.log_rpow hw_pos,
        Real.log_mul h3.ne' h4.ne']
      ring
    have hc₁_pos : 0 < c₁ := lt_trans hx₁ hc₁_mem.1
    have hc₂_pos : 0 < c₂ := lt_trans (lt_trans hx₁ h12') hc₂_mem.1
    have hc₃_pos : 0 < c₃ := lt_trans (lt_trans (lt_trans hx₁ h12') h23') hc₃_mem.1
    have hc12 : c₁ < c₂ := lt_trans hc₁_mem.2 hc₂_mem.1
    have hc23 : c₂ < c₃ := lt_trans hc₂_mem.2 hc₃_mem.1
    exact hsc
      _ (hw_mem c₁ hc₁_pos) _ (hw_mem c₂ hc₂_pos) _ (hw_mem c₃ hc₃_pos)
      (Real.log_lt_log (div_pos (add_pos hc (mul_pos hd hc₁_pos)) (add_pos ha (mul_pos hb hc₁_pos))) (hw_strict c₁ c₂ hc₁_pos hc12))
      (Real.log_lt_log (div_pos (add_pos hc (mul_pos hd hc₂_pos)) (add_pos ha (mul_pos hb hc₂_pos))) (hw_strict c₂ c₃ hc₂_pos hc23))
      (hψ_eq c₁ hc₁_pos hc₁_eq) (hψ_eq c₂ hc₂_pos hc₂_eq) (hψ_eq c₃ hc₃_pos hc₃_eq)
  -- Now derive contradiction from 3 global maximizers `t₁ < t₂ < t₃` by finding interior minima
  -- `s₁ ∈ (t₁, t₂)` and `s₂ ∈ (t₂, t₃)` (yielding 5 zeros of `g_1d`, contradicting `hg_at_most_3`)
  have hF_eq12 : F_1d a b c d k φ t₁ = F_1d a b c d k φ t₂ :=
    le_antisymm (hm₂ t₁ ht₁) (hm₁ t₂ ht₂)
  have hF_eq23 : F_1d a b c d k φ t₂ = F_1d a b c d k φ t₃ :=
    le_antisymm (hm₃ t₂ ht₂) (hm₂ t₃ ht₃)
  have hlogF_cont : ∀ u v : ℝ, 0 < u → u < v →
      ContinuousOn (fun x => Real.log (F_1d a b c d k φ x)) (Set.Icc u v) :=
    fun u v hu _ x hx => (hasDerivAt_log_F_1d ha hb hc hd hk hφ0 (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt
  have hexists_int_zero : ∀ u v : ℝ, 0 < u → u < v →
      (∀ x > 0, F_1d a b c d k φ x ≤ F_1d a b c d k φ u) →
      F_1d a b c d k φ u = F_1d a b c d k φ v →
      ∃ s ∈ Set.Ioo u v, g_1d a b c d (k - 1) φ s = 0 := by
    intro u v hu huv hmu huv_eq
    obtain ⟨s, hs_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr huv.le)
      (hlogF_cont u v hu huv)
    by_cases hconst : Real.log (F_1d a b c d k φ s) = Real.log (F_1d a b c d k φ u)
    · -- Then `ln F` is constant on `[u, v]`, so every interior point has `deriv = 0`!
      refine ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hmid_pos : 0 < (u + v) / 2 := by linarith
      have hloc : IsLocalMax (fun x => Real.log (F_1d a b c d k φ x)) ((u + v) / 2) := by
        filter_upwards [Ioo_mem_nhds (show u < (u + v) / 2 by linarith) (show (u + v) / 2 < v by linarith)]
          with x hx
        have h1 : Real.log (F_1d a b c d k φ x) ≤ Real.log (F_1d a b c d k φ u) :=
          Real.log_le_log (hF_pos x (lt_trans hu hx.1)) (hmu x (lt_trans hu hx.1))
        have h2 : Real.log (F_1d a b c d k φ s) ≤ Real.log (F_1d a b c d k φ ((u + v) / 2)) :=
          isMinOn_iff.mp hs_min ((u + v) / 2) ⟨by linarith, by linarith⟩
        linarith
      exact (hderiv_zero_iff _ hmid_pos).mp hloc.deriv_eq_zero
    · -- Otherwise `s ∈ (u, v)` is a strict interior local min, so `deriv = 0` at `s`!
      have hs_lt : Real.log (F_1d a b c d k φ s) < Real.log (F_1d a b c d k φ u) :=
        lt_of_le_of_ne (isMinOn_iff.mp hs_min u ⟨le_rfl, huv.le⟩) hconst
      have hsu : u < s := lt_of_le_of_ne hs_mem.1 (by rintro rfl; exact lt_irrefl _ hs_lt)
      have hsv : s < v := lt_of_le_of_ne hs_mem.2 (by rintro rfl; rw [huv_eq] at hs_lt; exact lt_irrefl _ hs_lt)
      refine ⟨s, ⟨hsu, hsv⟩, ?_⟩
      have hloc : IsLocalMin (fun x => Real.log (F_1d a b c d k φ x)) s := by
        filter_upwards [Ioo_mem_nhds hsu hsv] with x hx
        exact isMinOn_iff.mp hs_min x ⟨hx.1.le, hx.2.le⟩
      exact (hderiv_zero_iff s (lt_trans hu hsu)).mp hloc.deriv_eq_zero
  obtain ⟨s₁, hs₁, hgs₁⟩ := hexists_int_zero t₁ t₂ ht₁ h12 hm₁ hF_eq12
  exact hg_at_most_3 t₁ s₁ t₂ t₃ ht₁ hs₁.1 hs₁.2 h23
    (hmax_zero t₁ ht₁ hm₁) hgs₁ (hmax_zero t₂ ht₂ hm₂) (hmax_zero t₃ ht₃ hm₃)

/-- `F_1d` has at most two global maximizers on `(0, ∞)` for ANY positive `a, b, c, d`. -/
lemma F_1d_at_most_two_maximizers {a b c d k φ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hk : 1 < k) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    ∀ t₁ t₂ t₃ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < t₃ →
      (∀ t > 0, F_1d a b c d k φ t ≤ F_1d a b c d k φ t₁) →
      (∀ t > 0, F_1d a b c d k φ t ≤ F_1d a b c d k φ t₂) →
      (∀ t > 0, F_1d a b c d k φ t ≤ F_1d a b c d k φ t₃) → False := by
  by_cases hΔ : 0 ≤ a * d - b * c
  · exact F_1d_at_most_two_maximizers_ge ha hb hc hd hk hφ0 hφ1 hΔ
  · -- Swap columns `(a, b, c, d) ↦ (b, a, d, c)` and invert `t ↦ 1 / t`
    have hΔ' : 0 ≤ b * c - a * d := by linarith
    have hsymm : ∀ t > 0, F_1d b a d c k φ (1 / t) = F_1d a b c d k φ t := by
      intro t ht
      unfold F_1d
      have h1 : b + a * (1 / t) = (a + b * t) / t := by field_simp [ht.ne']; ring
      have h2 : d + c * (1 / t) = (c + d * t) / t := by field_simp [ht.ne']; ring
      have h3 : 1 + (1 / t) ^ (1 / φ) = (1 + t ^ (1 / φ)) / t ^ (1 / φ) := by
        rw [one_div, Real.inv_rpow ht.le]; field_simp [(Real.rpow_pos_of_pos ht (1 / φ)).ne']; ring
      rw [h1, h2, h3, Real.div_rpow (by positivity) ht.le, Real.div_rpow (by positivity) ht.le,
        Real.div_rpow (by positivity) (Real.rpow_pos_of_pos ht (1 / φ)).le,
        ← Real.rpow_mul ht.le, show (1 / φ) * (k * φ) = k by field_simp [hφ0.ne']]
      rw [← add_div, div_div_div_cancel_right₀ (Real.rpow_pos_of_pos ht k).ne']
    intro t₁ t₂ t₃ ht₁ h12 h23 hm₁ hm₂ hm₃
    have ht₂ : 0 < t₂ := lt_trans ht₁ h12
    have ht₃ : 0 < t₃ := lt_trans ht₂ h23
    refine F_1d_at_most_two_maximizers_ge hb ha hd hc hk hφ0 hφ1 hΔ'
      (1 / t₃) (1 / t₂) (1 / t₁) (div_pos one_pos ht₃)
      (one_div_lt_one_div_of_lt ht₂ h23) (one_div_lt_one_div_of_lt ht₁ h12) ?_ ?_ ?_
    · intro u hu
      have := hm₃ (1 / u) (div_pos one_pos hu)
      rwa [← hsymm (1 / u) (div_pos one_pos hu), one_div_one_div, ← hsymm t₃ ht₃] at this
    · intro u hu
      have := hm₂ (1 / u) (div_pos one_pos hu)
      rwa [← hsymm (1 / u) (div_pos one_pos hu), one_div_one_div, ← hsymm t₂ ht₂] at this
    · intro u hu
      have := hm₁ (1 / u) (div_pos one_pos hu)
      rwa [← hsymm (1 / u) (div_pos one_pos hu), one_div_one_div, ← hsymm t₁ ht₁] at this

/-! ### Main Theorem of This Module: At Most Two Global Maximizers of `J_nat` -/

/-- **Steps 2 & 3 of Theorem 1**: For any `θ, φ ∈ (0, 1)` and strictly positive `C`,
`J_nat θ φ C` has at most two global maximizers on `ProbDist (Bool × Bool)`. -/
theorem J_nat_at_most_two_global_maximizers {θ φ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    {C : Bool × Bool → ℝ} (hC : ∀ x, 0 < C x) :
    ∀ p₁ p₂ p₃ : ProbDist (Bool × Bool),
      (∀ q, J_nat θ φ C q ≤ J_nat θ φ C p₁) →
      (∀ q, J_nat θ φ C q ≤ J_nat θ φ C p₂) →
      (∀ q, J_nat θ φ C q ≤ J_nat θ φ C p₃) →
      p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  intro p₁ p₂ p₃ hm₁ hm₂ hm₃
  by_contra hne
  push Not at hne
  rcases hne with ⟨h12, h13, h23⟩
  set k := 1 / (1 - θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hk : 1 < k := by dsimp only [k]; rw [one_lt_div h1θ]; linarith
  have hk_pos : 0 < k := by linarith
  set a := C (false, false)
  set b := C (false, true)
  set c := C (true, false)
  set d := C (true, true)
  -- For any maximizer `p`, `s = p.snd` has `0 < s(false) < 1`, `r = p.fst` is uniquely determined by `s`,
  -- and `t = (s(true) / s(false))^φ > 0` maximizes `F_1d a b c d k φ`.
  have hparam : ∀ p : ProbDist (Bool × Bool), (∀ q, J_nat θ φ C q ≤ J_nat θ φ C p) →
      0 < p.snd.pmf false ∧ 0 < p.snd.pmf true ∧
      (∀ t > 0, F_1d a b c d k φ t ≤
        F_1d a b c d k φ ((p.snd.pmf true / p.snd.pmf false) ^ φ)) ∧
      (∀ p' : ProbDist (Bool × Bool), (∀ q, J_nat θ φ C q ≤ J_nat θ φ C p') →
        (p'.snd.pmf true / p'.snd.pmf false) ^ φ = (p.snd.pmf true / p.snd.pmf false) ^ φ →
        p' = p) := by
    intro p hmp
    obtain ⟨hp_gibbs, hPhi_max⟩ := J_nat_maximizer_eq_gibbs hθ0 hφ0 hC hmp
    -- Rewrite `Phi_rs θ φ C r s` as `A₀(s) * r(false)^θ + A₁(s) * r(true)^θ`
    have hPhi_eq_r : ∀ r s : ProbDist Bool,
        Phi_rs θ φ C r s =
          (a * (s.pmf false) ^ φ + b * (s.pmf true) ^ φ) * (r.pmf false) ^ θ +
          (c * (s.pmf false) ^ φ + d * (s.pmf true) ^ φ) * (r.pmf true) ^ θ := by
      intro r s; unfold Phi_rs
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp only [a, b, c, d]; ring
    have hPhi_eq_s : ∀ r s : ProbDist Bool,
        Phi_rs θ φ C r s =
          (a * (r.pmf false) ^ θ + c * (r.pmf true) ^ θ) * (s.pmf false) ^ φ +
          (b * (r.pmf false) ^ θ + d * (r.pmf true) ^ θ) * (s.pmf true) ^ φ := by
      intro r s; unfold Phi_rs
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp only [a, b, c, d]; ring
    -- First show `p.fst` has positive entries via `power_sum_max_unique` on `s = p.snd`
    have hA_pos : ∀ s : ProbDist Bool,
        0 < a * (s.pmf false) ^ φ + b * (s.pmf true) ^ φ ∧
        0 < c * (s.pmf false) ^ φ + d * (s.pmf true) ^ φ := by
      intro s
      have hs_sum := s.sum_one; simp only [Fintype.sum_bool] at hs_sum
      by_cases hf : s.pmf false = 0
      · have ht : 0 < s.pmf true := by linarith
        exact ⟨by rw [hf, Real.zero_rpow hφ0.ne', mul_zero, zero_add]; exact mul_pos (hC _) (Real.rpow_pos_of_pos ht φ),
               by rw [hf, Real.zero_rpow hφ0.ne', mul_zero, zero_add]; exact mul_pos (hC _) (Real.rpow_pos_of_pos ht φ)⟩
      · have hf_pos : 0 < s.pmf false := lt_of_le_of_ne (s.nonneg false) (Ne.symm hf)
        exact ⟨add_pos_of_pos_of_nonneg (mul_pos (hC _) (Real.rpow_pos_of_pos hf_pos φ))
                 (mul_nonneg (hC _).le (Real.rpow_nonneg (s.nonneg true) φ)),
               add_pos_of_pos_of_nonneg (mul_pos (hC _) (Real.rpow_pos_of_pos hf_pos φ))
                 (mul_nonneg (hC _).le (Real.rpow_nonneg (s.nonneg true) φ))⟩
    have hB_pos : ∀ r : ProbDist Bool,
        0 < a * (r.pmf false) ^ θ + c * (r.pmf true) ^ θ ∧
        0 < b * (r.pmf false) ^ θ + d * (r.pmf true) ^ θ := by
      intro r
      have hr_sum := r.sum_one; simp only [Fintype.sum_bool] at hr_sum
      by_cases hf : r.pmf false = 0
      · have ht : 0 < r.pmf true := by linarith
        exact ⟨by rw [hf, Real.zero_rpow hθ0.ne', mul_zero, zero_add]; exact mul_pos (hC _) (Real.rpow_pos_of_pos ht θ),
               by rw [hf, Real.zero_rpow hθ0.ne', mul_zero, zero_add]; exact mul_pos (hC _) (Real.rpow_pos_of_pos ht θ)⟩
      · have hf_pos : 0 < r.pmf false := lt_of_le_of_ne (r.nonneg false) (Ne.symm hf)
        exact ⟨add_pos_of_pos_of_nonneg (mul_pos (hC _) (Real.rpow_pos_of_pos hf_pos θ))
                 (mul_nonneg (hC _).le (Real.rpow_nonneg (r.nonneg true) θ)),
               add_pos_of_pos_of_nonneg (mul_pos (hC _) (Real.rpow_pos_of_pos hf_pos θ))
                 (mul_nonneg (hC _).le (Real.rpow_nonneg (r.nonneg true) θ))⟩
    -- Interiority of `p.snd`: `p.snd` maximizes `s ↦ B₀ s(false)^φ + B₁ s(true)^φ`
    have hBs := hB_pos p.fst
    obtain ⟨sStar0, sStar1, hsStar_val, hsStar_max⟩ := power_sum_max_unique hBs.1 hBs.2 hφ0 hφ1
    set sStar := a * (p.fst.pmf false) ^ θ + c * (p.fst.pmf true) ^ θ
    have hs_eq_star : p.snd.pmf false =
        (a * (p.fst.pmf false) ^ θ + c * (p.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) /
        ((a * (p.fst.pmf false) ^ θ + c * (p.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) +
         (b * (p.fst.pmf false) ^ θ + d * (p.fst.pmf true) ^ θ) ^ (1 / (1 - φ))) := by
      let sOpt := ProbDist.bernoulli (1 -
        ((a * (p.fst.pmf false) ^ θ + c * (p.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) /
         ((a * (p.fst.pmf false) ^ θ + c * (p.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) +
          (b * (p.fst.pmf false) ^ θ + d * (p.fst.pmf true) ^ θ) ^ (1 / (1 - φ)))))
        (by linarith) (by linarith)
      have hge := hPhi_max p.fst sOpt
      rw [hPhi_eq_s p.fst sOpt, hPhi_eq_s p.fst p.snd] at hge
      have hsOpt_f : sOpt.pmf false =
          (a * (p.fst.pmf false) ^ θ + c * (p.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) /
          ((a * (p.fst.pmf false) ^ θ + c * (p.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) +
           (b * (p.fst.pmf false) ^ θ + d * (p.fst.pmf true) ^ θ) ^ (1 / (1 - φ))) := by
        simp [sOpt, ProbDist.bernoulli]
      have hsOpt_t : sOpt.pmf true = 1 - sOpt.pmf false := by
        simp [sOpt, ProbDist.bernoulli]
      rw [hsOpt_t, hsOpt_f, hsStar_val] at hge
      have h1s : p.snd.pmf true = 1 - p.snd.pmf false := by
        have := p.snd.sum_one; simp only [Fintype.sum_bool] at this; linarith
      rw [h1s] at hge
      have hle := (hsStar_max (p.snd.pmf false) ⟨p.snd.nonneg false, pmf_le_one _ false⟩).1
      exact (hsStar_max (p.snd.pmf false) ⟨p.snd.nonneg false, pmf_le_one _ false⟩).2 (le_antisymm hle hge)
    have hsf_pos : 0 < p.snd.pmf false := by rw [hs_eq_star]; exact sStar0
    have hst_pos : 0 < p.snd.pmf true := by
      have := p.snd.sum_one; simp only [Fintype.sum_bool] at this
      rw [hs_eq_star] at this; linarith
    -- For any `s` with `s(false) > 0, s(true) > 0`, `max_r Φ(r, s)^k = F_1d a b c d k φ ((s(true)/s(false))^φ)`
    have hF_eval : ∀ s : ProbDist Bool, 0 < s.pmf false → 0 < s.pmf true →
        let t := (s.pmf true / s.pmf false) ^ φ
        ((a * (s.pmf false) ^ φ + b * (s.pmf true) ^ φ) ^ k +
         (c * (s.pmf false) ^ φ + d * (s.pmf true) ^ φ) ^ k) = F_1d a b c d k φ t := by
      intro s hsf hst t
      have hs_sum : s.pmf true + s.pmf false = 1 := by
        have := s.sum_one; simp only [Fintype.sum_bool] at this; exact this
      have ht_inv : t ^ (1 / φ) = s.pmf true / s.pmf false := by
        dsimp only [t]; rw [← Real.rpow_mul (div_pos hst hsf).le, mul_one_div_cancel hφ0.ne',
          Real.rpow_one]
      have hsf_eq : (s.pmf false) ^ φ = 1 / (1 + t ^ (1 / φ)) ^ φ := by
        rw [ht_inv, show 1 + s.pmf true / s.pmf false = 1 / s.pmf false by
          field_simp [hsf.ne']; linarith]
        rw [one_div (s.pmf false), Real.inv_rpow hsf.le, one_div, inv_inv]
      have hst_eq : (s.pmf true) ^ φ = t / (1 + t ^ (1 / φ)) ^ φ := by
        have h1 : (s.pmf true) ^ φ = t * (s.pmf false) ^ φ := by
          dsimp only [t]; rw [Real.div_rpow hst.le hsf.le]; field_simp [(Real.rpow_pos_of_pos hsf φ).ne']
        rw [h1, hsf_eq]; ring
      have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hst hsf) φ
      have h1t_pos : 0 < 1 + t ^ (1 / φ) := add_pos one_pos (Real.rpow_pos_of_pos ht_pos (1 / φ))
      have hden_pos : 0 < (1 + t ^ (1 / φ)) ^ φ := Real.rpow_pos_of_pos h1t_pos φ
      unfold F_1d
      rw [hsf_eq, hst_eq]
      have h1 : a * (1 / (1 + t ^ (1 / φ)) ^ φ) + b * (t / (1 + t ^ (1 / φ)) ^ φ) =
          (a + b * t) / (1 + t ^ (1 / φ)) ^ φ := by ring
      have h2 : c * (1 / (1 + t ^ (1 / φ)) ^ φ) + d * (t / (1 + t ^ (1 / φ)) ^ φ) =
          (c + d * t) / (1 + t ^ (1 / φ)) ^ φ := by ring
      have hab_pos : 0 < a + b * t := add_pos (hC _) (mul_pos (hC _) ht_pos)
      have hcd_pos : 0 < c + d * t := add_pos (hC _) (mul_pos (hC _) ht_pos)
      rw [h1, h2, Real.div_rpow hab_pos.le hden_pos.le,
        Real.div_rpow hcd_pos.le hden_pos.le, ← Real.rpow_mul h1t_pos.le,
        mul_comm φ k, ← add_div]
    -- Also for any `p'` maximizing `J_nat`, `Phi_rs θ φ C p'.fst p'.snd = (F_1d ... t')^(1/k)`
    have hPhi_eq_F : ∀ q : ProbDist (Bool × Bool), (∀ q', J_nat θ φ C q' ≤ J_nat θ φ C q) →
        0 < q.snd.pmf false → 0 < q.snd.pmf true →
        Phi_rs θ φ C q.fst q.snd =
          (F_1d a b c d k φ ((q.snd.pmf true / q.snd.pmf false) ^ φ)) ^ (1 / k) ∧
        q.fst.pmf false =
          (a * (q.snd.pmf false) ^ φ + b * (q.snd.pmf true) ^ φ) ^ k /
          ((a * (q.snd.pmf false) ^ φ + b * (q.snd.pmf true) ^ φ) ^ k +
           (c * (q.snd.pmf false) ^ φ + d * (q.snd.pmf true) ^ φ) ^ k) := by
      intro q hmq hqf hqt
      obtain ⟨_, hPhi_q⟩ := J_nat_maximizer_eq_gibbs hθ0 hφ0 hC hmq
      have hAs := hA_pos q.snd
      obtain ⟨r0, r1, hr_val, hr_max⟩ := power_sum_max_unique hAs.1 hAs.2 hθ0 hθ1
      let rOpt := ProbDist.bernoulli (1 -
        ((a * (q.snd.pmf false) ^ φ + b * (q.snd.pmf true) ^ φ) ^ k /
         ((a * (q.snd.pmf false) ^ φ + b * (q.snd.pmf true) ^ φ) ^ k +
          (c * (q.snd.pmf false) ^ φ + d * (q.snd.pmf true) ^ φ) ^ k)))
        (by linarith) (by linarith)
      have hge := hPhi_q rOpt q.snd
      rw [hPhi_eq_r rOpt q.snd, hPhi_eq_r q.fst q.snd] at hge
      have hrOpt_f : rOpt.pmf false =
          (a * (q.snd.pmf false) ^ φ + b * (q.snd.pmf true) ^ φ) ^ k /
          ((a * (q.snd.pmf false) ^ φ + b * (q.snd.pmf true) ^ φ) ^ k +
           (c * (q.snd.pmf false) ^ φ + d * (q.snd.pmf true) ^ φ) ^ k) := by
        simp [rOpt, ProbDist.bernoulli]
      have hrOpt_t : rOpt.pmf true = 1 - rOpt.pmf false := by simp [rOpt, ProbDist.bernoulli]
      rw [hrOpt_t, hrOpt_f, hr_val] at hge
      have h1r : q.fst.pmf true = 1 - q.fst.pmf false := by
        have := q.fst.sum_one; simp only [Fintype.sum_bool] at this; linarith
      rw [h1r] at hge
      have hle := (hr_max (q.fst.pmf false) ⟨q.fst.nonneg false, pmf_le_one _ false⟩).1
      have hEq := le_antisymm hle hge
      have hrf := (hr_max (q.fst.pmf false) ⟨q.fst.nonneg false, pmf_le_one _ false⟩).2 hEq
      refine ⟨?_, hrf⟩
      rw [hPhi_eq_r q.fst q.snd, h1r, hEq, hF_eval q.snd hqf hqt]
    have hp_F := hPhi_eq_F p hmp hsf_pos hst_pos
    refine ⟨hsf_pos, hst_pos, ?_, ?_⟩
    · -- `t = (p.snd(true)/p.snd(false))^φ` maximizes `F_1d` over all `u > 0`
      intro u hu
      set sf := 1 / (1 + u ^ (1 / φ))
      set st := u ^ (1 / φ) / (1 + u ^ (1 / φ))
      have hden : 0 < 1 + u ^ (1 / φ) := add_pos one_pos (Real.rpow_pos_of_pos hu (1 / φ))
      have hsf_p : 0 < sf := div_pos one_pos hden
      have hst_p : 0 < st := div_pos (Real.rpow_pos_of_pos hu (1 / φ)) hden
      have hsum_s : st + sf = 1 := by dsimp only [sf, st]; rw [← add_div, add_comm, div_self hden.ne']
      let s_u := ProbDist.bernoulli st hst_p.le (by linarith)
      have hs_u_f : s_u.pmf false = sf := by simp [s_u, ProbDist.bernoulli]; linarith
      have hs_u_t : s_u.pmf true = st := by simp [s_u, ProbDist.bernoulli]
      have hu_eq : (s_u.pmf true / s_u.pmf false) ^ φ = u := by
        rw [hs_u_t, hs_u_f]; dsimp only [sf, st]
        rw [div_div_div_cancel_right₀ hden.ne', div_one, ← Real.rpow_mul hu.le,
          one_div_mul_cancel hφ0.ne', Real.rpow_one]
      have hAs := hA_pos s_u
      obtain ⟨r0, r1, hr_val, _⟩ := power_sum_max_unique hAs.1 hAs.2 hθ0 hθ1
      let r_u := ProbDist.bernoulli (1 -
        ((a * (s_u.pmf false) ^ φ + b * (s_u.pmf true) ^ φ) ^ k /
         ((a * (s_u.pmf false) ^ φ + b * (s_u.pmf true) ^ φ) ^ k +
          (c * (s_u.pmf false) ^ φ + d * (s_u.pmf true) ^ φ) ^ k)))
        (by linarith) (by linarith)
      have hle := hPhi_max r_u s_u
      rw [hPhi_eq_r r_u s_u, hp_F.1] at hle
      have hru_f : r_u.pmf false =
          (a * (s_u.pmf false) ^ φ + b * (s_u.pmf true) ^ φ) ^ k /
          ((a * (s_u.pmf false) ^ φ + b * (s_u.pmf true) ^ φ) ^ k +
           (c * (s_u.pmf false) ^ φ + d * (s_u.pmf true) ^ φ) ^ k) := by
        simp [r_u, ProbDist.bernoulli]
      have hru_t : r_u.pmf true = 1 - r_u.pmf false := by simp [r_u, ProbDist.bernoulli]
      rw [hru_t, hru_f, hr_val, hF_eval s_u (by rw [hs_u_f]; exact hsf_p) (by rw [hs_u_t]; exact hst_p),
        hu_eq] at hle
      have hF_u_pos : 0 < F_1d a b c d k φ u := by
        rw [← hu_eq, ← hF_eval s_u (by rw [hs_u_f]; exact hsf_p) (by rw [hs_u_t]; exact hst_p)]
        exact add_pos (Real.rpow_pos_of_pos hAs.1 k) (Real.rpow_pos_of_pos hAs.2 k)
      have hF_p_pos : 0 < F_1d a b c d k φ ((p.snd.pmf true / p.snd.pmf false) ^ φ) := by
        rw [← hF_eval p.snd hsf_pos hst_pos]
        exact add_pos (Real.rpow_pos_of_pos (hA_pos p.snd).1 k) (Real.rpow_pos_of_pos (hA_pos p.snd).2 k)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hF_u_pos.le (1 / k)) hle hk_pos.le
      rw [← Real.rpow_mul hF_u_pos.le, ← Real.rpow_mul hF_p_pos.le,
        one_div_mul_cancel hk_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
      exact hpow
    · -- Injectivity: if `p'` also maximizes `J_nat` with the same `t`, then `p' = p`
      intro p' hmp' ht_eq
      obtain ⟨hp'_gibbs, _⟩ := J_nat_maximizer_eq_gibbs hθ0 hφ0 hC hmp'
      -- First `p'.snd = p.snd` from `t' = t`
      have hp's_pos : 0 < p'.snd.pmf false ∧ 0 < p'.snd.pmf true := by
        -- Same interiority argument for `p'`
        obtain ⟨_, hPhi_p'⟩ := J_nat_maximizer_eq_gibbs hθ0 hφ0 hC hmp'
        have hBs' := hB_pos p'.fst
        obtain ⟨s0', s1', hs_val', hs_max'⟩ := power_sum_max_unique hBs'.1 hBs'.2 hφ0 hφ1
        let sOpt' := ProbDist.bernoulli (1 -
          ((a * (p'.fst.pmf false) ^ θ + c * (p'.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) /
           ((a * (p'.fst.pmf false) ^ θ + c * (p'.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) +
            (b * (p'.fst.pmf false) ^ θ + d * (p'.fst.pmf true) ^ θ) ^ (1 / (1 - φ)))))
          (by linarith) (by linarith)
        have hge := hPhi_p' p'.fst sOpt'
        rw [hPhi_eq_s p'.fst sOpt', hPhi_eq_s p'.fst p'.snd] at hge
        have hf' : sOpt'.pmf false =
            (a * (p'.fst.pmf false) ^ θ + c * (p'.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) /
            ((a * (p'.fst.pmf false) ^ θ + c * (p'.fst.pmf true) ^ θ) ^ (1 / (1 - φ)) +
             (b * (p'.fst.pmf false) ^ θ + d * (p'.fst.pmf true) ^ θ) ^ (1 / (1 - φ))) := by
          simp [sOpt', ProbDist.bernoulli]
        have ht' : sOpt'.pmf true = 1 - sOpt'.pmf false := by simp [sOpt', ProbDist.bernoulli]
        rw [ht', hf', hs_val'] at hge
        have h1s' : p'.snd.pmf true = 1 - p'.snd.pmf false := by
          have := p'.snd.sum_one; simp only [Fintype.sum_bool] at this; linarith
        rw [h1s'] at hge
        have hEq := (hs_max' (p'.snd.pmf false) ⟨p'.snd.nonneg false, pmf_le_one _ false⟩).2
          (le_antisymm (hs_max' _ ⟨p'.snd.nonneg false, pmf_le_one _ false⟩).1 hge)
        exact ⟨by rw [hEq]; exact s0', by linarith⟩
      have hratio_eq : p'.snd.pmf true / p'.snd.pmf false = p.snd.pmf true / p.snd.pmf false := by
        have h1 := congrArg (fun x => x ^ (1 / φ)) ht_eq
        rw [← Real.rpow_mul (div_pos hp's_pos.2 hp's_pos.1).le,
          ← Real.rpow_mul (div_pos hst_pos hsf_pos).le,
          mul_one_div_cancel hφ0.ne', Real.rpow_one, Real.rpow_one] at h1
        exact h1
      have hs_eq : p'.snd = p.snd := by
        have h1 : p'.snd.pmf true + p'.snd.pmf false = 1 := by
          have := p'.snd.sum_one; simp only [Fintype.sum_bool] at this; exact this
        have h2 : p.snd.pmf true + p.snd.pmf false = 1 := by
          have := p.snd.sum_one; simp only [Fintype.sum_bool] at this; exact this
        have hf_eq : p'.snd.pmf false = p.snd.pmf false := by
          rw [div_eq_div_iff hp's_pos.1.ne' hsf_pos.ne'] at hratio_eq
          nlinarith
        apply probDist_ext; intro b; cases b
        · exact hf_eq
        · linarith
      have hr_eq : p'.fst = p.fst := by
        have hp'_F := (hPhi_eq_F p' hmp' hp's_pos.1 hp's_pos.2).2
        rw [hs_eq] at hp'_F
        have h1 : p'.fst.pmf true + p'.fst.pmf false = 1 := by
          have := p'.fst.sum_one; simp only [Fintype.sum_bool] at this; exact this
        have h2 : p.fst.pmf true + p.fst.pmf false = 1 := by
          have := p.fst.sum_one; simp only [Fintype.sum_bool] at this; exact this
        apply probDist_ext; intro b; cases b
        · rw [hp'_F, hp_F.2]
        · linarith [hp'_F, hp_F.2]
      rw [hp'_gibbs, hp_gibbs, hr_eq, hs_eq]
  obtain ⟨hs1f, hs1t, hF1, hinj1⟩ := hparam p₁ hm₁
  obtain ⟨hs2f, hs2t, hF2, hinj2⟩ := hparam p₂ hm₂
  obtain ⟨hs3f, hs3t, hF3, _⟩ := hparam p₃ hm₃
  set t₁ := (p₁.snd.pmf true / p₁.snd.pmf false) ^ φ
  set t₂ := (p₂.snd.pmf true / p₂.snd.pmf false) ^ φ
  set t₃ := (p₃.snd.pmf true / p₃.snd.pmf false) ^ φ
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos (div_pos hs1t hs1f) φ
  have ht₂ : 0 < t₂ := Real.rpow_pos_of_pos (div_pos hs2t hs2f) φ
  have ht₃ : 0 < t₃ := Real.rpow_pos_of_pos (div_pos hs3t hs3f) φ
  have hne12 : t₁ ≠ t₂ := fun h => h12 (hinj2 p₁ hm₁ h)
  have hne13 : t₁ ≠ t₃ := fun h => h13 (hinj1 p₃ hm₃ h.symm).symm
  have hne23 : t₂ ≠ t₃ := fun h => h23 (hinj2 p₃ hm₃ h.symm).symm
  -- Sort the three distinct positive numbers `t₁, t₂, t₃` into `u₁ < u₂ < u₃`
  rcases lt_or_gt_of_ne hne12 with h12' | h21'
  · rcases lt_or_gt_of_ne hne23 with h23' | h32'
    · exact F_1d_at_most_two_maximizers (hC _) (hC _) (hC _) (hC _) hk hφ0 hφ1 t₁ t₂ t₃ ht₁ h12' h23' hF1 hF2 hF3
    · rcases lt_or_gt_of_ne hne13 with h13' | h31'
      · exact F_1d_at_most_two_maximizers (hC _) (hC _) (hC _) (hC _) hk hφ0 hφ1 t₁ t₃ t₂ ht₁ h13' h32' hF1 hF3 hF2
      · exact F_1d_at_most_two_maximizers (hC _) (hC _) (hC _) (hC _) hk hφ0 hφ1 t₃ t₁ t₂ ht₃ h31' h12' hF3 hF1 hF2
  · rcases lt_or_gt_of_ne hne13 with h13' | h31'
    · exact F_1d_at_most_two_maximizers (hC _) (hC _) (hC _) (hC _) hk hφ0 hφ1 t₂ t₁ t₃ ht₂ h21' h13' hF2 hF1 hF3
    · rcases lt_or_gt_of_ne hne23 with h23' | h32'
      · exact F_1d_at_most_two_maximizers (hC _) (hC _) (hC _) (hC _) hk hφ0 hφ1 t₂ t₃ t₁ ht₂ h23' h31' hF2 hF3 hF1
      · exact F_1d_at_most_two_maximizers (hC _) (hC _) (hC _) (hC _) hk hφ0 hφ1 t₃ t₂ t₁ ht₃ h32' h21' hF3 hF2 hF1

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
