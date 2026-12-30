import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Binary witnesses for failure of global hybrid subadditivity. All finite-channel
information below is in nats with uniform input. The KL and half-Pearson formulas
are specialized to uniform output, which is verified separately for all three channels. -/
open Finset
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
variable {q : ℕ} {Y : Type} [Fintype Y]

def goodChannel (W : Fin q → Y → ℝ) : Prop :=
  (∀ i y, 0 < W i y) ∧ (∀ i, ∑ y, W i y = 1) ∧
    ∀ y, (∑ i, W i y) / q = 1 / (Fintype.card Y : ℝ)

def uKL (W : Fin q → Y → ℝ) : ℝ :=
  (∑ i, ∑ y, W i y * Real.log (Fintype.card Y * W i y)) / q

def uChi (W : Fin q → Y → ℝ) : ℝ :=
  ((∑ i, ∑ y, (Fintype.card Y : ℝ) * W i y ^ 2) / q - 1) / 2

def uHybrid (c : ℝ) (W : Fin q → Y → ℝ) := uKL W + c * uChi W

def pairChannel (W V : Fin q → Bool → ℝ) (i : Fin q) (y : Bool × Bool) :=
  W i y.1 * V i y.2

def outMI (W V : Fin q → Bool → ℝ) : ℝ :=
  ∑ y : Bool × Bool, let p := (∑ i, pairChannel W V i y) / (q : ℝ)
                    let a := (∑ i, W i y.1) / (q : ℝ)
                    let b := (∑ i, V i y.2) / (q : ℝ)
                    p * Real.log (p / (a * b))

private theorem pair_KL {W V : Fin q → Bool → ℝ}
    (h : goodChannel W) (k : goodChannel V) :
    uKL (pairChannel W V) = uKL W + uKL V := by
  unfold uKL
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have e (y z : Bool) :
      Real.log (↑(Fintype.card (Bool × Bool)) * pairChannel W V i (y,z)) =
        Real.log (↑(Fintype.card Bool) * W i y) + Real.log (↑(Fintype.card Bool) * V i z) := by
    rw [← Real.log_mul (by exact mul_ne_zero (by norm_num) (h.1 i y).ne') (by exact mul_ne_zero (by norm_num) (k.1 i z).ne')]
    simp [pairChannel]; ring_nf
  rw [Fintype.sum_prod_type]
  simp_rw [e]
  have hw := h.2.1 i
  have hv := k.2.1 i
  simp only [pairChannel, Fintype.sum_bool] at hw hv ⊢
  rw [show W i false = 1 - W i true by linarith,
    show V i false = 1 - V i true by linarith]
  ring

private def signBit (y : Bool) : ℝ := if y then 1 else -1

private def W (n : ℕ) (i : Fin (n+3)) (y : Bool) :=
  (1 + signBit y * (if i.val = 0 then 1 else if i.val = 1 then -1 else 0) / 4) / 2

private def V (n : ℕ) (i : Fin (n+3)) (y : Bool) :=
  (1 + signBit y * (if i.val < 2 then 1 else if i.val = 2 then -2 else 0) / 4) / 2

private theorem goodW (n : ℕ) : goodChannel (W n) := by
  refine ⟨fun i y => ?_, fun i => ?_, fun y => ?_⟩
  · cases y <;> unfold W <;> split_ifs <;> norm_num [signBit]
  · simp [W, signBit, Fintype.sum_bool]; split_ifs <;> norm_num
  · simp [W, Fin.sum_univ_succ]; field_simp; ring

private theorem goodV (n : ℕ) : goodChannel (V n) := by
  refine ⟨fun i y => ?_, fun i => ?_, fun y => ?_⟩
  · cases y <;> unfold V <;> split_ifs <;> norm_num [signBit]
  · simp [V, signBit, Fintype.sum_bool]; split_ifs <;> norm_num
  · simp [V, Fin.sum_univ_succ]; field_simp; ring

private theorem goodPair (n : ℕ) : goodChannel (pairChannel (W n) (V n)) := by
  refine ⟨fun i y => mul_pos ((goodW n).1 i _) ((goodV n).1 i _), fun i => ?_, fun y => ?_⟩
  · simp only [mul_one, pairChannel, Fintype.sum_prod_type, ← mul_sum, (goodW n).2.1, (goodV n).2.1]
  · simp [pairChannel, W, V, Fin.sum_univ_succ]; field_simp; ring

private theorem chi_gap (n : ℕ) :
    uChi (pairChannel (W n) (V n)) - uChi (W n) - uChi (V n) =
      1 / (256 * ((n : ℝ) + 3)) := by
  simp [uChi, W, V, pairChannel, Fintype.sum_prod_type, Fintype.sum_bool,
    signBit, Fin.sum_univ_succ]
  field_simp
  ring

theorem binary_obstruction (hq : 3 ≤ q) (c : ℝ) (hc : 0 < c) :
    ∃ A B : Fin q → Bool → ℝ, goodChannel A ∧ goodChannel B ∧
      goodChannel (pairChannel A B) ∧ outMI A B = 0 ∧
      uChi A + uChi B < uChi (pairChannel A B) ∧
      uHybrid c A + uHybrid c B < uHybrid c (pairChannel A B) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq
  refine ⟨W n, V n, goodW n, goodV n, goodPair n, ?_, ?_, ?_⟩
  · unfold outMI
    apply sum_eq_zero
    intro y _
    dsimp only
    rw [(goodPair n).2.2, (goodW n).2.2, (goodV n).2.2]
    norm_num
  · have h := chi_gap n
    have hpos : 0 < 1 / (256 * ((n : ℝ) + 3)) := by positivity
    linarith
  · unfold uHybrid
    rw [pair_KL (goodW n) (goodV n)]
    have h : 0 < uChi (pairChannel (W n) (V n)) - uChi (W n) - uChi (V n) := by
      rw [chi_gap]; positivity
    linarith only [mul_pos hc h]

run_cmd do
  for result in #[``binary_obstruction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

