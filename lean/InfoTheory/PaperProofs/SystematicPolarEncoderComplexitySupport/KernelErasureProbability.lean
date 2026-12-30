import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ErasurePatterns
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureTail
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureThreshold

/-! The actual probability of losing one coefficient on the erasure channel. -/

open InfoTheory.PaperProofs.ReedMullerWeightPlateaus (erasureMass erasureMass_sum)
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem erasureMass_cons (z : ℝ) {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    erasureMass z (Fin.cons b v) = (if b then z else 1 - z) * erasureMass z v := by
  rw [erasureMass, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, erasureMass]

private theorem erasureCount_cons_false {n : ℕ} (v : Fin n → Bool) :
    (List.ofFn (Fin.cons false v)).count true = (List.ofFn v).count true := by
  simp

private theorem erasureCount_cons_true {n : ℕ} (v : Fin n → Bool) :
    (List.ofFn (Fin.cons true v)).count true = (List.ofFn v).count true + 1 := by
  simp

/-- The exact independent erasure-pattern sum follows the binomial tail recursion. -/
theorem kernelErasureTail_eq_patternProbability (z : ℝ) (n k : ℕ) :
    kernelErasureTail z n k =
      ∑ w : Fin n → Bool, if k ≤ (List.ofFn w).count true then erasureMass z w else 0 := by
  classical
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [kernelErasureTail, erasureMass]
    | succ k => simp [kernelErasureTail]
  | succ n ih =>
    cases k with
    | zero => simp [kernelErasureTail, erasureMass_sum]
    | succ k =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
      rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [e, Fin.consEquiv_apply, erasureMass_cons, erasureCount_cons_false, erasureCount_cons_true,
        Nat.succ_le_succ_iff, Bool.false_eq_true, ite_false, ite_true]
      have hFactor (a : ℝ) (j : ℕ) (w : Fin n → Bool) :
          (if j ≤ (List.ofFn w).count true then a * erasureMass z w else 0) =
            a * (if j ≤ (List.ofFn w).count true then erasureMass z w else 0) := by
        split_ifs <;> simp
      simp_rw [hFactor, ← Finset.mul_sum, ← ih]
      rw [kernelErasureTail]

theorem erasureCount_eq_card {n : ℕ} (w : Fin n → Bool) :
    (List.ofFn w).count true = (Finset.univ.filter (fun j => w j = true)).card := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨b, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective w
    change (List.ofFn (Fin.cons b v)).count true =
      ∑ i : Fin (n + 1), if (Fin.cons b v : Fin (n + 1) → Bool) i = true then (1 : ℕ) else 0
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, ← ih v]
    cases b
    · simp
    · simp [Nat.add_comm]

/-- The received coordinates of a particular erasure mask. -/
def kernelReceived {n : ℕ} (w : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun j => w j = false)

theorem kernelReceived_card_add_erasureCount {n : ℕ} (w : Fin n → Bool) :
    (kernelReceived w).card + (List.ofFn w).count true = n := by
  rw [erasureCount_eq_card, kernelReceived]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => w j = false)
  simpa only [Bool.eq_true_eq_not_eq_false, Finset.card_univ, Fintype.card_fin] using h

/-- The exact synthetic erasure probability of an arbitrary linear kernel. -/
noncomputable def kernelSyntheticErasure {F : Type*} [Field F] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) F) (z : ℝ) (i : Fin n) : ℝ := by
  classical
  exact ∑ w : Fin n → Bool, if ¬kernelTailRecovers G i (kernelReceived w) then erasureMass z w else 0

/-- The rank argument gives exactly the binomial tail for the MDS kernel. -/
theorem kernelSyntheticErasure_mds {F : Type*} [Field F] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) F) (hMds : kernelMdsTailDistance G) (z : ℝ) (i : Fin n) :
    kernelSyntheticErasure G z i = kernelErasureTail z n (i.val + 1) := by
  classical
  rw [kernelErasureTail_eq_patternProbability, kernelSyntheticErasure]
  apply Finset.sum_congr rfl
  intro w _
  have hCount := kernelReceived_card_add_erasureCount w
  have he : (¬kernelTailRecovers G i (kernelReceived w)) ↔ i.val + 1 ≤ (List.ofFn w).count true := by
    rw [kernelTailRecovers_iff_card G hMds]
    have := i.isLt
    omega
  exact if_congr he rfl rfl

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
