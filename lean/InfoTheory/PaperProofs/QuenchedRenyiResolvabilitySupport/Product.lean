import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Channel

/-!
# The `n`-letter memoryless channel

`n` uses of a DMC `W` with i.i.d. input law `P` form a one-shot channel on
`Fin n → X`; we identify its output law, likelihood ratios and moments.
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Product input law `P^{⊗n}`. -/
noncomputable def prodP (P : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun x => ∏ k, P (x k)

/-- Memoryless channel `W^{⊗n}`. -/
noncomputable def prodW (W : X → Y → ℝ) (n : ℕ) : (Fin n → X) → (Fin n → Y) → ℝ :=
  fun x y => ∏ k, W (x k) (y k)

/-- Single-letter moment `a_r(x) = ∑_y P_Y(y) (W(y|x)/P_Y(y))^r`. -/
noncomputable def aMom (P : X → ℝ) (W : X → Y → ℝ) (r : ℝ) (x : X) : ℝ := lrMoment P W r x

theorem prodP_nonneg (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (n : ℕ) (x : Fin n → X) :
    0 ≤ prodP P n x := Finset.prod_nonneg fun k _ => hP _

theorem sum_prod_fun {Z : Type*} [Fintype Z] (n : ℕ) (f : Z → ℝ) :
    ∑ z : Fin n → Z, ∏ k, f (z k) = (∑ z, f z) ^ n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) z => f z)]
  simp

theorem prodP_sum (P : X → ℝ) (hP1 : ∑ x, P x = 1) (n : ℕ) : ∑ x, prodP P n x = 1 := by
  unfold prodP; rw [sum_prod_fun, hP1, one_pow]

theorem prodW_nonneg (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (n : ℕ) (x : Fin n → X)
    (y : Fin n → Y) : 0 ≤ prodW W n x y := Finset.prod_nonneg fun k _ => hW _ _

theorem prodW_sum (W : X → Y → ℝ) (hW1 : ∀ x, ∑ y, W x y = 1) (n : ℕ) (x : Fin n → X) :
    ∑ y, prodW W n x y = 1 := by
  unfold prodW
  rw [← Fintype.prod_sum (fun k y => W (x k) y)]
  simp [hW1]

theorem prod_outLaw (P : X → ℝ) (W : X → Y → ℝ) (n : ℕ) (y : Fin n → Y) :
    outLaw (prodP P n) (prodW W n) y = ∏ k, outLaw P W (y k) := by
  unfold outLaw prodP prodW
  rw [Fintype.prod_sum (fun k x => P x * W x (y k))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]

theorem prod_outLaw_pos (P : X → ℝ) (W : X → Y → ℝ) (hν : ∀ y, 0 < outLaw P W y) (n : ℕ)
    (y : Fin n → Y) : 0 < outLaw (prodP P n) (prodW W n) y := by
  rw [prod_outLaw]; exact Finset.prod_pos fun k _ => hν _

theorem prod_lr (P : X → ℝ) (W : X → Y → ℝ) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    lr (prodP P n) (prodW W n) x y = ∏ k, lr P W (x k) (y k) := by
  unfold lr
  rw [prod_outLaw, prodW, ← Finset.prod_div_distrib]

theorem prod_lrMoment (P : X → ℝ) (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hν : ∀ y, 0 < outLaw P W y) (r : ℝ) (n : ℕ) (x : Fin n → X) :
    lrMoment (prodP P n) (prodW W n) r x = ∏ k, aMom P W r (x k) := by
  unfold lrMoment aMom lrMoment
  simp_rw [prod_outLaw, prod_lr]
  rw [Fintype.prod_sum (fun k y => outLaw P W y * lr P W (x k) y ^ r)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, ← Real.finsetProd_rpow _ _ (fun k _ => lr_nonneg P W hW hν _ _)]

theorem prod_outLaw_ge (P : X → ℝ) (W : X → Y → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hmν : ∀ y, m ≤ outLaw P W y) (n : ℕ) (y : Fin n → Y) :
    m ^ n ≤ outLaw (prodP P n) (prodW W n) y := by
  rw [prod_outLaw]
  calc m ^ n = ∏ _k : Fin n, m := by simp
    _ ≤ ∏ k, outLaw P W (y k) := Finset.prod_le_prod₀ (fun _ _ => hm) (fun k _ => hmν _)

/-- `B_r` for the `n`-letter channel as an i.i.d. expectation over input sequences. -/
theorem prod_Bfun (P : X → ℝ) (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hν : ∀ y, 0 < outLaw P W y) (r : ℝ) (n M : ℕ) :
    Bfun (prodP P n) (prodW W n) r M =
      M * iidExp P n (fun x => min 1 ((∏ k, aMom P W r (x k)) / (M : ℝ) ^ r)) := by
  unfold Bfun
  simp_rw [prod_lrMoment P W hW hν]
  rfl

theorem prod_Bprime (P : X → ℝ) (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hν : ∀ y, 0 < outLaw P W y) (r : ℝ) (n M : ℕ) :
    Bprime (prodP P n) (prodW W n) r M =
      M * iidExp P n (fun x => if (4:ℝ) ^ r ≤ ∏ k, aMom P W r (x k) then
        min 1 ((∏ k, aMom P W r (x k)) / (M : ℝ) ^ r) else 0) := by
  unfold Bprime
  simp_rw [prod_lrMoment P W hW hν]
  rfl

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
