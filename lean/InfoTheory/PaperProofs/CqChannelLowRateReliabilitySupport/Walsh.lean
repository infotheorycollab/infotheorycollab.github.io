import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryPairTriple

/-!
# Walsh–Fourier analysis on `{0,1}^n` (for Lemma 3)

* `chi S x = (-1)^{|S ∩ supp x|}`, `wal g x = ∑_S g(S) χ_S(x)`.
* `wal_mul`: pointwise products correspond to the twisted convolution
  `conv g h T = ∑_S g(S) h(S ∆ T)`, which preserves nonnegative coefficients.
* `delsarte`: for nonnegative coefficients `c`,
  `∑_{a,b} wal c (x_a ⊕ x_b) ≥ c(∅) M²`.
* `wal_weight`: `wal (a1 α) x = α + (n - 2|x|)/2`, the Walsh expansion of an affine function of the
  Hamming weight.
* `conv_a1_rad`: `conv (a1 α) (rad γ) T = α γ_{|T|} + (|T| γ_{|T|-1} + (n - |T|) γ_{|T|+1})/2`
  (the Krawtchouk three-term recurrence).
-/

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {n : ℕ}

/-- Walsh character `χ_S(x) = (-1)^{|S ∩ supp x|}`. -/
noncomputable def chi (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ t, if t ∈ S ∧ x t = true then -1 else 1

/-- Coordinatewise exclusive or. -/
def bxor (x y : Fin n → Bool) : Fin n → Bool := fun t => xor (x t) (y t)

lemma chi_empty (x : Fin n → Bool) : chi ∅ x = 1 := by simp [chi]

lemma chi_mul (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Finset.mem_symmDiff]
  by_cases hS : t ∈ S <;> by_cases hT : t ∈ T <;> cases x t <;> simp [hS, hT]

lemma chi_xor (S : Finset (Fin n)) (x y : Fin n → Bool) :
    chi S (bxor x y) = chi S x * chi S y := by
  unfold chi bxor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases hS : t ∈ S <;> cases x t <;> cases y t <;> simp [hS]

/-- `χ_S(x) = ∏_{t ∈ S} (±1)`. -/
lemma chi_eq_prod (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x = ∏ t ∈ S, (if x t = true then (-1 : ℝ) else 1) := by
  unfold chi
  simp_rw [ite_and]
  rw [Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]

lemma chi_single (t : Fin n) (x : Fin n → Bool) :
    chi {t} x = if x t = true then -1 else 1 := by
  rw [chi_eq_prod, Finset.prod_singleton]

/-- Walsh function with coefficient vector `g`. -/
noncomputable def wal (g : Finset (Fin n) → ℝ) (x : Fin n → Bool) : ℝ := ∑ S, g S * chi S x

/-- Twisted convolution of coefficient vectors. -/
noncomputable def conv (g h : Finset (Fin n) → ℝ) (T : Finset (Fin n)) : ℝ :=
  ∑ S, g S * h (symmDiff S T)

/-- The involution `T ↦ S ∆ T`. -/
def sdEquiv (S : Finset (Fin n)) : Finset (Fin n) ≃ Finset (Fin n) where
  toFun T := symmDiff S T
  invFun T := symmDiff S T
  left_inv T := symmDiff_symmDiff_cancel_left S T
  right_inv T := symmDiff_symmDiff_cancel_left S T

lemma wal_mul (g h : Finset (Fin n) → ℝ) (x : Fin n → Bool) :
    wal g x * wal h x = wal (conv g h) x := by
  unfold wal conv
  calc (∑ S, g S * chi S x) * (∑ S', h S' * chi S' x)
      = ∑ S, ∑ S', g S * h S' * chi (symmDiff S S') x := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
        rw [← chi_mul]; ring
    _ = ∑ S, ∑ T, g S * h (symmDiff S T) * chi T x := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← (sdEquiv S).sum_comp]
        refine Finset.sum_congr rfl fun T _ => ?_
        simp only [sdEquiv, Equiv.coe_fn_mk, symmDiff_symmDiff_cancel_left]
    _ = ∑ T, (∑ S, g S * h (symmDiff S T)) * chi T x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_mul]

lemma conv_nonneg {g h : Finset (Fin n) → ℝ} (hg : ∀ S, 0 ≤ g S) (hh : ∀ S, 0 ≤ h S)
    (T : Finset (Fin n)) : 0 ≤ conv g h T :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hg S) (hh _)

lemma conv_empty (g h : Finset (Fin n) → ℝ) : conv g h ∅ = ∑ S, g S * h S := by
  unfold conv
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [show symmDiff S (∅ : Finset (Fin n)) = S from symmDiff_bot S]

/-- **Delsarte-type inequality**: for nonnegative coefficients,
`∑_{a,b} wal c (x_a ⊕ x_b) ≥ c(∅) M²`. -/
theorem delsarte {M : ℕ} (c : Finset (Fin n) → ℝ) (hc : ∀ S, 0 ≤ c S)
    (L : Fin M → Fin n → Bool) :
    c ∅ * (M : ℝ) ^ 2 ≤ ∑ a, ∑ b, wal c (bxor (L a) (L b)) := by
  have h : ∑ a, ∑ b, wal c (bxor (L a) (L b)) = ∑ S, c S * (∑ a, chi S (L a)) ^ 2 := by
    calc ∑ a, ∑ b, wal c (bxor (L a) (L b))
        = ∑ a, ∑ b, ∑ S, c S * (chi S (L a) * chi S (L b)) := by simp only [wal, chi_xor]
      _ = ∑ a, ∑ S, ∑ b, c S * (chi S (L a) * chi S (L b)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ S, ∑ a, ∑ b, c S * (chi S (L a) * chi S (L b)) := Finset.sum_comm
      _ = ∑ S, c S * (∑ a, chi S (L a)) ^ 2 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  rw [h]
  have h0 : c ∅ * (∑ a, chi ∅ (L a)) ^ 2 = c ∅ * (M : ℝ) ^ 2 := by
    simp [chi_empty]
  rw [← h0]
  exact Finset.single_le_sum (f := fun S => c S * (∑ a, chi S (L a)) ^ 2)
    (fun S _ => mul_nonneg (hc S) (sq_nonneg _)) (Finset.mem_univ _)

/-! ## Singletons, the weight function and the three-term recurrence -/

lemma sum_card_one (φ : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n), (if S.card = 1 then φ S else 0) = ∑ t, φ {t} := by
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) =
      Finset.univ.map ⟨fun t : Fin n => ({t} : Finset (Fin n)), Finset.singleton_injective⟩ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.card_eq_one]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
  rw [this, Finset.sum_map]
  rfl

/-- Coefficients of the affine function `α + (n - 2|x|)/2 = α + ∑_t χ_t(x)/2`. -/
noncomputable def a1 (α : ℝ) : Finset (Fin n) → ℝ :=
  fun S => (if S = ∅ then α else 0) + (if S.card = 1 then 1 / 2 else 0)

lemma sum_sign (x : Fin n → Bool) :
    ∑ t : Fin n, (if x t = true then (-1 : ℝ) else 1) = (n : ℝ) - 2 * hwt x := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun t : Fin n => x t = true)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have hcR : ((Finset.univ.filter fun t : Fin n => x t = true).card : ℝ) +
      ((Finset.univ.filter fun t : Fin n => ¬ x t = true).card : ℝ) = n := by exact_mod_cast hc
  unfold hwt
  linarith

lemma wal_a1 (α : ℝ) (x : Fin n → Bool) : wal (a1 α) x = α + ((n : ℝ) - 2 * hwt x) / 2 := by
  unfold wal a1
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin n)), if_pos (Finset.mem_univ _),
    chi_empty, mul_one, sum_card_one (fun S => 1 / 2 * chi S x)]
  simp only [chi_single]
  rw [← Finset.mul_sum, sum_sign]
  ring

/-- Radial coefficient vector `S ↦ γ_{|S|}`. -/
def rad (γ : ℕ → ℝ) : Finset (Fin n) → ℝ := fun S => γ S.card

lemma card_symmDiff_single (t : Fin n) (T : Finset (Fin n)) :
    (symmDiff {t} T).card = if t ∈ T then T.card - 1 else T.card + 1 := by
  split_ifs with h
  · have : symmDiff {t} T = T.erase t := by
      ext u
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨rfl, hu⟩ | ⟨hu, hne⟩)
        · exact absurd h hu
        · exact ⟨hne, hu⟩
      · rintro ⟨hne, hu⟩; exact Or.inr ⟨hu, hne⟩
    rw [this, Finset.card_erase_of_mem h]
  · have : symmDiff {t} T = insert t T := by
      ext u
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨rfl, -⟩ | ⟨hu, -⟩)
        · exact Or.inl rfl
        · exact Or.inr hu
      · rintro (rfl | hu)
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨hu, fun he => h (he ▸ hu)⟩
    rw [this, Finset.card_insert_of_notMem h]

/-- **Three-term recurrence** in coefficient form. -/
lemma conv_a1_rad (α : ℝ) (γ : ℕ → ℝ) (T : Finset (Fin n)) :
    conv (a1 α) (rad γ) T = α * γ T.card +
      ((T.card : ℝ) * γ (T.card - 1) + ((n : ℝ) - T.card) * γ (T.card + 1)) / 2 := by
  unfold conv a1 rad
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin n)), if_pos (Finset.mem_univ _),
    show symmDiff (∅ : Finset (Fin n)) T = T from bot_symmDiff T,
    sum_card_one (fun S => 1 / 2 * γ (symmDiff S T).card)]
  simp only [card_symmDiff_single, apply_ite γ]
  rw [← Finset.mul_sum, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hc : (Finset.univ.filter fun t : Fin n => t ∉ T).card = n - T.card := by
    have hc0 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t : Fin n => t ∈ T)
    have hT : (Finset.univ.filter fun t : Fin n => t ∈ T) = T := by ext; simp
    rw [hT, Finset.card_univ, Fintype.card_fin] at hc0
    omega
  rw [hc, Nat.cast_sub (T.card_le_univ.trans_eq (Fintype.card_fin n))]
  ring

end InfoTheory.PaperProofs.CqChannelLowRateReliability
