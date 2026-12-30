import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.ExchangeCount
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.PrivateModelTransfer

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

theorem card_indicator {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    (∑ a, (if P a then 1 else 0 : ℝ)) = Fintype.card {a // P a} := by
  rw [← Finset.sum_filter]
  simp [Fintype.card_subtype]

noncomputable def exchangeFailure {m N : ℕ}
    (s : OrderedStrategy (Fin m → Bool) (Fin m → Bool) (2 * m) N) (e : Fin N → Bool) : ℝ :=
  1 - Fintype.card {z // ExchangeCorrect s e z} / ((2 : ℝ) ^ m * 2 ^ m)

theorem exchangeFailure_expectation {m N : ℕ}
    (s : OrderedStrategy (Fin m → Bool) (Fin m → Bool) (2 * m) N) (e : Fin N → Bool) :
    exchangeFailure s e = (∑ z, (if ExchangeCorrect s e z then 0 else 1 : ℝ)) /
      (2 ^ m * 2 ^ m) := by
  classical
  have he (z) : (if ExchangeCorrect s e z then 0 else 1 : ℝ) =
      1 - (if ExchangeCorrect s e z then 1 else 0) := by split_ifs <;> norm_num
  simp only [he, Finset.sum_sub_distrib, card_indicator, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold exchangeFailure
  field_simp

theorem exchangeFailure_nonneg {m N : ℕ}
    (s : OrderedStrategy (Fin m → Bool) (Fin m → Bool) (2 * m) N) (e : Fin N → Bool) :
    0 ≤ exchangeFailure s e := by
  rw [exchangeFailure_expectation]
  positivity

/-- If fewer than 2m transmissions survive, at least one party heard fewer
than m bits and the uniform-input joint failure probability is at least one half. -/
theorem exchange_delivery_bound {m N : ℕ}
    (s : OrderedStrategy (Fin m → Bool) (Fin m → Bool) (2 * m) N) (e : Fin N → Bool) :
    2 * (m : ℝ) ≤ deliveredCount e + (4 * m) * exchangeFailure s e := by
  by_cases h : 2 * m ≤ deliveredCount e
  · have hc : (2 * m : ℝ) ≤ deliveredCount e := by exact_mod_cast h
    exact hc.trans (le_add_of_nonneg_right (by positivity [exchangeFailure_nonneg s e]))
  · have ht := audible_total s.schedule e
    have hl : Fintype.card (Audible s.schedule e true) < m ∨
        Fintype.card (Audible s.schedule e false) < m := by omega
    have hhalf : (1 : ℝ) / 2 ≤ exchangeFailure s e := by
      have step {d : ℕ} (hd : d < m)
          (hgood : Fintype.card {z // ExchangeCorrect s e z} ≤ 2 ^ m * 2 ^ d) :
          (1 : ℝ) / 2 ≤ exchangeFailure s e := by
        have hc : (Fintype.card {z // ExchangeCorrect s e z} : ℝ) ≤ 2 ^ m * 2 ^ d := by
          exact_mod_cast hgood
        have hd' : (2 : ℝ) ^ (d + 1) ≤ 2 ^ m :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hd)
        have he := mul_le_mul_of_nonneg_left hd' (by positivity : (0:ℝ) ≤ 2 ^ m)
        rw [pow_succ] at he
        unfold exchangeFailure
        have hf : (Fintype.card {z // ExchangeCorrect s e z} : ℝ) / (2 ^ m * 2 ^ m) ≤ 1 / 2 := by
          apply (div_le_iff₀ (by positivity)).mpr
          linarith only [hc, he]
        linarith
      exact hl.elim (fun hd => step hd (exchange_joint_count_alice s e))
        (fun hd => step hd (exchange_joint_count_bob s e))
    have hh := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 4 * m)
    linarith [Nat.cast_nonneg (α := ℝ) (deliveredCount e)]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
