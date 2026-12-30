import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Pairing
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Averages

/-! # Lemma 5: constant words are hard to align. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ}

/-- **Lemma 5** (nats): `H_N(0^N) - H_N(x) ≥ (G(x) p q² / 2)² / N` for `N = 3K`. -/
theorem lemma5 (hp : 0 < p) (hp1 : p < 1) {K : ℕ} (x : Fin (3 * K) → Bool) :
    ((Gc x : ℝ) * (p * (1 - p) ^ 2 / 2)) ^ 2 / (3 * K : ℕ) ≤
      HH p (fun _ : Fin (3 * K) => false) - HH p x := by
  rw [HH_zero_sub]
  set s : ℕ → ℝ := fun t => ∑ h : Fin (3 * K) → Option Bool,
    if Ev x false t h then hw p h else 0 with hs
  have step : ∀ t, 2 * (s t) ^ 2 ≤
      ent (hw p) (Yh t x) - ent (hw p) (Yh (t + 1) x) := fun t =>
    step_bound hp hp1 t x (Ev x false t) (Ev x true t)
      (fun h ⟨g, hq⟩ => Qg_gen x false hq) (fun h ⟨g, hq⟩ => Qg_gen x true hq)
      (Ev_class_eq hp hp1 x t)
  have hsum : ∑ t ∈ range (2 * (3 * K)), s t = Gc x * (p / 2 * (1 - p) ^ 2) := sum_Ev x
  have cs := sq_sum_le_card_mul_sum_sq (s := range (2 * (3 * K))) (f := s)
  rw [card_range, hsum] at cs
  push_cast at cs
  calc ((Gc x : ℝ) * (p * (1 - p) ^ 2 / 2)) ^ 2 / (3 * K : ℕ)
      ≤ ∑ t ∈ range (2 * (3 * K)), 2 * (s t) ^ 2 := by
        rw [← mul_sum]
        refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
        have e : (Gc x : ℝ) * (p * (1 - p) ^ 2 / 2) = Gc x * (p / 2 * (1 - p) ^ 2) := by ring
        rw [e]; push_cast; nlinarith [cs]
    _ ≤ _ := sum_le_sum fun t _ => step t

theorem sum_ne_half {K : ℕ} (g : Fin K) :
    ∑ x : Fin (3 * K) → Bool, (if x (s1 g) ≠ x (s2 g) then (1 : ℝ) else 0) = 2 ^ (3 * K) / 2 := by
  set τ : (Fin (3 * K) → Bool) → (Fin (3 * K) → Bool) :=
    fun x => Function.update x (s1 g) (!x (s1 g)) with hτ
  have hinv : Function.Involutive τ := fun x => by simp [τ]
  have hA : ∑ x : Fin (3 * K) → Bool, (if x (s1 g) ≠ x (s2 g) then (1 : ℝ) else 0) =
      ∑ x : Fin (3 * K) → Bool, (if x (s1 g) = x (s2 g) then (1 : ℝ) else 0) := by
    rw [← Equiv.sum_comp hinv.toPerm]
    refine sum_congr rfl fun x _ => ?_
    simp only [Function.Involutive.coe_toPerm, τ, Function.update_self,
      Function.update_of_ne (s2_ne_s1 g)]
    cases x (s1 g) <;> cases x (s2 g) <;> simp
  have hB : ∑ x : Fin (3 * K) → Bool, (if x (s1 g) ≠ x (s2 g) then (1 : ℝ) else 0) +
      ∑ x : Fin (3 * K) → Bool, (if x (s1 g) = x (s2 g) then (1 : ℝ) else 0) = 2 ^ (3 * K) := by
    rw [← sum_add_distrib]
    have : ∀ x : Fin (3 * K) → Bool, (if x (s1 g) ≠ x (s2 g) then (1 : ℝ) else 0) +
        (if x (s1 g) = x (s2 g) then 1 else 0) = 1 := fun x => by
      by_cases e : x (s1 g) = x (s2 g) <;> simp [e]
    simp only [this, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  linarith

theorem Gc_eq_sum {K : ℕ} (x : Fin (3 * K) → Bool) :
    (Gc x : ℝ) = ∑ g : Fin K, if x (s1 g) ≠ x (s2 g) then (1 : ℝ) else 0 := by
  unfold Gc; rw [card_filter]; push_cast; rfl

/-- **Lemma 5**, averaged form (nats): `H_N(0^N) ≥ E_U H_N + N p² q⁴ / 144`. -/
theorem lemma5_avg (hp : 0 < p) (hp1 : p < 1) (K : ℕ) :
    EH p (3 * K) + (3 * K : ℕ) * (p ^ 2 * (1 - p) ^ 4 / 144) ≤
      HH p (fun _ : Fin (3 * K) => false) := by
  set c : ℝ := p * (1 - p) ^ 2 / 2 with hc
  have h2 : (0 : ℝ) < 2 ^ (3 * K) := by positivity
  have hsumG : ∑ x : Fin (3 * K) → Bool, (Gc x : ℝ) = K * 2 ^ (3 * K) / 2 := by
    simp only [Gc_eq_sum]; rw [sum_comm]; simp only [sum_ne_half]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hCS : (∑ x : Fin (3 * K) → Bool, (Gc x : ℝ)) ^ 2 ≤
      2 ^ (3 * K) * ∑ x : Fin (3 * K) → Bool, (Gc x : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (3 * K) → Bool)))
      (f := fun x => (Gc x : ℝ))
    rwa [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] at this
  have hS : (K : ℝ) ^ 2 * 2 ^ (3 * K) / 4 ≤ ∑ x : Fin (3 * K) → Bool, (Gc x : ℝ) ^ 2 := by
    rw [hsumG] at hCS
    have e : ((K : ℝ) * 2 ^ (3 * K) / 2) ^ 2 = 2 ^ (3 * K) * ((K : ℝ) ^ 2 * 2 ^ (3 * K) / 4) := by
      ring
    rw [e] at hCS
    exact le_of_mul_le_mul_left hCS h2
  have hmain : (3 * K : ℕ) * (p ^ 2 * (1 - p) ^ 4 / 144) * 2 ^ (3 * K) ≤
      ∑ x : Fin (3 * K) → Bool, ((Gc x : ℝ) * c) ^ 2 / (3 * K : ℕ) := by
    rcases Nat.eq_zero_or_pos K with hK0 | hK
    · subst hK0; simp
    · rw [← sum_div, le_div_iff₀ (by positivity)]
      simp only [mul_pow]
      rw [← sum_mul]
      push_cast
      calc 3 * (K : ℝ) * (p ^ 2 * (1 - p) ^ 4 / 144) * 2 ^ (3 * K) * (3 * K)
          = ((K : ℝ) ^ 2 * 2 ^ (3 * K) / 4) * c ^ 2 := by rw [hc]; ring
        _ ≤ (∑ x : Fin (3 * K) → Bool, (Gc x : ℝ) ^ 2) * c ^ 2 :=
          mul_le_mul_of_nonneg_right hS (sq_nonneg _)
  have hsum : ∑ x : Fin (3 * K) → Bool, ((Gc x : ℝ) * c) ^ 2 / (3 * K : ℕ) ≤
      ∑ x : Fin (3 * K) → Bool, (HH p (fun _ : Fin (3 * K) => false) - HH p x) :=
    sum_le_sum fun x _ => lemma5 hp hp1 x
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hsum
  push_cast at hsum
  unfold EH
  have hdiv : (∑ x : Fin (3 * K) → Bool, HH p x) / 2 ^ (3 * K) ≤
      HH p (fun _ : Fin (3 * K) => false) - (3 * K : ℕ) * (p ^ 2 * (1 - p) ^ 4 / 144) := by
    rw [div_le_iff₀ h2]; push_cast at hmain ⊢; nlinarith [hmain, hsum]
  linarith

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
