import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Defs

/-!
# Geometric sums over lattices, and random coding
-/

open scoped BigOperators
open Finset InfoTheory.Known.MarkovSource

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

lemma sum_pow_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (s : Finset ℕ) :
    ∑ u ∈ s, q ^ u ≤ 1 / (1 - q) := by
  rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum s fun _ _ => pow_nonneg h0 _

/-- Sum of `e^{-θ(r-f)}` over naturals `f ≤ r`. -/
lemma lattice_down {θ : ℝ} (hθ : 0 < θ) (s : Finset ℕ) (r : ℝ) (hr : ∀ f ∈ s, (f : ℝ) ≤ r) :
    ∑ f ∈ s, Real.exp (-(θ * (r - f))) ≤ 1 / (1 - Real.exp (-θ)) := by
  have hq1 : Real.exp (-θ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hq0 := (Real.exp_pos (-θ)).le
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; exact hθ.le
  let m := s.max' hs
  have hm : (m : ℝ) ≤ r := hr m (s.max'_mem hs)
  have hle : ∀ f ∈ s, f ≤ m := fun f hf => s.le_max' f hf
  calc ∑ f ∈ s, Real.exp (-(θ * (r - f))) ≤ ∑ f ∈ s, Real.exp (-θ) ^ (m - f) := by
        refine sum_le_sum fun f hf => ?_
        rw [← Real.exp_nat_mul, Nat.cast_sub (hle f hf)]
        apply Real.exp_le_exp.2
        nlinarith
    _ = ∑ u ∈ s.image (fun f => m - f), Real.exp (-θ) ^ u := by
        rw [sum_image]
        intro f hf g hg h
        have := hle f hf; have := hle g hg
        simp only at h; omega
    _ ≤ _ := sum_pow_le hq0 hq1 _

/-- Sum of `e^{-θ(f-r)}` over naturals `f ≥ r`. -/
lemma lattice_up {θ : ℝ} (hθ : 0 < θ) (s : Finset ℕ) (r : ℝ) (hr : ∀ f ∈ s, r ≤ (f : ℝ)) :
    ∑ f ∈ s, Real.exp (-(θ * (f - r))) ≤ 1 / (1 - Real.exp (-θ)) := by
  have hq1 : Real.exp (-θ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hq0 := (Real.exp_pos (-θ)).le
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; exact hθ.le
  let m := s.min' hs
  have hm : r ≤ (m : ℝ) := hr m (s.min'_mem hs)
  have hle : ∀ f ∈ s, m ≤ f := fun f hf => s.min'_le f hf
  calc ∑ f ∈ s, Real.exp (-(θ * (f - r))) ≤ ∑ f ∈ s, Real.exp (-θ) ^ (f - m) := by
        refine sum_le_sum fun f hf => ?_
        rw [← Real.exp_nat_mul, Nat.cast_sub (hle f hf)]
        apply Real.exp_le_exp.2
        nlinarith
    _ = ∑ u ∈ s.image (fun f => f - m), Real.exp (-θ) ^ u := by
        rw [sum_image]
        intro f hf g hg h
        have := hle f hf; have := hle g hg
        simp only at h; omega
    _ ≤ _ := sum_pow_le hq0 hq1 _

/-- **Random coding.** For every law `Q` on words and every `M` there is a codebook of size `M`
with excess-distortion probability at most `E exp(-M Q(B(X)))`. -/
theorem random_coding {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n : ℕ} (D : ℝ) (R : Word n → ℝ)
    (hR0 : ∀ y, 0 ≤ R y) (hR1 : ∑ y, R y = 1) (M : ℕ) :
    ∃ c : Fin M → Word n, failProb p n D c ≤
      ∑ x : Word n, bsmsPmf p n x *
        Real.exp (-(M * ∑ y, if (hammingDist x y : ℝ) ≤ n * D then R y else 0)) := by
  classical
  let W : (Fin M → Word n) → ℝ := fun c => ∏ m, R (c m)
  have hW0 : ∀ c, 0 ≤ W c := fun c => prod_nonneg fun m _ => hR0 _
  have hW1 : ∑ c, W c = 1 := by
    have := (prod_univ_sum (fun _ : Fin M => (univ : Finset (Word n))) fun _ y => R y).symm
    rw [Fintype.piFinset_univ] at this
    simp only [W]; rw [this]; simp [hR1]
  set bd := ∑ x : Word n, bsmsPmf p n x *
        Real.exp (-(M * ∑ y, if (hammingDist x y : ℝ) ≤ n * D then R y else 0)) with hbd
  have havg : ∑ c, W c * failProb p n D c ≤ bd := by
    have e : ∑ c, W c * failProb p n D c = ∑ x : Word n, bsmsPmf p n x *
        ∏ _m : Fin M, ∑ y, (if (n : ℝ) * D < hammingDist x y then R y else 0) := by
      simp only [failProb, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have := (prod_univ_sum (fun _ : Fin M => (univ : Finset (Word n)))
        fun _ y => if (n : ℝ) * D < hammingDist x y then R y else 0)
      rw [Fintype.piFinset_univ] at this
      rw [this, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : ∀ m, (n : ℝ) * D < hammingDist x (c m)
      · rw [if_pos h, mul_comm]
        congr 1
        exact prod_congr rfl fun m _ => (if_pos (h m)).symm
      · rw [if_neg h]
        push Not at h
        obtain ⟨m, hm⟩ := h
        rw [prod_eq_zero (mem_univ m) (if_neg (not_lt.2 hm))]; simp
    rw [e]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (bsmsPmf_nonneg h0 h1 n x)
    have hs : ∑ y, (if (n : ℝ) * D < hammingDist x y then R y else 0) =
        1 - ∑ y, (if (hammingDist x y : ℝ) ≤ n * D then R y else 0) := by
      rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← hR1]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : (n : ℝ) * D < hammingDist x y
      · simp [h, not_le.2 h]
      · simp [h, not_lt.1 h]
    rw [prod_const, card_univ, Fintype.card_fin, hs]
    have h2 : 0 ≤ 1 - ∑ y, (if (hammingDist x y : ℝ) ≤ n * D then R y else 0) := by
      rw [← hs]; exact sum_nonneg fun y _ => by split_ifs <;> simp [hR0]
    have h3 := Real.add_one_le_exp (-(∑ y, (if (hammingDist x y : ℝ) ≤ n * D then R y else 0)))
    calc _ ≤ Real.exp (-(∑ y, (if (hammingDist x y : ℝ) ≤ n * D then R y else 0))) ^ M :=
          pow_le_pow_left₀ h2 (by linarith) M
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  by_contra hcon
  push Not at hcon
  have hlt : ∑ c, W c * bd < ∑ c, W c * failProb p n D c := by
    refine sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hcon c).le (hW0 c)) ?_
    have : ∃ c, 0 < W c := by
      by_contra hc
      push Not at hc
      have : ∑ c, W c ≤ 0 := sum_nonpos fun c _ => hc c
      linarith
    obtain ⟨c, hc⟩ := this
    exact ⟨c, mem_univ _, mul_lt_mul_of_pos_left (hcon c) hc⟩
  rw [← sum_mul, hW1, one_mul] at hlt
  linarith

/-- The set of admissible sizes is nonempty, so `M*` is attained. -/
theorem Mstar_spec {p : ℝ} {n : ℕ} {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε) :
    ∃ c : Fin (Mstar p n D ε) → Word n, failProb p n D c ≤ ε := by
  have hne : {M : ℕ | ∃ c : Fin M → Word n, failProb p n D c ≤ ε}.Nonempty := by
    refine ⟨Fintype.card (Word n), (Fintype.equivFin (Word n)).symm, ?_⟩
    have : failProb p n D (Fintype.equivFin (Word n)).symm = 0 := by
      refine sum_eq_zero fun x _ => if_neg fun h => ?_
      have := h (Fintype.equivFin (Word n) x)
      rw [Equiv.symm_apply_apply, hammingDist_self] at this
      have h2 : 0 ≤ (n : ℝ) * D := by positivity
      simp at this; linarith
    rw [this]; exact hε
  exact Nat.sInf_mem hne

theorem Mstar_le {p : ℝ} {n : ℕ} {D ε : ℝ} {M : ℕ} (c : Fin M → Word n)
    (h : failProb p n D c ≤ ε) : Mstar p n D ε ≤ M := Nat.sInf_le ⟨c, h⟩

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
