import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Achieve

/-!
# Policies with uniform data symbols

For uniform data symbols and predictions computed from the outputs, the output law is the exogenous
law, so directed information equals the expected data gain.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

theorem pair_snoc {X Y : Type} {n : ℕ} (x : Fin n → X) (a : X) (y : Fin (n + 1) → Y) :
    hist (fun i => ((Fin.snoc x a : Fin (n + 1) → X) i, y i)) =
      (a, y (Fin.last n)) :: hist (fun i => (x i, y i.castSucc)) := by
  rw [← hist_snoc]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

variable {J Mk S : Type} [Fintype J] [Nonempty J] [Fintype Mk] [Fintype S] [DecidableEq S]

namespace RData

variable (R : RData J Mk S) (s₀ : S)

/-- Uniform data symbol with a prediction computed from the past outputs. -/
noncomputable def unif (a : List (YA J Mk) → Bool) : Policy XA (YA J Mk) where
  p h x := if x.1 = a (h.map Prod.snd) then 1 / 4 else 0
  nonneg h x := by split_ifs <;> norm_num
  sum_one h := by
    rw [Fintype.sum_prod_type]
    simp only [sum_zmod4]
    rw [Fintype.sum_bool]
    cases a (h.map Prod.snd) <;> norm_num

theorem sum_G (b : Bool) (y : YA J Mk) : ∑ c, R.G (b, c) y = 4 := by
  rcases y with j | ⟨μ, d⟩
  · simp only [G]; rw [sum_zmod4]; norm_num
  · simp only [G]
    by_cases hw : R.win b μ
    · simp only [hw, if_true, ← Finset.mul_sum]
      have : ∑ c, N4 (d - c) = ∑ c, N4 c := (Equiv.subLeft d).sum_comp N4
      rw [this, sum_zmod4]; obtain ⟨h0, h1, h2, h3⟩ := N4_vals
      rw [h0, h1, h2, h3]; norm_num
    · simp only [hw]; rw [sum_zmod4]; norm_num

theorem unif_sum_G (a : List (YA J Mk) → Bool) (h : List (XA × YA J Mk)) (y : YA J Mk) :
    ∑ x, (unif a).p h x * R.G x y = 1 := by
  simp only [unif]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have ht := R.sum_G true y
  have hf := R.sum_G false y
  cases a (h.map Prod.snd) <;> simp [← Finset.mul_sum, ht, hf]

/-- Under uniform data symbols the next output has its exogenous law. -/
theorem next_unif (a : List (YA J Mk) → Bool) (h : List (XA × YA J Mk)) (Φ : List (YA J Mk) → ℝ) :
    R.next (unif a) s₀ h (fun l => Φ (l.map Prod.snd)) =
      ∑ y, R.q0 (R.bel s₀ (h.map Prod.snd)) y * Φ (y :: h.map Prod.snd) := by
  unfold next
  simp only [List.map_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc _ = (R.q0 (R.bel s₀ (h.map Prod.snd)) y * Φ (y :: h.map Prod.snd)) *
        ∑ x, (unif a).p h x * R.G x y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [R.unif_sum_G, mul_one]

/-- For every policy, a function that ignores data symbols sees the exogenous law. -/
theorem next_blind_q0 (π : Policy XA (YA J Mk)) (h : List (XA × YA J Mk)) (Φ : List (YA J Mk) → ℝ)
    (hΦ : ∀ μ d ys, Φ (.inr (μ, d) :: ys) = Φ (.inr (μ, 0) :: ys)) :
    R.next π s₀ h (fun l => Φ (l.map Prod.snd)) =
      ∑ y, R.q0 (R.bel s₀ (h.map Prod.snd)) y * Φ (y :: h.map Prod.snd) := by
  rw [R.next_blind π s₀ h Φ hΦ, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · simp only [q0, Finset.mul_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [hΦ μ _ _, q0]
    rw [sum_zmod4]; ring

theorem weight_gain (a : List (YA J Mk) → Bool) (n : ℕ) (y : Fin n → YA J Mk) :
    ∑ x : Fin n → XA, (unif a).weight (hist fun i => (x i, y i)) * R.Gp (hist fun i => (x i, y i)) = 1 := by
  induction n with
  | zero => simp [hist, Policy.weight, Gp]
  | succ n ih =>
    rw [sum_snoc]
    simp only [pair_snoc, Policy.weight, Gp]
    rw [← ih fun i => y i.castSucc]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := R.unif_sum_G a (hist fun i => (x i, y i.castSucc)) (y (Fin.last n))
    calc _ = ((unif a).weight (hist fun i => (x i, y i.castSucc)) *
          R.Gp (hist fun i => (x i, y i.castSucc))) *
          ∑ b, (unif a).p (hist fun i => (x i, y i.castSucc)) b * R.G b (y (Fin.last n)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by rw [this, mul_one]

theorem outLaw_unif (a : List (YA J Mk) → Bool) (n : ℕ) (y : Fin n → YA J Mk) :
    R.chan.outLaw (unif a) s₀ n y = R.lik0 s₀ (hist y) := by
  unfold FSC.outLaw FSC.joint
  have : ∀ x : Fin n → XA, (unif a).weight (hist fun i => (x i, y i)) *
      R.chan.lik s₀ (hist fun i => (x i, y i)) = R.lik0 s₀ (hist y) *
      ((unif a).weight (hist fun i => (x i, y i)) * R.Gp (hist fun i => (x i, y i))) := by
    intro x
    rw [lik_eq, hist_map]; ring
  simp only [this]
  rw [← Finset.mul_sum, R.weight_gain, mul_one]

/-- Directed information of a uniform-data policy. -/
theorem dirInfo_unif (a : List (YA J Mk) → Bool) (n : ℕ) :
    R.chan.dirInfo (unif a) s₀ n = R.Ex (unif a) s₀ n (fun l => Real.logb 2 (R.Gp l)) := by
  unfold FSC.dirInfo Ex
  rw [hsum_prod, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [outLaw_unif]
  by_cases h0 : R.lik0 s₀ (hist y) = 0
  · have : R.chan.joint (unif a) s₀ (hist fun i => (x i, y i)) = 0 := by
      rw [FSC.joint, lik_eq, hist_map]
      change _ * (R.lik0 s₀ (hist y) * _) = 0
      rw [h0]; ring
    rw [this]; simp
  · rw [lik_eq, hist_map]
    change _ * Real.logb 2 (R.lik0 s₀ (hist y) * _ / _) = _
    rw [mul_div_cancel_left₀ _ h0]

theorem drift_unif (a : List (YA J Mk) → Bool) (h : List (XA × YA J Mk)) :
    R.drift (unif a) s₀ h = R.pw (R.bel s₀ (h.map Prod.snd)) (a (h.map Prod.snd)) := by
  unfold drift unif
  rw [Fintype.sum_prod_type]
  simp only [sum_zmod4]
  rw [Fintype.sum_bool]
  cases a (h.map Prod.snd) <;> norm_num <;> ring

/-- Lower bound on the gain of a uniform-data policy through its predictions after words. -/
theorem gain_unif_ge (a : List (YA J Mk) → Bool) (g : List J → ℝ) (h0 : ∀ w, 0 ≤ g w)
    (h1 : ∀ w, g w ≤ 1) (hg : ∀ ys w, wd ys = some w → g w ≤ R.gw (a ys) w) (n : ℕ) :
    n * (1 / 8 * Eword g) - 1 ≤ R.Ex (unif a) s₀ n (fun l => Real.logb 2 (R.Gp l)) := by
  rw [Ex_log]
  have key : ∀ t ∈ range n, Eword g - (1 / 2) ^ t ≤ R.Ex (unif a) s₀ t (R.drift (unif a) s₀) := by
    intro t _
    have e1 := Eword_le_partial h0 h1 t
    rw [← R.Ex_lift (unif a) s₀ t g, one_mul] at e1
    have e2 : R.Ex (unif a) s₀ t (fun l => lift g (l.map Prod.snd)) ≤
        R.Ex (unif a) s₀ t (R.drift (unif a) s₀) := by
      refine R.Ex_mono _ s₀ fun h _ => ?_
      rw [drift_unif]
      unfold lift
      rcases hw : wd (h.map Prod.snd) with _ | w
      · exact (R.pw_bounds (R.bel_prob s₀ _).1 (R.bel_prob s₀ _).2 _).1
      · rw [R.bel_of_wd s₀ hw]; exact hg _ w hw
    linarith
  have := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib] at this
  simp only [Finset.sum_const, card_range, nsmul_eq_mul] at this
  linarith [sum_half_pow_le n]

end RData

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
