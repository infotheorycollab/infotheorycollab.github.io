import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Converse

/-!
# Achievability for renewal prediction-test channels

Random data symbols, predictions computed from the public word since the last test, and threshold
decoding on the accumulated data gain.  The gain minus its mean plus a bounded potential is a martingale,
so Chebyshev's inequality suffices.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

variable {J Mk S : Type} [Fintype J] [Nonempty J] [Fintype Mk] [Fintype S] [DecidableEq S]

namespace RData

variable (R : RData J Mk S) (s₀ : S)

section NextLinear
variable (π : Policy XA (YA J Mk))

theorem next_mono (h : List (XA × YA J Mk)) {F F' : List (XA × YA J Mk) → ℝ}
    (hF : ∀ z, F (z :: h) ≤ F' (z :: h)) : R.next π s₀ h F ≤ R.next π s₀ h F' := by
  unfold next
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hF _) ?_) (π.nonneg _ _)
  exact mul_nonneg (R.q0_nonneg (R.bel_prob s₀ _).1 y) (R.G_pos x y).le

theorem next_add (h : List (XA × YA J Mk)) (F F' : List (XA × YA J Mk) → ℝ) :
    R.next π s₀ h (fun l => F l + F' l) = R.next π s₀ h F + R.next π s₀ h F' := by
  unfold next
  simp only [mul_add, Finset.sum_add_distrib]

theorem next_const_mul (h : List (XA × YA J Mk)) (c : ℝ) (F : List (XA × YA J Mk) → ℝ) :
    R.next π s₀ h (fun l => c * F l) = c * R.next π s₀ h F := by
  unfold next
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem next_const (h : List (XA × YA J Mk)) (c : ℝ) : R.next π s₀ h (fun _ => c) = c := by
  unfold next
  simp only [← Finset.sum_mul, R.q0G_sum (R.bel_prob s₀ _).2, one_mul, π.sum_one]

end NextLinear

variable (α : Option (List J) → Bool)

/-- Uniform data symbol, prediction computed from the word since the last test. -/
noncomputable def star : Policy XA (YA J Mk) where
  p h x := if x.1 = α (wd (h.map Prod.snd)) then 1 / 4 else 0
  nonneg h x := by split_ifs <;> norm_num
  sum_one h := by
    rw [Fintype.sum_prod_type]
    simp only [sum_zmod4]
    rw [Fintype.sum_bool]
    cases α (wd (h.map Prod.snd)) <;> norm_num

/-- Data gain accumulated after the first test. -/
noncomputable def Lm : List (XA × YA J Mk) → ℝ
  | [] => 1
  | z :: h => Lm h * (if wd (h.map Prod.snd) = none then 1 else R.G z.1 z.2)

theorem Lm_pos (h : List (XA × YA J Mk)) : 0 < R.Lm h := by
  induction h with
  | nil => exact zero_lt_one
  | cons z h ih =>
    refine mul_pos ih ?_
    split_ifs; exacts [zero_lt_one, R.G_pos _ _]

/-- Win probability of the prediction rule `α` after the word `w`. -/
noncomputable def ga (w : List J) : ℝ := R.gw (α (some w)) w

theorem ga_bounds (w : List J) : 0 ≤ R.ga α w ∧ R.ga α w ≤ 1 := R.gw_bounds _ _

/-- The compensated log gain. -/
noncomputable def U (h : List (XA × YA J Mk)) : ℝ :=
  Real.logb 2 (R.Lm h) + (1 / 8 * lift (pot (R.ga α)) (h.map Prod.snd) +
    (-(1 / 8 * Eword (R.ga α))) * h.length)

theorem next_len (π : Policy XA (YA J Mk)) (h : List (XA × YA J Mk)) :
    R.next π s₀ h (fun l => (l.length : ℝ)) = h.length + 1 := by
  have : R.next π s₀ h (fun l => (l.length : ℝ)) = R.next π s₀ h (fun _ => (h.length : ℝ) + 1) := by
    unfold next; simp
  rw [this, next_const]

theorem next_logLm (h : List (XA × YA J Mk)) :
    R.next (star α) s₀ h (fun l => Real.logb 2 (R.Lm l)) =
      Real.logb 2 (R.Lm h) + 1 / 8 * lift (R.ga α) (h.map Prod.snd) := by
  rcases hw : wd (h.map Prod.snd) with _ | w
  · have : R.next (star α) s₀ h (fun l => Real.logb 2 (R.Lm l)) =
        R.next (star α) s₀ h (fun _ => Real.logb 2 (R.Lm h)) := by
      unfold next; simp [Lm, hw]
    rw [this, next_const]; simp [lift, hw]
  · have e : R.next (star α) s₀ h (fun l => Real.logb 2 (R.Lm l)) =
        R.next (star α) s₀ h (fun l => (Real.logb 2 (R.Lm h) - Real.logb 2 (R.Gp h)) +
          Real.logb 2 (R.Gp l)) := by
      unfold next
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Lm, hw, Gp]
      rw [if_neg (by simp), Real.logb_mul (R.Lm_pos h).ne' (R.G_pos x y).ne',
        Real.logb_mul (R.Gp_pos h).ne' (R.G_pos x y).ne']
      ring
    rw [e, next_add, next_const, next_log]
    have hd : R.drift (star α) s₀ h = R.ga α w := by
      unfold drift star ga gw
      rw [Fintype.sum_prod_type, R.bel_of_wd s₀ hw]
      simp only [hw, sum_zmod4]
      rw [Fintype.sum_bool]
      cases α (some w) <;> norm_num <;> ring
    rw [hd]; simp only [lift, hw, Option.elim_some]; ring

/-- The compensated log gain is a martingale. -/
theorem next_U (h : List (XA × YA J Mk)) : R.next (star α) s₀ h (R.U α) = R.U α h := by
  have hb := R.ga_bounds α
  change R.next (star α) s₀ h (fun l => Real.logb 2 (R.Lm l) + (1 / 8 * lift (pot (R.ga α)) (l.map Prod.snd)
    + (-(1 / 8 * Eword (R.ga α))) * l.length)) = _
  rw [next_add, next_add, next_const_mul, next_const_mul, next_len, next_logLm, next_lift, pot_nil]
  unfold U
  have : lift (pot (R.ga α)) (h.map Prod.snd) =
      lift (R.ga α) (h.map Prod.snd) + lift (avgStep (pot (R.ga α))) (h.map Prod.snd) := by
    unfold lift
    rcases wd (h.map Prod.snd) with _ | w
    · simp
    · exact pot_eq (fun w => (hb w).1) (fun w => (hb w).2) w
  rw [this]; ring

theorem lift_pot_bounds (ys : List (YA J Mk)) :
    0 ≤ lift (pot (R.ga α)) ys ∧ lift (pot (R.ga α)) ys ≤ 2 := by
  have hb := R.ga_bounds α
  unfold lift
  rcases wd ys with _ | w
  · norm_num
  · simpa using pot_bounds (fun w => (hb w).1) (fun w => (hb w).2) w

theorem Eword_ga_bounds : 0 ≤ Eword (R.ga α) ∧ Eword (R.ga α) ≤ 1 := by
  have hb := R.ga_bounds α
  have := pot_bounds (fun w => (hb w).1) (fun w => (hb w).2) []
  rw [pot_nil] at this
  constructor <;> linarith [this.1, this.2]

theorem abs_logG_le (x : XA) (y : YA J Mk) : |Real.logb 2 (R.G x y)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := R.G_le_two x y
  have hp := R.G_pos x y
  rw [abs_le]
  constructor
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hp, Real.rpow_neg_one]; linarith
  · rw [Real.logb_le_iff_le_rpow (by norm_num) hp, Real.rpow_one]; exact h1

theorem U_step (z : XA × YA J Mk) (h : List (XA × YA J Mk)) : |R.U α (z :: h) - R.U α h| ≤ 2 := by
  have h1 := R.lift_pot_bounds α (h.map Prod.snd)
  have h2 := R.lift_pot_bounds α ((z :: h).map Prod.snd)
  have h3 := R.Eword_ga_bounds α
  have h4 : |Real.logb 2 (R.Lm (z :: h)) - Real.logb 2 (R.Lm h)| ≤ 1 := by
    simp only [Lm]
    split_ifs
    · simp
    · rw [Real.logb_mul (R.Lm_pos h).ne' (R.G_pos _ _).ne', add_sub_cancel_left]
      exact R.abs_logG_le _ _
  rw [abs_le] at h4 ⊢
  unfold U
  rw [List.length_cons]
  push_cast
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem U_second_moment (n : ℕ) : R.Ex (star α) s₀ n (fun l => R.U α l ^ 2) ≤ 4 * n := by
  induction n with
  | zero => simp [Ex_zero, U, Lm, lift, wd]
  | succ n ih =>
    rw [Ex_succ]
    have : R.Ex (star α) s₀ n (fun h => R.next (star α) s₀ h fun l => R.U α l ^ 2) ≤
        R.Ex (star α) s₀ n (fun h => R.U α h ^ 2 + 4) := by
      refine R.Ex_mono _ s₀ fun h _ => ?_
      calc R.next (star α) s₀ h (fun l => R.U α l ^ 2)
          ≤ R.next (star α) s₀ h (fun l => 2 * R.U α h * R.U α l + (4 - R.U α h ^ 2)) := by
            refine R.next_mono s₀ _ h fun z => ?_
            have := R.U_step α z h
            have := abs_le.1 this
            nlinarith [this.1, this.2]
        _ = R.U α h ^ 2 + 4 := by
            rw [next_add, next_const_mul, next_const, next_U]; ring
    refine this.trans ?_
    rw [Ex_add, Ex_const]; push_cast; linarith

/-- Chebyshev bound for the accumulated gain. -/
theorem gain_deviation (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hn : 1 ≤ n * δ) :
    R.Ex (star α) s₀ n
      (fun l => if R.Lm l < 2 ^ ((n : ℝ) * (1 / 8 * Eword (R.ga α) - δ)) then 1 else 0) ≤
      16 / (n * δ ^ 2) := by
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at hn; norm_num at hn
  have : ∀ l : List (XA × YA J Mk), l.length = n →
      (if R.Lm l < 2 ^ ((n : ℝ) * (1 / 8 * Eword (R.ga α) - δ)) then (1 : ℝ) else 0) ≤
      4 / (n * δ) ^ 2 * R.U α l ^ 2 := by
    intro l hl
    split_ifs with hlt
    · have h1 := (Real.logb_lt_iff_lt_rpow (by norm_num) (R.Lm_pos l)).2 hlt
      have h2 := R.lift_pot_bounds α (l.map Prod.snd)
      have h3 : R.U α l ≤ -(n * δ / 2) := by
        unfold U; rw [hl]; nlinarith [h2.2]
      have h4 : (n * δ / 2) ^ 2 ≤ R.U α l ^ 2 := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    · positivity
  refine (R.Ex_mono _ s₀ this).trans ?_
  rw [Ex_const_mul]
  refine (mul_le_mul_of_nonneg_left (R.U_second_moment s₀ α n) (by positivity)).trans (le_of_eq ?_)
  field_simp <;> norm_num

/-! ### Codewords -/

/-- Extend a finite codeword by zeros. -/
def ext {n : ℕ} (b : Fin n → ZMod 4) (k : ℕ) : ZMod 4 := if h : k < n then b ⟨k, h⟩ else 0

/-- The feedback strategy that sends the codeword `b` with predictions `α`. -/
def strat (b : ℕ → ZMod 4) (ys : List (YA J Mk)) : XA := (α (wd ys), b ys.length)

theorem run_congr {f f' : List (YA J Mk) → XA} : ∀ {ys : List (YA J Mk)},
    (∀ l : List (YA J Mk), l.length < ys.length → f l = f' l) → run f ys = run f' ys
  | [], _ => rfl
  | y :: ys, h => by
    simp only [run]
    rw [h ys (by simp), run_congr (ys := ys) fun l hl => h l (hl.trans (by simp))]

theorem ext_snoc {n : ℕ} (b : Fin n → ZMod 4) (c : ZMod 4) :
    (∀ k < n, ext (Fin.snoc b c : Fin (n + 1) → ZMod 4) k = ext b k) ∧
      ext (Fin.snoc b c : Fin (n + 1) → ZMod 4) n = c := by
  constructor
  · intro k hk
    simp only [ext, hk, hk.trans (Nat.lt_succ_self n), dif_pos]
    exact Fin.snoc_castSucc (α := fun _ => ZMod 4) c b ⟨k, hk⟩
  · simp only [ext, Nat.lt_succ_self, dif_pos]
    exact Fin.snoc_last (α := fun _ => ZMod 4) c b

theorem run_snoc {n : ℕ} (b : Fin n → ZMod 4) (c : ZMod 4) {ys : List (YA J Mk)} (h : ys.length = n) :
    run (strat α (ext (Fin.snoc b c : Fin (n + 1) → ZMod 4))) ys = run (strat α (ext b)) ys :=
  run_congr fun l hl => by unfold strat; rw [(ext_snoc b c).1 _ (hl.trans_eq h)]

/-- Averaging over uniform codewords gives the randomized policy. -/
theorem avg_codeword (n : ℕ) (F : List (XA × YA J Mk) → ℝ) :
    ∑ b : Fin n → ZMod 4, R.Ex (det (strat α (ext b))) s₀ n F = 4 ^ n * R.Ex (star α) s₀ n F := by
  induction n generalizing F with
  | zero => simp [Ex_zero]
  | succ n ih =>
    rw [sum_snoc]
    have h1 : ∀ (b : Fin n → ZMod 4), ∑ c, R.Ex (det (strat α (ext (Fin.snoc b c : Fin (n + 1) → ZMod 4))))
        s₀ (n + 1) F = R.Ex (det (strat α (ext b))) s₀ n (fun h => 4 * R.next (star α) s₀ h F) := by
      intro b
      simp only [Ex_det]
      rw [← hsum_sum]
      simp only [hsum_succ]
      refine hsum_congr fun ys hys => ?_
      have e1 : ∀ c y, R.chan.lik s₀ (run (strat α (ext (Fin.snoc b c : Fin (n + 1) → ZMod 4))) (y :: ys)) *
          F (run (strat α (ext (Fin.snoc b c : Fin (n + 1) → ZMod 4))) (y :: ys)) =
          R.chan.lik s₀ (run (strat α (ext b)) ys) * (R.q0 (R.bel s₀ ys) y * R.G (α (wd ys), c) y *
            F (((α (wd ys), c), y) :: run (strat α (ext b)) ys)) := by
        intro c y
        have e2 : strat α (ext (Fin.snoc b c : Fin (n + 1) → ZMod 4)) ys = (α (wd ys), c) := by
          unfold strat; rw [hys, (ext_snoc b c).2]
        simp only [run, run_snoc α b c hys, e2, lik_eq, List.map_cons, run_snd, lik0, Gp]
        ring
      simp only [e1, ← Finset.mul_sum]
      congr 1
      unfold next star
      simp only [run_snd]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [sum_zmod4, Finset.sum_add_distrib]
      cases α (wd ys) <;> simp [-Fintype.sum_sum_type, -Fintype.sum_prod_type] <;> ring
    rw [Finset.sum_congr rfl fun b _ => h1 b, ih, Ex_const_mul, Ex_succ, pow_succ]; ring

/-- For every output history, the gain of an independent uniform codeword has mean one. -/
theorem avg_gain (n : ℕ) (ys : List (YA J Mk)) (h : ys.length = n) :
    ∑ b : Fin n → ZMod 4, R.Lm (run (strat α (ext b)) ys) = 4 ^ n := by
  induction n generalizing ys with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 h
    simp [run, Lm]
  | succ n ih =>
    obtain ⟨y, ys, rfl⟩ : ∃ y l, ys = y :: l := by
      cases ys with
      | nil => simp at h
      | cons y l => exact ⟨y, l, rfl⟩
    have hys : ys.length = n := by simpa using h
    rw [sum_snoc, pow_succ, ← ih ys hys, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ∀ c, R.Lm (run (strat α (ext (Fin.snoc b c : Fin (n + 1) → ZMod 4))) (y :: ys)) =
        R.Lm (run (strat α (ext b)) ys) *
          (if wd ys = none then 1 else R.G (α (wd ys), c) y) := by
      intro c
      have e2 : strat α (ext (Fin.snoc b c : Fin (n + 1) → ZMod 4)) ys = (α (wd ys), c) := by
        unfold strat; rw [hys, (ext_snoc b c).2]
      simp only [run, run_snoc α b c hys, e2, Lm, run_snd]
    simp only [e, ← Finset.mul_sum]
    congr 1
    split_ifs
    · rw [sum_zmod4]; norm_num
    · rcases y with j | ⟨μ, d⟩
      · simp only [G]; rw [sum_zmod4]; norm_num
      · simp only [G]
        by_cases hw : R.win (α (wd ys)) μ
        · simp only [hw, if_true, ← Finset.mul_sum]
          have : ∑ c, N4 (d - c) = ∑ c, N4 c := (Equiv.subLeft d).sum_comp N4
          rw [this, sum_zmod4]; obtain ⟨h0, h1, h2, h3⟩ := N4_vals
          rw [h0, h1, h2, h3]; norm_num
        · simp only [hw]; rw [sum_zmod4]; norm_num

end RData

/-! ### Averages over codebooks -/

theorem avg_one {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (i : I) (φ : A → ℝ) :
    (Fintype.card A : ℝ) * ∑ B : I → A, φ (B i) = Fintype.card (I → A) * ∑ a, φ a := by
  have e := Equiv.funSplitAt i A
  have h1 : ∑ B : I → A, φ (B i) = Fintype.card ({j // j ≠ i} → A) * ∑ a, φ a := by
    rw [← (Equiv.funSplitAt i A).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  have h2 : Fintype.card (I → A) = Fintype.card A * Fintype.card ({j // j ≠ i} → A) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [h1, h2]; push_cast; ring

theorem avg_two {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {i i' : I} (hne : i' ≠ i)
    (ψ : A → A → ℝ) :
    (Fintype.card A : ℝ) ^ 2 * ∑ B : I → A, ψ (B i) (B i') =
      Fintype.card (I → A) * ∑ a, ∑ a', ψ a a' := by
  have h1 : ∑ B : I → A, ψ (B i) (B i') =
      ∑ a, ∑ r : {j // j ≠ i} → A, ψ a (r ⟨i', hne⟩) := by
    rw [← (Equiv.funSplitAt i A).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
    simp [Equiv.funSplitAt, Equiv.piSplitAt, hne]
  have h2 : Fintype.card (I → A) = Fintype.card A * Fintype.card ({j // j ≠ i} → A) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i A), Fintype.card_prod]
  rw [h1, h2, pow_two, mul_assoc, Finset.mul_sum]
  have h3 := fun a => avg_one (⟨i', hne⟩ : {j // j ≠ i}) (fun a' => ψ a a')
  rw [Finset.sum_congr rfl fun a _ => h3 a, ← Finset.mul_sum]
  push_cast; ring

namespace RData

variable (R : RData J Mk S) (α : Option (List J) → Bool)

open Classical in
/-- The threshold decoder of a codebook. -/
noncomputable def tdec {M n : ℕ} (hM : 0 < M) (τ : ℝ) (B : Fin M → Fin n → ZMod 4)
    (ys : List (YA J Mk)) : Fin M :=
  if h : ∃ m, τ ≤ R.Lm (run (strat α (ext (B m))) ys) then h.choose else ⟨0, hM⟩

/-- The code of a codebook. -/
noncomputable def tcode {M n : ℕ} (hM : 0 < M) (τ : ℝ) (B : Fin M → Fin n → ZMod 4) :
    Code XA (YA J Mk) M where
  enc m := strat α (ext (B m))
  dec := R.tdec α hM τ B

/-- Random coding: some codebook is good for every initial state. -/
theorem random_coding (n M : ℕ) (hM : 0 < M) {τ e : ℝ} (hτ : 0 < τ)
    (he : ∀ s₀, R.Ex (star α) s₀ n (fun l => if R.Lm l < τ then 1 else 0) ≤ e) :
    ∃ B : Fin M → Fin n → ZMod 4, ∀ s₀,
      (R.tcode α hM τ B).err R.chan n s₀ ≤ Fintype.card S * (e + M / τ) := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set A := Fin n → ZMod 4
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hcA : (Fintype.card A : ℝ) = 4 ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  have hI : (0 : ℝ) < Fintype.card (Fin M → A) := by exact_mod_cast Fintype.card_pos
  have hlik : ∀ s₀ h, 0 ≤ R.chan.lik s₀ h := fun s₀ h => by
    rw [lik_eq]; exact mul_nonneg (R.lik0_nonneg _ _) (R.Gp_pos _).le
  have hlen : ∀ s₀ (f : List (YA J Mk) → XA), hsum n (fun ys => R.chan.lik s₀ (run f ys)) = 1 := by
    intro s₀ f
    have := R.Ex_det s₀ f n (fun _ => 1)
    rw [Ex_one] at this; simpa using this.symm
  -- the two error terms
  let φ : S → A → ℝ := fun s₀ b => hsum n fun ys => R.chan.lik s₀ (run (strat α (ext b)) ys) *
    (if R.Lm (run (strat α (ext b)) ys) < τ then 1 else 0)
  let ψ : S → A → A → ℝ := fun s₀ b b' => hsum n fun ys => R.chan.lik s₀ (run (strat α (ext b)) ys) *
    (if τ ≤ R.Lm (run (strat α (ext b')) ys) then 1 else 0)
  have hψ0 : ∀ s₀ b b', 0 ≤ ψ s₀ b b' := fun s₀ b b' =>
    hsum_nonneg fun ys _ => mul_nonneg (hlik _ _) (by split_ifs <;> norm_num)
  have herr : ∀ B s₀, (R.tcode α hM τ B).err R.chan n s₀ ≤
      1 / M * ∑ m, (φ s₀ (B m) + ∑ m' ∈ univ.erase m, ψ s₀ (B m) (B m')) := by
    intro B s₀
    unfold Code.err
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
    change _ ≤ hsum n _ + ∑ m' ∈ univ.erase m, hsum n _
    rw [← hsum_sum, ← hsum_add]
    refine hsum_mono fun ys _ => ?_
    have hl := hlik s₀ (run (strat α (ext (B m))) ys)
    rw [← Finset.mul_sum, ← mul_add]
    change (if R.tdec α hM τ B ys = m then 0 else R.chan.lik s₀ (run (strat α (ext (B m))) ys)) ≤ _
    have hsn : 0 ≤ ∑ m' ∈ univ.erase m,
        (if τ ≤ R.Lm (run (strat α (ext (B m'))) ys) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    split_ifs with h1 h2 h2
    · positivity
    · positivity
    · nlinarith
    · have hex : ∃ m, τ ≤ R.Lm (run (strat α (ext (B m))) ys) := ⟨m, not_lt.1 h2⟩
      have hd : R.tdec α hM τ B ys = hex.choose := by unfold tdec; rw [dif_pos hex]
      have h3 := hex.choose_spec
      rw [← hd] at h3
      have h4 : (1 : ℝ) ≤ ∑ m' ∈ univ.erase m,
          (if τ ≤ R.Lm (run (strat α (ext (B m'))) ys) then (1 : ℝ) else 0) := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun m' => if τ ≤ R.Lm (run (strat α (ext (B m'))) ys) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_erase.2 ⟨h1, mem_univ _⟩))
        simp only [if_pos h3, le_refl]
      nlinarith
  have hφsum : ∀ s₀, ∑ b, φ s₀ b ≤ Fintype.card A * e := by
    intro s₀
    have := R.avg_codeword s₀ α n (fun l => if R.Lm l < τ then 1 else 0)
    simp only [Ex_det] at this
    change ∑ b, hsum n _ ≤ _
    rw [this, hcA]
    exact mul_le_mul_of_nonneg_left (he s₀) (by positivity)
  have hψsum : ∀ s₀, ∑ b, ∑ b', ψ s₀ b b' ≤ Fintype.card A ^ 2 / τ := by
    intro s₀
    have hb : ∀ b, ∑ b', ψ s₀ b b' ≤ Fintype.card A / τ := by
      intro b
      change ∑ b', hsum n _ ≤ _
      rw [← hsum_sum]
      calc _ ≤ hsum n (fun ys => (Fintype.card A / τ) * R.chan.lik s₀ (run (strat α (ext b)) ys)) := by
            refine hsum_mono fun ys hys => ?_
            rw [← Finset.mul_sum, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (hlik _ _)
            rw [hcA, ← R.avg_gain α n ys hys, Finset.sum_div]
            refine Finset.sum_le_sum fun b' _ => ?_
            have := R.Lm_pos (run (strat α (ext b')) ys)
            split_ifs with h
            · rwa [le_div_iff₀ hτ, one_mul]
            · positivity
        _ = _ := by rw [hsum_const_mul, hlen, mul_one]
    refine (Finset.sum_le_sum fun b _ => hb b).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have havg : ∀ s₀, ∑ B : Fin M → Fin n → ZMod 4, (R.tcode α hM τ B).err R.chan n s₀ ≤ Fintype.card (Fin M → A) * (e + M / τ) := by
    intro s₀
    refine (Finset.sum_le_sum fun B _ => herr B s₀).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hm : ∀ m : Fin M, ∑ B : Fin M → A, (φ s₀ (B m) + ∑ m' ∈ univ.erase m, ψ s₀ (B m) (B m')) ≤
        Fintype.card (Fin M → A) * (e + M / τ) := by
      intro m
      rw [Finset.sum_add_distrib, Finset.sum_comm, mul_add]
      refine add_le_add ?_ ?_
      · have h1 := avg_one (I := Fin M) m (φ s₀)
        have h2 := mul_le_mul_of_nonneg_left (hφsum s₀) hI.le
        rw [← h1] at h2
        have : (Fintype.card A : ℝ) * ∑ B : Fin M → A, φ s₀ (B m) ≤
            Fintype.card A * (Fintype.card (Fin M → A) * e) := by linarith
        exact le_of_mul_le_mul_left this hA
      · have h1 : ∀ m' ∈ univ.erase m, ∑ B : Fin M → A, ψ s₀ (B m) (B m') ≤
            Fintype.card (Fin M → A) * (1 / τ) := by
          intro m' hm'
          have h1 := avg_two (I := Fin M) (Finset.ne_of_mem_erase hm') (ψ s₀)
          have h2 := mul_le_mul_of_nonneg_left (hψsum s₀) hI.le
          rw [← h1] at h2
          have : (Fintype.card A : ℝ) ^ 2 * ∑ B : Fin M → A, ψ s₀ (B m) (B m') ≤
              Fintype.card A ^ 2 * (Fintype.card (Fin M → A) * (1 / τ)) := by
            refine h2.trans (le_of_eq ?_); ring
          exact le_of_mul_le_mul_left this (by positivity)
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
          Fintype.card_fin]
        have : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le _ _
        have h3 : 0 ≤ (Fintype.card (Fin M → A) : ℝ) * (1 / τ) := by positivity
        calc _ ≤ (M : ℝ) * (Fintype.card (Fin M → A) * (1 / τ)) := mul_le_mul_of_nonneg_right this h3
          _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hm m) (by positivity)).trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hall : ∑ B : Fin M → A, ∑ s₀, (R.tcode α hM τ B).err R.chan n s₀ ≤
      ∑ _B : Fin M → A, Fintype.card S * (e + M / τ) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun s₀ _ => havg s₀).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  obtain ⟨B, -, hB⟩ := Finset.exists_le_of_sum_le ⟨fun _ _ => 0, mem_univ _⟩ hall
  refine ⟨B, fun s₀ => le_trans ?_ hB⟩
  refine Finset.single_le_sum (f := fun s₀ => (R.tcode α hM τ B).err R.chan n s₀) (fun s _ => ?_)
    (mem_univ s₀)
  unfold Code.err
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => hsum_nonneg fun ys _ => ?_)
  split_ifs; exacts [le_rfl, hlik _ _]

/-- Every rate below the mean win rate of `α` is achieved by codes with predictions `α`. -/
theorem achieve {R' : ℝ} (hR : 0 ≤ R') (hlt : R' < 1 / 8 * Eword (R.ga α)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (c : Code XA (YA J Mk) M),
      (∃ β : Fin M → ℕ → ZMod 4, ∀ m h, c.enc m h = (α (wd h), β m h.length)) ∧
      (2 : ℝ) ^ ((n : ℝ) * R') ≤ M ∧ ∀ s₀, c.err R.chan n s₀ ≤ ε := by
  intro ε hε
  obtain ⟨s₁⟩ := R.nonempty_S
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.2 ⟨s₁⟩
  set Cv := 1 / 8 * Eword (R.ga α) with hCv
  set δ := (Cv - R') / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- both error terms vanish
  have hlim : Filter.Tendsto (fun n : ℕ => (Fintype.card S : ℝ) *
      (16 / ((n : ℝ) * δ ^ 2) + 2 * ((2 : ℝ) ^ (-δ)) ^ n)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 16 / ((n : ℝ) * δ ^ 2)) Filter.atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop
        (Filter.Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop) _
    have h2 : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ (-δ)) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    simpa using ((h1.add (h2.const_mul 2)).const_mul (Fintype.card S : ℝ))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / δ)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hnδ : 1 ≤ (n : ℝ) * δ := by
    have : 1 / δ ≤ n := hN₂.trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rwa [div_le_iff₀ hδ0] at this
  set P : ℝ := (2 : ℝ) ^ ((n : ℝ) * R') with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by norm_num) (by positivity)
  have hM0 : 0 < ⌈P⌉₊ := Nat.ceil_pos.2 (by linarith)
  set τ : ℝ := (2 : ℝ) ^ ((n : ℝ) * (Cv - δ)) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨B, hB⟩ := R.random_coding α n ⌈P⌉₊ hM0 hτ0
    (fun s₀ => R.gain_deviation s₀ α n hδ0 hnδ)
  refine ⟨⌈P⌉₊, R.tcode α hM0 τ B, ⟨fun m => ext (B m), fun m h => rfl⟩, Nat.le_ceil _, fun s₀ => ?_⟩
  refine (hB s₀).trans (le_trans ?_ (hN₁ n ((le_max_left _ _).trans hn)).le)
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hS.le
  rw [div_le_iff₀ hτ0]
  have h1 : (⌈P⌉₊ : ℝ) ≤ 2 * P := by have := Nat.ceil_lt_add_one (by linarith : 0 ≤ P); linarith
  refine h1.trans (le_of_eq ?_)
  rw [mul_assoc]; congr 1
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) n, ← Real.rpow_mul (by norm_num), hτ, hP,
    ← Real.rpow_add (by norm_num)]
  congr 1; rw [hδ]; ring

/-! ### The capacities -/

theorem capFb_eq : R.chan.capFb = 1 / 8 * Eword R.gmax := by
  unfold FSC.capFb
  apply le_antisymm
  · exact Real.sSup_le (fun r hr => R.achievableFb_le hr.1 hr.2)
      (by have := R.Eword_gmax_nonneg; positivity)
  · set α : Option (List J) → Bool := fun o => match o with
      | none => false
      | some w => decide (R.gw false w ≤ R.gw true w)
    have hg : R.ga α = R.gmax := by
      funext w
      unfold ga gmax
      by_cases h : R.gw false w ≤ R.gw true w
      · simp [α, h]
      · simp [α, h, (not_le.1 h).le]
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    by_cases h0 : 0 ≤ r
    · refine le_csSup ⟨1 / 8 * Eword R.gmax, fun r hr => R.achievableFb_le hr.1 hr.2⟩ ⟨h0, ?_⟩
      intro ε hε
      rw [← hg] at hr
      obtain ⟨N, hN⟩ := R.achieve α h0 hr ε hε
      exact ⟨N, fun n hn => by obtain ⟨M, c, -, h⟩ := hN n hn; exact ⟨M, c, h⟩⟩
    · exact (not_le.1 h0).le.trans (Real.sSup_nonneg fun r hr => hr.1)

theorem capNoFb_eq :
    R.chan.capNoFb = 1 / 8 * max (Eword (R.gw false)) (Eword (R.gw true)) := by
  unfold FSC.capNoFb
  apply le_antisymm
  · exact Real.sSup_le (fun r hr => R.achievableNoFb_le hr.1 hr.2) (by
      have := (R.Eword_gw_nonneg false).trans (le_max_left _ (Eword (R.gw true))); positivity)
  · have key : ∀ a, 1 / 8 * Eword (R.gw a) ≤ sSup {r | 0 ≤ r ∧ R.chan.AchievableNoFb r} := by
      intro a
      refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
      by_cases h0 : 0 ≤ r
      · refine le_csSup ⟨_, fun r hr => R.achievableNoFb_le hr.1 hr.2⟩ ⟨h0, ?_⟩
        intro ε hε
        obtain ⟨N, hN⟩ := R.achieve (fun _ => a) h0 hr ε hε
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨M, c, ⟨β, hβ⟩, h⟩ := hN n hn
        exact ⟨M, c, fun m h h' hl => by rw [hβ, hβ, hl], h⟩
      · exact (not_le.1 h0).le.trans (Real.sSup_nonneg fun r hr => hr.1)
    rcases max_choice (Eword (R.gw false)) (Eword (R.gw true)) with h | h <;> rw [h] <;> exact key _

end RData

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
