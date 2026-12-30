import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Achieve
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.WordLin
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.CitedInputs

/-!
# Undecidability of a strict feedback gain

A family of eight-state channels with fixed rational parameters except the reset law, which encodes the
starting distribution of a probabilistic finite automaton.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-- States: the seven automaton states and one extra state. -/
abbrev S8 := Option (Fin 7)

/-- Deviation from the uniform matrix. -/
noncomputable def devM (M : Matrix (Fin 7) (Fin 7) ℚ) : S8 → S8 → ℝ
  | some i, some k => (M i k : ℝ) - 1 / 7
  | _, _ => 0

/-- State biases of the second mark bit. -/
noncomputable def gbias : S8 → ℝ
  | some i => (if i = 0 then 1 else 0) - 15 / 56
  | none => 7 / 8

/-- Mark law: a fair bit and a bit with bias `g_s/4`. -/
noncomputable def kap8 (s : S8) (μ : Bool × Bool) : ℝ :=
  1 / 2 * if μ.2 then 1 / 2 + gbias s / 4 else 1 / 2 - gbias s / 4

theorem gbias_bounds (s : S8) : -(15 / 56) ≤ gbias s ∧ gbias s ≤ 7 / 8 := by
  rcases s with _ | i
  · norm_num [gbias]
  · simp only [gbias]; split_ifs <;> norm_num

/-- The reset law with rational weights given by eight numerators (uniform when all vanish); the
last numerator belongs to the extra state. -/
noncomputable def rho8 (c : Fin 8 → ℕ) (s : S8) : ℝ :=
  if ∑ k, c k = 0 then 1 / 8 else
    (match s with
      | some i => (c i.castSucc : ℝ)
      | none => (c (Fin.last 7) : ℝ)) / ∑ k, (c k : ℝ)

/-- Admissible automaton matrices: positive and doubly stochastic. -/
structure Adm (M : Fin 6 → Matrix (Fin 7) (Fin 7) ℚ) : Prop where
  pos : ∀ j s s', 0 < M j s s'
  row : ∀ j s, ∑ s', M j s s' = 1
  col : ∀ j s', ∑ s, M j s s' = 1

variable {M : Fin 6 → Matrix (Fin 7) (Fin 7) ℚ}

theorem devM_ge (hM : Adm M) (j : Fin 6) (s s' : S8) : -(1 / 7) ≤ devM (M j) s s' := by
  rcases s with _ | i
  · rcases s' with _ | k <;> norm_num [devM]
  · rcases s' with _ | k
    · norm_num [devM]
    · have : (0 : ℝ) < (M j i k : ℝ) := by exact_mod_cast hM.pos j i k
      simp only [devM]; linarith

/-- Renewal data of the undecidable family. -/
noncomputable def uData (M : Fin 6 → Matrix (Fin 7) (Fin 7) ℚ) (hM : Adm M) (c : Fin 8 → ℕ) :
    RData (Fin 6) (Bool × Bool) S8 where
  T j s s' := 1 / 8 + 1 / 16 * devM (M j) s s'
  ρ := rho8 c
  κ := kap8
  win a μ := if a then μ.2 else μ.1
  T_nonneg j s s' := by linarith [devM_ge hM j s s']
  T_sum j s := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have : ∑ s', devM (M j) s s' = 0 := by
      rcases s with _ | i
      · exact Finset.sum_eq_zero fun s' _ => by simp [devM]
      · rw [Fintype.sum_option]
        have h : ∑ k, (M j i k : ℝ) = 1 := by exact_mod_cast hM.row j i
        simp only [devM, Finset.sum_sub_distrib, h]; simp
    rw [this]; simp
  ρ_nonneg s := by
    unfold rho8
    split_ifs
    · norm_num
    · apply div_nonneg
      · rcases s with _ | i <;> exact Nat.cast_nonneg _
      · exact Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  ρ_sum := by
    unfold rho8
    split_ifs with h
    · simp
    · have h0 : (∑ k, (c k : ℝ)) ≠ 0 := by exact_mod_cast h
      have e := Fin.sum_univ_castSucc fun k : Fin 8 => (c k : ℝ)
      rw [← Finset.sum_div, Fintype.sum_option, div_eq_one_iff_eq h0, e]
      exact add_comm _ _
  κ_nonneg s μ := by
    have := gbias_bounds s
    unfold kap8; split_ifs <;> linarith [this.1, this.2]
  κ_sum s := by
    rw [Fintype.sum_prod_type]; simp [kap8]; ring

theorem uData_ρ (hM : Adm M) (c : Fin 8 → ℕ) : (uData M hM c).ρ = rho8 c := rfl
theorem uData_T (hM : Adm M) (c : Fin 8 → ℕ) (j : Fin 6) (s s' : S8) :
    (uData M hM c).T j s s' = 1 / 8 + 1 / 16 * devM (M j) s s' := rfl
theorem uData_κ (hM : Adm M) (c : Fin 8 → ℕ) : (uData M hM c).κ = kap8 := rfl

/-- The channel with eight states, eight inputs and twenty-two outputs. -/
noncomputable def Wund (M : Fin 6 → Matrix (Fin 7) (Fin 7) ℚ) (hM : Adm M) (c : Fin 8 → ℕ) :
    FSC XA (YA (Fin 6) (Bool × Bool)) S8 := (uData M hM c).chan

theorem Wund_sizes : Fintype.card S8 = 8 ∧ Fintype.card XA = 8 ∧
    Fintype.card (YA (Fin 6) (Bool × Bool)) = 22 := by
  refine ⟨by simp, by simp [ZMod.card], by simp [ZMod.card]⟩

/-- Every kernel entry is rational. -/
theorem Wund_rational (hM : Adm M) (c : Fin 8 → ℕ) (s : S8) (x : XA)
    (y : YA (Fin 6) (Bool × Bool)) (s' : S8) : ∃ q : ℚ, (Wund M hM c).W s x y s' = q := by
  have hT : ∀ j, ∃ q : ℚ, devM (M j) s s' = q := by
    intro j
    rcases s with _ | i <;> rcases s' with _ | k
    · exact ⟨0, by simp [devM]⟩
    · exact ⟨0, by simp [devM]⟩
    · exact ⟨0, by simp [devM]⟩
    · exact ⟨M j i k - 1 / 7, by simp [devM]⟩
  have hg : ∃ q : ℚ, gbias s = q := by
    rcases s with _ | i
    · exact ⟨7 / 8, by simp [gbias]⟩
    · exact ⟨(if i = 0 then 1 else 0) - 15 / 56, by simp only [gbias]; split_ifs <;> push_cast <;> ring⟩
  have hr : ∃ q : ℚ, rho8 c s' = q := by
    unfold rho8
    split_ifs
    · exact ⟨1 / 8, by norm_num⟩
    · rcases s' with _ | i
      · exact ⟨(c (Fin.last 7) : ℚ) / ∑ k, (c k : ℚ), by push_cast; rfl⟩
      · exact ⟨(c i.castSucc : ℚ) / ∑ k, (c k : ℚ), by push_cast; rfl⟩
  rcases y with j | ⟨μ, d⟩
  · obtain ⟨q, hq⟩ := hT j
    refine ⟨1 / 2 * (1 / 6) * (1 / 8 + 1 / 16 * q), ?_⟩
    change 1 / 2 * (1 / (Fintype.card (Fin 6) : ℝ)) * (1 / 8 + 1 / 16 * devM (M j) s s') = _
    rw [hq, Fintype.card_fin]; push_cast; ring
  · obtain ⟨q, hq⟩ := hg
    obtain ⟨r, hr⟩ := hr
    have hk : ∃ q : ℚ, kap8 s μ = q := by
      unfold kap8; rw [hq]
      split_ifs
      · exact ⟨1 / 2 * (1 / 2 + q / 4), by push_cast; ring⟩
      · exact ⟨1 / 2 * (1 / 2 - q / 4), by push_cast; ring⟩
    have hN : ∃ q : ℚ, (if (uData M hM c).win x.1 μ then N4 (d - x.2) else 1 / 4) = q := by
      unfold N4
      split_ifs
      · exact ⟨1 / 2, by norm_num⟩
      · exact ⟨1 / 4, by norm_num⟩
      · exact ⟨1 / 8, by norm_num⟩
      · exact ⟨1 / 4, by norm_num⟩
    obtain ⟨k, hk⟩ := hk
    obtain ⟨m, hm⟩ := hN
    refine ⟨1 / 2 * k * m * r, ?_⟩
    change 1 / 2 * kap8 s μ * _ * rho8 c s' = _
    rw [hk, hm, hr]; push_cast; ring

/-! ### The reduction -/

/-- Reset numerators encoding the starting distribution with numerators `a`. -/
def red (a : Fin 7 → ℕ) (i : Fin 8) : ℕ :=
  if h : (i : ℕ) < 7 then 2 * (∑ k, a k) + a ⟨i, h⟩ else ∑ k, a k

theorem red_castSucc (a : Fin 7 → ℕ) (i : Fin 7) : red a i.castSucc = 2 * (∑ k, a k) + a i := by
  unfold red; rw [dif_pos (by simp)]; rfl

theorem red_last (a : Fin 7 → ℕ) : red a (Fin.last 7) = ∑ k, a k := by
  unfold red; rw [dif_neg (by simp)]

theorem red_sum (a : Fin 7 → ℕ) : ∑ k, red a k = 16 * ∑ k, a k := by
  rw [Fin.sum_univ_castSucc, red_last]
  simp only [red_castSucc, Finset.sum_add_distrib]
  simp; ring

theorem rho8_red {a : Fin 7 → ℕ} (ha : 0 < ∑ k, a k) :
    (∀ i, rho8 (red a) (some i) = 1 / 8 + 1 / 16 * (ratDist a i : ℝ)) ∧
      rho8 (red a) none = 1 / 16 := by
  have h0 : ∑ k, red a k ≠ 0 := by rw [red_sum]; omega
  have h1 : (∑ k, (red a k : ℝ)) = 16 * ∑ k, (a k : ℝ) := by exact_mod_cast red_sum a
  have h2 : (∑ k, (a k : ℝ)) ≠ 0 := by exact_mod_cast ha.ne'
  constructor
  · intro i
    unfold rho8 ratDist
    rw [if_neg h0, h1]
    simp only [red_castSucc]
    push_cast; field_simp; ring
  · unfold rho8
    rw [if_neg h0, h1]
    simp only [red_last]
    push_cast; field_simp

theorem readWord_snoc (π : Fin 7 → ℚ) (w : List (Fin 6)) (j : Fin 6) (k : Fin 7) :
    readWord M π (w ++ [j]) k = ∑ i, readWord M π w i * M j i k := by
  simp [readWord, Matrix.vecMul, dotProduct]

theorem readWord_sum (hM : Adm M) {π : Fin 7 → ℚ} (hπ : ∑ i, π i = 1) (w : List (Fin 6)) :
    ∑ i, readWord M π w i = 1 := by
  induction w using List.reverseRecOn with
  | nil => simpa [readWord] using hπ
  | append_singleton w j ih =>
    simp only [readWord_snoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hM.row, mul_one, ih]

theorem readWord_nonneg (hM : Adm M) {π : Fin 7 → ℚ} (hπ : ∀ i, 0 ≤ π i) (w : List (Fin 6)) :
    ∀ i, 0 ≤ readWord M π w i := by
  induction w using List.reverseRecOn with
  | nil => simpa [readWord] using hπ
  | append_singleton w j ih =>
    intro k
    rw [readWord_snoc]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (hM.pos j i k).le

theorem ratDist_facts {a : Fin 7 → ℕ} (ha : 0 < ∑ k, a k) :
    (∀ i, 0 ≤ ratDist a i) ∧ ∑ i, ratDist a i = 1 := by
  have h2 : (∑ k, (a k : ℚ)) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _), ?_⟩
  unfold ratDist; rw [← Finset.sum_div, div_self h2]

/-- State law after a word of the reduced channel (the word is stored most recent letter first). -/
theorem ubw (hM : Adm M) {a : Fin 7 → ℕ} (ha : 0 < ∑ k, a k) (w : List (Fin 6)) :
    (∀ i, (uData M hM (red a)).bw w (some i) = 1 / 8 + (1 / 16) ^ (w.length + 1) *
      ((readWord M (ratDist a) w.reverse i : ℝ) - if w = [] then 0 else 1 / 7)) ∧
    (uData M hM (red a)).bw w none = if w = [] then 1 / 16 else 1 / 8 := by
  obtain ⟨hr1, hr2⟩ := rho8_red ha
  induction w with
  | nil =>
    refine ⟨fun i => ?_, ?_⟩
    · rw [RData.bw, uData_ρ, hr1]; simp [readWord]
    · rw [RData.bw, uData_ρ, hr2]; simp
  | cons j w ih =>
    have hs := ((uData M hM (red a)).bw_prob w).2
    have hrs : ∑ i, (readWord M (ratDist a) w.reverse i : ℝ) = 1 := by
      exact_mod_cast readWord_sum hM (ratDist_facts ha).2 w.reverse
    have hstep : ∀ s', (uData M hM (red a)).bw (j :: w) s' = 1 / 8 +
        1 / 16 * ∑ s, (uData M hM (red a)).bw w s * devM (M j) s s' := by
      intro s'
      simp only [RData.bw, uData_T]
      have e : ∀ s, (uData M hM (red a)).bw w s * (1 / 8 + 1 / 16 * devM (M j) s s') =
          1 / 8 * (uData M hM (red a)).bw w s +
            1 / 16 * ((uData M hM (red a)).bw w s * devM (M j) s s') := fun s => by ring
      rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hs, mul_one]
    refine ⟨fun k => ?_, ?_⟩
    · rw [hstep, Fintype.sum_option]
      have hcol : ∑ i, (M j i k : ℝ) = 1 := by exact_mod_cast hM.col j k
      have hrw : (readWord M (ratDist a) (j :: w).reverse k : ℝ) =
          ∑ i, (readWord M (ratDist a) w.reverse i : ℝ) * (M j i k : ℝ) := by
        rw [List.reverse_cons, readWord_snoc]; push_cast; rfl
      set ε : ℝ := if w = [] then 0 else 1 / 7
      set x : ℝ := (1 / 16) ^ (w.length + 1)
      have hsum : ∑ i, (uData M hM (red a)).bw w (some i) * devM (M j) (some i) (some k) =
          x * ((readWord M (ratDist a) (j :: w).reverse k : ℝ) - 1 / 7) := by
        have : ∀ i, (uData M hM (red a)).bw w (some i) * devM (M j) (some i) (some k) =
            (1 / 8 - x * ε) * (M j i k : ℝ) - (1 / 8 - x * ε) * (1 / 7) +
            (x * ((readWord M (ratDist a) w.reverse i : ℝ) * (M j i k : ℝ)) -
              x * (1 / 7) * (readWord M (ratDist a) w.reverse i : ℝ)) := by
          intro i; rw [ih.1 i]; simp only [devM]; ring
        rw [Finset.sum_congr rfl fun i _ => this i]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, hrs, hrw]
        simp; ring
      rw [hsum]
      simp only [devM, mul_zero, zero_add, List.length_cons, reduceCtorEq, if_false]
      rw [pow_succ _ (w.length + 1)]; ring
    · rw [hstep, Finset.sum_eq_zero fun s _ => by rcases s with _ | i <;> simp [devM]]
      simp

/-- Win probabilities of the reduced channel. -/
theorem ugw (hM : Adm M) {a : Fin 7 → ℕ} (ha : 0 < ∑ k, a k) (w : List (Fin 6)) :
    (uData M hM (red a)).gw false w = 1 / 2 ∧
    (uData M hM (red a)).gw true w = 1 / 2 + 1 / 4 * ((1 / 16) ^ (w.length + 1) *
      ((readWord M (ratDist a) w.reverse 0 : ℝ) - if w = [] then 8 / 7 else 1 / 7)) := by
  have hs := ((uData M hM (red a)).bw_prob w).2
  obtain ⟨h1, h2⟩ := ubw hM ha w
  have hpw : ∀ b, (uData M hM (red a)).gw b w =
      ∑ s, (uData M hM (red a)).bw w s * (if b then 1 / 2 + gbias s / 4 else 1 / 2) := by
    intro b
    simp only [RData.gw, RData.pw, RData.mkP, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp only [uData, kap8, if_true, if_false, Bool.false_eq_true, add_zero, zero_add,
      ← Finset.sum_add_distrib] <;> exact Finset.sum_congr rfl fun s _ => by ring
  constructor
  · rw [hpw]; simp only [Bool.false_eq_true, if_false]; rw [← Finset.sum_mul, hs, one_mul]
  · rw [hpw]
    simp only [if_true, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hs, one_mul]
    congr 1
    have hrs : ∑ i, (readWord M (ratDist a) w.reverse i : ℝ) = 1 := by
      exact_mod_cast readWord_sum hM (ratDist_facts ha).2 w.reverse
    rw [Fintype.sum_option, h2]
    simp only [h1, gbias]
    rw [Fin.sum_univ_succ] at hrs ⊢
    simp only [if_true, Fin.succ_ne_zero, if_false]
    set r0 := (readWord M (ratDist a) w.reverse 0 : ℝ)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      eq_sub_of_add_eq' hrs]
    split_ifs with hw
    · subst hw; simp; ring
    · simp; ring

/-- `C = 1/16` for every reduced channel. -/
theorem uC (hM : Adm M) {a : Fin 7 → ℕ} (ha : 0 < ∑ k, a k) :
    (Wund M hM (red a)).capNoFb = 1 / 16 := by
  rw [Wund, RData.capNoFb_eq]
  have h0 : (uData M hM (red a)).gw false = fun _ => 1 / 2 := funext fun w => (ugw hM ha w).1
  rw [h0, Eword_const, max_eq_left]
  · norm_num
  -- the state-dependent prediction is worse on average
  let ind : List (Fin 6) → ℝ := fun w => if w = [] then 1 else 0
  have hind : 1 / 2 ≤ Eword ind := by
    have := Eword_ge_single (g := ind) (B := 1) (fun w => by change 0 ≤ ite _ _ _; split_ifs <;> norm_num)
      (fun w => by change ite _ _ _ ≤ (1 : ℝ); split_ifs <;> norm_num) []
    simpa [ind] using this
  have hr01 : ∀ w : List (Fin 6), 0 ≤ (readWord M (ratDist a) w 0 : ℝ) ∧
      (readWord M (ratDist a) w 0 : ℝ) ≤ 1 := by
    intro w
    have h1 := readWord_nonneg hM (ratDist_facts ha).1 w
    have h2 := readWord_sum hM (ratDist_facts ha).2 w
    refine ⟨by exact_mod_cast h1 0, ?_⟩
    have : readWord M (ratDist a) w 0 ≤ 1 := by
      rw [← h2]; exact Finset.single_le_sum (fun i _ => h1 i) (mem_univ 0)
    exact_mod_cast this
  have hle : ∀ w, (uData M hM (red a)).gw true w ≤
      (1 / 2 + 1 / 1024) + (-(1 / 448 + 1 / 1024)) * ind w := by
    intro w
    rw [(ugw hM ha w).2]
    change _ ≤ _ + _ * (if w = [] then 1 else 0)
    have h1 := hr01 w.reverse
    split_ifs with hw
    · subst hw; have h1' := hr01 []; simp only [List.length_nil]; norm_num; linarith [h1'.2]
    · have hl : 1 ≤ w.length := List.length_pos_iff.2 hw
      have h2 : (1 / 16 : ℝ) ^ (w.length + 1) ≤ (1 / 16) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : (0 : ℝ) < (1 / 16) ^ (w.length + 1) := by positivity
      norm_num at h2
      nlinarith [h1.1, h1.2]
  have h := Eword_mono (B := 1) (fun w => ((uData M hM (red a)).gw_bounds true w).1) hle (fun w => by
    have : 0 ≤ ind w := by change 0 ≤ ite _ _ _; split_ifs <;> norm_num
    nlinarith)
  rw [Eword_add (B := 1) (B' := 1) (fun w => by norm_num [abs_of_pos]) (fun w => by
      change |_ * ite _ _ _| ≤ (1 : ℝ); split_ifs <;> norm_num [abs_of_neg, abs_of_pos]),
    Eword_const, Eword_const_mul] at h
  linarith

/-- The reduced channel has a strict feedback gain exactly when a nonempty word is accepted. -/
theorem uCfb (hM : Adm M) {a : Fin 7 → ℕ} (ha : 0 < ∑ k, a k) :
    1 / 16 < (Wund M hM (red a)).capFb ↔
      ∃ w : List (Fin 6), w ≠ [] ∧ 1 / 7 < readWord M (ratDist a) w 0 := by
  rw [Wund, RData.capFb_eq]
  set R := uData M hM (red a)
  have hg : ∀ w, R.gmax w = max (1 / 2) (R.gw true w) := fun w => by
    unfold RData.gmax; rw [(ugw hM ha w).1]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have : R.gmax = fun _ => 1 / 2 := by
      funext w
      rw [hg, max_eq_left]
      rw [(ugw hM ha w).2]
      have hp : (0 : ℝ) < (1 / 16) ^ (w.length + 1) := by positivity
      split_ifs with hw
      · subst hw
        have h1 := readWord_nonneg hM (ratDist_facts ha).1 []
        have h2 := readWord_sum hM (ratDist_facts ha).2 []
        have h3 : readWord M (ratDist a) [] 0 ≤ 1 := by
          rw [← h2]; exact Finset.single_le_sum (fun i _ => h1 i) (mem_univ 0)
        have h4 : (readWord M (ratDist a) ([] : List (Fin 6)).reverse 0 : ℝ) ≤ 1 := by
          exact_mod_cast h3
        nlinarith
      · have h1 := hcon w.reverse (by simpa using hw)
        have h2 : (readWord M (ratDist a) w.reverse 0 : ℝ) ≤ 1 / 7 := by
          have : ((readWord M (ratDist a) w.reverse 0 : ℚ) : ℝ) ≤ ((1 / 7 : ℚ) : ℝ) := by
            exact_mod_cast h1
          push_cast at this; exact this
        nlinarith
    rw [this, Eword_const] at h
    norm_num at h
  · rintro ⟨w, hw, hacc⟩
    have h1 : (1 / 7 : ℝ) < (readWord M (ratDist a) w 0 : ℝ) := by
      have : ((1 / 7 : ℚ) : ℝ) < ((readWord M (ratDist a) w 0 : ℚ) : ℝ) := by exact_mod_cast hacc
      push_cast at this; exact this
    have h2 : 1 / 2 < R.gw true w.reverse := by
      rw [(ugw hM ha w.reverse).2, List.reverse_reverse, if_neg (by simpa using hw)]
      have hp : (0 : ℝ) < (1 / 16) ^ (w.reverse.length + 1) := by positivity
      nlinarith [mul_pos hp (sub_pos.2 h1)]
    have hge : ∀ v, 1 / 2 ≤ R.gmax v := fun v => by rw [hg]; exact le_max_left _ _
    have hb := R.gmax_bounds
    have h3 := Eword_ge_single (g := fun v => R.gmax v + (-1) * (1 / 2)) (B := 1)
      (fun v => by linarith [hge v]) (fun v => by linarith [(hb v).2]) w.reverse
    rw [Eword_add (B := 1) (B' := 1) (fun v => abs_le.2 ⟨by linarith [(hb v).1], (hb v).2⟩)
      (fun v => by norm_num [abs_of_neg, abs_of_pos]), Eword_const] at h3
    have h4 : 0 < R.gmax w.reverse + (-1) * (1 / 2) := by
      have : R.gw true w.reverse ≤ R.gmax w.reverse := R.gw_le_gmax true _
      linarith
    have h5 : 0 < 1 / 2 * ((1 / (2 * (Fintype.card (Fin 6) : ℝ))) ^ w.reverse.length *
        (R.gmax w.reverse + (-1) * (1 / 2))) := by
      have : (0 : ℝ) < Fintype.card (Fin 6) := cardJ_pos
      positivity
    linarith

theorem Wund_inl (hM : Adm M) (c : Fin 8 → ℕ) (s : S8) (x : XA) (j : Fin 6) (s' : S8) :
    (Wund M hM c).W s x (.inl j) s' =
      1 / 2 * (1 / (Fintype.card (Fin 6) : ℝ)) * (1 / 8 + 1 / 16 * devM (M j) s s') := rfl

theorem Wund_inr (hM : Adm M) (c : Fin 8 → ℕ) (s : S8) (x : XA) (μ : Bool × Bool) (d : ZMod 4)
    (s' : S8) : (Wund M hM c).W s x (.inr (μ, d)) s' =
      1 / 2 * kap8 s μ * (if (uData M hM c).win x.1 μ then N4 (d - x.2) else 1 / 4) * rho8 c s' := rfl

/-- Uniform positivity of the reduced channels. -/
theorem uPos (hM : Adm M) {a : Fin 7 → ℕ} (ha : 0 < ∑ k, a k) (s : S8) (x : XA)
    (y : YA (Fin 6) (Bool × Bool)) (s' : S8) : 9 / 16384 ≤ (Wund M hM (red a)).W s x y s' := by
  obtain ⟨hr1, hr2⟩ := rho8_red ha
  have hr : 1 / 16 ≤ rho8 (red a) s' := by
    rcases s' with _ | i
    · rw [hr2]
    · rw [hr1]
      have : (0 : ℝ) ≤ (ratDist a i : ℝ) := by exact_mod_cast (ratDist_facts ha).1 i
      linarith
  rcases y with j | ⟨μ, d⟩
  · rw [Wund_inl]
    have := devM_ge hM j s s'
    rw [Fintype.card_fin]; norm_num; linarith
  · rw [Wund_inr]
    have hg := gbias_bounds s
    have hk : 9 / 64 ≤ kap8 s μ := by unfold kap8; split_ifs <;> linarith [hg.1, hg.2]
    have hN : 1 / 8 ≤ (if (uData M hM (red a)).win x.1 μ then N4 (d - x.2) else (1 / 4 : ℝ)) := by
      unfold N4; split_ifs <;> norm_num
    calc (9 / 16384 : ℝ) = 1 / 2 * (9 / 64) * (1 / 8) * (1 / 16) := by norm_num
      _ ≤ _ := by gcongr

/-! ### Computability of the reduction -/

theorem primrec_sum7 : Primrec fun a : Fin 7 → ℕ => ∑ k, a k := by
  have h : ∀ k : Fin 7, Primrec fun a : Fin 7 → ℕ => a k := fun k =>
    Primrec.fin_app.comp Primrec.id (Primrec.const k)
  have h' := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)
  refine h'.of_eq fun a => ?_
  simp [Fin.sum_univ_succ]; ring

theorem primrec_red : Primrec red := by
  rw [Primrec.fin_curry]
  let c7 : Fin 8 → Fin 7 := fun i => if h : (i : ℕ) < 7 then ⟨i, h⟩ else 0
  let b7 : Fin 8 → Bool := fun i => decide ((i : ℕ) < 7)
  have hD : Primrec fun p : (Fin 7 → ℕ) × Fin 8 => ∑ k, p.1 k := primrec_sum7.comp Primrec.fst
  have ha : Primrec fun p : (Fin 7 → ℕ) × Fin 8 => p.1 (c7 p.2) :=
    Primrec.fin_app.comp Primrec.fst ((Primrec.dom_finite c7).comp Primrec.snd)
  have h := Primrec.cond ((Primrec.dom_finite b7).comp Primrec.snd)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hD) ha) hD
  refine h.of_eq fun p => ?_
  obtain ⟨a, i⟩ := p
  change _ = red a i
  unfold red
  by_cases hi : (i : ℕ) < 7 <;> simp [b7, c7, hi]

/-- **Undecidability of a strict feedback gain.** Given Rote's theorem there are six fixed rational
matrices for which no algorithm, even a partial one that need only halt with the right answer on the
channels whose entries are at least `9/16384` and whose capacity without feedback is `1/16`, decides
`C_FB > C` from the rational reset law. -/
theorem undecidable_gain (hRote : RoteTheorem) :
    ∃ (M : Fin 6 → Matrix (Fin 7) (Fin 7) ℚ) (hM : Adm M),
      ¬ ∃ f : (Fin 8 → ℕ) →. Bool, Partrec f ∧ ∀ c : Fin 8 → ℕ,
        (∀ s x y s', 9 / 16384 ≤ (Wund M hM c).W s x y s') → (Wund M hM c).capNoFb = 1 / 16 →
        ∃ b ∈ f c, (b = true ↔ (Wund M hM c).capNoFb < (Wund M hM c).capFb) := by
  obtain ⟨M, h1, h2, h3, hU⟩ := hRote
  refine ⟨M, ⟨h1, h2, h3⟩, ?_⟩
  set hM : Adm M := ⟨h1, h2, h3⟩
  rintro ⟨f, hf, hc⟩
  apply hU
  classical
  refine ⟨Classical.decPred _, ?_⟩
  have hD : Primrec fun a : Fin 7 → ℕ => ∑ k, a k := primrec_sum7
  have h0 : Primrec fun a : Fin 7 → ℕ => a 0 := Primrec.fin_app.comp Primrec.id (Primrec.const 0)
  have c1 : Computable fun a : Fin 7 → ℕ => decide (∑ k, a k = 0) :=
    (Primrec.eq.comp hD (Primrec.const 0)).decide.to_comp
  have c2 : Computable fun a : Fin 7 → ℕ => decide (∑ k, a k < 7 * a 0) :=
    (Primrec.nat_lt.comp hD (Primrec.nat_mul.comp (Primrec.const 7) h0)).decide.to_comp
  have hP := Partrec.cond c1 (Computable.const false).partrec
    (Partrec.cond c2 (Computable.const true).partrec (hf.comp primrec_red.to_comp))
  refine hP.of_eq_tot fun a => ?_
  suffices h : ∃ b ∈ (bif decide (∑ k, a k = 0) then Part.some false
      else bif decide (∑ k, a k < 7 * a 0) then Part.some true else f (red a)),
      (b = true ↔ (0 < ∑ k, a k ∧ ∃ w : List (Fin 6), 1 / 7 < readWord M (ratDist a) w 0)) by
    obtain ⟨b, hb, hiff⟩ := h
    have hb' : decide (0 < ∑ k, a k ∧ ∃ w : List (Fin 6), 1 / 7 < readWord M (ratDist a) w 0) = b := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hiff.symm
    rw [← hb'] at hb
    convert hb using 1
    · rfl
    · exact decide_eq_decide.2 Iff.rfl
  by_cases ha : ∑ k, a k = 0
  · refine ⟨false, ?_, fun h => by simp at h, fun h => absurd ha h.1.ne'⟩
    rw [decide_eq_true ha]; exact Part.mem_some _
  have ha' : 0 < ∑ k, a k := Nat.pos_of_ne_zero ha
  have hempty : (1 / 7 < readWord M (ratDist a) [] 0) ↔ ∑ k, a k < 7 * a 0 := by
    have hq : (0 : ℚ) < ∑ k, (a k : ℚ) := by exact_mod_cast ha'
    simp only [readWord, List.foldl_nil, ratDist]
    rw [div_lt_div_iff₀ (by norm_num) hq]
    constructor
    · intro h; have : ((∑ k, a k : ℕ) : ℚ) < ((7 * a 0 : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · intro h; have : ((∑ k, a k : ℕ) : ℚ) < ((7 * a 0 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  by_cases h7 : ∑ k, a k < 7 * a 0
  · have : (0 < ∑ k, a k ∧ ∃ w : List (Fin 6), 1 / 7 < readWord M (ratDist a) w 0) :=
      ⟨ha', [], hempty.2 h7⟩
    refine ⟨true, ?_, fun _ => this, fun _ => rfl⟩
    rw [decide_eq_false ha, decide_eq_true h7]; exact Part.mem_some _
  · obtain ⟨b, hb, hiff⟩ := hc (red a) (uPos hM ha') (uC hM ha')
    rw [uC hM ha', uCfb hM ha'] at hiff
    refine ⟨b, ?_, hiff.trans ⟨?_, ?_⟩⟩
    · rw [decide_eq_false ha, decide_eq_false h7]; exact hb
    · rintro ⟨w, -, hw⟩; exact ⟨ha', w, hw⟩
    · rintro ⟨-, w, hw⟩
      refine ⟨w, ?_, hw⟩
      rintro rfl; exact h7 (hempty.1 hw)

/-- The same for the fixed threshold: no such algorithm decides `C_FB > 1/16`. -/
theorem undecidable_threshold (hRote : RoteTheorem) :
    ∃ (M : Fin 6 → Matrix (Fin 7) (Fin 7) ℚ) (hM : Adm M),
      ¬ ∃ f : (Fin 8 → ℕ) →. Bool, Partrec f ∧ ∀ c : Fin 8 → ℕ,
        (∀ s x y s', 9 / 16384 ≤ (Wund M hM c).W s x y s') → (Wund M hM c).capNoFb = 1 / 16 →
        ∃ b ∈ f c, (b = true ↔ 1 / 16 < (Wund M hM c).capFb) := by
  obtain ⟨M, hM, h⟩ := undecidable_gain hRote
  refine ⟨M, hM, fun ⟨f, hf, hc⟩ => h ⟨f, hf, fun c h1 h2 => ?_⟩⟩
  obtain ⟨b, hb, hiff⟩ := hc c h1 h2
  exact ⟨b, hb, by rw [h2]; exact hiff⟩

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
