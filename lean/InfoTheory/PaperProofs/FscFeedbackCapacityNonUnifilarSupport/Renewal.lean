import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Word

/-!
# Exogenous renewal prediction-test channels

With probability `1/2` the channel emits a uniform letter and moves the hidden state; with probability
`1/2` it runs a test: a public mark is drawn from the hidden state, a `ZMod 4` data symbol is sent, less
noisily when the prediction bit of the input wins against the mark, and the state is reset.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-- Data of a renewal prediction-test channel. -/
structure RData (J Mk S : Type) [Fintype J] [Fintype Mk] [Fintype S] where
  T : J → S → S → ℝ
  ρ : S → ℝ
  κ : S → Mk → ℝ
  win : Bool → Mk → Bool
  T_nonneg : ∀ j s s', 0 ≤ T j s s'
  T_sum : ∀ j s, ∑ s', T j s s' = 1
  ρ_nonneg : ∀ s, 0 ≤ ρ s
  ρ_sum : ∑ s, ρ s = 1
  κ_nonneg : ∀ s μ, 0 ≤ κ s μ
  κ_sum : ∀ s, ∑ μ, κ s μ = 1

/-- The noise law `(1/2, 1/4, 1/8, 1/8)` on `ZMod 4`. -/
noncomputable def N4 : ZMod 4 → ℝ := fun d => if d = 0 then 1 / 2 else if d = 1 then 1 / 4 else 1 / 8

theorem N4_pos (d : ZMod 4) : 0 < N4 d := by unfold N4; split_ifs <;> norm_num

theorem sum_zmod4 (F : ZMod 4 → ℝ) : ∑ d, F d = F 0 + F 1 + F 2 + F 3 := by
  have : (univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem N4_vals : N4 0 = 1 / 2 ∧ N4 1 = 1 / 4 ∧ N4 2 = 1 / 8 ∧ N4 3 = 1 / 8 := by
  have h1 : (1 : ZMod 4) ≠ 0 := by decide
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have h3 : (3 : ZMod 4) ≠ 0 := by decide
  have h4 : (2 : ZMod 4) ≠ 1 := by decide
  have h5 : (3 : ZMod 4) ≠ 1 := by decide
  simp [N4, h1, h2, h3, h4, h5]

theorem sum_shift (F : ZMod 4 → ℝ) (b : ZMod 4) : ∑ d, F (d - b) = ∑ d, F d :=
  (Equiv.subRight b).sum_comp F

/-- Input alphabet: a prediction bit and a data symbol. -/
abbrev XA := Bool × ZMod 4
/-- Output alphabet: a letter, or a public mark with a data symbol. -/
abbrev YA (J Mk : Type) := J ⊕ (Mk × ZMod 4)

variable {J Mk S : Type} [Fintype J] [Nonempty J] [Fintype Mk] [Fintype S] [DecidableEq S]

namespace RData

variable (R : RData J Mk S)

/-- The channel kernel. -/
noncomputable def kern (s : S) (x : XA) (y : YA J Mk) (s' : S) : ℝ :=
  match y with
  | .inl j => 1 / 2 * (1 / (Fintype.card J : ℝ)) * R.T j s s'
  | .inr (μ, d) => 1 / 2 * R.κ s μ * (if R.win x.1 μ then N4 (d - x.2) else 1 / 4) * R.ρ s'

theorem noise_sum (a : Bool) (b : ZMod 4) (μ : Mk) :
    ∑ d : ZMod 4, (if R.win a μ then N4 (d - b) else 1 / 4) = 1 := by
  by_cases h : R.win a μ
  · simp only [h, if_true]
    rw [sum_shift, sum_zmod4]; obtain ⟨h0, h1, h2, h3⟩ := N4_vals
    rw [h0, h1, h2, h3]; norm_num
  · simp only [h]; rw [sum_zmod4]; norm_num

/-- The renewal channel. -/
noncomputable def chan : FSC XA (YA J Mk) S where
  W := R.kern
  nonneg := by
    intro s x y s'
    unfold kern
    rcases y with j | ⟨μ, d⟩
    · have := R.T_nonneg j s s'; positivity
    · have h1 := R.κ_nonneg s μ
      have h2 := R.ρ_nonneg s'
      have h3 : (0 : ℝ) ≤ if R.win x.1 μ then N4 (d - x.2) else 1 / 4 := by
        split_ifs; exacts [(N4_pos _).le, by norm_num]
      positivity
  sum_one := by
    intro s x
    have hJ := (cardJ_pos (J := J)).ne'
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [kern, ← Finset.mul_sum, R.T_sum, R.ρ_sum, R.noise_sum, R.κ_sum, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp <;> norm_num

/-- Likelihood gain of the data symbol. -/
noncomputable def G (x : XA) (y : YA J Mk) : ℝ :=
  match y with
  | .inl _ => 1
  | .inr (μ, d) => if R.win x.1 μ then 4 * N4 (d - x.2) else 1

theorem G_pos (x : XA) (y : YA J Mk) : 0 < R.G x y := by
  unfold G; rcases y with j | ⟨μ, d⟩
  · norm_num
  · dsimp only; split_ifs; exacts [by have := N4_pos (d - x.2); positivity, by norm_num]

theorem G_le_two (x : XA) (y : YA J Mk) : R.G x y ≤ 2 ∧ 1 / 2 ≤ R.G x y := by
  unfold G; rcases y with j | ⟨μ, d⟩
  · norm_num
  · dsimp only; unfold N4; split_ifs <;> norm_num

/-- State law after a word of letters (most recent first), from the reset law. -/
noncomputable def bw : List J → S → ℝ
  | [] => R.ρ
  | j :: w => fun s' => ∑ s, bw w s * R.T j s s'

/-- State law given the outputs, from the initial state `s₀`. -/
noncomputable def bel (s₀ : S) : List (YA J Mk) → S → ℝ
  | [] => fun s => if s = s₀ then 1 else 0
  | .inl j :: h => fun s' => ∑ s, bel s₀ h s * R.T j s s'
  | .inr _ :: _ => R.ρ

/-- Next-mark probability under a state law. -/
noncomputable def mkP (β : S → ℝ) (μ : Mk) : ℝ := ∑ s, β s * R.κ s μ

/-- Next-output probability with a uniform data symbol. -/
noncomputable def q0 (β : S → ℝ) (y : YA J Mk) : ℝ :=
  match y with
  | .inl _ => 1 / (2 * (Fintype.card J : ℝ))
  | .inr (μ, _) => 1 / 2 * R.mkP β μ * (1 / 4)

/-- Win probability of the prediction `a` under a state law. -/
noncomputable def pw (β : S → ℝ) (a : Bool) : ℝ := ∑ μ, if R.win a μ then R.mkP β μ else 0

/-- Exogenous part of the likelihood. -/
noncomputable def lik0 (s₀ : S) : List (YA J Mk) → ℝ
  | [] => 1
  | y :: h => lik0 s₀ h * R.q0 (R.bel s₀ h) y

/-- Accumulated data gain. -/
noncomputable def Gp : List (XA × YA J Mk) → ℝ
  | [] => 1
  | z :: h => Gp h * R.G z.1 z.2

theorem bel_prob (s₀ : S) (h : List (YA J Mk)) :
    (∀ s, 0 ≤ R.bel s₀ h s) ∧ ∑ s, R.bel s₀ h s = 1 := by
  induction h with
  | nil => exact ⟨fun s => by simp only [bel]; split_ifs <;> norm_num, by simp [bel]⟩
  | cons y h ih =>
    rcases y with j | z
    · refine ⟨fun s => Finset.sum_nonneg fun t _ => mul_nonneg (ih.1 t) (R.T_nonneg _ _ _), ?_⟩
      simp only [bel]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, R.T_sum, mul_one, ih.2]
    · exact ⟨R.ρ_nonneg, R.ρ_sum⟩

theorem bw_prob (w : List J) : (∀ s, 0 ≤ R.bw w s) ∧ ∑ s, R.bw w s = 1 := by
  induction w with
  | nil => exact ⟨R.ρ_nonneg, R.ρ_sum⟩
  | cons j w ih =>
    refine ⟨fun s => Finset.sum_nonneg fun t _ => mul_nonneg (ih.1 t) (R.T_nonneg _ _ _), ?_⟩
    simp only [bw]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, R.T_sum, mul_one, ih.2]

theorem mk_nonneg {β : S → ℝ} (hβ : ∀ s, 0 ≤ β s) (μ : Mk) : 0 ≤ R.mkP β μ :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hβ s) (R.κ_nonneg _ _)

theorem mk_sum {β : S → ℝ} (hβ : ∑ s, β s = 1) : ∑ μ, R.mkP β μ = 1 := by
  unfold mkP
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, R.κ_sum, mul_one, hβ]

theorem q0_nonneg {β : S → ℝ} (hβ : ∀ s, 0 ≤ β s) (y : YA J Mk) : 0 ≤ R.q0 β y := by
  have := cardJ_pos (J := J)
  unfold q0; rcases y with j | ⟨μ, d⟩
  · positivity
  · have := R.mk_nonneg hβ μ; positivity

theorem pw_bounds {β : S → ℝ} (hβ : ∀ s, 0 ≤ β s) (hs : ∑ s, β s = 1) (a : Bool) :
    0 ≤ R.pw β a ∧ R.pw β a ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun μ _ => by split_ifs; exacts [R.mk_nonneg hβ μ, le_rfl], ?_⟩
  rw [← R.mk_sum hs]
  exact Finset.sum_le_sum fun μ _ => by split_ifs; exacts [le_rfl, R.mk_nonneg hβ μ]

/-- The forward vector factors into data gain, exogenous likelihood and state law. -/
theorem fwd_eq (s₀ : S) (h : List (XA × YA J Mk)) (s : S) :
    R.chan.fwd s₀ h s = R.lik0 s₀ (h.map Prod.snd) * R.Gp h * R.bel s₀ (h.map Prod.snd) s := by
  induction h generalizing s with
  | nil => simp [FSC.fwd, lik0, Gp, bel]
  | cons z h ih =>
    obtain ⟨x, y⟩ := z
    simp only [FSC.fwd, List.map_cons, lik0, Gp, ih]
    rcases y with j | ⟨μ, d⟩
    · simp only [chan, kern, bel, q0, G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    · simp only [chan, kern, bel, q0, G, mkP]
      have e : (if R.win x.1 μ then 4 * N4 (d - x.2) else 1)
          = 4 * (if R.win x.1 μ then N4 (d - x.2) else 1 / 4) := by split_ifs <;> ring
      rw [e]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring

theorem lik_eq (s₀ : S) (h : List (XA × YA J Mk)) :
    R.chan.lik s₀ h = R.lik0 s₀ (h.map Prod.snd) * R.Gp h := by
  unfold FSC.lik
  simp only [fwd_eq, ← Finset.mul_sum, (R.bel_prob s₀ _).2, mul_one]

theorem lik0_nonneg (s₀ : S) (h : List (YA J Mk)) : 0 ≤ R.lik0 s₀ h := by
  induction h with
  | nil => exact zero_le_one
  | cons y h ih => exact mul_nonneg ih (R.q0_nonneg (R.bel_prob s₀ h).1 y)

theorem Gp_pos (h : List (XA × YA J Mk)) : 0 < R.Gp h := by
  induction h with
  | nil => exact zero_lt_one
  | cons z h ih => exact mul_pos ih (R.G_pos _ _)

/-- Letters since the last test (most recent first); `none` before the first test. -/
def wd : List (YA J Mk) → Option (List J)
  | [] => none
  | .inl j :: h => (wd h).map (j :: ·)
  | .inr _ :: _ => some []

theorem bel_of_wd (s₀ : S) {h : List (YA J Mk)} {w : List J} (hw : wd h = some w) :
    R.bel s₀ h = R.bw w := by
  induction h generalizing w with
  | nil => simp [wd] at hw
  | cons y h ih =>
    rcases y with j | z
    · simp only [wd, Option.map_eq_some_iff] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      simp only [bel, bw, ih hv]
    · simp only [wd, Option.some.injEq] at hw; subst hw; rfl

end RData

/-! ### Expectations under a causal input distribution -/

variable (R : RData J Mk S)

/-- Expectation of a function of the input/output history of length `n`. -/
noncomputable def RData.Ex (π : Policy XA (YA J Mk)) (s₀ : S) (n : ℕ)
    (F : List (XA × YA J Mk) → ℝ) : ℝ := hsum n fun h => R.chan.joint π s₀ h * F h

namespace RData

variable (π : Policy XA (YA J Mk)) (s₀ : S)

/-- Conditional expectation over the next use. -/
noncomputable def next (h : List (XA × YA J Mk)) (F : List (XA × YA J Mk) → ℝ) : ℝ :=
  ∑ x, π.p h x * ∑ y, R.q0 (R.bel s₀ (h.map Prod.snd)) y * R.G x y * F ((x, y) :: h)

theorem weight_nonneg (h : List (XA × YA J Mk)) : 0 ≤ π.weight h := by
  induction h with
  | nil => exact zero_le_one
  | cons z h ih => exact mul_nonneg ih (π.nonneg _ _)

theorem joint_nonneg (h : List (XA × YA J Mk)) : 0 ≤ R.chan.joint π s₀ h := by
  unfold FSC.joint
  rw [lik_eq]
  exact mul_nonneg (weight_nonneg π h) (mul_nonneg (R.lik0_nonneg _ _) (R.Gp_pos _).le)

theorem Ex_zero (F) : R.Ex π s₀ 0 F = F [] := by
  simp [Ex, FSC.joint, Policy.weight, lik_eq, lik0, Gp]

theorem Ex_succ (n : ℕ) (F) : R.Ex π s₀ (n + 1) F = R.Ex π s₀ n (fun h => R.next π s₀ h F) := by
  unfold Ex
  rw [hsum_succ]
  refine hsum_congr fun h _ => ?_
  rw [Fintype.sum_prod_type]
  unfold next
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [FSC.joint, lik_eq, Policy.weight, List.map_cons, lik0, Gp]
  ring

theorem Ex_mono {n : ℕ} {F F' : List (XA × YA J Mk) → ℝ} (h : ∀ l, l.length = n → F l ≤ F' l) :
    R.Ex π s₀ n F ≤ R.Ex π s₀ n F' :=
  hsum_mono fun l hl => mul_le_mul_of_nonneg_left (h l hl) (R.joint_nonneg π s₀ l)

theorem Ex_congr {n : ℕ} {F F' : List (XA × YA J Mk) → ℝ} (h : ∀ l, l.length = n → F l = F' l) :
    R.Ex π s₀ n F = R.Ex π s₀ n F' := hsum_congr fun l hl => by rw [h l hl]

theorem Ex_add (n : ℕ) (F F') :
    R.Ex π s₀ n (fun h => F h + F' h) = R.Ex π s₀ n F + R.Ex π s₀ n F' := by
  unfold Ex; rw [← hsum_add]; exact hsum_congr fun l _ => by ring

theorem Ex_const_mul (n : ℕ) (c : ℝ) (F) :
    R.Ex π s₀ n (fun h => c * F h) = c * R.Ex π s₀ n F := by
  unfold Ex; rw [← hsum_const_mul]; exact hsum_congr fun l _ => by ring

/-- A function of the outputs that ignores the data symbols has a policy-independent drift. -/
theorem next_blind (h : List (XA × YA J Mk)) (Φ : List (YA J Mk) → ℝ)
    (hΦ : ∀ μ d ys, Φ (.inr (μ, d) :: ys) = Φ (.inr (μ, 0) :: ys)) :
    R.next π s₀ h (fun l => Φ (l.map Prod.snd)) =
      1 / (2 * (Fintype.card J : ℝ)) * ∑ j, Φ (.inl j :: h.map Prod.snd) +
      1 / 2 * ∑ μ, R.mkP (R.bel s₀ (h.map Prod.snd)) μ * Φ (.inr (μ, 0) :: h.map Prod.snd) := by
  set β := R.bel s₀ (h.map Prod.snd) with hβ
  have key : ∀ x : XA, ∑ y, R.q0 β y * R.G x y * Φ (y :: h.map Prod.snd) =
      1 / (2 * (Fintype.card J : ℝ)) * ∑ j, Φ (.inl j :: h.map Prod.snd) +
      1 / 2 * ∑ μ, R.mkP β μ * Φ (.inr (μ, 0) :: h.map Prod.snd) := by
    intro x
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · simp only [q0, G, mul_one, Finset.mul_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hs := R.noise_sum x.1 x.2 μ
      have : ∀ d : ZMod 4, R.q0 β (.inr (μ, d) : YA J Mk) * R.G x (.inr (μ, d)) *
          Φ (.inr (μ, d) :: h.map Prod.snd) =
          1 / 2 * (R.mkP β μ * Φ (.inr (μ, 0) :: h.map Prod.snd)) *
            (if R.win x.1 μ then N4 (d - x.2) else 1 / 4) := by
        intro d
        rw [hΦ μ d]
        simp only [q0, G]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun d _ => this d, ← Finset.mul_sum, hs, mul_one]
  unfold next
  simp only [List.map_cons, ← hβ, key]
  rw [← Finset.sum_mul, π.sum_one, one_mul]

/-- Lift of a function of the renewal word, zero before the first test. -/
def lift (g : List J → ℝ) (ys : List (YA J Mk)) : ℝ := (wd ys).elim 0 g

theorem next_lift (h : List (XA × YA J Mk)) (g : List J → ℝ) :
    R.next π s₀ h (fun l => lift g (l.map Prod.snd)) =
      lift (avgStep g) (h.map Prod.snd) + 1 / 2 * g [] := by
  rw [R.next_blind π s₀ h (lift g) (fun μ d ys => rfl)]
  congr 1
  · unfold lift avgStep
    simp only [wd]
    rcases wd (h.map Prod.snd) with _ | w <;> simp
  · simp only [lift, wd, Option.elim_some]
    rw [← Finset.sum_mul, R.mk_sum (R.bel_prob s₀ _).2, one_mul]

/-- Law of the renewal word at time `t`. -/
theorem Ex_lift (t : ℕ) (g : List J → ℝ) :
    R.Ex π s₀ t (fun l => lift g (l.map Prod.snd)) = ∑ k ∈ range t, 1 / 2 * lev k g := by
  induction t generalizing g with
  | zero => simp [Ex_zero, lift, wd]
  | succ t ih =>
    rw [Ex_succ, R.Ex_congr π s₀ (fun h _ => R.next_lift π s₀ h g), Ex_add, ih,
      Finset.sum_range_succ', lev_zero]
    simp only [lev_succ]
    congr 1
    have := R.Ex_const_mul π s₀ t (1 / 2 * g []) (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    suffices h : R.Ex π s₀ t (fun _ => 1) = 1 by rw [h, mul_one]
    clear this ih
    induction t with
    | zero => simp [Ex_zero]
    | succ t ih =>
      rw [Ex_succ]
      refine (R.Ex_congr π s₀ fun h _ => ?_).trans ih
      have := R.next_blind π s₀ h (fun _ => 1) (fun _ _ _ => rfl)
      rw [this]
      have hJ := (cardJ_pos (J := J)).ne'
      simp only [mul_one, R.mk_sum (R.bel_prob s₀ _).2]
      simp; field_simp; norm_num

theorem Ex_one (t : ℕ) : R.Ex π s₀ t (fun _ => 1) = 1 := by
  induction t with
  | zero => simp [Ex_zero]
  | succ t ih =>
    rw [Ex_succ]
    refine (R.Ex_congr π s₀ fun h _ => ?_).trans ih
    rw [R.next_blind π s₀ h (fun _ => 1) (fun _ _ _ => rfl)]
    have hJ := (cardJ_pos (J := J)).ne'
    simp only [mul_one, R.mk_sum (R.bel_prob s₀ _).2]
    simp; field_simp; norm_num

theorem Ex_const (t : ℕ) (c : ℝ) : R.Ex π s₀ t (fun _ => c) = c := by
  have := R.Ex_const_mul π s₀ t c (fun _ => 1)
  simpa [Ex_one] using this

/-- Probability that no test has occurred by time `t`. -/
theorem Ex_none (t : ℕ) :
    R.Ex π s₀ t (fun l => if wd (l.map Prod.snd) = none then 1 else 0) = (1 / 2) ^ t := by
  have h1 : R.Ex π s₀ t (fun l => lift (fun _ => 1) (l.map Prod.snd)) = 1 - (1 / 2) ^ t := by
    rw [Ex_lift]
    have : ∀ k, lev k (fun _ : List J => (1 : ℝ)) = (1 / 2) ^ k := by
      intro k
      have := cardJ_pos (J := J)
      simp [lev, hsum, Finset.card_univ]
    simp only [this, ← Finset.mul_sum]
    rw [geom_sum_eq (by norm_num)]; ring
  have h2 := R.Ex_add π s₀ t (fun l => if wd (l.map Prod.snd) = none then 1 else 0)
    (fun l => lift (fun _ => 1) (l.map Prod.snd))
  rw [R.Ex_congr π s₀ (F' := fun _ => 1) (fun l _ => by
    unfold lift; rcases wd (l.map Prod.snd) with _ | w <;> simp), Ex_one, h1] at h2
  linarith

end RData

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
