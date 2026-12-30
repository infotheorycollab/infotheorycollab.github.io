import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Exog

/-!
# `W_exog` has no equivalent finite unifilar presentation

Under a constant input, after a test followed by `k` pluses the next output shows mark one with
probability `π_k`, and these numbers are distinct.  A finite unifilar presentation has finitely many
next-output laws, so some `π_k` is missed.  Betting against the missed value has square-root
fluctuations under the true law but linear drift under every component of the presentation.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

variable {J Mk S : Type} [Fintype J] [Nonempty J] [Fintype Mk] [Fintype S] [DecidableEq S]

/-- Indicator that the word since the last test is `w`. -/
def atWord [DecidableEq J] (w : List J) (ys : List (YA J Mk)) : ℝ :=
  if RData.wd ys = some w then 1 else 0

theorem atWord_eq_lift [DecidableEq J] (w : List J) (ys : List (YA J Mk)) :
    atWord w ys = RData.lift (fun v => if v = w then 1 else 0) ys := by
  unfold atWord RData.lift
  rcases RData.wd ys with _ | v <;> simp

/-- The word `w` is the current renewal word with probability at least `(2m)^{-|w|}/2`. -/
theorem word_prob [DecidableEq J] (R : RData J Mk S) (π : Policy XA (YA J Mk)) (s₀ : S) (w : List J)
    {t : ℕ} (ht : w.length < t) :
    1 / 2 * (1 / (2 * (Fintype.card J : ℝ))) ^ w.length ≤
      R.Ex π s₀ t (fun l => atWord w (l.map Prod.snd)) := by
  simp only [atWord_eq_lift]
  rw [R.Ex_lift]
  have h0 : ∀ v : List J, (0 : ℝ) ≤ if v = w then 1 else 0 := fun v => by split_ifs <;> norm_num
  have h1 := lev_ge_single w.length h0 w rfl
  rw [if_pos rfl, mul_one] at h1
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => 1 / 2 * lev k fun v : List J =>
    if v = w then (1 : ℝ) else 0) (fun k _ => ?_) (Finset.mem_range.2 ht))
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · have := cardJ_pos (J := J)
    unfold lev
    have := hsum_nonneg (n := k) fun l _ => h0 l
    positivity

section Bet

variable (r : ℕ → List (YA J Bool) → ℝ)

/-- Mark-one indicator of an output, centred at `p`. -/
def cen (p : ℝ) (y : YA J Bool) : ℝ :=
  (match y with | .inl _ => 0 | .inr (μ, _) => if μ then 1 else 0) - p

/-- Accumulated bet with predictable signs `σ` placed at the word `w`. -/
noncomputable def bet [DecidableEq J] (w : List J) (p : ℝ) (σ : List (YA J Bool) → ℝ) :
    List (YA J Bool) → ℝ
  | [] => 0
  | y :: ys => bet w p σ ys + atWord w ys * σ ys * cen p y

theorem cen_abs {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (y : YA J Bool) : |cen p y| ≤ 1 := by
  unfold cen
  rcases y with j | ⟨μ, d⟩
  · rw [abs_le]; constructor <;> dsimp only <;> linarith
  · rw [abs_le]; cases μ <;> constructor <;> simp <;> linarith

theorem next_cen (R : RData J Bool S) (π : Policy XA (YA J Bool)) (s₀ : S)
    (h : List (XA × YA J Bool)) (p : ℝ) (ψ : List (YA J Bool) → ℝ)
    (hψ : ∀ y ys, ψ (y :: ys) = cen p y) :
    R.next π s₀ h (fun l => ψ (l.map Prod.snd)) =
      1 / 2 * R.mkP (R.bel s₀ (h.map Prod.snd)) true - p := by
  rw [R.next_blind π s₀ h ψ (fun μ d ys => by rw [hψ, hψ]; rfl)]
  have hJ := (cardJ_pos (J := J)).ne'
  have hs := R.mk_sum (R.bel_prob s₀ (h.map Prod.snd)).2
  rw [Fintype.sum_bool] at hs
  simp only [hψ, cen, Fintype.sum_bool]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, if_true, Bool.false_eq_true, if_false]
  have : R.mkP (R.bel s₀ (h.map Prod.snd)) false = 1 - R.mkP (R.bel s₀ (h.map Prod.snd)) true := by
    linarith
  rw [this]; field_simp; ring

/-- Under the true channel the squared bet grows at most linearly. -/
theorem bet_second_moment [DecidableEq J] (R : RData J Bool S) (π : Policy XA (YA J Bool)) (s₀ : S)
    (w : List J) {p : ℝ} (hp : p = 1 / 2 * R.mkP (R.bw w) true) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (σ : List (YA J Bool) → ℝ) (hσ : ∀ ys, |σ ys| ≤ 1) (n : ℕ) :
    R.Ex π s₀ n (fun l => bet w p σ (l.map Prod.snd) ^ 2) ≤ n := by
  induction n with
  | zero => simp [R.Ex_zero, bet]
  | succ n ih =>
    rw [R.Ex_succ]
    refine (R.Ex_mono π s₀ (F' := fun h => bet w p σ (h.map Prod.snd) ^ 2 + 1) fun h _ => ?_).trans ?_
    · set ys := h.map Prod.snd with hys
      set b := bet w p σ ys
      let ψ : List (YA J Bool) → ℝ := fun l => match l with | [] => 0 | y :: _ => cen p y
      have hn := next_cen R π s₀ h p ψ (fun _ _ => rfl)
      calc R.next π s₀ h (fun l => bet w p σ (l.map Prod.snd) ^ 2)
          ≤ R.next π s₀ h (fun l => 2 * b * (atWord w ys * σ ys) * ψ (l.map Prod.snd) + (b ^ 2 + 1)) := by
            refine R.next_mono s₀ π h fun z => ?_
            change bet w p σ (z.2 :: ys) ^ 2 ≤ 2 * b * (atWord w ys * σ ys) * cen p z.2 + (b ^ 2 + 1)
            have hc := cen_abs (J := J) h0 h1 z.2
            have hs := hσ ys
            have ha : atWord w ys = 0 ∨ atWord w ys = 1 := by unfold atWord; split_ifs <;> simp
            have hprod : (atWord w ys * σ ys * cen p z.2) ^ 2 ≤ 1 := by
              rw [sq_le_one_iff_abs_le_one, abs_mul, abs_mul]
              have : |atWord w ys| ≤ 1 := by rcases ha with h | h <;> rw [h] <;> norm_num
              exact mul_le_one₀ (mul_le_one₀ this (abs_nonneg _) hs) (abs_nonneg _) hc
            change (b + atWord w ys * σ ys * cen p z.2) ^ 2 ≤ _
            nlinarith
        _ = b ^ 2 + 1 := by
            rw [R.next_add, R.next_const_mul, R.next_const, hn]
            by_cases hw : RData.wd ys = some w
            · rw [← hys, R.bel_of_wd s₀ hw, ← hp]; ring
            · simp [atWord, hw]
    · rw [R.Ex_add, R.Ex_const]; push_cast; linarith

end Bet

/-- The mark-one probabilities after `k` pluses. -/
noncomputable def pik (k : ℕ) : ℝ := 1 / 4 + ((1 / 4) ^ k - (1 / 8) ^ k) / 48

theorem AB_replicate (k : ℕ) :
    Aw (List.replicate k true) = (1 / 4) ^ k ∧ Bw (List.replicate k true) = (1 / 8) ^ k := by
  rw [Aw_eq, Bw_eq]; simp [List.count_replicate]

/-- The mark-one probability of `W_exog` after a word. -/
theorem ex_mk (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 2) (w : List Bool) :
    (exData t ht).mkP ((exData t ht).bw w) true = 1 / 2 + (t * Aw w - Bw w) / 24 := by
  rw [← (ex_gw t ht w).1]
  simp [RData.gw, RData.pw, exData]

theorem pik_strictAnti : StrictAnti fun k : ℕ => pik (k + 1) := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  unfold pik
  have h1 : (1 / 8 : ℝ) ^ k ≤ (1 / 4) ^ k := by gcongr; norm_num
  have h2 : (0 : ℝ) < (1 / 8) ^ k := by positivity
  have h3 : (0 : ℝ) < (1 / 4) ^ k := by positivity
  simp only [pow_succ]
  linarith

theorem Wex_no_unifilar : ¬ Wex.HasUnifilarPresentation := by
  rintro ⟨S', _, _, C', lam, mu, ⟨f, hf⟩, hl0, hl1, hm0, hm1, heq⟩
  set R := exData 1 one_mem with hR
  have hW : Wex = R.chan := rfl
  rw [hW] at heq
  let x₀ : XA := (false, 0)
  let F : List (YA Bool Bool) → XA := fun _ => x₀
  -- next-output law of the presentation
  let c : S' → YA Bool Bool → ℝ := fun s y => ∑ s', C'.W s x₀ y s'
  let ra : S' → ℝ := fun s => ∑ y : YA Bool Bool, c s y * cen 0 y
  -- a missed value
  obtain ⟨k, hk⟩ : ∃ k, ∀ s, pik (k + 1) ≠ ra s := by
    by_contra hcon
    push Not at hcon
    have h1 := Set.infinite_range_of_injective pik_strictAnti.injective
    refine h1 ((Set.finite_range ra).subset ?_)
    rintro _ ⟨k, rfl⟩
    obtain ⟨s, hs⟩ := hcon k
    exact ⟨s, hs.symm⟩
  set K := k + 1
  set w := List.replicate K true with hw
  set p := pik K with hp
  have hpw : p = 1 / 2 * R.mkP (R.bw w) true := by
    rw [hR, ex_mk, hw, (AB_replicate K).1, (AB_replicate K).2, hp, pik]; ring
  have hpr : 0 ≤ p ∧ p ≤ 1 := by
    have h1 : (1 / 8 : ℝ) ^ K ≤ (1 / 4) ^ K := by gcongr; norm_num
    have h2 : (1 / 4 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (0 : ℝ) < (1 / 8) ^ K := by positivity
    rw [hp, pik]; constructor <;> linarith
  have hne : Nonempty S' := by
    by_contra h
    have := not_nonempty_iff.1 h
    simp at hm1
  obtain ⟨s₁, hs₁⟩ := Finite.exists_min fun s => |ra s - p|
  set κ := |ra s₁ - p| with hκ
  have hκ0 : 0 < κ := abs_pos.2 (sub_ne_zero.2 (hk s₁).symm)
  have hc1 : ∀ s, ∑ y, c s y = 1 := fun s => C'.sum_one s x₀
  have hc0 : ∀ s y, 0 ≤ c s y := fun s y => Finset.sum_nonneg fun s' _ => C'.nonneg _ _ _ _
  -- state of the presentation
  let st : S' → List (YA Bool Bool) → S' := fun ℓ ys => ys.foldr (fun y s => f s x₀ y) ℓ
  let L : S' → List (YA Bool Bool) → ℝ := fun ℓ ys => C'.lik ℓ (run F ys)
  have hfwd : ∀ ℓ ys s, C'.fwd ℓ (run F ys) s = if s = st ℓ ys then L ℓ ys else 0 := by
    intro ℓ ys
    have key : ∀ ys, ∃ a, ∀ s, C'.fwd ℓ (run F ys) s = if s = st ℓ ys then a else 0 := by
      intro ys
      induction ys with
      | nil => exact ⟨1, fun s => rfl⟩
      | cons y ys ih =>
        obtain ⟨a, ha⟩ := ih
        refine ⟨a * C'.W (st ℓ ys) x₀ y (f (st ℓ ys) x₀ y), fun s => ?_⟩
        change ∑ u, C'.fwd ℓ (run F ys) u * C'.W u x₀ y s = _
        simp only [ha, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
        change _ = if s = f (st ℓ ys) x₀ y then _ else 0
        split_ifs with h
        · rw [h]
        · by_cases h0 : C'.W (st ℓ ys) x₀ y s = 0
          · rw [h0, mul_zero]
          · exact absurd (hf _ _ _ _ h0) h
    obtain ⟨a, ha⟩ := key ys
    have : L ℓ ys = a := by
      change ∑ s, C'.fwd ℓ (run F ys) s = a
      simp [ha]
    rw [this]; exact ha
  have hLs : ∀ ℓ y ys, L ℓ (y :: ys) = L ℓ ys * c (st ℓ ys) y := by
    intro ℓ y ys
    change ∑ s', ∑ u, C'.fwd ℓ (run F ys) u * C'.W u x₀ y s' = _
    simp only [hfwd, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true, ← Finset.mul_sum]
    rfl
  have hL0 : ∀ ℓ ys, 0 ≤ L ℓ ys := by
    intro ℓ ys
    induction ys with
    | nil => change 0 ≤ ∑ s, (if s = ℓ then (1 : ℝ) else 0); simp
    | cons y ys ih => rw [hLs]; exact mul_nonneg ih (hc0 _ _)
  -- predictable signs
  let σ : S' → List (YA Bool Bool) → ℝ := fun ℓ ys => if p ≤ ra (st ℓ ys) then 1 else -1
  have hσ : ∀ ℓ ys, |σ ℓ ys| ≤ 1 := fun ℓ ys => by
    change |if p ≤ ra (st ℓ ys) then (1 : ℝ) else -1| ≤ 1
    split_ifs <;> norm_num
  -- linear drift under each component
  have hdrift : ∀ ℓ n, κ * ∑ t ∈ range n, hsum t (fun ys => L ℓ ys * atWord w ys) ≤
      hsum n (fun ys => L ℓ ys * bet w p (σ ℓ) ys) := by
    intro ℓ n
    induction n with
    | zero => simp [bet]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, hsum_succ]
      have : hsum n (fun ys => L ℓ ys * bet w p (σ ℓ) ys) + κ * hsum n (fun ys => L ℓ ys * atWord w ys) ≤
          hsum n (fun ys => ∑ y, L ℓ (y :: ys) * bet w p (σ ℓ) (y :: ys)) := by
        rw [← hsum_const_mul, ← hsum_add]
        refine hsum_mono fun ys _ => ?_
        have e : ∑ y, L ℓ (y :: ys) * bet w p (σ ℓ) (y :: ys) =
            L ℓ ys * (bet w p (σ ℓ) ys + atWord w ys * (σ ℓ ys * (ra (st ℓ ys) - p))) := by
          have e1 : ∀ y, L ℓ (y :: ys) * bet w p (σ ℓ) (y :: ys) =
              L ℓ ys * (bet w p (σ ℓ) ys - atWord w ys * σ ℓ ys * p) * c (st ℓ ys) y +
              L ℓ ys * (atWord w ys * σ ℓ ys) * (c (st ℓ ys) y * cen 0 y) := by
            intro y
            rw [hLs]
            simp only [bet]
            have : cen p y = cen 0 y - p := by unfold cen; ring
            rw [this]; ring
          rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hc1]
          change _ + _ * ra (st ℓ ys) = _
          ring
        rw [e]
        have e2 : σ ℓ ys * (ra (st ℓ ys) - p) = |ra (st ℓ ys) - p| := by
          change (if p ≤ ra (st ℓ ys) then (1 : ℝ) else -1) * _ = _
          split_ifs with h
          · rw [abs_of_nonneg (by linarith)]; ring
          · rw [abs_of_neg (by linarith [not_le.1 h])]; ring
        rw [e2]
        have h3 := hs₁ (st ℓ ys)
        have h4 : 0 ≤ atWord w ys := by unfold atWord; split_ifs <;> norm_num
        have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hL0 ℓ ys) h4)
        nlinarith
      linarith
  -- the mixture law
  let P : List (YA Bool Bool) → ℝ := fun ys => ∑ s, lam s * R.chan.lik s (run F ys)
  have hPmix : ∀ ys, P ys = ∑ ℓ, mu ℓ * L ℓ ys := fun ys => heq (run F ys)
  have hP2 : ∀ ℓ n, hsum n (fun ys => P ys * bet w p (σ ℓ) ys ^ 2) ≤ n := by
    intro ℓ n
    have e : hsum n (fun ys => P ys * bet w p (σ ℓ) ys ^ 2) =
        ∑ s, lam s * R.Ex (RData.det F) s n (fun l => bet w p (σ ℓ) (l.map Prod.snd) ^ 2) := by
      simp only [R.Ex_det, run_snd, ← hsum_const_mul]
      rw [← hsum_sum]
      refine hsum_congr fun ys _ => ?_
      change (∑ s, _) * _ = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    calc _ ≤ ∑ s, lam s * (n : ℝ) := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (bet_second_moment R _ s w hpw hpr.1 hpr.2 (σ ℓ) (hσ ℓ) n) (hl0 s)
      _ = n := by rw [← Finset.sum_mul, hl1, one_mul]
  have hP1 : ∀ n, hsum n P = 1 := by
    intro n
    have e : hsum n P = ∑ s, lam s * R.Ex (RData.det F) s n (fun _ => 1) := by
      simp only [R.Ex_det, mul_one, ← hsum_const_mul]
      rw [← hsum_sum]
    rw [e]; simp [R.Ex_one, hl1]
  have hPw : ∀ t, K < t → 1 / 2 * (1 / 4 : ℝ) ^ K ≤ hsum t (fun ys => P ys * atWord w ys) := by
    intro t ht
    have e : hsum t (fun ys => P ys * atWord w ys) =
        ∑ s, lam s * R.Ex (RData.det F) s t (fun l => atWord w (l.map Prod.snd)) := by
      simp only [R.Ex_det, run_snd, ← hsum_const_mul]
      rw [← hsum_sum]
      refine hsum_congr fun ys _ => ?_
      change (∑ s, _) * _ = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    have e1 : 1 / 2 * (1 / 4 : ℝ) ^ K = ∑ s, lam s * (1 / 2 * (1 / 4 : ℝ) ^ K) := by
      rw [← Finset.sum_mul, hl1, one_mul]
    rw [e, e1]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hl0 s)
    have := word_prob R (RData.det F) s w (t := t) (by simpa [hw] using ht)
    rw [hw, List.length_replicate, Fintype.card_bool] at this
    norm_num at this ⊢
    exact this
  -- comparison
  have hcmp : ∀ (a : ℝ), 0 < a → ∀ ℓ n,
      mu ℓ * hsum n (fun ys => L ℓ ys * bet w p (σ ℓ) ys) ≤ (n / a + a) / 2 := by
    intro a ha ℓ n
    calc mu ℓ * hsum n (fun ys => L ℓ ys * bet w p (σ ℓ) ys)
        ≤ hsum n (fun ys => P ys * ((1 / (2 * a)) * bet w p (σ ℓ) ys ^ 2 + a / 2)) := by
          rw [← hsum_const_mul]
          refine hsum_mono fun ys _ => ?_
          have h1 : mu ℓ * L ℓ ys ≤ P ys := by
            rw [hPmix]
            exact Finset.single_le_sum (f := fun ℓ => mu ℓ * L ℓ ys)
              (fun ℓ _ => mul_nonneg (hm0 ℓ) (hL0 ℓ ys)) (mem_univ ℓ)
          have h2 : bet w p (σ ℓ) ys ≤ (1 / (2 * a)) * bet w p (σ ℓ) ys ^ 2 + a / 2 := by
            have : 0 ≤ (1 / (2 * a)) * (bet w p (σ ℓ) ys - a) ^ 2 := by positivity
            have e : (1 / (2 * a)) * (bet w p (σ ℓ) ys - a) ^ 2 =
                (1 / (2 * a)) * bet w p (σ ℓ) ys ^ 2 + a / 2 - bet w p (σ ℓ) ys := by
              field_simp; ring
            linarith
          have h3 : 0 ≤ (1 / (2 * a)) * bet w p (σ ℓ) ys ^ 2 + a / 2 := by positivity
          have h4 := mul_nonneg (hm0 ℓ) (hL0 ℓ ys)
          calc mu ℓ * (L ℓ ys * bet w p (σ ℓ) ys) = mu ℓ * L ℓ ys * bet w p (σ ℓ) ys := by ring
            _ ≤ mu ℓ * L ℓ ys * ((1 / (2 * a)) * bet w p (σ ℓ) ys ^ 2 + a / 2) :=
                mul_le_mul_of_nonneg_left h2 h4
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 h3
      _ = 1 / (2 * a) * hsum n (fun ys => P ys * bet w p (σ ℓ) ys ^ 2) + a / 2 * hsum n P := by
          rw [← hsum_const_mul, ← hsum_const_mul, ← hsum_add]
          exact hsum_congr fun ys _ => by ring
      _ ≤ 1 / (2 * a) * n + a / 2 * 1 := by
          rw [hP1]
          have := mul_le_mul_of_nonneg_left (hP2 ℓ n) (by positivity : 0 ≤ 1 / (2 * a))
          linarith
      _ = _ := by field_simp
  -- sum over components
  set D : ℝ := 1 / 2 * (1 / 4 : ℝ) ^ K with hD
  have hD0 : 0 < D := by positivity
  have htotal : ∀ (a : ℝ), 0 < a → ∀ n : ℕ, κ * (((n : ℝ) - (K + 1)) * D) ≤
      Fintype.card S' * ((n / a + a) / 2) := by
    intro a ha n
    have h1 : ((n : ℝ) - (K + 1)) * D ≤ ∑ t ∈ range n, hsum t (fun ys => P ys * atWord w ys) := by
      induction n with
      | zero => simp; nlinarith
      | succ n ih =>
        rw [Finset.sum_range_succ]
        by_cases hn : K < n
        · have := hPw n hn; push_cast; linarith
        · have h0 : ∀ t, 0 ≤ hsum t (fun ys => P ys * atWord w ys) := fun t =>
            hsum_nonneg fun ys _ => mul_nonneg (by
              rw [hPmix]; exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (hm0 ℓ) (hL0 ℓ ys))
              (by unfold atWord; split_ifs <;> norm_num)
          have h2 : ((n + 1 : ℕ) : ℝ) - (K + 1) ≤ 0 := by
            have : (n : ℝ) ≤ K := by exact_mod_cast not_lt.1 hn
            push_cast; linarith
          have h3 : 0 ≤ ∑ t ∈ range n, hsum t (fun ys => P ys * atWord w ys) :=
            Finset.sum_nonneg fun t _ => h0 t
          have := h0 n
          nlinarith
    have h2 : ∑ t ∈ range n, hsum t (fun ys => P ys * atWord w ys) =
        ∑ ℓ, mu ℓ * ∑ t ∈ range n, hsum t (fun ys => L ℓ ys * atWord w ys) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [← hsum_const_mul]
      rw [← hsum_sum]
      refine hsum_congr fun ys _ => ?_
      rw [hPmix, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    calc κ * (((n : ℝ) - (K + 1)) * D) ≤ κ * ∑ t ∈ range n, hsum t (fun ys => P ys * atWord w ys) :=
          mul_le_mul_of_nonneg_left h1 hκ0.le
      _ = ∑ ℓ, mu ℓ * (κ * ∑ t ∈ range n, hsum t (fun ys => L ℓ ys * atWord w ys)) := by
          rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ => by ring
      _ ≤ ∑ _ℓ : S', (n / a + a) / 2 := Finset.sum_le_sum fun ℓ _ =>
          (mul_le_mul_of_nonneg_left (hdrift ℓ n) (hm0 ℓ)).trans (hcmp a ha ℓ n)
      _ = _ := by simp
  -- contradiction for large `n`
  have hcard : (0 : ℝ) < Fintype.card S' := by exact_mod_cast Fintype.card_pos
  set a : ℝ := Fintype.card S' / (κ * D) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((κ * ((K + 1) * D) + Fintype.card S' * (a / 2)) / (κ * D / 2))
  rw [div_lt_iff₀ (by positivity)] at hn
  have h := htotal a ha0 n
  have e : (Fintype.card S' : ℝ) * ((n / a + a) / 2) = n * (κ * D) / 2 + Fintype.card S' * (a / 2) := by
    rw [ha]; field_simp
  rw [e] at h
  linarith

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
