import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Renewal

/-!
# Converse for renewal prediction-test channels
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

theorem inv_log_two_le : 1 / Real.log 2 ≤ 2 := by
  have h := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]; linarith

/-- `log₂ r ≤ (r - 1)/ln 2`. -/
theorem logb_le_sub {r : ℝ} (hr : 0 < r) : Real.logb 2 r ≤ 1 / Real.log 2 * (r - 1) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) (inv_nonneg.2 h2.le)

variable {J Mk S : Type} [Fintype J] [Nonempty J] [Fintype Mk] [Fintype S] [DecidableEq S]

namespace RData

variable (R : RData J Mk S) (π : Policy XA (YA J Mk)) (s₀ : S)

theorem q0_sum {β : S → ℝ} (hs : ∑ s, β s = 1) : ∑ y : YA J Mk, R.q0 β y = 1 := by
  have hJ := (cardJ_pos (J := J)).ne'
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [q0, sum_zmod4]
  have : ∀ μ, 1 / 2 * R.mkP β μ * (1 / 4) + 1 / 2 * R.mkP β μ * (1 / 4) + 1 / 2 * R.mkP β μ * (1 / 4)
      + 1 / 2 * R.mkP β μ * (1 / 4) = 1 / 2 * R.mkP β μ := fun μ => by ring
  simp only [this, ← Finset.mul_sum, R.mk_sum hs]
  simp; field_simp; norm_num

/-- Sum over the next output of a function of the data gain. -/
theorem sum_q0_G (β : S → ℝ) (x : XA) (φ : ℝ → ℝ) :
    ∑ y : YA J Mk, R.q0 β y * φ (R.G x y) = 1 / 2 * φ 1 +
      1 / 2 * ∑ μ, R.mkP β μ * (if R.win x.1 μ then (φ 2 + φ 1 + φ (1 / 2) + φ (1 / 2)) / 4 else φ 1) := by
  have hJ := (cardJ_pos (J := J)).ne'
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · simp [q0, G]; field_simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [q0, G]
    by_cases h : R.win x.1 μ
    · simp only [h, if_true]
      rw [sum_shift (fun d => 1 / 2 * R.mkP β μ * (1 / 4) * φ (4 * N4 d)) x.2, sum_zmod4]
      obtain ⟨h0, h1, h2, h3⟩ := N4_vals
      rw [h0, h1, h2, h3]; norm_num; ring
    · simp only [h]
      rw [sum_zmod4]; simp; ring

theorem q0G_sum {β : S → ℝ} (hs : ∑ s, β s = 1) (x : XA) :
    ∑ y : YA J Mk, R.q0 β y * R.G x y = 1 := by
  rw [R.sum_q0_G β x (fun t => t)]
  have : ∀ μ, R.mkP β μ * (if R.win x.1 μ then ((2 : ℝ) + 1 + 1 / 2 + 1 / 2) / 4 else 1) = R.mkP β μ := by
    intro μ; split_ifs <;> norm_num
  simp only [this, R.mk_sum hs]; norm_num

theorem q0G_log (β : S → ℝ) (x : XA) :
    ∑ y : YA J Mk, R.q0 β y * R.G x y * Real.logb 2 (R.G x y) = 1 / 8 * R.pw β x.1 := by
  have h := R.sum_q0_G β x (fun t => t * Real.logb 2 t)
  simp only [mul_assoc] at h ⊢
  rw [h]
  have hh : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [hh, Real.logb_one, Real.logb_self_eq_one (by norm_num), pw, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_zero, zero_add]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs <;> ring

/-- Mean win probability of the next prediction given the history. -/
noncomputable def drift (h : List (XA × YA J Mk)) : ℝ :=
  ∑ x, π.p h x * R.pw (R.bel s₀ (h.map Prod.snd)) x.1

theorem next_log (h : List (XA × YA J Mk)) :
    R.next π s₀ h (fun l => Real.logb 2 (R.Gp l)) =
      Real.logb 2 (R.Gp h) + 1 / 8 * R.drift π s₀ h := by
  unfold next drift
  have key : ∀ x : XA, ∑ y, R.q0 (R.bel s₀ (h.map Prod.snd)) y * R.G x y *
      Real.logb 2 (R.Gp ((x, y) :: h)) =
      Real.logb 2 (R.Gp h) + 1 / 8 * R.pw (R.bel s₀ (h.map Prod.snd)) x.1 := by
    intro x
    rw [← R.q0G_log]
    have : ∀ y, R.q0 (R.bel s₀ (h.map Prod.snd)) y * R.G x y * Real.logb 2 (R.Gp ((x, y) :: h)) =
        Real.logb 2 (R.Gp h) * (R.q0 (R.bel s₀ (h.map Prod.snd)) y * R.G x y) +
        R.q0 (R.bel s₀ (h.map Prod.snd)) y * R.G x y * Real.logb 2 (R.G x y) := by
      intro y
      rw [Gp, Real.logb_mul (R.Gp_pos h).ne' (R.G_pos x y).ne']; ring
    rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_add_distrib, ← Finset.mul_sum,
      R.q0G_sum (R.bel_prob s₀ _).2, mul_one]
  simp only [key, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, π.sum_one, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Exact expected log-likelihood gain. -/
theorem Ex_log (n : ℕ) :
    R.Ex π s₀ n (fun l => Real.logb 2 (R.Gp l)) = 1 / 8 * ∑ t ∈ range n, R.Ex π s₀ t (R.drift π s₀) := by
  induction n with
  | zero => simp [Ex_zero, Gp]
  | succ n ih =>
    rw [Ex_succ, R.Ex_congr π s₀ (fun h _ => R.next_log π s₀ h), Ex_add, ih, Ex_const_mul,
      Finset.sum_range_succ, mul_add]

theorem lik0_total (n : ℕ) : hsum n (R.lik0 s₀) = 1 := by
  induction n with
  | zero => simp [lik0]
  | succ n ih =>
    rw [hsum_succ, ← ih]
    refine hsum_congr fun h _ => ?_
    simp only [lik0, ← Finset.mul_sum, R.q0_sum (R.bel_prob s₀ h).2, mul_one]

/-- Directed information is at most the expected data gain. -/
theorem dirInfo_le (n : ℕ) :
    R.chan.dirInfo π s₀ n ≤ R.Ex π s₀ n (fun l => Real.logb 2 (R.Gp l)) := by
  have hj := R.joint_nonneg π s₀
  have h2 : 0 < 1 / Real.log 2 := one_div_pos.2 (Real.log_pos (by norm_num))
  set o := R.chan.outLaw π s₀ n
  have ho : ∀ y, 0 ≤ o y := fun y => Finset.sum_nonneg fun x _ => hj _
  have hz : ∀ (x : Fin n → XA) (y : Fin n → YA J Mk),
      (hist fun i => (x i, y i)).map Prod.snd = hist y := fun x y => hist_map _ _
  have hpt : ∀ (x : Fin n → XA) (y : Fin n → YA J Mk),
      R.chan.joint π s₀ (hist fun i => (x i, y i)) *
        Real.logb 2 (R.chan.lik s₀ (hist fun i => (x i, y i)) / o y) ≤
      R.chan.joint π s₀ (hist fun i => (x i, y i)) * Real.logb 2 (R.Gp (hist fun i => (x i, y i))) +
      1 / Real.log 2 * (R.chan.joint π s₀ (hist fun i => (x i, y i)) * (R.lik0 s₀ (hist y) / o y) -
        R.chan.joint π s₀ (hist fun i => (x i, y i))) := by
    intro x y
    set h := hist fun i => (x i, y i)
    rcases (hj h).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have hoy : 0 < o y := h0.trans_le
      (Finset.single_le_sum (f := fun x : Fin n → XA => R.chan.joint π s₀ (hist fun i => (x i, y i)))
        (fun x _ => hj _) (Finset.mem_univ x))
    have hl : 0 < R.lik0 s₀ (hist y) := by
      refine (R.lik0_nonneg _ _).lt_of_ne fun e => h0.ne' ?_
      simp only [FSC.joint, lik_eq, h, hz, ← e, zero_mul, mul_zero]
    have hr := logb_le_sub (div_pos hl hoy)
    have : R.chan.lik s₀ h / o y = R.Gp h * (R.lik0 s₀ (hist y) / o y) := by
      rw [lik_eq, hz]; ring
    rw [this, Real.logb_mul (R.Gp_pos h).ne' (div_pos hl hoy).ne', mul_add]
    have := mul_le_mul_of_nonneg_left hr h0.le
    linarith
  unfold FSC.dirInfo Ex
  rw [hsum_prod, Finset.sum_comm]
  calc _ ≤ ∑ y : Fin n → YA J Mk, ∑ x : Fin n → XA, _ :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hpt x y
    _ ≤ _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have e1 : ∑ y : Fin n → YA J Mk, ∑ x : Fin n → XA,
            R.chan.joint π s₀ (hist fun i => (x i, y i)) = 1 := by
          have := R.Ex_one π s₀ n
          unfold Ex at this
          rw [hsum_prod] at this
          simpa using this
        have e2 : ∑ y : Fin n → YA J Mk, (∑ x : Fin n → XA,
            R.chan.joint π s₀ (hist fun i => (x i, y i))) * (R.lik0 s₀ (hist y) / o y) ≤ 1 := by
          rw [← R.lik0_total s₀ n]
          refine Finset.sum_le_sum fun y _ => ?_
          change o y * _ ≤ _
          rcases (ho y).eq_or_lt with h0 | h0
          · rw [← h0]; simpa using R.lik0_nonneg s₀ _
          · rw [mul_div_cancel₀ _ h0.ne']
        have := mul_le_mul_of_nonneg_left (sub_nonpos.2 e2) h2.le
        rw [e1]
        linarith

/-- Probability that use `t + 1` is a test won by the prediction bit. -/
noncomputable def winProb (t : ℕ) : ℝ :=
  R.Ex π s₀ (t + 1) fun l => match l with
    | (x, .inr (μ, _)) :: _ => if R.win x.1 μ then 1 else 0
    | _ => 0

theorem winProb_eq (t : ℕ) : R.winProb π s₀ t = 1 / 2 * R.Ex π s₀ t (R.drift π s₀) := by
  unfold winProb
  rw [Ex_succ, ← Ex_const_mul]
  refine R.Ex_congr π s₀ fun h _ => ?_
  unfold next drift
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, pw]
  simp only [mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hs := R.noise_sum x.1 x.2 μ
  by_cases hw : R.win x.1 μ
  · simp only [hw, if_true, q0, G, mul_one] at hs ⊢
    have : ∀ d : ZMod 4, 1 / 2 * R.mkP (R.bel s₀ (h.map Prod.snd)) μ * (1 / 4) * (4 * N4 (d - x.2)) =
        1 / 2 * R.mkP (R.bel s₀ (h.map Prod.snd)) μ * N4 (d - x.2) := fun d => by ring
    simp only [this, ← Finset.mul_sum, hs]; ring
  · simp [hw]

/-- The per-step converse: directed information is at most a quarter bit per won test. -/
theorem dirInfo_le_wins (n : ℕ) :
    R.chan.dirInfo π s₀ n ≤ 1 / 4 * ∑ t ∈ range n, R.winProb π s₀ t := by
  refine (R.dirInfo_le π s₀ n).trans (le_of_eq ?_)
  simp only [Ex_log, winProb_eq, ← Finset.mul_sum]; ring

/-! ### Deterministic strategies -/

/-- The causal input law of a deterministic feedback strategy. -/
noncomputable def det (f : List (YA J Mk) → XA) : Policy XA (YA J Mk) where
  p h x := if x = f (h.map Prod.snd) then 1 else 0
  nonneg h x := by split_ifs <;> norm_num
  sum_one h := by simp

theorem Ex_det (f : List (YA J Mk) → XA) (n : ℕ) (F) :
    R.Ex (det f) s₀ n F = hsum n (fun ys => R.chan.lik s₀ (run f ys) * F (run f ys)) := by
  induction n generalizing F with
  | zero => simp [Ex_zero, run, lik_eq, lik0, Gp]
  | succ n ih =>
    rw [Ex_succ, ih, hsum_succ]
    refine hsum_congr fun ys _ => ?_
    have hn : R.next (det f) s₀ (run f ys) F =
        ∑ y, R.q0 (R.bel s₀ ys) y * R.G (f ys) y * F ((f ys, y) :: run f ys) := by
      unfold next det
      simp only [run_snd]
      rw [Finset.sum_eq_single (f ys)]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [run, lik_eq, List.map_cons, run_snd, lik0, Gp]; ring

/-- One message: correct decoding costs log-likelihood gain. -/
theorem message_bound (f : List (YA J Mk) → XA) (n M : ℕ) (hM : 0 < M)
    (A : List (YA J Mk) → Prop) [DecidablePred A] :
    hsum n (fun ys => if A ys then R.chan.lik s₀ (run f ys) else 0) * Real.logb 2 M ≤
      R.Ex (det f) s₀ n (fun l => Real.logb 2 (R.Gp l)) +
      1 / Real.log 2 * (M * hsum n (fun ys => if A ys then R.lik0 s₀ ys else 0)) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : 0 < 1 / Real.log 2 := one_div_pos.2 (Real.log_pos (by norm_num))
  have htot : hsum n (fun ys => R.chan.lik s₀ (run f ys)) = 1 := by
    have := R.Ex_det s₀ f n (fun _ => 1)
    rw [Ex_one] at this; simpa using this.symm
  have hpt : ∀ ys, (if A ys then R.chan.lik s₀ (run f ys) else 0) * Real.logb 2 M ≤
      R.chan.lik s₀ (run f ys) * Real.logb 2 (R.Gp (run f ys)) +
      1 / Real.log 2 * (M * (if A ys then R.lik0 s₀ ys else 0) + R.lik0 s₀ ys
        - R.chan.lik s₀ (run f ys)) := by
    intro ys
    have hG := R.Gp_pos (run f ys)
    have hl := R.lik0_nonneg s₀ ys
    have e : R.chan.lik s₀ (run f ys) = R.lik0 s₀ ys * R.Gp (run f ys) := by rw [lik_eq, run_snd]
    set c : ℝ := if A ys then (M : ℝ) + 1 else 1 with hc
    have hc0 : 0 < c := by rw [hc]; split_ifs <;> linarith
    have h1 := logb_le_sub (div_pos hc0 hG)
    rw [Real.logb_div hc0.ne' hG.ne'] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hl hG.le)
    have h4 : (if A ys then R.chan.lik s₀ (run f ys) else 0) * Real.logb 2 M ≤
        R.lik0 s₀ ys * R.Gp (run f ys) * Real.logb 2 c := by
      rw [e, hc]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by linarith)
          (by linarith)) (mul_nonneg hl hG.le)
      · simp
    have h5 : R.lik0 s₀ ys * R.Gp (run f ys) * (1 / Real.log 2 * (c / R.Gp (run f ys) - 1)) =
        1 / Real.log 2 * (M * (if A ys then R.lik0 s₀ ys else 0) + R.lik0 s₀ ys
          - R.lik0 s₀ ys * R.Gp (run f ys)) := by
      rw [hc]; split_ifs <;> (field_simp; try ring)
    rw [e] at h4 ⊢
    nlinarith
  have hs := hsum_mono (n := n) fun ys (_ : ys.length = n) => hpt ys
  rw [hsum_add, hsum_const_mul, hsum_sub, hsum_add, hsum_const_mul, R.lik0_total, htot] at hs
  rw [Ex_det]
  have e : hsum n (fun ys => (if A ys then R.chan.lik s₀ (run f ys) else 0) * Real.logb 2 M) =
      hsum n (fun ys => if A ys then R.chan.lik s₀ (run f ys) else 0) * Real.logb 2 M := by
    rw [mul_comm, ← hsum_const_mul]; exact hsum_congr fun _ _ => mul_comm _ _
  rw [e] at hs
  linarith

/-- Fano-type bound for a code. -/
theorem code_bound {M : ℕ} (hM : 0 < M) (c : Code XA (YA J Mk) M) (n : ℕ) (B : ℝ)
    (hB : ∀ m, R.Ex (det (c.enc m)) s₀ n (fun l => Real.logb 2 (R.Gp l)) ≤ B) :
    (1 - c.err R.chan n s₀) * Real.logb 2 M ≤ B + 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have htot : ∀ m, hsum n (fun ys => R.chan.lik s₀ (run (c.enc m) ys)) = 1 := by
    intro m
    have := R.Ex_det s₀ (c.enc m) n (fun _ => 1)
    rw [Ex_one] at this; simpa using this.symm
  have hsucc : 1 - c.err R.chan n s₀ =
      1 / M * ∑ m, hsum n (fun ys => if c.dec ys = m then R.chan.lik s₀ (run (c.enc m) ys) else 0) := by
    have : ∀ m, hsum n (fun ys => if c.dec ys = m then R.chan.lik s₀ (run (c.enc m) ys) else 0) =
        1 - hsum n (fun ys => if c.dec ys = m then 0 else R.chan.lik s₀ (run (c.enc m) ys)) := by
      intro m
      rw [← htot m, ← hsum_sub]
      exact hsum_congr fun ys _ => by split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Code.err]
    simp; field_simp
  have hq : ∑ m, hsum n (fun ys => if c.dec ys = m then R.lik0 s₀ ys else 0) = 1 := by
    rw [← hsum_sum, ← R.lik0_total s₀ n]
    exact hsum_congr fun ys _ => by simp
  have hm := Finset.sum_le_sum fun m (_ : m ∈ univ) =>
    R.message_bound s₀ (c.enc m) n M hM (fun ys => c.dec ys = m)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq] at hm
  have hB' : ∑ m, R.Ex (det (c.enc m)) s₀ n (fun l => Real.logb 2 (R.Gp l)) ≤ M * B := by
    refine (Finset.sum_le_sum fun m _ => hB m).trans ?_
    simp
  have h2 := mul_le_mul_of_nonneg_right inv_log_two_le hM'.le
  rw [hsucc, mul_assoc, one_div, inv_mul_le_iff₀ hM']
  nlinarith

/-- A uniform linear bound on the gain of every code strategy bounds every achievable rate. -/
theorem rate_le {Cv K : ℝ} (hC : 0 ≤ Cv) {R' : ℝ} (hR' : 0 ≤ R')
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (c : Code XA (YA J Mk) M),
      (∀ m, R.Ex (det (c.enc m)) s₀ n (fun l => Real.logb 2 (R.Gp l)) ≤ n * Cv + K) ∧
      (2 : ℝ) ^ ((n : ℝ) * R') ≤ M ∧ c.err R.chan n s₀ ≤ ε) : R' ≤ Cv := by
  by_contra hlt
  push Not at hlt
  have hRpos : 0 < R' := hC.trans_lt hlt
  obtain ⟨N, hN⟩ := h ((R' - Cv) / (2 * R')) (by apply div_pos <;> linarith)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((K + 2) * 2 / (R' - Cv))
  obtain ⟨M, c, hgain, hM, herr⟩ := hN (max N n₁) (le_max_left _ _)
  set n := max N n₁
  have hn : (K + 2) * 2 / (R' - Cv) < n := hn₁.trans_le (by exact_mod_cast le_max_right _ _)
  rw [div_lt_iff₀ (by linarith)] at hn
  have hMpos : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 2 ^ ((n : ℝ) * R')).trans_le hM
  have hlog : (n : ℝ) * R' ≤ Real.logb 2 M := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hMpos]; exact hM
  have hb := R.code_bound s₀ (by exact_mod_cast hMpos) c n _ hgain
  have he : (R' + Cv) / (2 * R') ≤ 1 - c.err R.chan n s₀ := by
    have : (R' + Cv) / (2 * R') = 1 - (R' - Cv) / (2 * R') := by field_simp; ring
    linarith
  have hnR : 0 ≤ (n : ℝ) * R' := by positivity
  have h1 : (R' + Cv) / (2 * R') * ((n : ℝ) * R') ≤ (1 - c.err R.chan n s₀) * Real.logb 2 M :=
    mul_le_mul he hlog hnR (le_trans (by positivity) he)
  have h2 : (R' + Cv) / (2 * R') * ((n : ℝ) * R') = (R' + Cv) / 2 * n := by field_simp
  rw [h2] at h1
  linarith

/-! ### Win probabilities of the renewal word -/

/-- Win probability of the prediction `a` after the letter word `w`. -/
noncomputable def gw (a : Bool) (w : List J) : ℝ := R.pw (R.bw w) a

/-- Best win probability after the letter word `w`. -/
noncomputable def gmax (w : List J) : ℝ := max (R.gw false w) (R.gw true w)

theorem gw_bounds (a : Bool) (w : List J) : 0 ≤ R.gw a w ∧ R.gw a w ≤ 1 :=
  R.pw_bounds (R.bw_prob w).1 (R.bw_prob w).2 a

theorem gw_le_gmax (a : Bool) (w : List J) : R.gw a w ≤ R.gmax w := by
  cases a; exacts [le_max_left _ _, le_max_right _ _]

theorem gmax_bounds (w : List J) : 0 ≤ R.gmax w ∧ R.gmax w ≤ 1 :=
  ⟨(R.gw_bounds false w).1.trans (R.gw_le_gmax false w),
    max_le (R.gw_bounds false w).2 (R.gw_bounds true w).2⟩

theorem sum_half_pow_le (n : ℕ) : ∑ t ∈ range n, (1 / 2 : ℝ) ^ t ≤ 2 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]; linarith

/-- The drift is bounded by the lifted best win probability. -/
theorem drift_le (h : List (XA × YA J Mk)) (g : List J → ℝ)
    (hg : ∀ w, wd (h.map Prod.snd) = some w → ∀ x, π.p h x ≠ 0 → R.gw x.1 w ≤ g w) :
    R.drift π s₀ h ≤ lift g (h.map Prod.snd) + if wd (h.map Prod.snd) = none then 1 else 0 := by
  have hb := R.bel_prob s₀ (h.map Prod.snd)
  have key : ∀ c : ℝ, (∀ x, π.p h x ≠ 0 → R.pw (R.bel s₀ (h.map Prod.snd)) x.1 ≤ c) →
      R.drift π s₀ h ≤ c := by
    intro c hc
    calc R.drift π s₀ h ≤ ∑ x, π.p h x * c := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases h0 : π.p h x = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (hc x h0) (π.nonneg _ _)
      _ = c := by rw [← Finset.sum_mul, π.sum_one, one_mul]
  apply key
  intro x hx
  unfold lift
  rcases hw : wd (h.map Prod.snd) with _ | w
  · simpa using (R.pw_bounds hb.1 hb.2 x.1).2
  · rw [R.bel_of_wd s₀ hw]; exact (hg w hw x hx).trans (by simp)

theorem Ex_drift_le (t : ℕ) (g : List J → ℝ) {B : ℝ} (h0 : ∀ w, 0 ≤ g w) (hB : ∀ w, g w ≤ B)
    (hg : ∀ h : List (XA × YA J Mk), h.length = t → ∀ w, wd (h.map Prod.snd) = some w →
      ∀ x, π.p h x ≠ 0 → R.gw x.1 w ≤ g w) :
    R.Ex π s₀ t (R.drift π s₀) ≤ Eword g + (1 / 2) ^ t := by
  refine (R.Ex_mono π s₀ fun h hh => R.drift_le π s₀ h g (hg h hh)).trans ?_
  rw [Ex_add, Ex_none, Ex_lift]
  linarith [partial_le_Eword h0 hB t]

/-- Every causal input law gains at most the feedback formula. -/
theorem gain_le_fb (n : ℕ) :
    R.Ex π s₀ n (fun l => Real.logb 2 (R.Gp l)) ≤ n * (1 / 8 * Eword R.gmax) + 1 := by
  rw [Ex_log]
  have := Finset.sum_le_sum fun t (_ : t ∈ range n) =>
    R.Ex_drift_le π s₀ t R.gmax (fun w => (R.gmax_bounds w).1) (fun w => (R.gmax_bounds w).2)
      (fun h _ w _ x _ => R.gw_le_gmax x.1 w)
  rw [Finset.sum_add_distrib] at this
  simp only [Finset.sum_const, card_range, nsmul_eq_mul] at this
  linarith [sum_half_pow_le n]

/-- Every open-loop strategy gains at most the no-feedback formula. -/
theorem gain_le_nofb (f : List (YA J Mk) → XA)
    (hf : ∀ h h' : List (YA J Mk), h.length = h'.length → f h = f h') (n : ℕ) :
    R.Ex (det f) s₀ n (fun l => Real.logb 2 (R.Gp l)) ≤
      n * (1 / 8 * max (Eword (R.gw false)) (Eword (R.gw true))) + 1 := by
  rw [Ex_log]
  have := Finset.sum_le_sum fun t (_ : t ∈ range n) =>
    show R.Ex (det f) s₀ t (R.drift (det f) s₀) ≤
        max (Eword (R.gw false)) (Eword (R.gw true)) + (1 / 2) ^ t by
      obtain ⟨j⟩ := (inferInstance : Nonempty J)
      have key := R.Ex_drift_le (det f) s₀ t (R.gw (f (List.replicate t (.inl j))).1)
        (fun w => (R.gw_bounds _ w).1) (fun w => (R.gw_bounds _ w).2)
        (fun h hh w _ x hx => by
          have : x = f (h.map Prod.snd) := by
            by_contra hne; exact hx (by simp [det, hne])
          rw [this, hf (h.map Prod.snd) (List.replicate t (.inl j)) (by simp [hh])])
      refine key.trans (add_le_add_left ?_ _)
      cases (f (List.replicate t (.inl j))).1
      exacts [le_max_left _ _, le_max_right _ _]
  rw [Finset.sum_add_distrib] at this
  simp only [Finset.sum_const, card_range, nsmul_eq_mul] at this
  linarith [sum_half_pow_le n]

include R in
theorem nonempty_S : Nonempty S := by
  by_contra h
  have := not_nonempty_iff.1 h
  have := R.ρ_sum
  simp at this

theorem Eword_gmax_nonneg : 0 ≤ Eword R.gmax :=
  Eword_nonneg (fun w => (R.gmax_bounds w).1) (fun w => (R.gmax_bounds w).2)

theorem Eword_gw_nonneg (a : Bool) : 0 ≤ Eword (R.gw a) :=
  Eword_nonneg (fun w => (R.gw_bounds a w).1) (fun w => (R.gw_bounds a w).2)

theorem achievableFb_le {R' : ℝ} (h0 : 0 ≤ R') (h : R.chan.AchievableFb R') :
    R' ≤ 1 / 8 * Eword R.gmax := by
  obtain ⟨s₀⟩ := R.nonempty_S
  refine R.rate_le s₀ (K := 1) (by have := R.Eword_gmax_nonneg; positivity) h0 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by
    obtain ⟨M, c, h1, h2⟩ := hN n hn
    exact ⟨M, c, fun m => R.gain_le_fb _ s₀ n, h1, h2 s₀⟩⟩

theorem achievableNoFb_le {R' : ℝ} (h0 : 0 ≤ R') (h : R.chan.AchievableNoFb R') :
    R' ≤ 1 / 8 * max (Eword (R.gw false)) (Eword (R.gw true)) := by
  obtain ⟨s₀⟩ := R.nonempty_S
  refine R.rate_le s₀ (K := 1) (by
    have := (R.Eword_gw_nonneg false).trans (le_max_left _ (Eword (R.gw true))); positivity) h0
    fun ε hε => ?_
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by
    obtain ⟨M, c, h3, h1, h2⟩ := hN n hn
    exact ⟨M, c, fun m => R.gain_le_nofb s₀ _ (h3 m) n, h1, h2 s₀⟩⟩

end RData

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
