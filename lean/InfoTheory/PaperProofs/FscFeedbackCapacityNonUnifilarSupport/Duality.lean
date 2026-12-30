import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Uniform
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.NoUnifilar
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.Divergence

/-!
# The finite-graph duality bound on renewal channels

The duality functional of a policy with exogenous output law splits into the data gain and a sum of
one-step divergences between the exogenous output law and the test law at the current node.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

open CommConstrainedClosenessTesting (klFin klTerm pinsker_fin)

/-- Pinsker's inequality for an event. -/
theorem event_pinsker {α : Type} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (E : Finset α) : 2 * (∑ x ∈ E, p x - ∑ x ∈ E, q x) ^ 2 ≤ klFin p q := by
  refine le_trans ?_ (pinsker_fin hp (fun x => (hq x).le) hp1 hq1 fun x => Or.inr (hq x))
  have h1 := Finset.sum_add_sum_compl E p
  have h2 := Finset.sum_add_sum_compl E q
  have h3 : |∑ x ∈ E, p x - ∑ x ∈ E, q x| ≤ ∑ x ∈ E, |p x - q x| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
  have h4 : |∑ x ∈ Eᶜ, p x - ∑ x ∈ Eᶜ, q x| ≤ ∑ x ∈ Eᶜ, |p x - q x| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
  have h5 := Finset.sum_add_sum_compl E (fun x => |p x - q x|)
  have h6 : ∑ x ∈ Eᶜ, p x - ∑ x ∈ Eᶜ, q x = -(∑ x ∈ E, p x - ∑ x ∈ E, q x) := by linarith
  rw [h6, abs_neg] at h4
  have h7 : |∑ x ∈ E, p x - ∑ x ∈ E, q x| ≤ 1 / 2 * ∑ x, |p x - q x| := by linarith
  rw [← sq_abs (∑ x ∈ E, p x - ∑ x ∈ E, q x)]
  have := pow_le_pow_left₀ (abs_nonneg _) h7 2
  linarith

/-! ### Limits -/

theorem le_dualBound {X Y S Q : Type} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
    (C : FSC X Y S) (G : QGraph Y Q) (T : TestKernel Y Q) (c K : ℝ)
    (h : ∀ n : ℕ, ∃ (s₀ : S) (π : Policy X Y), ((n * c - K : ℝ) : EReal) ≤ C.dualVal G T π s₀ n) :
    ((c : ℝ) : EReal) ≤ C.dualBound G T := by
  have hlim : Filter.Tendsto (fun n : ℕ => ((c - K * (1 / (n : ℝ)) : ℝ) : EReal)) Filter.atTop
      (nhds ((c : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K |>.const_sub c
  rw [← hlim.limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨s₀, π, h1⟩ := h n
  have h2 : ((n * c - K : ℝ) : EReal) ≤ ⨆ (s₀ : S) (π : Policy X Y), C.dualVal G T π s₀ n :=
    h1.trans (le_iSup_of_le s₀ (le_iSup_of_le π le_rfl))
  have h3 : ((c - K * (1 / (n : ℝ)) : ℝ) : EReal) =
      ((1 / (n : ℝ) : ℝ) : EReal) * ((n * c - K : ℝ) : EReal) := by
    rw [← EReal.coe_mul]; congr 1; field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.2 (by positivity))

theorem dualBound_le {X Y S Q : Type} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
    (C : FSC X Y S) (G : QGraph Y Q) (T : TestKernel Y Q) (c K : ℝ)
    (h : ∀ (n : ℕ) (s₀ : S) (π : Policy X Y), C.dualVal G T π s₀ n ≤ ((n * c + K : ℝ) : EReal)) :
    C.dualBound G T ≤ ((c : ℝ) : EReal) := by
  have hlim : Filter.Tendsto (fun n : ℕ => ((c + K * (1 / (n : ℝ)) : ℝ) : EReal)) Filter.atTop
      (nhds ((c : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K |>.const_add c
  rw [← hlim.limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : ((c + K * (1 / (n : ℝ)) : ℝ) : EReal) =
      ((1 / (n : ℝ) : ℝ) : EReal) * ((n * c + K : ℝ) : EReal) := by
    rw [← EReal.coe_mul]; congr 1; field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left (iSup_le fun s₀ => iSup_le fun π => h n s₀ π)
    (EReal.coe_nonneg.2 (by positivity))

variable {J Mk S Q : Type} [Fintype J] [Nonempty J] [Fintype Mk] [Fintype S] [DecidableEq S]

namespace RData

variable (R : RData J Mk S) (s₀ : S) (π : Policy XA (YA J Mk))

theorem mk_pos (hκ : ∀ s μ, 0 < R.κ s μ) {β : S → ℝ} (hβ : ∀ s, 0 ≤ β s) (hs : ∑ s, β s = 1)
    (μ : Mk) : 0 < R.mkP β μ := by
  refine (R.mk_nonneg hβ μ).lt_of_ne fun e => ?_
  have h0 : ∀ s, β s = 0 := by
    intro s
    have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hβ s) (R.κ_nonneg s μ)).1 e.symm s
      (mem_univ s)
    exact (mul_eq_zero.1 this).resolve_right (hκ s μ).ne'
  simp [h0] at hs

theorem q0_pos (hκ : ∀ s μ, 0 < R.κ s μ) {β : S → ℝ} (hβ : ∀ s, 0 ≤ β s) (hs : ∑ s, β s = 1)
    (y : YA J Mk) : 0 < R.q0 β y := by
  have := cardJ_pos (J := J)
  unfold q0; rcases y with j | ⟨μ, d⟩
  · positivity
  · have := R.mk_pos hκ hβ hs μ; positivity

theorem lik0_pos (hκ : ∀ s μ, 0 < R.κ s μ) (ys : List (YA J Mk)) : 0 < R.lik0 s₀ ys := by
  induction ys with
  | nil => exact zero_lt_one
  | cons y ys ih => exact mul_pos ih (R.q0_pos hκ (R.bel_prob s₀ ys).1 (R.bel_prob s₀ ys).2 y)

/-- Log-ratio of the exogenous output law and the test law. -/
noncomputable def lr (G : QGraph (YA J Mk) Q) (T : TestKernel (YA J Mk) Q) (ys : List (YA J Mk)) : ℝ :=
  Real.logb 2 (R.lik0 s₀ ys) - Real.logb 2 (G.testLaw T ys)

/-- One-step divergence between the exogenous output law and the test law. -/
noncomputable def stepKL (G : QGraph (YA J Mk) Q) (T : TestKernel (YA J Mk) Q)
    (ys : List (YA J Mk)) : ℝ :=
  ∑ y, R.q0 (R.bel s₀ ys) y *
    (Real.logb 2 (R.q0 (R.bel s₀ ys) y) - Real.logb 2 (T.T (G.node ys) y))

theorem val_split (hκ : ∀ s μ, 0 < R.κ s μ) (G : QGraph (YA J Mk) Q) (T : TestKernel (YA J Mk) Q)
    (n : ℕ) (hT : ∀ ys : List (YA J Mk), ys.length = n → G.testLaw T ys ≠ 0) :
    (hsum n fun h => R.chan.joint π s₀ h *
      Real.logb 2 (R.chan.lik s₀ h / G.testLaw T (h.map Prod.snd))) =
      R.Ex π s₀ n (fun l => Real.logb 2 (R.Gp l)) + R.Ex π s₀ n (fun l => R.lr s₀ G T (l.map Prod.snd)) := by
  rw [← Ex_add]
  refine hsum_congr fun h hh => ?_
  have h1 := (R.lik0_pos s₀ hκ (h.map Prod.snd)).ne'
  have h2 := (R.Gp_pos h).ne'
  rw [lik_eq, Real.logb_div (mul_ne_zero h1 h2) (hT _ (by simpa using hh)), Real.logb_mul h1 h2]
  simp only [lr]
  ring

theorem lr_step (hκ : ∀ s μ, 0 < R.κ s μ) (G : QGraph (YA J Mk) Q) (T : TestKernel (YA J Mk) Q)
    (ys : List (YA J Mk)) (hT : ∀ y, G.testLaw T (y :: ys) ≠ 0) :
    ∑ y, R.q0 (R.bel s₀ ys) y * R.lr s₀ G T (y :: ys) = R.lr s₀ G T ys + R.stepKL s₀ G T ys := by
  have hb := R.bel_prob s₀ ys
  have : ∀ y, R.q0 (R.bel s₀ ys) y * R.lr s₀ G T (y :: ys) =
      R.lr s₀ G T ys * R.q0 (R.bel s₀ ys) y + R.q0 (R.bel s₀ ys) y *
        (Real.logb 2 (R.q0 (R.bel s₀ ys) y) - Real.logb 2 (T.T (G.node ys) y)) := by
    intro y
    have h1 := hT y
    simp only [QGraph.testLaw] at h1
    unfold lr
    simp only [lik0, QGraph.testLaw]
    rw [Real.logb_mul (R.lik0_pos s₀ hκ ys).ne' (R.q0_pos hκ hb.1 hb.2 y).ne',
      Real.logb_mul (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1)]
    ring
  rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_add_distrib, ← Finset.mul_sum,
    R.q0_sum hb.2, mul_one, stepKL]

/-- The mean log-ratio is the sum of the mean one-step divergences. -/
theorem Ex_lr (hκ : ∀ s μ, 0 < R.κ s μ) (G : QGraph (YA J Mk) Q) (T : TestKernel (YA J Mk) Q)
    (hN : ∀ h, R.next π s₀ h (fun l => R.lr s₀ G T (l.map Prod.snd)) =
      ∑ y, R.q0 (R.bel s₀ (h.map Prod.snd)) y * R.lr s₀ G T (y :: h.map Prod.snd))
    (n : ℕ) (hT : ∀ ys : List (YA J Mk), ys.length = n → G.testLaw T ys ≠ 0) :
    R.Ex π s₀ n (fun l => R.lr s₀ G T (l.map Prod.snd)) =
      ∑ t ∈ range n, R.Ex π s₀ t (fun l => R.stepKL s₀ G T (l.map Prod.snd)) := by
  induction n with
  | zero => simp [Ex_zero, lr, lik0, QGraph.testLaw]
  | succ n ih =>
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    have hT' : ∀ ys : List (YA J Mk), ys.length = n → G.testLaw T ys ≠ 0 := fun ys hys =>
      left_ne_zero_of_mul (hT (.inl j :: ys) (by simp [hys]))
    rw [Ex_succ, Finset.sum_range_succ, ← ih hT', ← Ex_add]
    refine R.Ex_congr π s₀ fun h hh => ?_
    rw [hN, R.lr_step s₀ hκ G T _ fun y => hT _ (by simp [hh])]

/-- The one-step divergence dominates the squared deviation of any event. -/
theorem stepKL_ge [DecidableEq J] [DecidableEq Mk] (hκ : ∀ s μ, 0 < R.κ s μ)
    (G : QGraph (YA J Mk) Q) (T : TestKernel (YA J Mk) Q) (ys : List (YA J Mk))
    (hT : ∀ y, T.T (G.node ys) y ≠ 0) (E : Finset (YA J Mk)) :
    2 / Real.log 2 * (∑ y ∈ E, R.q0 (R.bel s₀ ys) y - ∑ y ∈ E, T.T (G.node ys) y) ^ 2 ≤
      R.stepKL s₀ G T ys := by
  have hb := R.bel_prob s₀ ys
  have hq : ∀ y, 0 < T.T (G.node ys) y := fun y => (T.nonneg _ y).lt_of_ne (hT y).symm
  have hp : ∀ y, 0 < R.q0 (R.bel s₀ ys) y := R.q0_pos hκ hb.1 hb.2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := event_pinsker (fun y => (hp y).le) hq (R.q0_sum hb.2) (T.sum_one _) E
  have e : R.stepKL s₀ G T ys = 1 / Real.log 2 * klFin (R.q0 (R.bel s₀ ys)) (T.T (G.node ys)) := by
    unfold stepKL klFin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold klTerm
    rw [if_neg (hp y).ne', Real.log_div (hp y).ne' (hq y).ne', Real.logb, Real.logb]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h (one_div_pos.2 h2).le
  calc _ = 1 / Real.log 2 *
        (2 * (∑ y ∈ E, R.q0 (R.bel s₀ ys) y - ∑ y ∈ E, T.T (G.node ys) y) ^ 2) := by ring
    _ ≤ _ := this

/-- For a uniform-data policy every output history has positive probability with some inputs. -/
theorem exists_joint_pos (hκ : ∀ s μ, 0 < R.κ s μ) (a : List (YA J Mk) → Bool) (ys : List (YA J Mk)) :
    ∃ h : List (XA × YA J Mk), h.map Prod.snd = ys ∧ R.chan.joint (unif a) s₀ h ≠ 0 := by
  refine ⟨run (fun l => (a l, 0)) ys, run_snd _ _, ?_⟩
  have hw : 0 < (unif a).weight (run (fun l => (a l, 0)) ys) := by
    induction ys with
    | nil => exact zero_lt_one
    | cons y ys ih =>
      refine mul_pos ih ?_
      simp [unif]
  rw [FSC.joint, lik_eq]
  exact (mul_pos hw (mul_pos (R.lik0_pos s₀ hκ _) (R.Gp_pos _))).ne'

/-- Lower bound on the duality functional of a uniform-data policy. -/
theorem dualVal_unif_ge (hκ : ∀ s μ, 0 < R.κ s μ) (G : QGraph (YA J Mk) Q)
    (T : TestKernel (YA J Mk) Q) (a : List (YA J Mk) → Bool) (n : ℕ) (B : ℝ)
    (hB : (∀ ys : List (YA J Mk), ys.length < n → ∀ y, T.T (G.node ys) y ≠ 0) →
      B ≤ R.Ex (unif a) s₀ n (fun l => Real.logb 2 (R.Gp l)) +
        ∑ t ∈ range n, R.Ex (unif a) s₀ t (fun l => R.stepKL s₀ G T (l.map Prod.snd))) :
    ((B : ℝ) : EReal) ≤ R.chan.dualVal G T (unif a) s₀ n := by
  unfold FSC.dualVal
  split_ifs with hz
  · exact le_top
  · have hT : ∀ ys : List (YA J Mk), ys.length = n → G.testLaw T ys ≠ 0 := by
      intro ys hys h0
      obtain ⟨h, h1, h2⟩ := R.exists_joint_pos s₀ hκ a ys
      have hh : h.length = n := by rw [← hys, ← h1]; simp
      refine hz ⟨fun i => h.reverse.get (i.cast (by simp [hh])), ?_⟩
      have : hist (fun i : Fin n => h.reverse.get (i.cast (by simp [hh]))) = h := by
        subst hh
        unfold hist
        rw [List.reverse_eq_iff]
        apply List.ext_get <;> simp
      rw [this, h1]; exact ⟨h2, h0⟩
    have hT' : ∀ k ≤ n, ∀ ys : List (YA J Mk), ys.length = k → G.testLaw T ys ≠ 0 := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => exact hT
      | of_succ k hk ih =>
        intro ys hys
        obtain ⟨j⟩ := (inferInstance : Nonempty J)
        exact left_ne_zero_of_mul (ih (.inl j :: ys) (by simp [hys]))
    rw [EReal.coe_le_coe_iff, R.val_split s₀ _ hκ G T n hT,
      R.Ex_lr s₀ _ hκ G T (fun h => R.next_unif s₀ a h _) n hT]
    exact hB fun ys hys y => right_ne_zero_of_mul (hT' (ys.length + 1) hys (y :: ys) rfl)

/-- Upper bound on the duality functional for a positive test kernel that ignores data symbols. -/
theorem dualVal_le (hκ : ∀ s μ, 0 < R.κ s μ) (G : QGraph (YA J Mk) Q)
    (T : TestKernel (YA J Mk) Q) (hT0 : ∀ q y, 0 < T.T q y)
    (hTb : ∀ q μ d, T.T q (.inr (μ, d)) = T.T q (.inr (μ, 0))) (n : ℕ) (D : List J → ℝ) {B : ℝ}
    (hD0 : ∀ w, 0 ≤ D w) (hDB : ∀ w, D w ≤ B)
    (hD : ∀ ys, R.stepKL s₀ G T ys ≤ lift D ys + if wd ys = none then 1 else 0) :
    R.chan.dualVal G T π s₀ n ≤ ((n * (1 / 8 * Eword R.gmax + Eword D) + 3 : ℝ) : EReal) := by
  have hpos : ∀ ys, 0 < G.testLaw T ys := by
    intro ys
    induction ys with
    | nil => exact zero_lt_one
    | cons y ys ih => exact mul_pos ih (hT0 _ _)
  unfold FSC.dualVal
  rw [if_neg (by rintro ⟨z, -, hz⟩; exact (hpos _).ne' hz), EReal.coe_le_coe_iff,
    R.val_split s₀ π hκ G T n fun ys _ => (hpos ys).ne',
    R.Ex_lr s₀ π hκ G T (fun h => R.next_blind_q0 s₀ π h _ fun μ d ys => by
      simp only [lr, lik0, q0, QGraph.testLaw]; rw [hTb _ μ d]) n fun ys _ => (hpos ys).ne']
  have h1 := R.gain_le_fb π s₀ n
  have h2 : ∀ t ∈ range n, R.Ex π s₀ t (fun l => R.stepKL s₀ G T (l.map Prod.snd)) ≤
      Eword D + (1 / 2) ^ t := by
    intro t _
    refine (R.Ex_mono π s₀ fun h _ => hD (h.map Prod.snd)).trans ?_
    rw [Ex_add, Ex_none, Ex_lift]
    linarith [partial_le_Eword hD0 hDB t]
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib] at h3
  simp only [Finset.sum_const, card_range, nsmul_eq_mul] at h3
  linarith [sum_half_pow_le n]

end RData

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
