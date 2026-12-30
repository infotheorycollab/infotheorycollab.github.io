import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.GenieConverse
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.StoppedMartingale
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreeFano

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Lemmas 3–7, Theorem 3 (`thm:small-eps-converse`), and Corollary 1 (`cor:small-eps-scaling`):
Small-`ε` Non-Feedback Converse and Exact `Θ(ε log(1/ε))` Scaling -/

/-! #### Lemma 4 (`lem:rigidity`) helper: Refined run-count bound with `sameSpeakerAdj` -/

/-- Number of consecutive same-speaker slot pairs `d(s) = |{t ∈ [0, N-1) : s t = s (t+1)}|`. -/
def sameSpeakerAdj {N : ℕ} (s : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin (N - 1) =>
    s ⟨t.val, by omega⟩ = s ⟨t.val + 1, by omega⟩).card

/-- `sameSpeakerAdj` under `Fin.snoc`: appends `1` iff `N ≥ 1` and `s (Fin.last (N - 1)) = b`. -/
private theorem sameSpeakerAdj_snoc {N : ℕ} (s : Fin N → Bool) (b : Bool) :
    sameSpeakerAdj (Fin.snoc s b) =
      sameSpeakerAdj s +
        if h : 0 < N then (if s ⟨N - 1, by omega⟩ = b then 1 else 0) else 0 := by
  cases N with
  | zero =>
    simp [sameSpeakerAdj]
  | succ m =>
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    dsimp only [sameSpeakerAdj]
    change (Finset.univ.filter fun t : Fin (m + 1) =>
        Fin.snoc (α := fun _ => Bool) s b ⟨t.val, by omega⟩ = Fin.snoc (α := fun _ => Bool) s b ⟨t.val + 1, by omega⟩).card = _
    have hsplit : (Finset.univ.filter fun t : Fin (m + 1) =>
        Fin.snoc (α := fun _ => Bool) s b ⟨t.val, by omega⟩ = Fin.snoc (α := fun _ => Bool) s b ⟨t.val + 1, by omega⟩).card =
        ((Finset.univ.filter fun t : Fin (m + 1) =>
          t.val < m ∧ Fin.snoc (α := fun _ => Bool) s b ⟨t.val, by omega⟩ = Fin.snoc (α := fun _ => Bool) s b ⟨t.val + 1, by omega⟩).card) +
        ((Finset.univ.filter fun t : Fin (m + 1) =>
          t.val = m ∧ Fin.snoc (α := fun _ => Bool) s b ⟨t.val, by omega⟩ = Fin.snoc (α := fun _ => Bool) s b ⟨t.val + 1, by omega⟩).card) := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        have := t.isLt; constructor
        · intro h; rcases lt_or_eq_of_le (Nat.le_of_lt_succ this) with hlt | heq
          · exact Or.inl ⟨hlt, h⟩
          · exact Or.inr ⟨heq, h⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · rw [Finset.disjoint_left]; intro t h1 h2
        have := (Finset.mem_filter.mp h1).2.1
        have := (Finset.mem_filter.mp h2).2.1
        omega
    rw [hsplit]
    congr 1
    · apply Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2.1⟩)
      · intro t ht
        have ⟨hlt, heq⟩ := (Finset.mem_filter.mp ht).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (⟨t.val, by omega⟩ : Fin (m + 2)) = (⟨t.val, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        have h2 : (⟨t.val + 1, by omega⟩ : Fin (m + 2)) = (⟨t.val + 1, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc] at heq
        exact heq
      · intro t₁ _ t₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro t ht
        refine ⟨⟨t.val, by omega⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (⟨t.val, by omega⟩ : Fin (m + 2)) = (⟨t.val, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        have h2 : (⟨t.val + 1, by omega⟩ : Fin (m + 2)) = (⟨t.val + 1, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ⟨t.isLt, (Finset.mem_filter.mp ht).2⟩
    · by_cases heq : s ⟨m, by omega⟩ = b
      · rw [ite_eq_left heq]
        have hsing : (Finset.univ.filter fun t : Fin (m + 1) =>
            t.val = m ∧ Fin.snoc (α := fun _ => Bool) s b ⟨t.val, by omega⟩ = Fin.snoc (α := fun _ => Bool) s b ⟨t.val + 1, by omega⟩) = {Fin.last m} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.val_last]
          constructor
          · exact And.left
          · intro h; refine ⟨h, ?_⟩
            have h1 : (⟨t.val, by omega⟩ : Fin (m + 2)) = (⟨m, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext h
            have h2 : (⟨t.val + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp [h])
            rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]; exact heq
        rw [hsing, Finset.card_singleton]
      · rw [ite_eq_right heq]
        have hemp : (Finset.univ.filter fun t : Fin (m + 1) =>
            t.val = m ∧ Fin.snoc (α := fun _ => Bool) s b ⟨t.val, by omega⟩ = Fin.snoc (α := fun _ => Bool) s b ⟨t.val + 1, by omega⟩) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro h h2
          have h1 : (⟨t.val, by omega⟩ : Fin (m + 2)) = (⟨m, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext h
          have h3 : (⟨t.val + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp [h])
          rw [h1, h3, Fin.snoc_castSucc, Fin.snoc_last] at h2
          exact heq h2
        rw [hemp, Finset.card_empty]

/-- Refined expected run-count bound:
`meanRuns hε hε' s ≤ 1 + N * (1 - ε) - (1 - ε)^2 * sameSpeakerAdj s`. -/
theorem refined_run_bound {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (s : Fin N → Bool) :
    meanRuns (hε := hε) (hε' := hε') s ≤ 1 + (N : ℝ) * (1 - ε) - (1 - ε) ^ 2 * (sameSpeakerAdj s : ℝ) := by
  have hlast_abs : ∀ {n : ℕ} (s : Fin n → Bool), |meanLast (hε := hε) (hε' := hε') s| ≤ 1 - ε ^ n := by
    intro n; induction n with
    | zero => intro s; rw [meanLast_zero]; simp
    | succ n ih =>
      intro s
      rw [← Fin.snoc_init_self s, meanLast_snoc]
      have hsp : |speakerSign (s (Fin.last n))| = 1 := by
        cases s (Fin.last n) <;> simp [speakerSign]
      have h1 := ih (Fin.init s)
      calc |ε * meanLast (hε := hε) (hε' := hε') (Fin.init s) + (1 - ε) * speakerSign (s (Fin.last n))|
          ≤ |ε * meanLast (hε := hε) (hε' := hε') (Fin.init s)| + |(1 - ε) * speakerSign (s (Fin.last n))| := abs_add_le _ _
        _ = ε * |meanLast (hε := hε) (hε' := hε') (Fin.init s)| + (1 - ε) * 1 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg (sub_nonneg.mpr hε'), hsp]
        _ ≤ ε * (1 - ε ^ n) + (1 - ε) := by nlinarith
        _ = 1 - ε ^ (n + 1) := by rw [pow_succ']; ring
  induction N with
  | zero =>
    rw [meanRuns_zero]; simp [sameSpeakerAdj]
  | succ N ih =>
    rw [← Fin.snoc_init_self s, meanRuns_snoc, sameSpeakerAdj_snoc]
    have hih := ih (Fin.init s)
    set b := s (Fin.last N)
    have hsign_sq : speakerSign b * speakerSign b = 1 := by cases b <;> simp [speakerSign]
    have hsign_abs : |speakerSign b| = 1 := by cases b <;> simp [speakerSign]
    have hge0 : 0 ≤ (1 - ε ^ N + speakerSign b * meanLast (hε := hε) (hε' := hε') (Fin.init s)) / 2 := by
      have h1 := hlast_abs (Fin.init s)
      have h2 : |speakerSign b * meanLast (hε := hε) (hε' := hε') (Fin.init s)| ≤ 1 - ε ^ N := by
        rw [abs_mul, hsign_abs, one_mul]; exact h1
      linarith [(abs_le.mp h2).1]
    cases N with
    | zero =>
      simp only [lt_self_iff_false, ↓reduceDIte, add_zero, Nat.cast_zero, Nat.cast_one] at hih ⊢
      nlinarith [hge0, hε']
    | succ m =>
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases heq : (Fin.init s) ⟨m, by omega⟩ = b
      · rw [if_pos heq]
        have hlast_eq : (Fin.init s) (Fin.last m) = b := heq
        have hml : meanLast (hε := hε) (hε' := hε') (Fin.init s) =
            ε * meanLast (hε := hε) (hε' := hε') (Fin.init (Fin.init s)) + (1 - ε) * speakerSign b := by
          conv_lhs => rw [← Fin.snoc_init_self (Fin.init s)]
          rw [meanLast_snoc, hlast_eq]
        have h2 := hlast_abs (Fin.init (Fin.init s))
        have h3 : |speakerSign b * meanLast (hε := hε) (hε' := hε') (Fin.init (Fin.init s))| ≤ 1 - ε ^ m := by
          rw [abs_mul, hsign_abs, one_mul]; exact h2
        have hprod : speakerSign b * meanLast (hε := hε) (hε' := hε') (Fin.init s) ≥ (1 - ε) - ε * (1 - ε ^ m) := by
          rw [hml]
          have h1 : speakerSign b * (ε * meanLast (hε := hε) (hε' := hε') (Fin.init (Fin.init s)) + (1 - ε) * speakerSign b) =
              ε * (speakerSign b * meanLast (hε := hε) (hε' := hε') (Fin.init (Fin.init s))) + (1 - ε) * (speakerSign b * speakerSign b) := by ring
          rw [h1, hsign_sq, mul_one]
          nlinarith [(abs_le.mp h3).1]
        have hhalf : 1 - ε ≤ (1 - ε ^ (m + 1) + speakerSign b * meanLast (hε := hε) (hε' := hε') (Fin.init s)) / 2 := by
          have hpow : ε ^ (m + 1) = ε * ε ^ m := pow_succ' ε m
          linarith
        push_cast at hih ⊢
        nlinarith [hih, hhalf, hε']
      · rw [if_neg heq]
        push_cast at hih ⊢
        nlinarith [hih, hge0, hε']

/-- Elementary numeric check for Lemma 4: at `η₁ = 0.1786`,
`κ₁ := (η₁ / (1 - η₁)) * ((1 - binaryEntropy η₁) / 2) > 0.0328` and `(1 + κ₁) / (0.81 * κ₁) < 40`. -/
theorem rigidity_kappa1_bound :
    let η₁ : ℝ := 0.1786
    let κ₁ : ℝ := (η₁ / (1 - η₁)) * ((1 - binaryEntropy η₁) / 2)
    (0.0328 : ℝ) < κ₁ ∧ (1 + κ₁) / (0.81 * κ₁) < 40 := by
  intro η₁ κ₁
  -- Upper bound `binaryEntropy 0.1786 < 0.698` via `log(x) ≥ 1 - 1/x` on `√(8 * 0.1786)` and `√(0.8214)`!
  have hlog_ge : ∀ x : ℝ, 0 < x → 1 - 1 / x ≤ Real.log x := by
    intro x hx
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    rw [one_div]; linarith
  have hlog2_lo : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hln_p : (-1.7533 : ℝ) < Real.log (0.1786 : ℝ) := by
    -- `8 * 0.1786 = 1.4288 > 1.195^2 = 1.428025`
    have h1 : (1.195 : ℝ) ^ 2 < 8 * (0.1786 : ℝ) := by norm_num
    have h2 : Real.log ((1.195 : ℝ) ^ 2) < Real.log (8 * (0.1786 : ℝ)) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h2
    have h3 : 1 - 1 / (1.195 : ℝ) ≤ Real.log (1.195 : ℝ) := hlog_ge 1.195 (by norm_num)
    push_cast at h2
    linarith
  have hln_q : (-0.2076 : ℝ) < Real.log (1 - (0.1786 : ℝ)) := by
    -- `1 - 0.1786 = 0.8214 > 0.906^2 = 0.820836`
    have h1 : (0.906 : ℝ) ^ 2 < 1 - (0.1786 : ℝ) := by norm_num
    have h2 : Real.log ((0.906 : ℝ) ^ 2) < Real.log (1 - (0.1786 : ℝ)) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : 1 - 1 / (0.906 : ℝ) ≤ Real.log (0.906 : ℝ) := hlog_ge 0.906 (by norm_num)
    push_cast at h2
    linarith
  have hH_lt : binaryEntropy (0.1786 : ℝ) < 0.698 := by
    unfold binaryEntropy negPLogP log2
    have h1 : ¬ (0.1786 : ℝ) ≤ 0 := by norm_num
    have h2 : ¬ (1 - (0.1786 : ℝ)) ≤ 0 := by norm_num
    simp only [h1, h2, ↓reduceIte]
    have hnum : -((0.1786 : ℝ) * Real.log 0.1786) + -((1 - (0.1786 : ℝ)) * Real.log (1 - 0.1786)) < 0.4838 := by
      nlinarith
    have hcomb : -((0.1786 : ℝ) * (Real.log 0.1786 / Real.log 2)) +
        -((1 - (0.1786 : ℝ)) * (Real.log (1 - 0.1786) / Real.log 2)) =
        (-((0.1786 : ℝ) * Real.log 0.1786) + -((1 - (0.1786 : ℝ)) * Real.log (1 - 0.1786))) / Real.log 2 := by
      ring
    have hlt : (-((0.1786 : ℝ) * Real.log 0.1786) + -((1 - (0.1786 : ℝ)) * Real.log (1 - 0.1786))) / Real.log 2 < 0.698 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]; linarith
    linarith
  have hκ : (0.0328 : ℝ) < κ₁ := by
    dsimp [κ₁, η₁]
    nlinarith [hH_lt]
  refine ⟨hκ, ?_⟩
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 0.81 * κ₁)]
  linarith

/-! #### Lemma 5 Part 1 (`eq:elem-ent`): Elementary entropy lower bound `H(W) ≥ q_W, φ(q_W)` -/

/-- Auxiliary function `φ(q) = q * log_2(1/q)` for `q ∈ [0, 1/e]`, and `1 / (e * ln 2)` for `q > 1/e`. -/
noncomputable def phiEnt (q : ℝ) : ℝ :=
  if q ≤ 0 then 0
  else if q ≤ (Real.exp 1)⁻¹ then q * Real.logb 2 (1 / q)
  else 1 / (Real.exp 1 * Real.log 2)

/-- `phiEnt` is monotone non-decreasing on `[0, 1]`. -/
theorem phiEnt_mono {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hle : q₁ ≤ q₂) :
    phiEnt q₁ ≤ phiEnt q₂ := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv_nn : ∀ x ∈ Ioo (0 : ℝ) (Real.exp 1)⁻¹,
      HasDerivAt (fun t : ℝ => t * Real.logb 2 (1 / t)) ((-Real.log x - 1) / Real.log 2) x ∧
      0 ≤ (-Real.log x - 1) / Real.log 2 := by
    intro x ⟨hx0, hx1⟩
    have h1 : HasDerivAt (fun t : ℝ => -t * Real.log t / Real.log 2) ((-Real.log x - 1) / Real.log 2) x := by
      have ha : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have hb : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
      have hc := (ha.mul hb).div_const (Real.log 2)
      convert hc using 1
      field_simp [hx0.ne', hlog2.ne']; ring
    have heq : (fun t : ℝ => t * Real.logb 2 (1 / t)) =ᶠ[𝓝 x] (fun t : ℝ => -t * Real.log t / Real.log 2) := by
      filter_upwards [eventually_gt_nhds hx0] with t ht
      rw [Real.logb, one_div, Real.log_inv]; ring
    refine ⟨h1.congr_of_eventuallyEq heq, ?_⟩
    apply div_nonneg _ hlog2.le
    have hlt : Real.log x < Real.log (Real.exp 1)⁻¹ := Real.log_lt_log hx0 hx1
    rw [Real.log_inv, Real.log_exp] at hlt
    linarith
  have hcont : ContinuousOn (fun t : ℝ => t * Real.logb 2 (1 / t)) (Icc 0 (Real.exp 1)⁻¹) := by
    have h1 : ContinuousOn (fun t : ℝ => -(t * Real.log t) / Real.log 2) (Icc 0 (Real.exp 1)⁻¹) :=
      (Real.continuous_mul_log.continuousOn.neg).div_const _
    refine h1.congr fun t ht => ?_
    by_cases ht0 : t = 0
    · simp [ht0]
    · rw [Real.logb, one_div, Real.log_inv]; ring
  have hmono_Icc : MonotoneOn (fun t : ℝ => t * Real.logb 2 (1 / t)) (Icc 0 (Real.exp 1)⁻¹) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp 1)⁻¹) hcont
      (fun x hx => by rw [interior_Icc] at hx; exact (hderiv_nn x hx).1.differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; rw [(hderiv_nn x hx).1.deriv]; exact (hderiv_nn x hx).2)
  have hval_e : (Real.exp 1)⁻¹ * Real.logb 2 (1 / (Real.exp 1)⁻¹) = 1 / (Real.exp 1 * Real.log 2) := by
    rw [one_div, inv_inv, Real.logb, Real.log_exp]; field_simp [he_pos.ne', hlog2.ne']
  unfold phiEnt
  by_cases h1 : q₁ ≤ 0
  · have hq10 : q₁ = 0 := le_antisymm h1 hq₁
    simp only [h1, ↓reduceIte]
    split_ifs with h2 h3
    · exact le_rfl
    · have hq2_pos : 0 < q₂ := not_le.mp h2
      have hge1 : 1 ≤ 1 / q₂ := by
        rw [le_div_iff₀ hq2_pos, one_mul]
        exact h3.trans (by rw [inv_le_one_iff₀]; exact Or.inr (Real.one_le_exp (by norm_num)))
      exact mul_nonneg hq2_pos.le (Real.logb_nonneg (by norm_num) hge1)
    · positivity
  · have hq1_pos : 0 < q₁ := not_le.mp h1
    have h2 : ¬ q₂ ≤ 0 := by linarith
    simp only [h1, h2, ↓reduceIte]
    by_cases he1 : q₁ ≤ (Real.exp 1)⁻¹ <;> by_cases he2 : q₂ ≤ (Real.exp 1)⁻¹
    · simp only [he1, he2, ↓reduceIte]
      exact hmono_Icc ⟨hq₁, he1⟩ ⟨by linarith, he2⟩ hle
    · simp only [he1, he2, ↓reduceIte, ← hval_e]
      exact hmono_Icc ⟨hq₁, he1⟩ ⟨by positivity, le_rfl⟩ he1
    · exfalso; linarith
    · simp only [he1, he2, ↓reduceIte, le_rfl]

/-- **Lemma 5 (Part 1, `eq:elem-ent`):** For any discrete distribution `P` on a nonempty finite type `α`
and any element `w0 : α`, letting `q := 1 - P.pmf w0` (in particular for `w0 = argmax P.pmf`),
`q ≤ shannonEntropy P` and `phiEnt q ≤ shannonEntropy P`! -/
theorem elem_entropy_phi_bound {α : Type*} [Fintype α] (P : ProbDist α)
    (w0 : α) (hmax : ∀ w : α, P.pmf w ≤ P.pmf w0) :
    let q := 1 - P.pmf w0
    q ≤ shannonEntropy P ∧ phiEnt q ≤ shannonEntropy P := by
  intro q
  have hp0_nn : 0 ≤ P.pmf w0 := ProbDist.nonneg P w0
  have hp0_le1 : P.pmf w0 ≤ 1 := by
    have hsum := P.sum_one
    have hle := Finset.single_le_sum (f := P.pmf) (fun a _ => ProbDist.nonneg P a) (Finset.mem_univ w0)
    linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  -- Case 1: `q ≤ 1 / 2`: map `w ↦ decide (w = w0)` gives `H(P) ≥ binaryEntropy q`!
  by_cases hhalf : q ≤ 1 / 2
  · have hH_ge_bin : binaryEntropy q ≤ shannonEntropy P := by
      have hmap := Bridge.shannonEntropy_map_le (fun w : α => decide (w = w0)) P
      rw [shannonEntropy_bool] at hmap
      have hpmf : (P.map fun w : α => decide (w = w0)).pmf true = P.pmf w0 := by
        simp only [ProbDist.map]
        rw [Finset.sum_eq_single w0]
        · simp
        · intro w _ hne; simp [hne]
        · simp
      rw [hpmf, ← binaryEntropy_symm] at hmap
      simpa [q] using hmap
    -- On `[0, 1/2]`: `binaryEntropy q ≥ 2*q ≥ q` (by concavity of `binaryEntropy` between `0` and `1/2`!)
    have hbin_ge_q : q ≤ binaryEntropy q := by
      have h2q : 2 * q ≤ binaryEntropy q := by
        -- `binaryEntropy (2*q * (1/2) + (1 - 2*q) * 0) ≥ 2*q * binaryEntropy (1/2) + (1 - 2*q) * binaryEntropy 0 = 2*q`!
        have hconc := binaryEntropy_concaveOn.2
          (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
          (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
          (show (0 : ℝ) ≤ 2 * q by linarith) (show (0 : ℝ) ≤ 1 - 2 * q by linarith) (by ring)
        simp only [smul_eq_mul, binaryEntropy_half, binaryEntropy_zero] at hconc
        have harg : 2 * q * (1 / 2 : ℝ) + (1 - 2 * q) * 0 = q := by ring
        rw [harg] at hconc; linarith
      linarith
    have hbin_ge_phi : phiEnt q ≤ binaryEntropy q := by
      unfold phiEnt
      by_cases hq_le0 : q ≤ 0
      · simp only [hq_le0, ↓reduceIte]; exact binaryEntropy_nonneg hq0 hq1
      · have hq_pos : 0 < q := not_le.mp hq_le0
        simp only [hq_le0, ↓reduceIte]
        by_cases hqe : q ≤ (Real.exp 1)⁻¹
        · simp only [hqe, ↓reduceIte]
          -- `binaryEntropy q = -q log_2 q - (1 - q) log_2 (1 - q) ≥ -q log_2 q = q log_2 (1/q)`!
          have h1q_pos : 0 < 1 - q := by linarith
          have h1q_le1 : 1 - q ≤ 1 := by linarith
          have hlog_nonpos : Real.logb 2 (1 - q) ≤ 0 := Real.logb_nonpos (by norm_num) h1q_pos.le h1q_le1
          unfold binaryEntropy negPLogP
          have hq_not : ¬ q ≤ 0 := hq_le0
          have h1q_not : ¬ 1 - q ≤ 0 := not_le.mpr h1q_pos
          simp only [hq_not, h1q_not, ↓reduceIte]
          have h1 : -(q * log2 q) = q * Real.logb 2 (1 / q) := by
            unfold log2; rw [Real.logb, one_div, Real.log_inv]; ring
          have h2 : 0 ≤ -((1 - q) * log2 (1 - q)) := by
            unfold log2; rw [← Real.logb]; nlinarith
          linarith
        · simp only [hqe, ↓reduceIte]
          -- `q > 1/e`, so `binaryEntropy q ≥ binaryEntropy (1/e) ≥ (1/e) * log_2 e = 1 / (e * ln 2)`!
          have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
          have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he_inv_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
            rw [inv_lt_comm₀ he_pos (by norm_num)]; linarith
          have hmono := binaryEntropy_strictMonoOn.monotoneOn ⟨by positivity, he_inv_lt.le⟩ ⟨hq0, hhalf⟩ (le_of_not_ge hqe)
          refine le_trans ?_ hmono
          unfold binaryEntropy negPLogP
          have he1 : ¬ (Real.exp 1)⁻¹ ≤ 0 := not_le.mpr (by positivity)
          have he2 : ¬ 1 - (Real.exp 1)⁻¹ ≤ 0 := not_le.mpr (by linarith)
          simp only [he1, he2, ↓reduceIte]
          have h1 : -((Real.exp 1)⁻¹ * log2 (Real.exp 1)⁻¹) = 1 / (Real.exp 1 * Real.log 2) := by
            unfold log2; rw [Real.log_inv, Real.log_exp]
            field_simp [he_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
          have h2 : 0 ≤ -((1 - (Real.exp 1)⁻¹) * log2 (1 - (Real.exp 1)⁻¹)) := by
            unfold log2; rw [← Real.logb]
            have := Real.logb_nonpos (b := 2) (by norm_num) (by linarith : (0 : ℝ) ≤ 1 - (Real.exp 1)⁻¹)
              (by linarith [inv_pos.mpr he_pos] : 1 - (Real.exp 1)⁻¹ ≤ 1)
            nlinarith
          linarith
    exact ⟨hbin_ge_q.trans hH_ge_bin, hbin_ge_phi.trans hH_ge_bin⟩
  · -- Case 2: `q > 1 / 2`: every `P.pmf w ≤ P.pmf w0 = 1 - q < 1 / 2`, so `H(P) ≥ 1 ≥ max(q, φ(q))`!
    push_neg at hhalf
    have hH_ge1 : 1 ≤ shannonEntropy P := by
      unfold shannonEntropy
      have hterm : ∀ w : α, P.pmf w ≤ negPLogP (P.pmf w) := by
        intro w
        by_cases hw0 : P.pmf w ≤ 0
        · have : P.pmf w = 0 := le_antisymm hw0 (ProbDist.nonneg P w)
          simp [negPLogP, this]
        · have hw_pos : 0 < P.pmf w := not_le.mp hw0
          have hw_lt : P.pmf w < 1 / 2 := lt_of_le_of_lt (hmax w) (by dsimp [q] at hhalf; linarith)
          simp only [negPLogP, hw0, ↓reduceIte]
          have hlog : log2 (P.pmf w) ≤ -1 := by
            unfold log2
            have h1 : Real.log (P.pmf w) ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log hw_pos hw_lt.le
            rw [one_div, Real.log_inv] at h1
            have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            rw [div_le_iff₀ hlog2]; linarith
          nlinarith
      calc (1 : ℝ) = ∑ w : α, P.pmf w := P.sum_one.symm
        _ ≤ ∑ w : α, negPLogP (P.pmf w) := Finset.sum_le_sum fun w _ => hterm w
    have hphi_le1 : phiEnt q ≤ 1 := by
      have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hmax_phi : phiEnt q ≤ 1 / (Real.exp 1 * Real.log 2) := by
        have hle := phiEnt_mono hq0 hq1
        refine hle.trans ?_
        unfold phiEnt
        have h1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
        have h2 : ¬ (1 : ℝ) ≤ (Real.exp 1)⁻¹ := by
          rw [not_le, inv_lt_one_iff₀]; exact Or.inr (by linarith)
        simp [h1, h2]
      refine hmax_phi.trans ?_
      rw [div_le_one (by positivity)]; nlinarith
    exact ⟨hq1.trans hH_ge1, hphi_le1.trans hH_ge1⟩

/-! #### Joint law on `(X, Y, E)` and Lemma 3 (`lem:budgets`) -/

/-- Joint law `(X, Y, E)` with `(X, Y) ~ treeLaw T` independent of `E ~ Bern(ε)^N`. -/
noncomputable def jointLaw (T N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ProbDist ((TreeInput T 0 × TreeInput T 1) × (Fin N → Bool)) :=
  (treeLaw T).prod (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N)

/-- Set of Alice slots `{t : s t = false}`. -/
def aliceSlots {N : ℕ} (s : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun t => s t = false

/-- Set of Bob slots `{t : s t = true}`. -/
def bobSlots {N : ℕ} (s : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun t => s t = true

theorem card_aliceSlots_add_bobSlots {N : ℕ} (s : Fin N → Bool) :
    (aliceSlots s).card + (bobSlots s).card = N := by
  have hdisj : Disjoint (aliceSlots s) (bobSlots s) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [aliceSlots, bobSlots, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; exact Bool.noConfusion h2
  have hunion : aliceSlots s ∪ bobSlots s = Finset.univ := by
    ext t; simp only [aliceSlots, bobSlots, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases s t <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Alice's received sequence `Y_A` (on Bob's slots; `none` on Alice's slots). -/
def heardAlice {T N : ℕ} (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool)) : Fin N → Option Bool :=
  heard strat.schedule false le_rfl (strat.run xye.1.1 xye.1.2 xye.2 N le_rfl)

/-- Bob's received sequence `Y_B` (on Alice's slots; `none` on Bob's slots). -/
def heardBob {T N : ℕ} (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool)) : Fin N → Option Bool :=
  heard strat.schedule true le_rfl (strat.run xye.1.1 xye.1.2 xye.2 N le_rfl)

/-- Erasure pattern restricted to a subset `S ⊆ Fin N`. -/
def erasuresOn {N : ℕ} (S : Finset (Fin N)) (e : Fin N → Bool) : {t : Fin N // t ∈ S} → Bool :=
  fun t => e t.1

/-- Average error of a deterministic strategy `strat` under `jointLaw T N ε`. -/
noncomputable def avgTreeError {T N : ℕ} (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) : ℝ :=
  distExpect (jointLaw T N ε hε hε') (fun xye =>
    if strat.outputs xye.1.1 xye.1.2 xye.2 =
       ((treeProtocol T).transcript xye.1.1 xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2)
    then (0 : ℝ) else 1)

theorem distExpect_jointLaw_eq_maskExpect {T N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (f : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) → ℝ) :
    distExpect (jointLaw T N ε hε hε') f =
      maskExpect ε hε hε' (fun e => distExpect (treeLaw T) (fun xy => f (xy, e))) := by
  unfold distExpect jointLaw maskExpect ProbDist.prod
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro xy _
  ring

/-- Conditional entropy `H(X | Z) = H(X, Z) - H(Z)` is invariant under adding/removing a deterministic function of `Z`. -/
private theorem condEntropy_add_det_cond {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : β → γ) :
    condEntropy (P.map fun ab => (ab.1, (ab.2, f ab.2))) = condEntropy P := by
  have h1 := condEntropy_pair (P.map fun ab => (ab.1, (f ab.2, ab.2)))
  have h2 := condEntropy_pair (P.map fun ab => (f ab.2, (ab.1, ab.2)))
  have hdet1 : condEntropy (P.map fun ab => (f ab.2, ab.2)) = 0 := by
    have h := condEntropy_det_zero P.snd f
    have hsnd : P.snd = P.map Prod.snd := by
      apply probDist_eq_of_pmf'; intro b; simp [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type]
    rw [hsnd, probDist_map_map] at h; exact h
  have hdet2 : condEntropy (P.map fun ab => (f ab.2, (ab.1, ab.2))) = 0 := by
    simpa [probDist_map_map] using condEntropy_det_zero P (fun ab => f ab.2)
  have hswap_fst := condEntropy_map_equiv_fst (P.map fun ab => ((ab.1, f ab.2), ab.2)) (Equiv.prodComm α γ)
  have hswap_snd := condEntropy_map_equiv_snd (P.map fun ab => (ab.1, (f ab.2, ab.2))) (Equiv.prodComm γ β)
  simp_rw [probDist_map_map] at h1 h2 hswap_fst hswap_snd
  dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at h1 h2 hswap_fst hswap_snd
  have hPid : P.map (fun ab => (ab.1, ab.2)) = P := probDist_map_id P
  rw [hPid] at h2
  linarith

/-- Conditional entropy `H(X | Z) = H(X, Y | Z) - H(Y | X, Z)` (rearranged chain rule). -/
private theorem condEntropy_fst_le_pair {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist ((α × β) × γ)) :
    condEntropy (P.map fun p => (p.1.1, p.2)) ≤ condEntropy P := by
  have hpair := condEntropy_pair (P.map fun p => (p.1.2, (p.1.1, p.2)))
  have hswap := condEntropy_map_equiv_fst P (Equiv.prodComm α β)
  simp_rw [probDist_map_map] at hpair hswap
  dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hpair hswap
  have hpair' : condEntropy (P.map fun p => ((p.1.2, p.1.1), p.2)) = condEntropy P := hswap
  have hnn : 0 ≤ condEntropy (P.map fun p => (p.1.2, (p.1.1, p.2))) := Bridge.condEntropy_nonneg _
  linarith

/-- Exact chain rule for `condEntropy` on a `Fin n → α` tuple:
`H(Z_0, ..., Z_{n-1} | C) = ∑_{i : Fin n} H(Z_i | C, Z_{<i})`. -/
theorem condEntropy_fin_chain_rule {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist ((Fin n → α) × β)) :
    condEntropy P =
      ∑ i : Fin n, condEntropy (P.map fun zb => (zb.1 i, (zb.2, fun j : Fin i.val => zb.1 ⟨j.val, lt_trans j.isLt i.isLt⟩))) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hdet := condEntropy_det_zero P.snd (fun _ : β => (Fin.elim0 : Fin 0 → α))
    have hPeq : P = P.snd.map (fun b => (Fin.elim0, b)) := by
      apply probDist_eq_of_pmf'; intro ⟨f, b⟩
      have hf : f = Fin.elim0 := funext fun i => i.elim0
      subst hf
      simp only [ProbDist.map, ProbDist.snd]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        symm
        rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → α)]
        · intro f' _ hne; exact absurd (funext fun i => i.elim0) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hne; simp [hne]
      · simp
    rw [hPeq]; exact hdet
  | succ m ih =>
    let eqv : (Fin (m + 1) → α) ≃ α × (Fin m → α) :=
      { toFun := fun f => (f (Fin.last m), fun j => f j.castSucc)
        invFun := fun p => Fin.lastCases p.1 p.2
        left_inv := fun f => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, g⟩ => by ext <;> simp }
    have heqv := condEntropy_map_equiv_fst P eqv
    have hpair := condEntropy_pair (P.map fun zb => (zb.1 (Fin.last m), ((fun j : Fin m => zb.1 j.castSucc), zb.2)))
    simp_rw [probDist_map_map] at hpair
    dsimp only [Function.comp_def] at hpair
    have heq_main : condEntropy P =
        condEntropy (P.map fun zb => ((fun j : Fin m => zb.1 j.castSucc), zb.2)) +
        condEntropy (P.map fun zb => (zb.1 (Fin.last m), ((fun j : Fin m => zb.1 j.castSucc), zb.2))) := by
      rw [← heqv]; exact hpair
    rw [heq_main, ih (P.map fun zb => ((fun j : Fin m => zb.1 j.castSucc), zb.2)), Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      simp only [probDist_map_map, Function.comp_def, Fin.coe_castSucc]
      rfl
    · have hsw := condEntropy_map_equiv_snd
        (P.map fun zb => (zb.1 (Fin.last m), ((fun j : Fin m => zb.1 j.castSucc), zb.2)))
        (Equiv.prodComm (Fin m → α) β)
      rw [probDist_map_map] at hsw
      exact hsw.symm

/-- Conditional entropy of `Option Bool` given a condition that determines whether it is `none`,
bounded by `Pr[val ≠ none]`. -/
theorem condEntropy_optionBool_le_prob_some {α : Type*} [Fintype α]
    (P : ProbDist (Option Bool × α))
    (isNone : α → Bool)
    (hdet : ∀ x a, P.pmf (x, a) > 0 → (x = none ↔ isNone a = true)) :
    condEntropy P ≤ distExpect P (fun xa => if isNone xa.2 = true then (0 : ℝ) else 1) := by
  rw [condEntropy_eq_expect]
  have hexp : distExpect P (fun xa => if isNone xa.2 = true then (0 : ℝ) else 1) =
      distExpect P.snd (fun a => if isNone a = true then (0 : ℝ) else 1) := by
    unfold distExpect ProbDist.snd
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
  rw [hexp]
  apply distExpect_mono_supp; intro a ha
  by_cases hn : isNone a = true
  · simp only [hn, ↓reduceIte]
    have h1 : (condDist P a).pmf none = 1 := by
      have hsum := (condDist P a).sum_one
      rw [Finset.sum_eq_single none] at hsum
      · exact hsum
      · intro x _ hne
        rw [condDist_pmf P ha]
        have hp0 : P.pmf (x, a) = 0 := by
          by_contra hnz
          have hpos : 0 < P.pmf (x, a) := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hnz)
          exact hne ((hdet x a hpos).mpr hn)
        simp [hp0]
      · simp
    unfold shannonEntropy
    rw [Finset.sum_eq_single none]
    · simp [negPLogP, log2, h1]
    · intro x _ hne
      have h0 : (condDist P a).pmf x = 0 := by
        rw [condDist_pmf P ha]
        have hp0 : P.pmf (x, a) = 0 := by
          by_contra hnz
          have hpos : 0 < P.pmf (x, a) := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hnz)
          exact hne ((hdet x a hpos).mpr hn)
        simp [hp0]
      simp [negPLogP, h0]
    · simp
  · simp only [hn, ↓reduceIte]
    have hnone0 : (condDist P a).pmf none = 0 := by
      rw [condDist_pmf P ha]
      have hp0 : P.pmf (none, a) = 0 := by
        by_contra hnz
        have hpos : 0 < P.pmf (none, a) := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hnz)
        exact hn ((hdet none a hpos).mp rfl)
      simp [hp0]
    -- Support is `⊆ {some false, some true}`, so entropy equals `binaryEntropy p ≤ 1`!
    have hsum := (condDist P a).sum_one
    have hopt : ∑ x : Option Bool, (condDist P a).pmf x =
        (condDist P a).pmf none + (condDist P a).pmf (some false) + (condDist P a).pmf (some true) := by
      rw [Fintype.sum_option, Fintype.sum_bool]; ring
    rw [hopt, hnone0, zero_add] at hsum
    have hsh : shannonEntropy (condDist P a) = binaryEntropy ((condDist P a).pmf (some true)) := by
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_option, Fintype.sum_bool, hnone0]
      simp only [negPLogP, le_refl, ↓reduceIte, zero_add]
      have hsf : (condDist P a).pmf (some false) = 1 - (condDist P a).pmf (some true) := by linarith
      rw [hsf, add_comm]
    rw [hsh]
    exact binaryEntropy_le_one (ProbDist.nonneg _ _) (by linarith [ProbDist.nonneg (condDist P a) (some false)])

theorem maskExpect_single_erased {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (t : Fin N) :
    maskExpect ε hε hε' (fun e : Fin N → Bool => if e t = true then (1 : ℝ) else 0) = ε := by
  unfold maskExpect
  let P := ProbDist.bernoulli ε hε hε'
  let eqv : (Fin N → Bool) ≃ Bool × ({i : Fin N // i ≠ t} → Bool) :=
    { toFun := fun e => (e t, fun i => e i.1)
      invFun := fun p i => if h : i = t then p.1 else p.2 ⟨i, h⟩
      left_inv := fun e => by funext i; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
      right_inv := fun ⟨b, f⟩ => by
        refine Prod.ext (by simp) (funext fun i => ?_); dsimp only; rw [dif_neg i.2] }
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  have hpmf : ∀ b (f : {i : Fin N // i ≠ t} → Bool),
      (Bridge.iidDist P N).pmf (eqv.symm (b, f)) = P.pmf b * ∏ i : {i : Fin N // i ≠ t}, P.pmf (f i) := by
    intro b f; unfold Bridge.iidDist; dsimp only
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin N => i = t)]
    congr 1
    · rw [Finset.prod_eq_single (⟨t, rfl⟩ : {i : Fin N // i = t})]
      · simp [eqv]
      · intro j _ hne; exact absurd (Subtype.ext j.2) hne
      · intro h; simp at h; exact absurd (Unique.eq_default _) h
    · apply Finset.prod_congr rfl; intro i _; simp [eqv, i.2]
  have hsum_rest : ∑ f : {i : Fin N // i ≠ t} → Bool, ∏ i : {i : Fin N // i ≠ t}, P.pmf (f i) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => P.sum_one
  rw [Fintype.sum_bool]
  have htrue : ∑ f : {i : Fin N // i ≠ t} → Bool,
      (Bridge.iidDist P N).pmf (eqv.symm (true, f)) * (if eqv.symm (true, f) t = true then (1 : ℝ) else 0) = ε := by
    have : ∀ f, (Bridge.iidDist P N).pmf (eqv.symm (true, f)) * (if eqv.symm (true, f) t = true then (1 : ℝ) else 0) =
        ε * ∏ i : {i : Fin N // i ≠ t}, P.pmf (f i) := by
      intro f; rw [hpmf]; simp [eqv, P, ProbDist.bernoulli]
    simp_rw [this, ← Finset.mul_sum, hsum_rest, mul_one]
  have hfalse : ∑ f : {i : Fin N // i ≠ t} → Bool,
      (Bridge.iidDist P N).pmf (eqv.symm (false, f)) * (if eqv.symm (false, f) t = true then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro f _; simp [eqv]
  rw [htrue, hfalse, add_zero]

theorem condEntropy_drop_indep {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (Q : ProbDist γ) :
    condEntropy ((P.prod Q).map fun p => (p.1.1, (p.1.2, p.2))) = condEntropy P := by
  unfold condEntropy
  have h1 : shannonEntropy ((P.prod Q).map fun p => (p.1.1, (p.1.2, p.2))) = shannonEntropy P + shannonEntropy Q := by
    have heqv := Bridge.shannonEntropy_map_equiv (Equiv.prodAssoc α β γ) (P.prod Q)
    change shannonEntropy ((P.prod Q).map fun p => (p.1.1, (p.1.2, p.2))) = shannonEntropy (P.prod Q) at heqv
    have hsh := Bridge.shannonEntropy_prod P Q
    linarith
  have h2 : shannonEntropy (((P.prod Q).map fun p => (p.1.1, (p.1.2, p.2))).snd) = shannonEntropy P.snd + shannonEntropy Q := by
    have hsnd : ((P.prod Q).map fun p => (p.1.1, (p.1.2, p.2))).snd = P.snd.prod Q := by
      apply probDist_eq_of_pmf'; intro ⟨b, c⟩
      simp only [ProbDist.snd, ProbDist.map, ProbDist.prod]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (a, b)]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hne; simp [hne]
        · simp
      · intro ab _ hne; apply Finset.sum_eq_zero; intro c' _
        have : ¬ (ab.1 = a ∧ ab.2 = b ∧ c' = c) := fun ⟨h1, h2, _⟩ => hne (Prod.ext h1 h2)
        simp [this]
      · simp
    rw [hsnd, Bridge.shannonEntropy_prod]
  linarith

/-- Upper bound `H(Y_A | X, E_B) ≤ N_B * (1 - ε)` and symmetric `H(Y_B | Y, E_A) ≤ N_A * (1 - ε)`. -/
theorem condEntropy_heardAlice_le {T N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N) :
    condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      (heardAlice strat xye, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))) ≤
      ((bobSlots strat.schedule).card : ℝ) * (1 - ε) := by
  rw [condEntropy_fin_chain_rule]
  have hterm : ∀ t : Fin N,
      condEntropy (((jointLaw T N ε hε hε').map fun xye =>
        (heardAlice strat xye, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))).map fun zb =>
          (zb.1 t, (zb.2, fun j : Fin t.val => zb.1 ⟨j.val, lt_trans j.isLt t.isLt⟩))) ≤
      if strat.schedule t = true then 1 - ε else 0 := by
    intro t
    rw [probDist_map_map]
    by_cases hs : strat.schedule t = true
    · simp only [hs, ↓reduceIte]
      have htB : t ∈ bobSlots strat.schedule := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      let isN : ((TreeInput T 0 × ({u : Fin N // u ∈ bobSlots strat.schedule} → Bool)) × (Fin t.val → Option Bool)) → Bool :=
        fun c => c.1.2 ⟨t, htB⟩
      refine (condEntropy_optionBool_le_prob_some _ isN ?_).trans ?_
      · intro x a ha
        simp only [ProbDist.map, Function.comp_def] at ha
        have ⟨xye, _, hxye_eq, hpos⟩ : ∃ xye ∈ (Finset.univ : Finset _),
            (heardAlice strat xye t, ((xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2),
              fun j : Fin t.val => heardAlice strat xye ⟨j.val, lt_trans j.isLt t.isLt⟩)) = (x, a) ∧
            0 < (jointLaw T N ε hε hε').pmf xye := by
          by_contra hnone; push Not at hnone
          rw [Finset.sum_eq_zero] at ha
          · exact lt_irrefl _ ha
          · intro xye hmem
            by_cases heq : (heardAlice strat xye t, ((xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2),
                fun j : Fin t.val => heardAlice strat xye ⟨j.val, lt_trans j.isLt t.isLt⟩)) = (x, a)
            · have := hnone xye hmem heq
              have := le_antisymm this (ProbDist.nonneg _ _)
              simp [heq, this]
            · simp [heq]
        have hx : x = heardAlice strat xye t := (congrArg Prod.fst hxye_eq).symm
        have ha_eb : a.1.2 ⟨t, htB⟩ = xye.2 t := by
          have := congrArg (fun p => p.2.1.2 ⟨t, htB⟩) hxye_eq
          exact this.symm
        rw [hx, show isN a = xye.2 t from ha_eb]
        unfold heardAlice heard
        simp only [Fin.castLE_refl, id_eq, hs, Bool.true_eq_false, ↓reduceIte]
        have hrun_t : strat.run xye.1.1 xye.1.2 xye.2 N le_rfl t =
            if xye.2 t then none else some (strat.send xye.1.1 xye.1.2 t (strat.run xye.1.1 xye.1.2 xye.2 t.val t.isLt.le)) := by
          have h1 := strat.run_castLE xye.1.1 xye.1.2 xye.2 t.isLt le_rfl (Fin.last t.val)
          have h2 := strat.run_last xye.1.1 xye.1.2 xye.2 t
          exact h1.trans h2
        rw [hrun_t]
        cases xye.2 t <;> simp
      · rw [distExpect_map, distExpect_jointLaw_eq_maskExpect]
        have hconst : ∀ e : Fin N → Bool,
            distExpect (treeLaw T) (fun xy =>
              if isN (((fun zb => (zb.1 t, (zb.2, fun j : Fin t.val => zb.1 ⟨j.val, lt_trans j.isLt t.isLt⟩))) ∘
                fun xye => (heardAlice strat xye, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))) (xy, e)).2 = true
              then (0 : ℝ) else 1) =
              if e t = true then (0 : ℝ) else 1 := fun e => by
            dsimp only [Function.comp_def, isN, erasuresOn]
            exact distExpect_const (treeLaw T) (if e t = true then (0 : ℝ) else 1)
        simp_rw [hconst]
        have h1 : (fun e : Fin N → Bool => if e t = true then (0 : ℝ) else 1) =
            fun e => 1 - if e t = true then (1 : ℝ) else 0 := by
          funext e; by_cases h : e t = true <;> simp [h]
        rw [h1, maskExpect_sub, maskExpect_const, maskExpect_single_erased]
    · simp only [hs, ↓reduceIte]
      have hfa : strat.schedule t = false := Bool.eq_false_iff.mpr hs
      have hconst : (fun xye => heardAlice strat xye t) = fun _ => none := by
        funext xye; simp [heardAlice, heard, hfa]
      have hdet := condEntropy_det_zero
        ((jointLaw T N ε hε hε').map fun xye => ((xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2),
          fun j : Fin t.val => heardAlice strat xye ⟨j.val, lt_trans j.isLt t.isLt⟩))
        (fun _ => (none : Option Bool))
      rw [probDist_map_map] at hdet
      have hmap_eq : ((jointLaw T N ε hε hε').map
          ((fun zb => (zb.1 t, (zb.2, fun j : Fin t.val => zb.1 ⟨j.val, lt_trans j.isLt t.isLt⟩))) ∘
            fun xye => (heardAlice strat xye, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2)))) =
          ((jointLaw T N ε hε hε').map
            ((fun a => (none, a)) ∘ fun xye => ((xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2),
              fun j : Fin t.val => heardAlice strat xye ⟨j.val, lt_trans j.isLt t.isLt⟩))) := by
        congr 1; funext xye; exact Prod.ext (congrFun hconst xye) rfl
      rw [hmap_eq]; exact hdet.le
  calc ∑ t : Fin N, _
      ≤ ∑ t : Fin N, (if strat.schedule t = true then 1 - ε else 0) := Finset.sum_le_sum fun t _ => hterm t
    _ = ((bobSlots strat.schedule).card : ℝ) * (1 - ε) := by
        rw [← Finset.sum_filter]; simp [bobSlots, nsmul_eq_mul]; ring

theorem condEntropy_heardBob_le {T N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N) :
    condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      (heardBob strat xye, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))) ≤
      ((aliceSlots strat.schedule).card : ℝ) * (1 - ε) := by
  rw [condEntropy_fin_chain_rule]
  have hterm : ∀ t : Fin N,
      condEntropy (((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))).map fun zb =>
          (zb.1 t, (zb.2, fun j : Fin t.val => zb.1 ⟨j.val, lt_trans j.isLt t.isLt⟩))) ≤
      if strat.schedule t = false then 1 - ε else 0 := by
    intro t
    rw [probDist_map_map]
    by_cases hs : strat.schedule t = false
    · simp only [hs, ↓reduceIte]
      have htA : t ∈ aliceSlots strat.schedule := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      let isN : ((TreeInput T 1 × ({u : Fin N // u ∈ aliceSlots strat.schedule} → Bool)) × (Fin t.val → Option Bool)) → Bool :=
        fun c => c.1.2 ⟨t, htA⟩
      refine (condEntropy_optionBool_le_prob_some _ isN ?_).trans ?_
      · intro x a ha
        simp only [ProbDist.map, Function.comp_def] at ha
        have ⟨xye, _, hxye_eq, hpos⟩ : ∃ xye ∈ (Finset.univ : Finset _),
            (heardBob strat xye t, ((xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2),
              fun j : Fin t.val => heardBob strat xye ⟨j.val, lt_trans j.isLt t.isLt⟩)) = (x, a) ∧
            0 < (jointLaw T N ε hε hε').pmf xye := by
          by_contra hnone; push Not at hnone
          rw [Finset.sum_eq_zero] at ha
          · exact lt_irrefl _ ha
          · intro xye hmem
            by_cases heq : (heardBob strat xye t, ((xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2),
                fun j : Fin t.val => heardBob strat xye ⟨j.val, lt_trans j.isLt t.isLt⟩)) = (x, a)
            · have := hnone xye hmem heq
              have := le_antisymm this (ProbDist.nonneg _ _)
              simp [heq, this]
            · simp [heq]
        have hx : x = heardBob strat xye t := (congrArg Prod.fst hxye_eq).symm
        have ha_ea : a.1.2 ⟨t, htA⟩ = xye.2 t := by
          have := congrArg (fun p => p.2.1.2 ⟨t, htA⟩) hxye_eq
          exact this.symm
        rw [hx, show isN a = xye.2 t from ha_ea]
        unfold heardBob heard
        simp only [Fin.castLE_refl, id_eq, hs, Bool.false_eq_true, ↓reduceIte]
        have hrun_t : strat.run xye.1.1 xye.1.2 xye.2 N le_rfl t =
            if xye.2 t then none else some (strat.send xye.1.1 xye.1.2 t (strat.run xye.1.1 xye.1.2 xye.2 t.val t.isLt.le)) := by
          have h1 := strat.run_castLE xye.1.1 xye.1.2 xye.2 t.isLt le_rfl (Fin.last t.val)
          have h2 := strat.run_last xye.1.1 xye.1.2 xye.2 t
          exact h1.trans h2
        rw [hrun_t]
        cases xye.2 t <;> simp
      · rw [distExpect_map, distExpect_jointLaw_eq_maskExpect]
        have hconst : ∀ e : Fin N → Bool,
            distExpect (treeLaw T) (fun xy =>
              if isN (((fun zb => (zb.1 t, (zb.2, fun j : Fin t.val => zb.1 ⟨j.val, lt_trans j.isLt t.isLt⟩))) ∘
                fun xye => (heardBob strat xye, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))) (xy, e)).2 = true
              then (0 : ℝ) else 1) =
              if e t = true then (0 : ℝ) else 1 := fun e => by
            dsimp only [Function.comp_def, isN, erasuresOn]
            exact distExpect_const (treeLaw T) (if e t = true then (0 : ℝ) else 1)
        simp_rw [hconst]
        have h1 : (fun e : Fin N → Bool => if e t = true then (0 : ℝ) else 1) =
            fun e => 1 - if e t = true then (1 : ℝ) else 0 := by
          funext e; by_cases h : e t = true <;> simp [h]
        rw [h1, maskExpect_sub, maskExpect_const, maskExpect_single_erased]
    · simp only [hs, ↓reduceIte]
      have htr : strat.schedule t = true := Bool.eq_true_of_not_eq_false hs
      have hconst : (fun xye => heardBob strat xye t) = fun _ => none := by
        funext xye; simp [heardBob, heard, htr]
      have hdet := condEntropy_det_zero
        ((jointLaw T N ε hε hε').map fun xye => ((xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2),
          fun j : Fin t.val => heardBob strat xye ⟨j.val, lt_trans j.isLt t.isLt⟩))
        (fun _ => (none : Option Bool))
      rw [probDist_map_map] at hdet
      have hmap_eq : ((jointLaw T N ε hε hε').map
          ((fun zb => (zb.1 t, (zb.2, fun j : Fin t.val => zb.1 ⟨j.val, lt_trans j.isLt t.isLt⟩))) ∘
            fun xye => (heardBob strat xye, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2)))) =
          ((jointLaw T N ε hε hε').map
            ((fun a => (none, a)) ∘ fun xye => ((xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2),
              fun j : Fin t.val => heardBob strat xye ⟨j.val, lt_trans j.isLt t.isLt⟩))) := by
        congr 1; funext xye; exact Prod.ext (congrFun hconst xye) rfl
      rw [hmap_eq]; exact hdet.le
  calc ∑ t : Fin N, _
      ≤ ∑ t : Fin N, (if strat.schedule t = false then 1 - ε else 0) := Finset.sum_le_sum fun t _ => hterm t
    _ = ((aliceSlots strat.schedule).card : ℝ) * (1 - ε) := by
        rw [← Finset.sum_filter]; simp [aliceSlots, nsmul_eq_mul]; ring

/-- Fano's inequality for a `T`-bit message `Fin T → Bool` given side information `β`:
if decoder `dec` has error probability `≤ δ ≤ 1/2`, then `H(M | B) ≤ h_2(δ) + δ * T`. -/
theorem fano_bits_bound {T : ℕ} {β : Type} [Fintype β] {δ : ℝ}
    (P : ProbDist ((Fin T → Bool) × β)) (dec : β → (Fin T → Bool))
    (hd : distExpect P (fun ab => if dec ab.2 = ab.1 then (0 : ℝ) else 1) ≤ δ)
    (hδ1 : δ ≤ 1 / 2) :
    condEntropy P ≤ binaryEntropy δ + δ * (T : ℝ) := by
  set d := distExpect P (fun ab => if dec ab.2 = ab.1 then (0 : ℝ) else 1)
  have hd_nn : 0 ≤ d := (distExpect_const P 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num
  have hδ0 : 0 ≤ δ := hd_nn.trans hd
  let err : ((Fin T → Bool) × β) → Bool := fun ab => decide (dec ab.2 ≠ ab.1)
  have h1 : condEntropy P ≤ condEntropy (P.map fun ab => ((err ab, ab.1), ab.2)) := by
    have hp := condEntropy_pair (P.map fun ab => (err ab, (ab.1, ab.2)))
    have hdet : condEntropy (P.map fun ab => (err ab, (ab.1, ab.2))) = 0 := by
      have h := condEntropy_det_zero P err; convert h using 2
    simp_rw [probDist_map_map] at hp
    dsimp only [Function.comp_def] at hp
    have hP : P.map (fun ab => (ab.1, ab.2)) = P := probDist_map_id P
    rw [hP] at hp; linarith
  have hpair := condEntropy_pair (P.map fun ab => (ab.1, (err ab, ab.2)))
  have hswap := condEntropy_map_equiv_fst
    (P.map fun ab => ((ab.1, err ab), ab.2)) (Equiv.prodComm (Fin T → Bool) Bool)
  simp_rw [probDist_map_map] at hpair hswap
  simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hpair hswap
  have hE : condEntropy (P.map fun ab => (err ab, ab.2)) ≤ binaryEntropy d := by
    have hdrop := condEntropy_conditioning_le (P.map fun ab => (err ab, (ab.2, ())))
    simp_rw [probDist_map_map] at hdrop
    dsimp only [Function.comp_def] at hdrop
    have heqv := condEntropy_map_equiv_snd (P.map fun ab => (err ab, (ab.2, ()))) (Equiv.prodPUnit _)
    rw [probDist_map_map] at heqv
    have hunit : condEntropy (P.map fun ab => (err ab, ())) = shannonEntropy (P.map err) := by
      have hprod : (P.map fun ab => (err ab, ())) = (P.map err).prod (ProbDist.uniform : ProbDist Unit) := by
        apply probDist_eq_of_pmf'; intro ⟨e, ⟨⟩⟩
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_unit, Nat.cast_one, div_one, mul_one]
        apply Finset.sum_congr rfl; intro ab _; simp
      rw [hprod, condEntropy_prod]
    have hpmf : (P.map err).pmf true = d := by
      simp only [ProbDist.map, d, distExpect, err]
      apply Finset.sum_congr rfl; intro ab _; by_cases h : dec ab.2 = ab.1 <;> simp [h]
    rw [← heqv] at hdrop; rw [hunit, shannonEntropy_bool, hpmf] at hdrop; exact hdrop
  have hM : condEntropy (P.map fun ab => (ab.1, (err ab, ab.2))) ≤ d * (T : ℝ) := by
    rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
    unfold distExpect
    calc ∑ ab, P.pmf ab * shannonEntropy (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2))
        ≤ ∑ ab, P.pmf ab * ((if dec ab.2 = ab.1 then (0 : ℝ) else 1) * (T : ℝ)) := by
          apply Finset.sum_le_sum; intro ab _
          by_cases hP0 : P.pmf ab = 0
          · simp [hP0]
          · apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
            by_cases heq : dec ab.2 = ab.1
            · simp only [heq, ↓reduceIte, zero_mul]
              have hpos : 0 < (P.map fun ab' => (ab'.1, (err ab', ab'.2))).snd.pmf (err ab, ab.2) := by
                rw [probDist_map_snd]; simp only [ProbDist.map]
                have hPpos : 0 < P.pmf ab := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hP0)
                have hle := Finset.single_le_sum
                  (f := fun a => if (err a, a.2) = (err ab, ab.2) then P.pmf a else 0)
                  (fun a _ => by by_cases h : (err a, a.2) = (err ab, ab.2) <;> simp [h, ProbDist.nonneg])
                  (Finset.mem_univ ab)
                exact lt_of_lt_of_le hPpos (by simpa using hle)
              have hpm : ∀ a : Fin T → Bool, a ≠ dec ab.2 →
                  (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2)).pmf a = 0 := by
                intro a hne; rw [condDist_pmf _ hpos]
                have hnum0 : (P.map fun ab' => (ab'.1, (err ab', ab'.2))).pmf (a, (err ab, ab.2)) = 0 := by
                  simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro ab' _
                  by_cases hEq : (ab'.1, (err ab', ab'.2)) = (a, (err ab, ab.2))
                  · exfalso
                    have ha : ab'.1 = a := congrArg Prod.fst hEq
                    have hb : ab'.2 = ab.2 := congrArg (fun q => q.2.2) hEq
                    have he : err ab' = err ab := congrArg (fun q => q.2.1) hEq
                    have herr0 : err ab = false := by simp [err, heq]
                    rw [herr0] at he
                    have hdec : dec ab'.2 = ab'.1 := by simp [err] at he; exact he
                    rw [ha, hb] at hdec; exact hne hdec.symm
                  · simp [hEq]
                simp [hnum0]
              have h1' : (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2)).pmf (dec ab.2) = 1 := by
                have hsum := (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2)).sum_one
                rw [Finset.sum_eq_single (dec ab.2)] at hsum
                · exact hsum
                · intro a _ hne; exact hpm a hne
                · intro h; exact absurd (Finset.mem_univ _) h
              have hH0 : shannonEntropy (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2)) = 0 := by
                unfold shannonEntropy
                rw [Finset.sum_eq_single (dec ab.2)]
                · simp [negPLogP, log2, h1']
                · intro a _ hne; simp [negPLogP, hpm a hne]
                · simp
              exact hH0.le
            · simp only [heq, ↓reduceIte, one_mul]
              simpa [Fintype.card_fin] using
                shannonEntropy_le_card_bits (condDist (P.map fun ab' => (ab'.1, (err ab', ab'.2))) (err ab, ab.2))
      _ = d * (T : ℝ) := by
          unfold d distExpect; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ab _; ring
  have hbin_le : binaryEntropy d ≤ binaryEntropy δ :=
    binaryEntropy_strictMonoOn.monotoneOn ⟨hd_nn, hd.trans hδ1⟩ ⟨hδ0, hδ1⟩ hd
  have hdT : d * (T : ℝ) ≤ δ * (T : ℝ) := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg T)
  linarith

/-- Sharp average-error Fano bound for Alice's received symbols and local input. -/
theorem ordered_half_path_fano_alice {T N : ℕ} {ε δ : ℝ} {β : Type*} [Fintype β]
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (extra : (Fin N → Bool) → β) (herr : avgTreeError strat ε hε hε' ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      ((treeProtocol T).transcript xye.1.1 xye.1.2,
        (heardAlice strat xye, (xye.1.1, extra xye.2)))) ≤
      binaryEntropy δ + δ * ((T : ℝ) / 2) := by
  let law := jointLaw T N ε hε hε'
  let path := fun xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
    (treeProtocol T).transcript xye.1.1 xye.1.2
  let view := fun xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
    (heardAlice strat xye, (xye.1.1, extra xye.2))
  let decode := fun c : (Fin N → Option Bool) × (TreeInput T 0 × β) => strat.decodeAlice c.2.1 c.1
  have hf := half_path_fano_alice (Nat.even_iff.mp hTev) law Prod.fst view
    (fun c => c.2.1) (fun _ => rfl) decode
  refine hf.trans (half_path_fano_error_bound (distProb_nonneg _ _) ?_ hδ)
  refine (speakerPathError_le law path view decode _).trans ((distExpect_mono _ fun xye => ?_).trans herr)
  dsimp only [path, view, decode, heardAlice]
  unfold OrderedStrategy.outputs
  dsimp only
  by_cases h1 : strat.decodeAlice xye.1.1
    (heard strat.schedule false le_rfl (strat.run xye.1.1 xye.1.2 xye.2 N le_rfl)) =
      (treeProtocol T).transcript xye.1.1 xye.1.2 <;>
  by_cases h2 : strat.decodeBob xye.1.2
    (heard strat.schedule true le_rfl (strat.run xye.1.1 xye.1.2 xye.2 N le_rfl)) =
      (treeProtocol T).transcript xye.1.1 xye.1.2 <;> simp [h1, h2]

/-- Sharp average-error Fano bound for Bob's received symbols and local input. -/
theorem ordered_half_path_fano_bob {T N : ℕ} {ε δ : ℝ} {β : Type*} [Fintype β]
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (extra : (Fin N → Bool) → β) (herr : avgTreeError strat ε hε hε' ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      ((treeProtocol T).transcript xye.1.1 xye.1.2,
        (heardBob strat xye, (xye.1.2, extra xye.2)))) ≤
      binaryEntropy δ + δ * ((T : ℝ) / 2) := by
  let law := jointLaw T N ε hε hε'
  let path := fun xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
    (treeProtocol T).transcript xye.1.1 xye.1.2
  let view := fun xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
    (heardBob strat xye, (xye.1.2, extra xye.2))
  let decode := fun c : (Fin N → Option Bool) × (TreeInput T 1 × β) => strat.decodeBob c.2.1 c.1
  have hf := half_path_fano_bob (Nat.even_iff.mp hTev) law Prod.fst view
    (fun c => c.2.1) (fun _ => rfl) decode
  refine hf.trans (half_path_fano_error_bound (distProb_nonneg _ _) ?_ hδ)
  refine (speakerPathError_le law path view decode _).trans ((distExpect_mono _ fun xye => ?_).trans herr)
  dsimp only [path, view, decode, heardBob]
  unfold OrderedStrategy.outputs
  dsimp only
  by_cases h1 : strat.decodeAlice xye.1.1
    (heard strat.schedule false le_rfl (strat.run xye.1.1 xye.1.2 xye.2 N le_rfl)) =
      (treeProtocol T).transcript xye.1.1 xye.1.2 <;>
  by_cases h2 : strat.decodeBob xye.1.2
    (heard strat.schedule true le_rfl (strat.run xye.1.1 xye.1.2 xye.2 N le_rfl)) =
      (treeProtocol T).transcript xye.1.1 xye.1.2 <;> simp [h1, h2]

/-- **Lemma 3 (`lem:budgets`).** For even ideal depth and average error at
most `δ ≤ 1/2`, the entropy sum, expected full off-path information, and
both individual slot surpluses are bounded by
`Δ = N (1 - ε) - T + δ T + 2 h₂(δ)`. The same bound applies to the sum of
marginal sibling-subtree deficits. -/
theorem global_entropy_and_full_offpath_budgets {T N : ℕ} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (herr : avgTreeError strat ε hε hε' ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    let Δ := (N : ℝ) * (1 - ε) - (T : ℝ) + δ * (T : ℝ) + 2 * binaryEntropy δ
    condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2))) +
    condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      (heardBob strat xye, (xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))) ≤ Δ ∧
    maskExpect ε hε hε' (fun e => fullOffPathWasteA (strat.noiseless e) + fullOffPathWasteB (strat.noiseless e)) ≤ Δ ∧
    ((aliceSlots strat.schedule).card : ℝ) * (1 - ε) - (T : ℝ) / 2 ≤ Δ ∧
    ((bobSlots strat.schedule).card : ℝ) * (1 - ε) - (T : ℝ) / 2 ≤ Δ ∧
    maskExpect ε hε hε' (fun e => offPathWasteA (strat.noiseless e) + offPathWasteB (strat.noiseless e)) ≤ Δ := by
  intro Δ
  have hδ0 : 0 ≤ δ := by
    have hnn : 0 ≤ avgTreeError strat ε hε hε' :=
      (distExpect_const _ 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num
    linarith
  -- Alice side: `H(Y_A | X, P, E_B) ≤ N_B * (1 - ε) - T / 2 + h_2(δ) + δ * (T / 2)`
  have hA_bound : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2))) ≤
      ((bobSlots strat.schedule).card : ℝ) * (1 - ε) - (T : ℝ) / 2 + binaryEntropy δ + δ * ((T : ℝ) / 2) := by
    have hYA_le := condEntropy_heardAlice_le hε hε' strat
    have hP_given_X : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))) = (T : ℝ) / 2 := by
      -- Independent `E_B` drops out; `tree_path_entropy_given_alice T` gives `(T / 2 : ℕ) = T / 2`!
      have hprod_eq : ((jointLaw T N ε hε hε').map fun xye =>
          ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))) =
          (((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1)).prod
            ((Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).map (erasuresOn (bobSlots strat.schedule)))).map
            fun p => (p.1.1, (p.1.2, p.2)) := by
        apply probDist_eq_of_pmf'; intro ⟨tr, x, eb⟩
        simp only [ProbDist.map, ProbDist.prod, jointLaw]
        rw [Fintype.sum_prod_type]
        trans (∑ xy : TreeInput T 0 × TreeInput T 1,
            (if (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.1 = x then (treeLaw T).pmf xy else 0) *
            ∑ e : Fin N → Bool, if erasuresOn (bobSlots strat.schedule) e = eb then (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf e else 0)
        · apply Finset.sum_congr rfl; intro xy _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
          by_cases h1 : (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.1 = x <;>
          by_cases h2 : erasuresOn (bobSlots strat.schedule) e = eb <;>
          simp [h1, h2]
        · rw [← Finset.sum_mul]; symm
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (tr, x)]
          · rw [Finset.sum_eq_single eb]
            · simp only [↓reduceIte]; congr 1
              · apply Finset.sum_congr rfl; intro xy _; by_cases h : (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.1 = x <;> simp [h]
              · apply Finset.sum_congr rfl; intro e _; by_cases h : erasuresOn (bobSlots strat.schedule) e = eb <;> simp [h]
            · intro eb' _ hne; simp [hne]
            · simp
          · intro p _ hne; apply Finset.sum_eq_zero; intro eb' _
            have : ¬ (p.1 = tr ∧ p.2 = x ∧ eb' = eb) := fun ⟨h1, h2, _⟩ => hne (Prod.ext h1 h2)
            simp [this]
          · simp
      rw [hprod_eq, condEntropy_drop_indep]
      have hta := tree_path_entropy_given_alice T
      obtain ⟨k, rfl⟩ := hTev
      have hk : Fintype.card { t : Fin (k + k) // t.val % 2 = 1 } = k := by
        have eqv : { t : Fin (k + k) // t.val % 2 = 1 } ≃ Fin k :=
          { toFun := fun t => ⟨t.1.val / 2, by have := t.1.isLt; omega⟩
            invFun := fun i => ⟨⟨2 * i.val + 1, by have := i.isLt; omega⟩, by change (2 * i.val + 1) % 2 = 1; omega⟩
            left_inv := fun t => by apply Subtype.ext; apply Fin.ext; change 2 * (t.1.val / 2) + 1 = t.1.val; have := t.2; omega
            right_inv := fun i => by apply Fin.ext; change (2 * i.val + 1) / 2 = i.val; omega }
        exact (Fintype.card_congr eqv).trans (Fintype.card_fin k)
      rw [hk] at hta
      push_cast; linarith
    -- Chain rule: `H(Y_A, P | X, E_B) = H(Y_A | X, E_B) + H(P | X, E_B, Y_A) = H(P | X, E_B) + H(Y_A | X, P, E_B)`!
    have hch1 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
      ((treeProtocol T).transcript xye.1.1 xye.1.2, (heardAlice strat xye, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))))
    have hch2 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
      (heardAlice strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))))
    have hsw := condEntropy_map_equiv_fst ((jointLaw T N ε hε hε').map fun xye =>
      (((treeProtocol T).transcript xye.1.1 xye.1.2, heardAlice strat xye), (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2)))
      (Equiv.prodComm _ _)
    simp_rw [probDist_map_map] at hch1 hch2 hsw
    dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hch1 hch2 hsw
    -- Reorder conditioning in `H(Y_A | P, (X, E_B))` to `H(Y_A | X, P, E_B)`!
    have hreord : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardAlice strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2)))) =
        condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2))) := by
      let eqvC : ((Fin T → Bool) × (TreeInput T 0 × ({t : Fin N // t ∈ bobSlots strat.schedule} → Bool))) ≃
          (TreeInput T 0 × ((Fin T → Bool) × ({t : Fin N // t ∈ bobSlots strat.schedule} → Bool))) :=
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun p => (p.2.1, (p.1, p.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h := condEntropy_map_equiv_snd ((jointLaw T N ε hε hε').map fun xye =>
        (heardAlice strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2)))) eqvC
      rw [probDist_map_map] at h; exact h.symm
    -- Apply Fano to `H(P | Y_A, (X, E_B))`!
    have hFanoA : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (heardAlice strat xye, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2)))) ≤
        binaryEntropy δ + δ * ((T : ℝ) / 2) := by
      exact ordered_half_path_fano_alice hε hε' hTev strat
        (erasuresOn (bobSlots strat.schedule)) herr hδ1
    linarith
  -- Symmetric Bob side: `H(Y_B | Y, P, E_A) ≤ N_A * (1 - ε) - T / 2 + h_2(δ) + δ * (T / 2)`
  have hB_bound : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye, (xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))) ≤
      ((aliceSlots strat.schedule).card : ℝ) * (1 - ε) - (T : ℝ) / 2 + binaryEntropy δ + δ * ((T : ℝ) / 2) := by
    have hYB_le := condEntropy_heardBob_le hε hε' strat
    have hP_given_Y : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))) = (T : ℝ) / 2 := by
      have hprod_eq : ((jointLaw T N ε hε hε').map fun xye =>
          ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))) =
          (((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.2)).prod
            ((Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).map (erasuresOn (aliceSlots strat.schedule)))).map
            fun p => (p.1.1, (p.1.2, p.2)) := by
        apply probDist_eq_of_pmf'; intro ⟨tr, y, ea⟩
        simp only [ProbDist.map, ProbDist.prod, jointLaw]
        rw [Fintype.sum_prod_type]
        trans (∑ xy : TreeInput T 0 × TreeInput T 1,
            (if (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.2 = y then (treeLaw T).pmf xy else 0) *
            ∑ e : Fin N → Bool, if erasuresOn (aliceSlots strat.schedule) e = ea then (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf e else 0)
        · apply Finset.sum_congr rfl; intro xy _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
          by_cases h1 : (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.2 = y <;>
          by_cases h2 : erasuresOn (aliceSlots strat.schedule) e = ea <;>
          simp [h1, h2]
        · rw [← Finset.sum_mul]; symm
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (tr, y)]
          · rw [Finset.sum_eq_single ea]
            · simp only [↓reduceIte]; congr 1
              · apply Finset.sum_congr rfl; intro xy _; by_cases h : (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.2 = y <;> simp [h]
              · apply Finset.sum_congr rfl; intro e _; by_cases h : erasuresOn (aliceSlots strat.schedule) e = ea <;> simp [h]
            · intro ea' _ hne; simp [hne]
            · simp
          · intro p _ hne; apply Finset.sum_eq_zero; intro ea' _
            have : ¬ (p.1 = tr ∧ p.2 = y ∧ ea' = ea) := fun ⟨h1, h2, _⟩ => hne (Prod.ext h1 h2)
            simp [this]
          · simp
      rw [hprod_eq, condEntropy_drop_indep]
      have htb := tree_path_entropy_given_bob T
      obtain ⟨k, rfl⟩ := hTev
      have hk : Fintype.card { t : Fin (k + k) // t.val % 2 = 0 } = k := by
        have eqv : { t : Fin (k + k) // t.val % 2 = 0 } ≃ Fin k :=
          { toFun := fun t => ⟨t.1.val / 2, by have := t.1.isLt; omega⟩
            invFun := fun i => ⟨⟨2 * i.val, by have := i.isLt; omega⟩, by change (2 * i.val) % 2 = 0; omega⟩
            left_inv := fun t => by apply Subtype.ext; apply Fin.ext; change 2 * (t.1.val / 2) = t.1.val; have := t.2; omega
            right_inv := fun i => by apply Fin.ext; change (2 * i.val) / 2 = i.val; omega }
        exact (Fintype.card_congr eqv).trans (Fintype.card_fin k)
      rw [hk] at htb
      push_cast; linarith
    have hch1 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
      ((treeProtocol T).transcript xye.1.1 xye.1.2, (heardBob strat xye, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))))
    have hch2 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
      (heardBob strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))))
    have hsw := condEntropy_map_equiv_fst ((jointLaw T N ε hε hε').map fun xye =>
      (((treeProtocol T).transcript xye.1.1 xye.1.2, heardBob strat xye), (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2)))
      (Equiv.prodComm _ _)
    simp_rw [probDist_map_map] at hch1 hch2 hsw
    dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hch1 hch2 hsw
    have hreord : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardBob strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2)))) =
        condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardBob strat xye, (xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))) := by
      let eqvC : ((Fin T → Bool) × (TreeInput T 1 × ({t : Fin N // t ∈ aliceSlots strat.schedule} → Bool))) ≃
          (TreeInput T 1 × ((Fin T → Bool) × ({t : Fin N // t ∈ aliceSlots strat.schedule} → Bool))) :=
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun p => (p.2.1, (p.1, p.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h := condEntropy_map_equiv_snd ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2)))) eqvC
      rw [probDist_map_map] at h; exact h.symm
    have hFanoB : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (heardBob strat xye, (xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2)))) ≤
        binaryEntropy δ + δ * ((T : ℝ) / 2) := by
      exact ordered_half_path_fano_bob hε hε' hTev strat
        (erasuresOn (aliceSlots strat.schedule)) herr hδ1
    linarith
  have hcard : ((aliceSlots strat.schedule).card : ℝ) + ((bobSlots strat.schedule).card : ℝ) = (N : ℝ) := by
    exact_mod_cast card_aliceSlots_add_bobSlots strat.schedule
  have hnnA : 0 ≤ condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2))) :=
    Bridge.condEntropy_nonneg _
  have hnnB : 0 ≤ condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      (heardBob strat xye, (xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))) :=
    Bridge.condEntropy_nonneg _
  -- First bound the full waste at each fixed mask, then average the two projected errors.
  have hwaste : maskExpect ε hε hε' (fun e => fullOffPathWasteA (strat.noiseless e) + fullOffPathWasteB (strat.noiseless e)) ≤ Δ := by
    have hpw : ∀ e : Fin N → Bool,
        fullOffPathWasteA (strat.noiseless e) + fullOffPathWasteB (strat.noiseless e) ≤
        (deliveredCount e : ℝ) - (T : ℝ) + pathEntropyErr (strat.noiseless e) := by
      intro e
      have hcard_del : (Fintype.card (Delivered e) : ℝ) = (deliveredCount e : ℝ) := by
        exact_mod_cast (by simp only [deliveredCount, Delivered, Fintype.card_subtype, Finset.card_filter] :
          Fintype.card (Delivered e) = deliveredCount e)
      have hdec := (noiseless_full_offPath_budgets (strat.noiseless e)).1
      linarith
    refine (maskExpect_mono hpw).trans ?_
    rw [maskExpect_add, maskExpect_sub, maskExpect_const, mean_delivered]
    have hgen_out : ∀ e (xy : TreeInput T 0 × TreeInput T 1),
        ((strat.noiseless e).decodeAlice xy.1 ((strat.noiseless e).transcript xy.1 xy.2),
         (strat.noiseless e).decodeBob xy.2 ((strat.noiseless e).transcript xy.1 xy.2)) =
        strat.outputs xy.1 xy.2 e := by
      intro e xy
      obtain ⟨tr, hfol, hout⟩ := fixed_mask_simulation strat e xy.1 xy.2
      have htr := (strat.noiseless e).trace_unique xy.1 xy.2 hfol
        ((strat.noiseless e).transcript_follows xy.1 xy.2)
      rwa [htr] at hout
    let path := fun xy : TreeInput T 0 × TreeInput T 1 =>
      (treeProtocol T).transcript xy.1 xy.2
    let δe : (Fin N → Bool) → ℝ := fun e => distExpect (treeLaw T) (fun xy =>
      if ((strat.noiseless e).decodeAlice xy.1 ((strat.noiseless e).transcript xy.1 xy.2),
          (strat.noiseless e).decodeBob xy.2 ((strat.noiseless e).transcript xy.1 xy.2)) =
          (path xy, path xy) then (0 : ℝ) else 1)
    have hmean : maskExpect ε hε hε' δe = avgTreeError strat ε hε hε' := by
      rw [avgTreeError, distExpect_jointLaw_eq_maskExpect]
      unfold maskExpect
      apply Finset.sum_congr rfl
      intro e _
      congr 1
      unfold δe distExpect
      apply Finset.sum_congr rfl
      intro xy _
      dsimp only
      rw [hgen_out e xy]
    let viewA := fun e (xy : TreeInput T 0 × TreeInput T 1) =>
      (xy.1, transcriptBefore (strat.noiseless e) N xy)
    let viewB := fun e (xy : TreeInput T 0 × TreeInput T 1) =>
      (xy.2, transcriptBefore (strat.noiseless e) N xy)
    let decA := fun (e : Fin N → Bool) (c : TreeInput T 0 × (DeliveredBefore e N → Bool)) =>
      (strat.noiseless e).decodeAlice c.1 (fun t => c.2 ⟨t, t.1.isLt⟩)
    let decB := fun (e : Fin N → Bool) (c : TreeInput T 1 × (DeliveredBefore e N → Bool)) =>
      (strat.noiseless e).decodeBob c.1 (fun t => c.2 ⟨t, t.1.isLt⟩)
    let dA := fun e => speakerPathError (treeLaw T) path (viewA e) (decA e) true
    let dB := fun e => speakerPathError (treeLaw T) path (viewB e) (decB e) false
    have hpoint : ∀ e, pathEntropyErr (strat.noiseless e) ≤
        (binaryEntropy (dA e) + dA e * ((T : ℝ) / 2)) +
        (binaryEntropy (dB e) + dB e * ((T : ℝ) / 2)) := by
      intro e
      unfold pathEntropyErr
      have hA := half_path_fano_alice (Nat.even_iff.mp hTev)
        (treeLaw T) id (viewA e) Prod.fst (fun _ => rfl) (decA e)
      have hB := half_path_fano_bob (Nat.even_iff.mp hTev)
        (treeLaw T) id (viewB e) Prod.fst (fun _ => rfl) (decB e)
      exact (add_le_add hB hA).trans_eq (add_comm _ _)
    have hA_le : ∀ e, dA e ≤ δe e := by
      intro e
      refine (speakerPathError_le _ _ _ _ _).trans (distExpect_mono _ fun xy => ?_)
      change (if (strat.noiseless e).decodeAlice xy.1 ((strat.noiseless e).transcript xy.1 xy.2) =
        path xy then (0 : ℝ) else 1) ≤ _
      by_cases ha : (strat.noiseless e).decodeAlice xy.1 ((strat.noiseless e).transcript xy.1 xy.2) = path xy
      · split_ifs <;> norm_num
      · simp [ha]
    have hB_le : ∀ e, dB e ≤ δe e := by
      intro e
      refine (speakerPathError_le _ _ _ _ _).trans (distExpect_mono _ fun xy => ?_)
      change (if (strat.noiseless e).decodeBob xy.2 ((strat.noiseless e).transcript xy.1 xy.2) =
        path xy then (0 : ℝ) else 1) ≤ _
      by_cases hb : (strat.noiseless e).decodeBob xy.2 ((strat.noiseless e).transcript xy.1 xy.2) = path xy
      · split_ifs <;> norm_num
      · simp [hb]
    have havg : ∀ (d : (Fin N → Bool) → ℝ), (∀ e, 0 ≤ d e) → (∀ e, d e ≤ 1) →
        (∀ e, d e ≤ δe e) →
        maskExpect ε hε hε' (fun e => binaryEntropy (d e) + d e * ((T : ℝ) / 2)) ≤
          binaryEntropy δ + δ * ((T : ℝ) / 2) := by
      intro d h0 h1 hle
      have hmδ := (maskExpect_mono (ε := ε) (hε := hε) (hε' := hε') hle).trans
        (hmean.le.trans herr)
      have hm0 : 0 ≤ maskExpect ε hε hε' d :=
        distExpect_nonneg (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N) h0
      have hj := distExpect_binaryEntropy_le (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N) d h0 h1
      have hb := half_path_fano_error_bound (T := T) hm0 hmδ hδ1
      have hm : maskExpect ε hε hε' (fun e => d e * ((T : ℝ) / 2)) =
          maskExpect ε hε hε' d * ((T : ℝ) / 2) := by
        unfold maskExpect
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [maskExpect_add, hm]
      exact (add_le_add hj (le_refl _)).trans hb
    have hp := maskExpect_mono (ε := ε) (hε := hε) (hε' := hε') hpoint
    rw [maskExpect_add] at hp
    have havgA := havg dA (fun _ => distProb_nonneg _ _) (fun _ => distProb_le_one _ _) hA_le
    have havgB := havg dB (fun _ => distProb_nonneg _ _) (fun _ => distProb_le_one _ _) hB_le
    dsimp [Δ]
    linarith only [hp, havgA, havgB]
  have hbin_nn : 0 ≤ binaryEntropy δ := binaryEntropy_nonneg hδ0 (by linarith)
  have hmul_nn : 0 ≤ δ * ((T : ℝ) / 2) := mul_nonneg hδ0 (by positivity)
  have hcard_mul := congrArg (fun x : ℝ => x * (1 - ε)) hcard
  change (_ + _) * (1 - ε) = _ at hcard_mul
  rw [add_mul] at hcard_mul
  refine ⟨by dsimp [Δ]; linarith only [hA_bound, hB_bound, hcard_mul], hwaste, ?_, ?_, ?_⟩
  · dsimp [Δ]
    have hslot : (T : ℝ) / 2 - binaryEntropy δ - δ * ((T : ℝ) / 2) ≤
        ((bobSlots strat.schedule).card : ℝ) * (1 - ε) := by linarith only [hA_bound, hnnA]
    linarith only [hslot, hcard_mul, hbin_nn, hmul_nn]
  · dsimp [Δ]
    have hslot : (T : ℝ) / 2 - binaryEntropy δ - δ * ((T : ℝ) / 2) ≤
        ((aliceSlots strat.schedule).card : ℝ) * (1 - ε) := by linarith only [hB_bound, hnnB]
    linarith only [hslot, hcard_mul, hbin_nn, hmul_nn]
  · refine (maskExpect_mono fun e => ?_).trans hwaste
    obtain ⟨_, hA, hB⟩ := noiseless_full_offPath_budgets (strat.noiseless e)
    exact add_le_add hA hB

/-- Relaxed sibling-subtree budgets for the downstream converse estimates. -/
theorem global_entropy_and_offpath_budgets {T N : ℕ} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (herr : avgTreeError strat ε hε hε' ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    let Δ := (N : ℝ) * (1 - ε) - (T : ℝ) + 2 * δ * (T : ℝ) + 2 * binaryEntropy δ
    condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2))) +
    condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      (heardBob strat xye, (xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2))) ≤ Δ ∧
    maskExpect ε hε hε' (fun e => offPathWasteA (strat.noiseless e) + offPathWasteB (strat.noiseless e)) ≤ Δ ∧
    ((aliceSlots strat.schedule).card : ℝ) * (1 - ε) - (T : ℝ) / 2 ≤ Δ ∧
    ((bobSlots strat.schedule).card : ℝ) * (1 - ε) - (T : ℝ) / 2 ≤ Δ := by
  intro Δ
  obtain ⟨hH, _, hA, hB, hw⟩ :=
    global_entropy_and_full_offpath_budgets hε hε' hTev strat herr hδ1
  have hnonneg : 0 ≤ avgTreeError strat ε hε hε' :=
    (distExpect_const _ 0).symm.le.trans <|
      distExpect_mono _ fun _ => by split_ifs <;> norm_num
  have hmul := mul_nonneg (hnonneg.trans herr) (Nat.cast_nonneg (α := ℝ) T)
  have hslack : (N : ℝ) * (1 - ε) - (T : ℝ) + δ * (T : ℝ) + 2 * binaryEntropy δ ≤ Δ := by
    dsimp [Δ]
    linarith only [hmul]
  exact ⟨hH.trans hslack, hw.trans hslack, hA.trans hslack, hB.trans hslack⟩

/-! #### Lemma 4 (`lem:rigidity`): Schedule Rigidity -/

/-- **Lemma 4 (`lem:rigidity`): Schedule rigidity.**
For any deterministic strategy `strat` on `π_tree` with `ε ∈ [0, 1/10)` and average error `δ ≤ 1/2`,
if `(N : ℝ) * (1 - ε) - (T : ℝ) ≤ ρ * (N : ℝ)` (with `0 ≤ ρ`), then
`(sameSpeakerAdj strat.schedule : ℝ) ≤ 40 * ρ * N + 80 * (1 + 1 / binaryEntropy 0.1786) * (binaryEntropy δ + δ * T) + 2`. -/
theorem schedule_rigidity {T N : ℕ} {ε δ ρ : ℝ}
    (hε : 0 ≤ ε) (hε10 : ε < 1 / 10)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (herr : avgTreeError strat ε hε (by linarith) ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ) (hρ : (N : ℝ) * (1 - ε) - (T : ℝ) ≤ ρ * (N : ℝ)) :
    (sameSpeakerAdj strat.schedule : ℝ) ≤
      40 * ρ * (N : ℝ) + 80 * (1 + 1 / binaryEntropy 0.1786) * (binaryEntropy δ + δ * (T : ℝ)) + 2 := by
  have hε1 : ε ≤ 1 := by linarith
  have hδ0 : 0 ≤ δ := by
    have hnn : 0 ≤ avgTreeError strat ε hε hε1 :=
      (distExpect_const _ 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num
    linarith
  set η₁ : ℝ := 0.1786
  set κ₁ : ℝ := (η₁ / (1 - η₁)) * ((1 - binaryEntropy η₁) / 2)
  obtain ⟨hκ_gt, hratio⟩ := rigidity_kappa1_bound
  change (0.0328 : ℝ) < κ₁ at hκ_gt
  change (1 + κ₁) / (0.81 * κ₁) < 40 at hratio
  have hη0 : 0 < η₁ := by norm_num [η₁]
  have hη1 : η₁ < 1 / 2 := by norm_num [η₁]
  -- Average `noiseless_single_threshold_tradeoff` at `η₁` over `e ~ Bern(ε)^N`!
  have hpw : ∀ e : Fin N → Bool,
      (1 + κ₁) * (T : ℝ) ≤
        (deliveredCount e : ℝ) + κ₁ * ((computeRuns e (strat.noiseless e).schedule).length : ℝ) +
          (1 + κ₁ / binaryEntropy η₁) * pathEntropyErr (strat.noiseless e) := by
    intro e
    have hcard_del : Fintype.card (Delivered e) = deliveredCount e := by
      simp only [deliveredCount, Delivered, Fintype.card_subtype, Finset.card_filter]
    simpa [hcard_del] using noiseless_single_threshold_tradeoff (strat.noiseless e) hη0 hη1
  have havg := (maskExpect_const (ε := ε) (hε := hε) (hε' := hε1) ((1 + κ₁) * (T : ℝ))).symm.le.trans
    (maskExpect_mono hpw)
  rw [maskExpect_add, maskExpect_add, mean_delivered] at havg
  -- Relate `computeRuns e (strat.noiseless e).schedule` to `runCount strat.schedule e`!
  have hruns_eq : ∀ e : Fin N → Bool,
      ((computeRuns e (strat.noiseless e).schedule).length : ℝ) = (runCount (deliveredSpeakers strat.schedule e) : ℝ) := by
    intro e
    exact_mod_cast computeRuns_spec e (strat.noiseless e).schedule strat.schedule (fun _ => rfl)
  have hR_mean : maskExpect ε hε hε1 (fun e => κ₁ * ((computeRuns e (strat.noiseless e).schedule).length : ℝ)) ≤
      κ₁ * (1 + (N : ℝ) * (1 - ε) - (1 - ε) ^ 2 * (sameSpeakerAdj strat.schedule : ℝ)) := by
    simp_rw [hruns_eq]
    have hmul : maskExpect ε hε hε1 (fun e => κ₁ * (runCount (deliveredSpeakers strat.schedule e) : ℝ)) =
        κ₁ * meanRuns (hε := hε) (hε' := hε1) strat.schedule := by
      unfold meanRuns meanState maskExpect; dsimp only; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; unfold runCount; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (refined_run_bound hε hε1 strat.schedule) (by linarith)
  -- Bound `E[pathEntropyErr (strat.noiseless e)] ≤ 2 * binaryEntropy δ + 2 * δ * T`!
  have hgen_out : ∀ e (xy : TreeInput T 0 × TreeInput T 1),
      ((strat.noiseless e).decodeAlice xy.1 ((strat.noiseless e).transcript xy.1 xy.2),
       (strat.noiseless e).decodeBob xy.2 ((strat.noiseless e).transcript xy.1 xy.2)) =
      strat.outputs xy.1 xy.2 e := by
    intro e xy
    obtain ⟨tr, hfol, hout⟩ := fixed_mask_simulation strat e xy.1 xy.2
    have hfol2 := (strat.noiseless e).transcript_follows xy.1 xy.2
    have htr : tr = (strat.noiseless e).transcript xy.1 xy.2 := by
      funext t
      suffices ∀ (k : ℕ) (t : Delivered e), t.1.val = k → tr t = (strat.noiseless e).transcript xy.1 xy.2 t from
        this t.1.val t rfl
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro t ht; rw [hfol t, hfol2 t]
        split_ifs <;> (congr 1; funext s; exact ih s.1.1.val (ht ▸ s.2) s.1 rfl)
    rwa [htr] at hout
  have hpe_le : maskExpect ε hε hε1 (fun e => pathEntropyErr (strat.noiseless e)) ≤
      2 * binaryEntropy δ + 2 * δ * (T : ℝ) := by
    set δe : (Fin N → Bool) → ℝ := fun e => distExpect (treeLaw T) (fun xy =>
      if ((strat.noiseless e).decodeAlice xy.1 ((strat.noiseless e).transcript xy.1 xy.2),
          (strat.noiseless e).decodeBob xy.2 ((strat.noiseless e).transcript xy.1 xy.2)) =
         ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)
      then (0 : ℝ) else 1)
    have h1 := maskExpect_mono (ε := ε) (hε := hε) (hε' := hε1) fun e => fano_pathEntropyErr (strat.noiseless e)
    rw [maskExpect_add] at h1
    have hmean : maskExpect ε hε hε1 δe = avgTreeError strat ε hε hε1 := by
      rw [avgTreeError, distExpect_jointLaw_eq_maskExpect]
      unfold maskExpect; apply Finset.sum_congr rfl; intro e _
      congr 1; unfold δe distExpect; apply Finset.sum_congr rfl; intro xy _
      dsimp only; rw [hgen_out e xy]
    have hδe_Icc : ∀ e, 0 ≤ δe e ∧ δe e ≤ 1 := fun e =>
      ⟨(distExpect_const _ 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num,
       (distExpect_mono _ fun _ => by split_ifs <;> norm_num).trans (distExpect_const _ 1).le⟩
    have hjens : maskExpect ε hε hε1 (fun e => 2 * binaryEntropy (δe e)) ≤ 2 * binaryEntropy δ := by
      have hmul : maskExpect ε hε hε1 (fun e => 2 * binaryEntropy (δe e)) =
          2 * maskExpect ε hε hε1 (fun e => binaryEntropy (δe e)) := by
        unfold maskExpect; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
      rw [hmul]
      have hconc := distExpect_binaryEntropy_le (Bridge.iidDist (ProbDist.bernoulli ε hε hε1) N) δe
        (fun e => (hδe_Icc e).1) (fun e => (hδe_Icc e).2)
      change maskExpect ε hε hε1 (fun e => binaryEntropy (δe e)) ≤ binaryEntropy (maskExpect ε hε hε1 δe) at hconc
      rw [hmean] at hconc
      have herr1 : avgTreeError strat ε hε hε1 ≤ δ := herr
      have hmono := binaryEntropy_strictMonoOn.monotoneOn
        ⟨(distExpect_const _ 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num, herr1.trans hδ1⟩
        ⟨hδ0, hδ1⟩ herr1
      change binaryEntropy (avgTreeError strat ε hε hε1) ≤ binaryEntropy δ at hmono
      linarith only [hconc, hmono]
    have hlin : maskExpect ε hε hε1 (fun e => 2 * δe e * (T : ℝ)) ≤ 2 * δ * (T : ℝ) := by
      have hmul : maskExpect ε hε hε1 (fun e => 2 * δe e * (T : ℝ)) = 2 * maskExpect ε hε hε1 δe * (T : ℝ) := by
        unfold maskExpect; rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
      rw [hmul, hmean]
      have : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
      nlinarith
    linarith
  have hbin_pos : 0 < binaryEntropy η₁ := by
    have := binaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hη0.le, hη1.le⟩ hη0
    rwa [binaryEntropy_zero] at this
  have hC_nn : 0 ≤ 1 + κ₁ / binaryEntropy η₁ := by positivity
  have hpe_mul : maskExpect ε hε hε1 (fun e => (1 + κ₁ / binaryEntropy η₁) * pathEntropyErr (strat.noiseless e)) ≤
      (1 + κ₁ / binaryEntropy η₁) * (2 * binaryEntropy δ + 2 * δ * (T : ℝ)) := by
    have hmul : maskExpect ε hε hε1 (fun e => (1 + κ₁ / binaryEntropy η₁) * pathEntropyErr (strat.noiseless e)) =
        (1 + κ₁ / binaryEntropy η₁) * maskExpect ε hε hε1 (fun e => pathEntropyErr (strat.noiseless e)) := by
      unfold maskExpect; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hpe_le hC_nn
  -- Combine: `κ₁ * (1 - ε)^2 * d(s) ≤ (1 + κ₁) * ρ * N + κ₁ + (1 + κ₁ / h_2(η₁)) * (2*h_2(δ) + 2*δ*T)`!
  have hmain : κ₁ * (1 - ε) ^ 2 * (sameSpeakerAdj strat.schedule : ℝ) ≤
      (1 + κ₁) * (ρ * (N : ℝ)) + κ₁ + (1 + κ₁ / binaryEntropy η₁) * (2 * binaryEntropy δ + 2 * δ * (T : ℝ)) := by
    nlinarith [havg, hR_mean, hpe_mul, hρ, hκ_gt]
  have h81 : (0.81 : ℝ) < (1 - ε) ^ 2 := by nlinarith
  have hd_nn : 0 ≤ (sameSpeakerAdj strat.schedule : ℝ) := Nat.cast_nonneg _
  have hden_pos : 0 < 0.81 * κ₁ := by linarith
  have hκ_pos : 0 < κ₁ := by linarith only [hκ_gt]
  have h81_d : (0.81 * κ₁) * (sameSpeakerAdj strat.schedule : ℝ) ≤
      κ₁ * (1 - ε) ^ 2 * (sameSpeakerAdj strat.schedule : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h81.le hκ_pos.le) hd_nn
    linarith only [hmul]
  have hdiv : (sameSpeakerAdj strat.schedule : ℝ) ≤
      ((1 + κ₁) / (0.81 * κ₁)) * (ρ * (N : ℝ)) +
      (κ₁ / (0.81 * κ₁)) +
      ((1 + κ₁ / binaryEntropy η₁) / (0.81 * κ₁)) * (2 * binaryEntropy δ + 2 * δ * (T : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right (h81_d.trans hmain) hden_pos.le
    rw [mul_div_cancel_left₀ _ hden_pos.ne'] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have hκ_div : κ₁ / (0.81 * κ₁) ≤ 2 := by
    rw [div_le_iff₀ hden_pos]; linarith only [hκ_pos]
  have hκ_le1 : κ₁ < 1 := by
    dsimp [κ₁, η₁]
    have hnn : 0 ≤ binaryEntropy 0.1786 := binaryEntropy_nonneg (by norm_num) (by norm_num)
    nlinarith only [hnn]
  have hC_div : (1 + κ₁ / binaryEntropy η₁) / (0.81 * κ₁) * 2 ≤ 80 * (1 + 1 / binaryEntropy η₁) := by
    have h1 : 1 + κ₁ / binaryEntropy η₁ ≤ (1 + κ₁) * (1 + 1 / binaryEntropy η₁) := by
      have hinv : 0 ≤ 1 / binaryEntropy η₁ := by positivity
      have hdiv_eq : κ₁ / binaryEntropy η₁ = κ₁ * (1 / binaryEntropy η₁) := by ring
      nlinarith only [hκ_pos, hinv, hdiv_eq]
    have h2 : (1 + κ₁) / (0.81 * κ₁) * 2 ≤ 80 := by linarith only [hratio]
    have h3 : (1 + κ₁ / binaryEntropy η₁) / (0.81 * κ₁) * 2 ≤
        ((1 + κ₁) / (0.81 * κ₁) * 2) * (1 + 1 / binaryEntropy η₁) := by
      have hdiv1 := div_le_div_of_nonneg_right h1 hden_pos.le
      have hmul2 := mul_le_mul_of_nonneg_right hdiv1 (show (0 : ℝ) ≤ 2 by norm_num)
      refine hmul2.trans (le_of_eq ?_); ring
    have h4 : 0 ≤ 1 + 1 / binaryEntropy η₁ := by positivity
    nlinarith only [h2, h3, h4]
  have herr_nn : 0 ≤ binaryEntropy δ + δ * (T : ℝ) := add_nonneg (binaryEntropy_nonneg hδ0 (by linarith only [hδ1])) (mul_nonneg hδ0 (Nat.cast_nonneg T))
  have hρN_nn : 0 ≤ ρ * (N : ℝ) := mul_nonneg hρ0 (Nat.cast_nonneg N)
  nlinarith only [hdiv, hratio, hκ_div, hC_div, herr_nn, hρN_nn]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
