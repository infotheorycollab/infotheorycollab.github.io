import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Main

/-! Consequences: the questions of Csiszár and Narayan, and a strict multi-letter gain. -/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- The two conditions under which the paper proves the converse. -/
theorem gap_of_certificate_or_domination [Nonempty X] (W : DMC X Y) {q : X → Y → ℝ}
    (hq : ∀ x y, 0 < q x y)
    (h : Nonempty (DriftCertificate W (logMetric q)) ∨ Domination W (logMetric q)) :
    VanishingGap W q :=
  h.elim (fun ⟨c⟩ => gap_of_driftCertificate W hq c) (gap_of_domination W hq)

/-- Corollary 3(i): below capacity the maximal error probability can decay exponentially. -/
theorem exponential_decay_below_capacity [Nonempty X] (hCN : CsiszarNarayanAchievability.{u, v})
    (W : DMC X Y) (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y)
    (h : Nonempty (DriftCertificate W (logMetric q)) ∨ Domination W (logMetric q))
    {R : ℝ} (hR : R < mismatchCapacity W q) :
    ∃ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (c : Fin M → Fin n → X), 0 < M ∧
      R ≤ Real.log M / n ∧
        ∀ m, failureProb W c (DecodingError q c) m ≤ Real.exp (-(κ * n)) := by
  rw [(capacity_eq_of_gap hCN hq (gap_of_certificate_or_domination W hq h)).1] at hR
  obtain ⟨k, hk, hlt⟩ := exists_lt_kLetterLM hR
  exact hCN X Y W q hq k hk R hlt

/-- A decoder that fails whenever the maximum-metric decoder fails achieves no more. -/
theorem achievable_of_achievableBy (W : DMC X Y) (q : X → Y → ℝ)
    (F : ∀ {n M : ℕ}, (Fin M → Fin n → X) → (Fin M → (Fin n → Y) → Prop) → Prop)
    (hF : ∀ {n M : ℕ} (c : Fin M → Fin n → X) (E : Fin M → (Fin n → Y) → Prop), F c E →
      ∀ m y, DecodingError q c m y → E m y)
    {R : ℝ} (hR : AchievableBy W F R) : Achievable W q R := by
  intro γ hγ ε hε
  obtain ⟨N, hN⟩ := hR γ hγ ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨M, c, E, hE, hM, hrate, herr⟩ := hN n hn
  exact ⟨M, c, hM, hrate, (averageFailure_mono W c (hF c E hE)).trans herr⟩

theorem threshold_fails (q : X → Y → ℝ) {n M : ℕ} (T : ℝ) (c : Fin M → Fin n → X) (m : Fin M)
    (y : Fin n → Y) (h : DecodingError q c m y) : ThresholdFailure q T c m y := by
  rintro ⟨h1, h2⟩
  obtain ⟨j, hj, hle⟩ := h
  exact (h1.trans hle).not_gt (h2 j hj)

theorem margin_fails {q : X → Y → ℝ} (hq : ∀ x y, 0 < q x y) {n M : ℕ} {d : ℝ} (hd : 0 < d)
    (c : Fin M → Fin n → X) (m : Fin M) (y : Fin n → Y) (h : DecodingError q c m y) :
    MarginFailure q d c m y := by
  intro h1
  obtain ⟨j, hj, hle⟩ := h
  have h2 := h1 j hj
  have h3 := div_le_div_of_nonneg_right (Real.log_le_log (wordMetric_pos hq (c m) y) hle)
    (Nat.cast_nonneg n)
  linarith

theorem multiLetterLM_nonneg [Nonempty X] (W : DMC X Y) (q : X → Y → ℝ) :
    0 ≤ multiLetterLM W q :=
  (kLetterLM_nonneg W q 1).trans (kLetterLM_le_multiLetterLM W q le_rfl)

/-- Corollary 3(ii): the threshold capacity equals the mismatch capacity. -/
theorem thresholdCapacity_eq [Nonempty X] (hCN : CsiszarNarayanAchievability.{u, v})
    (hT : CsiszarNarayanThreshold.{u, v}) (W : DMC X Y) (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y)
    (h : Nonempty (DriftCertificate W (logMetric q)) ∨ Domination W (logMetric q)) :
    thresholdCapacity W q = mismatchCapacity W q := by
  have hgap := gap_of_certificate_or_domination W hq h
  rw [(capacity_eq_of_gap hCN hq hgap).1]
  refine le_antisymm (Real.sSup_le (fun R hR => ?_) (multiLetterLM_nonneg W q))
    (multiLetterLM_le fun k hk => hT X Y W q hq k hk)
  · refine achievable_le_of_gap hgap (achievable_of_achievableBy W q _ ?_ hR)
    rintro n M c E ⟨T, rfl⟩ m y
    exact threshold_fails q T c m y

/-- Corollary 3(iii): the constant-margin capacity equals the mismatch capacity. -/
theorem constantMarginCapacity_eq [Nonempty X] (hCN : CsiszarNarayanAchievability.{u, v})
    (hSB : SomekhBaruchConstantMargin.{u, v}) (W : DMC X Y) (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y)
    (h : Nonempty (DriftCertificate W (logMetric q)) ∨ Domination W (logMetric q)) :
    constantMarginCapacity W q = mismatchCapacity W q := by
  rw [hSB X Y W q hq,
    (capacity_eq_of_gap hCN hq (gap_of_certificate_or_domination W hq h)).2.limsup_eq]

/-- With one letter per block the multi-letter rate is at most the LM rate of the channel. -/
theorem kLetterLM_one_le [Nonempty X] (W : DMC X Y) {q : X → Y → ℝ} (hq : ∀ x y, 0 < q x y) :
    kLetterLM W q 1 ≤ lmCapacity W (logMetric q) := by
  classical
  unfold kLetterLM
  rw [logWordMetric_eq hq, Nat.cast_one, div_one]
  refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_
  rintro _ ⟨P, rfl⟩
  let e := Equiv.funUnique (Fin 1) X
  let g := Equiv.funUnique (Fin 1) Y
  refine le_trans ?_ (lmRate_le_lmCapacity W (logMetric q) (P.map e))
  refine le_lmRate _ _ _ fun Q hQ => ?_
  let Q' := Q.map (fun ab => (e.symm ab.1, g.symm ab.2))
  have hP : (P.map e).map e.symm = P := by
    rw [Bridge.map_comp_eq]
    exact probDist_ext_mean fun f => by rw [sum_map_mul]; simp
  have htrans (x : X) (y : Y) : (W.power 1).trans (e.symm x) (g.symm y) = W.trans x y := by
    simp [DMC.power, e, g]
  have hscore (x : X) (y : Y) :
      wordScore (logMetric q) (e.symm x) (g.symm y) = logMetric q x y := by
    simp [wordScore, e, g]
  have hjoint (f : (Fin 1 → X) × (Fin 1 → Y) → ℝ) :
      ∑ ab, ((W.power 1).joint P).pmf ab * f ab =
        ∑ ab, (W.joint (P.map e)).pmf ab * f (e.symm ab.1, g.symm ab.2) := by
    have h1 (x : Fin 1 → X) : ∑ y, (W.power 1).trans x y * f (x, y) =
        ∑ y, W.trans (e x) y * f (e.symm (e x), g.symm y) := by
      rw [← g.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← htrans (e x) y, e.symm_apply_apply]
    simp only [Fintype.sum_prod_type, DMC.joint, mul_assoc, ← Finset.mul_sum]
    simp_rw [h1]
    exact (sum_map_mul P e (fun x => ∑ y, W.trans x y * f (e.symm x, g.symm y))).symm
  have hQ' : LMFeasible (W.power 1) (wordScore (logMetric q)) P Q' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [fst_map_pair, hQ.fst, hP]
    · refine probDist_ext_mean fun f => ?_
      rw [snd_map_pair, hQ.snd, sum_map_mul, ← snd_sum_mul, ← snd_sum_mul,
        hjoint (fun ab => f ab.2)]
    · rw [hjoint fun ab => wordScore (logMetric q) ab.1 ab.2]
      have h1 := sum_map_mul Q (fun ab : X × Y => (e.symm ab.1, g.symm ab.2))
        (fun cd => wordScore (logMetric q) cd.1 cd.2)
      refine le_of_le_of_eq ?_ h1.symm
      simp only [hscore]
      exact hQ.score
  refine (lmRate_le _ _ _ hQ').trans ?_
  exact mul_le_mul_of_nonneg_left (mutualInfo_map_both_le Q _ _) (Real.log_pos one_lt_two).le

section StrictGain

/-- The channel of Scarlett, Somekh-Baruch, Martinez and Guillén i Fàbregas. -/
noncomputable def gainChannel : DMC Bool (Fin 3) where
  trans x y := if x then ![0.1, 0.1, 0.8] y else ![0.97, 0.03, 0] y
  nonneg x y := by cases x <;> fin_cases y <;> norm_num
  sum_one x := by cases x <;> norm_num [Fin.sum_univ_three]

/-- Its decoding metric. -/
noncomputable def gainMetric (x : Bool) (y : Fin 3) : ℝ := if x then ![1, 0.5, 1.36] y else 1

theorem gainMetric_pos (x : Bool) (y : Fin 3) : 0 < gainMetric x y := by
  cases x <;> fin_cases y <;> norm_num [gainMetric]

/-- Scarlett, Somekh-Baruch, Martinez and Guillén i Fàbregas, "A counter-example to the
mismatched decoding converse for binary-input discrete memoryless channels", IEEE Trans. Inf.
Theory 61(10), 2015 (read as arXiv:1508.02374), eq. (10): the single-letter LM rate of the
channel is at most 0.136900 nats. This is a published numerical bound. -/
def GainSingleLetterBound : Prop := lmCapacity gainChannel (logMetric gainMetric) ≤ 0.136900

/-- The same paper, eq. (11): the superposition-coding rate 0.137998 nats is achievable. The
manuscript re-evaluates this rate with interval arithmetic. -/
def GainAchievableRate : Prop := 0.137998 ≤ mismatchCapacity gainChannel gainMetric

/-- Corollary 4: some finite block length beats the single-letter LM rate. -/
theorem strict_multiletter_gain (hCN : CsiszarNarayanAchievability.{0, 0})
    (hU : GainSingleLetterBound) (hL : GainAchievableRate) :
    Tendsto (kLetterLM gainChannel gainMetric) atTop
        (𝓝 (mismatchCapacity gainChannel gainMetric)) ∧
      0.137998 ≤ mismatchCapacity gainChannel gainMetric ∧
      kLetterLM gainChannel gainMetric 1 ≤ 0.136900 ∧
      ∃ k ≥ 1, kLetterLM gainChannel gainMetric 1 < kLetterLM gainChannel gainMetric k := by
  obtain ⟨heq, hlim⟩ := capacity_eq_of_binaryInput hCN gainChannel gainMetric gainMetric_pos
  have h1 : kLetterLM gainChannel gainMetric 1 ≤ 0.136900 :=
    (kLetterLM_one_le gainChannel gainMetric_pos).trans hU
  refine ⟨hlim, hL, h1, ?_⟩
  have h2 : (0.1369 : ℝ) < multiLetterLM gainChannel gainMetric := by
    rw [← heq]
    exact lt_of_lt_of_le (by norm_num) hL
  obtain ⟨k, hk, hlt⟩ := exists_lt_kLetterLM h2
  exact ⟨k, hk, h1.trans_lt (lt_of_le_of_lt (by norm_num) hlt)⟩

end StrictGain

section Instances

/-! The three cited propositions, checked on the channels with a single input letter. -/

variable (W : DMC Unit Y) (q : Unit → Y → ℝ)

theorem unit_kLetterLM (k : ℕ) : kLetterLM W q k = 0 := by
  refine le_antisymm ?_ (kLetterLM_nonneg W q k)
  have h := kLetterLM_le_log_card W q k
  simpa using h

theorem unit_failureProb {n : ℕ} (E : Fin 1 → (Fin n → Y) → Prop) (h : ∀ y, ¬ E 0 y)
    (c : Fin 1 → Fin n → Unit) (m : Fin 1) : failureProb W c E m = 0 := by
  classical
  rw [Subsingleton.elim m 0]
  unfold failureProb
  exact Finset.sum_eq_zero fun y _ => if_neg (h y)

theorem unit_achievability (k : ℕ) (R : ℝ) (hR : R < kLetterLM W q k) :
    ∃ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (c : Fin M → Fin n → Unit), 0 < M ∧
      R ≤ Real.log M / n ∧
        ∀ m, failureProb W c (DecodingError q c) m ≤ Real.exp (-(κ * n)) := by
  rw [unit_kLetterLM] at hR
  refine ⟨1, one_pos, 0, fun n _ => ⟨1, fun _ _ => (), one_pos, by simpa using hR.le, fun m => ?_⟩⟩
  rw [unit_failureProb W _ (fun y ⟨j, hj, _⟩ => hj (Subsingleton.elim _ _))]
  exact (Real.exp_pos _).le

end Instances

end InfoTheory.PaperProofs.MismatchMultiletterLM
