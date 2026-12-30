import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Coupling

/-! Theorem 2: the finite-length converse, from expurgation to the LM rate. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

open InfoTheory.Bridge
open InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

/-- Letters with the same metric class. -/
def metricSetoid (s : X → Y → ℝ) : Setoid X where
  r := MetricEquivalent s
  iseqv :=
    { refl := fun x y v => by simp [scoreDiff]
      symm := fun {x z} h => (metricEquivalent_symm s x z).1 h
      trans := fun {x z w} h₁ h₂ y v => by
        have h₁' := h₁ y v
        have h₂' := h₂ y v
        unfold scoreDiff at *
        linarith }

/-- A fixed representative of the metric class of a letter. -/
noncomputable def classRep (s : X → Y → ℝ) (x : X) : X :=
  (Quotient.mk (metricSetoid s) x).out

theorem classRep_eq_iff (s : X → Y → ℝ) (x z : X) :
    classRep s x = classRep s z ↔ MetricEquivalent s x z := by
  unfold classRep
  rw [Quotient.out_inj]
  exact Quotient.eq (r := metricSetoid s)

theorem wordAdvantage_eq_sum (s : X → Y → ℝ) (x z : Fin n → X) (y : Fin n → Y) :
    wordAdvantage s x z y = ∑ i, scoreDiff s (x i) (z i) (y i) := by
  simp [wordAdvantage, wordScore, scoreDiff, Finset.sum_sub_distrib]

theorem wordAdvantage_symm (s : X → Y → ℝ) (x z : Fin n → X) (y : Fin n → Y) :
    wordAdvantage s z x y = -wordAdvantage s x z y := by
  unfold wordAdvantage
  ring

/-- Words with the same class word differ by a constant score. -/
theorem wordAdvantage_const (s : X → Y → ℝ) (x z : Fin n → X)
    (h : (fun i => classRep s (x i)) = fun i => classRep s (z i)) (y v : Fin n → Y) :
    wordAdvantage s x z y = wordAdvantage s x z v := by
  rw [wordAdvantage_eq_sum, wordAdvantage_eq_sum]
  exact Finset.sum_congr rfl fun i _ => (classRep_eq_iff s _ _).1 (congrFun h i) _ _

open Classical in
/-- The uniform law on a nonempty code. -/
noncomputable def uniformOn {A : Type*} [Fintype A] (C : Finset A)
    (hC : C.Nonempty) : ProbDist A where
  pmf x := if x ∈ C then 1 / (C.card : ℝ) else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    have h : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_ne_zero
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    field_simp

theorem mem_of_uniformOn {A : Type*} [Fintype A] {C : Finset A}
    {hC : C.Nonempty} {x : A} (h : (uniformOn C hC).pmf x ≠ 0) : x ∈ C := by
  by_contra hx
  exact h (if_neg hx)

theorem entropy_uniformOn {A : Type*} [Fintype A] (C : Finset A)
    (hC : C.Nonempty) : Real.log 2 * shannonEntropy (uniformOn C hC) = Real.log C.card := by
  classical
  have h : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hterm (x : A) : negPLogP ((uniformOn C hC).pmf x) =
      if x ∈ C then 1 / (C.card : ℝ) * log2 C.card else 0 := by
    by_cases hx : x ∈ C
    · have hp : ¬ (1 / (C.card : ℝ) ≤ 0) := not_le.mpr (by positivity)
      simp only [uniformOn, if_pos hx, negPLogP, if_neg hp]
      unfold log2
      rw [one_div, Real.log_inv]
      ring
    · simp [uniformOn, hx, negPLogP]
  unfold shannonEntropy
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc (C.card : ℝ), mul_one_div_cancel h.ne', one_mul, log_two_mul_log2]

theorem miNats_eq {A B : Type*} [Fintype A] [Fintype B] (Q : ProbDist (A × B)) :
    miNats Q = Real.log 2 * shannonEntropy Q.fst - Real.log 2 * condEntropy Q := by
  unfold miNats mutualInfo condEntropy
  ring

/-- At most one codeword is accepted at each output. -/
theorem accepted_unique (s : X → Y → ℝ) (C : Finset (Fin n → X)) {x z : Fin n → X}
    (hx : x ∈ C) (hz : z ∈ C) {y : Fin n → Y} (h₁ : ¬ scoreErrorEvent s C x y)
    (h₂ : ¬ scoreErrorEvent s C z y) : z = x := by
  by_contra hne
  have a : ¬ 0 ≤ wordAdvantage s x z y := fun h => h₁ ⟨z, hz, hne, h⟩
  have b : ¬ 0 ≤ wordAdvantage s z x y := fun h => h₂ ⟨x, hx, Ne.symm hne, h⟩
  rw [wordAdvantage_symm] at b
  linarith

/-- The class map separates a code whose error probabilities are all below one. -/
theorem classRep_injOn [Nonempty Y] (W : DMC X Y) (s : X → Y → ℝ) (C : Finset (Fin n → X))
    {ε : ℝ} (hε : ε < 1) (herr : ∀ u ∈ C, pprob (outLaw W u) (scoreErrorEvent s C u) ≤ ε) :
    Set.InjOn (fun (x : Fin n → X) i => classRep s (x i)) (C : Set (Fin n → X)) := by
  classical
  have key (x z : Fin n → X) (hx : x ∈ C) (hz : z ∈ C) (hne : z ≠ x)
      (h : ∀ y, 0 ≤ wordAdvantage s x z y) : False := by
    have hall : pprob (outLaw W x) (scoreErrorEvent s C x) = 1 := by
      unfold pprob
      refine Eq.trans (congrArg _ (funext fun y => ?_)) (pmean_const (outLaw_isLaw W x) (1 : ℝ))
      exact if_pos ⟨z, hz, hne, h y⟩
    linarith [herr x hx]
  intro x hx z hz h
  by_contra hne
  let y₀ : Fin n → Y := fun _ => Classical.arbitrary Y
  rcases le_total 0 (wordAdvantage s x z y₀) with h₀ | h₀
  · exact key x z hx hz (Ne.symm hne) fun y => (wordAdvantage_const s x z h y y₀).symm ▸ h₀
  · refine key z x hz hx hne fun y => ?_
    rw [wordAdvantage_symm, wordAdvantage_const s x z h y y₀]
    linarith

open Classical in
/-- The error probability averaged over a uniformly chosen codeword. -/
theorem joint_bad_le (W : DMC X Y) (s : X → Y → ℝ) (C : Finset (Fin n → X))
    (hC : C.Nonempty) {ε' : ℝ}
    (herr : ∀ u ∈ C, pprob (outLaw W u) (scoreErrorEvent s C u) ≤ ε') :
    ∑ ab, ((W.power n).joint (uniformOn C hC)).pmf ab *
      (if scoreErrorEvent s C ab.1 ab.2 then (1 : ℝ) else 0) ≤ ε' := by
  rw [Fintype.sum_prod_type]
  have hrow (x : Fin n → X) : ∑ y, ((W.power n).joint (uniformOn C hC)).pmf (x, y) *
      (if scoreErrorEvent s C x y then (1 : ℝ) else 0) =
      (uniformOn C hC).pmf x * pprob (outLaw W x) (scoreErrorEvent s C x) := by
    rw [← outputSum_eq_pprob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [DMC.joint, mul_ite, mul_one, mul_zero]
  simp_rw [hrow]
  calc _ ≤ ∑ x, (uniformOn C hC).pmf x * ε' := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ C
        · exact mul_le_mul_of_nonneg_left (herr x hx) ((uniformOn C hC).nonneg x)
        · simp [uniformOn, hx]
    _ = ε' := by rw [← Finset.sum_mul, (uniformOn C hC).sum_one, one_mul]

/-- Steps 2 and 5 for one feasible law: disagreement `δ₁` in the class words and error at
most `ε'` bound the information of the law from below. -/
theorem feasible_information_ge [Nonempty X] [Nonempty Y] [DecidableEq X] (W : DMC X Y)
    (s : X → Y → ℝ) (hn : 0 < n) (C : Finset (Fin n → X)) (hC : C.Nonempty) {ε' δ₁ : ℝ}
    (hε : ε' < 1) (herr : ∀ u ∈ C, pprob (outLaw W u) (scoreErrorEvent s C u) ≤ ε')
    (Q : ProbDist ((Fin n → X) × (Fin n → Y)))
    (hQ : LMFeasible (W.power n) (wordScore s) (uniformOn C hC) Q)
    (hdis : ∑ w, (competitorLaw ((W.power n).joint (uniformOn C hC)) Q hQ.snd).pmf w *
      classHamming s w.1 w.2.2 ≤ n * δ₁) (hδ : ε' + δ₁ ≤ 1 / 2) :
    Real.log C.card - n * (Real.binEntropy (ε' + δ₁) +
      (ε' + δ₁) * Real.log (Fintype.card X)) ≤ miNats Q := by
  classical
  set J := (W.power n).joint (uniformOn C hC) with hJ
  set R := competitorLaw J Q hQ.snd with hR
  let φ : (Fin n → Y) → Fin n → X := fun y =>
    if h : ∃ x ∈ C, ¬ scoreErrorEvent s C x y then h.choose else fun _ => Classical.arbitrary X
  have hφ (x : Fin n → X) (hx : x ∈ C) (y : Fin n → Y) (h : ¬ scoreErrorEvent s C x y) :
      φ y = x := by
    have hex : ∃ x ∈ C, ¬ scoreErrorEvent s C x y := ⟨x, hx, h⟩
    simp only [φ, dif_pos hex]
    exact accepted_unique s C hx hex.choose_spec.1 h hex.choose_spec.2
  have hQC (ab : (Fin n → X) × (Fin n → Y)) (h : Q.pmf ab ≠ 0) : ab.1 ∈ C := by
    refine mem_of_uniformOn (hC := hC) fun h0 => h ?_
    rw [← hQ.fst] at h0
    exact le_antisymm (h0 ▸ Known.pmf_le_fst Q ab.1 ab.2) (Q.nonneg ab)
  have hJC (ab : (Fin n → X) × (Fin n → Y)) (h : J.pmf ab ≠ 0) : ab.1 ∈ C :=
    mem_of_uniformOn (hC := hC) (left_ne_zero_of_mul h)
  let bad (x : Fin n → X) (y : Fin n → Y) : ℝ := if scoreErrorEvent s C x y then 1 else 0
  have hbad : ∑ ab, J.pmf ab * bad ab.1 ab.2 ≤ ε' := joint_bad_le W s C hC herr
  have hsymb : (∑ ab, Q.pmf ab * ∑ i, (if classRep s (φ ab.2 i) ≠ classRep s (ab.1 i)
      then (1 : ℝ) else 0)) ≤ n * (ε' + δ₁) := by
    rw [← competitorLaw_right J Q hQ.snd (fun z y => ∑ i, (if classRep s (φ y i) ≠
      classRep s (z i) then (1 : ℝ) else 0))]
    have hpt (w : (Fin n → X) × (Fin n → Y) × (Fin n → X)) :
        R.pmf w * (∑ i, (if classRep s (φ w.2.1 i) ≠ classRep s (w.2.2 i) then (1 : ℝ) else 0)) ≤
        n * (R.pmf w * bad w.1 w.2.1) + R.pmf w * classHamming s w.1 w.2.2 := by
      by_cases h0 : R.pmf w = 0
      · simp [h0]
      have hx : w.1 ∈ C := by
        refine hJC (w.1, w.2.1) fun h => h0 ?_
        change J.pmf (w.1, w.2.1) * _ / _ = 0
        rw [h, zero_mul, zero_div]
      have hle : (∑ i, (if classRep s (φ w.2.1 i) ≠ classRep s (w.2.2 i) then (1 : ℝ) else 0)) ≤
          n * bad w.1 w.2.1 + classHamming s w.1 w.2.2 := by
        have hH : 0 ≤ classHamming s w.1 w.2.2 := Finset.sum_nonneg fun i _ => by
          unfold classDisagreement; split_ifs <;> norm_num
        by_cases hb : scoreErrorEvent s C w.1 w.2.1
        · simp only [bad, if_pos hb, mul_one]
          refine le_add_of_le_of_nonneg ?_ hH
          calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                split_ifs <;> norm_num
            _ = n := by simp
        · simp only [bad, if_neg hb, mul_zero, zero_add, hφ w.1 hx w.2.1 hb]
          refine (Finset.sum_congr rfl fun i _ => ?_).le
          unfold classDisagreement
          by_cases he : MetricEquivalent s (w.1 i) (w.2.2 i)
          · rw [if_pos he, if_neg (not_not.mpr ((classRep_eq_iff s _ _).2 he))]
          · rw [if_neg he, if_pos (fun h => he ((classRep_eq_iff s _ _).1 h))]
      calc _ ≤ R.pmf w * (n * bad w.1 w.2.1 + classHamming s w.1 w.2.2) :=
            mul_le_mul_of_nonneg_left hle (R.nonneg w)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun w _ => hpt w).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, competitorLaw_left J Q hQ.snd bad, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg n)) hdis
  have hF := symbolFano hn Q (classRep s) (C : Set (Fin n → X)) hQC
    (classRep_injOn W s C hε herr) φ hsymb hδ
  rw [miNats_eq, hQ.fst, entropy_uniformOn]
  linarith

/-- Step 1: half of the messages have distinct codewords and error probability at most
twice the average within the reduced code. -/
theorem exists_expurgated {M : ℕ} (hM : 0 < M) (W : DMC X Y) {q : X → Y → ℝ}
    (hq : ∀ x y, 0 < q x y) (c : Fin M → Fin n → X) (hε : 2 * averageError W q c < 1) :
    ∃ C : Finset (Fin n → X), (M : ℝ) / 2 ≤ C.card ∧ ∀ u ∈ C,
      pprob (outLaw W u) (scoreErrorEvent (logMetric q) C u) ≤ 2 * averageError W q c := by
  classical
  set e := averageError W q c with he
  let f (m : Fin M) := failureProb W c (DecodingError q c) m
  have hf0 (m : Fin M) : 0 ≤ f m := failureProb_nonneg W c _ m
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsum : ∑ m, f m = M * e := by
    rw [he]
    unfold averageError averageFailure
    field_simp
    rfl
  have he0 : 0 ≤ e := averageFailure_nonneg W c _
  let G : Finset (Fin M) := Finset.univ.filter fun m => f m ≤ 2 * e
  let bad : Finset (Fin M) := Finset.univ.filter fun m => ¬ f m ≤ 2 * e
  have hcard : (G.card : ℝ) + bad.card = M := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun m => f m ≤ 2 * e)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hbad : (bad.card : ℝ) ≤ M / 2 := by
    rcases he0.eq_or_lt with h0 | h0
    · have hz : bad = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun m _ => not_not.mpr ?_
        have hle := Finset.single_le_sum (fun m _ => hf0 m) (Finset.mem_univ m)
        rw [hsum, ← h0, mul_zero] at hle
        rw [← h0, mul_zero]
        exact hle
      rw [hz]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have h1 : (bad.card : ℝ) * (2 * e) ≤ M * e := by
        rw [← hsum]
        calc (bad.card : ℝ) * (2 * e) = ∑ _m ∈ bad, 2 * e := by simp
          _ ≤ ∑ m ∈ bad, f m := Finset.sum_le_sum fun m hm =>
              (not_le.mp (Finset.mem_filter.mp hm).2).le
          _ ≤ ∑ m, f m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun m _ _ => hf0 m
      have h2 : (bad.card : ℝ) * 2 ≤ M := by
        refine le_of_mul_le_mul_right ?_ h0
        linarith
      linarith
  have hinj : Set.InjOn c (G : Set (Fin M)) := by
    intro m hm j _ hmj
    by_contra hne
    have hall : f m = 1 := by
      rw [← (W.power n).sum_one (c m)]
      refine Finset.sum_congr rfl fun y _ => if_pos ⟨j, Ne.symm hne, ?_⟩
      rw [hmj]
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
    linarith
  refine ⟨G.image c, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    linarith
  · intro u hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    refine le_trans ?_ (Finset.mem_filter.mp hm).2
    rw [← outputSum_eq_pprob]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hA : scoreErrorEvent (logMetric q) (G.image c) (c m) y
    · obtain ⟨z, hz, hne, hadv⟩ := id hA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      have hD : DecodingError q c m y :=
        ⟨j, fun h => hne (h ▸ rfl), (wordMetric_le_iff hq _ _ y).2 hadv⟩
      rw [if_pos hA, if_pos hD]
    · rw [if_neg hA]
      split_ifs
      exacts [(W.power n).nonneg _ _, le_rfl]

theorem logWordMetric_eq {q : X → Y → ℝ} (hq : ∀ x y, 0 < q x y) (n : ℕ) :
    (fun (x : Fin n → X) (y : Fin n → Y) => Real.log (wordMetric q x y)) =
      wordScore (logMetric q) := by
  funext x y
  exact log_wordMetric hq x y

theorem lmRate_le_mul_kLetterLM [Nonempty X] (W : DMC X Y) {q : X → Y → ℝ}
    (hq : ∀ x y, 0 < q x y) (hn : 0 < n) (P : ProbDist (Fin n → X)) :
    lmRate (W.power n) (wordScore (logMetric q)) P ≤ n * kLetterLM W q n := by
  have h := lmRate_le_lmCapacity (W.power n) (wordScore (logMetric q)) P
  unfold kLetterLM
  rw [logWordMetric_eq hq]
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rwa [mul_div_cancel₀ _ hn']

/-- Score feasibility in terms of the competitor law. -/
theorem competitor_score_nonneg (W : DMC X Y) (s : X → Y → ℝ) (P : ProbDist (Fin n → X))
    (Q : ProbDist ((Fin n → X) × (Fin n → Y))) (hQ : LMFeasible (W.power n) (wordScore s) P Q) :
    0 ≤ ∑ w, (competitorLaw ((W.power n).joint P) Q hQ.snd).pmf w *
      wordAdvantage s w.1 w.2.2 w.2.1 := by
  simp only [wordAdvantage, mul_sub, Finset.sum_sub_distrib]
  rw [competitorLaw_right _ Q hQ.snd (wordScore s), competitorLaw_left _ Q hQ.snd (wordScore s)]
  exact sub_nonneg.mpr hQ.score

/-- Theorem 2, the finite-length converse. -/
theorem finiteLengthConverse [Nonempty X] [Nonempty Y] (W : DMC X Y) {q : X → Y → ℝ}
    (hq : ∀ x y, 0 < q x y) (cert : DriftCertificate W (logMetric q)) {M : ℕ} (hn : 0 < n)
    (hM : 0 < M) (c : Fin M → Fin n → X) (τ : ℝ) (hτ : 0 < τ ∧ τ ≤ √(n : ℝ)) :
    let D := contiguityConstant cert.redrawChannel W
    let B := scoreOscillation (logMetric q)
    let p := Real.exp (τ ^ 2 * D / 2) * √(2 * averageError W q c)
    let δ := 2 * averageError W q c + B / (cert.margin * τ) * √(p / (1 - p))
    p < 1 → δ ≤ 1 / 2 →
      Real.log M ≤ n * kLetterLM W q n +
        n * (Real.binEntropy δ + δ * Real.log (Fintype.card X)) + Real.log 2 := by
  classical
  intro D B p δ hp hδ
  have hD : 0 ≤ D := contiguityConstant_nonneg W cert.redrawChannel cert.supported
  have he0 : 0 ≤ 2 * averageError W q c :=
    mul_nonneg zero_le_two (averageFailure_nonneg W c _)
  have he : 2 * averageError W q c < 1 := by
    have h1 : √(2 * averageError W q c) ≤ p :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_exp (by positivity))
    have h2 := (Real.sqrt_lt' one_pos).1 (h1.trans_lt hp)
    simpa using h2
  obtain ⟨C, hcard, herr⟩ := exists_expurgated hM W hq c he
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hCpos : (0 : ℝ) < C.card := (by positivity : (0 : ℝ) < M / 2).trans_le hcard
  have hC : C.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hCpos)
  have hrate : Real.log C.card - n * (Real.binEntropy δ + δ * Real.log (Fintype.card X)) ≤
      lmRate (W.power n) (wordScore (logMetric q)) (uniformOn C hC) := by
    refine le_lmRate _ _ _ fun Q hQ => ?_
    set J := (W.power n).joint (uniformOn C hC) with hJ
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx : (competitorLaw J Q hQ.snd).map (fun w => w.1) = uniformOn C hC := by
      rw [competitorLaw_map_fst, hJ, joint_fst]
    have hz : (competitorLaw J Q hQ.snd).map (fun w => w.2.2) = uniformOn C hC := by
      rw [competitorLaw_map_competitor, hQ.fst]
    have hmem (f : (Fin n → X) × (Fin n → Y) × (Fin n → X) → Fin n → X)
        (hf : (competitorLaw J Q hQ.snd).map f = uniformOn C hC) (w)
        (hw : (competitorLaw J Q hQ.snd).pmf w ≠ 0) : f w ∈ C := by
      refine mem_of_uniformOn (hC := hC) fun h0 => hw ?_
      rw [← hf, map_pmf_eq] at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg
        ((competitorLaw J Q hQ.snd).nonneg a) (by split_ifs <;> norm_num)).1 h0 w
          (Finset.mem_univ w)
      simpa using this
    have hd := finiteConverse_disagreement W (logMetric q) cert (competitorLaw J Q hQ.snd)
      (fun w => w.1) (fun w => w.2.2) (fun w => w.2.1) (hx.trans hz.symm)
      ((competitorLaw_mapPair J Q hQ.snd).trans (by rw [hx]))
      (competitor_score_nonneg W (logMetric q) _ Q hQ) C (hmem _ hx) (hmem _ hz) hn τ hτ
      (2 * averageError W q c) herr hp
    rw [div_le_iff₀ hn', mul_comm _ (n : ℝ)] at hd
    exact feasible_information_ge W (logMetric q) hn C hC he herr Q hQ hd hδ
  have hlog : Real.log M ≤ Real.log C.card + Real.log 2 := by
    rw [← Real.log_mul hCpos.ne' two_ne_zero]
    exact Real.log_le_log hM' (by linarith)
  have hn2 := lmRate_le_mul_kLetterLM W hq hn (uniformOn C hC)
  linarith

end InfoTheory.PaperProofs.MismatchMultiletterLM
