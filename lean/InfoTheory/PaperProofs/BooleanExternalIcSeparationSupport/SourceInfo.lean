import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Source

/-! External information of the source protocol, and Lemma 6. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {k h : ℕ}

theorem mean_indicator_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (s : Ω) :
    mean (fun u : Ω => if u = s then (1 : ℝ) else 0) = (Fintype.card Ω : ℝ)⁻¹ := by
  simp [mean]

/-- The layers at which the walk uses fresh private coins. -/
def freeLayers (x : AliceInput k h) (y : BobInput k h) : Finset (Fin h) := {x.1.1, y.1.1}ᶜ

theorem freeLayers_card (x : AliceInput k h) (y : BobInput k h) :
    (freeLayers x y).card = h - 2 := by
  have hne : x.1.1 ≠ y.1.1 := fun e => layers_ne x y (congrArg Fin.val e)
  rw [freeLayers, Finset.card_compl, Finset.card_pair hne, Fintype.card_fin]

theorem two_le_height (y : BobInput k h) : 2 ≤ h := by
  have h1 := y.1.1.2
  have h2 := y.1.2.pos
  omega

/-- The walk equals `w` exactly when `w` follows both prescriptions and the fresh coins of the
speakers equal `w` at the other layers. -/
theorem srcWalk_eq_iff (x : AliceInput k h) (y : BobInput k h)
    (r : (Fin h → Label k) × (Fin h → Label k)) (w : Fin h → Label k) :
    srcWalk x y r = w ↔ (FollowsA x w ∧ FollowsB y w) ∧
      ∀ ℓ ∈ freeLayers x y, (if Even (ℓ : ℕ) then r.1 ℓ else r.2 ℓ) = w ℓ := by
  have hfresh (ℓ : Fin h) (hℓ : ℓ ∈ freeLayers x y) :
      pathNext x y (freshLabel r) ℓ (takeBits w ℓ ℓ.2.le) =
        if Even (ℓ : ℕ) then r.1 ℓ else r.2 ℓ := by
    simp only [freeLayers, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hℓ
    have h1 : (ℓ : ℕ) ≠ x.1.1 := fun e => hℓ.1 (Fin.ext e)
    have h2 : (ℓ : ℕ) ≠ y.1.1 := fun e => hℓ.2 (Fin.ext e)
    unfold pathNext
    rw [dite_eq_right h1, dite_eq_right h2]
    unfold freshLabel labelAt
    simp only [ℓ.2, ↓reduceDIte]
  have hA : pathNext x y (freshLabel r) x.1.1 (takeBits w x.1.1 x.1.1.2.le) =
      x.2 (takeBits w x.1.1 x.1.1.2.le) := by
    unfold pathNext
    rw [dite_eq_left rfl]
    rfl
  have hB : pathNext x y (freshLabel r) y.1.1 (takeBits w y.1.1 y.1.1.2.le) =
      y.2 (takeBits w y.1.1 y.1.1.2.le) := by
    unfold pathNext
    rw [dite_eq_right (layers_ne x y).symm, dite_eq_left rfl]
    rfl
  constructor
  · rintro rfl
    refine ⟨walk_follows x y _, fun ℓ hℓ => ?_⟩
    have h1 := (histRun_eq_iff (pathNext x y (freshLabel r)) (srcWalk x y r)).mp rfl ℓ ℓ.2
    rw [← hfresh ℓ hℓ] at *
    exact h1
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine (histRun_eq_iff _ _).mpr fun t ht => ?_
    by_cases ha : (⟨t, ht⟩ : Fin h) ∈ freeLayers x y
    · exact (hfresh ⟨t, ht⟩ ha).trans (h3 _ ha)
    · simp only [freeLayers, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
        not_not] at ha
      rcases ha with ha | ha
      · subst_vars
        have e : t = x.1.1 := congrArg Fin.val ha
        subst e
        exact hA.trans h1.symm
      · have e : t = y.1.1 := congrArg Fin.val ha
        subst e
        exact hB.trans h2.symm

/-- Probability that the fresh coins take prescribed values at the layers in `F`. -/
theorem fresh_mean (w : Fin h → Label k) (F : Finset (Fin h)) :
    mean (fun r : (Fin h → Label k) × (Fin h → Label k) =>
      if ∀ ℓ ∈ F, (if Even (ℓ : ℕ) then r.1 ℓ else r.2 ℓ) = w ℓ then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ (4 * k * F.card))⁻¹ := by
  let φA : Fin h → Label k → ℝ := fun ℓ v =>
    if ℓ ∈ F ∧ Even (ℓ : ℕ) then (if v = w ℓ then 1 else 0) else 1
  let φB : Fin h → Label k → ℝ := fun ℓ v =>
    if ℓ ∈ F ∧ ¬ Even (ℓ : ℕ) then (if v = w ℓ then 1 else 0) else 1
  have h1 (r : (Fin h → Label k) × (Fin h → Label k)) :
      (if ∀ ℓ ∈ F, (if Even (ℓ : ℕ) then r.1 ℓ else r.2 ℓ) = w ℓ then (1 : ℝ) else 0) =
        (∏ ℓ, φA ℓ (r.1 ℓ)) * ∏ ℓ, φB ℓ (r.2 ℓ) := by
    split_ifs with hall
    · rw [Finset.prod_eq_one, Finset.prod_eq_one, one_mul]
      · intro ℓ _
        simp only [φB]
        split_ifs with h2 h3
        · rfl
        · have h4 := hall ℓ h2.1
          rw [ite_eq_right h2.2] at h4
          exact absurd h4 h3
        · rfl
      · intro ℓ _
        simp only [φA]
        split_ifs with h2 h3
        · rfl
        · have h4 := hall ℓ h2.1
          rw [ite_eq_left h2.2] at h4
          exact absurd h4 h3
        · rfl
    · push Not at hall
      obtain ⟨ℓ, hF, hne⟩ := hall
      by_cases he : Even (ℓ : ℕ)
      · rw [ite_eq_left he] at hne
        rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [φA, hF, he, hne]), zero_mul]
      · rw [ite_eq_right he] at hne
        rw [Finset.prod_eq_zero (s := Finset.univ) (f := fun ℓ => φB ℓ (r.2 ℓ))
          (Finset.mem_univ ℓ) (by simp only [φB, hF, he, hne]; simp), mul_zero]
  have hcard : (Fintype.card (Label k) : ℝ)⁻¹ = ((2 : ℝ) ^ (4 * k))⁻¹ := by simp
  have hA (ℓ : Fin h) : mean (φA ℓ) = if ℓ ∈ F ∧ Even (ℓ : ℕ) then ((2 : ℝ) ^ (4 * k))⁻¹ else 1 := by
    simp only [φA]
    split_ifs
    · rw [mean_indicator_eq, hcard]
    · exact mean_const 1
  have hB (ℓ : Fin h) : mean (φB ℓ) =
      if ℓ ∈ F ∧ ¬ Even (ℓ : ℕ) then ((2 : ℝ) ^ (4 * k))⁻¹ else 1 := by
    simp only [φB]
    split_ifs
    · rw [mean_indicator_eq, hcard]
    · exact mean_const 1
  simp only [h1]
  rw [mean_prod_type]
  simp only [mean_mul_left, mean_mul_right]
  rw [mean_pi, mean_pi, ← Finset.prod_mul_distrib]
  have h2 (ℓ : Fin h) : mean (φA ℓ) * mean (φB ℓ) =
      if ℓ ∈ F then ((2 : ℝ) ^ (4 * k))⁻¹ else 1 := by
    rw [hA, hB]
    by_cases hF : ℓ ∈ F <;> by_cases he : Even (ℓ : ℕ) <;> simp [hF, he]
  simp only [h2, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, inv_pow, pow_mul]

/-- The transcripts that some coins produce on given inputs with positive probability. -/
def Consistent (x : LiftedAlice k h) (y : LiftedBob k h) (T : Hist (srcLen k h)) : Prop :=
  (FollowsA x.1 (readLabels T h) ∧ FollowsB y.1 (readLabels T h)) ∧
    T = assemble (readLabels T h) (encGadget k (x.2 (readLeaf k h T)))
      (decide (gadgetBit (x.2 (readLeaf k h T)) (y.2 (readLeaf k h T)) = 1))

theorem source_run_eq_iff (x : LiftedAlice k h) (y : LiftedBob k h)
    (c : Unit × (Fin h → Label k) × (Fin h → Label k)) (T : Hist (srcLen k h)) :
    (sourceProtocol k h).run c x y (srcLen k h) = T ↔ Consistent x y T ∧
      ∀ ℓ ∈ freeLayers x.1 y.1,
        (if Even (ℓ : ℕ) then c.2.1 ℓ else c.2.2 ℓ) = readLabels T h ℓ := by
  have hlab (w : Fin h → Label k) (m : Hist (4 * k + 1)) (b : Bool) :
      readLabels (assemble w m b) h = w :=
    readLabels_assemble w m b le_rfl (by unfold srcLen; omega) le_rfl
  rw [source_run]
  constructor
  · intro hT
    have hw : srcWalk x.1 y.1 c.2 = readLabels T h := by rw [← hT, hlab]
    have h1 := (srcWalk_eq_iff x.1 y.1 c.2 _).mp hw
    refine ⟨⟨h1.1, ?_⟩, h1.2⟩
    unfold readLeaf
    rw [← hw]
    exact hT.symm
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hw := (srcWalk_eq_iff x.1 y.1 c.2 _).mpr ⟨h1, h3⟩
    rw [hw]
    exact h2.symm

open Classical in
/-- Given the inputs, every possible transcript has probability `2^{-4k(h-2)}`. -/
theorem source_flat (x : LiftedAlice k h) (y : LiftedBob k h) (T : Hist (srcLen k h)) :
    (∑ c, if (sourceProtocol k h).run c x y (srcLen k h) = T then
      (sourceProtocol k h).coins.pmf c else 0) =
      if Consistent x y T then ((2 : ℝ) ^ (4 * k * (h - 2)))⁻¹ else 0 := by
  have hpmf (c : Unit × (Fin h → Label k) × (Fin h → Label k)) :
      (sourceProtocol k h).coins.pmf c =
        (Fintype.card ((Fin h → Label k) × (Fin h → Label k)) : ℝ)⁻¹ := by
    simp only [Protocol.coins, sourceProtocol, ProbDist.prod, ProbDist.uniform, one_div,
      Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.card_unit, Nat.cast_one, inv_one, one_mul]
  by_cases hc : Consistent x y T
  · rw [ite_eq_left hc, ← freeLayers_card x.1 y.1, ← fresh_mean (readLabels T h)]
    unfold mean
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, hpmf, source_run_eq_iff, hc, true_and]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun c _ => ite_eq_right fun hT => hc ?_
    exact ((source_run_eq_iff x y c T).mp hT).1

section Marginal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- For a fixed first table the likelihood averages to one over the second table. -/
theorem plantedLikelihood_mean_right (V : Finset n) (U : Table n ι) (z : ZMod 2) :
    mean (fun W : Table n ι => plantedLikelihood V U W z) = 1 := by
  have h1 (W : Table n ι) : plantedLikelihood V U W z =
      ∏ i, if i ∈ V then 1 + bitSign z * gadgetKernel (U i) (W i) else 1 := by
    simp [plantedLikelihood, Finset.prod_ite_mem]
  simp only [h1]
  rw [mean_pi (fun i w => if i ∈ V then 1 + bitSign z * gadgetKernel (U i) w else 1)]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs
  · rw [mean_add, mean_const, mean_mul_left]
    have h2 : mean (gadgetKernel (U i)) = 0 := by rw [mean, gadgetKernel_rows, zero_div]
    rw [h2, mul_zero, add_zero]
  · exact mean_const 1

/-- Under the planted law every symbol of the first table is uniform. -/
theorem plantedLaw_symbol (η : ProbDist (X × Y)) (V : X → Y → Finset n) (i : n)
    (s : GadgetInput ι) :
    (∑ p, (plantedLaw η V).pmf p * if p.1.2 i = s then (1 : ℝ) else 0) =
      (Fintype.card (GadgetInput ι) : ℝ)⁻¹ := by
  rw [plantedLaw_sum η V (fun p => if p.1.2 i = s then (1 : ℝ) else 0)]
  have h1 (V : Finset n) (z : ZMod 2) : nullMean (fun U W : Table n ι =>
      plantedLikelihood V U W z * if U i = s then (1 : ℝ) else 0) =
        (Fintype.card (GadgetInput ι) : ℝ)⁻¹ := by
    unfold nullMean
    simp only [mean_mul_right, plantedLikelihood_mean_right, one_mul]
    have h2 (U : Table n ι) : (if U i = s then (1 : ℝ) else 0) =
        ∏ j, if j = i then (if U j = s then (1 : ℝ) else 0) else 1 := by
      rw [Finset.prod_ite_eq' Finset.univ i (fun j => if U j = s then (1 : ℝ) else 0)]
      simp
    simp only [h2]
    rw [mean_pi (fun j u => if j = i then (if u = s then (1 : ℝ) else 0) else 1)]
    have h3 (j : n) : mean (fun u : GadgetInput ι => if j = i then
        (if u = s then (1 : ℝ) else 0) else 1) =
          if j = i then (Fintype.card (GadgetInput ι) : ℝ)⁻¹ else 1 := by
      split_ifs
      · exact mean_indicator_eq s
      · exact mean_const 1
    simp only [h3, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [h1, sum_binary_field, ← Finset.sum_mul, η.sum_one]
  ring

end Marginal

/-- The external information of the one-sided source protocol. -/
theorem source_extInfo (η : ProbDist (AliceInput k h × BobInput k h)) :
    (4 * k + 1 : ℝ) ≤ (sourceProtocol k h).extInfo (srcLen k h)
        (plantedLaw (ι := Fin (4 * k)) η (validLeaves k h)) ∧
      (sourceProtocol k h).extInfo (srcLen k h)
        (plantedLaw (ι := Fin (4 * k)) η (validLeaves k h)) ≤ 12 * k + 2 := by
  classical
  obtain ⟨xy₀⟩ : Nonempty (AliceInput k h × BobInput k h) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := η.sum_one
    simp at this
  have hh := two_le_height xy₀.2
  set μ := plantedLaw (ι := Fin (4 * k)) η (validLeaves k h) with hμ
  have hδ : (0 : ℝ) < ((2 : ℝ) ^ (4 * k * (h - 2)))⁻¹ := by positivity
  obtain ⟨P, hP, hI⟩ := extInfo_flat (sourceProtocol k h).toProtocol (srcLen k h) μ hδ
    (fun xy T => by
      rw [source_flat]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl)
  rw [hI, log2_two_pow_inv]
  have hcast : ((4 * k * (h - 2) : ℕ) : ℝ) = 4 * k * h - 8 * k := by
    rw [Nat.cast_mul, Nat.cast_sub hh]
    push_cast
    ring
  have hup : shannonEntropy P ≤ 4 * k * h + (4 * k + 1) + 1 := by
    have h1 := shannonEntropy_le_log2_card P
    have h2 : (Fintype.card (Hist (srcLen k h)) : ℝ) = 2 ^ srcLen k h := by simp
    rw [h2, log2_two_pow] at h1
    exact_mod_cast h1
  have hle (T : Hist (srcLen k h)) :
      P.pmf T ≤ ((2 : ℝ) ^ (4 * k * (h - 2) + (4 * k + 1)))⁻¹ := by
    have h1 : P.pmf T ≤ ∑ p, μ.pmf p * (((2 : ℝ) ^ (4 * k * (h - 2)))⁻¹ *
        if p.1.2 (readLeaf k h T) = (encGadget k).symm (readMsg k h T) then (1 : ℝ) else 0) := by
      rw [hP]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg p)
      rw [source_flat]
      split_ifs with h2 h3 h3
      · rw [mul_one]
      · refine absurd ?_ h3
        have h4 := congrArg (readMsg k h) h2.2
        have h5 : readMsg k h (assemble (readLabels T h) (encGadget k (p.1.2 (readLeaf k h T)))
            (decide (gadgetBit (p.1.2 (readLeaf k h T)) (p.2.2 (readLeaf k h T)) = 1))) =
              encGadget k (p.1.2 (readLeaf k h T)) :=
          readMsg_assemble _ _ _ le_rfl (by unfold srcLen; omega)
        rw [h4.trans h5, Equiv.symm_apply_apply]
      · positivity
      · simp
    refine h1.trans (le_of_eq ?_)
    have h2 (p : LiftedAlice k h × LiftedBob k h) : μ.pmf p * (((2 : ℝ) ^ (4 * k * (h - 2)))⁻¹ *
        if p.1.2 (readLeaf k h T) = (encGadget k).symm (readMsg k h T) then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ (4 * k * (h - 2)))⁻¹ * (μ.pmf p *
          if p.1.2 (readLeaf k h T) = (encGadget k).symm (readMsg k h T) then (1 : ℝ) else 0) := by
      ring
    simp only [h2, ← Finset.mul_sum]
    rw [hμ, plantedLaw_symbol, gadgetInput_card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      pow_add _ (4 * k * (h - 2)), mul_inv]
  have hlow := entropy_ge_of_pmf_le P hle
  rw [log2_two_pow_inv, Nat.cast_add, hcast] at hlow
  push_cast at hlow
  rw [hcast]
  constructor <;> linarith

/-- Lemma 6. For every distribution on the inputs of the hidden layers game of height `h` the
lifted function has a strictly alternating one-bit-per-round protocol with constant public coins,
output determined by the transcript, zero error under the planted law, and external information
between `4k+1` and `12k+2` bits. -/
theorem source_protocol (k h : ℕ) (η : ProbDist (AliceInput k h × BobInput k h)) :
    ∃ π : BoolProtocol (LiftedAlice k h) (LiftedBob k h) (2 * srcLen k h) Unit
        (Fin h → Label k) (Fin h → Label k),
      (∀ r t T, π.owner r t T = decide (t % 2 = 0)) ∧
      π.error (plantedLaw (ι := Fin (4 * k)) η (validLeaves k h))
        (liftedFunction (validLeaves k h) (validLeaves_nonempty k h)) = 0 ∧
      (4 * k + 1 : ℝ) ≤ π.extInfo (2 * srcLen k h)
        (plantedLaw (ι := Fin (4 * k)) η (validLeaves k h)) ∧
      π.extInfo (2 * srcLen k h)
        (plantedLaw (ι := Fin (4 * k)) η (validLeaves k h)) ≤ 12 * k + 2 := by
  refine ⟨(sourceProtocol k h).alternate (srcOwner k h), fun _ _ _ => rfl, ?_, ?_⟩
  · rw [BoolProtocol.alternate_error _ (srcOwner k h) (fun _ _ _ => rfl)]
    exact source_error η
  · have h1 := (sourceProtocol k h).toProtocol.alternate_extInfo (srcOwner k h)
      (fun _ _ _ => rfl) (srcLen k h) (plantedLaw (ι := Fin (4 * k)) η (validLeaves k h))
    change (4 * k + 1 : ℝ) ≤ ((sourceProtocol k h).toProtocol.alternate (srcOwner k h)).extInfo
      _ _ ∧ ((sourceProtocol k h).toProtocol.alternate (srcOwner k h)).extInfo _ _ ≤ _
    rw [h1]
    exact source_extInfo η

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
