import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Envelope
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Profile

/-! The binary skew-symmetric channels and the erasure/symmetric pair. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge

variable {Y Z Y₁ Y₂ V : Type} [Fintype Y] [Fintype Z] [Fintype Y₁] [Fintype Y₂] [Fintype V]

/-! ### One-dimensional form of the difference functional -/

/-- The law with `P(X = 1) = q`. -/
def bv (q : ℝ) : Bool → ℝ := fun b => if b then q else 1 - q

lemma bv_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ bv q := by
  intro b; cases b <;> simp [bv] <;> linarith

lemma bv_mass (q : ℝ) : mass (bv q) = 1 := by simp [mass, bv]

/-- `g` is the difference functional of `W` as a function of `P(X = 1)`. -/
def IsDiff (W : BroadcastChannel Bool Y₁ Y₂) (g : ℝ → ℝ) : Prop :=
  ∀ q, 0 ≤ q → q ≤ 1 → ig (marg1 W) (marg2 W) (bv q) = g q

open Classical in
/-- The difference functional vanishes at the vertices of the simplex. -/
lemma ig_of_single {X : Type} [Fintype X] (A : DMC X Y) (B : DMC X Z) {v : X → ℝ} (x : X)
    (h1 : v x = 1) (h0 : ∀ y, y ≠ x → v y = 0) : ig A B v = 0 := by
  have e : v = Pi.single x 1 := by
    funext y
    by_cases h : y = x
    · subst h; rw [h1, Pi.single_eq_same]
    · rw [h0 y h, Pi.single_eq_of_ne h]
  unfold ig
  rw [Finset.sum_eq_single x (fun y _ h => by rw [h0 y h, zero_mul]) (by simp), h1, one_mul, ← e,
    sub_self]

variable {W : BroadcastChannel Bool Y₁ Y₂} {g : ℝ → ℝ}

lemma pmf_mem (P : ProbDist Bool) : P.pmf true ∈ Set.Icc (0 : ℝ) 1 := by
  have := P.sum_one
  rw [Fintype.sum_bool] at this
  exact ⟨P.nonneg _, by linarith [P.nonneg false]⟩

lemma frac_mem {v : Bool → ℝ} (hv : 0 ≤ v) : v true / mass v ∈ Set.Icc (0 : ℝ) 1 := by
  have m0 := mass_nonneg hv
  refine ⟨div_nonneg (hv true) m0, div_le_one_of_le₀ ?_ m0⟩
  have := hv false
  rw [mass_bool]; simpa using this

lemma IsDiff.ig (h : IsDiff W g) {v : Bool → ℝ} (hv : 0 ≤ v) :
    ig (marg1 W) (marg2 W) v = mass v * g (v true / mass v) := by
  rcases (mass_nonneg hv).eq_or_lt with z | hp
  · rw [eq_zero_of_mass hv z.symm]; simp [BcTwoConfidentialMessages.ig, mass]
  · obtain ⟨a, b⟩ := frac_mem hv
    have e : v = mass v • bv (v true / mass v) := by
      funext x
      have := mass_bool v
      cases x
      · simp only [bv, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, if_false]
        field_simp; linarith
      · simp only [bv, Pi.smul_apply, smul_eq_mul, if_true]; field_simp
    conv_lhs => rw [e]
    rw [ig_smul _ _ _ hp.le _ (bv_nonneg a b), h _ a b]

lemma IsDiff.gX (h : IsDiff W g) (P : ProbDist Bool) : gX W P = g (P.pmf true) := by
  have m1 : mass P.pmf = 1 := P.sum_one
  rw [gX_eq, h.ig P.nonneg, m1, one_mul, div_one]

lemma IsDiff.range (h : IsDiff W g) : Set.range (BcTwoConfidentialMessages.gX W) = g '' Set.Icc 0 1 := by
  ext r; constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P.pmf true, pmf_mem P, (h.gX P).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨bv q, bv_nonneg hq.1 hq.2, bv_mass q⟩, by rw [h.gX]; rfl⟩

lemma IsDiff.moreCapable (h : IsDiff W g) (h0 : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g q) :
    MoreCapable W := fun P => by
  rw [h.gX]; exact h0 _ (pmf_mem P)

/-- Every splitting value for receiver 2 is at most `C₂`. -/
lemma ig_split_le {X : Type} [Fintype X] [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) {n : V → X → ℝ}
    (hn : ∀ v, 0 ≤ n v) : ∑ v, ig (marg1 W) (marg2 W) (n v) - ig (marg1 W) (marg2 W) (∑ v, n v) ≤
      cs2 W * mass (∑ v, n v) := by
  have := cs_bound (marg2 W) (marg1 W) hn
  simp only [gam_swap (marg1 W) (marg2 W), Finset.sum_neg_distrib] at this
  rw [ig_diff]; unfold cs2; linarith

lemma ig_split_le' {X : Type} [Fintype X] [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) {n : V → X → ℝ}
    (hn : ∀ v, 0 ≤ n v) : ig (marg1 W) (marg2 W) (∑ v, n v) - ∑ v, ig (marg1 W) (marg2 W) (n v) ≤
      cs1 W * mass (∑ v, n v) := by
  have := cs_bound (marg1 W) (marg2 W) hn
  have e := ig_diff (marg1 W) (marg2 W) n
  unfold cs1; linarith

/-- `C₂` is attained by a splitting. -/
lemma cs2_attained {X : Type} [Fintype X] [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    ∃ (V : Type) (_ : Fintype V) (n : V → X → ℝ), (∀ v, 0 ≤ n v) ∧ mass (∑ v, n v) = 1 ∧
      cs2 W = ∑ v, ig (marg1 W) (marg2 W) (n v) - ig (marg1 W) (marg2 W) (∑ v, n v) := by
  obtain ⟨⟨V, _, P, hP⟩, _⟩ := cs_isGreatest (marg2 W) (marg1 W)
  refine ⟨V, inferInstance, fun v x => P.pmf (v, x), fun v x => P.nonneg _, ?_, ?_⟩
  · have := P.sum_one; rw [Fintype.sum_prod_type] at this; rw [mass_sum]; exact this
  · rw [ig_diff]; unfold cs2; rw [hP, csVal_law]
    simp only [gam_swap (marg1 W) (marg2 W), Finset.sum_neg_distrib]; ring

lemma cs1_attained {X : Type} [Fintype X] [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    ∃ (V : Type) (_ : Fintype V) (n : V → X → ℝ), (∀ v, 0 ≤ n v) ∧ mass (∑ v, n v) = 1 ∧
      cs1 W = ig (marg1 W) (marg2 W) (∑ v, n v) - ∑ v, ig (marg1 W) (marg2 W) (n v) := by
  obtain ⟨⟨V, _, P, hP⟩, _⟩ := cs_isGreatest (marg1 W) (marg2 W)
  refine ⟨V, inferInstance, fun v x => P.pmf (v, x), fun v x => P.nonneg _, ?_, ?_⟩
  · have := P.sum_one; rw [Fintype.sum_prod_type] at this; rw [mass_sum]; exact this
  · have e := ig_diff (marg1 W) (marg2 W) fun v x => P.pmf (v, x)
    unfold cs1; rw [hP, csVal_law]; linarith

/-- A family of vectors as weights and conditional probabilities. -/
lemma IsDiff.family (h : IsDiff W g) {n : V → Bool → ℝ} (hn : ∀ v, 0 ≤ n v)
    (h1 : mass (∑ v, n v) = 1) :
    (∀ v, 0 ≤ mass (n v)) ∧ ∑ v, mass (n v) = 1 ∧
    (∀ v, n v true / mass (n v) ∈ Set.Icc (0 : ℝ) 1) ∧
    ∑ v, BcTwoConfidentialMessages.ig (marg1 W) (marg2 W) (n v) =
      ∑ v, mass (n v) * g (n v true / mass (n v)) ∧
    BcTwoConfidentialMessages.ig (marg1 W) (marg2 W) (∑ v, n v) =
      g (∑ v, mass (n v) * (n v true / mass (n v))) := by
  refine ⟨fun v => mass_nonneg (hn v), by rw [← mass_sum]; exact h1, fun v => frac_mem (hn v),
    Finset.sum_congr rfl fun v _ => h.ig (hn v), ?_⟩
  rw [h.ig (sum_nonneg_fun _ hn), h1, one_mul, div_one, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases (mass_nonneg (hn v)).eq_or_lt with z | hp
  · rw [eq_zero_of_mass (hn v) z.symm]; simp
  · field_simp

/-! ### Skew-symmetric channels -/

/-- For a skew-symmetric difference function that is nonnegative on `[0, 1/2]`, both single-user
secrecy capacities equal `max_{0 ≤ t ≤ 1/2} g(t)/(1-t)`. -/
theorem skew_caps (h : IsDiff W g) (anti : ∀ t, g (1 - t) = -g t)
    (pos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g t) {l : ℝ}
    (hl : IsGreatest ((fun t => g t / (1 - t)) '' Set.Icc 0 (1 / 2)) l) : cs1 W = l ∧ cs2 W = l := by
  have l0 : 0 ≤ l := (div_nonneg (pos 0 ⟨le_rfl, by norm_num⟩) (by norm_num)).trans
    (hl.2 ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  have up : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ l * (1 - t) := by
    intro t ht
    rcases le_total t (1 / 2) with c | c
    · have := hl.2 ⟨t, ⟨ht.1, c⟩, rfl⟩
      dsimp only at this
      rwa [div_le_iff₀ (by linarith)] at this
    · have := pos (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rw [anti] at this
      exact (by linarith : g t ≤ 0).trans (mul_nonneg l0 (by linarith [ht.2]))
  have dn : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(l * t) ≤ g t := by
    intro t ht
    have := up (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [anti, show 1 - (1 - t) = t by ring] at this; linarith
  obtain ⟨t, ht, hv⟩ := hl.1
  dsimp only at hv
  have t1 : 0 < 1 - t := by linarith [ht.2]
  have gt : g t = l * (1 - t) := by rwa [div_eq_iff t1.ne'] at hv
  have t01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have t01' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.1]⟩
  have g0 : g 0 = 0 := by
    have := h.ig (v := 0) le_rfl
    have a := up 1 ⟨by norm_num, le_rfl⟩
    have b := dn 0 ⟨le_rfl, by norm_num⟩
    have c := anti 0
    have d := pos 0 ⟨le_rfl, by norm_num⟩
    have e := h 1 zero_le_one le_rfl
    have : BcTwoConfidentialMessages.ig (marg1 W) (marg2 W) (bv 1) = 0 :=
      ig_of_single _ _ true (by simp [bv]) fun y hy => by cases y <;> simp_all [bv]
    rw [this] at e
    rw [sub_zero] at c; linarith
  have g1 : g 1 = 0 := by have := anti 0; rw [sub_zero, g0] at this; linarith
  set α := t / (1 - t)
  have α0 : 0 ≤ α := div_nonneg ht.1 t1.le
  have α1 : α ≤ 1 := by rw [div_le_one t1]; linarith [ht.2]
  have αt : α * (1 - t) = t := div_mul_cancel₀ _ t1.ne'
  have two : ∀ (u r : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
      α * u + (1 - α) * r ∈ Set.Icc (0 : ℝ) 1 → g r = 0 →
      (α * g u - g (α * u + (1 - α) * r) ≤ cs2 W) ∧ (g (α * u + (1 - α) * r) - α * g u ≤ cs1 W) := by
    intro u r hu hr hs gr
    let n : Bool → Bool → ℝ := fun i => if i then α • bv u else (1 - α) • bv r
    have hn : ∀ i, 0 ≤ n i := by
      intro i; cases i
      · exact smul_nonneg (by linarith) (bv_nonneg hr.1 hr.2)
      · exact smul_nonneg α0 (bv_nonneg hu.1 hu.2)
    have s : ∑ i, n i = bv (α * u + (1 - α) * r) := by
      funext b; cases b <;> simp [n, bv, Finset.sum_apply] <;> ring
    have a := ig_split_le W hn
    have b := ig_split_le' W hn
    rw [s, bv_mass, mul_one, h _ hs.1 hs.2, Fintype.sum_bool] at a b
    have e1 : BcTwoConfidentialMessages.ig (marg1 W) (marg2 W) (n true) = α * g u := by
      change BcTwoConfidentialMessages.ig _ _ (α • bv u) = _
      rw [ig_smul _ _ _ α0 _ (bv_nonneg hu.1 hu.2), h _ hu.1 hu.2]
    have e2 : BcTwoConfidentialMessages.ig (marg1 W) (marg2 W) (n false) = 0 := by
      change BcTwoConfidentialMessages.ig _ _ ((1 - α) • bv r) = _
      rw [ig_smul _ _ _ (by linarith) _ (bv_nonneg hr.1 hr.2), h _ hr.1 hr.2, gr, mul_zero]
    rw [e1, e2] at a b
    exact ⟨by linarith, by linarith⟩
  constructor
  · refine le_antisymm ?_ ?_
    · obtain ⟨V, _, n, hn, h1, e⟩ := cs1_attained W
      obtain ⟨w0, w1, wx, s1, s2⟩ := h.family hn h1
      rw [e, s1, s2]
      set x := fun v => n v true / mass (n v)
      set w := fun v => mass (n v)
      have q0 : 0 ≤ ∑ v, w v * x v := Finset.sum_nonneg fun v _ => mul_nonneg (w0 v) (wx v).1
      have q1 : ∑ v, w v * x v ≤ 1 := by
        rw [← w1]
        exact Finset.sum_le_sum fun v _ => mul_le_of_le_one_right (w0 v) (wx v).2
      have a := up _ ⟨q0, q1⟩
      have b : -(l * ∑ v, w v * x v) ≤ ∑ v, w v * g (x v) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        have := mul_le_mul_of_nonneg_left (dn _ (wx v)) (w0 v)
        dsimp only [w, x] at this ⊢; linarith
      linarith
    · have := (two (1 - t) 0 t01' ⟨le_rfl, zero_le_one⟩ (by rw [αt]; simpa using t01) g0).2
      rw [αt, mul_zero, add_zero, anti, gt] at this
      have k : α * (l * (1 - t)) = l * t := by linear_combination l * αt
      linarith
  · refine le_antisymm ?_ ?_
    · obtain ⟨V, _, n, hn, h1, e⟩ := cs2_attained W
      obtain ⟨w0, w1, wx, s1, s2⟩ := h.family hn h1
      rw [e, s1, s2]
      set x := fun v => n v true / mass (n v)
      set w := fun v => mass (n v)
      have q0 : 0 ≤ ∑ v, w v * x v := Finset.sum_nonneg fun v _ => mul_nonneg (w0 v) (wx v).1
      have q1 : ∑ v, w v * x v ≤ 1 := by
        rw [← w1]
        exact Finset.sum_le_sum fun v _ => mul_le_of_le_one_right (w0 v) (wx v).2
      have a := dn _ ⟨q0, q1⟩
      have b : ∑ v, w v * g (x v) ≤ l * (1 - ∑ v, w v * x v) := by
        rw [← w1, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        have := mul_le_mul_of_nonneg_left (up _ (wx v)) (w0 v)
        dsimp only [w, x] at this ⊢; linarith
      linarith
    · have eq : α * t + (1 - α) * 1 = 1 - t := by linear_combination -αt
      have := (two t 1 t01 ⟨zero_le_one, le_rfl⟩ (by rw [eq]; exact t01') g1).1
      rw [eq, anti, gt] at this
      have k : α * (l * (1 - t)) = l * t := by linear_combination l * αt
      linarith

/-- The binary skew-symmetric channel: input `0` reaches receiver 1 without error and input `1`
receiver 2; the other input is received correctly with probability `q`. -/
def bssc (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : BroadcastChannel Bool Bool Bool where
  trans := fun x y =>
    (if x then (if y.1 then q else 1 - q) else if y.1 then 0 else 1) *
    (if x then (if y.2 then 1 else 0) else if y.2 then 1 - q else q)
  nonneg := fun x y => by
    have := sub_nonneg.mpr h1
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> first | assumption | norm_num
  sum_one := fun x => by cases x <;> simp [Fintype.sum_prod_type]

/-- At `q = 1/2` this is the standard binary skew-symmetric channel. -/
lemma bssc_half_eq : bssc (1 / 2) (by norm_num) (by norm_num) = binarySkewSymmetricBC := by
  have : ∀ {A B : BroadcastChannel Bool Bool Bool}, A.trans = B.trans → A = B := by
    intro A B h; cases A; cases B; cases h; rfl
  refine this ?_
  funext x y
  obtain ⟨a, b⟩ := y
  cases x <;> cases a <;> cases b <;> simp [bssc, binarySkewSymmetricBC] <;> norm_num

lemma nl_eq {q : ℝ} (hq : 0 ≤ q) : negPLogP q = Real.negMulLog q / Real.log 2 := by
  rw [negPLogP_eq_mul hq, log2, Real.negMulLog]; ring

lemma be_eq {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    negPLogP q + negPLogP (1 - q) = Real.binEntropy q / Real.log 2 := by
  rw [nl_eq h0, nl_eq (by linarith), Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; ring

lemma nl_zero : negPLogP 0 = 0 := by simp [negPLogP]
lemma nl_one : negPLogP 1 = 0 := by simp [negPLogP, log2]

lemma bssc_isDiff {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    IsDiff (bssc q h0 h1) fun t => skN q t / Real.log 2 := by
  classical
  intro t t0 t1
  have a := be_eq (mul_nonneg h0 t0) (mul_le_one₀ h1 t0 t1)
  have b := be_eq (mul_nonneg h0 (sub_nonneg.mpr t1)) (mul_le_one₀ h1 (sub_nonneg.mpr t1) (by linarith))
  have c := be_eq h0 h1
  unfold ig gam ent out marg1 marg2 bssc bv
  simp only [Fintype.sum_bool, Pi.single_apply]
  simp only [if_true, Bool.false_eq_true, reduceCtorEq, if_false, mul_one, mul_zero, zero_mul,
    one_mul, add_zero, zero_add, nl_zero, nl_one]
  rw [show t * q = q * t by ring, show t * (1 - q) + (1 - t) * (1 - q + q) = 1 - q * t by ring,
    show t * (q + (1 - q)) + (1 - t) * (1 - q) = 1 - q * (1 - t) by ring,
    show (1 - t) * q = q * (1 - t) by ring, show q + (1 - q) = 1 by ring,
    show 1 - q + q = 1 by ring, nl_one]
  unfold skN
  rw [add_div, sub_div, mul_div_assoc, ← a, ← b, ← c]
  ring

/-- **All skew-symmetric channels.** For `0 < q < 1` the capacity region is the time-sharing
triangle, with `C = max_{0 ≤ t ≤ 1/2} g(t)/(1-t)`. -/
theorem bssc_region (hL : LMSYInnerBound) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) :
    let W := bssc q q0.le q1.le
    ∃ C, IsGreatest ((fun t => skN q t / Real.log 2 / (1 - t)) '' Set.Icc 0 (1 / 2)) C ∧
      cs1 W = C ∧ cs2 W = C ∧ secrecyCapacity W = sumTriangle C ∧ lmsyInner W = sumTriangle C ∧
      lmsyOuter W = sumTriangle C := by
  intro W
  have hc : ContinuousOn (fun t => skN q t / Real.log 2 / (1 - t)) (Set.Icc 0 (1 / 2)) := by
    have a : ContinuousOn (fun t : ℝ => skN q t / Real.log 2) (Set.Icc 0 (1 / 2)) :=
      ((skN_cont q).div_const _).continuousOn
    have b : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc 0 (1 / 2)) :=
      (continuous_const.sub continuous_id).continuousOn
    have c : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 1 - t ≠ 0 := by
      intro t ht k
      have := ht.2
      norm_num at this; linarith
    exact a.div b c
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc).exists_isGreatest
    ⟨_, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩
  obtain ⟨a, b⟩ := skew_caps (bssc_isDiff q0.le q1.le) (fun t => by rw [skN_anti, neg_div])
    (fun t ht => div_nonneg (skN_nonneg q0 q1 ht) (Real.log_nonneg one_le_two)) hC
  obtain ⟨r1, r2, r3⟩ := binary_balanced hL W (a.trans b.symm)
  exact ⟨C, hC, a, b, by rw [r1, a], by rw [r2, a], by rw [r3, a]⟩

/-- **The standard skew-symmetric channel** has capacity region
`{R ≥ 0 : R₁ + R₂ ≤ 5/2 - (3/2) log₂ 3}`. -/
theorem bssc_half_region (hL : LMSYInnerBound) :
    cs1 binarySkewSymmetricBC = 5 / 2 - 3 / 2 * log2 3 ∧
    cs2 binarySkewSymmetricBC = 5 / 2 - 3 / 2 * log2 3 ∧
    secrecyCapacity binarySkewSymmetricBC = sumTriangle (5 / 2 - 3 / 2 * log2 3) ∧
    lmsyInner binarySkewSymmetricBC = sumTriangle (5 / 2 - 3 / 2 * log2 3) ∧
    lmsyOuter binarySkewSymmetricBC = sumTriangle (5 / 2 - 3 / 2 * log2 3) := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C, hC, h⟩ := bssc_region hL (q := 1 / 2) (by norm_num) (by norm_num)
  have e : C = 5 / 2 - 3 / 2 * log2 3 := by
    obtain ⟨⟨t, ht, hv⟩, hu⟩ := skN_half_max
    have key : ∀ t, skN (1 / 2) t / Real.log 2 / (1 - t) = skN (1 / 2) t / (1 - t) / Real.log 2 :=
      fun t => div_right_comm _ _ _
    have val : (5 / 2 * Real.log 2 - 3 / 2 * Real.log 3) / Real.log 2 = 5 / 2 - 3 / 2 * log2 3 := by
      unfold log2; field_simp
    refine le_antisymm ?_ ?_
    · obtain ⟨s, hs, rfl⟩ := hC.1
      dsimp only
      rw [key, ← val]
      exact div_le_div_of_nonneg_right (hu ⟨s, hs, rfl⟩) l2.le
    · refine hC.2 ⟨t, ht, ?_⟩
      dsimp only at hv ⊢
      rw [key, hv, val]
  rw [e, bssc_half_eq] at h
  exact h

/-! ### The erasure/symmetric pair -/

/-- A broadcast channel whose receivers see `BEC(ε)` and `BSC(p)`; the coupling is free. -/
structure IsErasureSymmetric (W : BroadcastChannel Bool (Option Bool) Bool) (ε p : ℝ) : Prop where
  erasure : ∃ h0 h1, marg1 W = bec ε h0 h1
  symmetric : ∃ h0 h1, marg2 W = bsc p h0 h1

lemma es_isDiff {W : BroadcastChannel Bool (Option Bool) Bool} {ε p : ℝ}
    (h : IsErasureSymmetric W ε p) : IsDiff W fun q => ebN ε p q / Real.log 2 := by
  classical
  obtain ⟨⟨e0, e1, he⟩, ⟨p0, p1, hp⟩⟩ := h
  intro t t0 t1
  have t2 : 0 ≤ 1 - t := by linarith
  have e2 : 0 ≤ 1 - ε := by linarith
  have a := be_eq t0 t1
  have c := be_eq p0 p1
  have r0 : 0 ≤ p + (1 - 2 * p) * t := by nlinarith [mul_nonneg p0 t2, mul_nonneg t0 (sub_nonneg.mpr p1)]
  have r1 : p + (1 - 2 * p) * t ≤ 1 := by nlinarith [mul_nonneg p0 t0, mul_nonneg t2 (sub_nonneg.mpr p1)]
  have b := be_eq r0 r1
  rw [he, hp]
  unfold ig gam ent out bec bsc bv
  simp only [Fintype.sum_bool, Fintype.sum_option, Pi.single_apply]
  simp only [if_true, Bool.false_eq_true, reduceCtorEq, if_false, mul_one, mul_zero, zero_mul,
    one_mul, add_zero, zero_add, nl_zero, nl_one]
  rw [show t * ε + (1 - t) * ε = ε by ring,
    show t * (1 - p) + (1 - t) * p = p + (1 - 2 * p) * t by ring,
    show t * p + (1 - t) * (1 - p) = 1 - (p + (1 - 2 * p) * t) by ring,
    negPLogP_mul t0 e2, negPLogP_mul t2 e2]
  unfold ebN
  rw [add_div, sub_div, mul_div_assoc, ← a, ← b, ← c]
  ring

variable {W' : BroadcastChannel Bool (Option Bool) Bool} {ε p : ℝ}

lemma ebN_half' (p0 : 0 < p) (p1 : p < 1 / 2) :
    ebN ε p (1 / 2) / Real.log 2 = binaryEntropy p - ε := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have : binaryEntropy p = Real.binEntropy p / Real.log 2 := be_eq p0.le (by linarith)
  rw [ebN_half, this]; field_simp

/-- Single-user capacities and the envelope-ratio condition for `4p(1-p) < ε ≤ h(p)`; no coding
theorem is used. -/
theorem erasure_symmetric_caps (h : IsErasureSymmetric W' ε p) (p0 : 0 < p)
    (p1 : p < 1 / 2) (h1 : 4 * p * (1 - p) < ε) (h2 : ε ≤ binaryEntropy p) :
    MoreCapable W' ∧ IsGreatest (Set.range (gX W')) (cs1 W') ∧ 0 < cs2 W' ∧
    cs2 W' = cs1 W' - (binaryEntropy p - ε) ∧ EnvelopeRatio W' := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hd := es_isDiff h
  set g : ℝ → ℝ := fun q => ebN ε p q / Real.log 2 with hg
  have gh : g (1 / 2) = binaryEntropy p - ε := ebN_half' p0 p1
  have lt1 : binaryEntropy p < 1 := by
    rw [show binaryEntropy p = Real.binEntropy p / Real.log 2 from be_eq p0.le (by linarith),
      div_lt_one l2, Real.binEntropy_lt_log_two]
    intro k; rw [k] at p1; norm_num at p1
  obtain ⟨a, a0, a1, c1, c2⟩ := ebN_shape p0 p1 h1 (h2.trans_lt lt1)
  have sc : g = (Real.log 2)⁻¹ • ebN ε p := by funext q; simp [hg, div_eq_inv_mul]
  have li : (0 : ℝ) < (Real.log 2)⁻¹ := inv_pos.mpr l2
  obtain ⟨k, hk, kmax, khalf, gpos, kerc⟩ := profile (g := g) a0 a1
    ((ebN_cont ε p).div_const _).continuousOn (fun q => by simp only [hg, ebN_symm])
    (by rw [sc]; exact c1.smul li.le)
    ⟨c2.1, fun x hx y hy hxy α β ha hb hab => by
      have := mul_lt_mul_of_pos_left (c2.2 hx hy hxy ha hb hab) li
      simp only [hg, smul_eq_mul, div_eq_inv_mul] at this ⊢; linarith⟩
    (by simp [hg, ebN_zero]) (by rw [gh]; linarith)
  have mc : MoreCapable W' := hd.moreCapable gpos
  obtain ⟨m1, m2, _⟩ := moreCapable_caps mc
  have C1 : cs1 W' = g k := by
    rw [hd.range] at m1
    obtain ⟨⟨q, hq, e⟩, u⟩ := m1
    exact le_antisymm (e ▸ kmax q hq) (u ⟨k, hk, rfl⟩)
  have half2 : g k - g (1 / 2) ≤ cs2 W' := by
    have hk' : 1 - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hk.2], by linarith [hk.1]⟩
    let n : Bool → Bool → ℝ := fun i => if i then (1 / 2 : ℝ) • bv k else (1 / 2 : ℝ) • bv (1 - k)
    have hn : ∀ i, 0 ≤ n i := by
      intro i; cases i
      · exact smul_nonneg (by norm_num) (bv_nonneg hk'.1 hk'.2)
      · exact smul_nonneg (by norm_num) (bv_nonneg hk.1 hk.2)
    have s : ∑ i, n i = bv (1 / 2) := by
      funext b; cases b <;> simp [n, bv] <;> ring
    have t := ig_split_le W' hn
    have e1 : ig (marg1 W') (marg2 W') (n true) = 1 / 2 * g k := by
      change ig _ _ ((1 / 2 : ℝ) • bv k) = _
      rw [ig_smul _ _ _ (by norm_num) _ (bv_nonneg hk.1 hk.2), hd _ hk.1 hk.2]
    have e2 : ig (marg1 W') (marg2 W') (n false) = 1 / 2 * g k := by
      change ig _ _ ((1 / 2 : ℝ) • bv (1 - k)) = _
      rw [ig_smul _ _ _ (by norm_num) _ (bv_nonneg hk'.1 hk'.2), hd _ hk'.1 hk'.2]
      simp only [hg, ebN_symm]
    rw [s, bv_mass, mul_one, hd _ (by norm_num) (by norm_num), Fintype.sum_bool, e1, e2] at t
    change 1 / 2 * g k + 1 / 2 * g k - g (1 / 2) ≤ _ at t
    linarith
  have gk0 : 0 < g k := (gpos _ ⟨by norm_num, by norm_num⟩).trans_lt khalf
  have fam : ∀ (V : Type) [Fintype V] (n : V → Bool → ℝ), (∀ v, 0 ≤ n v) → mass (∑ v, n v) = 1 →
      g (1 / 2) * ∑ v, ig (marg1 W') (marg2 W') (n v) ≤ g k * ig (marg1 W') (marg2 W') (∑ v, n v) ∧
      ∑ v, ig (marg1 W') (marg2 W') (n v) ≤ g k := by
    intro V _ n hn h1
    obtain ⟨w0, w1, wx, s1, s2⟩ := hd.family hn h1
    rw [s1, s2]
    refine ⟨kerc V Finset.univ _ _ (fun v _ => w0 v) w1 fun v _ => wx v, ?_⟩
    refine (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (kmax _ (wx v)) (w0 v)).trans_eq ?_
    rw [← Finset.sum_mul, w1, one_mul]
  have C2 : cs2 W' = g k - g (1 / 2) := by
    refine le_antisymm ?_ half2
    obtain ⟨V, _, n, hn, h1, e⟩ := cs2_attained W'
    obtain ⟨a, b⟩ := fam V n hn h1
    rw [e]
    set S := ∑ v, ig (marg1 W') (marg2 W') (n v)
    have t := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr khalf.le)
    refine le_of_mul_le_mul_left (a := g k) ?_ gk0
    linarith
  have erc : EnvelopeRatio W' := by
    intro V _ n hn
    rw [C1, C2, sub_sub_cancel]
    have c0 := mass_nonneg (sum_nonneg_fun Finset.univ hn)
    rcases c0.eq_or_lt with z | hp
    · have zn : ∀ i, n i = 0 := fun i => eq_zero_of_mass (hn i)
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mass_nonneg (hn i)).mp
          (by rw [← mass_sum]; exact z.symm) i (Finset.mem_univ i))
      simp [zn, ig]
    · set c := mass (∑ v, n v)
      have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr c0
      have t := (fam V (fun v => c⁻¹ • n v) (fun v => smul_nonneg hi (hn v))
        (by rw [← Finset.smul_sum, mass_smul]; exact inv_mul_cancel₀ hp.ne')).1
      rw [← Finset.smul_sum, ig_smul _ _ _ hi _ (sum_nonneg_fun _ hn)] at t
      simp only [fun v => ig_smul (marg1 W') (marg2 W') _ hi _ (hn v), ← Finset.mul_sum] at t
      refine le_of_mul_le_mul_left (a := c⁻¹) ?_ (inv_pos.mpr hp)
      linarith
  have p2 : 0 < cs2 W' := by rw [C2]; linarith
  exact ⟨mc, m1, p2, by rw [C1, C2, gh], erc⟩

/-- **More-capable, not less-noisy range** `4p(1-p) < ε ≤ h(p)`. -/
theorem erasure_symmetric_region (hL : LMSYInnerBound) (h : IsErasureSymmetric W' ε p) (p0 : 0 < p)
    (p1 : p < 1 / 2) (h1 : 4 * p * (1 - p) < ε) (h2 : ε ≤ binaryEntropy p) :
    MoreCapable W' ∧ IsGreatest (Set.range (gX W')) (cs1 W') ∧ 0 < cs2 W' ∧
    cs2 W' = cs1 W' - (binaryEntropy p - ε) ∧
    secrecyCapacity W' = triangle (cs1 W') (cs2 W') ∧ lmsyInner W' = triangle (cs1 W') (cs2 W') ∧
    lmsyOuter W' = triangle (cs1 W') (cs2 W') := by
  obtain ⟨mc, m1, p2, e, erc⟩ := erasure_symmetric_caps h p0 p1 h1 h2
  exact ⟨mc, m1, p2, e, moreCapable_region hL mc p2 erc⟩

/-- Single-user capacities for `0 ≤ ε ≤ 4p(1-p)`; no coding theorem is used. -/
theorem erasure_symmetric_less_noisy_caps (h : IsErasureSymmetric W' ε p)
    (p0 : 0 < p) (p1 : p < 1 / 2) (h1 : ε ≤ 4 * p * (1 - p)) :
    MoreCapable W' ∧ cs2 W' = 0 := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hd := es_isDiff h
  obtain ⟨⟨e0, _, _⟩, _⟩ := h
  set g : ℝ → ℝ := fun q => ebN ε p q / Real.log 2 with hg
  have sc : g = (Real.log 2)⁻¹ • ebN ε p := by funext q; simp [hg, div_eq_inv_mul]
  have cc : ConcaveOn ℝ (Set.Icc 0 1) g := by
    rw [sc]; exact (ebN_concave p0 p1 e0 h1).smul (inv_pos.mpr l2).le
  have g0 : g 0 = 0 := by simp [hg, ebN_zero]
  have g1 : g 1 = 0 := by
    have := ebN_symm ε p 0
    rw [sub_zero, ebN_zero] at this; simp [hg, this]
  have mc : MoreCapable W' := hd.moreCapable fun q hq => by
    have := cc.min_le_of_mem_Icc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hq
    rwa [g0, g1, min_self] at this
  have C2 : cs2 W' = 0 := by
    refine le_antisymm ?_ (cs_nonneg _ _)
    obtain ⟨V, _, n, hn, h1, e⟩ := cs2_attained W'
    obtain ⟨w0, w1, wx, s1, s2⟩ := hd.family hn h1
    rw [e, s1, s2]
    have := cc.le_map_sum (t := Finset.univ) (fun v _ => w0 v) w1 fun v _ => wx v
    simp only [smul_eq_mul] at this
    linarith
  exact ⟨mc, C2⟩

/-- **Less-noisy range** `0 ≤ ε ≤ 4p(1-p)`: only receiver 1 gets a confidential rate. -/
theorem erasure_symmetric_less_noisy (hL : LMSYInnerBound) (h : IsErasureSymmetric W' ε p)
    (p0 : 0 < p) (p1 : p < 1 / 2) (h1 : ε ≤ 4 * p * (1 - p)) :
    let T := {R : ℝ × ℝ | 0 ≤ R.1 ∧ R.1 ≤ cs1 W' ∧ R.2 = 0}
    IsGreatest (Set.range (gX W')) (cs1 W') ∧ cs2 W' = 0 ∧
    secrecyCapacity W' = T ∧ lmsyInner W' = T ∧ lmsyOuter W' = T := by
  obtain ⟨mc, C2⟩ := erasure_symmetric_less_noisy_caps h p0 p1 h1
  obtain ⟨m1, _, _, _, m5⟩ := moreCapable_sum hL mc
  exact ⟨m1, C2, segment_region hL C2 fun R hR => m5.2 ⟨R, hR, rfl⟩⟩

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
