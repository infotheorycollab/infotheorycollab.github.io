import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Planar

/-! Envelope-width converse, the sum capacity of binary-input and more-capable channels, the
envelope-ratio condition, and products of tight channels. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge
open scoped Pointwise

variable {X Y Z Y₁ Y₂ X' Y₁' Y₂' S V V₁ V₂ : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype X'] [Fintype Y₁'] [Fintype Y₂'] [Fintype S] [Fintype V] [Fintype V₁]
  [Fintype V₂]

/-! ### Single-user secrecy capacities -/

/-- Values `I(V;Y) - I(V;Z)` over finite auxiliaries `V`. -/
def csSet (A : DMC X Y) (B : DMC X Z) : Set ℝ :=
  {r | ∃ (V : Type) (_ : Fintype V) (P : ProbDist (V × X)),
    r = mutualInfo (auxOut P A) - mutualInfo (auxOut P B)}

/-- `max_V I(V;Y) - I(V;Z)`, the Csiszár-Körner expression. -/
def cs (A : DMC X Y) (B : DMC X Z) : ℝ := sSup (csSet A B)

/-- A family of total mass one as a law of `(V, X)`. -/
def famLaw (n : V → X → ℝ) (hn : ∀ v, 0 ≤ n v) (h : ∑ v, mass (n v) = 1) : ProbDist (V × X) where
  pmf := fun t => n t.1 t.2
  nonneg := fun t => hn _ _
  sum_one := by rw [Fintype.sum_prod_type]; exact h

lemma csVal_law (A : DMC X Y) (B : DMC X Z) (P : ProbDist (V × X)) :
    mutualInfo (auxOut P A) - mutualInfo (auxOut P B) =
      gam A B (∑ v, fun x => P.pmf (v, x)) - ∑ v, gam A B fun x => P.pmf (v, x) := by
  rw [mutualInfo_auxOut, mutualInfo_auxOut]; unfold gam; rw [Finset.sum_sub_distrib]; ring

lemma csVal_fam (A : DMC X Y) (B : DMC X Z) {n : V → X → ℝ} (hn : ∀ v, 0 ≤ n v)
    (h : ∑ v, mass (n v) = 1) :
    mutualInfo (auxOut (famLaw n hn h) A) - mutualInfo (auxOut (famLaw n hn h) B) =
      gam A B (∑ v, n v) - ∑ v, gam A B (n v) := csVal_law A B (famLaw n hn h)

lemma cs_isGreatest [Nonempty X] (A : DMC X Y) (B : DMC X Z) : IsGreatest (csSet A B) (cs A B) := by
  obtain ⟨n, hn, h1, hmax⟩ := exists_max_family (X := X) (φ := fun v => -gam A B v)
    (ψ := fun v => -gam A B v) (fun c hc v hv => by dsimp only; rw [gam_smul _ _ hc hv]; ring)
    (gam_continuous A B).neg (gam_continuous A B).neg
  have g : IsGreatest (csSet A B) (gam A B (∑ v, n v) - ∑ v, gam A B (n v)) := by
    refine ⟨⟨_, inferInstance, famLaw n hn h1, (csVal_fam A B hn h1).symm⟩, ?_⟩
    rintro _ ⟨V, _, P, rfl⟩
    have := hmax V (fun v x => P.pmf (v, x)) (fun v x => P.nonneg _)
      (by have := P.sum_one; rwa [Fintype.sum_prod_type] at this)
    rw [csVal_law]
    simp only [Finset.sum_neg_distrib] at this
    linarith
  unfold cs; rw [g.csSup_eq]; exact g

lemma cs_nonneg [Nonempty X] (A : DMC X Y) (B : DMC X Z) : 0 ≤ cs A B := by
  obtain ⟨x⟩ := ‹Nonempty X›
  classical
  refine (cs_isGreatest A B).2 ⟨Unit, inferInstance,
    famLaw (fun _ => Pi.single x 1) (fun _ => Pi.single_nonneg.mpr zero_le_one)
      (by simp [mass]), ?_⟩
  rw [csVal_fam]; simp

lemma cs_bound [Nonempty X] (A : DMC X Y) (B : DMC X Z) {n : V → X → ℝ} (hn : ∀ v, 0 ≤ n v) :
    gam A B (∑ v, n v) - ∑ v, gam A B (n v) ≤ cs A B * mass (∑ v, n v) := by
  have h0 := mass_nonneg (sum_nonneg_fun Finset.univ hn)
  rcases h0.eq_or_lt with z | hp
  · have zn : ∀ i, n i = 0 := fun i => eq_zero_of_mass (hn i)
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mass_nonneg (hn i)).mp
        (by rw [← mass_sum]; exact z.symm) i (Finset.mem_univ i))
    rw [← z]; simp [zn]
  · set c := mass (∑ v, n v)
    have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr h0
    have k := (cs_isGreatest A B).2 ⟨V, inferInstance, famLaw (fun v => c⁻¹ • n v)
      (fun v => smul_nonneg hi (hn v)) (by
        simp only [mass_smul, ← Finset.mul_sum, ← mass_sum]; exact inv_mul_cancel₀ hp.ne'), rfl⟩
    rw [csVal_fam] at k
    rw [← Finset.smul_sum, gam_smul _ _ hi (sum_nonneg_fun _ hn)] at k
    simp only [fun v => gam_smul A B hi (hn v), ← Finset.mul_sum, ← mul_sub] at k
    rw [inv_mul_le_iff₀ hp] at k; linarith

/-- Secrecy capacity of receiver 1 with receiver 2 as eavesdropper. -/
def cs1 (W : BroadcastChannel X Y₁ Y₂) : ℝ := cs (marg1 W) (marg2 W)
/-- Secrecy capacity of receiver 2 with receiver 1 as eavesdropper. -/
def cs2 (W : BroadcastChannel X Y₁ Y₂) : ℝ := cs (marg2 W) (marg1 W)

lemma cs_mem_inner [Nonempty X] (A : DMC X Y) (B : DMC X Z) : (cs A B, (0 : ℝ)) ∈ InnerH A B := by
  obtain ⟨⟨V, _, P, hP⟩, _⟩ := cs_isGreatest A B
  rw [csVal_law] at hP
  have h1 : ∑ v, mass (fun x => P.pmf (v, x)) = 1 := by
    have := P.sum_one; rwa [Fintype.sum_prod_type] at this
  let m : V → Unit → X → ℝ := fun v _ x => P.pmf (v, x)
  have hm : ∀ a b, 0 ≤ m a b := fun a b x => P.nonneg _
  have p0 : pen B m = 0 := by simp [pen, D0, D1, D2, D3]
  have p0' : pen A m = 0 := by simp [pen, D0, D1, D2, D3]
  refine ⟨cs_nonneg A B, le_rfl, Unit, V, Unit, inferInstance, inferInstance, inferInstance,
    fun _ => m, fun _ => hm, ?_, ?_, ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, tmass, m]; exact h1
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [rate1_eq, p0, hP]
    simp [D0, D1, m]
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    unfold rate2 relax2; rw [p0']; simp [D0, D2]

lemma cs2_mem_inner [Nonempty X] (A : DMC X Y) (B : DMC X Z) : ((0 : ℝ), cs B A) ∈ InnerH A B :=
  InnerH.swap (cs_mem_inner B A)

/-! ### Envelope width -/

/-- Values `[I(V₁;Y₁) - I(V₁;Y₂)] + [I(V₂;Y₂) - I(V₂;Y₁)]`; the supremum is the largest gap
between the upper concave and the lower convex envelope of `I(X;Y₁) - I(X;Y₂)`. -/
def widthSet (W : BroadcastChannel X Y₁ Y₂) : Set ℝ :=
  {r | ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (P : ProbDist (Unit × V₁ × V₂ × X)),
    r = (iV1Y1 P W - iV1Y2 P W) + (iV2Y2 P W - iV2Y1 P W)}

/-- The envelope width of a channel. -/
def envWidth (W : BroadcastChannel X Y₁ Y₂) : ℝ := sSup (widthSet W)

lemma widthSet_table {W : BroadcastChannel X Y₁ Y₂} {m : V₁ → V₂ → X → ℝ} (hm : ∀ a b, 0 ≤ m a b)
    (h1 : tmass m = 1) :
    D2 (gam (marg1 W) (marg2 W)) m - D1 (gam (marg1 W) (marg2 W)) m ∈ widthSet W := by
  let P : ProbDist (Unit × V₁ × V₂ × X) :=
    { pmf := fun t => m t.2.1 t.2.2.1 t.2.2.2
      nonneg := fun t => hm _ _ _
      sum_one := by
        simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]; exact h1 }
  refine ⟨V₁, V₂, inferInstance, inferInstance, P, ?_⟩
  obtain ⟨_, _, a, _, b, _⟩ := law_values P W
  rw [a, b]
  simp only [Finset.univ_unique, Finset.sum_singleton, relax2]
  have : tab P (default : Unit) = m := rfl
  rw [this]; ring

lemma widthSet_val {W : BroadcastChannel X Y₁ Y₂} (P : ProbDist (Unit × V₁ × V₂ × X)) :
    (iV1Y1 P W - iV1Y2 P W) + (iV2Y2 P W - iV2Y1 P W) =
      D2 (gam (marg1 W) (marg2 W)) (tab P ()) - D1 (gam (marg1 W) (marg2 W)) (tab P ()) := by
  obtain ⟨_, _, a, _, b, _⟩ := law_values P W
  rw [a, b]
  simp only [Finset.univ_unique, Finset.sum_singleton, relax2]
  have : (default : Unit) = () := rfl
  rw [this]; ring

lemma widthSet_bdd [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) : BddAbove (widthSet W) := by
  haveI := nonempty_out (marg1 W); haveI := nonempty_out (marg2 W)
  refine ⟨log2 (Fintype.card Y₁) + log2 (Fintype.card Y₂), ?_⟩
  rintro _ ⟨V₁, V₂, _, _, P, rfl⟩
  have a1 : iV1Y1 P W ≤ _ := cmi_le _ _ _ _
  have a2 : iV2Y2 P W ≤ _ := cmi_le _ _ _ _
  have b1 : 0 ≤ iV1Y2 P W := cmi_nonneg _ _ _ _
  have b2 : 0 ≤ iV2Y1 P W := cmi_nonneg _ _ _ _
  linarith

lemma width_scaled [Nonempty X] {W : BroadcastChannel X Y₁ Y₂} {m : V₁ → V₂ → X → ℝ}
    (hm : ∀ a b, 0 ≤ m a b) : D2 (gam (marg1 W) (marg2 W)) m - D1 (gam (marg1 W) (marg2 W)) m ≤
      envWidth W * tmass m := by
  rcases (tmass_nonneg hm).eq_or_lt with z | hp
  · have z1 : ∀ a b, m a b = 0 := by
      intro a b
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => mass_nonneg (hm a b)).mp z.symm a (Finset.mem_univ a)
      exact eq_zero_of_mass (hm a b)
        ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => mass_nonneg (hm a b)).mp h1 b
          (Finset.mem_univ b))
    rw [← z]; simp [D1, D2, z1]
  · have hi : 0 ≤ (tmass m)⁻¹ := inv_nonneg.mpr hp.le
    have k := le_csSup (widthSet_bdd W) (widthSet_table (W := W)
      (m := fun a b => (tmass m)⁻¹ • m a b) (fun a b => smul_nonneg hi (hm a b))
      (by rw [tmass_smul]; exact inv_mul_cancel₀ hp.ne'))
    obtain ⟨_, d1, d2, _⟩ := D_smul (gam_hom (marg1 W) (marg2 W)) hi hm
    rw [d1, d2, ← mul_sub, inv_mul_le_iff₀ hp] at k
    change _ ≤ tmass m * envWidth W at k
    linarith

/-- **Envelope-width converse** for every channel. -/
theorem outer_sum_le [Nonempty X] {W : BroadcastChannel X Y₁ Y₂} {R : ℝ × ℝ}
    (hR : R ∈ lmsyOuter W) : R.1 + R.2 ≤ envWidth W := by
  rw [lmsyOuter_eq] at hR
  obtain ⟨_, _, U, V₁, V₂, _, _, _, m, hm, h, h3, _, h5, _⟩ := hR
  calc R.1 + R.2 ≤ ∑ u, (D2 (gam (marg1 W) (marg2 W)) (m u) - D1 (gam (marg1 W) (marg2 W)) (m u)) := by
        refine (add_le_add h3 h5).trans_eq ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by unfold relax2; ring
    _ ≤ ∑ u, envWidth W * tmass (m u) := Finset.sum_le_sum fun u _ => width_scaled (hm u)
    _ = envWidth W := by rw [← Finset.mul_sum, h, mul_one]

/-- **A channel next to its reversal.** The largest sum rate of the single-letter outer bound of
`W × reverse(W)` is exactly twice the envelope width of `W`. -/
theorem outer_reversal_sum [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    IsLUB (sumRates (lmsyOuter (prodBC W (swapBC W)))) (2 * envWidth W) := by
  have hne : (widthSet W).Nonempty := by
    classical
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨_, widthSet_table (V₁ := Unit) (V₂ := Unit) (m := fun _ _ => Pi.single x 1)
      (fun _ _ => Pi.single_nonneg.mpr zero_le_one) (by simp [tmass, mass])⟩
  constructor
  · rintro _ ⟨R, hR, rfl⟩
    refine (outer_sum_le hR).trans (csSup_le ?_ ?_)
    · obtain ⟨x⟩ := ‹Nonempty X›
      classical
      exact ⟨_, widthSet_table (V₁ := Unit) (V₂ := Unit) (m := fun _ _ => Pi.single (x, x) 1)
        (fun _ _ => Pi.single_nonneg.mpr zero_le_one) (by simp [tmass, mass])⟩
    · rintro _ ⟨V₁, V₂, _, _, P, rfl⟩
      rw [widthSet_val, marg1_prod, marg2_prod, marg1_swap, marg2_swap]
      set m := tab P ()
      have hm : ∀ a b, 0 ≤ m a b := tab_nonneg P ()
      have h1 : tmass m = 1 := by have := tab_mass P; simpa using this
      obtain ⟨_, s1, s2, _⟩ := D_add (H := fun v => ∑ z', gam (marg1 W) (marg2 W) (slR (marg1 W) z' v))
        (K := fun v => ∑ y, gam (marg2 W) (marg1 W) (slL (marg1 W) y v))
        (gam_prod (marg1 W) (marg2 W) (marg2 W) (marg1 W)) m
      obtain ⟨_, a1, a2, _⟩ := D_tele (G := gam (marg1 W) (marg2 W))
        (H := fun v => ∑ z', gam (marg1 W) (marg2 W) (slR (marg1 W) z' v))
        (fun z' => slR (marg1 W) z') (fun _ => rfl) m
      obtain ⟨_, b1, b2, _⟩ := D_tele (G := gam (marg2 W) (marg1 W))
        (H := fun v => ∑ y, gam (marg2 W) (marg1 W) (slL (marg1 W) y v))
        (fun y => slL (marg1 W) y) (fun _ => rfl) m
      have e1 : ∑ z', (D2 (gam (marg1 W) (marg2 W)) (fun a b => slR (marg1 W) z' (m a b)) -
          D1 (gam (marg1 W) (marg2 W)) (fun a b => slR (marg1 W) z' (m a b))) ≤ envWidth W := by
        refine (Finset.sum_le_sum fun z' _ => width_scaled fun a b =>
          slR_nonneg (marg1 W) z' (hm a b)).trans_eq ?_
        rw [← Finset.mul_sum, tmass_slR, h1, mul_one]
      have e2 : ∑ y, (D2 (gam (marg2 W) (marg1 W)) (fun a b => slL (marg1 W) y (m a b)) -
          D1 (gam (marg2 W) (marg1 W)) (fun a b => slL (marg1 W) y (m a b))) ≤ envWidth W := by
        have : ∀ y, D2 (gam (marg2 W) (marg1 W)) (fun a b => slL (marg1 W) y (m a b)) -
            D1 (gam (marg2 W) (marg1 W)) (fun a b => slL (marg1 W) y (m a b)) ≤
            envWidth W * tmass (fun a b => slL (marg1 W) y (m a b)) := by
          intro y
          obtain ⟨_, n1, n2, _⟩ := D_neg (gam (marg1 W) (marg2 W)) (gam (marg2 W) (marg1 W))
            (gam_swap _ _) (fun a b => slL (marg1 W) y (m a b))
          have k := width_scaled (W := W) (m := fun b a => slL (marg1 W) y (m a b))
            fun b a => slL_nonneg (marg1 W) y (hm a b)
          rw [D2_swap (gam (marg1 W) (marg2 W)) (fun a b => slL (marg1 W) y (m a b)),
            D1_swap (gam (marg1 W) (marg2 W)) (fun a b => slL (marg1 W) y (m a b)),
            tmass_swap (fun a b => slL (marg1 W) y (m a b))] at k
          rw [n1, n2]; linarith
        refine (Finset.sum_le_sum fun y _ => this y).trans_eq ?_
        rw [← Finset.mul_sum, tmass_slL, h1, mul_one]
      rw [s1, s2, a1, a2, b1, b2]
      rw [Finset.sum_sub_distrib] at e1 e2
      linarith
  · intro b hb
    have h0 : ∀ r ∈ widthSet W, 2 * r ≤ b := by
      rintro _ ⟨V₁, V₂, _, _, P, rfl⟩
      rw [widthSet_val]
      have h1 : tmass (tab P ()) = 1 := by have := tab_mass P; simpa using this
      by_cases hs : 0 ≤ D2 (gam (marg1 W) (marg2 W)) (tab P ())
          - D1 (gam (marg1 W) (marg2 W)) (tab P ())
      · have := outer_reversal (A := marg1 W) (B := marg2 W) (tab_nonneg P ()) h1 hs
        rw [two_mul]
        have hm : (D2 (gam (marg1 W) (marg2 W)) (tab P ()) - D1 (gam (marg1 W) (marg2 W)) (tab P ()),
            D2 (gam (marg1 W) (marg2 W)) (tab P ()) - D1 (gam (marg1 W) (marg2 W)) (tab P ())) ∈
            lmsyOuter (prodBC W (swapBC W)) := by
          rw [lmsyOuter_eq, marg1_prod, marg2_prod, marg1_swap, marg2_swap]; exact this
        exact hb ⟨_, hm, rfl⟩
      · have z : (0 : ℝ) ≤ b := by
          obtain ⟨r, hr⟩ := hne
          have m0 := outer_reversal (A := marg1 W) (B := marg2 W) (V₁ := Unit) (V₂ := Unit)
            (m := fun _ _ => ∑ a, ∑ b, tab P () a b)
            (fun _ _ => sum_nonneg_fun _ fun a => sum_nonneg_fun _ fun b => tab_nonneg P () a b)
            (by have := h1; rw [tmass_eq] at this; simpa [tmass] using this) (by simp [D1, D2])
          have : ((0 : ℝ), (0 : ℝ)) ∈ lmsyOuter (prodBC W (swapBC W)) := by
            rw [lmsyOuter_eq, marg1_prod, marg2_prod, marg1_swap, marg2_swap]
            simpa [D1, D2] using m0
          have := hb ⟨_, this, rfl⟩
          simpa using this
        linarith
    have : envWidth W ≤ b / 2 := csSup_le hne fun r hr => by linarith [h0 r hr]
    linarith

/-! ### Sandwich -/

lemma InnerH.subset_outer (A : DMC X Y) (B : DMC X Z) : InnerH A B ⊆ OuterH A B := by
  rintro R ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4⟩
  have pA := fun u => pen_nonneg A (hm u)
  have pB := fun u => pen_nonneg B (hm u)
  refine ⟨h1, h2, U, V₁, V₂, inferInstance, inferInstance, inferInstance, m, hm, h, ?_, ?_, ?_, ?_⟩
  · exact h3.trans (Finset.sum_le_sum fun u _ => by rw [rate1_eq]; linarith [pB u])
  · exact h3.trans (Finset.sum_le_sum fun u _ => by unfold rate1; linarith [pA u])
  · exact h4.trans (Finset.sum_le_sum fun u _ => by unfold rate2; linarith [pA u])
  · exact h4.trans (Finset.sum_le_sum fun u _ => by rw [rate2_eq]; linarith [pB u])

lemma inner_subset_capacity (hL : LMSYInnerBound) (W : BroadcastChannel X Y₁ Y₂) :
    lmsyInner W ⊆ secrecyCapacity W := fun R hR => hL _ _ _ W R hR

/-- If a closed set contains the outer bound and lies in the inner bound, everything coincides. -/
lemma sandwich (hL : LMSYInnerBound) [Nonempty X] {W : BroadcastChannel X Y₁ Y₂}
    {T : Set (ℝ × ℝ)} (hc : IsClosed T) (ho : lmsyOuter W ⊆ T) (hi : T ⊆ lmsyInner W) :
    secrecyCapacity W = T ∧ lmsyInner W = T ∧ lmsyOuter W = T := by
  have io : lmsyInner W ⊆ lmsyOuter W := by
    rw [lmsyInner_eq, lmsyOuter_eq]; exact InnerH.subset_outer _ _
  refine ⟨Set.Subset.antisymm ?_ (hi.trans (inner_subset_capacity hL W)),
    Set.Subset.antisymm (io.trans ho) hi, Set.Subset.antisymm ho (hi.trans io)⟩
  exact (capacity_subset_outer W).trans (closure_minimal ho hc)

/-- Sum rates when the outer bound does not exceed the better single-user capacity. -/
lemma sum_sandwich (hL : LMSYInnerBound) [Nonempty X] {W : BroadcastChannel X Y₁ Y₂}
    (h : ∀ R ∈ lmsyOuter W, R.1 + R.2 ≤ max (cs1 W) (cs2 W)) :
    IsGreatest (sumRates (secrecyCapacity W)) (max (cs1 W) (cs2 W)) ∧
    IsGreatest (sumRates (lmsyInner W)) (max (cs1 W) (cs2 W)) ∧
    IsGreatest (sumRates (lmsyOuter W)) (max (cs1 W) (cs2 W)) := by
  have io : lmsyInner W ⊆ lmsyOuter W := by
    rw [lmsyInner_eq, lmsyOuter_eq]; exact InnerH.subset_outer _ _
  have mem : max (cs1 W) (cs2 W) ∈ sumRates (lmsyInner W) := by
    rw [lmsyInner_eq]
    rcases le_total (cs1 W) (cs2 W) with k | k
    · rw [max_eq_right k]
      exact ⟨_, cs2_mem_inner (marg1 W) (marg2 W), by simp [cs2]⟩
    · rw [max_eq_left k]
      exact ⟨_, cs_mem_inner (marg1 W) (marg2 W), by simp [cs1]⟩
  have go : IsGreatest (sumRates (lmsyOuter W)) (max (cs1 W) (cs2 W)) :=
    ⟨Set.image_mono io mem, by rintro _ ⟨R, hR, rfl⟩; exact h R hR⟩
  refine ⟨⟨Set.image_mono (inner_subset_capacity hL W) mem, ?_⟩, ⟨mem, ?_⟩, go⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact (sumRates_closure go).2 ⟨R, capacity_subset_outer W hR, rfl⟩
  · rintro _ ⟨R, hR, rfl⟩; exact h R (io hR)

/-! ### Binary inputs -/

/-- For binary inputs the envelope width is at most the larger single-user secrecy capacity. -/
theorem binary_width (W : BroadcastChannel Bool Y₁ Y₂) : envWidth W ≤ max (cs1 W) (cs2 W) := by
  have hne : (widthSet W).Nonempty :=
    ⟨_, widthSet_table (V₁ := Unit) (V₂ := Unit) (m := fun _ _ => Pi.single true 1)
      (fun _ _ => Pi.single_nonneg.mpr zero_le_one) (by simp [tmass, mass])⟩
  refine csSup_le hne ?_
  rintro _ ⟨V₁, V₂, _, _, P, rfl⟩
  rw [widthSet_val]
  set m := tab P ()
  have hm : ∀ a b, 0 ≤ m a b := tab_nonneg P ()
  have h1 : tmass m = 1 := by have := tab_mass P; simpa using this
  have two : ∀ {Y Z : Type} [Fintype Y] [Fintype Z] (A : DMC Bool Y) (B : DMC Bool Z)
      (a b : Bool → ℝ), 0 ≤ a → 0 ≤ b →
      gam A B (a + b) - gam A B a - gam A B b ≤ cs A B * mass (a + b) := by
    intro Y Z _ _ A B a b ha hb
    have := cs_bound A B (V := Bool) (n := fun i => if i then a else b)
      (fun i => by split_ifs <;> assumption)
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this
    linarith
  have key := width_binary (gam_hom (marg1 W) (marg2 W)) (le_max_left (cs1 W) (cs2 W))
    (le_max_right (cs1 W) (cs2 W)) (two _ _) (fun a b ha hb => by
      have := two (marg2 W) (marg1 W) a b ha hb
      rw [gam_swap (marg1 W) (marg2 W), gam_swap (marg1 W) (marg2 W), gam_swap (marg1 W) (marg2 W)]
        at this
      unfold cs2; linarith)
    (m := fun b => ∑ a, m a b) (n := fun a => ∑ b, m a b)
    (fun b => sum_nonneg_fun _ fun a => hm a b) (fun a => sum_nonneg_fun _ (hm a))
    Finset.sum_comm
  have ms : mass (∑ b, ∑ a, m a b) = 1 := by rw [Finset.sum_comm, ← tmass_eq, h1]
  rw [ms, mul_one] at key
  exact key

/-- **Binary-input sum capacity.** -/
theorem binary_sum (hL : LMSYInnerBound) (W : BroadcastChannel Bool Y₁ Y₂) :
    IsGreatest (sumRates (secrecyCapacity W)) (max (cs1 W) (cs2 W)) ∧
    IsGreatest (sumRates (lmsyInner W)) (max (cs1 W) (cs2 W)) ∧
    IsGreatest (sumRates (lmsyOuter W)) (max (cs1 W) (cs2 W)) :=
  sum_sandwich hL fun _ hR => (outer_sum_le hR).trans (binary_width W)

/-- Rate pairs below the line through `(a, 0)` and `(0, b)`. -/
def triangle (a b : ℝ) : Set (ℝ × ℝ) := {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 * b + R.2 * a ≤ a * b}

lemma triangle_closed (a b : ℝ) : IsClosed (triangle a b) := by
  have h : IsClosed {R : ℝ × ℝ | R.1 * b + R.2 * a ≤ a * b} :=
    isClosed_le (by fun_prop) continuous_const
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter h)

lemma triangle_subset_inner [Nonempty X] {W : BroadcastChannel X Y₁ Y₂} (h1 : 0 < cs1 W)
    (h2 : 0 < cs2 W) : triangle (cs1 W) (cs2 W) ⊆ lmsyInner W := by
  rintro R ⟨r1, r2, h⟩
  rw [lmsyInner_eq]
  have a := cs_mem_inner (marg1 W) (marg2 W)
  have b := cs2_mem_inner (marg1 W) (marg2 W)
  have z := InnerH.zero_mem (marg1 W) (marg2 W)
  have s : R.1 / cs1 W + R.2 / cs2 W ≤ 1 := by
    rw [div_add_div _ _ h1.ne' h2.ne', div_le_one (mul_pos h1 h2)]; linarith
  have key := (InnerH.convex (marg1 W) (marg2 W)).sum_mem (t := Finset.univ)
    (w := ![R.1 / cs1 W, R.2 / cs2 W, 1 - (R.1 / cs1 W + R.2 / cs2 W)])
    (z := ![(cs1 W, 0), (0, cs2 W), 0]) (by
      intro i _; fin_cases i
      · exact div_nonneg r1 h1.le
      · exact div_nonneg r2 h2.le
      · exact sub_nonneg.mpr s) (by simp [Fin.sum_univ_three])
    (by intro i _; fin_cases i; exacts [a, b, z])
  convert key using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine Prod.ext ?_ ?_
  · simp [h1.ne']
  · simp [h2.ne']

/-- Nonnegative rate pairs of sum at most `c`. -/
def sumTriangle (c : ℝ) : Set (ℝ × ℝ) := {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 + R.2 ≤ c}

/-- **Balanced binary-input channels.** If the two single-user secrecy capacities agree, the
capacity region is the time-sharing triangle. -/
theorem binary_balanced (hL : LMSYInnerBound) (W : BroadcastChannel Bool Y₁ Y₂)
    (h : cs1 W = cs2 W) :
    secrecyCapacity W = sumTriangle (cs1 W) ∧ lmsyInner W = sumTriangle (cs1 W) ∧
    lmsyOuter W = sumTriangle (cs1 W) := by
  have hc : IsClosed (sumTriangle (cs1 W)) := by
    have k : IsClosed {R : ℝ × ℝ | R.1 + R.2 ≤ cs1 W} :=
      isClosed_le (by fun_prop) continuous_const
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter k)
  refine sandwich hL hc ?_ ?_
  · intro R hR
    have := (outer_sum_le hR).trans (binary_width W)
    rw [← h, max_self] at this
    exact ⟨hR.1, hR.2.1, this⟩
  · rcases (cs_nonneg (marg1 W) (marg2 W)).eq_or_lt with z | hp
    · rintro R ⟨r1, r2, r⟩
      have z' : cs1 W = 0 := z.symm
      rw [z'] at r
      have : R = 0 := Prod.ext (by simp; linarith) (by simp; linarith)
      rw [this, lmsyInner_eq]; exact InnerH.zero_mem _ _
    · have hp' : 0 < cs1 W := hp
      refine Set.Subset.trans ?_ (triangle_subset_inner hp' (h ▸ hp'))
      rintro R ⟨r1, r2, r⟩
      refine ⟨r1, r2, ?_⟩
      rw [← h, ← add_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left r hp'.le

/-- No confidential rate for receiver 2 exceeds its single-user secrecy capacity, already in the
outer bound. -/
lemma outer_snd_le [Nonempty X] {W : BroadcastChannel X Y₁ Y₂} {R : ℝ × ℝ} (hR : R ∈ lmsyOuter W) :
    R.2 ≤ cs2 W := by
  rw [lmsyOuter_eq] at hR
  obtain ⟨_, _, U, V₁, V₂, _, _, _, m, hm, h, _, _, _, h6⟩ := hR
  refine h6.trans ?_
  calc _ ≤ ∑ u, cs2 W * tmass (m u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        unfold D3 D1 tmass
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have := cs_bound (marg2 W) (marg1 W) (hm u a)
        simp only [gam_swap (marg1 W) (marg2 W), Finset.sum_neg_distrib, mass_sum] at this
        unfold cs2; linarith
    _ = _ := by rw [← Finset.mul_sum, h, mul_one]

/-- If receiver 2 has no secrecy capacity, the region is the segment `[0, C₁] × {0}`. -/
theorem segment_region (hL : LMSYInnerBound) [Nonempty X] {W : BroadcastChannel X Y₁ Y₂}
    (h2 : cs2 W = 0) (hs : ∀ R ∈ lmsyOuter W, R.1 + R.2 ≤ cs1 W) :
    let T := {R : ℝ × ℝ | 0 ≤ R.1 ∧ R.1 ≤ cs1 W ∧ R.2 = 0}
    secrecyCapacity W = T ∧ lmsyInner W = T ∧ lmsyOuter W = T := by
  intro T
  have hc : IsClosed T := by
    have k : IsClosed {R : ℝ × ℝ | R.2 = 0} := isClosed_eq continuous_snd continuous_const
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter k)
  refine sandwich hL hc ?_ ?_
  · intro R hR
    have a := outer_snd_le hR
    have b := hs R hR
    rw [h2] at a
    exact ⟨hR.1, by linarith [hR.2.1], le_antisymm a hR.2.1⟩
  · rintro R ⟨r1, r2, r⟩
    rw [lmsyInner_eq]
    exact InnerH.mono (cs_mem_inner (marg1 W) (marg2 W)) r1 r.ge r2 r.le

/-! ### More-capable channels -/

/-- `I(X;Y₁) - I(X;Y₂)` at input law `P`. -/
def gX (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist X) : ℝ :=
  mutualInfo ((marg1 W).joint P) - mutualInfo ((marg2 W).joint P)

/-- Receiver 1 is more capable than receiver 2. -/
def MoreCapable (W : BroadcastChannel X Y₁ Y₂) : Prop := ∀ P : ProbDist X, 0 ≤ gX W P

open Classical in
/-- Homogeneous extension of `gX`. -/
def ig (A : DMC X Y) (B : DMC X Z) (v : X → ℝ) : ℝ :=
  gam A B v - ∑ x, v x * gam A B (Pi.single x 1)

lemma mutualInfo_joint (P : ProbDist X) (A : DMC X Y) :
    mutualInfo (A.joint P) = ent (out A P.pmf) - ∑ x, P.pmf x * ∑ y, negPLogP (A.trans x y) := by
  have e1 : (A.joint P).fst.pmf = P.pmf := by
    funext x; simp [ProbDist.fst, DMC.joint, ← Finset.mul_sum, A.sum_one]
  have e2 : (A.joint P).snd.pmf = out A P.pmf := by
    funext y; simp [ProbDist.snd, DMC.joint, out]
  have e3 : shannonEntropy (A.joint P) = ∑ x, P.pmf x * ∑ y, negPLogP (A.trans x y)
      + ∑ x, negPLogP (P.pmf x) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [DMC.joint, fun y => negPLogP_mul (P.nonneg x) (A.nonneg x y), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, A.sum_one, one_mul]
  unfold mutualInfo
  rw [e3]; unfold shannonEntropy; rw [e1, e2]; unfold ent; ring

lemma gX_eq (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist X) :
    gX W P = ig (marg1 W) (marg2 W) P.pmf := by
  classical
  have e : ∀ {Y : Type} [Fintype Y] (A : DMC X Y) (x : X),
      ent (out A (Pi.single x 1)) = ∑ y, negPLogP (A.trans x y) := by
    intro Y _ A x
    unfold ent out
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [Finset.sum_eq_single x] <;> simp +contextual [Pi.single_apply]
  unfold gX ig gam
  rw [mutualInfo_joint, mutualInfo_joint]
  simp only [e, mul_sub, Finset.sum_sub_distrib]; ring

lemma ig_smul (A : DMC X Y) (B : DMC X Z) : Hom (ig A B) := by
  intro c hc v hv
  unfold ig
  rw [gam_smul A B hc hv, mul_sub, Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

open Classical in
/-- The linear correction cancels in every difference of envelopes. -/
lemma ig_diff (A : DMC X Y) (B : DMC X Z) (n : V → X → ℝ) :
    ∑ v, ig A B (n v) - ig A B (∑ v, n v) = ∑ v, gam A B (n v) - gam A B (∑ v, n v) := by
  unfold ig
  rw [Finset.sum_sub_distrib]
  have : ∑ v, ∑ x, n v x * gam A B (Pi.single x 1) =
      ∑ x, (∑ v, n v) x * gam A B (Pi.single x 1) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_apply, Finset.sum_mul]
  rw [this]; ring

section MoreCap
variable {W : BroadcastChannel X Y₁ Y₂}

lemma ig_nonneg (h : MoreCapable W) {v : X → ℝ} (hv : 0 ≤ v) : 0 ≤ ig (marg1 W) (marg2 W) v := by
  rcases (mass_nonneg hv).eq_or_lt with z | hp
  · rw [eq_zero_of_mass hv z.symm]; simp [ig]
  · have hi : 0 ≤ (mass v)⁻¹ := inv_nonneg.mpr hp.le
    let P : ProbDist X := ⟨(mass v)⁻¹ • v, fun x => mul_nonneg hi (hv x), by
      have := mass_smul (mass v)⁻¹ v
      rw [inv_mul_cancel₀ hp.ne'] at this; exact this⟩
    have k := h P
    rw [gX_eq] at k
    change 0 ≤ ig (marg1 W) (marg2 W) ((mass v)⁻¹ • v) at k
    rw [ig_smul _ _ _ hi _ hv] at k
    exact nonneg_of_mul_nonneg_right k (inv_pos.mpr hp)

/-- The value `I(X;Y₁) - I(X;Y₂)` is a value of the Csiszár-Körner expression. -/
lemma ig_le_cs1 [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) {v : X → ℝ} (hv : 0 ≤ v) :
    ig (marg1 W) (marg2 W) v ≤ cs1 W * mass v := by
  classical
  have k := cs_bound (marg1 W) (marg2 W) (V := X) (n := fun x => v x • (Pi.single x 1 : X → ℝ))
    fun x => smul_nonneg (hv x) (Pi.single_nonneg.mpr zero_le_one)
  have s : ∑ x, v x • (Pi.single x 1 : X → ℝ) = v := by
    funext y; simp [Finset.sum_apply, Pi.single_apply]
  rw [s] at k
  simp only [fun x => gam_smul (marg1 W) (marg2 W) (hv x)
    (Pi.single_nonneg.mpr zero_le_one : (0 : X → ℝ) ≤ Pi.single x 1)] at k
  unfold ig cs1
  convert k using 3

/-- The two outer-bound combinations used below, in terms of `ig`. -/
lemma D_ig (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) :
    D2 (gam A B) m - D1 (gam A B) m = D2 (ig A B) m - D1 (ig A B) m ∧
    D2 (gam A B) m - D3 (gam A B) m = D2 (ig A B) m - D3 (ig A B) m ∧
    D3 (gam A B) m - D1 (gam A B) m = D3 (ig A B) m - D1 (ig A B) m := by
  have a : D2 (ig A B) m - ig A B (∑ b, ∑ a, m a b) = D2 (gam A B) m - gam A B (∑ b, ∑ a, m a b) :=
    ig_diff A B fun b => ∑ a, m a b
  have b : D1 (ig A B) m - ig A B (∑ a, ∑ b, m a b) = D1 (gam A B) m - gam A B (∑ a, ∑ b, m a b) :=
    ig_diff A B fun a => ∑ b, m a b
  have c : D3 (ig A B) m - D1 (ig A B) m = D3 (gam A B) m - D1 (gam A B) m := by
    unfold D3 D1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => ig_diff A B (m a)
  rw [Finset.sum_comm] at a
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Single-user capacities and envelope width of a more-capable channel; no coding theorem is used. -/
theorem moreCapable_caps [Nonempty X] (h : MoreCapable W) :
    IsGreatest (Set.range (gX W)) (cs1 W) ∧ cs2 W ≤ cs1 W ∧ envWidth W ≤ cs1 W := by
  have c0 : 0 ≤ cs1 W := cs_nonneg _ _
  have h21 : cs2 W ≤ cs1 W := by
    obtain ⟨⟨V, _, P, hP⟩, _⟩ := cs_isGreatest (marg2 W) (marg1 W)
    unfold cs2; rw [hP, csVal_law]
    simp only [gam_swap (marg1 W) (marg2 W), Finset.sum_neg_distrib]
    have e := ig_diff (marg1 W) (marg2 W) fun v x => P.pmf (v, x)
    have p : ∀ v, 0 ≤ (fun x => P.pmf (v, x)) := fun v x => P.nonneg _
    have a := ig_nonneg h (sum_nonneg_fun Finset.univ p)
    have b := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ig_le_cs1 W (p v)
    have hs : ∑ v, mass (fun x => P.pmf (v, x)) = 1 := by
      have := P.sum_one; rwa [Fintype.sum_prod_type] at this
    rw [← Finset.mul_sum, hs, mul_one] at b
    linarith
  have width : envWidth W ≤ cs1 W := by
    have hne : (widthSet W).Nonempty := by
      classical
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨_, widthSet_table (V₁ := Unit) (V₂ := Unit) (m := fun _ _ => Pi.single x 1)
        (fun _ _ => Pi.single_nonneg.mpr zero_le_one) (by simp [tmass, mass])⟩
    refine csSup_le hne ?_
    rintro _ ⟨V₁, V₂, _, _, P, rfl⟩
    rw [widthSet_val, (D_ig _ _ _).1]
    set m := tab P ()
    have hm : ∀ a b, 0 ≤ m a b := tab_nonneg P ()
    have h1 : tmass m = 1 := by have := tab_mass P; simpa using this
    have a : 0 ≤ D1 (ig (marg1 W) (marg2 W)) m :=
      Finset.sum_nonneg fun a _ => ig_nonneg h (sum_nonneg_fun _ (hm a))
    have b : D2 (ig (marg1 W) (marg2 W)) m ≤ cs1 W := by
      refine (Finset.sum_le_sum fun b _ => ig_le_cs1 W (sum_nonneg_fun _ fun a => hm a b)).trans_eq ?_
      rw [← Finset.mul_sum, ← mass_sum, Finset.sum_comm, ← tmass_eq, h1, mul_one]
    linarith
  refine ⟨⟨?_, ?_⟩, h21, width⟩
  · obtain ⟨⟨V, _, P, hP⟩, _⟩ := cs_isGreatest (marg1 W) (marg2 W)
    let Q : ProbDist X := ⟨∑ v, fun x => P.pmf (v, x),
      sum_nonneg_fun Finset.univ fun v x => P.nonneg _, by
        have := P.sum_one
        rw [Fintype.sum_prod_type, Finset.sum_comm] at this
        simpa [Finset.sum_apply] using this⟩
    refine ⟨Q, le_antisymm ?_ ?_⟩
    · have := ig_le_cs1 W (v := Q.pmf) Q.nonneg
      rw [gX_eq]; have q1 : mass Q.pmf = 1 := Q.sum_one
      rwa [q1, mul_one] at this
    · unfold cs1; rw [hP, csVal_law, gX_eq]
      have e := ig_diff (marg1 W) (marg2 W) fun v x => P.pmf (v, x)
      have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) =>
        ig_nonneg h (v := fun x => P.pmf (v, x)) fun x => P.nonneg _
      change _ ≤ ig _ _ (∑ v, fun x => P.pmf (v, x))
      linarith
  · rintro _ ⟨P, rfl⟩
    have := ig_le_cs1 W (v := P.pmf) P.nonneg
    rw [gX_eq]; have q1 : mass P.pmf = 1 := P.sum_one
    rwa [q1, mul_one] at this

/-- **More-capable channels: sum capacity.** -/
theorem moreCapable_sum (hL : LMSYInnerBound) [Nonempty X] (h : MoreCapable W) :
    IsGreatest (Set.range (gX W)) (cs1 W) ∧ cs2 W ≤ cs1 W ∧
    IsGreatest (sumRates (secrecyCapacity W)) (cs1 W) ∧
    IsGreatest (sumRates (lmsyInner W)) (cs1 W) ∧
    IsGreatest (sumRates (lmsyOuter W)) (cs1 W) := by
  obtain ⟨m, h21, width⟩ := moreCapable_caps h
  have key := sum_sandwich hL (W := W) fun R hR =>
    ((outer_sum_le hR).trans width).trans (le_max_left _ _)
  rw [max_eq_left h21] at key
  exact ⟨m, h21, key⟩

/-- **Envelope-ratio condition.** For every law of `(V, X)`,
`(C₁ - C₂) Σ_v P(v) g(P_{X|v}) ≤ C₁ g(P_X)`, i.e. `g ≥ (1 - C₂/C₁) · (upper envelope of g)`. The
family `n` lists the vectors `P(v) P_{X|v}`, and `ig` is the homogeneous form of `g`. -/
def EnvelopeRatio (W : BroadcastChannel X Y₁ Y₂) : Prop :=
  ∀ (V : Type) [Fintype V] (n : V → X → ℝ), (∀ v, 0 ≤ n v) →
    (cs1 W - cs2 W) * ∑ v, ig (marg1 W) (marg2 W) (n v) ≤
      cs1 W * ig (marg1 W) (marg2 W) (∑ v, n v)

/-- **Envelope-ratio theorem.** -/
theorem moreCapable_region (hL : LMSYInnerBound) [Nonempty X] (h : MoreCapable W)
    (h2 : 0 < cs2 W) (hr : EnvelopeRatio W) :
    secrecyCapacity W = triangle (cs1 W) (cs2 W) ∧ lmsyInner W = triangle (cs1 W) (cs2 W) ∧
    lmsyOuter W = triangle (cs1 W) (cs2 W) := by
  have h21 := (moreCapable_caps h).2.1
  have h1 : 0 < cs1 W := h2.trans_le h21
  refine sandwich hL (triangle_closed _ _) ?_ (triangle_subset_inner h1 h2)
  intro R hR
  refine ⟨hR.1, hR.2.1, ?_⟩
  rw [lmsyOuter_eq] at hR
  obtain ⟨_, _, U, V₁, V₂, _, _, _, m, hm, hmu, _, h4, _, h6⟩ := hR
  have slice : ∀ u, relax1 (marg1 W) (marg2 W) (m u) * cs2 W
      + (D3 (gam (marg1 W) (marg2 W)) (m u) - D1 (gam (marg1 W) (marg2 W)) (m u)) * cs1 W ≤
      cs1 W * cs2 W * tmass (m u) := by
    intro u
    unfold relax1
    rw [(D_ig _ _ _).2.1, (D_ig _ _ _).2.2]
    have a : D2 (ig (marg1 W) (marg2 W)) (m u) ≤ cs1 W * tmass (m u) := by
      refine (Finset.sum_le_sum fun b _ => ig_le_cs1 W
        (sum_nonneg_fun _ fun a => hm u a b)).trans_eq ?_
      rw [← Finset.mul_sum, ← mass_sum, Finset.sum_comm, ← tmass_eq]
    have b : (cs1 W - cs2 W) * D3 (ig (marg1 W) (marg2 W)) (m u) ≤
        cs1 W * D1 (ig (marg1 W) (marg2 W)) (m u) := by
      unfold D3 D1
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hr V₂ (m u a) (hm u a)
    have := mul_le_mul_of_nonneg_left a h2.le
    linarith
  have t1 := mul_le_mul_of_nonneg_right h4 h2.le
  have t2 := mul_le_mul_of_nonneg_right h6 h1.le
  have t3 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => slice u
  rw [← Finset.mul_sum, hmu, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    at t3
  linarith

end MoreCap

/-! ### Products with a tight partner -/

/-- **Hybrid products.** Multiplying a channel with tight inner bound by a fiber-less-noisy channel
keeps the inner bound tight and adds the regions. -/
theorem hybrid_step (hL : LMSYInnerBound) [Nonempty X] [Nonempty X'] {W : BroadcastChannel X Y₁ Y₂}
    {f : X → S} {g : Y₁ → S} {g' : Y₂ → S}
    (h : FiberLessNoisy W f g ∨ FiberLessNoisy (swapBC W) f g') {K : BroadcastChannel X' Y₁' Y₂'}
    (hK : secrecyCapacity K = closure (lmsyInner K)) :
    secrecyCapacity (prodBC W K) = secrecyCapacity W + secrecyCapacity K ∧
    secrecyCapacity (prodBC W K) = closure (lmsyInner (prodBC W K)) := by
  rcases h with h | h
  · obtain ⟨a, b⟩ := fiber_additive hL h K
    exact ⟨a, by rw [a, b, (fiber_capacity hL h).2, hK]⟩
  · obtain ⟨a, b⟩ := fiber_additive_rev hL h K
    refine ⟨a, ?_⟩
    have t := (fiber_capacity hL h).2
    rw [capacity_swap hL, lmsyInner_eq, marg1_swap, marg2_swap, InnerH.swap_eq, closure_swapSet,
      ← lmsyInner_eq] at t
    have t' : secrecyCapacity W = closure (lmsyInner W) := congrArg swapSet t
    rw [a, b, t', hK]

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
