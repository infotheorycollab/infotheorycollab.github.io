import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddStrong

/-! # Additivity of the exponent -/

open MeasureTheory ProbabilityTheory InformationTheory Real Finset
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The optimal type-II exponent at rate `R`, for type-I error tending to zero. -/
def expo {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (P Q : Measure (X × Y)) (R : ℝ) : ℝ :=
  sSup {E | DetAchievable P Q R E}

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- The class with a weaker alternative. -/
def ClassW (p : X → ℝ) (W K : X → Y → ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (S : Y → B → ℝ), IsDegrading p W K S

/-- The class with an independent receiver. -/
def ClassO (W K : X → Y → ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (pT : B → ℝ) (K₁ : X → B → ℝ) (K₂ : B → Y → ℝ),
    IsReceiver W K pT K₁ K₂

/-- The class in which Han's exponent is achieved at the rate `I(V;X|Y)`. -/
def ClassS (p : X → ℝ) (W K : X → Y → ℝ) : Prop :=
  ∀ e r R : ℝ, RegC p W K e r → 0 < R → r ≤ R → DetAchievable (srcLaw p W) (srcLaw p K) R e

theorem blockLaw_zero (P Q : Measure (X × Y)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    blockLaw P 0 = blockLaw Q 0 := by
  ext s _
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [Subsingleton.eq_univ_of_nonempty h]; simp

theorem log_card_le {n M : ℕ} {R : ℝ} (hR : 0 ≤ R) (h : (M : ℝ) ≤ exp (n * R)) :
    log (Fintype.card (Fin M)) ≤ n * R := by
  rw [Fintype.card_fin]
  rcases M.eq_zero_or_pos with h0 | h0
  · subst h0; simp; positivity
  · exact (log_le_iff_le_exp (by exact_mod_cast h0)).mpr h

section Product

variable {d : ℕ} {p : Fin d → X → ℝ} {W K : Fin d → X → Y → ℝ}

/-- A product in which no class condition is used. -/
def plainSys (hp : ∀ k x, 0 < p k x) (hp1 : ∀ k, ∑ x, p k x = 1) (hW : ∀ k, IsChan (W k))
    (hK : ∀ k, IsChan (K k)) : Sys (Fin d) X Y (fun _ => Unit) where
  p := p
  W := W
  K := K
  Ws := ∅
  Os := ∅
  S _ _ _ := 0
  pT _ _ := 0
  K₁ _ _ _ := 0
  K₂ _ _ _ := 0
  p_pos := hp
  p_sum := hp1
  hW := hW
  hK := hK
  disj := disjoint_empty_left _
  hw := by simp
  ho := by simp

/-- A bound on every block is a bound on the exponent. -/
theorem le_of_blockDiv {B : Fin d → Type} [∀ j, Fintype (B j)] (𝒮 : Sys (Fin d) X Y B) {R G E : ℝ}
    (hR : 0 ≤ R) (hG : 0 ≤ G) (h : ∀ (n M : ℕ) (enc : (Fin n × Fin d → X) → Fin M → ℝ), 0 < n →
      Sys.IsEnc enc → log (Fintype.card (Fin M)) ≤ n * R → (𝒮.block n).blockDiv enc ≤ n * G)
    (hE : DetAchievable (prodSource fun k => srcLaw (𝒮.p k) (𝒮.W k))
      (prodSource fun k => srcLaw (𝒮.p k) (𝒮.K k)) R E) : E ≤ G := by
  have (k : Fin d) : IsProbabilityMeasure (srcLaw (𝒮.p k) (𝒮.W k)) :=
    isProbabilityMeasure_srcLaw (𝒮.p_pos k) (𝒮.p_sum k) (𝒮.hW k)
  have (k : Fin d) : IsProbabilityMeasure (srcLaw (𝒮.p k) (𝒮.K k)) :=
    isProbabilityMeasure_srcLaw (𝒮.p_pos k) (𝒮.p_sum k) (𝒮.hK k)
  refine le_of_randAchievable hG (fun n M T hM => ?_) hE.rand
  rcases n.eq_zero_or_pos with h0 | h0
  · subst h0
    rw [blockLaw_zero _ (prodSource fun k => srcLaw (𝒮.p k) (𝒮.K k)), klDiv_self]
    exact bot_le
  · rw [𝒮.klDiv_received T]
    exact ENNReal.ofReal_le_ofReal (h n M _ h0 (Sys.isEnc_encOf T) (log_card_le hR hM))

/-- The centralized bound for a product. -/
theorem prod_le_div (hp : ∀ k x, 0 < p k x) (hp1 : ∀ k, ∑ x, p k x = 1) (hW : ∀ k, IsChan (W k))
    (hK : ∀ k, IsChan (K k)) {R E : ℝ} (hR : 0 ≤ R)
    (hE : DetAchievable (prodSource fun k => srcLaw (p k) (W k))
      (prodSource fun k => srcLaw (p k) (K k)) R E) :
    E ≤ ∑ k, ∑ x, p k x * ∑ y, rl (W k x y) (K k x y) := by
  have hD (k : Fin d) : 0 ≤ ∑ x, p k x * ∑ y, rl (W k x y) (K k x y) :=
    sum_nonneg fun x _ => mul_nonneg (hp k x).le (by
      have := rl_sum_le univ (W k x) (K k x) (fun y _ => ((hW k).pos x y).le)
        (fun y _ => ((hK k).pos x y).le) fun y _ h => absurd h ((hK k).pos x y).ne'
      rwa [(hW k).sum, (hK k).sum, rl_self] at this)
  refine le_of_blockDiv (plainSys hp hp1 hW hK) hR (sum_nonneg fun k _ => hD k)
    (fun n M enc hn he hM => ?_) hE
  obtain ⟨e, r, h1, -, h3, -⟩ := (plainSys hp hp1 hW hK).single_bound hn he hM
  refine h3.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg n))
  obtain ⟨-, -, U, hU, ρ, a1, a2, a3, -⟩ := h1 k (by simp [plainSys])
  exact a3.trans (hanVal_le_div (hW k) (hK k) a1 a2)

/-- The centralized bound for one component. -/
theorem comp_le_div (hp : ∀ k x, 0 < p k x) (hp1 : ∀ k, ∑ x, p k x = 1) (hW : ∀ k, IsChan (W k))
    (hK : ∀ k, IsChan (K k)) {R E : ℝ} (hR : 0 ≤ R) (k : Fin d)
    (hE : DetAchievable (srcLaw (p k) (W k)) (srcLaw (p k) (K k)) R E) :
    E ≤ ∑ k, ∑ x, p k x * ∑ y, rl (W k x y) (K k x y) := by
  have (k : Fin d) : IsProbabilityMeasure (srcLaw (p k) (W k)) :=
    isProbabilityMeasure_srcLaw (hp k) (hp1 k) (hW k)
  have (k : Fin d) : IsProbabilityMeasure (srcLaw (p k) (K k)) :=
    isProbabilityMeasure_srcLaw (hp k) (hp1 k) (hK k)
  have h := detAchievable_prod (P := fun k => srcLaw (p k) (W k))
    (Q := fun k => srcLaw (p k) (K k)) (x := fun _ => R) (E := fun i => if i = k then E else 0)
    fun i => by
      split_ifs with hi
      · subst hi; exact hE
      · exact detAchievable_zero _ _ hR
  simp only [sum_ite_eq', mem_univ, if_true] at h
  exact prod_le_div hp hp1 hW hK (sum_nonneg fun _ _ => hR) h

/-- The sums of component exponents over all positive splits of the rate. -/
def splitValues (P Q : Fin d → Measure (X × Y)) (R : ℝ) : Set ℝ :=
  {s | ∃ x : Fin d → ℝ, (∀ k, 0 < x k) ∧ ∑ k, x k ≤ R ∧ s = ∑ k, expo (P k) (Q k) (x k)}

/-- **Additivity.** If every component is in one of the three classes, then the exponent of the
product at a positive rate is the largest sum of component exponents over all splits of the rate
into positive parts. -/
theorem expo_prod (hd : 0 < d) (hp : ∀ k x, 0 < p k x) (hp1 : ∀ k, ∑ x, p k x = 1)
    (hW : ∀ k, IsChan (W k)) (hK : ∀ k, IsChan (K k))
    (hcl : ∀ k, ClassW (p k) (W k) (K k) ∨ ClassO (W k) (K k) ∨ ClassS (p k) (W k) (K k))
    (hHan : HanFinite) (hSha : ShaLowerBound) {R : ℝ} (hR : 0 < R) :
    BddAbove {E | DetAchievable (prodSource fun k => srcLaw (p k) (W k))
        (prodSource fun k => srcLaw (p k) (K k)) R E} ∧
      expo (prodSource fun k => srcLaw (p k) (W k)) (prodSource fun k => srcLaw (p k) (K k)) R =
        sSup (splitValues (fun k => srcLaw (p k) (W k)) (fun k => srcLaw (p k) (K k)) R) := by
  classical
  have iP (k : Fin d) : IsProbabilityMeasure (srcLaw (p k) (W k)) :=
    isProbabilityMeasure_srcLaw (hp k) (hp1 k) (hW k)
  have iQ (k : Fin d) : IsProbabilityMeasure (srcLaw (p k) (K k)) :=
    isProbabilityMeasure_srcLaw (hp k) (hp1 k) (hK k)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set D := ∑ k, ∑ x, p k x * ∑ y, rl (W k x y) (K k x y)
  have hb : BddAbove {E | DetAchievable (prodSource fun k => srcLaw (p k) (W k))
      (prodSource fun k => srcLaw (p k) (K k)) R E} :=
    ⟨D, fun E hE => prod_le_div hp hp1 hW hK hR.le hE⟩
  have hbk (k : Fin d) {x : ℝ} (hx : 0 < x) :
      BddAbove {E | DetAchievable (srcLaw (p k) (W k)) (srcLaw (p k) (K k)) x E} :=
    ⟨D, fun E hE => comp_le_div hp hp1 hW hK hx.le k hE⟩
  have hz (k : Fin d) {x : ℝ} (hx : 0 < x) : 0 ≤ expo (srcLaw (p k) (W k)) (srcLaw (p k) (K k)) x :=
    le_csSup (hbk k hx) (detAchievable_zero _ _ hx.le)
  -- achievability
  have hge (s : ℝ) (hs : s ∈ splitValues (fun k => srcLaw (p k) (W k))
      (fun k => srcLaw (p k) (K k)) R) : s ≤ expo (prodSource fun k => srcLaw (p k) (W k))
        (prodSource fun k => srcLaw (p k) (K k)) R := by
    obtain ⟨x, hx, hxR, rfl⟩ := hs
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / d := by positivity
    have h1 (k : Fin d) : ∃ E, DetAchievable (srcLaw (p k) (W k)) (srcLaw (p k) (K k)) (x k) E ∧
        expo (srcLaw (p k) (W k)) (srcLaw (p k) (K k)) (x k) - ε / d < E :=
      exists_lt_of_lt_csSup (s := {E | DetAchievable (srcLaw (p k) (W k)) (srcLaw (p k) (K k)) (x k) E})
        ⟨0, detAchievable_zero _ _ (hx k).le⟩ (sub_lt_self _ hδ)
    choose E h2 h3 using h1
    have h4 := le_csSup hb ((detAchievable_prod h2).mono_rate hxR)
    have h5 := sum_le_sum fun k (_ : k ∈ univ) => (h3 k).le
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity)] at h5
    change _ ≤ expo _ _ _ at h4
    linarith
  have hbs : BddAbove (splitValues (fun k => srcLaw (p k) (W k)) (fun k => srcLaw (p k) (K k)) R) :=
    ⟨_, fun s hs => hge s hs⟩
  have hne : (splitValues (fun k => srcLaw (p k) (W k)) (fun k => srcLaw (p k) (K k)) R).Nonempty :=
    ⟨_, fun _ => R / d, fun _ => by positivity, by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)],
      rfl⟩
  refine ⟨hb, le_antisymm ?_ (csSup_le hne hge)⟩
  -- the converse
  have hdat (k : Fin d) : ∃ (B : Type) (_ : Fintype B) (S : Y → B → ℝ) (pT : B → ℝ)
      (K₁ : X → B → ℝ) (K₂ : B → Y → ℝ), IsDegrading (p k) (W k) (K k) S ∨
        IsReceiver (W k) (K k) pT K₁ K₂ ∨ ClassS (p k) (W k) (K k) := by
    rcases hcl k with ⟨B, hB, S, h⟩ | ⟨B, hB, pT, K₁, K₂, h⟩ | h
    · exact ⟨B, hB, S, 0, 0, 0, Or.inl h⟩
    · exact ⟨B, hB, 0, pT, K₁, K₂, Or.inr (Or.inl h)⟩
    · exact ⟨Unit, inferInstance, 0, 0, 0, 0, Or.inr (Or.inr h)⟩
  choose B hB S pT K₁ K₂ hB1 using hdat
  let 𝒮 : Sys (Fin d) X Y B :=
    { p := p, W := W, K := K, S := S, pT := pT, K₁ := K₁, K₂ := K₂
      Ws := univ.filter fun k => IsDegrading (p k) (W k) (K k) (S k)
      Os := univ.filter fun k => IsReceiver (W k) (K k) (pT k) (K₁ k) (K₂ k) ∧
        ¬IsDegrading (p k) (W k) (K k) (S k)
      p_pos := hp, p_sum := hp1, hW := hW, hK := hK
      disj := disjoint_left.mpr fun k h h' => (mem_filter.mp h').2.2 (mem_filter.mp h).2
      hw := fun k h => (mem_filter.mp h).2
      ho := fun k h => (mem_filter.mp h).2.1 }
  have hG : 0 ≤ sSup (splitValues (fun k => srcLaw (p k) (W k)) (fun k => srcLaw (p k) (K k)) R) := by
    obtain ⟨s, hs⟩ := hne
    refine le_trans ?_ (le_csSup hbs hs)
    obtain ⟨x, hx, -, rfl⟩ := hs
    exact sum_nonneg fun k _ => hz k (hx k)
  refine csSup_le ⟨0, detAchievable_zero _ _ hR.le⟩ fun E hE =>
    le_of_blockDiv 𝒮 hR.le hG (fun n M enc hn he hM => ?_) hE
  set b := (𝒮.block n).blockDiv enc
  set G := sSup (splitValues (fun k => srcLaw (p k) (W k)) (fun k => srcLaw (p k) (K k)) R)
  have key {η : ℝ} (hη : 0 < η) (hη1 : η < 1) : (1 - η) * b ≤ n * G := by
    obtain ⟨e, r, x, h1, h2, h3, h4, h5, h6⟩ := 𝒮.split_bound hn he hR hM hη hη1
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    refine le_trans (sum_le_sum fun k _ => ?_) (le_csSup hbs ⟨x, fun k => (h3 k).1, h5, rfl⟩)
    refine le_csSup (hbk k (h3 k).1) ?_
    change DetAchievable (srcLaw (p k) (W k)) (srcLaw (p k) (K k)) (x k) (e k)
    by_cases hw : IsDegrading (p k) (W k) (K k) (S k)
    · have hw' : k ∈ 𝒮.Ws := mem_filter.mpr ⟨mem_univ k, hw⟩
      exact hSha.binning hHan (hp k) (hp1 k) (hW k) (hK k)
        (h1 k (disjoint_left.mp 𝒮.disj hw')) (h3 k).1 (h3 k).2 (h4 k hw')
    · by_cases ho : IsReceiver (W k) (K k) (pT k) (K₁ k) (K₂ k)
      · exact hHan.closed (hp k) (hp1 k) (hW k) (hK k)
          (h2 k (mem_filter.mpr ⟨mem_univ k, ho, hw⟩)) (h3 k).1 (h3 k).2
      · exact ((hB1 k).resolve_left hw).resolve_left ho _ _ _
          (h1 k fun h => ho (mem_filter.mp h).2.1) (h3 k).1 (h3 k).2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : 0 < min (1 / 2) (ε / (|b| + 1)) := lt_min (by norm_num) (by positivity)
  have h1 := key hη ((min_le_left _ _).trans_lt (by norm_num))
  have h2 : min (1 / 2) (ε / (|b| + 1)) * b ≤ ε := by
    calc min (1 / 2) (ε / (|b| + 1)) * b ≤ min (1 / 2) (ε / (|b| + 1)) * |b| :=
          mul_le_mul_of_nonneg_left (le_abs_self b) hη.le
      _ ≤ ε / (|b| + 1) * |b| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg b)
      _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg b]
  linarith

end Product

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
