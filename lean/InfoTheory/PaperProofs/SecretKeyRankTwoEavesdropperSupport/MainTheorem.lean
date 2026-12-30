import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Prop1
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.NonActivation

/-!
# Theorem 1 (full equivalence), Corollary 1, and Theorem 2 for the rank-two class

`theorem_one` closes the cycle (i) ⇒ (ii) ⇒ (iii) ⇒ (iv) ⇒ (v) ⇒ (i), with (v) ⇒ (vi) ⇒ (i). The assumed
literature inputs enter only through (i) ⇒ (ii), which uses `NecessityInputs`, and (vi) ⇒ (i), which
uses `GA_boundB1`. Results that do not mention `B₁` assume `NecessityInputs` only.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-- The published theorems used to prove that zero capacity implies the weak-bias inequality (see
    `CitedInputs`). -/
structure NecessityInputs : Prop where
  blocks : GA_blocks
  publicMessage : GA_publicMessage
  randomize : GA_randomize
  oneWay : MW_oneWay
  ggkFilter : GGK_theorem3
  ggkOneCopy : GGK_corollary1

/-- All published theorems assumed by Theorem 1: `NecessityInputs` and `S ≤ B₁`. -/
structure LiteratureInputs : Prop extends NecessityInputs where
  boundB1 : GA_boundB1

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {P : ProbDist (X × Y × Z)} {D : X → Y → ℝ} {t : Z → ℝ}

/-- In condition (iii), `a ≠ 0` and `b ≠ 0`. -/
lemma RankTwoTest.ab_ne {κ lam : ℝ} (h : RankTwoTest P D t κ lam) :
    (∃ x, aD D x ≠ 0) ∧ ∃ y, bD D y ≠ 0 := aD_ne h.dep h.structP

/-- **Theorem 1** for any posterior line of a source with dependent `P_XY`:
    (i) `S = 0`; (ii) the weak-bias inequality under every tilt; (iii) the explicit test; (iv) a
    binary less-noisy decoupling certificate; (v) a less-noisy decoupling certificate;
    (vi) `B₁ = 0`. -/
theorem theorem_one_line (L : LiteratureInputs) (h : PosteriorLine P D t)
    (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y) :
    List.TFAE [secretKeyCapacity P = 0, WeakBias P, ∃ κ lam : ℝ, RankTwoTest P D t κ lam,
      ∃ V : DMC (X × Y) (Fin 2), IsCertificate P V,
      ∃ (k : ℕ) (V : DMC (X × Y) (Fin k)), IsCertificate P V, boundB1 P = 0] := by
  tfae_have 1 → 2 := weakBias_of_zero L.blocks L.publicMessage L.randomize L.oneWay L.ggkFilter
    L.ggkOneCopy P
  tfae_have 2 → 3 := fun hW => rankTwoTest_of_weakBias hW h hdep
  tfae_have 3 → 4 := fun ⟨_, _, hT⟩ => by
    obtain ⟨V, hV, -, -⟩ := rankTwo_certificate hT
    exact ⟨V, hV⟩
  tfae_have 4 → 5 := fun ⟨V, hV⟩ => ⟨2, V, hV⟩
  tfae_have 5 → 1 := fun ⟨_, V, hV⟩ => secretKeyCapacity_eq_zero_of_certificate P V hV
  tfae_have 5 → 6 := fun ⟨_, V, hV⟩ => boundB1_eq_zero_of_certificate P V hV
  tfae_have 6 → 1 := fun hB =>
    le_antisymm (hB ▸ L.boundB1 X Y Z P) (secretKeyCapacity_nonneg' P)
  tfae_finish

/-- **Theorem 1.** If `P_XY` is dependent and Eve's channel has rank two, then the posterior line of
    Lemma 4 exists, and for each such line `(D, t)` the six conditions are equivalent. -/
theorem theorem_one (L : LiteratureInputs) (P : ProbDist (X × Y × Z)) (hr : eveRank P = 2)
    (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y) :
    (∃ (D : X → Y → ℝ) (t : Z → ℝ), PosteriorLine P D t) ∧
    ∀ (D : X → Y → ℝ) (t : Z → ℝ), PosteriorLine P D t →
      List.TFAE [secretKeyCapacity P = 0, WeakBias P, ∃ κ lam : ℝ, RankTwoTest P D t κ lam,
        ∃ V : DMC (X × Y) (Fin 2), IsCertificate P V,
        ∃ (k : ℕ) (V : DMC (X × Y) (Fin k)), IsCertificate P V, boundB1 P = 0] :=
  ⟨exists_posteriorLine P hr.le, fun _ _ h => theorem_one_line L h hdep⟩

/-- (i) ⇔ (iii), without the bound `S ≤ B₁`. -/
theorem zero_iff_test (L : NecessityInputs) (h : PosteriorLine P D t)
    (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y) :
    secretKeyCapacity P = 0 ↔ ∃ κ lam : ℝ, RankTwoTest P D t κ lam := by
  constructor
  · intro hS
    exact rankTwoTest_of_weakBias (weakBias_of_zero L.blocks L.publicMessage L.randomize L.oneWay
      L.ggkFilter L.ggkOneCopy P hS) h hdep
  · rintro ⟨κ, lam, hT⟩
    exact secretKeyCapacity_eq_zero_of_test hT

/-! ## Rank at most one, and product laws -/

/-- The constant certificate of a source with a product honest law. -/
theorem certificate_of_product (hind : ∀ x y, pxy P (x, y) = pX P x * pY P y) :
    ∃ V : DMC (X × Y) (Fin 1), IsCertificate P V := by
  let V : DMC (X × Y) (Fin 1) := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
  refine ⟨V, eveVersion P, isEveChannel_eveVersion P, ?_, ?_⟩
  · intro K _ R hR
    have h0 : mutualInfo (outJoint R V) = 0 := by
      rw [mutualInfo_eq_sub, ivsk_condEntropy_eq, Fintype.sum_unique]
      unfold colEnt shannonEntropy
      have e1 : ∀ k, (outJoint R V).pmf (k, default) = (outJoint R V).fst.pmf k := by
        intro k
        show _ = ∑ o : Fin 1, (outJoint R V).pmf (k, o)
        rw [Fintype.sum_unique]
      rw [Finset.sum_congr rfl fun k _ => congrArg negPLogP (e1 k),
        Finset.sum_congr rfl fun k _ => e1 k, ProbDist.sum_one]
      have : negPLogP 1 = 0 := by simp [negPLogP, log2]
      rw [this]; ring
    rw [h0]; exact mutualInfo_nonneg _
  · intro x y j
    have e : ∀ x y, certJoint P V x y j = pxy P (x, y) := fun x y => mul_one _
    simp only [e]
    rw [pxy_sum2, mul_one, hind]; rfl

/-- A nondegenerate posterior line forces Eve's channel to have rank at least two. -/
lemma one_lt_eveRank (h : PosteriorLine P D t) (hD : ∃ x y, D x y ≠ 0)
    (ht : ∃ z, 0 < pz P z ∧ t z ≠ 0) : 1 < eveRank P := by
  classical
  obtain ⟨x, y, hxy⟩ := hD
  obtain ⟨z, hz, htz⟩ := ht
  have hp : 0 < pxy P (x, y) :=
    lt_of_le_of_ne (pxy_nonneg P _) fun hh => hxy (h.supp x y hh.symm)
  have hu : uOf P D (x, y) ≠ 0 := by unfold uOf; exact div_ne_zero hxy hp.ne'
  -- a second support point and a second posterior with different parameters
  obtain ⟨s', hs', hus'⟩ : ∃ s', 0 < pxy P s' ∧ uOf P D s' ≠ uOf P D (x, y) := by
    by_contra hno; push Not at hno
    have hm := h.mean_u
    have : ∀ s, pxy P s * uOf P D s = pxy P s * uOf P D (x, y) := fun s => by
      rcases (pxy_nonneg P s).eq_or_lt with h0 | h0
      · rw [← h0]; ring
      · rw [hno s h0]
    simp only [this, ← Finset.sum_mul, pxy_sum, one_mul] at hm
    exact hu hm
  obtain ⟨z', hz', htz'⟩ : ∃ z', 0 < pz P z' ∧ t z' ≠ t z := by
    by_contra hno; push Not at hno
    have hm := h.mean
    have : ∀ w, pz P w * t w = pz P w * t z := fun w => by
      rcases (pz_nonneg P w).eq_or_lt with h0 | h0
      · rw [← h0]; ring
      · rw [hno w h0]
    simp only [this, ← Finset.sum_mul, pz_sum, one_mul] at hm
    exact htz hm
  let R1 : Z → ℝ := eveMatrix P ⟨(x, y), hp⟩
  let R2 : Z → ℝ := eveMatrix P ⟨s', hs'⟩
  have hli : LinearIndependent ℝ ![R1, R2] := by
    rw [LinearIndependent.pair_iff]
    intro α β hαβ
    have e : ∀ w, 0 < pz P w → (α + β) + t w * (α * uOf P D (x, y) + β * uOf P D s') = 0 := by
      intro w hw
      have h1 : α * R1 w + β * R2 w = 0 := congrFun hαβ w
      have h2 : R1 w = pz P w * (1 + t w * uOf P D (x, y)) := h.channel ⟨(x, y), hp⟩ w
      have h3 : R2 w = pz P w * (1 + t w * uOf P D s') := h.channel ⟨s', hs'⟩ w
      rw [h2, h3] at h1
      refine (mul_eq_zero.mp ?_).resolve_left hw.ne'
      linear_combination h1
    have e1 := e z hz
    have e2 := e z' hz'
    have e3 : α * uOf P D (x, y) + β * uOf P D s' = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr htz')
      linear_combination e2 - e1
    rw [e3, mul_zero, add_zero] at e1
    have hβ : β = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hus')
      linear_combination e3 - uOf P D (x, y) * e1
    exact ⟨by rw [hβ, add_zero] at e1; exact e1, hβ⟩
  have h2 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h2
  have hle : Submodule.span ℝ (Set.range ![R1, R2]) ≤
      Submodule.span ℝ (Set.range (eveMatrix P).row) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨⟨(x, y), hp⟩, rfl⟩
    · exact ⟨⟨s', hs'⟩, rfl⟩
  have h3 := Submodule.finrank_mono hle
  rw [h2, ← Matrix.rank_eq_finrank_span_row] at h3
  exact h3

/-- If Eve's channel has rank at most one, then `S = 0` exactly when `P_XY` is a product. -/
theorem rankOne_zero_iff (L : NecessityInputs) (P : ProbDist (X × Y × Z)) (hr : eveRank P ≤ 1) :
    secretKeyCapacity P = 0 ↔ ∀ x y, pxy P (x, y) = pX P x * pY P y := by
  constructor
  · intro hS
    by_contra hdep
    -- all posteriors equal `P_XY`
    obtain ⟨D, t, h⟩ := exists_posteriorLine P (hr.trans one_le_two)
    have hall : ∀ z, 0 < pz P z → ∀ x y, t z * D x y = 0 := by
      by_contra hno; push Not at hno
      obtain ⟨z, hz, x, y, hxy⟩ := hno
      have hD : D x y ≠ 0 := right_ne_zero_of_mul hxy
      have ht : t z ≠ 0 := left_ne_zero_of_mul hxy
      exact absurd hr (not_le.mpr (one_lt_eveRank h ⟨x, y, hD⟩ ⟨z, hz, ht⟩))
    have h0 : PosteriorLine P D fun _ => 0 := by
      refine ⟨fun x y z => ?_, h.supp, h.sumD, by simp⟩
      rw [h.line]
      rcases (pz_nonneg P z).eq_or_lt with hz | hz
      · rw [← hz]; ring
      · rw [hall z hz]; ring
    obtain ⟨κ, lam, hT⟩ := (zero_iff_test L h0 hdep).1 hS
    obtain ⟨⟨s, hs, hus⟩, ⟨s', hs', hus'⟩⟩ := hT.neg_pos
    have := hT.test 0 ⟨s, s', hs, hs', hus, hus'⟩
    simp [Fpost] at this
    exact absurd hT.kpos (not_lt.mpr this)
  · intro hind
    obtain ⟨V, hV⟩ := certificate_of_product hind
    exact secretKeyCapacity_eq_zero_of_certificate P V hV

/-- Every zero-capacity source whose eavesdropper channel has rank at most two has a less-noisy
    decoupling certificate. -/
theorem certificate_of_zero (L : NecessityInputs) (P : ProbDist (X × Y × Z)) (hr : eveRank P ≤ 2)
    (hS : secretKeyCapacity P = 0) : ∃ (k : ℕ) (V : DMC (X × Y) (Fin k)), IsCertificate P V := by
  by_cases hind : ∀ x y, pxy P (x, y) = pX P x * pY P y
  · obtain ⟨V, hV⟩ := certificate_of_product hind
    exact ⟨1, V, hV⟩
  · obtain ⟨D, t, h⟩ := exists_posteriorLine P hr
    obtain ⟨κ, lam, hT⟩ := (zero_iff_test L h hind).1 hS
    obtain ⟨V, hV, -, -⟩ := rankTwo_certificate hT
    exact ⟨2, V, hV⟩

/-- **Theorem 2, last sentence.** A zero-capacity source of the rank-two class cannot be activated:
    `S(P ⊗ Q) = S(Q)` for every finite source `Q`. -/
theorem nonActivation_rankTwo (L : NecessityInputs) (P : ProbDist (X × Y × Z))
    (hr : eveRank P ≤ 2) (hS : secretKeyCapacity P = 0) {X' Y' Z' : Type} [Fintype X'] [Fintype Y']
    [Fintype Z'] (Q : ProbDist (X' × Y' × Z')) :
    secretKeyCapacity (prodSource P Q) = secretKeyCapacity Q := by
  obtain ⟨k, V, hV⟩ := certificate_of_zero L P hr hS
  exact secretKeyCapacity_prod_of_certificate L.publicMessage L.randomize P V hV Q

/-! ## Corollary 1: two posterior laws -/

/-- `1 + t_z v > 0` for `v ∈ I` and `P_Z(z) > 0`. -/
lemma PosteriorLine.one_add_pos (h : PosteriorLine P D t) {v : ℝ} (hv : InI P D v) {z : Z}
    (hz : 0 < pz P z) : 0 < 1 + t z * v := by
  obtain ⟨s, s', hs, hs', h1, h2⟩ := hv
  have key : ∀ s, 0 < pxy P s → 0 ≤ 1 + t z * uOf P D s := by
    intro s hs
    have e := h.channel ⟨s, hs⟩ z
    have h0 : 0 ≤ eveMatrix P ⟨s, hs⟩ z := div_nonneg (P.nonneg _) hs.le
    rw [e] at h0
    exact (mul_nonneg_iff_of_pos_left hz).1 h0
  refine affine_pos (key s hs) (key s' hs') ?_ ⟨h1, h2⟩
  rintro ⟨e1, e2⟩
  have : t z * (uOf P D s' - uOf P D s) = 0 := by linarith
  have ht : t z = 0 := (mul_eq_zero.mp this).resolve_right (by linarith)
  rw [ht] at e1; linarith

/-- The function `A(v)` of Corollary 1, with `s = −t₋ t₊`. -/
def affineTest (κ lam tm tp v : ℝ) : ℝ :=
  (-(tm * tp) - κ) + (-(tm * tp) * lam - κ * (tm + tp)) * v

/-- With two posterior values, `F(v) = s / ((1 + t₋ v)(1 + t₊ v))` on `I`. -/
lemma Fpost_two (h : PosteriorLine P D t) {tm tp : ℝ} (hm : tm < 0) (hp : 0 < tp)
    (ht : ∀ z, 0 < pz P z → t z = tm ∨ t z = tp) {v : ℝ} (hv : InI P D v) :
    0 < 1 + tm * v ∧ 0 < 1 + tp * v ∧
      Fpost P t v = -(tm * tp) / ((1 + tm * v) * (1 + tp * v)) := by
  classical
  have hne : tm ≠ tp := by linarith
  set μm := ∑ z, if t z = tm then pz P z else 0 with hμm
  set μp := ∑ z, if t z = tm then 0 else pz P z with hμp
  have hsplit : ∀ φ : ℝ → ℝ, ∑ z, pz P z * φ (t z) = μm * φ tm + μp * φ tp := by
    intro φ
    rw [hμm, hμp, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases (pz_nonneg P z).eq_or_lt with h0 | hz
    · rw [← h0]; split_ifs <;> ring
    · rcases ht z hz with e | e
      · rw [if_pos e, if_pos e, e]; ring
      · have : ¬ t z = tm := by rw [e]; exact fun hh => hne hh.symm
        rw [if_neg this, if_neg this, e]; ring
  have h1 : μm + μp = 1 := by
    have := hsplit fun _ => 1
    simp only [mul_one, pz_sum] at this
    exact this.symm
  have h2 : μm * tm + μp * tp = 0 := by
    have := hsplit fun x => x
    rw [h.mean] at this; exact this.symm
  have hd : tp - tm ≠ 0 := by linarith
  have em : μm = tp / (tp - tm) := by
    rw [eq_div_iff hd]; linear_combination tp * h1 - h2
  have ep : μp = -tm / (tp - tm) := by
    rw [eq_div_iff hd]; linear_combination -tm * h1 + h2
  have hexm : ∃ z, 0 < pz P z ∧ t z = tm := by
    by_contra hno; push Not at hno
    have : μm = 0 := Finset.sum_eq_zero fun z _ => by
      split_ifs with e
      · by_contra hz
        exact hno z (lt_of_le_of_ne (pz_nonneg P z) (Ne.symm hz)) e
      · rfl
    rw [em] at this
    exact (div_ne_zero hp.ne' hd) this
  have hexp : ∃ z, 0 < pz P z ∧ t z = tp := by
    by_contra hno; push Not at hno
    have : μp = 0 := Finset.sum_eq_zero fun z _ => by
      split_ifs with e
      · rfl
      · by_contra hz
        have hz' := lt_of_le_of_ne (pz_nonneg P z) (Ne.symm hz)
        exact hno z hz' ((ht z hz').resolve_left e)
    rw [ep] at this
    exact (div_ne_zero (by linarith) hd) this
  obtain ⟨z1, hz1, e1⟩ := hexm
  obtain ⟨z2, hz2, e2⟩ := hexp
  have q1 := h.one_add_pos hv hz1
  have q2 := h.one_add_pos hv hz2
  rw [e1] at q1; rw [e2] at q2
  refine ⟨q1, q2, ?_⟩
  have e3 : Fpost P t v = μm * (tm ^ 2 / (1 + tm * v)) + μp * (tp ^ 2 / (1 + tp * v)) := by
    rw [← hsplit fun x => x ^ 2 / (1 + x * v)]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e3, em, ep, ← curv_two q1.ne' q2.ne' hd]
  ring

/-- With two posterior values, the test (iii) is the pair of endpoint checks. No assumed input. -/
theorem two_values_test_iff (h : PosteriorLine P D t)
    (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y) {tm tp : ℝ} (hm : tm < 0) (hp : 0 < tp)
    (ht : ∀ z, 0 < pz P z → t z = tm ∨ t z = tp) {umin umax : ℝ}
    (hmin : IsLeast (uOf P D '' {s | 0 < pxy P s}) umin)
    (hmax : IsGreatest (uOf P D '' {s | 0 < pxy P s}) umax) :
    (∃ κ lam : ℝ, RankTwoTest P D t κ lam) ↔ ∃ κ lam : ℝ, 0 < κ ∧
      (∀ x y, pxy P (x, y) = pX P x * pY P y + κ * aD D x * bD D y) ∧
      (∀ x y, D x y = aD D x * pY P y + pX P x * bD D y + lam * aD D x * bD D y) ∧
      0 ≤ affineTest κ lam tm tp umin ∧ 0 ≤ affineTest κ lam tm tp umax := by
  -- the test at one point of `I`
  have hpt : ∀ {κ lam v : ℝ}, InI P D v →
      (κ ≤ Delta κ lam v * Fpost P t v ↔ 0 ≤ affineTest κ lam tm tp v) := by
    intro κ lam v hv
    obtain ⟨q1, q2, hF⟩ := Fpost_two h hm hp ht hv
    have hq := mul_pos q1 q2
    rw [hF, mul_div_assoc', le_div_iff₀ hq]
    have e : affineTest κ lam tm tp v =
        Delta κ lam v * -(tm * tp) - κ * ((1 + tm * v) * (1 + tp * v)) := by
      unfold affineTest Delta; ring
    rw [e, sub_nonneg]
  obtain ⟨⟨s0, hs0, e0⟩, hlow⟩ := hmin
  obtain ⟨⟨s1, hs1, e1⟩, hhigh⟩ := hmax
  constructor
  · rintro ⟨κ, lam, hT⟩
    refine ⟨κ, lam, hT.kpos, hT.structP, hT.structD, ?_⟩
    obtain ⟨⟨s, hs, hus⟩, ⟨s', hs', hus'⟩⟩ := hT.neg_pos
    have hlt : umin < umax := by
      have h1 := hlow ⟨s, hs, rfl⟩
      have h2 := hhigh ⟨s', hs', rfl⟩
      linarith
    have hopen : ∀ v ∈ Set.Ioo umin umax, 0 ≤ affineTest κ lam tm tp v := fun v hv => by
      have hI : InI P D v := ⟨s0, s1, hs0, hs1, by rw [e0]; exact hv.1, by rw [e1]; exact hv.2⟩
      exact (hpt hI).1 (hT.test v hI)
    have hc : Continuous (affineTest κ lam tm tp) := by unfold affineTest; fun_prop
    have hcl : Set.Icc umin umax ⊆ {v | 0 ≤ affineTest κ lam tm tp v} := by
      rw [← closure_Ioo hlt.ne]
      exact closure_minimal hopen (isClosed_le continuous_const hc)
    exact ⟨hcl ⟨le_rfl, hlt.le⟩, hcl ⟨hlt.le, le_rfl⟩⟩
  · rintro ⟨κ, lam, hκ, hP, hD, hA0, hA1⟩
    refine ⟨κ, lam, ⟨h.line, h.supp, hdep, hκ, hP, hD, fun v hv => (hpt hv).2 ?_⟩⟩
    obtain ⟨s, s', hs, hs', h1, h2⟩ := hv
    have b1 : umin < v := lt_of_le_of_lt (hlow ⟨s, hs, rfl⟩) h1
    have b2 : v < umax := lt_of_lt_of_le h2 (hhigh ⟨s', hs', rfl⟩)
    have e : (umax - umin) * affineTest κ lam tm tp v =
        (umax - v) * affineTest κ lam tm tp umin + (v - umin) * affineTest κ lam tm tp umax := by
      unfold affineTest; ring
    have : 0 ≤ (umax - umin) * affineTest κ lam tm tp v := by
      rw [e]
      exact add_nonneg (mul_nonneg (by linarith) hA0) (mul_nonneg (by linarith) hA1)
    exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this

/-- **Corollary 1.** If `t_Z` takes exactly two values `t₋ < 0 < t₊`, then `S = 0` if and only if the
    identities (9) hold with some `κ > 0`, `λ`, and `A(min u) ≥ 0`, `A(max u) ≥ 0`. -/
theorem corollary_one (L : NecessityInputs) (h : PosteriorLine P D t)
    (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y) {tm tp : ℝ} (hm : tm < 0) (hp : 0 < tp)
    (ht : ∀ z, 0 < pz P z → t z = tm ∨ t z = tp) {umin umax : ℝ}
    (hmin : IsLeast (uOf P D '' {s | 0 < pxy P s}) umin)
    (hmax : IsGreatest (uOf P D '' {s | 0 < pxy P s}) umax) :
    secretKeyCapacity P = 0 ↔ ∃ κ lam : ℝ, 0 < κ ∧
      (∀ x y, pxy P (x, y) = pX P x * pY P y + κ * aD D x * bD D y) ∧
      (∀ x y, D x y = aD D x * pY P y + pX P x * bD D y + lam * aD D x * bD D y) ∧
      0 ≤ affineTest κ lam tm tp umin ∧ 0 ≤ affineTest κ lam tm tp umax :=
  (zero_iff_test L h hdep).trans (two_values_test_iff h hdep hm hp ht hmin hmax)

/-- A binary eavesdropper has rank at most two. -/
lemma eveRank_le_two_of_binary (P : ProbDist (X × Y × Fin 2)) : eveRank P ≤ 2 := by
  have := Matrix.rank_le_card_width (eveMatrix P)
  rw [Fintype.card_fin] at this
  exact this

/-- For a binary `Z` that is not independent of `(X, Y)`, the posterior line has exactly two values
    `t₋ < 0 < t₊`. -/
theorem binary_two_values {P : ProbDist (X × Y × Fin 2)} {t : Fin 2 → ℝ} (h : PosteriorLine P D t)
    (hr : 1 < eveRank P) :
    ∃ tm tp : ℝ, tm < 0 ∧ 0 < tp ∧ (∃ z, 0 < pz P z ∧ t z = tm) ∧ (∃ z, 0 < pz P z ∧ t z = tp) ∧
      ∀ z, t z = tm ∨ t z = tp := by
  obtain ⟨-, z, hz, htz⟩ := h.nondeg hr
  have hmean := h.mean
  rw [Fin.sum_univ_two] at hmean
  have h0 := pz_nonneg P 0
  have h1 := pz_nonneg P 1
  have key : 0 < pz P 0 ∧ 0 < pz P 1 ∧ t 0 ≠ 0 ∧ t 1 ≠ 0 := by
    fin_cases z
    · have hz' : 0 < pz P 0 := hz
      have ht' : t 0 ≠ 0 := htz
      have hp : pz P 1 * t 1 ≠ 0 := fun hh => by
        rw [hh, add_zero] at hmean
        exact (mul_ne_zero hz'.ne' ht') hmean
      exact ⟨hz', lt_of_le_of_ne h1 (Ne.symm (left_ne_zero_of_mul hp)), ht',
        right_ne_zero_of_mul hp⟩
    · have hz' : 0 < pz P 1 := hz
      have ht' : t 1 ≠ 0 := htz
      have hp : pz P 0 * t 0 ≠ 0 := fun hh => by
        rw [hh, zero_add] at hmean
        exact (mul_ne_zero hz'.ne' ht') hmean
      exact ⟨lt_of_le_of_ne h0 (Ne.symm (left_ne_zero_of_mul hp)), hz',
        right_ne_zero_of_mul hp, ht'⟩
  obtain ⟨p0, p1, n0, n1⟩ := key
  rcases lt_or_gt_of_ne n0 with s0 | s0
  · have s1 : 0 < t 1 := by
      by_contra hc; push Not at hc
      nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr p0) s0, mul_nonneg p1.le (neg_nonneg.mpr hc)]
    exact ⟨t 0, t 1, s0, s1, ⟨0, p0, rfl⟩, ⟨1, p1, rfl⟩, fun z => by fin_cases z <;> simp⟩
  · have s1 : t 1 < 0 := by
      by_contra hc; push Not at hc
      nlinarith [mul_pos p0 s0, mul_nonneg p1.le hc]
    exact ⟨t 1, t 0, s1, s0, ⟨1, p1, rfl⟩, ⟨0, p0, rfl⟩, fun z => by fin_cases z <;> simp⟩

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
