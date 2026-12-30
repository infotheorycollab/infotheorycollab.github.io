import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Info

/-!
The published single-letter regions, written with the information quantities of the joint law of
`(U, V₁, V₂, X, Y₁, Y₂)`, and their equality with the table forms.

* `lmsyInner` : Liu, Maric, Spasojevic, Yates (IEEE T-IT 2008), Theorem 4 (inner bound).
* `lmsyOuter` : the same paper, Theorem 3 (outer bound).
* `eqOuter`   : Xu, Cao, Chen (IEEE T-IT 2009), (57)-(65) at `R₀ = 0`, `R_{e1} = R₁`, `R_{e2} = R₂`,
  over a given class of auxiliaries; the class of all laws gives their first region, which is also
  the outer bound of Goldfeld, Kramer, Permuter (IEEE T-IT 2017), Theorem 3, at zero leakage and
  zero common rate.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge

variable {X Y Z Y₁ Y₂ U V₁ V₂ : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype U] [Fintype V₁] [Fintype V₂]

/-- Channel to receiver 1. -/
def marg1 (W : BroadcastChannel X Y₁ Y₂) : DMC X Y₁ where
  trans := fun x y => ∑ z, W.trans x (y, z)
  nonneg := fun x y => Finset.sum_nonneg fun z _ => W.nonneg x (y, z)
  sum_one := fun x => by rw [← Fintype.sum_prod_type']; exact W.sum_one x

/-- Channel to receiver 2. -/
def marg2 (W : BroadcastChannel X Y₁ Y₂) : DMC X Y₂ where
  trans := fun x z => ∑ y, W.trans x (y, z)
  nonneg := fun x z => Finset.sum_nonneg fun y _ => W.nonneg x (y, z)
  sum_one := fun x => by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact W.sum_one x

lemma law1_marg1 (P : ProbDist (U × V₁ × V₂ × X)) (W : BroadcastChannel X Y₁ Y₂) :
    (law1 P W).map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1)) = law1 P (marg1 W) := by
  classical
  refine ProbDist_ext fun ⟨u, a, b, x, y⟩ => ?_
  simp only [ProbDist.map, law1, marg1, Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp [Finset.sum_ite_irrel, Finset.mul_sum]

lemma law1_marg2 (P : ProbDist (U × V₁ × V₂ × X)) (W : BroadcastChannel X Y₁ Y₂) :
    (law1 P W).map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2)) = law1 P (marg2 W) := by
  classical
  refine ProbDist_ext fun ⟨u, a, b, x, y⟩ => ?_
  simp only [ProbDist.map, law1, marg2, Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp [Finset.sum_ite_irrel, Finset.mul_sum]

/-! ### Names for the information quantities -/

section Quantities
variable (P : ProbDist (U × V₁ × V₂ × X)) (W : BroadcastChannel X Y₁ Y₂)

/-- `I(V₁;Y₁|U)` -/
def iV1Y1 : ℝ := cmi (law1 P W) (fun t => t.2.1) (fun t => t.2.2.2.2.1) (fun t => t.1)
/-- `I(V₁;Y₂|U)` -/
def iV1Y2 : ℝ := cmi (law1 P W) (fun t => t.2.1) (fun t => t.2.2.2.2.2) (fun t => t.1)
/-- `I(V₂;Y₁|U)` -/
def iV2Y1 : ℝ := cmi (law1 P W) (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => t.1)
/-- `I(V₂;Y₂|U)` -/
def iV2Y2 : ℝ := cmi (law1 P W) (fun t => t.2.2.1) (fun t => t.2.2.2.2.2) (fun t => t.1)
/-- `I(V₁;Y₁|V₂,U)` -/
def iV1Y1c : ℝ := cmi (law1 P W) (fun t => t.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.2.2.1, t.1))
/-- `I(V₁;Y₂|V₂,U)` -/
def iV1Y2c : ℝ := cmi (law1 P W) (fun t => t.2.1) (fun t => t.2.2.2.2.2) (fun t => (t.2.2.1, t.1))
/-- `I(V₂;Y₁|V₁,U)` -/
def iV2Y1c : ℝ := cmi (law1 P W) (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.2.1, t.1))
/-- `I(V₂;Y₂|V₁,U)` -/
def iV2Y2c : ℝ := cmi (law1 P W) (fun t => t.2.2.1) (fun t => t.2.2.2.2.2) (fun t => (t.2.1, t.1))
/-- `I(V₁;V₂|U)` -/
def iV1V2 : ℝ := cmi (law1 P W) (fun t => t.2.1) (fun t => t.2.2.1) (fun t => t.1)
/-- `min {I(U;Y₁), I(U;Y₂)}` -/
def iUmin : ℝ := min (minf (law1 P W) (fun t => t.1) (fun t => t.2.2.2.2.1))
  (minf (law1 P W) (fun t => t.1) (fun t => t.2.2.2.2.2))

end Quantities

/-- `U → (V₁, V₂) → X`, i.e. `I(U;X|V₁,V₂) = 0`. -/
def MarkovU12 (P : ProbDist (U × V₁ × V₂ × X)) : Prop :=
  cmi P (fun t => t.1) (fun t => t.2.2.2) (fun t => (t.2.1, t.2.2.1)) = 0
/-- `U → V₁ → X`. -/
def MarkovU1 (P : ProbDist (U × V₁ × V₂ × X)) : Prop :=
  cmi P (fun t => t.1) (fun t => t.2.2.2) (fun t => t.2.1) = 0
/-- `U → V₂ → X`. -/
def MarkovU2 (P : ProbDist (U × V₁ × V₂ × X)) : Prop :=
  cmi P (fun t => t.1) (fun t => t.2.2.2) (fun t => t.2.2.1) = 0
/-- `V₁` and `V₂` are independent. -/
def IndepV (P : ProbDist (U × V₁ × V₂ × X)) : Prop :=
  minf P (fun t => t.2.1) (fun t => t.2.2.1) = 0

/-- Inner bound (Liu et al., Theorem 4). -/
def lmsyInner (W : BroadcastChannel X Y₁ Y₂) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ (U V₁ V₂ : Type) (_ : Fintype U) (_ : Fintype V₁) (_ : Fintype V₂)
    (P : ProbDist (U × V₁ × V₂ × X)), MarkovU12 P ∧
    R.1 ≤ iV1Y1 P W - iV1V2 P W - iV1Y2c P W ∧ R.2 ≤ iV2Y2 P W - iV1V2 P W - iV2Y1c P W}

/-- Outer bound (Liu et al., Theorem 3). -/
def lmsyOuter (W : BroadcastChannel X Y₁ Y₂) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ (U V₁ V₂ : Type) (_ : Fintype U) (_ : Fintype V₁) (_ : Fintype V₂)
    (P : ProbDist (U × V₁ × V₂ × X)), MarkovU12 P ∧ MarkovU1 P ∧ MarkovU2 P ∧
    R.1 ≤ min (iV1Y1 P W - iV1Y2 P W) (iV1Y1c P W - iV1Y2c P W) ∧
    R.2 ≤ min (iV2Y2 P W - iV2Y1 P W) (iV2Y2c P W - iV2Y1c P W)}

/-- Constraints (59)-(65) of Xu, Cao and Chen at `R₀ = 0`, `R_{e1} = R₁`, `R_{e2} = R₂`. -/
def EqConstraints (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (U × V₁ × V₂ × X)) (R : ℝ × ℝ) :
    Prop :=
  0 ≤ iUmin P W ∧ R.1 ≤ iV1Y1 P W + iUmin P W ∧ R.2 ≤ iV2Y2 P W + iUmin P W ∧
  R.1 + R.2 ≤ iV2Y2c P W + iV1Y1 P W + iUmin P W ∧ R.1 + R.2 ≤ iV1Y1c P W + iV2Y2 P W + iUmin P W ∧
  R.1 ≤ min (iV1Y1 P W - iV1Y2 P W) (iV1Y1c P W - iV1Y2c P W) ∧
  R.2 ≤ min (iV2Y2 P W - iV2Y1 P W) (iV2Y2c P W - iV2Y1c P W)

/-- A class of auxiliary laws. -/
abbrev AuxClass (X : Type) [Fintype X] := ∀ (U V₁ V₂ : Type) [Fintype U] [Fintype V₁] [Fintype V₂],
  ProbDist (U × V₁ × V₂ × X) → Prop

/-- The region cut out by `EqConstraints` over a class of auxiliaries. -/
def eqOuter (Q : AuxClass X) (W : BroadcastChannel X Y₁ Y₂) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ (U V₁ V₂ : Type) (_ : Fintype U) (_ : Fintype V₁) (_ : Fintype V₂)
    (P : ProbDist (U × V₁ × V₂ × X)), Q U V₁ V₂ P ∧ EqConstraints W P R}

/-- All laws. -/
def Q1 : AuxClass X := fun _ _ _ _ _ _ _ => True
/-- Laws with `U → (V₁, V₂) → X`. -/
def Q2 : AuxClass X := fun _ _ _ _ _ _ P => MarkovU12 P
/-- Laws with `V₁` and `V₂` independent. -/
def Q3 : AuxClass X := fun _ _ _ _ _ _ P => IndepV P

/-- The outer region in table form. -/
def OuterH (A : DMC X Y) (B : DMC X Z) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ (U V₁ V₂ : Type) (_ : Fintype U) (_ : Fintype V₁) (_ : Fintype V₂)
    (m : U → V₁ → V₂ → X → ℝ), (∀ u a b, 0 ≤ m u a b) ∧ ∑ u, tmass (m u) = 1 ∧
    R.1 ≤ ∑ u, (D0 (gam A B) (m u) - D1 (gam A B) (m u)) ∧ R.1 ≤ ∑ u, relax1 A B (m u) ∧
    R.2 ≤ ∑ u, relax2 A B (m u) ∧ R.2 ≤ ∑ u, (D3 (gam A B) (m u) - D1 (gam A B) (m u))}

/-! ### Values -/

theorem law_values (P : ProbDist (U × V₁ × V₂ × X)) (W : BroadcastChannel X Y₁ Y₂) :
    iV1Y1 P W - iV1V2 P W - iV1Y2c P W = ∑ u, rate1 (marg1 W) (marg2 W) (tab P u) ∧
    iV2Y2 P W - iV1V2 P W - iV2Y1c P W = ∑ u, rate2 (marg1 W) (marg2 W) (tab P u) ∧
    iV1Y1 P W - iV1Y2 P W = ∑ u, (D0 (gam (marg1 W) (marg2 W)) (tab P u)
      - D1 (gam (marg1 W) (marg2 W)) (tab P u)) ∧
    iV1Y1c P W - iV1Y2c P W = ∑ u, relax1 (marg1 W) (marg2 W) (tab P u) ∧
    iV2Y2 P W - iV2Y1 P W = ∑ u, relax2 (marg1 W) (marg2 W) (tab P u) ∧
    iV2Y2c P W - iV2Y1c P W = ∑ u, (D3 (gam (marg1 W) (marg2 W)) (tab P u)
      - D1 (gam (marg1 W) (marg2 W)) (tab P u)) := by
  have a1 := cmi1 P (marg1 W); have a2 := cmi2 P (marg1 W)
  have a12 := cmi12 P (marg1 W); have a21 := cmi21 P (marg1 W)
  have b1 := cmi1 P (marg2 W); have b2 := cmi2 P (marg2 W)
  have b12 := cmi12 P (marg2 W); have b21 := cmi21 P (marg2 W)
  have v := cmiV P W
  rw [← law1_marg1, cmi_map] at a1 a2 a12 a21
  rw [← law1_marg2, cmi_map] at b1 b2 b12 b21
  change iV1Y1 P W = _ at a1; change iV2Y1 P W = _ at a2
  change iV1Y1c P W = _ at a12; change iV2Y1c P W = _ at a21
  change iV1Y2 P W = _ at b1; change iV2Y2 P W = _ at b2
  change iV1Y2c P W = _ at b12; change iV2Y2c P W = _ at b21
  change iV1V2 P W = _ at v
  rw [a1, a2, a12, a21, b1, b2, b12, b21, v]
  have g : ∀ u, D0 (gam (marg1 W) (marg2 W)) (tab P u) = D0 (fun v => ent (out (marg1 W) v)) (tab P u)
      - D0 (fun v => ent (out (marg2 W) v)) (tab P u) ∧
      D1 (gam (marg1 W) (marg2 W)) (tab P u) = D1 (fun v => ent (out (marg1 W) v)) (tab P u)
      - D1 (fun v => ent (out (marg2 W) v)) (tab P u) ∧
      D2 (gam (marg1 W) (marg2 W)) (tab P u) = D2 (fun v => ent (out (marg1 W) v)) (tab P u)
      - D2 (fun v => ent (out (marg2 W) v)) (tab P u) ∧
      D3 (gam (marg1 W) (marg2 W)) (tab P u) = D3 (fun v => ent (out (marg1 W) v)) (tab P u)
      - D3 (fun v => ent (out (marg2 W) v)) (tab P u) := fun u => by
    simp [D0, D1, D2, D3, gam, Finset.sum_sub_distrib]
  simp only [rate1, rate2, relax1, relax2, pen, g, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma cmi_nonneg {Ω C C' C'' : Type} [Fintype Ω] [Fintype C] [Fintype C'] [Fintype C'']
    (J : ProbDist Ω) (f : Ω → C) (g : Ω → C') (h : Ω → C'') : 0 ≤ cmi J f g h :=
  condMutualInfo_nonneg _

lemma iUmin_nonneg (P : ProbDist (U × V₁ × V₂ × X)) (W : BroadcastChannel X Y₁ Y₂) :
    0 ≤ iUmin P W := le_min (mutualInfo_nonneg _) (mutualInfo_nonneg _)

/-- The two single-user constraints imply all the others. -/
lemma eqConstraints_iff (P : ProbDist (U × V₁ × V₂ × X)) (W : BroadcastChannel X Y₁ Y₂)
    (R : ℝ × ℝ) : EqConstraints W P R ↔
      R.1 ≤ min (iV1Y1 P W - iV1Y2 P W) (iV1Y1c P W - iV1Y2c P W) ∧
      R.2 ≤ min (iV2Y2 P W - iV2Y1 P W) (iV2Y2c P W - iV2Y1c P W) := by
  refine ⟨fun h => h.2.2.2.2.2, fun h => ?_⟩
  have h0 := iUmin_nonneg P W
  have h1 : 0 ≤ iV1Y2 P W := cmi_nonneg _ _ _ _
  have h2 : 0 ≤ iV2Y1 P W := cmi_nonneg _ _ _ _
  have h3 : 0 ≤ iV1Y2c P W := cmi_nonneg _ _ _ _
  have h4 : 0 ≤ iV2Y1c P W := cmi_nonneg _ _ _ _
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h.imp le_min_iff.mp le_min_iff.mp
  exact ⟨h0, by linarith, by linarith, by linarith, by linarith, h⟩

/-! ### Realizing a table family by a law with all Markov chains -/

/-- Entropy only depends on the partition of the support. -/
lemma Hf_congr' {Ω C C' : Type} [Fintype Ω] [Fintype C] [Fintype C'] (J : ProbDist Ω) (f : Ω → C)
    (g : Ω → C') (h : ∀ s t, J.pmf s ≠ 0 → J.pmf t ≠ 0 → (f s = f t ↔ g s = g t)) :
    Hf J f = Hf J g := by
  classical
  rw [Hf_eq, Hf_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : J.pmf w = 0
  · simp [hw]
  · congr 3
    refine Finset.sum_congr rfl fun w' _ => ?_
    by_cases hw' : J.pmf w' = 0
    · simp [hw']
    · simp only [h w' w hw' hw]

lemma cmi_zero_of_det {Ω C C' C'' : Type} [Fintype Ω] [Fintype C] [Fintype C'] [Fintype C'']
    (J : ProbDist Ω) (f : Ω → C) (g : Ω → C') (h : Ω → C'')
    (hd : ∀ s t, J.pmf s ≠ 0 → J.pmf t ≠ 0 → h s = h t → f s = f t) : cmi J f g h = 0 := by
  rw [cmi_eq, Hf_congr' J (fun t => (f t, h t)) h, Hf_congr' J (fun t => (f t, g t, h t))
    (fun t => (g t, h t))]
  · ring
  · intro s t hs ht
    simp only [Prod.mk.injEq]
    exact ⟨fun k => k.2, fun k => ⟨hd s t hs ht k.2, k⟩⟩
  · intro s t hs ht
    simp only [Prod.mk.injEq]
    exact ⟨fun k => k.2, fun k => ⟨hd s t hs ht k, k⟩⟩

open Classical in
/-- Attach the time-sharing variable to both auxiliaries. -/
def tagLaw (m : U → V₁ → V₂ → X → ℝ) (hm : ∀ u a b, 0 ≤ m u a b) (h : ∑ u, tmass (m u) = 1) :
    ProbDist (U × (U × V₁) × (U × V₂) × X) where
  pmf := fun t => if t.2.1.1 = t.1 ∧ t.2.2.1.1 = t.1 then m t.1 t.2.1.2 t.2.2.1.2 t.2.2.2 else 0
  nonneg := fun t => by split_ifs; exacts [hm _ _ _ _, le_rfl]
  sum_one := by
    rw [← h]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb]) (by simp)]
    unfold tmass mass
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb]) (by simp)]
    simp

lemma tagLaw_D (m : U → V₁ → V₂ → X → ℝ) (hm : ∀ u a b, 0 ≤ m u a b)
    (h : ∑ u, tmass (m u) = 1) {G : (X → ℝ) → ℝ} (h0 : G 0 = 0) (u : U) :
    D0 G (tab (tagLaw m hm h) u) = D0 G (m u) ∧ D1 G (tab (tagLaw m hm h) u) = D1 G (m u) ∧
    D2 G (tab (tagLaw m hm h) u) = D2 G (m u) ∧ D3 G (tab (tagLaw m hm h) u) = D3 G (m u) := by
  classical
  have e : ∀ a b, tab (tagLaw m hm h) u a b = if a.1 = u ∧ b.1 = u then m u a.2 b.2 else 0 := by
    intro a b; funext x; simp only [tab, tagLaw]; split_ifs <;> rfl
  have e1 : ∀ a : U × V₁, ∑ b, tab (tagLaw m hm h) u a b = if a.1 = u then ∑ b, m u a.2 b else 0 := by
    intro a
    simp only [e, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb]) (by simp)]
    by_cases ha : a.1 = u <;> simp [ha]
  have e2 : ∀ b : U × V₂, ∑ a, tab (tagLaw m hm h) u a b = if b.1 = u then ∑ a, m u a b.2 else 0 := by
    intro b
    simp only [e, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb]) (by simp)]
    by_cases ha : b.1 = u <;> simp [ha]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold D0
    simp only [e1, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb]) (by simp)]; simp
  · unfold D1
    simp only [e1, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb, h0]) (by simp)]; simp
  · unfold D2
    simp only [e2, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb, h0]) (by simp)]; simp
  · unfold D3
    simp only [e, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb, h0]) (by simp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb, h0]) (by simp)]; simp

lemma tagLaw_support (m : U → V₁ → V₂ → X → ℝ) (hm : ∀ u a b, 0 ≤ m u a b)
    (h : ∑ u, tmass (m u) = 1) {t} (ht : (tagLaw m hm h).pmf t ≠ 0) :
    t.2.1.1 = t.1 ∧ t.2.2.1.1 = t.1 := by
  by_contra hc
  exact ht (by simp [tagLaw, hc])

lemma tagLaw_markov (m : U → V₁ → V₂ → X → ℝ) (hm : ∀ u a b, 0 ≤ m u a b)
    (h : ∑ u, tmass (m u) = 1) :
    MarkovU12 (tagLaw m hm h) ∧ MarkovU1 (tagLaw m hm h) ∧ MarkovU2 (tagLaw m hm h) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine cmi_zero_of_det _ _ _ _ fun s t hs ht k => ?_
  · rw [← (tagLaw_support m hm h hs).1, ← (tagLaw_support m hm h ht).1, (Prod.mk.inj k).1]
  · rw [← (tagLaw_support m hm h hs).1, ← (tagLaw_support m hm h ht).1, k]
  · rw [← (tagLaw_support m hm h hs).2, ← (tagLaw_support m hm h ht).2, k]

/-! ### Region equalities -/

/-- The inner bound of Liu et al. is the table region. -/
theorem lmsyInner_eq (W : BroadcastChannel X Y₁ Y₂) :
    lmsyInner W = InnerH (marg1 W) (marg2 W) := by
  ext R
  constructor
  · rintro ⟨h1, h2, U, V₁, V₂, _, _, _, P, _, h3, h4⟩
    obtain ⟨v1, v2, _⟩ := law_values P W
    exact ⟨h1, h2, U, V₁, V₂, inferInstance, inferInstance, inferInstance, tab P, tab_nonneg P,
      tab_mass P, v1 ▸ h3, v2 ▸ h4⟩
  · rintro ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4⟩
    obtain ⟨v1, v2, _⟩ := law_values (tagLaw m hm h) W
    refine ⟨h1, h2, U, U × V₁, U × V₂, inferInstance, inferInstance, inferInstance,
      tagLaw m hm h, (tagLaw_markov m hm h).1, ?_, ?_⟩
    · rw [v1]; refine h3.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
      obtain ⟨g0, g1, g2, g3⟩ := tagLaw_D m hm h (gam_zero (marg1 W) (marg2 W)) u
      obtain ⟨p0, p1, p2, p3⟩ := tagLaw_D m hm h (G := fun v => ent (out (marg1 W) v))
        (ent_out_zero _) u
      simp only [rate1, relax1, pen, g2, g3, p0, p1, p2, p3]
    · rw [v2]; refine h4.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
      obtain ⟨g0, g1, g2, g3⟩ := tagLaw_D m hm h (gam_zero (marg1 W) (marg2 W)) u
      obtain ⟨p0, p1, p2, p3⟩ := tagLaw_D m hm h (G := fun v => ent (out (marg1 W) v))
        (ent_out_zero _) u
      simp only [rate2, relax2, pen, g0, g2, p0, p1, p2, p3]

/-- Any law gives a point of the table region. -/
lemma outerH_of_law {P : ProbDist (U × V₁ × V₂ × X)} {W : BroadcastChannel X Y₁ Y₂} {R : ℝ × ℝ}
    (h1 : 0 ≤ R.1) (h2 : 0 ≤ R.2)
    (h3 : R.1 ≤ min (iV1Y1 P W - iV1Y2 P W) (iV1Y1c P W - iV1Y2c P W))
    (h4 : R.2 ≤ min (iV2Y2 P W - iV2Y1 P W) (iV2Y2c P W - iV2Y1c P W)) :
    R ∈ OuterH (marg1 W) (marg2 W) := by
  obtain ⟨_, _, v1, v2, v3, v4⟩ := law_values P W
  obtain ⟨k1, k2⟩ := le_min_iff.mp h3
  obtain ⟨k3, k4⟩ := le_min_iff.mp h4
  exact ⟨h1, h2, U, V₁, V₂, inferInstance, inferInstance, inferInstance, tab P, tab_nonneg P,
    tab_mass P, v1 ▸ k1, v2 ▸ k2, v3 ▸ k3, v4 ▸ k4⟩

/-- A table family with the same four sums as a law puts its points into the constraints. -/
lemma constraints_of_D {A : DMC X Y₁} {B : DMC X Y₂} {W : BroadcastChannel X Y₁ Y₂}
    (hA : A = marg1 W) (hB : B = marg2 W) {U' : Type} [Fintype U'] {V₁' V₂' : Type} [Fintype V₁']
    [Fintype V₂'] {m : U → V₁ → V₂ → X → ℝ} {P : ProbDist (U' × V₁' × V₂' × X)}
    (g0 : ∑ u, D0 (gam A B) (tab P u) = ∑ u, D0 (gam A B) (m u))
    (g1 : ∑ u, D1 (gam A B) (tab P u) = ∑ u, D1 (gam A B) (m u))
    (g2 : ∑ u, D2 (gam A B) (tab P u) = ∑ u, D2 (gam A B) (m u))
    (g3 : ∑ u, D3 (gam A B) (tab P u) = ∑ u, D3 (gam A B) (m u)) {R : ℝ × ℝ}
    (h1 : R.1 ≤ ∑ u, (D0 (gam A B) (m u) - D1 (gam A B) (m u))) (h2 : R.1 ≤ ∑ u, relax1 A B (m u))
    (h3 : R.2 ≤ ∑ u, relax2 A B (m u))
    (h4 : R.2 ≤ ∑ u, (D3 (gam A B) (m u) - D1 (gam A B) (m u))) :
    R.1 ≤ min (iV1Y1 P W - iV1Y2 P W) (iV1Y1c P W - iV1Y2c P W) ∧
    R.2 ≤ min (iV2Y2 P W - iV2Y1 P W) (iV2Y2c P W - iV2Y1c P W) := by
  subst hA hB
  obtain ⟨_, _, v1, v2, v3, v4⟩ := law_values P W
  rw [v1, v2, v3, v4]
  simp only [relax1, relax2, Finset.sum_sub_distrib] at h1 h2 h3 h4 ⊢
  rw [g0, g1, g2, g3]
  exact ⟨le_min h1 h2, le_min h3 h4⟩

lemma tag_constraints {W : BroadcastChannel X Y₁ Y₂} {m : U → V₁ → V₂ → X → ℝ}
    (hm : ∀ u a b, 0 ≤ m u a b) (h : ∑ u, tmass (m u) = 1) {R : ℝ × ℝ}
    (h1 : R.1 ≤ ∑ u, (D0 (gam (marg1 W) (marg2 W)) (m u) - D1 (gam (marg1 W) (marg2 W)) (m u)))
    (h2 : R.1 ≤ ∑ u, relax1 (marg1 W) (marg2 W) (m u))
    (h3 : R.2 ≤ ∑ u, relax2 (marg1 W) (marg2 W) (m u))
    (h4 : R.2 ≤ ∑ u, (D3 (gam (marg1 W) (marg2 W)) (m u) - D1 (gam (marg1 W) (marg2 W)) (m u))) :
    R.1 ≤ min (iV1Y1 (tagLaw m hm h) W - iV1Y2 (tagLaw m hm h) W)
      (iV1Y1c (tagLaw m hm h) W - iV1Y2c (tagLaw m hm h) W) ∧
    R.2 ≤ min (iV2Y2 (tagLaw m hm h) W - iV2Y1 (tagLaw m hm h) W)
      (iV2Y2c (tagLaw m hm h) W - iV2Y1c (tagLaw m hm h) W) := by
  have g := fun u => tagLaw_D m hm h (gam_zero (marg1 W) (marg2 W)) u
  exact constraints_of_D rfl rfl (Finset.sum_congr rfl fun u _ => (g u).1)
    (Finset.sum_congr rfl fun u _ => (g u).2.1) (Finset.sum_congr rfl fun u _ => (g u).2.2.1)
    (Finset.sum_congr rfl fun u _ => (g u).2.2.2) h1 h2 h3 h4

theorem lmsyOuter_eq (W : BroadcastChannel X Y₁ Y₂) :
    lmsyOuter W = OuterH (marg1 W) (marg2 W) := by
  ext R
  constructor
  · rintro ⟨h1, h2, U, V₁, V₂, _, _, _, P, _, _, _, h3, h4⟩
    exact outerH_of_law h1 h2 h3 h4
  · rintro ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4, h5, h6⟩
    obtain ⟨k1, k2, k3⟩ := tagLaw_markov m hm h
    exact ⟨h1, h2, U, U × V₁, U × V₂, inferInstance, inferInstance, inferInstance,
      tagLaw m hm h, k1, k2, k3, tag_constraints hm h h3 h4 h5 h6⟩

theorem eqOuter_Q2_eq (W : BroadcastChannel X Y₁ Y₂) :
    eqOuter Q2 W = OuterH (marg1 W) (marg2 W) := by
  ext R
  constructor
  · rintro ⟨h1, h2, U, V₁, V₂, _, _, _, P, _, h3⟩
    obtain ⟨h4, h5⟩ := (eqConstraints_iff P W R).mp h3
    exact outerH_of_law h1 h2 h4 h5
  · rintro ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4, h5, h6⟩
    exact ⟨h1, h2, U, U × V₁, U × V₂, inferInstance, inferInstance, inferInstance,
      tagLaw m hm h, (tagLaw_markov m hm h).1,
      (eqConstraints_iff _ W R).mpr (tag_constraints hm h h3 h4 h5 h6)⟩

theorem eqOuter_Q1_eq (W : BroadcastChannel X Y₁ Y₂) :
    eqOuter Q1 W = OuterH (marg1 W) (marg2 W) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro R ⟨h1, h2, U, V₁, V₂, _, _, _, P, _, h3⟩
    obtain ⟨h4, h5⟩ := (eqConstraints_iff P W R).mp h3
    exact outerH_of_law h1 h2 h4 h5
  · rw [← eqOuter_Q2_eq]
    rintro R ⟨h1, h2, U, V₁, V₂, _, _, _, P, _, h3⟩
    exact ⟨h1, h2, U, V₁, V₂, inferInstance, inferInstance, inferInstance, P, trivial, h3⟩

/-! ### Independent auxiliaries -/

lemma D_shift {G : (X → ℝ) → ℝ} (m : V₁ → V₂ → X → ℝ) (e : V₁ ≃ V₁) (f : V₂ ≃ V₂) :
    D0 G (fun a b => m (e a) (f b)) = D0 G m ∧ D1 G (fun a b => m (e a) (f b)) = D1 G m ∧
    D2 G (fun a b => m (e a) (f b)) = D2 G m ∧ D3 G (fun a b => m (e a) (f b)) = D3 G m := by
  unfold D0 D1 D2 D3
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1
    rw [← e.sum_comp (fun a => ∑ b, m a b)]
    exact Finset.sum_congr rfl fun a _ => f.sum_comp (fun b => m (e a) b)
  · rw [← e.sum_comp (fun a => G (∑ b, m a b))]
    exact Finset.sum_congr rfl fun a _ => congrArg G (f.sum_comp (fun b => m (e a) b))
  · rw [← f.sum_comp (fun b => G (∑ a, m a b))]
    exact Finset.sum_congr rfl fun b _ => congrArg G (e.sum_comp (fun a => m a (f b)))
  · rw [← e.sum_comp (fun a => ∑ b, G (m a b))]
    exact Finset.sum_congr rfl fun a _ => f.sum_comp (fun b => G (m (e a) b))

/-- One-time pad on the auxiliaries, for auxiliary alphabets with a group structure. -/
lemma pad_mem [Nonempty V₁] [Nonempty V₂] [AddCommGroup V₁] [AddCommGroup V₂]
    {W : BroadcastChannel X Y₁ Y₂} {m : U → V₁ → V₂ → X → ℝ}
    (hm : ∀ u a b, 0 ≤ m u a b) (h : ∑ u, tmass (m u) = 1) {R : ℝ × ℝ} (h1 : 0 ≤ R.1)
    (h2 : 0 ≤ R.2)
    (h3 : R.1 ≤ ∑ u, (D0 (gam (marg1 W) (marg2 W)) (m u) - D1 (gam (marg1 W) (marg2 W)) (m u)))
    (h4 : R.1 ≤ ∑ u, relax1 (marg1 W) (marg2 W) (m u))
    (h5 : R.2 ≤ ∑ u, relax2 (marg1 W) (marg2 W) (m u))
    (h6 : R.2 ≤ ∑ u, (D3 (gam (marg1 W) (marg2 W)) (m u) - D1 (gam (marg1 W) (marg2 W)) (m u))) :
    R ∈ eqOuter Q3 W := by
  classical
  set c : ℝ := ((Fintype.card V₁ : ℝ) * Fintype.card V₂)⁻¹ with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : (Fintype.card V₁ : ℝ) * (Fintype.card V₂ * c) = 1 := by
    have a : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have b : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hc]; field_simp
  let T : U × V₁ × V₂ → V₁ → V₂ → X → ℝ := fun u a b =>
    c • m u.1 (Equiv.subRight u.2.1 a) (Equiv.subRight u.2.2 b)
  have key : ∀ F : (V₁ → V₂ → X → ℝ) → ℝ, (∀ u k l, F (T (u, k, l)) = c * F (m u)) →
      ∑ p, F (T p) = ∑ u, F (m u) := by
    intro F hF
    simp only [Fintype.sum_prod_type, hF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Nat.cast_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    linear_combination (F (m u)) * c1
  have tT : ∑ p, tmass (T p) = 1 := by
    rw [← h]; refine key tmass fun u k l => ?_
    change tmass (fun a b => c • m u (Equiv.subRight k a) (Equiv.subRight l b)) = _
    rw [tmass_smul (m := fun a b => m u (Equiv.subRight k a) (Equiv.subRight l b))]
    congr 1; exact (D_shift (G := mass) (m u) (Equiv.subRight k) (Equiv.subRight l)).2.2.2
  let P : ProbDist ((U × V₁ × V₂) × V₁ × V₂ × X) :=
    { pmf := fun t => T t.1 t.2.1 t.2.2.1 t.2.2.2
      nonneg := fun t => mul_nonneg c0 (hm _ _ _ _)
      sum_one := by rw [← tT]; simp only [Fintype.sum_prod_type]; rfl }
  have hD : ∀ u k l, D0 (gam (marg1 W) (marg2 W)) (T (u, k, l)) =
      c * D0 (gam (marg1 W) (marg2 W)) (m u) ∧ D1 (gam (marg1 W) (marg2 W)) (T (u, k, l)) =
      c * D1 (gam (marg1 W) (marg2 W)) (m u) ∧ D2 (gam (marg1 W) (marg2 W)) (T (u, k, l)) =
      c * D2 (gam (marg1 W) (marg2 W)) (m u) ∧ D3 (gam (marg1 W) (marg2 W)) (T (u, k, l)) =
      c * D3 (gam (marg1 W) (marg2 W)) (m u) := by
    intro u k l
    obtain ⟨s0, s1, s2, s3⟩ := D_shift (G := gam (marg1 W) (marg2 W)) (m u) (Equiv.subRight k)
      (Equiv.subRight l)
    obtain ⟨t0, t1, t2, t3⟩ := D_smul (gam_hom (marg1 W) (marg2 W)) c0
      (m := fun a b => m u (Equiv.subRight k a) (Equiv.subRight l b)) fun a b => hm u _ _
    rw [← s0, ← s1, ← s2, ← s3]
    exact ⟨t0, t1, t2, t3⟩
  have hT : ∀ p, tab P p = T p := fun p => rfl
  have g0 := key (D0 (gam (marg1 W) (marg2 W))) fun u k l => (hD u k l).1
  have g1 := key (D1 (gam (marg1 W) (marg2 W))) fun u k l => (hD u k l).2.1
  have g2 := key (D2 (gam (marg1 W) (marg2 W))) fun u k l => (hD u k l).2.2.1
  have g3 := key (D3 (gam (marg1 W) (marg2 W))) fun u k l => (hD u k l).2.2.2
  simp only [← hT] at g0 g1 g2 g3
  have hcon := constraints_of_D (P := P) (m := m) rfl rfl g0 g1 g2 g3 h3 h4 h5 h6
  refine ⟨h1, h2, U × V₁ × V₂, V₁, V₂, inferInstance, inferInstance, inferInstance, P, ?_,
    (eqConstraints_iff _ W R).mpr hcon⟩
  have hv : ∀ a b, (P.map (fun t => (t.2.1, t.2.2.1))).pmf (a, b) = c := by
    intro a b
    have : (P.map (fun t => (t.2.1, t.2.2.1))).pmf (a, b) = ∑ p, mass (T p a b) := by
      simp only [ProbDist.map]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a (by intro b _ hb; simp [hb]) (by simp),
        Finset.sum_eq_single b (by intro b _ hb; simp [hb]) (by simp)]
      simp [mass, P]
    rw [this]
    simp only [Fintype.sum_prod_type, T, mass_smul, ← Finset.mul_sum]
    have e : ∀ u, ∑ k, ∑ l, mass (m u (Equiv.subRight k a) (Equiv.subRight l b)) = tmass (m u) := by
      intro u
      unfold tmass
      rw [← (Equiv.subLeft a).sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← (Equiv.subLeft b).sum_comp]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp
    simp only [e, h, mul_one]
  change IndepV P
  unfold IndepV minf
  rw [mutualInfo_eq_zero_iff_indep]
  refine ProbDist_ext fun ⟨a, b⟩ => ?_
  simp only [ProbDist.prod, ProbDist.fst, ProbDist.snd, hv, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  linear_combination (-c) * c1

/-- **One-time pad on the auxiliaries.** Requiring `V₁` and `V₂` to be independent does not shrink
the outer region, because a time-sharing variable may hide two uniform keys. -/
theorem eqOuter_Q3_eq (W : BroadcastChannel X Y₁ Y₂) :
    eqOuter Q3 W = OuterH (marg1 W) (marg2 W) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rintro R ⟨h1, h2, U, V₁, V₂, _, _, _, P, _, h3⟩
    obtain ⟨h4, h5⟩ := (eqConstraints_iff P W R).mp h3
    exact outerH_of_law h1 h2 h4 h5
  rintro R ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4, h5, h6⟩
  have n1 : Nonempty V₁ := by
    by_contra hc; rw [not_nonempty_iff] at hc; simp [tmass] at h
  have n2 : Nonempty V₂ := by
    by_contra hc; rw [not_nonempty_iff] at hc; simp [tmass] at h
  haveI : NeZero (Fintype.card V₁) := ⟨Fintype.card_ne_zero⟩
  haveI : NeZero (Fintype.card V₂) := ⟨Fintype.card_ne_zero⟩
  letI : AddCommGroup V₁ := (Fintype.equivFin V₁).addCommGroup
  letI : AddCommGroup V₂ := (Fintype.equivFin V₂).addCommGroup
  exact pad_mem hm h h1 h2 h3 h4 h5 h6

/-- **All published single-letter outer bounds are one region.** -/
theorem outer_bounds_coincide (W : BroadcastChannel X Y₁ Y₂) :
    eqOuter Q1 W = lmsyOuter W ∧ eqOuter Q2 W = lmsyOuter W ∧ eqOuter Q3 W = lmsyOuter W := by
  rw [lmsyOuter_eq]
  exact ⟨eqOuter_Q1_eq W, eqOuter_Q2_eq W, eqOuter_Q3_eq W⟩

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
