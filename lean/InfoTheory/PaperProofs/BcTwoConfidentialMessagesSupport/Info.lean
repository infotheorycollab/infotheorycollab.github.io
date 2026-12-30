import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Region
import InfoTheory.Bridge.CoverThomas

/-! From information quantities of an explicit joint law to table sums. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge

variable {Ω C C' C'' : Type} [Fintype Ω] [Fintype C] [Fintype C'] [Fintype C'']
variable {X Y Y₁ Y₂ U V₁ V₂ : Type} [Fintype X] [Fintype Y] [Fintype Y₁] [Fintype Y₂] [Fintype U]
  [Fintype V₁] [Fintype V₂]

lemma negPLogP_eq_mul {q : ℝ} (hq : 0 ≤ q) : negPLogP q = q * (-log2 q) := by
  unfold negPLogP; split_ifs with h
  · have : q = 0 := le_antisymm h hq
    simp [this]
  · ring

/-- Entropy of a function of the sample point. -/
def Hf (J : ProbDist Ω) (f : Ω → C) : ℝ := shannonEntropy (J.map f)

open Classical in
lemma Hf_eq (J : ProbDist Ω) (f : Ω → C) :
    Hf J f = ∑ w, J.pmf w * (-log2 (∑ w', if f w' = f w then J.pmf w' else 0)) := by
  have h : ∀ c, negPLogP ((J.map f).pmf c) =
      ∑ w, if f w = c then J.pmf w * (-log2 ((J.map f).pmf c)) else 0 := by
    intro c
    rw [negPLogP_eq_mul ((J.map f).nonneg c)]
    conv_lhs => rw [show (J.map f).pmf c = ∑ w, if f w = c then J.pmf w else 0 from by
      unfold ProbDist.map; simp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    have : (∑ w, if f w = c then J.pmf w else 0) = (J.map f).pmf c := by
      unfold ProbDist.map; simp
    rw [this]; split_ifs <;> simp
  unfold Hf shannonEntropy
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  unfold ProbDist.map; simp

/-- Entropy depends only on the partition induced by the map. -/
lemma Hf_congr (J : ProbDist Ω) (f : Ω → C) (g : Ω → C') (h : ∀ s t, f s = f t ↔ g s = g t) :
    Hf J f = Hf J g := by
  classical
  rw [Hf_eq, Hf_eq]; simp only [h]

lemma Hf_map (J : ProbDist Ω) (d : Ω → C) (f : C → C') : Hf (J.map d) f = Hf J (f ∘ d) := by
  unfold Hf; rw [map_comp_eq]

lemma ProbDist_ext {α : Type} [Fintype α] {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

/-- `I(f;g|h)` for functions of a sample point. -/
def cmi (J : ProbDist Ω) (f : Ω → C) (g : Ω → C') (h : Ω → C'') : ℝ :=
  condMutualInfo (J.map fun t => (f t, g t, h t))

/-- `I(f;g)` for functions of a sample point. -/
def minf (J : ProbDist Ω) (f : Ω → C) (g : Ω → C') : ℝ := mutualInfo (J.map fun t => (f t, g t))

lemma cmi_eq (J : ProbDist Ω) (f : Ω → C) (g : Ω → C') (h : Ω → C'') :
    cmi J f g h = Hf J (fun t => (f t, h t)) + Hf J (fun t => (g t, h t))
      - Hf J (fun t => (f t, g t, h t)) - Hf J h := by
  unfold cmi condMutualInfo
  simp only [map_comp_eq]; rfl

lemma fst_eq_map {α β : Type} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.fst = P.map Prod.fst := by
  classical
  refine ProbDist_ext fun a => ?_
  simp only [ProbDist.fst, ProbDist.map, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a] <;> simp +contextual

lemma snd_eq_map {α β : Type} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.snd = P.map Prod.snd := by
  classical
  refine ProbDist_ext fun a => ?_
  simp [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type]

lemma minf_eq (J : ProbDist Ω) (f : Ω → C) (g : Ω → C') :
    minf J f g = Hf J f + Hf J g - Hf J (fun t => (f t, g t)) := by
  unfold minf mutualInfo
  rw [fst_eq_map, snd_eq_map, map_comp_eq, map_comp_eq]; rfl

lemma cmi_map (J : ProbDist Ω) {E : Type} [Fintype E] (d : Ω → E) (f : E → C) (g : E → C')
    (h : E → C'') : cmi (J.map d) f g h = cmi J (f ∘ d) (g ∘ d) (h ∘ d) := by
  unfold cmi; rw [map_comp_eq]; rfl

lemma minf_map (J : ProbDist Ω) {E : Type} [Fintype E] (d : Ω → E) (f : E → C) (g : E → C') :
    minf (J.map d) f g = minf J (f ∘ d) (g ∘ d) := by
  unfold minf; rw [map_comp_eq]; rfl

/-! ### Laws -/

/-- Joint law of the auxiliaries, the input and one output. -/
def law1 (P : ProbDist (U × V₁ × V₂ × X)) (A : DMC X Y) : ProbDist (U × V₁ × V₂ × X × Y) where
  pmf := fun t => P.pmf (t.1, t.2.1, t.2.2.1, t.2.2.2.1) * A.trans t.2.2.2.1 t.2.2.2.2
  nonneg := fun t => mul_nonneg (P.nonneg _) (A.nonneg _ _)
  sum_one := by
    have := P.sum_one
    simp only [Fintype.sum_prod_type] at this ⊢
    simpa only [← Finset.mul_sum, A.sum_one, mul_one] using this

/-- The table of a law. -/
def tab (P : ProbDist (U × V₁ × V₂ × X)) : U → V₁ → V₂ → X → ℝ := fun u a b x => P.pmf (u, a, b, x)

lemma tab_nonneg (P : ProbDist (U × V₁ × V₂ × X)) (u : U) (a : V₁) (b : V₂) : 0 ≤ tab P u a b :=
  fun _ => P.nonneg _

lemma tab_mass (P : ProbDist (U × V₁ × V₂ × X)) : ∑ u, tmass (tab P u) = 1 := by
  have := P.sum_one
  simp only [Fintype.sum_prod_type] at this
  exact this

/-- Entropy of an injectively indexed statistic, computed from its table. -/
lemma Hf_table (J : ProbDist Ω) (f : Ω → C) (t : C → ℝ) (h : ∀ c, (J.map f).pmf c = t c) :
    Hf J f = ∑ c, negPLogP (t c) := by
  unfold Hf shannonEntropy; simp only [h]

variable (P : ProbDist (U × V₁ × V₂ × X)) (A : DMC X Y)

open Classical in
/-- Mass of the input vector on the event that an auxiliary statistic equals `c`. -/
def cell (φ : U × V₁ × V₂ → C) (c : C) : X → ℝ :=
  ∑ u, ∑ a, ∑ b, if φ (u, a, b) = c then tab P u a b else 0

lemma law1_Hf (φ : U × V₁ × V₂ → C) :
    Hf (law1 P A) (fun t => (φ (t.1, t.2.1, t.2.2.1), t.2.2.2.2)) =
      ∑ c, ent (out A (cell P φ c)) := by
  classical
  rw [Hf_table _ _ (fun c => out A (cell P φ c.1) c.2), Fintype.sum_prod_type]; · rfl
  rintro ⟨c, y⟩
  have e : ∀ u a b x, (∑ y', if (φ (u, a, b), y') = (c, y) then
      P.pmf (u, a, b, x) * A.trans x y' else 0) =
      (if φ (u, a, b) = c then P.pmf (u, a, b, x) else 0) * A.trans x y := by
    intro u a b x
    by_cases h : φ (u, a, b) = c <;> simp [h]
  have l : ((law1 P A).map fun t => (φ (t.1, t.2.1, t.2.2.1), t.2.2.2.2)).pmf (c, y) =
      ∑ u, ∑ a, ∑ b, ∑ x, (if φ (u, a, b) = c then P.pmf (u, a, b, x) else 0) * A.trans x y := by
    simp only [ProbDist.map, law1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← e]
  rw [l]
  have r : cell P φ c = ∑ u, ∑ a, ∑ b, fun x => if φ (u, a, b) = c then P.pmf (u, a, b, x) else 0 := by
    unfold cell
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    funext x; split_ifs <;> rfl
  rw [r, out_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [out_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [out_sum, Finset.sum_apply]
  rfl

lemma law1_H0 : Hf (law1 P A) (fun t => (t.1, t.2.2.2.2)) =
    ∑ u, D0 (fun v => ent (out A v)) (tab P u) := by
  classical
  rw [law1_Hf P A (fun w => w.1)]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold D0 cell
  dsimp only
  rw [Finset.sum_eq_single u] <;> simp +contextual

lemma law1_H1 : Hf (law1 P A) (fun t => ((t.1, t.2.1), t.2.2.2.2)) =
    ∑ u, D1 (fun v => ent (out A v)) (tab P u) := by
  classical
  rw [law1_Hf P A (fun w => (w.1, w.2.1)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
  unfold cell
  simp [Finset.sum_ite_irrel, ite_and]

lemma law1_H2 : Hf (law1 P A) (fun t => ((t.1, t.2.2.1), t.2.2.2.2)) =
    ∑ u, D2 (fun v => ent (out A v)) (tab P u) := by
  classical
  rw [law1_Hf P A (fun w => (w.1, w.2.2)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
  unfold cell
  simp [Finset.sum_ite_irrel, ite_and]

lemma law1_H3 : Hf (law1 P A) (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2)) =
    ∑ u, D3 (fun v => ent (out A v)) (tab P u) := by
  classical
  rw [law1_Hf P A (fun w => w), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold cell
  simp [Finset.sum_ite_irrel, ite_and]

/-! ### Conditional mutual informations of a law -/

/-- Entropy of a statistic of the auxiliaries and the input. -/
lemma law1_marg (f : U × V₁ × V₂ × X → C) :
    Hf (law1 P A) (fun t => f (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) = Hf P f := by
  classical
  have : (law1 P A).map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) = P := by
    refine ProbDist_ext fun ⟨u, a, b, x⟩ => ?_
    simp only [ProbDist.map, law1, Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
    simp [Finset.sum_ite_irrel, ← Finset.mul_sum, A.sum_one]
  conv_rhs => rw [← this]
  rw [Hf_map]; rfl

lemma cmi1 : cmi (law1 P A) (fun t => t.2.1) (fun t => t.2.2.2.2) (fun t => t.1) =
    Hf P (fun t => (t.1, t.2.1)) - Hf P (fun t => t.1)
      + ∑ u, D0 (fun v => ent (out A v)) (tab P u) - ∑ u, D1 (fun v => ent (out A v)) (tab P u) := by
  rw [cmi_eq, ← law1_H0, ← law1_H1, ← law1_marg P A, ← law1_marg P A,
    Hf_congr _ _ (fun t : U × V₁ × V₂ × X × Y => (t.1, t.2.1)) (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.2.2.2, t.1)) (fun t => (t.1, t.2.2.2.2))
      (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.1, t.2.2.2.2, t.1))
      (fun t => ((t.1, t.2.1), t.2.2.2.2)) (by intro s t; simp; tauto)]
  ring

lemma cmi2 : cmi (law1 P A) (fun t => t.2.2.1) (fun t => t.2.2.2.2) (fun t => t.1) =
    Hf P (fun t => (t.1, t.2.2.1)) - Hf P (fun t => t.1)
      + ∑ u, D0 (fun v => ent (out A v)) (tab P u) - ∑ u, D2 (fun v => ent (out A v)) (tab P u) := by
  rw [cmi_eq, ← law1_H0, ← law1_H2, ← law1_marg P A, ← law1_marg P A,
    Hf_congr _ _ (fun t : U × V₁ × V₂ × X × Y => (t.1, t.2.2.1)) (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.2.2.2, t.1)) (fun t => (t.1, t.2.2.2.2))
      (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.2.1, t.2.2.2.2, t.1))
      (fun t => ((t.1, t.2.2.1), t.2.2.2.2)) (by intro s t; simp; tauto)]
  ring

lemma cmi12 : cmi (law1 P A) (fun t => t.2.1) (fun t => t.2.2.2.2) (fun t => (t.2.2.1, t.1)) =
    Hf P (fun t => (t.1, t.2.1, t.2.2.1)) - Hf P (fun t => (t.1, t.2.2.1))
      + ∑ u, D2 (fun v => ent (out A v)) (tab P u) - ∑ u, D3 (fun v => ent (out A v)) (tab P u) := by
  rw [cmi_eq, ← law1_H2, ← law1_H3, ← law1_marg P A, ← law1_marg P A,
    Hf_congr _ _ (fun t : U × V₁ × V₂ × X × Y => (t.1, t.2.1, t.2.2.1)) (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.2.2.2, t.2.2.1, t.1))
      (fun t => ((t.1, t.2.2.1), t.2.2.2.2)) (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.1, t.2.2.2.2, t.2.2.1, t.1))
      (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2)) (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.2.1, t.1))
      (fun t => (t.1, t.2.2.1)) (by intro s t; simp; tauto)]
  ring

lemma cmi21 : cmi (law1 P A) (fun t => t.2.2.1) (fun t => t.2.2.2.2) (fun t => (t.2.1, t.1)) =
    Hf P (fun t => (t.1, t.2.1, t.2.2.1)) - Hf P (fun t => (t.1, t.2.1))
      + ∑ u, D1 (fun v => ent (out A v)) (tab P u) - ∑ u, D3 (fun v => ent (out A v)) (tab P u) := by
  rw [cmi_eq, ← law1_H1, ← law1_H3, ← law1_marg P A, ← law1_marg P A,
    Hf_congr _ _ (fun t : U × V₁ × V₂ × X × Y => (t.1, t.2.1, t.2.2.1)) (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.2.2.2, t.2.1, t.1))
      (fun t => ((t.1, t.2.1), t.2.2.2.2)) (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.2.1, t.2.2.2.2, t.2.1, t.1))
      (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2.2)) (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.1, t.1))
      (fun t => (t.1, t.2.1)) (by intro s t; simp; tauto)]
  ring

lemma cmiV : cmi (law1 P A) (fun t => t.2.1) (fun t => t.2.2.1) (fun t => t.1) =
    Hf P (fun t => (t.1, t.2.1)) + Hf P (fun t => (t.1, t.2.2.1))
      - Hf P (fun t => (t.1, t.2.1, t.2.2.1)) - Hf P (fun t => t.1) := by
  rw [cmi_eq, ← law1_marg P A, ← law1_marg P A, ← law1_marg P A, ← law1_marg P A,
    Hf_congr _ _ (fun t : U × V₁ × V₂ × X × Y => (t.1, t.2.1)) (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.2.1, t.1)) (fun t => (t.1, t.2.2.1))
      (by intro s t; simp; tauto),
    Hf_congr _ (fun t : U × V₁ × V₂ × X × Y => (t.2.1, t.2.2.1, t.1))
      (fun t => (t.1, t.2.1, t.2.2.1)) (by intro s t; simp; tauto)]

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
