import InfoTheory.Bridge.CoverThomas

/-! Single-letter scores on arbitrary finite auxiliary alphabets. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
open InfoTheory.Bridge

variable {X Y Y₁ Y₂ Z : Type} [Fintype X] [Fintype Y] [Fintype Y₁] [Fintype Y₂] [Fintype Z]

structure Aux (X : Type) [Fintype X] where
  Q : Type
  U : Type
  A : Type
  B : Type
  [fq : Fintype Q]
  [fu : Fintype U]
  [fa : Fintype A]
  [fb : Fintype B]
  law : ProbDist (Q × U × A × B × X)

attribute [instance] Aux.fq Aux.fu Aux.fa Aux.fb

def Aux.joint (p : Aux X) (W : DMC X Y) :
    ProbDist ((p.Q × p.U × p.A × p.B × X) × Y) :=
  DMC.joint ⟨fun t => W.trans t.2.2.2.2, fun _ => W.nonneg _, fun _ => W.sum_one _⟩ p.law

def info₁ (W : DMC X Y) (p : Aux X) :=
  condMutualInfo ((p.joint W).map fun t => ((t.1.2.1,t.1.2.2.1),t.2,t.1.1))

def info₂ (W : DMC X Y) (p : Aux X) :=
  condMutualInfo ((p.joint W).map fun t => ((t.1.2.1,t.1.2.2.2.1),t.2,t.1.1))

def privateLaw (E : DMC X Z) (p : Aux X) :=
  (p.joint E).map fun t => (t.1.2.2.1,t.1.2.2.2.1,t.1.1,t.1.2.1,t.2)

def penalty (E : DMC X Z) (p : Aux X) := condMutualInfo (privateLaw E p)

variable (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) (E : DMC X Z)

def CEGScore (p : Aux X) :=
  min (info₁ W₁ p - info₁ E p) (info₂ W₂ p - info₂ E p)

def YAGScore (p : Aux X) :=
  min (CEGScore W₁ W₂ E p)
    ((info₁ W₁ p - info₁ E p + (info₂ W₂ p - info₂ E p) - penalty E p) / 2)

def YAG := sSup (Set.range (YAGScore W₁ W₂ E))

def CEG := sSup {r : ℝ | ∃ p : Aux X, penalty E p = 0 ∧ CEGScore W₁ W₂ E p = r}

private theorem snd_map {α β : Type} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.snd = P.map Prod.snd := by
  classical
  have ext : ∀ R S : ProbDist β, (∀ b, R.pmf b = S.pmf b) → R = S := by
    rintro ⟨r,_,_⟩ ⟨s,_,_⟩ h
    cases (show r = s from funext h)
    rfl
  refine ext _ _ fun b => ?_
  unfold ProbDist.snd ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type_right]
  trans (∑ b' : β, if b' = b then ∑ a : α, P.pmf (a, b) else 0)
  · simp
  · refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases h : b' = b
    · subst h; simp
    · simp [h]

theorem info_bound {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty β]
    (P : ProbDist (α × β × γ)) :
    condMutualInfo P ≤ log2 (Fintype.card β) := by
  have h := shannonEntropy_map_le (fun t : α × β × γ => (t.1,t.2.2)) P
  have g := condEntropy_le_log2_card (P.map fun t => (t.2.1,t.2.2))
  unfold condEntropy at g
  rw [snd_map, map_comp_eq] at g
  unfold condMutualInfo
  dsimp only [Function.comp_apply, Function.comp_def] at *
  linarith

theorem score_le_YAG [Nonempty Y₁] (p : Aux X) : YAGScore W₁ W₂ E p ≤ YAG W₁ W₂ E := by
  refine le_csSup ⟨log2 (Fintype.card Y₁), ?_⟩ (Set.mem_range_self p)
  rintro _ ⟨q,rfl⟩
  exact (min_le_left _ _).trans ((min_le_left _ _).trans
    ((sub_le_self _ (condMutualInfo_nonneg _)).trans (info_bound _)))

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
