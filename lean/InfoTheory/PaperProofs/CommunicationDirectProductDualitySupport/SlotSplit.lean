import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Mixture
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Defs

/-! Theorem 2, Part 1: slot-split convexity. Given two auxiliary sequences `V^{(1)}`, `V^{(2)}`
for the same `μ` and `θ ∈ [0, 1]`, the sequence `(Q, V^{(1)} masked by Q, V^{(2)} masked by ¬Q)`,
with `Q ~ Bern(θ)` independent of everything, has `a_t, b_t` equal to `θ a_t^{(1)}` on the first
block and `(1-θ) a_s^{(2)}` on the second, `a_0 = b_0 = 0`, and `h ≤ θ h_1 + (1-θ) h_2`. Hence
`L ≤ θ L_1 + (1-θ) L_2` and `U ≤ θ U_1 + (1-θ) U_2`.

The sample space is `Bool × Ω₁ × Ω₂` with law `Bern(θ) ⊗ P₁ ⊗ P₂`; branch `Q = true` uses `ω₁`,
branch `Q = false` uses `ω₂`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂]

section Branch

variable {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β']
  [Fintype γ'] (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂)

lemma cmi_branch_fst (A : Ω₁ × Ω₂ → α') (B : Ω₁ × Ω₂ → β') (C : Ω₁ × Ω₂ → γ')
    (A₁ : Ω₁ → α) (B₁ : Ω₁ → β) (C₁ : Ω₁ → γ) (eA : α → α') (eB : β → β') (eC : γ → γ')
    (iA : Function.Injective eA) (iB : Function.Injective eB) (iC : Function.Injective eC)
    (hA : ∀ ω, A ω = eA (A₁ ω.1)) (hB : ∀ ω, B ω = eB (B₁ ω.1)) (hC : ∀ ω, C ω = eC (C₁ ω.1)) :
    condMutualInfo ((P₁.prod P₂).map fun ω => (A ω, B ω, C ω)) =
      condMutualInfo (P₁.map fun ω => (A₁ ω, B₁ ω, C₁ ω)) := by
  have e : (fun ω => (A ω, B ω, C ω)) = fun ω => (eA (A₁ ω.1), eB (B₁ ω.1), eC (C₁ ω.1)) :=
    funext fun ω => by rw [hA, hB, hC]
  rw [e]
  exact (cmi_relabel (P₁.prod P₂) (fun ω => A₁ ω.1) (fun ω => B₁ ω.1) (fun ω => C₁ ω.1)
    eA eB eC iA iB iC).trans (cmi_prod_fst P₁ P₂ A₁ B₁ C₁)

lemma cmi_branch_snd (A : Ω₁ × Ω₂ → α') (B : Ω₁ × Ω₂ → β') (C : Ω₁ × Ω₂ → γ')
    (A₂ : Ω₂ → α) (B₂ : Ω₂ → β) (C₂ : Ω₂ → γ) (eA : α → α') (eB : β → β') (eC : γ → γ')
    (iA : Function.Injective eA) (iB : Function.Injective eB) (iC : Function.Injective eC)
    (hA : ∀ ω, A ω = eA (A₂ ω.2)) (hB : ∀ ω, B ω = eB (B₂ ω.2)) (hC : ∀ ω, C ω = eC (C₂ ω.2)) :
    condMutualInfo ((P₁.prod P₂).map fun ω => (A ω, B ω, C ω)) =
      condMutualInfo (P₂.map fun ω => (A₂ ω, B₂ ω, C₂ ω)) := by
  have e : (fun ω => (A ω, B ω, C ω)) = fun ω => (eA (A₂ ω.2), eB (B₂ ω.2), eC (C₂ ω.2)) :=
    funext fun ω => by rw [hA, hB, hC]
  rw [e]
  exact (cmi_relabel (P₁.prod P₂) (fun ω => A₂ ω.2) (fun ω => B₂ ω.2) (fun ω => C₂ ω.2)
    eA eB eC iA iB iC).trans (cmi_prod_snd P₁ P₂ A₂ B₂ C₂)

lemma cmi_branch_const (A : Ω₁ × Ω₂ → α') (B : Ω₁ × Ω₂ → β') (C : Ω₁ × Ω₂ → γ') (b : β')
    (hB : ∀ ω, B ω = b) : condMutualInfo ((P₁.prod P₂).map fun ω => (A ω, B ω, C ω)) = 0 := by
  have e : (fun ω => (A ω, B ω, C ω)) = fun ω => (A ω, b, C ω) := funext fun ω => by rw [hB]
  rw [e]; exact cmi_const _ A b C

lemma ce_branch_fst (A : Ω₁ × Ω₂ → α') (C : Ω₁ × Ω₂ → γ') (A₁ : Ω₁ → α) (C₁ : Ω₁ → γ)
    (eA : α → α') (eC : γ → γ') (iA : Function.Injective eA) (iC : Function.Injective eC)
    (hA : ∀ ω, A ω = eA (A₁ ω.1)) (hC : ∀ ω, C ω = eC (C₁ ω.1)) :
    condEntropy ((P₁.prod P₂).map fun ω => (A ω, C ω)) = condEntropy (P₁.map fun ω => (A₁ ω, C₁ ω)) := by
  have e : (fun ω => (A ω, C ω)) = fun ω => (eA (A₁ ω.1), eC (C₁ ω.1)) :=
    funext fun ω => by rw [hA, hC]
  rw [e]
  exact (condEntropy_relabel (P₁.prod P₂) (fun ω => A₁ ω.1) (fun ω => C₁ ω.1) eA eC iA iC).trans
    (condEntropy_prod_fst P₁ P₂ A₁ C₁)

lemma ce_branch_snd (A : Ω₁ × Ω₂ → α') (C : Ω₁ × Ω₂ → γ') (A₂ : Ω₂ → α) (C₂ : Ω₂ → γ)
    (eA : α → α') (eC : γ → γ') (iA : Function.Injective eA) (iC : Function.Injective eC)
    (hA : ∀ ω, A ω = eA (A₂ ω.2)) (hC : ∀ ω, C ω = eC (C₂ ω.2)) :
    condEntropy ((P₁.prod P₂).map fun ω => (A ω, C ω)) = condEntropy (P₂.map fun ω => (A₂ ω, C₂ ω)) := by
  have e : (fun ω => (A ω, C ω)) = fun ω => (eA (A₂ ω.2), eC (C₂ ω.2)) :=
    funext fun ω => by rw [hA, hC]
  rw [e]
  exact (condEntropy_relabel (P₁.prod P₂) (fun ω => A₂ ω.2) (fun ω => C₂ ω.2) eA eC iA iC).trans
    (condEntropy_prod_snd P₁ P₂ A₂ C₂)

end Branch

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {μ : ProbDist (𝒳 × 𝒴)}

namespace AuxSeq

variable (A₁ A₂ : AuxSeq μ)

/-- Alphabet of the slot-split sequence: the label, then masked symbols of either block. -/
abbrev SSβ := Bool ⊕ (Option A₁.β ⊕ Option A₂.β)

/-- Component `n` of the slot-split sequence on `(q, ω₁, ω₂)`. -/
def ssV (q : Bool) (ω₁ : A₁.Ω) (ω₂ : A₂.Ω) (n : ℕ) : SSβ A₁ A₂ :=
  if n = 0 then Sum.inl q
  else if h : n - 1 < A₁.m then
    Sum.inr (Sum.inl (if q then some (A₁.V ⟨n - 1, h⟩ ω₁) else none))
  else if h' : n - 1 - A₁.m < A₂.m then
    Sum.inr (Sum.inr (if q then none else some (A₂.V ⟨n - 1 - A₁.m, h'⟩ ω₂)))
  else Sum.inl q

/-- The slot-split sequence `(Q, V^{(1)}·1[Q], V^{(2)}·1[¬Q])` with `Q ~ Bern(θ)`. -/
def slotSplit (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : AuxSeq μ where
  Ω := Bool × (A₁.Ω × A₂.Ω)
  P := (bern θ h0 h1).prod (A₁.P.prod A₂.P)
  X := fun x => if x.1 then A₁.X x.2.1 else A₂.X x.2.2
  Y := fun x => if x.1 then A₁.Y x.2.1 else A₂.Y x.2.2
  law := by
    refine map_mixture_of_const (bern θ h0 h1) (A₁.P.prod A₂.P)
      (fun q ω => (if q then A₁.X ω.1 else A₂.X ω.2, if q then A₁.Y ω.1 else A₂.Y ω.2)) μ ?_
    intro q
    cases q
    · exact (map_prod_snd A₁.P A₂.P (fun ω => (A₂.X ω, A₂.Y ω))).trans A₂.law
    · exact (map_prod_fst A₁.P A₂.P (fun ω => (A₁.X ω, A₁.Y ω))).trans A₁.law
  m := A₁.m + A₂.m + 1
  β := SSβ A₁ A₂
  V := fun t x => ssV A₁ A₂ x.1 x.2.1 x.2.2 t.val

variable (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)

/-- Read the label off a nonempty prefix. -/
def decQ {n : ℕ} (hn : 0 < n) (p : Fin n → SSβ A₁ A₂) : Bool :=
  Sum.elim id (fun _ => true) (p ⟨0, hn⟩)

/-- Prefix encoding in branch `true`, first block (`n = k + 1`). -/
def enc1 (n k : ℕ) (hk : n = k + 1) (p : Fin k → A₁.β) : Fin n → SSβ A₁ A₂ :=
  fun u => if h : u.val = 0 then Sum.inl true
    else Sum.inr (Sum.inl (some (p ⟨u.val - 1, by have := u.2; omega⟩)))

/-- Prefix encoding in branch `false`, second block (`n = m₁ + k + 1`). -/
def enc2 (n k : ℕ) (hk : n = A₁.m + k + 1) (p : Fin k → A₂.β) : Fin n → SSβ A₁ A₂ :=
  fun u => if u.val = 0 then Sum.inl false
    else if u.val - 1 < A₁.m then Sum.inr (Sum.inl none)
    else if h : u.val - 1 - A₁.m < k then Sum.inr (Sum.inr (some (p ⟨u.val - 1 - A₁.m, h⟩)))
    else Sum.inl false

/-- Whole-sequence encoding in branch `true`. -/
def encF1 (p : Fin A₁.m → A₁.β) : Fin (A₁.m + A₂.m + 1) → SSβ A₁ A₂ :=
  fun u => if u.val = 0 then Sum.inl true
    else if h : u.val - 1 < A₁.m then Sum.inr (Sum.inl (some (p ⟨u.val - 1, h⟩)))
    else Sum.inr (Sum.inr none)

/-- Whole-sequence encoding in branch `false`. -/
def encF2 (p : Fin A₂.m → A₂.β) : Fin (A₁.m + A₂.m + 1) → SSβ A₁ A₂ :=
  fun u => if u.val = 0 then Sum.inl false
    else if u.val - 1 < A₁.m then Sum.inr (Sum.inl none)
    else if h : u.val - 1 - A₁.m < A₂.m then Sum.inr (Sum.inr (some (p ⟨u.val - 1 - A₁.m, h⟩)))
    else Sum.inl false

lemma enc1_inj (n k : ℕ) (hk : n = k + 1) : Function.Injective (enc1 A₁ A₂ n k hk) := by
  intro p p' hpp
  funext i
  have := congrFun hpp ⟨i.val + 1, by have := i.2; omega⟩
  simp only [enc1, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Sum.inr.injEq,
    Sum.inl.injEq, Option.some.injEq] at this
  exact this

lemma enc2_inj (n k : ℕ) (hk : n = A₁.m + k + 1) : Function.Injective (enc2 A₁ A₂ n k hk) := by
  intro p p' hpp
  funext i
  have := congrFun hpp ⟨A₁.m + i.val + 1, by have := i.2; omega⟩
  have e1 : A₁.m + i.val + 1 - 1 - A₁.m = i.val := by omega
  have e2 : ¬ (A₁.m + i.val + 1 - 1 < A₁.m) := by omega
  simp only [enc2, Nat.add_one_ne_zero, ↓reduceIte, e2, e1, i.2, ↓reduceDIte, Sum.inr.injEq,
    Option.some.injEq] at this
  exact this

lemma encF1_inj : Function.Injective (encF1 A₁ A₂) := by
  intro p p' hpp
  funext i
  have := congrFun hpp ⟨i.val + 1, by have := i.2; omega⟩
  simp only [encF1, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, i.2, ↓reduceDIte,
    Sum.inr.injEq, Sum.inl.injEq, Option.some.injEq] at this
  exact this

lemma encF2_inj : Function.Injective (encF2 A₁ A₂) := by
  intro p p' hpp
  funext i
  have := congrFun hpp ⟨A₁.m + i.val + 1, by have := i.2; omega⟩
  have e1 : A₁.m + i.val + 1 - 1 - A₁.m = i.val := by omega
  have e2 : ¬ (A₁.m + i.val + 1 - 1 < A₁.m) := by omega
  simp only [encF2, Nat.add_one_ne_zero, ↓reduceIte, e2, e1, i.2, ↓reduceDIte, Sum.inr.injEq,
    Option.some.injEq] at this
  exact this

lemma inj_some1 : Function.Injective
    (fun b : A₁.β => (Sum.inr (Sum.inl (some b)) : SSβ A₁ A₂)) := by
  intro b b' h; simpa using h

lemma inj_some2 : Function.Injective
    (fun b : A₂.β => (Sum.inr (Sum.inr (some b)) : SSβ A₁ A₂)) := by
  intro b b' h; simpa using h

/-- Branch decomposition of one slot cost `I(G; V_t | H, V_{<t})` for `t ≥ 1`. -/
lemma slot_cost_split {α γ : Type} [Fintype α] [Fintype γ] (G : Bool × (A₁.Ω × A₂.Ω) → α)
    (H : Bool × (A₁.Ω × A₂.Ω) → γ) (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (ht : 0 < t.val) :
    condMutualInfo ((slotSplit A₁ A₂ θ h0 h1).P.map fun x =>
        (G x, (slotSplit A₁ A₂ θ h0 h1).V t x, (H x, (slotSplit A₁ A₂ θ h0 h1).pre t x))) =
      θ * condMutualInfo ((A₁.P.prod A₂.P).map fun ω =>
        (G (true, ω), (slotSplit A₁ A₂ θ h0 h1).V t (true, ω),
          (H (true, ω), (slotSplit A₁ A₂ θ h0 h1).pre t (true, ω)))) +
      (1 - θ) * condMutualInfo ((A₁.P.prod A₂.P).map fun ω =>
        (G (false, ω), (slotSplit A₁ A₂ θ h0 h1).V t (false, ω),
          (H (false, ω), (slotSplit A₁ A₂ θ h0 h1).pre t (false, ω)))) := by
  have := cmi_label (bern θ h0 h1) (A₁.P.prod A₂.P) G ((slotSplit A₁ A₂ θ h0 h1).V t)
    (fun x => (H x, (slotSplit A₁ A₂ θ h0 h1).pre t x)) (fun c => decQ A₁ A₂ ht c.2)
    (fun x => by
      show Sum.elim id (fun _ => true) (ssV A₁ A₂ x.1 x.2.1 x.2.2 0) = x.1
      simp [ssV])
  refine this.trans ?_
  rw [Fintype.sum_bool]
  rfl

/-- First block, branch `true`: the slot cost of `V^{(1)}_s`. -/
lemma slot1_true {α γ : Type} [Fintype α] [Fintype γ] (G₁ : A₁.Ω → α) (H₁ : A₁.Ω → γ)
    (G H : Bool × (A₁.Ω × A₂.Ω) → _) (hG : ∀ ω, G (true, ω) = G₁ ω.1)
    (hH : ∀ ω, H (true, ω) = H₁ ω.1)
    (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (s : Fin A₁.m) (hts : t.val = s.val + 1) :
    condMutualInfo ((A₁.P.prod A₂.P).map fun ω =>
        (G (true, ω), (slotSplit A₁ A₂ θ h0 h1).V t (true, ω),
          (H (true, ω), (slotSplit A₁ A₂ θ h0 h1).pre t (true, ω)))) =
      condMutualInfo (A₁.P.map fun ω => (G₁ ω, A₁.V s ω, (H₁ ω, A₁.pre s ω))) := by
  refine cmi_branch_fst A₁.P A₂.P _ _ _ G₁ (A₁.V s) (fun ω => (H₁ ω, A₁.pre s ω)) id
    (fun b => (Sum.inr (Sum.inl (some b)) : SSβ A₁ A₂)) (Prod.map id (enc1 A₁ A₂ t.val s.val hts))
    Function.injective_id (inj_some1 A₁ A₂)
    (Function.injective_id.prodMap (enc1_inj A₁ A₂ _ _ hts)) (fun ω => hG ω) (fun ω => ?_)
    (fun ω => ?_)
  · show ssV A₁ A₂ true ω.1 ω.2 t.val = _
    have hs := s.2
    simp only [ssV, hts, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hs, ↓reduceDIte]
  · refine Prod.ext (hH ω) (funext fun u => ?_)
    show ssV A₁ A₂ true ω.1 ω.2 u.val = enc1 A₁ A₂ t.val s.val hts (A₁.pre s ω.1) u
    have hu := u.2
    unfold enc1 ssV
    by_cases h : u.val = 0
    · simp [h]
    · have hu1 : u.val - 1 < A₁.m := by have := s.2; omega
      simp only [h, ↓reduceIte, hu1, ↓reduceDIte, ↓reduceIte]
      rfl

/-- First block, branch `false`: the masked slot is constant. -/
lemma slot1_false {α γ : Type} [Fintype α] [Fintype γ] (G : Bool × (A₁.Ω × A₂.Ω) → α)
    (H : Bool × (A₁.Ω × A₂.Ω) → γ)
    (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (s : Fin A₁.m) (hts : t.val = s.val + 1) :
    condMutualInfo ((A₁.P.prod A₂.P).map fun ω =>
        (G (false, ω), (slotSplit A₁ A₂ θ h0 h1).V t (false, ω),
          (H (false, ω), (slotSplit A₁ A₂ θ h0 h1).pre t (false, ω)))) = 0 := by
  refine cmi_branch_const A₁.P A₂.P _ _ _ (Sum.inr (Sum.inl none)) (fun ω => ?_)
  show ssV A₁ A₂ false ω.1 ω.2 t.val = _
  have hs := s.2
  simp [ssV, hts, hs]

/-- Second block, branch `false`: the slot cost of `V^{(2)}_s`. -/
lemma slot2_false {α γ : Type} [Fintype α] [Fintype γ] (G₂ : A₂.Ω → α) (H₂ : A₂.Ω → γ)
    (G H : Bool × (A₁.Ω × A₂.Ω) → _) (hG : ∀ ω, G (false, ω) = G₂ ω.2)
    (hH : ∀ ω, H (false, ω) = H₂ ω.2)
    (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (s : Fin A₂.m) (hts : t.val = A₁.m + s.val + 1) :
    condMutualInfo ((A₁.P.prod A₂.P).map fun ω =>
        (G (false, ω), (slotSplit A₁ A₂ θ h0 h1).V t (false, ω),
          (H (false, ω), (slotSplit A₁ A₂ θ h0 h1).pre t (false, ω)))) =
      condMutualInfo (A₂.P.map fun ω => (G₂ ω, A₂.V s ω, (H₂ ω, A₂.pre s ω))) := by
  refine cmi_branch_snd A₁.P A₂.P _ _ _ G₂ (A₂.V s) (fun ω => (H₂ ω, A₂.pre s ω)) id
    (fun b => (Sum.inr (Sum.inr (some b)) : SSβ A₁ A₂)) (Prod.map id (enc2 A₁ A₂ t.val s.val hts))
    Function.injective_id (inj_some2 A₁ A₂)
    (Function.injective_id.prodMap (enc2_inj A₁ A₂ _ _ hts)) (fun ω => hG ω) (fun ω => ?_)
    (fun ω => ?_)
  · show ssV A₁ A₂ false ω.1 ω.2 t.val = _
    have hs := s.2
    have e1 : A₁.m + s.val + 1 - 1 - A₁.m = s.val := by omega
    have e2 : ¬ (A₁.m + s.val + 1 - 1 < A₁.m) := by omega
    simp only [ssV, hts, Nat.add_one_ne_zero, ↓reduceIte, e2, e1, hs, ↓reduceDIte,
      Bool.false_eq_true]
  · refine Prod.ext (hH ω) (funext fun u => ?_)
    show ssV A₁ A₂ false ω.1 ω.2 u.val = enc2 A₁ A₂ t.val s.val hts (A₂.pre s ω.2) u
    have hu := u.2
    unfold enc2 ssV
    by_cases h : u.val = 0
    · simp [h]
    · by_cases h' : u.val - 1 < A₁.m
      · simp [h, h']
      · have hu2 : u.val - 1 - A₁.m < s.val := by omega
        have hu3 : u.val - 1 - A₁.m < A₂.m := by have := s.2; omega
        simp only [h, ↓reduceIte, h', ↓reduceDIte, hu2, hu3, Bool.false_eq_true]
        rfl

/-- Second block, branch `true`: the masked slot is constant. -/
lemma slot2_true {α γ : Type} [Fintype α] [Fintype γ] (G : Bool × (A₁.Ω × A₂.Ω) → α)
    (H : Bool × (A₁.Ω × A₂.Ω) → γ)
    (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (s : Fin A₂.m) (hts : t.val = A₁.m + s.val + 1) :
    condMutualInfo ((A₁.P.prod A₂.P).map fun ω =>
        (G (true, ω), (slotSplit A₁ A₂ θ h0 h1).V t (true, ω),
          (H (true, ω), (slotSplit A₁ A₂ θ h0 h1).pre t (true, ω)))) = 0 := by
  refine cmi_branch_const A₁.P A₂.P _ _ _ (Sum.inr (Sum.inr none)) (fun ω => ?_)
  show ssV A₁ A₂ true ω.1 ω.2 t.val = _
  have hs := s.2
  have e1 : A₁.m + s.val + 1 - 1 - A₁.m = s.val := by omega
  have e2 : ¬ (A₁.m + s.val + 1 - 1 < A₁.m) := by omega
  simp only [ssV, hts, Nat.add_one_ne_zero, ↓reduceIte, e2, e1, hs, ↓reduceDIte]

/-- Slot `0` (the label) costs nothing when the laws of `(G, H)` agree on both branches. -/
lemma slot0 {α γ : Type} [Fintype α] [Fintype γ] (G₁ : A₁.Ω → α) (H₁ : A₁.Ω → γ)
    (G₂ : A₂.Ω → α) (H₂ : A₂.Ω → γ)
    (hlaw : A₁.P.map (fun ω => (G₁ ω, H₁ ω)) = A₂.P.map (fun ω => (G₂ ω, H₂ ω)))
    (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (ht : t.val = 0) :
    condMutualInfo ((slotSplit A₁ A₂ θ h0 h1).P.map fun x =>
        ((if x.1 then G₁ x.2.1 else G₂ x.2.2), (slotSplit A₁ A₂ θ h0 h1).V t x,
          ((if x.1 then H₁ x.2.1 else H₂ x.2.2), (slotSplit A₁ A₂ θ h0 h1).pre t x))) = 0 := by
  have p0 : Fin t.val → SSβ A₁ A₂ := fun u => absurd u.2 (by omega)
  have hpre : ∀ x, (slotSplit A₁ A₂ θ h0 h1).pre t x = p0 :=
    fun x => funext fun u => absurd u.2 (by omega)
  have hbr : ∀ j : Bool, (A₁.P.prod A₂.P).map (fun ω => ((if j then G₁ ω.1 else G₂ ω.2),
      (if j then H₁ ω.1 else H₂ ω.2))) = A₁.P.map (fun ω => (G₁ ω, H₁ ω)) := by
    intro j
    cases j
    · exact (map_prod_snd A₁.P A₂.P (fun ω => (G₂ ω, H₂ ω))).trans hlaw.symm
    · exact map_prod_fst A₁.P A₂.P (fun ω => (G₁ ω, H₁ ω))
  have hAC : ∀ j : Bool, (A₁.P.prod A₂.P).map (fun ω => ((if j then G₁ ω.1 else G₂ ω.2),
      ((if j then H₁ ω.1 else H₂ ω.2), (slotSplit A₁ A₂ θ h0 h1).pre t (j, ω)))) =
      (A₁.P.map (fun ω => (G₁ ω, H₁ ω))).map (fun z => (z.1, (z.2, p0))) := by
    intro j
    have e : (fun ω : A₁.Ω × A₂.Ω => ((if j then G₁ ω.1 else G₂ ω.2),
        ((if j then H₁ ω.1 else H₂ ω.2), (slotSplit A₁ A₂ θ h0 h1).pre t (j, ω)))) =
        fun ω => (fun z : α × γ => (z.1, (z.2, p0)))
          ((if j then G₁ ω.1 else G₂ ω.2), (if j then H₁ ω.1 else H₂ ω.2)) :=
      funext fun ω => Prod.ext rfl (Prod.ext rfl (hpre _))
    rw [e, ← hbr j, map_comp_eq]
    rfl
  have hC : ∀ j : Bool, (A₁.P.prod A₂.P).map (fun ω =>
      ((if j then H₁ ω.1 else H₂ ω.2), (slotSplit A₁ A₂ θ h0 h1).pre t (j, ω))) =
      (A₁.P.map (fun ω => (G₁ ω, H₁ ω))).map (fun z => (z.2, p0)) := by
    intro j
    have e : (fun ω : A₁.Ω × A₂.Ω =>
        ((if j then H₁ ω.1 else H₂ ω.2), (slotSplit A₁ A₂ θ h0 h1).pre t (j, ω))) =
        fun ω => (fun z : α × γ => (z.2, p0))
          ((if j then G₁ ω.1 else G₂ ω.2), (if j then H₁ ω.1 else H₂ ω.2)) :=
      funext fun ω => Prod.ext rfl (hpre _)
    rw [e, ← hbr j, map_comp_eq]
    rfl
  refine (cmi_label_B (bern θ h0 h1) (A₁.P.prod A₂.P)
    (fun x => if x.1 then G₁ x.2.1 else G₂ x.2.2) ((slotSplit A₁ A₂ θ h0 h1).V t)
    (fun x => ((if x.1 then H₁ x.2.1 else H₂ x.2.2), (slotSplit A₁ A₂ θ h0 h1).pre t x))
    (Sum.elim id (fun _ => true))
    (fun x => by
      show Sum.elim id (fun _ => true) (ssV A₁ A₂ x.1 x.2.1 x.2.2 t.val) = x.1
      simp [ssV, ht]) _ _ hAC hC).trans ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  exact mul_eq_zero_of_right _ (cmi_branch_const A₁.P A₂.P _ _ _ (Sum.inl j) (fun ω => by
    show ssV A₁ A₂ j ω.1 ω.2 t.val = _
    simp [ssV, ht]))

end AuxSeq

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
