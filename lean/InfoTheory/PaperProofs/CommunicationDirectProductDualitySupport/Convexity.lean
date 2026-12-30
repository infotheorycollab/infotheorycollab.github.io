import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SlotSplit
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.HalfCollapse

/-! Theorem 2, Part 1: the costs of the slot-split sequence, hence convexity of the upper-closed
cost region `R_μ = {(L(μ,V), U(μ,V))} + ℝ²_{≥0}`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {μ : ProbDist (𝒳 × 𝒴)}

namespace AuxSeq

variable (A₁ A₂ : AuxSeq μ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)

lemma law_swap (A : AuxSeq μ) : A.P.map (fun ω => (A.Y ω, A.X ω)) = μ.map Prod.swap :=
  calc A.P.map (fun ω => (A.Y ω, A.X ω)) = (A.P.map fun ω => (A.X ω, A.Y ω)).map Prod.swap := by
        rw [map_comp_eq]; rfl
    _ = μ.map Prod.swap := by rw [A.law]

lemma ss_a_zero (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (ht : t.val = 0) :
    (slotSplit A₁ A₂ θ h0 h1).a t = 0 :=
  slot0 A₁ A₂ θ h0 h1 A₁.X A₁.Y A₂.X A₂.Y (A₁.law.trans A₂.law.symm) t ht

lemma ss_b_zero (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (ht : t.val = 0) :
    (slotSplit A₁ A₂ θ h0 h1).b t = 0 :=
  slot0 A₁ A₂ θ h0 h1 A₁.Y A₁.X A₂.Y A₂.X ((law_swap A₁).trans (law_swap A₂).symm) t ht

lemma ss_a_one (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (s : Fin A₁.m) (hts : t.val = s.val + 1) :
    (slotSplit A₁ A₂ θ h0 h1).a t = θ * A₁.a s := by
  have e1 := slot_cost_split A₁ A₂ θ h0 h1 (slotSplit A₁ A₂ θ h0 h1).X
    (slotSplit A₁ A₂ θ h0 h1).Y t (by omega)
  have e2 := slot1_true A₁ A₂ θ h0 h1 A₁.X A₁.Y (slotSplit A₁ A₂ θ h0 h1).X
    (slotSplit A₁ A₂ θ h0 h1).Y (fun _ => rfl) (fun _ => rfl) t s hts
  have e3 := slot1_false A₁ A₂ θ h0 h1 (slotSplit A₁ A₂ θ h0 h1).X
    (slotSplit A₁ A₂ θ h0 h1).Y t s hts
  show _ = θ * A₁.a s
  refine e1.trans ?_
  rw [e2, e3, mul_zero, add_zero]; rfl

lemma ss_b_one (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (s : Fin A₁.m) (hts : t.val = s.val + 1) :
    (slotSplit A₁ A₂ θ h0 h1).b t = θ * A₁.b s := by
  have e1 := slot_cost_split A₁ A₂ θ h0 h1 (slotSplit A₁ A₂ θ h0 h1).Y
    (slotSplit A₁ A₂ θ h0 h1).X t (by omega)
  have e2 := slot1_true A₁ A₂ θ h0 h1 A₁.Y A₁.X (slotSplit A₁ A₂ θ h0 h1).Y
    (slotSplit A₁ A₂ θ h0 h1).X (fun _ => rfl) (fun _ => rfl) t s hts
  have e3 := slot1_false A₁ A₂ θ h0 h1 (slotSplit A₁ A₂ θ h0 h1).Y
    (slotSplit A₁ A₂ θ h0 h1).X t s hts
  show _ = θ * A₁.b s
  refine e1.trans ?_
  rw [e2, e3, mul_zero, add_zero]; rfl

lemma ss_a_two (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (s : Fin A₂.m)
    (hts : t.val = A₁.m + s.val + 1) :
    (slotSplit A₁ A₂ θ h0 h1).a t = (1 - θ) * A₂.a s := by
  have e1 := slot_cost_split A₁ A₂ θ h0 h1 (slotSplit A₁ A₂ θ h0 h1).X
    (slotSplit A₁ A₂ θ h0 h1).Y t (by omega)
  have e2 := slot2_false A₁ A₂ θ h0 h1 A₂.X A₂.Y (slotSplit A₁ A₂ θ h0 h1).X
    (slotSplit A₁ A₂ θ h0 h1).Y (fun _ => rfl) (fun _ => rfl) t s hts
  have e3 := slot2_true A₁ A₂ θ h0 h1 (slotSplit A₁ A₂ θ h0 h1).X
    (slotSplit A₁ A₂ θ h0 h1).Y t s hts
  show _ = (1 - θ) * A₂.a s
  refine e1.trans ?_
  rw [e2, e3, mul_zero, zero_add]; rfl

lemma ss_b_two (t : Fin (slotSplit A₁ A₂ θ h0 h1).m) (s : Fin A₂.m)
    (hts : t.val = A₁.m + s.val + 1) :
    (slotSplit A₁ A₂ θ h0 h1).b t = (1 - θ) * A₂.b s := by
  have e1 := slot_cost_split A₁ A₂ θ h0 h1 (slotSplit A₁ A₂ θ h0 h1).Y
    (slotSplit A₁ A₂ θ h0 h1).X t (by omega)
  have e2 := slot2_false A₁ A₂ θ h0 h1 A₂.Y A₂.X (slotSplit A₁ A₂ θ h0 h1).Y
    (slotSplit A₁ A₂ θ h0 h1).X (fun _ => rfl) (fun _ => rfl) t s hts
  have e3 := slot2_true A₁ A₂ θ h0 h1 (slotSplit A₁ A₂ θ h0 h1).Y
    (slotSplit A₁ A₂ θ h0 h1).X t s hts
  show _ = (1 - θ) * A₂.b s
  refine e1.trans ?_
  rw [e2, e3, mul_zero, zero_add]; rfl

/-- Branch decomposition of the terminal entropies `H(F | H, V)`. -/
lemma ss_ce (f : 𝒳 → 𝒴 → Bool) {γ : Type} [Fintype γ] (H : Bool × (A₁.Ω × A₂.Ω) → γ)
    (H₁ : A₁.Ω → γ) (H₂ : A₂.Ω → γ) (hH1 : ∀ ω, H (true, ω) = H₁ ω.1)
    (hH2 : ∀ ω, H (false, ω) = H₂ ω.2) :
    condEntropy ((slotSplit A₁ A₂ θ h0 h1).P.map fun x =>
        (f ((slotSplit A₁ A₂ θ h0 h1).X x) ((slotSplit A₁ A₂ θ h0 h1).Y x),
          (H x, (slotSplit A₁ A₂ θ h0 h1).full x))) =
      θ * condEntropy (A₁.P.map fun ω => (f (A₁.X ω) (A₁.Y ω), (H₁ ω, A₁.full ω))) +
      (1 - θ) * condEntropy (A₂.P.map fun ω => (f (A₂.X ω) (A₂.Y ω), (H₂ ω, A₂.full ω))) := by
  have e1 := condEntropy_label (bern θ h0 h1) (A₁.P.prod A₂.P)
    (fun x => f ((slotSplit A₁ A₂ θ h0 h1).X x) ((slotSplit A₁ A₂ θ h0 h1).Y x))
    (fun x => (H x, (slotSplit A₁ A₂ θ h0 h1).full x))
    (fun c => Sum.elim id (fun _ => true) (c.2 ⟨0, Nat.succ_pos _⟩))
    (fun x => by
      show Sum.elim id (fun _ => true) (ssV A₁ A₂ x.1 x.2.1 x.2.2 0) = x.1
      simp [ssV])
  rw [Fintype.sum_bool] at e1
  have e2 := ce_branch_fst A₁.P A₂.P
    (fun ω => f ((slotSplit A₁ A₂ θ h0 h1).X (true, ω)) ((slotSplit A₁ A₂ θ h0 h1).Y (true, ω)))
    (fun ω => (H (true, ω), (slotSplit A₁ A₂ θ h0 h1).full (true, ω)))
    (fun ω => f (A₁.X ω) (A₁.Y ω)) (fun ω => (H₁ ω, A₁.full ω)) id
    (Prod.map id (encF1 A₁ A₂)) Function.injective_id
    (Function.injective_id.prodMap (encF1_inj A₁ A₂)) (fun _ => rfl) (fun ω => by
      refine Prod.ext (hH1 ω) (funext fun u => ?_)
      show ssV A₁ A₂ true ω.1 ω.2 u.val = encF1 A₁ A₂ (A₁.full ω.1) u
      unfold ssV encF1
      by_cases h : u.val = 0
      · simp [h]
      · by_cases h' : u.val - 1 < A₁.m
        · simp only [h, ↓reduceIte, h', ↓reduceDIte]; rfl
        · have hu3 : u.val - 1 - A₁.m < A₂.m := by have := u.2; change u.val < A₁.m + A₂.m + 1 at this; omega
          simp [h, h', hu3])
  have e3 := ce_branch_snd A₁.P A₂.P
    (fun ω => f ((slotSplit A₁ A₂ θ h0 h1).X (false, ω)) ((slotSplit A₁ A₂ θ h0 h1).Y (false, ω)))
    (fun ω => (H (false, ω), (slotSplit A₁ A₂ θ h0 h1).full (false, ω)))
    (fun ω => f (A₂.X ω) (A₂.Y ω)) (fun ω => (H₂ ω, A₂.full ω)) id
    (Prod.map id (encF2 A₁ A₂)) Function.injective_id
    (Function.injective_id.prodMap (encF2_inj A₁ A₂)) (fun _ => rfl) (fun ω => by
      refine Prod.ext (hH2 ω) (funext fun u => ?_)
      show ssV A₁ A₂ false ω.1 ω.2 u.val = encF2 A₁ A₂ (A₂.full ω.2) u
      unfold ssV encF2
      by_cases h : u.val = 0
      · simp [h]
      · by_cases h' : u.val - 1 < A₁.m
        · simp [h, h']
        · have hu3 : u.val - 1 - A₁.m < A₂.m := by have := u.2; change u.val < A₁.m + A₂.m + 1 at this; omega
          simp only [h, ↓reduceIte, h', ↓reduceDIte, hu3, Bool.false_eq_true]; rfl)
  have pt : (bern θ h0 h1).pmf true = θ := rfl
  have pf : (bern θ h0 h1).pmf false = 1 - θ := rfl
  rw [pt, pf] at e1
  refine e1.trans ?_
  rw [e2, e3]

lemma ss_hY (f : 𝒳 → 𝒴 → Bool) :
    (slotSplit A₁ A₂ θ h0 h1).hY f = θ * A₁.hY f + (1 - θ) * A₂.hY f :=
  ss_ce A₁ A₂ θ h0 h1 f (slotSplit A₁ A₂ θ h0 h1).Y A₁.Y A₂.Y (fun _ => rfl) (fun _ => rfl)

lemma ss_hX (f : 𝒳 → 𝒴 → Bool) :
    (slotSplit A₁ A₂ θ h0 h1).hX f = θ * A₁.hX f + (1 - θ) * A₂.hX f :=
  ss_ce A₁ A₂ θ h0 h1 f (slotSplit A₁ A₂ θ h0 h1).X A₁.X A₂.X (fun _ => rfl) (fun _ => rfl)

lemma ss_h_le (f : 𝒳 → 𝒴 → Bool) (c : OutConv) :
    (slotSplit A₁ A₂ θ h0 h1).h f c ≤ θ * A₁.h f c + (1 - θ) * A₂.h f c := by
  cases c
  · exact le_of_eq (ss_hY A₁ A₂ θ h0 h1 f)
  · show max _ _ ≤ θ * max _ _ + (1 - θ) * max _ _
    rw [ss_hY, ss_hX]
    have h1' : 0 ≤ 1 - θ := by linarith
    refine max_le ?_ ?_
    · nlinarith [le_max_left (A₁.hY f) (A₁.hX f), le_max_left (A₂.hY f) (A₂.hX f)]
    · nlinarith [le_max_right (A₁.hY f) (A₁.hX f), le_max_right (A₂.hY f) (A₂.hX f)]

/-- Sum of a positively homogeneous slot functional over the slot-split sequence. -/
lemma ss_sum (op : ℝ → ℝ → ℝ) (hop0 : op 0 0 = 0)
    (hop : ∀ k x y : ℝ, 0 ≤ k → op (k * x) (k * y) = k * op x y) :
    ∑ t, op ((slotSplit A₁ A₂ θ h0 h1).a t) ((slotSplit A₁ A₂ θ h0 h1).b t) =
      θ * ∑ s, op (A₁.a s) (A₁.b s) + (1 - θ) * ∑ s, op (A₂.a s) (A₂.b s) := by
  have h1' : 0 ≤ 1 - θ := by linarith
  set S := slotSplit A₁ A₂ θ h0 h1
  have hs : ∑ t : Fin S.m, op (S.a t) (S.b t) =
      ∑ t : Fin (A₁.m + A₂.m + 1), op (S.a t) (S.b t) := rfl
  rw [hs, Fin.sum_univ_succ, Fin.sum_univ_add]
  have z1 : S.a (0 : Fin (A₁.m + A₂.m + 1)) = 0 := ss_a_zero A₁ A₂ θ h0 h1 _ rfl
  have z2 : S.b (0 : Fin (A₁.m + A₂.m + 1)) = 0 := ss_b_zero A₁ A₂ θ h0 h1 _ rfl
  rw [z1, z2, hop0, zero_add,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    have e1 : S.a ((Fin.castAdd A₂.m s).succ : Fin (A₁.m + A₂.m + 1)) = θ * A₁.a s :=
      ss_a_one A₁ A₂ θ h0 h1 _ s rfl
    have e2 : S.b ((Fin.castAdd A₂.m s).succ : Fin (A₁.m + A₂.m + 1)) = θ * A₁.b s :=
      ss_b_one A₁ A₂ θ h0 h1 _ s rfl
    rw [e1, e2, hop _ _ _ h0]
  · refine Finset.sum_congr rfl fun s _ => ?_
    have e1 : S.a ((Fin.natAdd A₁.m s).succ : Fin (A₁.m + A₂.m + 1)) = (1 - θ) * A₂.a s :=
      ss_a_two A₁ A₂ θ h0 h1 _ s rfl
    have e2 : S.b ((Fin.natAdd A₁.m s).succ : Fin (A₁.m + A₂.m + 1)) = (1 - θ) * A₂.b s :=
      ss_b_two A₁ A₂ θ h0 h1 _ s rfl
    rw [e1, e2, hop _ _ _ h1']

/-- **Slot-split convexity, lower cost.** `L(μ, V) ≤ θ L₁ + (1-θ) L₂`. -/
theorem slotSplit_L_le (f : 𝒳 → 𝒴 → Bool) (c : OutConv) :
    (slotSplit A₁ A₂ θ h0 h1).L f c ≤ θ * A₁.L f c + (1 - θ) * A₂.L f c := by
  unfold L
  rw [ss_sum A₁ A₂ θ h0 h1 min (by simp) (fun k x y hk => (mul_min_of_nonneg x y hk).symm)]
  have := ss_h_le A₁ A₂ θ h0 h1 f c
  linarith

/-- **Slot-split convexity, upper cost.** `U(μ, V) ≤ θ U₁ + (1-θ) U₂`. -/
theorem slotSplit_U_le (f : 𝒳 → 𝒴 → Bool) (c : OutConv) :
    (slotSplit A₁ A₂ θ h0 h1).U f c ≤ θ * A₁.U f c + (1 - θ) * A₂.U f c := by
  unfold U
  rw [ss_sum A₁ A₂ θ h0 h1 max (by simp) (fun k x y hk => (mul_max_of_nonneg x y hk).symm)]
  have := ss_h_le A₁ A₂ θ h0 h1 f c
  linarith

end AuxSeq

/-- The upper-closed achievable cost region `R_μ = {(L(μ,V), U(μ,V))} + ℝ²_{≥0}`. -/
def costRegion (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (μ : ProbDist (𝒳 × 𝒴)) : Set (ℝ × ℝ) :=
  {p | ∃ A : AuxSeq μ, A.L f c ≤ p.1 ∧ A.U f c ≤ p.2}

/-- **Theorem 2, Part 1 (slot-split convexity).** `R_μ` is convex. -/
theorem costRegion_convex (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (μ : ProbDist (𝒳 × 𝒴)) :
    Convex ℝ (costRegion f c μ) := by
  rintro p ⟨A₁, hL1, hU1⟩ q ⟨A₂, hL2, hU2⟩ s t hs ht hst
  have ht' : t = 1 - s := by linarith
  subst ht'
  refine ⟨AuxSeq.slotSplit A₁ A₂ s hs (by linarith), ?_, ?_⟩
  · have := AuxSeq.slotSplit_L_le A₁ A₂ s hs (by linarith) f c
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith
  · have := AuxSeq.slotSplit_U_le A₁ A₂ s hs (by linarith) f c
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
