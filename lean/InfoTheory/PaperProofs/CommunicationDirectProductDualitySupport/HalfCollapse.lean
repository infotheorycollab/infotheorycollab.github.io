import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.ChainRule
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.InfoBound

/-! Theorem 2, Part 2: the single-letter collapse at `λ = 1/2` (`eq:half-collapse`) and the
closed form of `Φ^{Both}(1/2)` (`eq:half-both-exact`). -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴]

/-- `Φ_{f,μ}(λ)` (`eq:Phi-mu-def`). -/
def PhiMu (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (μ : ProbDist (𝒳 × 𝒴)) (lam : ℝ) : ℝ :=
  sInf (Set.range fun A : AuxSeq μ => (1 - lam) * A.L f c + lam * A.U f c)

/-- `Φ_f(λ)` (`eq:Phi-def`). -/
def Phi (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (lam : ℝ) : ℝ :=
  sSup (Set.range fun μ : ProbDist (𝒳 × 𝒴) => PhiMu f c μ lam)

namespace AuxSeq

variable {μ : ProbDist (𝒳 × 𝒴)} (A : AuxSeq μ) (f : 𝒳 → 𝒴 → Bool)

/-- The single-variable objective `h + (I(X;V|Y) + I(Y;V|X))/2` with `V` the whole sequence. -/
def halfObj (c : OutConv) : ℝ :=
  A.h f c + (1 / 2) * (condMutualInfo (A.P.map fun ω => (A.X ω, A.full ω, A.Y ω)) +
    condMutualInfo (A.P.map fun ω => (A.Y ω, A.full ω, A.X ω)))

lemma U_nonneg (c : OutConv) : 0 ≤ A.U f c := by
  have hL := A.L_nonneg f c
  have : A.L f c ≤ A.U f c := by
    unfold L U
    exact add_le_add le_rfl (Finset.sum_le_sum fun t _ =>
      (min_le_max : min (A.a t) (A.b t) ≤ max (A.a t) (A.b t)))
  linarith

/-- Repackage the whole sequence as one variable (`m = 1`). -/
def single : AuxSeq μ where
  Ω := A.Ω
  P := A.P
  X := A.X
  Y := A.Y
  law := A.law
  m := 1
  β := Fin A.m → A.β
  V := fun _ ω => A.full ω

lemma single_m : A.single.m = 1 := rfl

lemma halfObj_single (c : OutConv) : A.single.halfObj f c = A.halfObj f c := by
  have key : ∀ {γ : Type} [Fintype γ] (G : A.Ω → γ),
      ent A.single.P (fun ω => (G ω, A.single.full ω)) = ent A.P (fun ω => (G ω, A.full ω)) :=
    fun G => ent_congr _ _ _ (fun q => (q.1, fun _ => q.2)) (fun q => (q.1, q.2 ⟨0, Nat.one_pos⟩))
      (fun _ => rfl) (fun _ => rfl)
  have key2 : ent A.single.P A.single.full = ent A.P A.full :=
    ent_congr _ _ _ (fun q => fun _ => q) (fun q => q ⟨0, Nat.one_pos⟩) (fun _ => rfl) (fun _ => rfl)
  have k3 : ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (G : A.Ω → γ) (H : A.Ω → δ),
      ent A.single.P (fun ω => (G ω, A.single.full ω, H ω)) = ent A.P (fun ω => (G ω, A.full ω, H ω)) :=
    fun G H => ent_congr _ _ _ (fun q => (q.1, (fun _ => q.2.1), q.2.2))
      (fun q => (q.1, q.2.1 ⟨0, Nat.one_pos⟩, q.2.2)) (fun _ => rfl) (fun _ => rfl)
  have k4 : ∀ {γ : Type} [Fintype γ] (G : A.Ω → γ),
      ent A.single.P (fun ω => (A.single.full ω, G ω)) = ent A.P (fun ω => (A.full ω, G ω)) :=
    fun G => ent_congr _ _ _ (fun q => ((fun _ => q.1), q.2)) (fun q => (q.1 ⟨0, Nat.one_pos⟩, q.2))
      (fun _ => rfl) (fun _ => rfl)
  have k5 : ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (G : A.Ω → γ) (H : A.Ω → δ),
      ent A.single.P (fun ω => (G ω, H ω, A.single.full ω)) = ent A.P (fun ω => (G ω, H ω, A.full ω)) :=
    fun G H => ent_congr _ _ _ (fun q => (q.1, q.2.1, fun _ => q.2.2))
      (fun q => (q.1, q.2.1, q.2.2 ⟨0, Nat.one_pos⟩)) (fun _ => rfl) (fun _ => rfl)
  have hY : A.single.hY f = A.hY f := by
    unfold hY
    rw [condEntropy_map, condEntropy_map]
    exact congrArg₂ (· - ·) (k5 _ _) (key _)
  have hX : A.single.hX f = A.hX f := by
    unfold hX
    rw [condEntropy_map, condEntropy_map]
    exact congrArg₂ (· - ·) (k5 _ _) (key _)
  have hh : A.single.h f c = A.h f c := by
    cases c
    · exact hY
    · show max _ _ = max _ _; rw [hY, hX]
  unfold halfObj
  rw [hh, condMutualInfo_map, condMutualInfo_map, condMutualInfo_map, condMutualInfo_map]
  have t1 := k3 A.X A.Y
  have t2 := k3 A.Y A.X
  have t3 := k4 A.Y
  have t4 := k4 A.X
  erw [t1, t2, t3, t4]
  rfl

end AuxSeq

/-- **Theorem 2, Part 2 (`eq:half-collapse`).** `Φ_{f,μ}(1/2)` equals the infimum over a single
auxiliary variable `V` of `h + (I(X;V|Y) + I(Y;V|X))/2`. -/
theorem phiMu_half_collapse (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (μ : ProbDist (𝒳 × 𝒴)) :
    PhiMu f c μ (1 / 2) =
      sInf (Set.range fun A : {A : AuxSeq μ // A.m = 1} => A.1.halfObj f c) := by
  unfold PhiMu
  congr 1
  ext v
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨⟨A.single, rfl⟩, ?_⟩
    simp only
    rw [AuxSeq.halfObj_single, AuxSeq.halfObj, ← A.half_collapse f c]
    ring
  · rintro ⟨⟨A, -⟩, rfl⟩
    refine ⟨A, ?_⟩
    simp only
    rw [AuxSeq.halfObj, ← A.half_collapse f c]
    ring

/-- `Φ_f(1/2) = sup_μ inf_V {h + (I(X;V|Y) + I(Y;V|X))/2}` over single variables `V`. -/
theorem phi_half_collapse (f : 𝒳 → 𝒴 → Bool) (c : OutConv) :
    Phi f c (1 / 2) = sSup (Set.range fun μ : ProbDist (𝒳 × 𝒴) =>
      sInf (Set.range fun A : {A : AuxSeq μ // A.m = 1} => A.1.halfObj f c)) := by
  unfold Phi
  simp_rw [phiMu_half_collapse]

/-- `H_μ(F | Y)`. -/
def HFY (f : 𝒳 → 𝒴 → Bool) (μ : ProbDist (𝒳 × 𝒴)) : ℝ :=
  condEntropy (μ.map fun xy => (f xy.1 xy.2, xy.2))

/-- `H_μ(F | X)`. -/
def HFX (f : 𝒳 → 𝒴 → Bool) (μ : ProbDist (𝒳 × 𝒴)) : ℝ :=
  condEntropy (μ.map fun xy => (f xy.1 xy.2, xy.1))

namespace AuxSeq

variable {μ : ProbDist (𝒳 × 𝒴)} (A : AuxSeq μ) (f : 𝒳 → 𝒴 → Bool)

lemma ent_law {γ : Type} [Fintype γ] (G : 𝒳 × 𝒴 → γ) :
    ent A.P (fun ω => G (A.X ω, A.Y ω)) = ent μ G := by
  have h := map_comp_eq A.P (fun ω => (A.X ω, A.Y ω)) G
  rw [A.law] at h
  unfold ent
  rw [h]
  rfl

/-- Lower bound behind `eq:half-both-exact`. -/
lemma halfObj_both_ge : (1 / 2 : ℝ) * (HFY f μ + HFX f μ) ≤ A.halfObj f .bothLocal := by
  set F : A.Ω → Bool := fun ω => f (A.X ω) (A.Y ω)
  have hFY : HFY f μ = ent A.P (fun ω => (F ω, A.Y ω)) - ent A.P A.Y := by
    unfold HFY
    rw [condEntropy_map, ← A.ent_law (fun xy => (f xy.1 xy.2, xy.2)), ← A.ent_law (fun xy => xy.2)]
  have hFX : HFX f μ = ent A.P (fun ω => (F ω, A.X ω)) - ent A.P A.X := by
    unfold HFX
    rw [condEntropy_map, ← A.ent_law (fun xy => (f xy.1 xy.2, xy.1)), ← A.ent_law (fun xy => xy.1)]
  have hY : A.hY f = ent A.P (fun ω => (F ω, A.Y ω, A.full ω)) - ent A.P (fun ω => (A.Y ω, A.full ω)) := by
    unfold hY; rw [condEntropy_map]
  have hX : A.hX f = ent A.P (fun ω => (F ω, A.X ω, A.full ω)) - ent A.P (fun ω => (A.X ω, A.full ω)) := by
    unfold hX; rw [condEntropy_map]
  -- I(X; V | Y) + H(F | Y, V) ≥ H(F | Y)
  have mY := ent_cond_mono A.P A.full A.X (fun ω => (F ω, A.Y ω))
  have r1 : ent A.P (fun ω => (A.full ω, A.X ω, F ω, A.Y ω)) =
      ent A.P (fun ω => (A.X ω, A.full ω, A.Y ω)) :=
    ent_congr _ _ _ (fun q => (q.2.1, q.1, f q.1 q.2.2, q.2.2)) (fun q => (q.2.1, q.1, q.2.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have r2 : ent A.P (fun ω => (A.X ω, F ω, A.Y ω)) = ent A.P (fun ω => (A.X ω, A.Y ω)) :=
    ent_congr _ _ _ (fun q => (q.1, f q.1 q.2, q.2)) (fun q => (q.1, q.2.2)) (fun _ => rfl)
      (fun _ => rfl)
  have r3 : ent A.P (fun ω => (A.full ω, F ω, A.Y ω)) = ent A.P (fun ω => (F ω, A.Y ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2.2, q.1, q.2.1)) (fun q => (q.2.1, q.2.2, q.1)) (fun _ => rfl)
      (fun _ => rfl)
  have r4 : ent A.P (fun ω => (A.full ω, A.Y ω)) = ent A.P (fun ω => (A.Y ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  -- I(Y; V | X) + H(F | X, V) ≥ H(F | X)
  have mX := ent_cond_mono A.P A.full A.Y (fun ω => (F ω, A.X ω))
  have s1 : ent A.P (fun ω => (A.full ω, A.Y ω, F ω, A.X ω)) =
      ent A.P (fun ω => (A.Y ω, A.full ω, A.X ω)) :=
    ent_congr _ _ _ (fun q => (q.2.1, q.1, f q.2.2 q.1, q.2.2)) (fun q => (q.2.1, q.1, q.2.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have s2 : ent A.P (fun ω => (A.Y ω, F ω, A.X ω)) = ent A.P (fun ω => (A.Y ω, A.X ω)) :=
    ent_congr _ _ _ (fun q => (q.1, f q.2 q.1, q.2)) (fun q => (q.1, q.2.2)) (fun _ => rfl)
      (fun _ => rfl)
  have s3 : ent A.P (fun ω => (A.full ω, F ω, A.X ω)) = ent A.P (fun ω => (F ω, A.X ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2.2, q.1, q.2.1)) (fun q => (q.2.1, q.2.2, q.1)) (fun _ => rfl)
      (fun _ => rfl)
  have s4 : ent A.P (fun ω => (A.full ω, A.X ω)) = ent A.P (fun ω => (A.X ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  rw [r1, r2, r3] at mY
  rw [s1, s2, s3] at mX
  unfold halfObj
  rw [condMutualInfo_map, condMutualInfo_map, r4, s4, hFY, hFX]
  have hmax : (A.hY f + A.hX f) / 2 ≤ A.h f .bothLocal := by
    show _ ≤ max _ _
    rcases le_total (A.hY f) (A.hX f) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rw [hY, hX] at hmax
  linarith

end AuxSeq

/-- The one-step sequence `V = F` on `(X, Y) ~ μ`. -/
def fAux (f : 𝒳 → 𝒴 → Bool) (μ : ProbDist (𝒳 × 𝒴)) : AuxSeq μ where
  Ω := 𝒳 × 𝒴
  P := μ
  X := Prod.fst
  Y := Prod.snd
  law := map_id_cdpd μ
  m := 1
  β := Bool
  V := fun _ ω => f ω.1 ω.2

lemma fAux_halfObj (f : 𝒳 → 𝒴 → Bool) (μ : ProbDist (𝒳 × 𝒴)) :
    (fAux f μ).halfObj f .bothLocal = (1 / 2 : ℝ) * (HFY f μ + HFX f μ) := by
  set A := fAux f μ
  have z1 : A.hY f = 0 := by
    unfold AuxSeq.hY; rw [condEntropy_map]
    have : ent A.P (fun ω => (f (A.X ω) (A.Y ω), A.Y ω, A.full ω)) =
        ent A.P (fun ω => (A.Y ω, A.full ω)) :=
      ent_congr _ _ _ (fun q => (q.2 ⟨0, Nat.one_pos⟩, q)) (fun q => q.2) (fun _ => rfl)
        (fun _ => rfl)
    rw [this, sub_self]
  have z2 : A.hX f = 0 := by
    unfold AuxSeq.hX; rw [condEntropy_map]
    have : ent A.P (fun ω => (f (A.X ω) (A.Y ω), A.X ω, A.full ω)) =
        ent A.P (fun ω => (A.X ω, A.full ω)) :=
      ent_congr _ _ _ (fun q => (q.2 ⟨0, Nat.one_pos⟩, q)) (fun q => q.2) (fun _ => rfl)
        (fun _ => rfl)
    rw [this, sub_self]
  have hh : A.h f .bothLocal = 0 := by
    show max _ _ = 0; rw [z1, z2, max_self]
  unfold AuxSeq.halfObj
  rw [hh, condMutualInfo_map, condMutualInfo_map]
  have e1 : ent A.P (fun ω => (A.X ω, A.full ω, A.Y ω)) = ent A.P (fun ω => (A.X ω, A.Y ω)) :=
    ent_congr _ _ _ (fun q => (q.1, (fun (_ : Fin 1) => f q.1 q.2), q.2)) (fun q => (q.1, q.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have e2 : ent A.P (fun ω => (A.Y ω, A.full ω, A.X ω)) = ent A.P (fun ω => (A.Y ω, A.X ω)) :=
    ent_congr _ _ _ (fun q => (q.1, (fun (_ : Fin 1) => f q.2 q.1), q.2)) (fun q => (q.1, q.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have e3 : ent A.P (fun ω => (A.full ω, A.Y ω)) = ent μ (fun xy => (f xy.1 xy.2, xy.2)) :=
    ent_congr _ _ _ (fun q => ((fun _ => q.1), q.2)) (fun q => (q.1 ⟨0, Nat.one_pos⟩, q.2))
      (fun _ => rfl) (fun _ => rfl)
  have e4 : ent A.P (fun ω => (A.full ω, A.X ω)) = ent μ (fun xy => (f xy.1 xy.2, xy.1)) :=
    ent_congr _ _ _ (fun q => ((fun _ => q.1), q.2)) (fun q => (q.1 ⟨0, Nat.one_pos⟩, q.2))
      (fun _ => rfl) (fun _ => rfl)
  rw [e1, e2, e3, e4]
  unfold HFY HFX
  rw [condEntropy_map, condEntropy_map]
  have eY : ent A.P A.Y = ent μ Prod.snd := rfl
  have eX : ent A.P A.X = ent μ Prod.fst := rfl
  rw [eY, eX]
  ring

/-- **Theorem 2, Part 2 (`eq:half-both-exact`, per `μ`).** Under `Both-local`,
`Φ_{f,μ}(1/2) = (H_μ(F|Y) + H_μ(F|X))/2`, attained by `V = F`. -/
theorem phiMu_half_both (f : 𝒳 → 𝒴 → Bool) (μ : ProbDist (𝒳 × 𝒴)) :
    PhiMu f .bothLocal μ (1 / 2) = (1 / 2 : ℝ) * (HFY f μ + HFX f μ) := by
  rw [phiMu_half_collapse]
  have hmem : (fAux f μ).halfObj f .bothLocal ∈
      Set.range (fun A : {A : AuxSeq μ // A.m = 1} => A.1.halfObj f .bothLocal) :=
    ⟨⟨fAux f μ, rfl⟩, rfl⟩
  have hbdd : BddBelow
      (Set.range (fun A : {A : AuxSeq μ // A.m = 1} => A.1.halfObj f .bothLocal)) := by
    refine ⟨(1 / 2 : ℝ) * (HFY f μ + HFX f μ), ?_⟩
    rintro _ ⟨⟨A, -⟩, rfl⟩
    exact A.halfObj_both_ge f
  apply le_antisymm
  · exact (csInf_le hbdd hmem).trans (le_of_eq (fAux_halfObj f μ))
  · refine le_csInf ⟨_, hmem⟩ ?_
    rintro _ ⟨⟨A, -⟩, rfl⟩
    exact A.halfObj_both_ge f

/-- **Theorem 2, Part 2 (`eq:half-both-exact`).**
`Φ^{Both}_f(1/2) = sup_μ (H_μ(F|Y) + H_μ(F|X))/2`. -/
theorem phi_half_both (f : 𝒳 → 𝒴 → Bool) :
    Phi f .bothLocal (1 / 2) =
      sSup (Set.range fun μ : ProbDist (𝒳 × 𝒴) => (1 / 2 : ℝ) * (HFY f μ + HFX f μ)) := by
  unfold Phi
  simp_rw [phiMu_half_both]

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
