import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.TypeAch

/-! The costs `L`, `U` depend only on the joint law of `(X, Y, V)`, and are continuous functions
of it (Appendix A). -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴]

/-- The canonical auxiliary sequence of a joint law on `𝒳 × 𝒴 × β^m`. -/
def canon {m : ℕ} {β : Type} [Fintype β] (J : ProbDist (𝒳 × 𝒴 × (Fin m → β))) :
    AuxSeq (J.map fun ω => (ω.1, ω.2.1)) where
  Ω := 𝒳 × 𝒴 × (Fin m → β)
  P := J
  X := fun ω => ω.1
  Y := fun ω => ω.2.1
  law := rfl
  m := m
  β := β
  V := fun u ω => ω.2.2 u

/-- The joint law of `(X, Y, V)`. -/
def AuxSeq.joint {μ : ProbDist (𝒳 × 𝒴)} (A : AuxSeq μ) : ProbDist (𝒳 × 𝒴 × (Fin A.m → A.β)) :=
  A.P.map fun ω => (A.X ω, A.Y ω, A.full ω)

section Canon

variable {μ : ProbDist (𝒳 × 𝒴)} (A : AuxSeq μ) (f : 𝒳 → 𝒴 → Bool)

lemma AuxSeq.a_canon (t : Fin A.m) : (canon A.joint).a t = A.a t := by
  have e1 : (canon A.joint).a t = condMutualInfo (A.joint.map fun ω : 𝒳 × 𝒴 × (Fin A.m → A.β) =>
      (ω.1, ω.2.2 t, (ω.2.1, fun u : Fin t => ω.2.2 ⟨u, lt_trans u.2 t.2⟩))) := rfl
  rw [e1]; unfold AuxSeq.joint; rw [map_comp_eq]; rfl

lemma AuxSeq.b_canon (t : Fin A.m) : (canon A.joint).b t = A.b t := by
  have e1 : (canon A.joint).b t = condMutualInfo (A.joint.map fun ω : 𝒳 × 𝒴 × (Fin A.m → A.β) =>
      (ω.2.1, ω.2.2 t, (ω.1, fun u : Fin t => ω.2.2 ⟨u, lt_trans u.2 t.2⟩))) := rfl
  rw [e1]; unfold AuxSeq.joint; rw [map_comp_eq]; rfl

lemma AuxSeq.hY_canon : (canon A.joint).hY f = A.hY f := by
  have e1 : (canon A.joint).hY f = condEntropy (A.joint.map fun ω : 𝒳 × 𝒴 × (Fin A.m → A.β) =>
      (f ω.1 ω.2.1, (ω.2.1, ω.2.2))) := rfl
  rw [e1]; unfold AuxSeq.joint; rw [map_comp_eq]; rfl

lemma AuxSeq.hX_canon : (canon A.joint).hX f = A.hX f := by
  have e1 : (canon A.joint).hX f = condEntropy (A.joint.map fun ω : 𝒳 × 𝒴 × (Fin A.m → A.β) =>
      (f ω.1 ω.2.1, (ω.1, ω.2.2))) := rfl
  rw [e1]; unfold AuxSeq.joint; rw [map_comp_eq]; rfl

lemma AuxSeq.h_canon (c : OutConv) : (canon A.joint).h f c = A.h f c := by
  cases c
  · exact A.hY_canon f
  · show max ((canon A.joint).hY f) ((canon A.joint).hX f) = max (A.hY f) (A.hX f)
    rw [A.hY_canon, A.hX_canon]

lemma AuxSeq.L_canon (c : OutConv) : (canon A.joint).L f c = A.L f c := by
  unfold AuxSeq.L
  rw [A.h_canon f c]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [A.a_canon t, A.b_canon t]

lemma AuxSeq.U_canon (c : OutConv) : (canon A.joint).U f c = A.U f c := by
  unfold AuxSeq.U
  rw [A.h_canon f c]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [A.a_canon t, A.b_canon t]

end Canon

/-- The joint law of the auxiliary sequence of a joint type is the empirical law of `τ`. -/
lemma tauSeq_joint [DecidableEq 𝒳] [DecidableEq 𝒴] {k : ℕ} [NeZero k] {m : ℕ} {β : Type}
    [Fintype β] [DecidableEq β] (τ : Fin k → 𝒳 × 𝒴 × (Fin m → β)) : (tauSeq τ).joint = (unif k).map τ := rfl

/-! ### Continuity in the joint law -/

/-- `F` is a continuous function of the probability vector. -/
def PC {γ : Type} [Fintype γ] (F : ProbDist γ → ℝ) : Prop :=
  ∃ Φ : (γ → ℝ) → ℝ, Continuous Φ ∧ ∀ J, F J = Φ J.pmf

lemma continuous_negPLogP : Continuous negPLogP := by
  have : negPLogP = fun p => Real.negMulLog (max p 0) / Real.log 2 := by
    funext p
    unfold negPLogP log2
    by_cases h : p ≤ 0
    · simp [h, max_eq_right h]
    · push_neg at h
      simp only [not_le.mpr h, if_false, max_eq_left h.le, Real.negMulLog]
      ring
  rw [this]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

section PCLemmas

variable {γ : Type} [Fintype γ]

open Classical in
lemma PC_ent {δ : Type} [Fintype δ] (g : γ → δ) : PC (fun J : ProbDist γ => ent J g) := by
  refine ⟨fun p => ∑ b, negPLogP (∑ a, if g a = b then p a else 0), ?_, fun J => ?_⟩
  · refine continuous_finsetSum _ fun b _ => continuous_negPLogP.comp ?_
    refine continuous_finsetSum _ fun a _ => ?_
    by_cases h : g a = b
    · simp only [h, if_true]; exact continuous_apply a
    · simp only [h, if_false]; exact continuous_const
  · unfold ent shannonEntropy ProbDist.map
    rfl

lemma PC.congr {F G : ProbDist γ → ℝ} (h : ∀ J, F J = G J) (hG : PC G) : PC F := by
  obtain ⟨Φ, hΦ, eG⟩ := hG
  exact ⟨Φ, hΦ, fun J => by rw [h, eG]⟩

lemma PC.add {F G : ProbDist γ → ℝ} (hF : PC F) (hG : PC G) : PC (fun J => F J + G J) := by
  obtain ⟨Φ, hΦ, eF⟩ := hF
  obtain ⟨Ψ, hΨ, eG⟩ := hG
  exact ⟨fun p => Φ p + Ψ p, hΦ.add hΨ, fun J => by beta_reduce; rw [eF, eG]⟩

lemma PC.sub {F G : ProbDist γ → ℝ} (hF : PC F) (hG : PC G) : PC (fun J => F J - G J) := by
  obtain ⟨Φ, hΦ, eF⟩ := hF
  obtain ⟨Ψ, hΨ, eG⟩ := hG
  exact ⟨fun p => Φ p - Ψ p, hΦ.sub hΨ, fun J => by beta_reduce; rw [eF, eG]⟩

lemma PC.pmax {F G : ProbDist γ → ℝ} (hF : PC F) (hG : PC G) : PC (fun J => max (F J) (G J)) := by
  obtain ⟨Φ, hΦ, eF⟩ := hF
  obtain ⟨Ψ, hΨ, eG⟩ := hG
  exact ⟨fun p => max (Φ p) (Ψ p), hΦ.max hΨ, fun J => by beta_reduce; rw [eF, eG]⟩

lemma PC.pmin {F G : ProbDist γ → ℝ} (hF : PC F) (hG : PC G) : PC (fun J => min (F J) (G J)) := by
  obtain ⟨Φ, hΦ, eF⟩ := hF
  obtain ⟨Ψ, hΨ, eG⟩ := hG
  exact ⟨fun p => min (Φ p) (Ψ p), hΦ.min hΨ, fun J => by beta_reduce; rw [eF, eG]⟩

lemma PC.sub_const {F : ProbDist γ → ℝ} (hF : PC F) (r : ℝ) : PC (fun J => F J - r) := by
  obtain ⟨Φ, hΦ, eF⟩ := hF
  exact ⟨fun p => Φ p - r, hΦ.sub continuous_const, fun J => by beta_reduce; rw [eF]⟩

lemma PC.sum {ι : Type} [Fintype ι] {F : ι → ProbDist γ → ℝ} (hF : ∀ i, PC (F i)) :
    PC (fun J => ∑ i, F i J) := by
  choose Φ hΦ eF using hF
  exact ⟨fun p => ∑ i, Φ i p, continuous_finsetSum _ fun i _ => hΦ i,
    fun J => Finset.sum_congr rfl fun i _ => eF i J⟩

/-- Local upper bound from continuity. -/
lemma PC.local {F : ProbDist γ → ℝ} (hF : PC F) (J0 : ProbDist γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ J : ProbDist γ, (∀ a, |J.pmf a - J0.pmf a| < δ) → F J < F J0 + ε := by
  obtain ⟨Φ, hΦ, eF⟩ := hF
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hΦ J0.pmf ε hε
  refine ⟨δ, hδ, fun J hJ => ?_⟩
  have hd : dist J.pmf J0.pmf < δ := by
    rw [dist_pi_lt_iff hδ]
    intro a; rw [Real.dist_eq]; exact hJ a
  have := h J.pmf hd
  rw [Real.dist_eq] at this
  rw [eF, eF]
  linarith [le_abs_self (Φ J.pmf - Φ J0.pmf)]

end PCLemmas

section CostPC

variable {m : ℕ} {β : Type} [Fintype β] (f : 𝒳 → 𝒴 → Bool)

lemma PC_a (t : Fin m) : PC (fun J : ProbDist (𝒳 × 𝒴 × (Fin m → β)) => (canon J).a t) :=
  PC.congr (fun J => condMutualInfo_map J (fun ω => ω.1) (fun ω => ω.2.2 t)
      (fun ω => (ω.2.1, fun u : Fin t => ω.2.2 ⟨u, lt_trans u.2 t.2⟩)))
    ((((PC_ent _).add (PC_ent _)).sub (PC_ent _)).sub (PC_ent _))

lemma PC_b (t : Fin m) : PC (fun J : ProbDist (𝒳 × 𝒴 × (Fin m → β)) => (canon J).b t) :=
  PC.congr (fun J => condMutualInfo_map J (fun ω => ω.2.1) (fun ω => ω.2.2 t)
      (fun ω => (ω.1, fun u : Fin t => ω.2.2 ⟨u, lt_trans u.2 t.2⟩)))
    ((((PC_ent _).add (PC_ent _)).sub (PC_ent _)).sub (PC_ent _))

lemma PC_hY : PC (fun J : ProbDist (𝒳 × 𝒴 × (Fin m → β)) => (canon J).hY f) :=
  PC.congr (fun J => condEntropy_map J (fun ω => f ω.1 ω.2.1) (fun ω => (ω.2.1, ω.2.2)))
    ((PC_ent _).sub (PC_ent _))

lemma PC_hX : PC (fun J : ProbDist (𝒳 × 𝒴 × (Fin m → β)) => (canon J).hX f) :=
  PC.congr (fun J => condEntropy_map J (fun ω => f ω.1 ω.2.1) (fun ω => (ω.1, ω.2.2)))
    ((PC_ent _).sub (PC_ent _))

lemma PC_h (c : OutConv) : PC (fun J : ProbDist (𝒳 × 𝒴 × (Fin m → β)) => (canon J).h f c) := by
  cases c
  · exact PC_hY f
  · exact (PC_hY f).pmax (PC_hX f)

/-- The objective `max{L, U - r}` is a continuous function of the joint law. -/
lemma PC_obj (c : OutConv) (r : ℝ) :
    PC (fun J : ProbDist (𝒳 × 𝒴 × (Fin m → β)) =>
      max ((canon J).L f c) ((canon J).U f c - r)) := by
  unfold AuxSeq.L AuxSeq.U
  exact (((PC_h f c).add (PC.sum fun t => (PC_a t).pmin (PC_b t)))).pmax
    (((PC_h f c).add (PC.sum fun t => (PC_a t).pmax (PC_b t))).sub_const r)

end CostPC

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
