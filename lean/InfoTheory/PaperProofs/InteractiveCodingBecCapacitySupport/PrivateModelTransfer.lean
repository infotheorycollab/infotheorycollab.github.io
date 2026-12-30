import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.PrivateCapacity

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

def OrderedStrategy.pullback {A B X Y : Type*} {T N : ℕ}
    (p : OrderedStrategy A B T N) (f : X → A) (g : Y → B) : OrderedStrategy X Y T N where
  schedule := p.schedule
  alice t x := p.alice t (f x)
  bob t y := p.bob t (g y)
  decodeAlice x := p.decodeAlice (f x)
  decodeBob y := p.decodeBob (g y)

@[simp] theorem OrderedStrategy.run_pullback {A B X Y : Type*} {T N : ℕ}
    (p : OrderedStrategy A B T N) (f : X → A) (g : Y → B) (x : X) (y : Y)
    (e : Fin N → Bool) (k : ℕ) (hk : k ≤ N) :
    (p.pullback f g).run x y e k hk = p.run (f x) (g y) e k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [OrderedStrategy.run, OrderedStrategy.run, ih]
    rfl

@[simp] theorem OrderedStrategy.outputs_pullback {A B X Y : Type*} {T N : ℕ}
    (p : OrderedStrategy A B T N) (f : X → A) (g : Y → B) (x : X) (y : Y) (e : Fin N → Bool) :
    (p.pullback f g).outputs x y e = p.outputs (f x) (g y) e := by
  unfold OrderedStrategy.outputs
  rw [run_pullback]
  rfl

def LocalStrategy.pullback {A X : Type*} {T N : ℕ} (p : LocalStrategy A T N)
    (f : X → A) : LocalStrategy X T N where
  encode t x := p.encode t (f x)
  decode x := p.decode (f x)

def PrivateSimulation.pullback {A B X Y : Type*} {T N : ℕ}
    (p : PrivateSimulation A B T N) (f : X → A) (g : Y → B) : PrivateSimulation X Y T N where
  schedule := p.schedule
  aliceTapes := p.aliceTapes
  bobTapes := p.bobTapes
  aliceLaw := p.aliceLaw
  bobLaw := p.bobLaw
  alice r := (p.alice r).pullback f
  bob r := (p.bob r).pullback g

@[simp] theorem PrivateSimulation.fixed_pullback {A B X Y : Type*} {T N : ℕ}
    (p : PrivateSimulation A B T N) (f : X → A) (g : Y → B)
    (a : Fin p.aliceTapes) (b : Fin p.bobTapes) :
    (p.pullback f g).fixed a b = (p.fixed a b).pullback f g := rfl

theorem tree_simulation {X Y : Type*} {T N : ℕ} {ε δ : ℝ} {hε : 0 ≤ ε} {hε' : ε ≤ 1}
    (p : AlternatingProtocol X Y T) (h : AgreesAt ε hε hε' T N δ) :
    ∃ s : PrivateSimulation X Y T N, s.Succeeds ε hε hε' p δ := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.pullback (encodeAliceTable p) (encodeBobTable p), fun x y => ?_⟩
  have hxy := hs (encodeAliceTable p x) (encodeBobTable p y)
  have hf (a : Fin s.aliceTapes) (b : Fin s.bobTapes) (e : Fin N → Bool) :
      ((s.pullback (encodeAliceTable p) (encodeBobTable p)).fixed a b).outputs x y e =
        (s.fixed a b).outputs (encodeAliceTable p x) (encodeBobTable p y) e := by
    rw [PrivateSimulation.fixed_pullback, OrderedStrategy.outputs_pullback]
  unfold PrivateSimulation.error at hxy
  simp_rw [tree_transcript] at hxy
  change (∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes, s.aliceLaw.pmf a * s.bobLaw.pmf b *
    maskExpect ε hε hε' (fun e =>
      if ((s.pullback (encodeAliceTable p) (encodeBobTable p)).fixed a b).outputs x y e =
        (p.transcript x y, p.transcript x y) then 0 else 1)) ≤ δ
  simp_rw [hf]
  exact hxy

theorem privateAchievable_iff {ε R : ℝ} {hε : 0 ≤ ε} {hε' : ε ≤ 1} :
    PrivateAchievable ε hε hε' R ↔
      R ∈ Set.Ioc 0 1 ∧ ∀ δ > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
        ∀ (X Y : Type) (p : AlternatingProtocol X Y T),
          ∃ N : ℕ, (N : ℝ) ≤ T / R ∧
            ∃ s : PrivateSimulation X Y T N, s.Succeeds ε hε hε' p δ := by
  constructor
  · rintro ⟨hR, achieve⟩
    refine ⟨hR, fun δ hδ => ?_⟩
    obtain ⟨T₀, hT₀⟩ := achieve δ hδ
    refine ⟨T₀, fun T hT X Y p => ?_⟩
    obtain ⟨N, hN, hcode⟩ := hT₀ T hT
    exact ⟨N, hN, tree_simulation p hcode⟩
  · rintro ⟨hR, achieve⟩
    refine ⟨hR, fun δ hδ => ?_⟩
    obtain ⟨T₀, hT₀⟩ := achieve δ hδ
    exact ⟨T₀, fun T hT => hT₀ T hT _ _ (treeProtocol T)⟩

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
