import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.GenieMean

open Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

structure LocalStrategy (X : Type*) (T N : ℕ) where
  encode : (t : Fin N) → X → (Fin t.val → Option Bool) → Bool
  decode : X → (Fin N → Option Bool) → (Fin T → Bool)

/-- Independent private tapes and a schedule fixed before any tapes or channel
outputs are observed. The tapes are indexed by finite sets of deterministic
reaction tables when the input types are those of the complete binary tree. -/
structure PrivateSimulation (X Y : Type*) (T N : ℕ) where
  schedule : Fin N → Bool
  aliceTapes : ℕ
  bobTapes : ℕ
  aliceLaw : ProbDist (Fin aliceTapes)
  bobLaw : ProbDist (Fin bobTapes)
  alice : Fin aliceTapes → LocalStrategy X T N
  bob : Fin bobTapes → LocalStrategy Y T N

def PrivateSimulation.fixed {X Y : Type*} {T N : ℕ} (s : PrivateSimulation X Y T N)
    (a : Fin s.aliceTapes) (b : Fin s.bobTapes) : OrderedStrategy X Y T N where
  schedule := s.schedule
  alice := (s.alice a).encode
  bob := (s.bob b).encode
  decodeAlice := (s.alice a).decode
  decodeBob := (s.bob b).decode

noncomputable def PrivateSimulation.error {X Y : Type*} {T N : ℕ}
    (s : PrivateSimulation X Y T N) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (p : AlternatingProtocol X Y T) (x : X) (y : Y) : ℝ := by
  classical
  let z := p.transcript x y
  exact ∑ a : Fin s.aliceTapes, ∑ b : Fin s.bobTapes, s.aliceLaw.pmf a * s.bobLaw.pmf b *
    maskExpect ε hε hε' (fun e => if (s.fixed a b).outputs x y e = (z, z) then 0 else 1)

def PrivateSimulation.Succeeds {X Y : Type*} {T N : ℕ}
    (s : PrivateSimulation X Y T N) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (p : AlternatingProtocol X Y T) (δ : ℝ) : Prop :=
  ∀ x y, s.error ε hε hε' p x y ≤ δ

def encodeAliceTable {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) : TreeInput T 0 := fun t => p.alice t.val x

def encodeBobTable {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (y : Y) : TreeInput T 1 := fun t => p.bob t.val y

private theorem tree_prefix {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T) (x : X) (y : Y)
    (k : ℕ) (hk : k ≤ T) :
    (treeProtocol T).prefix (encodeAliceTable p x) (encodeBobTable p y) k hk = p.prefix x y k hk := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [AlternatingProtocol.prefix, AlternatingProtocol.prefix, ih]
    by_cases h : k % 2 = 0
    · simp [h, treeProtocol, encodeAliceTable]
    · have h' : k % 2 = 1 := by omega
      simp [h, h', treeProtocol, encodeBobTable]

theorem tree_transcript {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T) (x : X) (y : Y) :
    (treeProtocol T).transcript (encodeAliceTable p x) (encodeBobTable p y) = p.transcript x y :=
  tree_prefix p x y T le_rfl

def AgreesAt (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (T N : ℕ) (δ : ℝ) : Prop :=
  ∃ s : PrivateSimulation (TreeInput T 0) (TreeInput T 1) T N,
    s.Succeeds ε hε hε' (treeProtocol T) δ

def PrivateAchievable (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (R : ℝ) : Prop :=
  R ∈ Ioc 0 1 ∧ ∀ δ > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
    ∃ N : ℕ, (N : ℝ) ≤ T / R ∧ AgreesAt ε hε hε' T N δ

noncomputable def privateCapacity (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :=
  sSup (insert 0 {R | PrivateAchievable ε hε hε' R})

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
