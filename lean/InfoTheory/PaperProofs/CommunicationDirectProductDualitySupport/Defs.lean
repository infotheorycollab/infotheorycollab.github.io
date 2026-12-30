import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.RV

/-! Definitions for Theorem 1: auxiliary sequences and their costs (`a_t`, `b_t`, `h`, `L`, `U`),
the variational exponent `E_f(r)`, public-coin protocols and the optimal worst-case success
probability `p_k(C)`.

* An auxiliary sequence `V = (V_1, …, V_m)` jointly distributed with `(X, Y) ~ μ` is realized on a
  finite sample space; all components take values in one finite alphabet `β` (no loss of
  generality: a finite family of finite alphabets embeds in one). Costs are the Core
  `condMutualInfo`/`condEntropy` of the joint laws, so they depend only on the law of `(X, Y, V)`.
* A deterministic protocol is a binary tree whose internal nodes are Alice nodes (a bit function
  of `x^k`) or Bob nodes (a bit function of `y^k`); a leaf carries Alice's and Bob's local outputs.
  A public-coin protocol is a finite public seed with a law and one tree of depth `≤ C` per seed
  (the paper's finite-seed representation). -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

/-- Output conventions of Theorem 1: `Bob-only` (one-sided) and `Both-local` (two-sided). -/
inductive OutConv where
  | bobOnly
  | bothLocal
  deriving DecidableEq

/-- A finite auxiliary sequence jointly distributed with `(X, Y) ~ μ`. -/
structure AuxSeq {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] (μ : ProbDist (𝒳 × 𝒴)) where
  Ω : Type
  [instΩ : Fintype Ω]
  P : ProbDist Ω
  X : Ω → 𝒳
  Y : Ω → 𝒴
  law : P.map (fun ω => (X ω, Y ω)) = μ
  m : ℕ
  β : Type
  [instβ : Fintype β]
  V : Fin m → Ω → β

attribute [instance] AuxSeq.instΩ AuxSeq.instβ

namespace AuxSeq

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {μ : ProbDist (𝒳 × 𝒴)} (A : AuxSeq μ)

/-- The prefix `V_{<t} = (V_1, …, V_{t-1})`. -/
def pre (t : Fin A.m) : A.Ω → (Fin t → A.β) := fun ω u => A.V ⟨u, lt_trans u.2 t.2⟩ ω

/-- The whole sequence `V`. -/
def full : A.Ω → (Fin A.m → A.β) := fun ω u => A.V u ω

/-- `a_t = I(X; V_t | Y, V_{<t})`. -/
def a (t : Fin A.m) : ℝ := condMutualInfo (A.P.map fun ω => (A.X ω, A.V t ω, (A.Y ω, A.pre t ω)))

/-- `b_t = I(Y; V_t | X, V_{<t})`. -/
def b (t : Fin A.m) : ℝ := condMutualInfo (A.P.map fun ω => (A.Y ω, A.V t ω, (A.X ω, A.pre t ω)))

/-- `H(F | Y, V)`. -/
def hY (f : 𝒳 → 𝒴 → Bool) : ℝ :=
  condEntropy (A.P.map fun ω => (f (A.X ω) (A.Y ω), (A.Y ω, A.full ω)))

/-- `H(F | X, V)`. -/
def hX (f : 𝒳 → 𝒴 → Bool) : ℝ :=
  condEntropy (A.P.map fun ω => (f (A.X ω) (A.Y ω), (A.X ω, A.full ω)))

/-- Terminal output entropy `h` (`eq:h-def`). -/
def h (f : 𝒳 → 𝒴 → Bool) : OutConv → ℝ
  | .bobOnly => A.hY f
  | .bothLocal => max (A.hY f) (A.hX f)

/-- `L(μ, V) = h + ∑_t min(a_t, b_t)`. -/
def L (f : 𝒳 → 𝒴 → Bool) (c : OutConv) : ℝ := A.h f c + ∑ t, min (A.a t) (A.b t)

/-- `U(μ, V) = h + ∑_t max(a_t, b_t)`. -/
def U (f : 𝒳 → 𝒴 → Bool) (c : OutConv) : ℝ := A.h f c + ∑ t, max (A.a t) (A.b t)

end AuxSeq

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴]

/-- The variational exponent `E_f(r) = sup_μ inf_V max{L(μ,V), U(μ,V) - r}` (`eq:Ef-def`). -/
def Ef (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (r : ℝ) : ℝ :=
  sSup (Set.range fun μ : ProbDist (𝒳 × 𝒴) =>
    sInf (Set.range fun A : AuxSeq μ => max (A.L f c) (A.U f c - r)))

/-- Deterministic two-party protocol trees. -/
inductive DTree (α β Z : Type) where
  | leaf (zA : α → Z) (zB : β → Z)
  | alice (msg : α → Bool) (next : Bool → DTree α β Z)
  | bob (msg : β → Bool) (next : Bool → DTree α β Z)

namespace DTree

variable {α β Z : Type}

/-- Depth = worst-case number of communicated bits. -/
def depth : DTree α β Z → ℕ
  | leaf _ _ => 0
  | alice _ next => max (next false).depth (next true).depth + 1
  | bob _ next => max (next false).depth (next true).depth + 1

/-- Outputs `(ẑ_A, ẑ_B)` at the leaf reached on input `(x, y)`. -/
def run (x : α) (y : β) : DTree α β Z → Z × Z
  | leaf zA zB => (zA x, zB y)
  | alice msg next => (next (msg x)).run x y
  | bob msg next => (next (msg y)).run x y

end DTree

/-- Success of a tree on `(x, y)` with target `z` under an output convention. -/
def Succeeds {α β Z : Type} (c : OutConv) (T : DTree α β Z) (x : α) (y : β) (z : Z) : Prop :=
  match c with
  | .bobOnly => (T.run x y).2 = z
  | .bothLocal => (T.run x y).1 = z ∧ (T.run x y).2 = z

/-- A public-coin protocol of worst-case communication at most `C` bits: a finite public seed with
law `law` and a deterministic tree of depth `≤ C` for each seed value. -/
structure PCProtocol (α β Z : Type) (C : ℕ) where
  s : ℕ
  law : ProbDist (Fin s)
  tree : Fin s → DTree α β Z
  depth_le : ∀ i, (tree i).depth ≤ C

/-- Success probability of a public-coin protocol on `(x, y)` with target `z`. -/
def PCProtocol.succProb {α β Z : Type} {C : ℕ} (c : OutConv) (pc : PCProtocol α β Z C)
    (x : α) (y : β) (z : Z) : ℝ := by
  classical
  exact ∑ i, if Succeeds c (pc.tree i) x y z then pc.law.pmf i else 0

/-- `f^k(x^k, y^k)`. -/
def fk (f : 𝒳 → 𝒴 → Bool) {k : ℕ} (x : Fin k → 𝒳) (y : Fin k → 𝒴) : Fin k → Bool :=
  fun i => f (x i) (y i)

/-- Optimal worst-case success probability `p_k(C)` (`eq:pk-def`). -/
def pk (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (k C : ℕ) : ℝ :=
  sSup (Set.range fun pc : PCProtocol (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Bool) C =>
    ⨅ xy : (Fin k → 𝒳) × (Fin k → 𝒴), pc.succProb c xy.1 xy.2 (fk f xy.1 xy.2))

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
