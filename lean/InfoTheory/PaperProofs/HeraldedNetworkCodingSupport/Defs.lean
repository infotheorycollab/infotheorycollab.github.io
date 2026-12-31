import InfoTheory.Core.Entropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Heralded network coding: shared definitions

A *network with demands* `N : Net` has `nv` vertices, `b` edges (pairs `src e`, `dst e`), and `a`
messages; message `i` is seen by the vertex set `sees i`.  With message alphabet `Fin q`, wire
alphabet `Fin D` and an all-party catalyst label `Fin r`:

* the **demand tensor** has one leg per vertex `v`, indexed by the tuples of messages seen at `v`
  (`N.Out q v`), and entry `1` on consistent tuples and `0` elsewhere;
* the **wire tensor** `T_G(D) ⊗ D_V(r)` is `∑_{t, s} ⊗_v e_{(t|∂v, s)}`;
* a **heralded** (entrywise nonnegative) restriction is a family of nonnegative local maps
  `M v : Out v → (∂v → Fin D) → Fin r → ℝ` whose contraction with the wire tensor is exactly the
  demand tensor (`Heralded.eq`); a **signed** restriction over a field `F` drops nonnegativity.

The *Gibbs measure* of a heralded restriction is the law on (messages, wires, catalyst)
proportional to `∏_v M v`; its catalyst-conditional entropy profile on messages and wires is
`Net.profile`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding

/-- A finite undirected network (multigraph, loops allowed but unused) with message demands. -/
structure Net where
  nv : ℕ
  b : ℕ
  a : ℕ
  src : Fin b → Fin nv
  dst : Fin b → Fin nv
  sees : Fin a → Finset (Fin nv)

namespace Net

variable (N : Net)

/-- Edges incident to `v`. -/
def Inc (v : Fin N.nv) : Type := {e : Fin N.b // N.src e = v ∨ N.dst e = v}

instance (v : Fin N.nv) : Fintype (N.Inc v) := by unfold Inc; infer_instance
instance (v : Fin N.nv) : DecidableEq (N.Inc v) := by unfold Inc; infer_instance

/-- Messages seen at `v`. -/
def Seen (v : Fin N.nv) : Type := {i : Fin N.a // v ∈ N.sees i}

instance (v : Fin N.nv) : Fintype (N.Seen v) := by unfold Seen; infer_instance
instance (v : Fin N.nv) : DecidableEq (N.Seen v) := by unfold Seen; infer_instance

/-- Local output alphabet of the demand tensor at `v`: one `q`-ary symbol per message seen. -/
abbrev Out (q : ℕ) (v : Fin N.nv) : Type := N.Seen v → Fin q

/-- A tuple of local outputs is consistent if it comes from one global message assignment. -/
def Consistent (q : ℕ) (x : ∀ v, N.Out q v) : Prop :=
  ∃ m : Fin N.a → Fin q, ∀ v (i : N.Seen v), x v i = m i.1

/-- The demand tensor: `1` on consistent tuples, `0` elsewhere. -/
noncomputable def demand (q : ℕ) (x : ∀ v, N.Out q v) : ℝ := by
  classical exact if N.Consistent q x then 1 else 0

/-- Local view of a global message assignment. -/
def restrictMsg {q : ℕ} (m : Fin N.a → Fin q) (v : Fin N.nv) : N.Out q v := fun i => m i.1

/-- Local view of a global wire assignment. -/
def localIn {D : ℕ} (t : Fin N.b → Fin D) (v : Fin N.nv) : N.Inc v → Fin D := fun e => t e.1

/-- A heralded (entrywise nonnegative) restriction
`demand(q) ≤₊ T_G(D) ⊗ D_V(r)`. -/
structure Heralded (q D r : ℕ) where
  M : ∀ v : Fin N.nv, N.Out q v → (N.Inc v → Fin D) → Fin r → ℝ
  nonneg : ∀ v x t s, 0 ≤ M v x t s
  eq : ∀ x : (∀ v, N.Out q v),
    N.demand q x = ∑ t : Fin N.b → Fin D, ∑ s : Fin r, ∏ v, M v (x v) (N.localIn t v) s

/-- A heralded restriction with 0/1 local maps. -/
def ZeroOneHeralded {q D r : ℕ} (H : N.Heralded q D r) : Prop :=
  ∀ v x t s, H.M v x t s = 0 ∨ H.M v x t s = 1

/-- A signed restriction over a field `F`. -/
structure Signed (F : Type*) [Field F] (q D r : ℕ) where
  M : ∀ v : Fin N.nv, N.Out q v → (N.Inc v → Fin D) → Fin r → F
  eq : ∀ x : (∀ v, N.Out q v),
    (by classical exact if N.Consistent q x then (1 : F) else 0) =
      ∑ t : Fin N.b → Fin D, ∑ s : Fin r, ∏ v, M v (x v) (N.localIn t v) s

/-- Catalyst-free coset heralding: for some finite abelian group structure on the wire alphabet,
every marginal potential `g_v(t) = ∑_x M_v(x, t)` is a nonnegative multiple of the indicator of a
coset of a subgroup of `(∂v → G)`. -/
def CosetHeralded {q D : ℕ} (H : N.Heralded q D 1) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (φ : Fin D ≃ G),
    ∀ v : Fin N.nv, ∃ (c : ℝ) (K : AddSubgroup (N.Inc v → G)) (g : N.Inc v → G),
      0 ≤ c ∧ ∀ t : N.Inc v → Fin D,
        ∑ x : N.Out q v, H.M v x t 0 =
          c * (by classical exact if (fun e => φ (t e)) - g ∈ K then 1 else 0)

/-! ### Coordinates of the entropy profile -/

/-- Profile coordinate of message `i`. -/
def msgIdx (i : Fin N.a) : Fin (N.a + N.b) := Fin.castAdd N.b i
/-- Profile coordinate of edge `e`. -/
def edgeIdx (e : Fin N.b) : Fin (N.a + N.b) := Fin.natAdd N.a e

/-- Messages seen in `V₁`, together with the edges having both ends in `V₁`. -/
def sideSet (V₁ : Finset (Fin N.nv)) : Finset (Fin (N.a + N.b)) :=
  (univ.filter (fun i => ∃ v ∈ V₁, v ∈ N.sees i)).image N.msgIdx ∪
    (univ.filter (fun e => N.src e ∈ V₁ ∧ N.dst e ∈ V₁)).image N.edgeIdx

/-- Edges with exactly one end in `V₁`. -/
def cutSet (V₁ : Finset (Fin N.nv)) : Finset (Fin (N.a + N.b)) :=
  (univ.filter (fun e => ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁))).image N.edgeIdx

/-- The edges incident to `v` (its star). -/
def star (v : Fin N.nv) : Finset (Fin (N.a + N.b)) :=
  (univ.filter (fun e => N.src e = v ∨ N.dst e = v)).image N.edgeIdx

def allMsgs : Finset (Fin (N.a + N.b)) := univ.image N.msgIdx
def allEdges : Finset (Fin (N.a + N.b)) := univ.image N.edgeIdx

/-- The properties of the catalyst-conditional entropy profile of a heralded restriction
(Gibbs–Markov principle): a polymatroid with wire caps, message caps, a lower bound on the joint
message entropy, and the Markov equality across every vertex bipartition. -/
structure ProfileProps (q D r : ℕ) (h : Finset (Fin (N.a + N.b)) → ℝ) : Prop where
  poly : IsPolymatroid (N.a + N.b) h
  edgeCap : ∀ e, h {N.edgeIdx e} ≤ log2 D
  msgCap : ∀ i, h {N.msgIdx i} ≤ log2 q
  msgJoint : (N.a : ℝ) * log2 q - log2 r ≤ h N.allMsgs
  markov : ∀ V₁ : Finset (Fin N.nv),
    h (N.sideSet V₁ ∪ N.cutSet V₁) + h (N.sideSet V₁ᶜ ∪ N.cutSet V₁) = h univ + h (N.cutSet V₁)

/-- The Bethe (design-rate) inequality for the wire variables. -/
def Bethe (h : Finset (Fin (N.a + N.b)) → ℝ) : Prop :=
  ∑ v : Fin N.nv, h (N.star v) ≤ h N.allEdges + ∑ e : Fin N.b, h {N.edgeIdx e}

/-- The Bethe gap `Γ = ∑_v H(t_∂v) - H(t) - ∑_e H(t_e)`; on `K_{2,m}` it equals
`I(T₀;T₁) - ∑_j I(t_{0j};t_{1j})`. -/
noncomputable def gap (h : Finset (Fin (N.a + N.b)) → ℝ) : ℝ :=
  ∑ v : Fin N.nv, h (N.star v) - h N.allEdges - ∑ e : Fin N.b, h {N.edgeIdx e}

/-! ### Rates -/

/-- `R` is an achievable heralded rate: for every `ε > 0` some heralded restriction has
`log q ≥ (R - ε) log D` with catalyst `log r ≤ ε log D`. -/
def HeraldedAchievable (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q D r : ℕ, 2 ≤ D ∧ 1 ≤ r ∧ Nonempty (N.Heralded q D r) ∧
    (R - ε) * log2 D ≤ log2 q ∧ log2 r ≤ ε * log2 D

/-- Achievable rate for catalyst-free coset-heralded restrictions. -/
def CosetAchievable (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q D : ℕ, 2 ≤ D ∧ (∃ H : N.Heralded q D 1, N.CosetHeralded H) ∧
    (R - ε) * log2 D ≤ log2 q

/-- Achievable rate for signed restrictions over `F`. -/
def SignedAchievable (F : Type*) [Field F] (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q D r : ℕ, 2 ≤ D ∧ 1 ≤ r ∧ Nonempty (N.Signed F q D r) ∧
    (R - ε) * log2 D ≤ log2 q ∧ log2 r ≤ ε * log2 D

/-! ### The Gibbs measure and its entropy profile -/

section Gibbs

variable {N} {q D r : ℕ}

/-- Sample space: messages, wires, catalyst. -/
abbrev Omega (N : Net) (q D r : ℕ) : Type := (Fin N.a → Fin q) × (Fin N.b → Fin D) × Fin r

/-- Unnormalized Gibbs weight `∏_v M_v`. -/
noncomputable def weight (H : N.Heralded q D r) (ω : Omega N q D r) : ℝ :=
  ∏ v, H.M v (N.restrictMsg ω.1 v) (N.localIn ω.2.1 v) ω.2.2

theorem demand_restrictMsg (m : Fin N.a → Fin q) :
    N.demand q (fun v => N.restrictMsg m v) = 1 := by
  classical
  unfold demand
  simp only [ite_eq_left_iff]; intro hc; exact absurd ⟨m, fun v i => rfl⟩ hc

theorem sum_weight (H : N.Heralded q D r) :
    ∑ ω : Omega N q D r, weight H ω = (q : ℝ) ^ N.a := by
  classical
  rw [Fintype.sum_prod_type]
  have : ∀ m : Fin N.a → Fin q, ∑ y : (Fin N.b → Fin D) × Fin r, weight H (m, y) = 1 := by
    intro m
    rw [Fintype.sum_prod_type, ← demand_restrictMsg (N := N) m, H.eq]
    rfl
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow]

/-- The Gibbs measure on the sample space. -/
noncomputable def gibbsOmega (H : N.Heralded q D r) (hq : 0 < q) : ProbDist (Omega N q D r) where
  pmf ω := weight H ω / (q : ℝ) ^ N.a
  nonneg ω := div_nonneg (Finset.prod_nonneg fun v _ => H.nonneg _ _ _ _) (by positivity)
  sum_one := by
    rw [← Finset.sum_div, sum_weight]
    exact div_self (pow_ne_zero _ (by exact_mod_cast hq.ne'))

/-- Common alphabet for the coordinate encoding. -/
abbrev Kal (q D r : ℕ) : ℕ := q + D + r

/-- Encoding of a sample as a vector of `a + b + 1` symbols (messages, wires, catalyst). -/
def enc (ω : Omega N q D r) : Fin (N.a + N.b + 1) → Fin (Kal q D r) :=
  Fin.lastCases (Fin.castLE (by unfold Kal; omega) ω.2.2)
    (Fin.addCases (fun i => Fin.castLE (by unfold Kal; omega) (ω.1 i))
      (fun e => Fin.castLE (by unfold Kal; omega) (ω.2.1 e)))

/-- The Gibbs law of the encoded coordinates. -/
noncomputable def gibbsDist (H : N.Heralded q D r) (hq : 0 < q) :
    ProbDist (Fin (N.a + N.b + 1) → Fin (Kal q D r)) :=
  (gibbsOmega H hq).map enc

/-- Catalyst-conditional entropy profile `X ↦ H(X | S)` on messages and wires. -/
noncomputable def profile (H : N.Heralded q D r) (hq : 0 < q)
    (X : Finset (Fin (N.a + N.b))) : ℝ :=
  subsetEntropyVec (gibbsDist H hq) (X.map Fin.castSuccEmb ∪ {Fin.last _}) -
    subsetEntropyVec (gibbsDist H hq) {Fin.last _}

end Gibbs

end Net

/-! ### The networks of the paper -/

/-- `K_{2,3}` with the Okamura–Seymour demands `E₀₁ ⊗ K₃`.
Vertices: hubs `0, 1`; middle `2, 3, 4`.  Edges `t02 t03 t04 t12 t13 t14`.
Messages `A` (hubs), `B` (2,3), `C` (2,4), `E` (3,4). -/
abbrev K23 : Net where
  nv := 5
  b := 6
  a := 4
  src := ![0, 0, 0, 1, 1, 1]
  dst := ![2, 3, 4, 2, 3, 4]
  sees := ![{0, 1}, {2, 3}, {2, 4}, {3, 4}]

/-- `K_{2,m}`: hubs `0, 1`, middle vertices `2, …, m+1`; edge `j < m` joins hub `0` to `j+2`,
edge `m + j` joins hub `1` to `j+2`. -/
def k2mSrc (m : ℕ) (e : Fin (2 * m)) : Fin (m + 2) :=
  if e.val < m then 0 else 1

def k2mDst (m : ℕ) (e : Fin (2 * m)) : Fin (m + 2) :=
  ⟨(e.val % m) + 2, by have := e.isLt; have : e.val % m < m := Nat.mod_lt _ (by omega); omega⟩

/-- `Q_m = E₀₁^{⊗(m-2)} ⊗ D_J(q²)`: messages `0..m-3` private to the hubs, messages `m-2, m-1`
(the two halves of the common label) seen by every middle vertex. -/
abbrev QNet (m : ℕ) : Net where
  nv := m + 2
  b := 2 * m
  a := m
  src := k2mSrc m
  dst := k2mDst m
  sees := fun i => if i.val + 2 < m then {0, 1} else univ.filter (fun v => 2 ≤ v.val)

/-- `H_m = E₀₁^{⊗(m-1)} ⊗ D_V(q)`: messages `0..m-2` private to the hubs, message `m-1` seen by
every vertex. -/
abbrev HNet (m : ℕ) : Net where
  nv := m + 2
  b := 2 * m
  a := m
  src := k2mSrc m
  dst := k2mDst m
  sees := fun i => if i.val + 1 < m then {0, 1} else univ

/-- The triangle with one all-party (GHZ) message. -/
abbrev Tri : Net where
  nv := 3
  b := 3
  a := 1
  src := ![0, 1, 2]
  dst := ![1, 2, 0]
  sees := fun _ => univ

end InfoTheory.PaperProofs.HeraldedNetworkCoding
