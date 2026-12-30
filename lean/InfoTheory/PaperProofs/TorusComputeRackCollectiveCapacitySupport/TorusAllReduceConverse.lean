import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.AllReduceConverse
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusNetwork
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Torus Sub-Torus All-Reduce Operational Model and Super-Node Contraction Converse

Defines the operational model of Definition 2(iii) (`def:feas`) for a sub-torus All-Reduce
session on a nonempty axis subset `S ⊆ [d]` over a finite abelian group `(G, *)` (`|G| ≥ 2`),
and proves the exact per-subset converse (eq. (10)) of Theorems 2 and 3:
for every nonempty `J ⊆ [d]`,
  `2 (M_{J ∩ S} - 1) / M_S * R ≤ (1 / N) ∑_{l ∈ L_J} f_l`,
by contracting all axes outside `J ∩ S` into `M_{J ∩ S}` super-nodes, lifting all intra-super-node
inputs other than the local partial sum into the protocol randomness `(R, W)`, and applying
Theorem 1 (`allreduce_fixed_budget_converse`).
-/

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-! ### 1. Operational Torus Sub-Torus All-Reduce Protocol (Definition 2(iii)) -/

/-- The `S`-fiber containing vertex `v`: all vertices agreeing with `v` on axes outside `S`. -/
def torusFiber {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (S : Finset (Fin d)) (v : TorusVertex m) : Finset (TorusVertex m) :=
  Finset.univ.filter fun u : TorusVertex m => ∀ r, r ∉ S → u r = v r

/-- Exact `S`-fiber product at vertex `v` for `L` parallel instances in a finite abelian group `G`. -/
def fiberProd {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (S : Finset (Fin d)) {G : Type*} [CommGroup G] {L : ℕ}
    (x : TorusVertex m → (Fin L → G)) (v : TorusVertex m) (j : Fin L) : G :=
  ∏ u ∈ torusFiber m S v, x u j

/-- Recursively execute step `t` of a torus fiber protocol from its schedule and encoders. -/
def torusRunMsg {d : ℕ} {m : Fin d → ℕ} {G R : Type*} {L Tsteps : ℕ}
    (sched : Fin Tsteps → TorusVertex m × TorusVertex m)
    {Msg : Fin Tsteps → Type}
    (enc : (t : Fin Tsteps) → (Fin L → G) →
      ((s : { s : Fin Tsteps // s.val < t.val ∧ (sched s).2 = (sched t).1 }) → Msg s.1) → R → Msg t)
    (x : TorusVertex m → (Fin L → G)) (r : R) (t : Fin Tsteps) : Msg t :=
  enc t (x (sched t).1) (fun s => torusRunMsg sched enc x r s.1) r
termination_by t.val
decreasing_by exact s.2.1

/-- An `L`-instance `S`-fiber interactive All-Reduce protocol on the `d`-dimensional torus
    with arbitrary randomness probability space `(R, μR)`, arbitrary discrete message alphabets
    `Msg t`, and per-step bit accounting `bitCode t` (covering both fixed per-step bit budgets
    and expected lengths of self-delimiting uniquely decodable / prefix-free binary codes). -/
structure TorusFiberProtocol {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (S : Finset (Fin d)) (G : Type*) [CommGroup G] [Fintype G] (L : ℕ) where
  R : Type
  [rMeas : MeasurableSpace R]
  μR : MeasureTheory.Measure R
  [rProb : MeasureTheory.IsProbabilityMeasure μR]
  Tsteps : ℕ
  sched : Fin Tsteps → TorusVertex m × TorusVertex m
  sched_mem : ∀ t, sched t ∈ torusLinks m
  Msg : Fin Tsteps → Type
  [msgDecEq : ∀ t, DecidableEq (Msg t)]
  bitCode : (t : Fin Tsteps) → StepBitCode (Msg t)
  enc : (t : Fin Tsteps) → (Fin L → G) →
    ((s : { s : Fin Tsteps // s.val < t.val ∧ (sched s).2 = (sched t).1 }) → Msg s.1) → R → Msg t
  dec : (v : TorusVertex m) → (Fin L → G) →
    ((s : { s : Fin Tsteps // (sched s).2 = v }) → Msg s.1) → R → (Fin L → G)
  dec_meas : ∀ (v : TorusVertex m) (x : TorusVertex m → (Fin L → G)),
    MeasurableSet { r : R |
      dec v (x v) (fun s => torusRunMsg sched enc x r s.1) r = fiberProd m S x v }
  stepBits_meas : ∀ (t : Fin Tsteps) (x : TorusVertex m → (Fin L → G)),
    Measurable (fun r : R => (bitCode t).bitVal (torusRunMsg sched enc x r t))
  stepBits_integrable : ∀ (t : Fin Tsteps),
    letI : Nonempty G := ⟨1⟩
    letI : Nonempty (Fin L → G) := ⟨fun _ => 1⟩
    MeasureTheory.Integrable
      (fun r : R => (bitCode t).stepBitsAt
        (ProbDist.uniform : ProbDist (TorusVertex m → (Fin L → G)))
        (fun x => torusRunMsg sched enc x r t)) μR

attribute [instance] TorusFiberProtocol.rMeas
attribute [instance] TorusFiberProtocol.rProb
attribute [instance] TorusFiberProtocol.msgDecEq

namespace TorusFiberProtocol

variable {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
  {S : Finset (Fin d)} {G : Type*} [CommGroup G] [Fintype G] {L : ℕ}

/-- Recursively execute step `t` of a torus fiber protocol. -/
def runMsg (P : TorusFiberProtocol m S G L) (x : TorusVertex m → (Fin L → G)) (r : P.R)
    (t : Fin P.Tsteps) : P.Msg t :=
  torusRunMsg P.sched P.enc x r t

/-- Decoded output of vertex `v`. -/
def decoded (P : TorusFiberProtocol m S G L) (v : TorusVertex m)
    (x : TorusVertex m → (Fin L → G)) (r : P.R) : Fin L → G :=
  P.dec v (x v) (fun s => P.runMsg x r s.1) r

/-- Per-realization decoding error probability of vertex `v` given `R = r`. -/
noncomputable def errProbAt (P : TorusFiberProtocol m S G L) (v : TorusVertex m) (r : P.R) : ℝ := by
  classical
  letI : Nonempty G := ⟨1⟩
  letI : Nonempty (Fin L → G) := ⟨fun _ => 1⟩
  let U : ProbDist (TorusVertex m → (Fin L → G)) := ProbDist.uniform
  exact ∑ x : TorusVertex m → (Fin L → G),
    if P.decoded v x r = fiberProd m S x v then 0 else U.pmf x

/-- Overall decoding error probability of vertex `v` under uniform i.i.d. inputs and randomness `P.μR`. -/
noncomputable def errProb (P : TorusFiberProtocol m S G L) (v : TorusVertex m) : ℝ :=
  ∫ r, P.errProbAt v r ∂P.μR

/-- Per-realization expected bit cost of step `t` given `R = r`. -/
noncomputable def stepBitsAt (P : TorusFiberProtocol m S G L) (t : Fin P.Tsteps) (r : P.R) : ℝ :=
  letI : Nonempty G := ⟨1⟩
  letI : Nonempty (Fin L → G) := ⟨fun _ => 1⟩
  (P.bitCode t).stepBitsAt (ProbDist.uniform : ProbDist (TorusVertex m → (Fin L → G)))
    (fun x => P.runMsg x r t)

/-- Total expected bits allocated to directed link `l` in protocol `P` (covering both fixed
    per-step budgets and expected prefix-free / uniquely decodable codeword lengths). -/
noncomputable def linkBits (P : TorusFiberProtocol m S G L) (l : TorusVertex m × TorusVertex m) : ℝ :=
  ∑ t : Fin P.Tsteps, if P.sched t = l then ∫ r, P.stepBitsAt t r ∂P.μR else 0

end TorusFiberProtocol

/-- **Operational Feasibility of an All-Reduce Session (Definition 2(iii)):**
    There exist sequences `T_n → ∞`, `ε_n → 0`, `η_n → 0` and `L_n`-instance `S`-fiber protocols
    (`L_n = ⌊T_n * R / log₂ |G|⌋`) with per-node error `≤ ε_n` and per-link bit budget
    `≤ T_n * (f l + η_n)` on every link `l ∈ torusLinks m`. -/
def TorusAllReduceFeasible {d : ℕ} (m : Fin d → ℕ) [∀ r, NeZero (m r)]
    (S : Finset (Fin d)) (G : Type*) [CommGroup G] [Fintype G]
    (R : ℝ) (f : TorusVertex m × TorusVertex m → ℝ) : Prop :=
  ∃ (T : ℕ → ℕ) (ε η : ℕ → ℝ),
    Tendsto (fun n => (T n : ℝ)) atTop atTop ∧
    Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n ∧ ε n ≤ 1) ∧
    Tendsto η atTop (𝓝 0) ∧ (∀ n, 0 ≤ η n) ∧
    ∀ n, ∃ P : TorusFiberProtocol m S G (Nat.floor ((T n : ℝ) * R / log2 (Fintype.card G : ℝ))),
      (∀ v : TorusVertex m, P.errProb v ≤ ε n) ∧
      (∀ l ∈ torusLinks m, P.linkBits l ≤ (T n : ℝ) * (f l + η n))

/-! ### 2. Super-Node Contraction and Randomness Lifting -/

/-- Super-node index: coordinates in `JS := J ∩ S`. -/
abbrev SuperNode {d : ℕ} (m : Fin d → ℕ) (JS : Finset (Fin d)) :=
  (r : { r : Fin d // r ∈ JS }) → ZMod (m r.1)

/-- `S`-fiber index: coordinates outside `S`. -/
abbrev FiberIdx {d : ℕ} (m : Fin d → ℕ) (S : Finset (Fin d)) :=
  (r : { r : Fin d // r ∉ S }) → ZMod (m r.1)

/-- Intra-super-node coordinate within an `S`-fiber: coordinates in `S \ JS`. -/
abbrev IntraIdx {d : ℕ} (m : Fin d → ℕ) (S JS : Finset (Fin d)) :=
  (r : { r : Fin d // r ∈ S \ JS }) → ZMod (m r.1)

/-- Project a torus vertex onto its super-node coordinate in `JS`. -/
def toSuperNode {d : ℕ} {m : Fin d → ℕ} (JS : Finset (Fin d)) (v : TorusVertex m) :
    SuperNode m JS :=
  fun r => v r.1

/-- Project a torus vertex onto its `S`-fiber index (coordinates outside `S`). -/
def toFiberIdx {d : ℕ} {m : Fin d → ℕ} (S : Finset (Fin d)) (v : TorusVertex m) :
    FiberIdx m S :=
  fun r => v r.1

/-- Project a torus vertex onto its intra-super-node index (coordinates in `S \ JS`). -/
def toIntraIdx {d : ℕ} {m : Fin d → ℕ} (S JS : Finset (Fin d)) (v : TorusVertex m) :
    IntraIdx m S JS :=
  fun r => v r.1

/-- Assemble a torus vertex from `(u : SuperNode m JS, q : FiberIdx m S, a : IntraIdx m S JS)`
    when `JS ⊆ S`. -/
def fromDecomp {d : ℕ} {m : Fin d → ℕ} {S JS : Finset (Fin d)} (hJS : JS ⊆ S)
    (u : SuperNode m JS) (q : FiberIdx m S) (a : IntraIdx m S JS) : TorusVertex m :=
  fun r =>
    if h1 : r ∈ JS then u ⟨r, h1⟩
    else if h2 : r ∈ S then a ⟨r, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩
    else q ⟨r, h2⟩

/-- Equivalence `TorusVertex m ≃ SuperNode m JS × FiberIdx m S × IntraIdx m S JS` for `JS ⊆ S`. -/
def equivTorusDecomp {d : ℕ} {m : Fin d → ℕ} {S JS : Finset (Fin d)} (hJS : JS ⊆ S) :
    TorusVertex m ≃ SuperNode m JS × FiberIdx m S × IntraIdx m S JS where
  toFun v := (toSuperNode JS v, toFiberIdx S v, toIntraIdx S JS v)
  invFun p := fromDecomp hJS p.1 p.2.1 p.2.2
  left_inv v := by
    funext r
    simp only [fromDecomp, toSuperNode, toFiberIdx, toIntraIdx]
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨u, q, a⟩
    refine Prod.ext (funext fun r => ?_) (Prod.ext (funext fun r => ?_) (funext fun r => ?_))
    · simp [toSuperNode, fromDecomp, r.2]
    · have hnot : r.1 ∉ JS := fun h => r.2 (hJS h)
      simp [toFiberIdx, fromDecomp, hnot, r.2]
    · have h1 := (Finset.mem_sdiff.mp r.2).1
      have h2 := (Finset.mem_sdiff.mp r.2).2
      simp [toIntraIdx, fromDecomp, h1, h2]

/-- If a torus link `l ∈ torusLinks m` crosses between distinct super-nodes (`toSuperNode JS l.1 ≠ toSuperNode JS l.2`),
    then `l ∈ torusLinksSub m JS`. -/
lemma link_mem_sub_of_superNode_ne {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    {JS : Finset (Fin d)} {l : TorusVertex m × TorusVertex m}
    (hl : l ∈ torusLinks m) (hne : toSuperNode JS l.1 ≠ toSuperNode JS l.2) :
    l ∈ torusLinksSub m JS := by
  unfold torusLinks at hl
  unfold torusLinksSub at hl ⊢
  rcases Finset.mem_biUnion.mp hl with ⟨r, _, hr⟩
  have hrJS : r ∈ JS := by
    by_contra hnot
    apply hne
    funext ⟨r', hr'⟩
    have hrr : r' ≠ r := fun h => hnot (h ▸ hr')
    rcases Finset.mem_union.mp hr with hp | hm'
    · rcases Finset.mem_image.mp hp with ⟨v, _, heq⟩
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      simp only [toSuperNode, ← h1, ← h2, torusStep, Function.update_of_ne hrr]
    · rcases Finset.mem_image.mp hm' with ⟨v, _, heq⟩
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      simp only [toSuperNode, ← h1, ← h2, torusStep, Function.update_of_ne hrr]
  exact Finset.mem_biUnion.mpr ⟨r, hrJS, hr⟩

/-- **Finite-`L` Contraction Bound:** for any `L`-instance `S`-fiber protocol `P` with `L ≥ 1`,
    nonempty `JS = J ∩ S`, and per-node error `≤ ε`,
    `2 (M_{JS} - 1) (N / M_S) L log₂|G| - 2 M_{JS} δ̄_{|G|^{(N/M_S) L}}(min(1, (N/M_S) ε))
      ≤ ∑_{l ∈ L_J} P.linkBits l`. -/
theorem torus_contraction_finite_lb {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r)
    {S J : Finset (Fin d)} (hJS_ne : (J ∩ S).Nonempty)
    {G : Type*} [CommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {L : ℕ} (hL : 1 ≤ L)
    (P : TorusFiberProtocol m S G L)
    {ε : ℝ} (hε0 : 0 ≤ ε) (herr : ∀ v : TorusVertex m, P.errProb v ≤ ε) :
    let JS := J ∩ S
    let N_fib := Fintype.card (FiberIdx m S)
    2 * (axisProd m JS - 1) * (N_fib : ℝ) * (L : ℝ) * log2 (Fintype.card G : ℝ) -
      2 * axisProd m JS *
        clippedFano (Fintype.card G ^ (N_fib * L)) (min 1 ((N_fib : ℝ) * ε)) ≤
      ∑ l ∈ torusLinksSub m J, P.linkBits l := by
  classical
  intro JS N_fib
  have hJS_sub : JS ⊆ S := Finset.inter_subset_right
  have hJS_sub_J : JS ⊆ J := Finset.inter_subset_left
  let eSN : SuperNode m JS ≃ Fin (Fintype.card (SuperNode m JS)) := Fintype.equivFin (SuperNode m JS)
  set M_JS : ℕ := Fintype.card (SuperNode m JS)
  have hM_JS_eq : (M_JS : ℝ) = axisProd m JS := by
    have hcard : M_JS = ∏ r ∈ JS, m r := by
      unfold M_JS SuperNode
      rw [Fintype.card_pi]
      refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
      · intro r _; exact r.2
      · intro a _ b _ h; exact Subtype.ext h
      · intro r hr; exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩
      · intro r _; exact ZMod.card (m r.1)
    rw [hcard, Nat.cast_prod]; rfl
  have hM_JS_ge2 : 2 ≤ M_JS := by
    obtain ⟨r0, hr0⟩ := hJS_ne
    have hcard : M_JS = ∏ r ∈ JS, m r := by
      unfold M_JS SuperNode
      rw [Fintype.card_pi]
      refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
      · intro r _; exact r.2
      · intro a _ b _ h; exact Subtype.ext h
      · intro r hr; exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩
      · intro r _; exact ZMod.card (m r.1)
    rw [hcard, ← Finset.mul_prod_erase JS m hr0]
    have hprod1 : 1 ≤ ∏ r ∈ JS.erase r0, m r :=
      Finset.one_le_prod' fun r _ => by have := hm r; omega
    have hr0_ge : 3 ≤ m r0 := hm r0
    nlinarith
  -- Super-node group `SuperG := FiberIdx m S → Fin L → G`
  let SuperG := FiberIdx m S → Fin L → G
  have hcard_SG : Fintype.card SuperG = Fintype.card G ^ (N_fib * L) := by
    simp only [SuperG, Fintype.card_fun, Fintype.card_fin, N_fib]
    rw [← pow_mul, mul_comm]
  have hN_fib_pos : 1 ≤ N_fib := by
    haveI : Nonempty (FiberIdx m S) := ⟨fun _ => 0⟩
    exact Fintype.card_pos
  have hSG_ge2 : 2 ≤ Fintype.card SuperG := by
    rw [hcard_SG]
    have hexp : 1 ≤ N_fib * L := Nat.mul_pos hN_fib_pos (by omega)
    calc 2 ≤ Fintype.card G := hG
      _ = Fintype.card G ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card G ^ (N_fib * L) := Nat.pow_le_pow_right (by omega) hexp
  -- Lifted randomness `WType`: all intra-super-node inputs except `a = 0`
  let a0 : IntraIdx m S JS := fun _ => 0
  let WType := SuperNode m JS → FiberIdx m S → { a : IntraIdx m S JS // a ≠ a0 } → (Fin L → G)
  let R' := P.R × WType
  -- Reconstruct torus input `x : TorusVertex m → (Fin L → G)` from `(P_in : Fin M_JS → SuperG, w : WType)`
  let reconstruct : (Fin M_JS → SuperG) → WType → (TorusVertex m → (Fin L → G)) :=
    fun Pin w v j =>
      let u := toSuperNode JS v
      let q := toFiberIdx S v
      let a := toIntraIdx S JS v
      if ha : a = a0 then
        Pin (eSN u) q j * (∏ a' : { a : IntraIdx m S JS // a ≠ a0 }, (w u q a' j)⁻¹)
      else
        w u q ⟨a, ha⟩ j
  -- Key property 1: `reconstruct` is a bijection `(Fin M_JS → SuperG) × WType ≃ (TorusVertex m → (Fin L → G))`
  let decompMap : (TorusVertex m → (Fin L → G)) → (Fin M_JS → SuperG) × WType :=
    fun x =>
      (fun i q j => ∏ a : IntraIdx m S JS, x (fromDecomp hJS_sub (eSN.symm i) q a) j,
       fun u q a' j => x (fromDecomp hJS_sub u q a'.1) j)
  let eInput : ((Fin M_JS → SuperG) × WType) ≃ (TorusVertex m → (Fin L → G)) :=
    { toFun := fun pw => reconstruct pw.1 pw.2
      invFun := decompMap
      left_inv := fun pw => by
        rcases pw with ⟨Pin, w⟩
        apply Prod.ext
        · funext i q j
          simp only [decompMap, reconstruct]
          -- Split `∏ a : IntraIdx` into `a = a0` and `a ≠ a0`
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
          have h0_u : toSuperNode JS (fromDecomp hJS_sub (eSN.symm i) q a0) = eSN.symm i :=
            congrArg Prod.fst ((equivTorusDecomp hJS_sub).right_inv (eSN.symm i, q, a0))
          have h0_q : toFiberIdx S (fromDecomp hJS_sub (eSN.symm i) q a0) = q :=
            congrArg (fun p => p.2.1) ((equivTorusDecomp hJS_sub).right_inv (eSN.symm i, q, a0))
          have h0_a : toIntraIdx S JS (fromDecomp hJS_sub (eSN.symm i) q a0) = a0 :=
            congrArg (fun p => p.2.2) ((equivTorusDecomp hJS_sub).right_inv (eSN.symm i, q, a0))
          simp only [h0_u, h0_q, h0_a, eSN.apply_symm_apply, ↓reduceDIte]
          have hrest : ∏ a ∈ Finset.univ.erase a0,
              (if ha : toIntraIdx S JS (fromDecomp hJS_sub (eSN.symm i) q a) = a0 then
                Pin (eSN (toSuperNode JS (fromDecomp hJS_sub (eSN.symm i) q a)))
                  (toFiberIdx S (fromDecomp hJS_sub (eSN.symm i) q a)) j *
                  ∏ a' : { a : IntraIdx m S JS // a ≠ a0 },
                    (w (toSuperNode JS (fromDecomp hJS_sub (eSN.symm i) q a))
                      (toFiberIdx S (fromDecomp hJS_sub (eSN.symm i) q a)) a' j)⁻¹
              else
                w (toSuperNode JS (fromDecomp hJS_sub (eSN.symm i) q a))
                  (toFiberIdx S (fromDecomp hJS_sub (eSN.symm i) q a))
                  ⟨toIntraIdx S JS (fromDecomp hJS_sub (eSN.symm i) q a), ha⟩ j) =
              ∏ a' : { a : IntraIdx m S JS // a ≠ a0 }, w (eSN.symm i) q a' j := by
            refine Finset.prod_bij (fun a ha => ⟨a, (Finset.mem_erase.mp ha).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro a' _; exact ⟨a'.1, Finset.mem_erase.mpr ⟨a'.2, Finset.mem_univ _⟩, rfl⟩
            · intro a ha
              have ha_ne : a ≠ a0 := (Finset.mem_erase.mp ha).1
              have hu : toSuperNode JS (fromDecomp hJS_sub (eSN.symm i) q a) = eSN.symm i :=
                congrArg Prod.fst ((equivTorusDecomp hJS_sub).right_inv (eSN.symm i, q, a))
              have hq : toFiberIdx S (fromDecomp hJS_sub (eSN.symm i) q a) = q :=
                congrArg (fun p => p.2.1) ((equivTorusDecomp hJS_sub).right_inv (eSN.symm i, q, a))
              have ha' : toIntraIdx S JS (fromDecomp hJS_sub (eSN.symm i) q a) = a :=
                congrArg (fun p => p.2.2) ((equivTorusDecomp hJS_sub).right_inv (eSN.symm i, q, a))
              simp only [hu, hq, ha', ha_ne, ↓reduceDIte]
          rw [hrest, mul_assoc, ← Finset.prod_mul_distrib]
          simp
        · funext u q a' j
          simp only [decompMap, reconstruct]
          have hu : toSuperNode JS (fromDecomp hJS_sub u q a'.1) = u :=
            congrArg Prod.fst ((equivTorusDecomp hJS_sub).right_inv (u, q, a'.1))
          have hq : toFiberIdx S (fromDecomp hJS_sub u q a'.1) = q :=
            congrArg (fun p => p.2.1) ((equivTorusDecomp hJS_sub).right_inv (u, q, a'.1))
          have ha' : toIntraIdx S JS (fromDecomp hJS_sub u q a'.1) = a'.1 :=
            congrArg (fun p => p.2.2) ((equivTorusDecomp hJS_sub).right_inv (u, q, a'.1))
          simp only [hu, hq, ha', a'.2, ↓reduceDIte]
      right_inv := fun x => by
        funext v j
        simp only [decompMap, reconstruct]
        split_ifs with ha
        · rw [eSN.symm_apply_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
          have hrest : ∏ a ∈ Finset.univ.erase a0,
              x (fromDecomp hJS_sub (toSuperNode JS v) (toFiberIdx S v) a) j =
              ∏ a' : { a : IntraIdx m S JS // a ≠ a0 },
                x (fromDecomp hJS_sub (toSuperNode JS v) (toFiberIdx S v) a'.1) j := by
            refine Finset.prod_bij (fun a ha => ⟨a, (Finset.mem_erase.mp ha).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro a' _; exact ⟨a'.1, Finset.mem_erase.mpr ⟨a'.2, Finset.mem_univ _⟩, rfl⟩
            · intro _ _; rfl
          rw [hrest, mul_assoc, ← Finset.prod_mul_distrib]
          simp only [mul_inv_cancel, Finset.prod_const_one, mul_one]
          rw [← ha]
          exact congrArg (fun w => x w j) ((equivTorusDecomp hJS_sub).left_inv v)
        · exact congrArg (fun w => x w j) ((equivTorusDecomp hJS_sub).left_inv v) }
  -- Key property 2: for every `(u, q)`, `fiberProd m S (reconstruct Pin w) (fromDecomp hJS_sub u q a0) = targetProd Pin q`
  have hfiber_eq_target : ∀ (Pin : Fin M_JS → SuperG) (w : WType) (u : SuperNode m JS) (q : FiberIdx m S),
      fiberProd m S (reconstruct Pin w) (fromDecomp hJS_sub u q a0) = targetProd Pin q := by
    intro Pin w u q
    funext j
    -- `targetProd Pin q j = ∏ i : Fin M_JS, Pin i q j` (since `SuperG` is commutative!)
    have htarget_prod : targetProd Pin q j = ∏ i : Fin M_JS, Pin i q j := by
      have hfold : ∀ (l : List (Fin M_JS)) (acc : SuperG),
          (l.foldl (fun a i => a * Pin i) acc) q j = acc q j * (l.map (fun i => Pin i q j)).prod := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons hd tl ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.prod_cons]
          rw [ih (acc * Pin hd)]
          have hmul : (acc * Pin hd) q j = acc q j * Pin hd q j := rfl
          rw [hmul, mul_assoc]
      unfold targetProd
      rw [hfold]
      have hone : (1 : SuperG) q j = 1 := rfl
      rw [hone, one_mul]
      exact (Fin.prod_univ_def (fun i : Fin M_JS => Pin i q j)).symm
    rw [htarget_prod]
    -- `torusFiber m S (fromDecomp u q a0)` is in bijection with `Fin M_JS × IntraIdx m S JS`
    unfold fiberProd
    have hbij : ∏ v ∈ torusFiber m S (fromDecomp hJS_sub u q a0), reconstruct Pin w v j =
        ∏ i : Fin M_JS, ∏ a : IntraIdx m S JS,
          reconstruct Pin w (fromDecomp hJS_sub (eSN.symm i) q a) j := by
      rw [← Fintype.prod_prod_type']
      refine Finset.prod_bij (fun v _ => (eSN (toSuperNode JS v), toIntraIdx S JS v)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v1 hv1 v2 hv2 heq
        have h1 := (Finset.mem_filter.mp hv1).2
        have h2 := (Finset.mem_filter.mp hv2).2
        have hSN : toSuperNode JS v1 = toSuperNode JS v2 := eSN.injective (Prod.mk.inj heq).1
        have hIn : toIntraIdx S JS v1 = toIntraIdx S JS v2 := (Prod.mk.inj heq).2
        have hFib : toFiberIdx S v1 = toFiberIdx S v2 := by
          funext ⟨r, hr⟩
          exact (h1 r hr).trans (h2 r hr).symm
        exact (equivTorusDecomp hJS_sub).injective (Prod.ext hSN (Prod.ext hFib hIn))
      · intro ia _
        refine ⟨fromDecomp hJS_sub (eSN.symm ia.1) q ia.2, ?_, ?_⟩
        · simp only [torusFiber, Finset.mem_filter, Finset.mem_univ, true_and]
          intro r hr
          have hnot : r ∉ JS := fun h => hr (hJS_sub h)
          simp [fromDecomp, hnot, hr]
        · apply Prod.ext
          · have hu' : toSuperNode JS (fromDecomp hJS_sub (eSN.symm ia.1) q ia.2) = eSN.symm ia.1 :=
              congrArg Prod.fst ((equivTorusDecomp hJS_sub).right_inv (eSN.symm ia.1, q, ia.2))
            rw [hu', eSN.apply_symm_apply]
          · exact congrArg (fun p => p.2.2) ((equivTorusDecomp hJS_sub).right_inv (eSN.symm ia.1, q, ia.2))
      · intro v hv
        have hfv : toFiberIdx S v = q := by
          funext ⟨r, hr⟩
          have hv' := (Finset.mem_filter.mp hv).2 r hr
          have hnot : r ∉ JS := fun h => hr (hJS_sub h)
          simpa [toFiberIdx, fromDecomp, hnot, hr] using hv'
        have hrec : fromDecomp hJS_sub (eSN.symm (eSN (toSuperNode JS v))) q (toIntraIdx S JS v) = v := by
          rw [eSN.symm_apply_apply, ← hfv]
          exact (equivTorusDecomp hJS_sub).left_inv v
        rw [hrec]
    rw [hbij]
    refine Finset.prod_congr rfl fun i _ => ?_
    -- Notice this is `decompMap (reconstruct Pin w).1 i q j = Pin i q j`!
    have hinv := congrArg (fun p => p.1 i q j) (eInput.left_inv (Pin, w))
    exact hinv
  -- Extract the inter-super-node steps: `{ t : Fin P.Tsteps | toSuperNode JS (P.sched t).1 ≠ toSuperNode JS (P.sched t).2 }`
  let interList : List (Fin P.Tsteps) :=
    (List.finRange P.Tsteps).filter (fun t => decide (toSuperNode JS (P.sched t).1 ≠ toSuperNode JS (P.sched t).2))
  let T' : ℕ := interList.length
  let origStep : Fin T' → Fin P.Tsteps := fun k => interList[k.val]'k.isLt
  have horig_ne : ∀ k : Fin T', toSuperNode JS (P.sched (origStep k)).1 ≠
      toSuperNode JS (P.sched (origStep k)).2 := by
    intro k
    have hmem : origStep k ∈ interList := List.getElem_mem k.isLt
    have hfilt := (List.mem_filter.mp hmem).2
    exact of_decide_eq_true hfilt
  have horig_strictMono : StrictMono (fun k : Fin T' => (origStep k).val) := by
    -- `List.finRange P.Tsteps` is strictly sorted by `.val`, so its filter is too!
    have hpw : interList.Pairwise (fun a b : Fin P.Tsteps => a.val < b.val) := by
      refine List.Pairwise.filter _ ?_
      exact List.pairwise_lt_finRange P.Tsteps
    intro a b hab
    exact (List.pairwise_iff_getElem.mp hpw) a.val b.val a.isLt b.isLt hab
  have horig_surj : ∀ t : Fin P.Tsteps,
      toSuperNode JS (P.sched t).1 ≠ toSuperNode JS (P.sched t).2 →
      ∃ k : Fin T', origStep k = t := by
    intro t ht
    have hmem : t ∈ interList := List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true ht⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
    exact ⟨⟨i, hi⟩, hget⟩
  -- Local simulation inside super-node `u : SuperNode m JS`:
  -- Given `g : SuperG`, inter-super-node messages received by `u` before step `t`, and `(r, w) : R'`,
  -- reconstruct every message sent by a node in `u` up to step `t`!
  let simMsg : ∀ (t : Fin P.Tsteps) (u : SuperNode m JS) (g : SuperG) (rw' : R')
      (hrecv : (k : { k : Fin T' // (origStep k).val < t.val ∧
        eSN (toSuperNode JS (P.sched (origStep k)).2) = eSN u }) → P.Msg (origStep k.1))
      (hsender : toSuperNode JS (P.sched t).1 = u), P.Msg t :=
    WellFounded.fix (InvImage.wf (fun t : Fin P.Tsteps => t.val) wellFounded_lt) fun t ih =>
      fun u g rw' hrecv hsender =>
        let v := (P.sched t).1
        let q := toFiberIdx S v
        let a := toIntraIdx S JS v
        let xv : Fin L → G := fun j =>
          if ha : a = a0 then
            g q j * (∏ a' : { a : IntraIdx m S JS // a ≠ a0 }, (rw'.2 u q a' j)⁻¹)
          else rw'.2 u q ⟨a, ha⟩ j
        P.enc t xv (fun s =>
          if hsame : toSuperNode JS (P.sched s.1).1 = u then
            ih s.1 s.2.1 u g rw'
              (fun k => hrecv ⟨k.1, lt_trans k.2.1 s.2.1, k.2.2⟩) hsame
          else
            -- `s.1` is an inter-super-node step received by `v ∈ u`!
            have hne : toSuperNode JS (P.sched s.1).1 ≠ toSuperNode JS (P.sched s.1).2 := by
              rw [s.2.2, hsender]; exact hsame
            let k := Classical.choose (horig_surj s.1 hne)
            have hk : origStep k = s.1 := Classical.choose_spec (horig_surj s.1 hne)
            have hk_lt : (origStep k).val < t.val := by rw [hk]; exact s.2.1
            have hk_dst : eSN (toSuperNode JS (P.sched (origStep k)).2) = eSN u := by
              rw [hk, s.2.2, hsender]
            hk ▸ hrecv ⟨k, hk_lt, hk_dst⟩) rw'.1
  -- Key simulation invariant: on `x = reconstruct Pin w`, `simMsg` agrees identically with `P.runMsg x r`!
  have hsim_eq : ∀ (t : Fin P.Tsteps) (Pin : Fin M_JS → SuperG) (r : P.R) (w : WType)
      (u : SuperNode m JS) (hsender : toSuperNode JS (P.sched t).1 = u),
      simMsg t u (Pin (eSN u)) (r, w)
        (fun k => P.runMsg (reconstruct Pin w) r (origStep k.1)) hsender =
      P.runMsg (reconstruct Pin w) r t := by
    intro t Pin r w u hsender
    suffices ∀ (k : ℕ) (t : Fin P.Tsteps), t.val = k →
        ∀ (Pin : Fin M_JS → SuperG) (r : P.R) (w : WType) (u : SuperNode m JS)
          (hsender : toSuperNode JS (P.sched t).1 = u),
          simMsg t u (Pin (eSN u)) (r, w)
            (fun k => P.runMsg (reconstruct Pin w) r (origStep k.1)) hsender =
          P.runMsg (reconstruct Pin w) r t from this t.val t rfl Pin r w u hsender
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht Pin r w u hsender
      simp only [simMsg]
      rw [WellFounded.fix_eq]
      conv_rhs => rw [TorusFiberProtocol.runMsg, torusRunMsg.eq_1]
      have hxv : (fun j : Fin L =>
          if ha : toIntraIdx S JS (P.sched t).1 = a0 then
            Pin (eSN u) (toFiberIdx S (P.sched t).1) j *
              ∏ a' : { a : IntraIdx m S JS // a ≠ a0 }, (w u (toFiberIdx S (P.sched t).1) a' j)⁻¹
          else w u (toFiberIdx S (P.sched t).1) ⟨toIntraIdx S JS (P.sched t).1, ha⟩ j) =
          reconstruct Pin w (P.sched t).1 := by
        funext j; simp [reconstruct, hsender]
      rw [hxv]
      congr 1
      funext s
      split_ifs with hsame
      · exact ih s.1.val (ht ▸ s.2.1) s.1 rfl Pin r w u hsame
      · have hne : toSuperNode JS (P.sched s.1).1 ≠ toSuperNode JS (P.sched s.1).2 := by
          rw [s.2.2, hsender]; exact hsame
        set k' := Classical.choose (horig_surj s.1 hne)
        have hk : origStep k' = s.1 := Classical.choose_spec (horig_surj s.1 hne)
        have hcast : ∀ (s1 : Fin P.Tsteps) (heq : origStep k' = s1),
            (heq ▸ P.runMsg (reconstruct Pin w) r (origStep k') : P.Msg s1) =
              P.runMsg (reconstruct Pin w) r s1 := by rintro _ rfl; rfl
        exact hcast s.1 hk
  -- Now construct the contracted `InteractiveAllReduceProtocol M_JS SuperG R'`!
  haveI : Finite WType := by dsimp only [WType]; infer_instance
  letI : Fintype WType := Fintype.ofFinite WType
  letI : Nonempty G := ⟨1⟩
  letI : Nonempty WType := ⟨fun _ _ _ _ => 1⟩
  letI : MeasurableSpace WType := ⊤
  haveI : DiscreteMeasurableSpace WType := ⟨fun _ => trivial⟩
  let μW : MeasureTheory.Measure WType :=
    ((Fintype.card WType : ENNReal)⁻¹) • MeasureTheory.Measure.count
  have hW_card_pos : 0 < Fintype.card WType := Fintype.card_pos
  have hW_card_ne0 : (Fintype.card WType : ENNReal) ≠ 0 := by
    exact_mod_cast hW_card_pos.ne'
  have hW_card_neTop : (Fintype.card WType : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  haveI : MeasureTheory.IsProbabilityMeasure μW := by
    constructor
    simp only [μW, MeasureTheory.Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel hW_card_ne0 hW_card_neTop
  have hμW_integral : ∀ g : WType → ℝ,
      (∫ w, g w ∂μW) = (1 / (Fintype.card WType : ℝ)) * ∑ w : WType, g w := by
    intro g
    rw [MeasureTheory.integral_fintype (f := g) MeasureTheory.Integrable.of_finite]
    have hpt : ∀ w : WType, μW.real {w} = (1 / (Fintype.card WType : ℝ)) := by
      intro w
      simp [μW, MeasureTheory.measureReal_def, MeasureTheory.Measure.count_singleton]
    simp_rw [hpt, smul_eq_mul, ← Finset.mul_sum]
  have hmeas_prod : ∀ (f : R' → ℝ),
      (∀ w : WType, Measurable (fun r : P.R => f (r, w))) → Measurable f := by
    intro f hf s hs
    have heq : f ⁻¹' s = ⋃ w : WType, ((fun r : P.R => f (r, w)) ⁻¹' s) ×ˢ ({w} : Set WType) := by
      ext ⟨r, w⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod_eq, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨_, h, hw⟩ => by subst hw; exact h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun w => (hf w hs).prod MeasurableSet.of_discrete
  let μR' : MeasureTheory.Measure R' := P.μR.prod μW
  let Q : InteractiveAllReduceProtocol M_JS SuperG R' :=
    { T := T'
      sched := fun k => (eSN (toSuperNode JS (P.sched (origStep k)).1),
                         eSN (toSuperNode JS (P.sched (origStep k)).2))
      sched_ne := fun k h => horig_ne k (eSN.injective h)
      Msg := fun k => P.Msg (origStep k)
      enc := fun k g recv rw' =>
        let u := toSuperNode JS (P.sched (origStep k)).1
        simMsg (origStep k) u g rw'
          (fun k' => recv ⟨k'.1, horig_strictMono.lt_iff_lt.mp k'.2.1, k'.2.2⟩) rfl
      dec := fun i g recv rw' q =>
        let u := eSN.symm i
        let v := fromDecomp hJS_sub u q a0
        let xv : Fin L → G := fun j =>
          g q j * (∏ a' : { a : IntraIdx m S JS // a ≠ a0 }, (rw'.2 u q a' j)⁻¹)
        P.dec v xv (fun s =>
          if hsame : toSuperNode JS (P.sched s.1).1 = u then
            simMsg s.1 u g rw'
              (fun k' => recv ⟨k'.1, k'.2.2.trans (eSN.apply_symm_apply i)⟩) hsame
          else
            have hv_u : toSuperNode JS v = u :=
              congrArg Prod.fst ((equivTorusDecomp hJS_sub).right_inv (u, q, a0))
            have hne : toSuperNode JS (P.sched s.1).1 ≠ toSuperNode JS (P.sched s.1).2 := by
              rw [s.2, hv_u]; exact hsame
            let k := Classical.choose (horig_surj s.1 hne)
            have hk : origStep k = s.1 := Classical.choose_spec (horig_surj s.1 hne)
            have hk_dst : eSN (toSuperNode JS (P.sched (origStep k)).2) = i := by
              rw [hk, s.2, hv_u, eSN.apply_symm_apply]
            hk ▸ recv ⟨k, hk_dst⟩) rw'.1 }
  -- Verify `Q.runMsg Pin (r, w) k = P.runMsg (reconstruct Pin w) r (origStep k)`
  have hQ_run : ∀ (Pin : Fin M_JS → SuperG) (r : P.R) (w : WType) (k : Fin T'),
      Q.runMsg Pin (r, w) k = P.runMsg (reconstruct Pin w) r (origStep k) := by
    intro Pin r w k
    suffices ∀ (n : ℕ) (k : Fin T'), k.val = n →
        Q.runMsg Pin (r, w) k = P.runMsg (reconstruct Pin w) r (origStep k) from this k.val k rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      rw [InteractiveAllReduceProtocol.runMsg]
      simp only [Q]
      have harg : (fun k' : { k' : Fin T' // (origStep k').val < (origStep k).val ∧
            eSN (toSuperNode JS (P.sched (origStep k')).2) =
              eSN (toSuperNode JS (P.sched (origStep k)).1) } =>
          Q.runMsg Pin (r, w) k'.1) =
          (fun k' : { k' : Fin T' // (origStep k').val < (origStep k).val ∧
            eSN (toSuperNode JS (P.sched (origStep k')).2) =
              eSN (toSuperNode JS (P.sched (origStep k)).1) } =>
          P.runMsg (reconstruct Pin w) r (origStep k'.1)) := by
        funext k'
        exact ih k'.1.val (hk ▸ horig_strictMono.lt_iff_lt.mp k'.2.1) k'.1 rfl
      rw [harg]
      exact hsim_eq (origStep k) Pin r w (toSuperNode JS (P.sched (origStep k)).1) rfl
  -- Verify `Q.decoded i Pin (r, w) q = P.decoded (fromDecomp (eSN.symm i) q a0) (reconstruct Pin w) r`
  have hQ_dec : ∀ (i : Fin M_JS) (Pin : Fin M_JS → SuperG) (r : P.R) (w : WType) (q : FiberIdx m S),
      Q.decoded i Pin (r, w) q =
        P.decoded (fromDecomp hJS_sub (eSN.symm i) q a0) (reconstruct Pin w) r := by
    intro i Pin r w q
    simp only [InteractiveAllReduceProtocol.decoded, TorusFiberProtocol.decoded, Q]
    have hv_u : toSuperNode JS (fromDecomp hJS_sub (eSN.symm i) q a0) = eSN.symm i :=
      congrArg Prod.fst ((equivTorusDecomp hJS_sub).right_inv (eSN.symm i, q, a0))
    have hv_q : toFiberIdx S (fromDecomp hJS_sub (eSN.symm i) q a0) = q :=
      congrArg (fun p => p.2.1) ((equivTorusDecomp hJS_sub).right_inv (eSN.symm i, q, a0))
    have hv_a : toIntraIdx S JS (fromDecomp hJS_sub (eSN.symm i) q a0) = a0 :=
      congrArg (fun p => p.2.2) ((equivTorusDecomp hJS_sub).right_inv (eSN.symm i, q, a0))
    have hxv : (fun j : Fin L =>
        Pin i q j * ∏ a' : { a : IntraIdx m S JS // a ≠ a0 }, (w (eSN.symm i) q a' j)⁻¹) =
        reconstruct Pin w (fromDecomp hJS_sub (eSN.symm i) q a0) := by
      funext j; simp [reconstruct, hv_u, hv_q, hv_a, eSN.apply_symm_apply]
    rw [hxv]
    congr 1
    funext s
    split_ifs with hsame
    · have harg : (fun k' : { k' : Fin T' // (origStep k').val < s.1.val ∧
            eSN (toSuperNode JS (P.sched (origStep k')).2) = eSN (eSN.symm i) } =>
          Q.runMsg Pin (r, w) k'.1) =
          (fun k' : { k' : Fin T' // (origStep k').val < s.1.val ∧
            eSN (toSuperNode JS (P.sched (origStep k')).2) = eSN (eSN.symm i) } =>
          P.runMsg (reconstruct Pin w) r (origStep k'.1)) := by
        funext k'; exact hQ_run Pin r w k'.1
      rw [harg]
      simpa only [eSN.apply_symm_apply] using hsim_eq s.1 Pin r w (eSN.symm i) hsame
    · have hne : toSuperNode JS (P.sched s.1).1 ≠ toSuperNode JS (P.sched s.1).2 := by
        rw [s.2, hv_u]; exact hsame
      set k := Classical.choose (horig_surj s.1 hne)
      have hk : origStep k = s.1 := Classical.choose_spec (horig_surj s.1 hne)
      rw [hQ_run Pin r w k]
      have hcast : ∀ (s1 : Fin P.Tsteps) (heq : origStep k = s1),
          (heq ▸ P.runMsg (reconstruct Pin w) r (origStep k) : P.Msg s1) =
            P.runMsg (reconstruct Pin w) r s1 := by rintro _ rfl; rfl
      exact hcast s.1 hk
  -- Measurability of `P.errProbAt v` and `Q.errProbAt i`
  have hP_err_meas : ∀ v : TorusVertex m, Measurable (fun r : P.R => P.errProbAt v r) := by
    intro v
    unfold TorusFiberProtocol.errProbAt
    refine Finset.measurable_sum Finset.univ fun x _ => ?_
    exact Measurable.ite (P.dec_meas v x) measurable_const measurable_const
  have hP_err_int : ∀ v : TorusVertex m, MeasureTheory.Integrable (fun r : P.R => P.errProbAt v r) P.μR := by
    intro v
    refine MeasureTheory.Integrable.of_bound (hP_err_meas v).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun r => ?_)
    have hnn : 0 ≤ P.errProbAt v r := by
      unfold TorusFiberProtocol.errProbAt
      refine Finset.sum_nonneg fun x _ => ?_
      split_ifs
      · exact le_rfl
      · exact (ProbDist.uniform : ProbDist (TorusVertex m → (Fin L → G))).nonneg x
    have hle1 : P.errProbAt v r ≤ 1 := by
      unfold TorusFiberProtocol.errProbAt
      calc _ ≤ ∑ x : TorusVertex m → (Fin L → G),
              (ProbDist.uniform : ProbDist (TorusVertex m → (Fin L → G))).pmf x := by
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs
            · exact (ProbDist.uniform : ProbDist (TorusVertex m → (Fin L → G))).nonneg x
            · exact le_rfl
        _ = 1 := (ProbDist.uniform : ProbDist (TorusVertex m → (Fin L → G))).sum_one
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle1
  have hQ_err_meas : ∀ i : Fin M_JS, Measurable (fun p : R' => Q.errProbAt i p) := by
    intro i
    refine hmeas_prod _ fun w => ?_
    unfold InteractiveAllReduceProtocol.errProbAt
    refine Finset.measurable_sum Finset.univ fun Pin _ => ?_
    have hset : { r : P.R | Q.decoded i Pin (r, w) = targetProd Pin } =
        ⋂ q : FiberIdx m S,
          { r : P.R | P.decoded (fromDecomp hJS_sub (eSN.symm i) q a0) (reconstruct Pin w) r =
            fiberProd m S (reconstruct Pin w) (fromDecomp hJS_sub (eSN.symm i) q a0) } := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      have hfeq : Q.decoded i Pin (r, w) = targetProd Pin ↔
          ∀ q : FiberIdx m S, Q.decoded i Pin (r, w) q = targetProd Pin q := funext_iff
      rw [hfeq]
      refine forall_congr' fun q => ?_
      rw [hQ_dec i Pin r w q, hfiber_eq_target Pin w (eSN.symm i) q]
    have hms : MeasurableSet { r : P.R | Q.decoded i Pin (r, w) = targetProd Pin } := by
      rw [hset]
      exact MeasurableSet.iInter fun q => P.dec_meas _ _
    exact Measurable.ite hms measurable_const measurable_const
  have hQ_err_int : ∀ i : Fin M_JS, MeasureTheory.Integrable (fun p : R' => Q.errProbAt i p) μR' := by
    intro i
    refine MeasureTheory.Integrable.of_bound (hQ_err_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Q.errProbAt_nonneg i p)]
    exact Q.errProbAt_le_one i p
  -- Union bound on `Q.errProb μR' i ≤ min 1 (N_fib * ε)`
  have hcard_eq : Fintype.card ((Fin M_JS → SuperG) × WType) =
      Fintype.card (TorusVertex m → (Fin L → G)) := Fintype.card_congr eInput
  have hQ_err : ∀ i : Fin M_JS, Q.errProb μR' i ≤ min 1 ((N_fib : ℝ) * ε) := by
    intro i
    apply le_min
    · unfold InteractiveAllReduceProtocol.errProb
      calc (∫ p, Q.errProbAt i p ∂μR')
          ≤ ∫ _p, (1 : ℝ) ∂μR' := MeasureTheory.integral_mono (hQ_err_int i)
            (MeasureTheory.integrable_const 1) (fun p => Q.errProbAt_le_one i p)
        _ = 1 := by simp
    · -- Pointwise-in-`r` union bound over `q : FiberIdx m S`
      have hr_le : ∀ r : P.R, (∫ w, Q.errProbAt i (r, w) ∂μW) ≤
          ∑ q : FiberIdx m S, P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r := by
        intro r
        rw [hμW_integral]
        have hind : ∀ (w : WType) (Pin : Fin M_JS → SuperG),
            (if Q.decoded i Pin (r, w) = targetProd Pin then (0 : ℝ) else 1) ≤
            ∑ q : FiberIdx m S,
              if P.decoded (fromDecomp hJS_sub (eSN.symm i) q a0) (reconstruct Pin w) r =
                fiberProd m S (reconstruct Pin w) (fromDecomp hJS_sub (eSN.symm i) q a0)
              then (0 : ℝ) else 1 := by
          intro w Pin
          by_cases heq : Q.decoded i Pin (r, w) = targetProd Pin
          · simp only [heq, ↓reduceIte]
            exact Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num
          · simp only [heq, ↓reduceIte]
            have hex : ∃ q : FiberIdx m S, Q.decoded i Pin (r, w) q ≠ targetProd Pin q := by
              by_contra hall; push_neg at hall; exact heq (funext hall)
            obtain ⟨q0, hq0⟩ := hex
            rw [hQ_dec, ← hfiber_eq_target Pin w (eSN.symm i) q0] at hq0
            calc (1 : ℝ) = (if P.decoded (fromDecomp hJS_sub (eSN.symm i) q0 a0) (reconstruct Pin w) r =
                    fiberProd m S (reconstruct Pin w) (fromDecomp hJS_sub (eSN.symm i) q0 a0)
                  then (0 : ℝ) else 1) := by simp [hq0]
              _ ≤ _ := Finset.single_le_sum
                (f := fun q : FiberIdx m S =>
                  if P.decoded (fromDecomp hJS_sub (eSN.symm i) q a0) (reconstruct Pin w) r =
                    fiberProd m S (reconstruct Pin w) (fromDecomp hJS_sub (eSN.symm i) q a0)
                  then (0 : ℝ) else 1)
                (fun q _ => by split_ifs <;> norm_num) (Finset.mem_univ q0)
        have hLHS_r : (1 / (Fintype.card WType : ℝ)) * ∑ w : WType, Q.errProbAt i (r, w) =
            ∑ pw : (Fin M_JS → SuperG) × WType,
              (if Q.decoded i pw.1 (r, pw.2) = targetProd pw.1 then (0 : ℝ) else 1) *
                (1 / (Fintype.card (TorusVertex m → (Fin L → G)) : ℝ)) := by
          rw [Fintype.sum_prod_type_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          unfold InteractiveAllReduceProtocol.errProbAt
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Pin _ => ?_
          simp only [ProbDist.uniform, ← hcard_eq, Fintype.card_prod, Nat.cast_mul]
          split_ifs <;> ring
        have hRHS_r : ∑ q : FiberIdx m S, P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r =
            ∑ pw : (Fin M_JS → SuperG) × WType,
              (∑ q : FiberIdx m S,
                if P.decoded (fromDecomp hJS_sub (eSN.symm i) q a0) (reconstruct pw.1 pw.2) r =
                  fiberProd m S (reconstruct pw.1 pw.2) (fromDecomp hJS_sub (eSN.symm i) q a0)
                then (0 : ℝ) else 1) *
                (1 / (Fintype.card (TorusVertex m → (Fin L → G)) : ℝ)) := by
          have heq_q : ∀ q : FiberIdx m S,
              P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r =
              ∑ pw : (Fin M_JS → SuperG) × WType,
                (if P.decoded (fromDecomp hJS_sub (eSN.symm i) q a0) (reconstruct pw.1 pw.2) r =
                  fiberProd m S (reconstruct pw.1 pw.2) (fromDecomp hJS_sub (eSN.symm i) q a0)
                 then (0 : ℝ) else 1) *
                  (1 / (Fintype.card (TorusVertex m → (Fin L → G)) : ℝ)) := by
            intro q
            unfold TorusFiberProtocol.errProbAt
            symm
            refine Fintype.sum_equiv eInput _ _ fun pw => ?_
            simp only [eInput, Equiv.coe_fn_mk, ProbDist.uniform]
            split_ifs <;> ring
          simp_rw [heq_q]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pw _ => (Finset.sum_mul _ _ _).symm
        rw [hLHS_r, hRHS_r]
        exact Finset.sum_le_sum fun pw _ =>
          mul_le_mul_of_nonneg_right (hind pw.2 pw.1) (by positivity)
      unfold InteractiveAllReduceProtocol.errProb
      rw [MeasureTheory.integral_prod _ (hQ_err_int i)]
      have hint_L : MeasureTheory.Integrable (fun r : P.R => ∫ w, Q.errProbAt i (r, w) ∂μW) P.μR :=
        (hQ_err_int i).integral_prod_left
      have hsum_int : ∀ s : Finset (FiberIdx m S), MeasureTheory.Integrable
          (fun r : P.R => ∑ q ∈ s, P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r) P.μR := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert q s hq ih =>
          have h1 : (fun r : P.R => ∑ q' ∈ insert q s,
              P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q' a0) r) =
              fun r => P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r +
                ∑ q' ∈ s, P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q' a0) r := by
            funext r; exact Finset.sum_insert hq
          rw [h1]; exact (hP_err_int _).add ih
      have hint_R : MeasureTheory.Integrable
          (fun r : P.R => ∑ q : FiberIdx m S, P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r) P.μR :=
        hsum_int Finset.univ
      have hsum_eq : (∫ r, (∑ q : FiberIdx m S, P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r) ∂P.μR) =
          ∑ q : FiberIdx m S, P.errProb (fromDecomp hJS_sub (eSN.symm i) q a0) := by
        have haux : ∀ s : Finset (FiberIdx m S),
            (∫ r, (∑ q ∈ s, P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r) ∂P.μR) =
            ∑ q ∈ s, P.errProb (fromDecomp hJS_sub (eSN.symm i) q a0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert q s hq ih =>
            have h1 : (fun r : P.R => ∑ q' ∈ insert q s,
                P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q' a0) r) =
                fun r => P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r +
                  ∑ q' ∈ s, P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q' a0) r := by
              funext r; exact Finset.sum_insert hq
            rw [h1, MeasureTheory.integral_add (hP_err_int _) (hsum_int s), ih, Finset.sum_insert hq]
            rfl
        exact haux Finset.univ
      calc (∫ r, (∫ w, Q.errProbAt i (r, w) ∂μW) ∂P.μR)
          ≤ ∫ r, (∑ q : FiberIdx m S, P.errProbAt (fromDecomp hJS_sub (eSN.symm i) q a0) r) ∂P.μR :=
            MeasureTheory.integral_mono hint_L hint_R hr_le
        _ = ∑ q : FiberIdx m S, P.errProb (fromDecomp hJS_sub (eSN.symm i) q a0) := hsum_eq
        _ ≤ ∑ _q : FiberIdx m S, ε := Finset.sum_le_sum fun q _ => herr _
        _ = (N_fib : ℝ) * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Step-by-step bit cost accounting on `Q` via `P.bitCode (origStep k)`
  let qBitCode : (k : Fin T') → StepBitCode (Q.Msg k) := fun k => P.bitCode (origStep k)
  let qStepBits : Fin T' → R' → ℝ := fun k p =>
    (qBitCode k).stepBitsAt (ProbDist.uniform : ProbDist (Fin M_JS → SuperG))
      (fun Pin => Q.runMsg Pin p k)
  have hqStep_meas : ∀ k : Fin T', Measurable (qStepBits k) := by
    intro k
    refine hmeas_prod _ fun w => ?_
    have hfun : (fun r : P.R => qStepBits k (r, w)) = fun r : P.R =>
        ∑ Pin : Fin M_JS → SuperG,
          (ProbDist.uniform : ProbDist (Fin M_JS → SuperG)).pmf Pin *
            (P.bitCode (origStep k)).bitVal (P.runMsg (reconstruct Pin w) r (origStep k)) := by
      funext r
      simp only [qStepBits, qBitCode, StepBitCode.stepBitsAt]
      refine Finset.sum_congr rfl fun Pin _ => ?_
      rw [hQ_run Pin r w k]
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun Pin _ =>
      measurable_const.mul (P.stepBits_meas (origStep k) (reconstruct Pin w))
  have hqStep_avg_w : ∀ (k : Fin T') (r : P.R),
      (∫ w, qStepBits k (r, w) ∂μW) = P.stepBitsAt (origStep k) r := by
    intro k r
    rw [hμW_integral]
    have h1 : (1 / (Fintype.card WType : ℝ)) * ∑ w : WType, qStepBits k (r, w) =
        ∑ pw : (Fin M_JS → SuperG) × WType,
          (1 / (Fintype.card (TorusVertex m → (Fin L → G)) : ℝ)) *
            (P.bitCode (origStep k)).bitVal (P.runMsg (reconstruct pw.1 pw.2) r (origStep k)) := by
      rw [Fintype.sum_prod_type_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [qStepBits, qBitCode, StepBitCode.stepBitsAt, ProbDist.uniform, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Pin _ => ?_
      rw [hQ_run Pin r w k, ← hcard_eq, Fintype.card_prod, Nat.cast_mul]
      ring
    rw [h1]
    unfold TorusFiberProtocol.stepBitsAt StepBitCode.stepBitsAt
    refine Fintype.sum_equiv eInput _ _ fun pw => ?_
    simp [eInput, ProbDist.uniform]
  have hqStep_int : ∀ k : Fin T', MeasureTheory.Integrable (qStepBits k) μR' := by
    intro k
    rw [MeasureTheory.integrable_prod_iff (hqStep_meas k).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun r => MeasureTheory.Integrable.of_finite, ?_⟩
    have hnorm : (fun r : P.R => ∫ w, ‖qStepBits k (r, w)‖ ∂μW) =
        fun r : P.R => P.stepBitsAt (origStep k) r := by
      funext r
      have hnn : ∀ w : WType, ‖qStepBits k (r, w)‖ = qStepBits k (r, w) := fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (StepBitCode.stepBitsAt_nonneg _ _ _)]
      simp_rw [hnn]
      exact hqStep_avg_w k r
    rw [hnorm]
    exact P.stepBits_integrable (origStep k)
  have hqStep_integral : ∀ k : Fin T',
      (∫ p, qStepBits k p ∂μR') = ∫ r, P.stepBitsAt (origStep k) r ∂P.μR := by
    intro k
    rw [MeasureTheory.integral_prod _ (hqStep_int k)]
    simp_rw [hqStep_avg_w k]
  -- Apply Theorem 1 (`allreduce_stepBitCode_converse`) to `Q`!
  have hQ_thm1 := Q.allreduce_stepBitCode_converse μR' hM_JS_ge2 hSG_ge2
    (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) hε0)) (min_le_left _ _)
    (fun i => (hQ_err_meas i).aemeasurable) hQ_err qBitCode hqStep_int
  -- Relate `∑ k : Fin T', ∫ p, qStepBits k p ∂μR'` to `∑ l ∈ torusLinksSub m J, P.linkBits l`
  have hbits_le : ∑ k : Fin T', (∫ p, qStepBits k p ∂μR') ≤
      ∑ l ∈ torusLinksSub m J, P.linkBits l := by
    simp_rw [hqStep_integral]
    have hsum_links : ∑ l ∈ torusLinksSub m J, P.linkBits l =
        ∑ t : Fin P.Tsteps, if P.sched t ∈ torusLinksSub m J then
          (∫ r, P.stepBitsAt t r ∂P.μR) else 0 := by
      unfold TorusFiberProtocol.linkBits
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : P.sched t ∈ torusLinksSub m J
      · rw [if_pos ht, Finset.sum_eq_single (P.sched t)]
        · simp
        · intro l _ hne; simp [hne.symm]
        · intro h; exact absurd ht h
      · rw [if_neg ht]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hne : P.sched t ≠ l := fun h => ht (h ▸ hl)
        simp [hne]
    rw [hsum_links]
    have hinj : Function.Injective origStep := fun a b h =>
      horig_strictMono.injective (congrArg Fin.val h)
    have hsub : Finset.univ.image origStep ⊆
        Finset.univ.filter (fun t : Fin P.Tsteps => P.sched t ∈ torusLinksSub m J) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmemJS := link_mem_sub_of_superNode_ne (P.sched_mem (origStep k)) (horig_ne k)
      exact Finset.biUnion_subset_biUnion_of_subset_left _ hJS_sub_J hmemJS
    rw [← Finset.sum_filter]
    calc ∑ k : Fin T', (∫ r, P.stepBitsAt (origStep k) r ∂P.μR)
        = ∑ t ∈ Finset.univ.image origStep, (∫ r, P.stepBitsAt t r ∂P.μR) :=
          (Finset.sum_image (f := fun t : Fin P.Tsteps => ∫ r, P.stepBitsAt t r ∂P.μR)
            (fun a _ b _ h => hinj h)).symm
      _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin P.Tsteps => P.sched t ∈ torusLinksSub m J),
            (∫ r, P.stepBitsAt t r ∂P.μR) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
            MeasureTheory.integral_nonneg fun r => StepBitCode.stepBitsAt_nonneg _ _ _
  -- Rewrite `log2 (Fintype.card SuperG)` = `N_fib * L * log2 |G|`
  have hlog_SG : log2 (Fintype.card SuperG : ℝ) =
      (N_fib : ℝ) * (L : ℝ) * log2 (Fintype.card G : ℝ) := by
    rw [hcard_SG, Nat.cast_pow]
    unfold log2
    rw [Real.log_pow, Nat.cast_mul, mul_div_assoc]
  rw [hM_JS_eq, hlog_SG, hcard_SG] at hQ_thm1
  have hQ_thm1' : 2 * (axisProd m JS - 1) * (N_fib : ℝ) * (L : ℝ) * log2 (Fintype.card G : ℝ) -
      2 * axisProd m JS * clippedFano (Fintype.card G ^ (N_fib * L)) (min 1 ((N_fib : ℝ) * ε)) ≤
      ∑ k : Fin T', ∫ p, qStepBits k p ∂μR' := by
    have hmul : 2 * (axisProd m JS - 1) * ((N_fib : ℝ) * (L : ℝ) * log2 (Fintype.card G : ℝ)) =
        2 * (axisProd m JS - 1) * (N_fib : ℝ) * (L : ℝ) * log2 (Fintype.card G : ℝ) := by ring
    rw [hmul] at hQ_thm1
    exact hQ_thm1
  exact le_trans hQ_thm1' hbits_le

/-- **Asymptotic Sub-Torus All-Reduce Converse (eq. (10)):**
    If `TorusAllReduceFeasible m S G R f` with `R ≥ 0` and `f ≥ 0`, then for every
    nonempty `J ⊆ Fin d`,
    `2 * (M_{J ∩ S} - 1) / M_S * R ≤ (∑_{l ∈ L_J} f l) / N`. -/
theorem torus_allreduce_converse {d : ℕ} {m : Fin d → ℕ} [∀ r, NeZero (m r)]
    (hm : ∀ r, 3 ≤ m r)
    {S : Finset (Fin d)} {G : Type*} [CommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    {R : ℝ} (hR : 0 ≤ R) {f : TorusVertex m × TorusVertex m → ℝ} (hf : ∀ l, 0 ≤ f l)
    (hfeas : TorusAllReduceFeasible m S G R f)
    (J : Finset (Fin d)) :
    2 * (axisProd m (J ∩ S) - 1) / axisProd m S * R ≤
      (∑ l ∈ torusLinksSub m J, f l) / (torusCard m : ℝ) := by
  classical
  have hm_ge1 : ∀ r, 1 ≤ m r := fun r => by have := hm r; omega
  have hN_pos : (0 : ℝ) < (torusCard m : ℝ) := by
    rw [torusCard_cast_eq_axisProd]; exact axisProd_pos hm_ge1 _
  have hMS_pos : 0 < axisProd m S := axisProd_pos hm_ge1 S
  by_cases hJS_ne : (J ∩ S).Nonempty
  · by_cases hRz : R = 0
    · subst hRz; simp only [mul_zero]
      exact div_nonneg (Finset.sum_nonneg fun l _ => hf l) hN_pos.le
    · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hRz)
      have hlogG_pos : 0 < log2 (Fintype.card G : ℝ) := by
        unfold log2
        have h2 : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hG
        exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
      obtain ⟨T, ε, η, hT_top, hε_zero, hε_bnd, hη_zero, hη_nn, hprot⟩ := hfeas
      -- `N_fib / N = 1 / M_S`
      set N_fib := Fintype.card (FiberIdx m S)
      have hNfib_eq : (N_fib : ℝ) / (torusCard m : ℝ) = 1 / axisProd m S := by
        have hprod : (torusCard m : ℝ) = (N_fib : ℝ) * axisProd m S := by
          have hcard : torusCard m = N_fib * ∏ r ∈ S, m r := by
            unfold torusCard N_fib FiberIdx
            rw [Fintype.card_pi]
            have h1 : (∏ r : { r : Fin d // r ∉ S }, Fintype.card (ZMod (m r.1))) =
                ∏ r ∈ Finset.univ \ S, m r := by
              refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
              · intro r _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, r.2⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro r hr; exact ⟨⟨r, (Finset.mem_sdiff.mp hr).2⟩, Finset.mem_univ _, rfl⟩
              · intro r _; exact ZMod.card (m r.1)
            rw [h1, Finset.prod_sdiff (Finset.subset_univ S)]
          unfold axisProd
          rw [hcard, Nat.cast_mul, Nat.cast_prod]
        haveI : Nonempty (FiberIdx m S) := ⟨fun _ => 0⟩
        have hNfib_ne : (N_fib : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
        have hN_ne : (torusCard m : ℝ) ≠ 0 := ne_of_gt hN_pos
        have hMS_ne : axisProd m S ≠ 0 := ne_of_gt hMS_pos
        rw [hprod]; field_simp
      -- Sequence of lower bounds converging to `2 * (M_{J∩S} - 1) / M_S * R`,
      -- bounded above by `(∑_{l ∈ L_J} f l) / N + (|L_J| / N) * η n` which converges to `(∑ f l) / N`!
      let Lseq : ℕ → ℕ := fun n => Nat.floor ((T n : ℝ) * R / log2 (Fintype.card G : ℝ))
      let lhsSeq : ℕ → ℝ := fun n =>
        2 * (axisProd m (J ∩ S) - 1) / axisProd m S *
          ((Lseq n : ℝ) * log2 (Fintype.card G : ℝ) / (T n : ℝ)) -
        2 * axisProd m (J ∩ S) *
          (1 / ((torusCard m : ℝ) * (T n : ℝ)) +
            (N_fib : ℝ) / axisProd m S * ε n *
              ((Lseq n : ℝ) * log2 (Fintype.card G : ℝ) / (T n : ℝ)))
      let rhsSeq : ℕ → ℝ := fun n =>
        (∑ l ∈ torusLinksSub m J, f l) / (torusCard m : ℝ) +
          ((torusLinksSub m J).card : ℝ) / (torusCard m : ℝ) * η n
      have hle_ev : ∀ᶠ n in atTop, lhsSeq n ≤ rhsSeq n := by
        have hT_big : ∀ᶠ n in atTop, log2 (Fintype.card G : ℝ) / R + 1 ≤ (T n : ℝ) :=
          hT_top.eventually (eventually_ge_atTop _)
        filter_upwards [hT_big] with n hTn
        have hTpos : 0 < (T n : ℝ) := lt_of_lt_of_le (by positivity) hTn
        have hL_ge1 : 1 ≤ Lseq n := by
          apply Nat.le_floor
          rw [Nat.cast_one, le_div_iff₀ hlogG_pos]
          have : log2 (Fintype.card G : ℝ) / R ≤ (T n : ℝ) := by linarith
          have := (div_le_iff₀ hRpos).mp this
          linarith
        obtain ⟨P, hPerr, hPbits⟩ := hprot n
        have hfin := torus_contraction_finite_lb hm hJS_ne hG hL_ge1 P (hε_bnd n).1 hPerr
        -- Upper-bound `clippedFano` via `clippedFano_le_one_add`
        have hNfib_pos : 1 ≤ N_fib := by
          haveI : Nonempty (FiberIdx m S) := ⟨fun _ => 0⟩; exact Fintype.card_pos
        have hpow_ge2 : 2 ≤ Fintype.card G ^ (N_fib * Lseq n) := by
          have hexp : 1 ≤ N_fib * Lseq n := Nat.mul_pos hNfib_pos (by omega)
          calc 2 ≤ Fintype.card G := hG
            _ = Fintype.card G ^ 1 := (pow_one _).symm
            _ ≤ Fintype.card G ^ (N_fib * Lseq n) := Nat.pow_le_pow_right (by omega) hexp
        have hclip := clippedFano_le_one_add hpow_ge2
          (p := min 1 ((N_fib : ℝ) * ε n))
          ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hε_bnd n).1), min_le_left _ _⟩
        have hlog_pow : log2 ((Fintype.card G ^ (N_fib * Lseq n) : ℕ) : ℝ) =
            (N_fib : ℝ) * (Lseq n : ℝ) * log2 (Fintype.card G : ℝ) := by
          rw [Nat.cast_pow]; unfold log2; rw [Real.log_pow, Nat.cast_mul, mul_div_assoc]
        rw [hlog_pow] at hclip
        have hclip2 : clippedFano (Fintype.card G ^ (N_fib * Lseq n)) (min 1 ((N_fib : ℝ) * ε n)) ≤
            1 + (N_fib : ℝ) * ε n * ((N_fib : ℝ) * (Lseq n : ℝ) * log2 (Fintype.card G : ℝ)) := by
          have hle_min : min 1 ((N_fib : ℝ) * ε n) ≤ (N_fib : ℝ) * ε n := min_le_right _ _
          have hnn : 0 ≤ (N_fib : ℝ) * (Lseq n : ℝ) * log2 (Fintype.card G : ℝ) := by positivity
          nlinarith
        -- Upper-bound `∑_{l ∈ L_J} P.linkBits l`
        have hsum_bits : ∑ l ∈ torusLinksSub m J, P.linkBits l ≤
            (T n : ℝ) * ((∑ l ∈ torusLinksSub m J, f l) + ((torusLinksSub m J).card : ℝ) * η n) := by
          calc ∑ l ∈ torusLinksSub m J, P.linkBits l
              ≤ ∑ l ∈ torusLinksSub m J, (T n : ℝ) * (f l + η n) :=
                Finset.sum_le_sum fun l hl => hPbits l (Finset.biUnion_subset_biUnion_of_subset_left _
                  (Finset.subset_univ J) hl)
            _ = (T n : ℝ) * ((∑ l ∈ torusLinksSub m J, f l) + ((torusLinksSub m J).card : ℝ) * η n) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        -- Divide by `N * T n > 0`
        have hNT_pos : 0 < (torusCard m : ℝ) * (T n : ℝ) := mul_pos hN_pos hTpos
        have hMJS_nn : 0 ≤ axisProd m (J ∩ S) := (axisProd_pos hm_ge1 _).le
        have hcomb : 2 * (axisProd m (J ∩ S) - 1) * (N_fib : ℝ) * (Lseq n : ℝ) *
              log2 (Fintype.card G : ℝ) -
            2 * axisProd m (J ∩ S) *
              (1 + (N_fib : ℝ) * ε n * ((N_fib : ℝ) * (Lseq n : ℝ) * log2 (Fintype.card G : ℝ))) ≤
            (T n : ℝ) * ((∑ l ∈ torusLinksSub m J, f l) + ((torusLinksSub m J).card : ℝ) * η n) := by
          nlinarith
        have hdiv := div_le_div_of_nonneg_right hcomb hNT_pos.le
        have hL_eq : (2 * (axisProd m (J ∩ S) - 1) * (N_fib : ℝ) * (Lseq n : ℝ) *
              log2 (Fintype.card G : ℝ) -
            2 * axisProd m (J ∩ S) *
              (1 + (N_fib : ℝ) * ε n * ((N_fib : ℝ) * (Lseq n : ℝ) * log2 (Fintype.card G : ℝ)))) /
              ((torusCard m : ℝ) * (T n : ℝ)) = lhsSeq n := by
          simp only [lhsSeq]
          have hN_ne : (torusCard m : ℝ) ≠ 0 := ne_of_gt hN_pos
          have hT_ne : (T n : ℝ) ≠ 0 := ne_of_gt hTpos
          have hMS_ne : axisProd m S ≠ 0 := ne_of_gt hMS_pos
          have hNf : (N_fib : ℝ) = (torusCard m : ℝ) / axisProd m S := by
            have := congrArg (· * (torusCard m : ℝ)) hNfib_eq
            field_simp at this ⊢; linarith
          rw [hNf]
          field_simp
        have hR_eq : ((T n : ℝ) * ((∑ l ∈ torusLinksSub m J, f l) +
              ((torusLinksSub m J).card : ℝ) * η n)) / ((torusCard m : ℝ) * (T n : ℝ)) =
            rhsSeq n := by
          simp only [rhsSeq]
          have hN_ne : (torusCard m : ℝ) ≠ 0 := ne_of_gt hN_pos
          have hT_ne : (T n : ℝ) ≠ 0 := ne_of_gt hTpos
          field_simp
        linarith
      -- Compute limits of `lhsSeq` and `rhsSeq` as `n → ∞`
      have hL_lim : Tendsto (fun n => (Lseq n : ℝ) * log2 (Fintype.card G : ℝ) / (T n : ℝ))
          atTop (𝓝 R) := by
        have hinvT : Tendsto (fun n => log2 (Fintype.card G : ℝ) / (T n : ℝ)) atTop (𝓝 0) := by
          have := tendsto_const_nhds (x := log2 (Fintype.card G : ℝ)) |>.div_atTop hT_top
          exact this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa using tendsto_const_nhds.sub hinvT : Tendsto (fun n => R - log2 (Fintype.card G : ℝ) / (T n : ℝ)) atTop (𝓝 R))
          tendsto_const_nhds ?_ ?_
        · filter_upwards [hT_top.eventually (eventually_gt_atTop 0)] with n hTn
          have hfl : (T n : ℝ) * R / log2 (Fintype.card G : ℝ) - 1 < (Lseq n : ℝ) :=
            Nat.sub_one_lt_floor _
          have h1 : (T n : ℝ) * R - log2 (Fintype.card G : ℝ) < (Lseq n : ℝ) * log2 (Fintype.card G : ℝ) := by
            have := mul_lt_mul_of_pos_right hfl hlogG_pos
            have hne : log2 (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hlogG_pos
            have hsimp : ((T n : ℝ) * R / log2 (Fintype.card G : ℝ) - 1) * log2 (Fintype.card G : ℝ) =
                (T n : ℝ) * R - log2 (Fintype.card G : ℝ) := by field_simp
            linarith
          rw [le_div_iff₀ hTn]
          have hne : (T n : ℝ) ≠ 0 := ne_of_gt hTn
          have hsimp : (R - log2 (Fintype.card G : ℝ) / (T n : ℝ)) * (T n : ℝ) =
              (T n : ℝ) * R - log2 (Fintype.card G : ℝ) := by field_simp
          linarith
        · filter_upwards [hT_top.eventually (eventually_gt_atTop 0)] with n hTn
          have hfl : (Lseq n : ℝ) ≤ (T n : ℝ) * R / log2 (Fintype.card G : ℝ) :=
            Nat.floor_le (div_nonneg (mul_nonneg hTn.le hR) hlogG_pos.le)
          rw [div_le_iff₀ hTn]
          have h1 := mul_le_mul_of_nonneg_right hfl hlogG_pos.le
          have hne : log2 (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hlogG_pos
          have hsimp : (T n : ℝ) * R / log2 (Fintype.card G : ℝ) * log2 (Fintype.card G : ℝ) =
              R * (T n : ℝ) := by field_simp
          linarith
      have hlhs_lim : Tendsto lhsSeq atTop (𝓝 (2 * (axisProd m (J ∩ S) - 1) / axisProd m S * R)) := by
        have h1 := tendsto_const_nhds (x := 2 * (axisProd m (J ∩ S) - 1) / axisProd m S) |>.mul hL_lim
        have h2 : Tendsto (fun n => 1 / ((torusCard m : ℝ) * (T n : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hN_pos hT_top)
        have h3 : Tendsto (fun n => (N_fib : ℝ) / axisProd m S * ε n *
            ((Lseq n : ℝ) * log2 (Fintype.card G : ℝ) / (T n : ℝ))) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := (N_fib : ℝ) / axisProd m S) |>.mul hε_zero).mul hL_lim
          simpa using this
        have hsub := h1.sub (tendsto_const_nhds (x := 2 * axisProd m (J ∩ S)) |>.mul (h2.add h3))
        simpa [lhsSeq] using hsub
      have hrhs_lim : Tendsto rhsSeq atTop (𝓝 ((∑ l ∈ torusLinksSub m J, f l) / (torusCard m : ℝ))) := by
        have h1 := tendsto_const_nhds (x := (∑ l ∈ torusLinksSub m J, f l) / (torusCard m : ℝ)) |>.add
          (tendsto_const_nhds (x := ((torusLinksSub m J).card : ℝ) / (torusCard m : ℝ)) |>.mul hη_zero)
        simpa [rhsSeq] using h1
      exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hle_ev
  · -- `J ∩ S = ∅`: LHS = 0 ≤ RHS
    have hemp : J ∩ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJS_ne
    rw [hemp]
    simp only [axisProd, Finset.prod_empty, sub_self, mul_zero, zero_div, zero_mul]
    exact div_nonneg (Finset.sum_nonneg fun l _ => hf l) hN_pos.le

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
