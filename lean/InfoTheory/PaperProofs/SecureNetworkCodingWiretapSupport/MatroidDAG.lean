import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidExtraction

/-!
# Simple Unit-Capacity Wiretap DAG `G_M` for a Loopless Matroid `M`

Explicitly constructs the simple unit-capacity wiretap DAG `matroidDAG M` (Section IV-A &
Remark 1 of *Secure Network Coding for General Wiretap Collections*) for any loopless
rank-`r` matroid `M = ([a], ρ)` (`r ≥ 1`), and proves:
1. `(matroidDAG M).IsSimple` (no parallel edges).
2. `(matroidDAG M).wiretaps = {Z_A, Z_B}` where `Z_A, Z_B ⊆ outEdges source` are disjoint
   source-edge taps of exact size `L = r + 1`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory

section MatroidDAGDef

variable {a : ℕ} (M : FiniteMatroid a)

/-- Basis subtype of `M`. -/
abbrev BasisSub (M : FiniteMatroid a) := { F : Finset (Fin a) // M.IsBasis F }

/-- Basis-swap pair `(F, i)` with `F` a basis and `i ∈ F`. -/
abbrev BasisSwapSub (M : FiniteMatroid a) := { p : Finset (Fin a) × Fin a // M.IsBasis p.1 ∧ p.2 ∈ p.1 }

/-- Independent-closure dependence pair subtype `P_dep(M)`. -/
abbrev DepSub (M : FiniteMatroid a) := { p : Fin a × Finset (Fin a) // p ∈ M.depPairs }

/-- Auxiliary signal index: `none` = `C`, `some p` = `D_{iJ}`. -/
abbrev AuxIdx (M : FiniteMatroid a) := Option (DepSub M)

/-- Vertices of the simple DAG `G_M`. -/
inductive MatroidV (M : FiniteMatroid a) : Type
  | src : MatroidV M
  | tapHop : Bool → Fin (M.totalRank + 1) → MatroidV M
  | auxHop : AuxIdx M → Fin M.totalRank → MatroidV M
  | vRelay : Fin a → MatroidV M
  | vFan : Fin a → MatroidV M
  | wRelay : Fin a → MatroidV M
  | wFan : Fin a → MatroidV M
  | vC : MatroidV M
  | vDep : DepSub M → MatroidV M
  | t0 : MatroidV M
  | tBasis : BasisSub M → MatroidV M
  | tSwap : BasisSwapSub M → MatroidV M
  | tAux : AuxIdx M → MatroidV M
  deriving DecidableEq

/-- Topological level of each vertex in `MatroidV M`. -/
def MatroidV.level {M : FiniteMatroid a} : MatroidV M → ℕ
  | .src => 0
  | .tapHop _ _ => 1
  | .auxHop _ _ => 1
  | .vRelay _ => 2
  | .vC => 2
  | .t0 => 2
  | .vFan _ => 3
  | .wRelay _ => 4
  | .tBasis _ => 4
  | .wFan _ => 5
  | .vDep _ => 6
  | .tSwap _ => 6
  | .tAux _ => 7

/-- Edges of the simple DAG `G_M` (each constructor specifies a distinct `(tail, head)` pair!). -/
inductive MatroidE (M : FiniteMatroid a) : Type
  -- Source to tapHop (these form Z_A when isB = false and Z_B when isB = true)
  | srcToTap : Bool → Fin (M.totalRank + 1) → MatroidE M
  -- Source to untapped auxHop (width r per auxiliary sink)
  | srcToAuxHop : AuxIdx M → Fin M.totalRank → MatroidE M
  -- auxHop to tAux
  | auxHopToSink : AuxIdx M → Fin M.totalRank → MatroidE M
  -- tapHop to t0 (all 2(r+1) tap symbols)
  | tapToT0 : Bool → Fin (M.totalRank + 1) → MatroidE M
  -- X (tapHop false j, j < r) to vRelay i
  | xToVRelay : Fin M.totalRank → Fin a → MatroidE M
  -- vRelay i to vFan i (width-1 bottleneck edge carrying V_i)
  | vBottleneck : Fin a → MatroidE M
  -- vFan i to wRelay i
  | vToWRelay : Fin a → MatroidE M
  -- Y (tapHop false r) to wRelay i
  | yToWRelay : Fin a → MatroidE M
  -- wRelay i to wFan i (width-1 bottleneck edge carrying W_i)
  | wBottleneck : Fin a → MatroidE M
  -- B (tapHop true j) to tBasis F
  | bToBasis : Fin (M.totalRank + 1) → BasisSub M → MatroidE M
  -- Y (tapHop false r) to tBasis F
  | yToBasis : BasisSub M → MatroidE M
  -- vFan i to tBasis F (for i ∈ F)
  | vToBasis : (F : BasisSub M) → { i : Fin a // i ∈ F.1 } → MatroidE M
  -- B (tapHop true j) to tSwap (F, i)
  | bToSwap : Fin (M.totalRank + 1) → BasisSwapSub M → MatroidE M
  -- Y (tapHop false r) to tSwap (F, i)
  | yToSwap : BasisSwapSub M → MatroidE M
  -- vFan j to tSwap (F, i) (for j ∈ F \ {i})
  | vToSwap : (p : BasisSwapSub M) → { j : Fin a // j ∈ p.1.1.erase p.1.2 } → MatroidE M
  -- wFan i to tSwap (F, i)
  | wToSwap : BasisSwapSub M → MatroidE M
  -- Y and Q to vC, and vC to tAux none (width-1 bottleneck edge carrying C)
  | yToVC : MatroidE M
  | qToVC : MatroidE M
  | cBottleneck : MatroidE M
  -- wFan i, vFan j (j ∈ J), and Q to vDep (i, J), and vDep (i, J) to tAux (some (i, J))
  | wToVDep : DepSub M → MatroidE M
  | vToVDep : (p : DepSub M) → { j : Fin a // j ∈ p.1.2 } → MatroidE M
  | qToVDep : DepSub M → MatroidE M
  | dBottleneck : DepSub M → MatroidE M
  deriving DecidableEq

/-- Tail vertex of each edge in `MatroidE M`. -/
def MatroidE.tailV {M : FiniteMatroid a} : MatroidE M → MatroidV M
  | .srcToTap _ _ => .src
  | .srcToAuxHop _ _ => .src
  | .auxHopToSink s j => .auxHop s j
  | .tapToT0 b j => .tapHop b j
  | .xToVRelay j _ => .tapHop false j.castSucc
  | .vBottleneck i => .vRelay i
  | .vToWRelay i => .vFan i
  | .yToWRelay _ => .tapHop false (Fin.last M.totalRank)
  | .wBottleneck i => .wRelay i
  | .bToBasis j _ => .tapHop true j
  | .yToBasis _ => .tapHop false (Fin.last M.totalRank)
  | .vToBasis _ i => .vFan i.1
  | .bToSwap j _ => .tapHop true j
  | .yToSwap _ => .tapHop false (Fin.last M.totalRank)
  | .vToSwap _ j => .vFan j.1
  | .wToSwap p => .wFan p.1.2
  | .yToVC => .tapHop false (Fin.last M.totalRank)
  | .qToVC => .tapHop true (Fin.last M.totalRank)
  | .cBottleneck => .vC
  | .wToVDep p => .wFan p.1.1
  | .vToVDep _ j => .vFan j.1
  | .qToVDep _ => .tapHop true (Fin.last M.totalRank)
  | .dBottleneck p => .vDep p

/-- Head vertex of each edge in `MatroidE M`. -/
def MatroidE.headV {M : FiniteMatroid a} : MatroidE M → MatroidV M
  | .srcToTap b j => .tapHop b j
  | .srcToAuxHop s j => .auxHop s j
  | .auxHopToSink s _ => .tAux s
  | .tapToT0 _ _ => .t0
  | .xToVRelay _ i => .vRelay i
  | .vBottleneck i => .vFan i
  | .vToWRelay i => .wRelay i
  | .yToWRelay i => .wRelay i
  | .wBottleneck i => .wFan i
  | .bToBasis _ F => .tBasis F
  | .yToBasis F => .tBasis F
  | .vToBasis F _ => .tBasis F
  | .bToSwap _ p => .tSwap p
  | .yToSwap p => .tSwap p
  | .vToSwap p _ => .tSwap p
  | .wToSwap p => .tSwap p
  | .yToVC => .vC
  | .qToVC => .vC
  | .cBottleneck => .tAux none
  | .wToVDep p => .vDep p
  | .vToVDep p _ => .vDep p
  | .qToVDep p => .vDep p
  | .dBottleneck p => .tAux (some p)

lemma MatroidE.acyclic {M : FiniteMatroid a} (e : MatroidE M) :
    e.tailV.level < e.headV.level := by
  cases e <;> simp [MatroidE.tailV, MatroidE.headV, MatroidV.level]

lemma MatroidE.simple {M : FiniteMatroid a} (e₁ e₂ : MatroidE M)
    (ht : e₁.tailV = e₂.tailV) (hh : e₁.headV = e₂.headV) : e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp [MatroidE.tailV, MatroidE.headV] at ht hh <;>
    first
    | rfl
    | (subst_vars; rfl)
    | (rcases ht with ⟨rfl, rfl⟩; rfl)
    | (rcases hh with ⟨rfl, rfl⟩; rfl)
    | (rcases ht with ⟨rfl, rfl⟩; subst hh; rfl)
    | (rcases hh with ⟨rfl, rfl⟩; subst ht; rfl)
    | (subst hh; exact congrArg _ (Subtype.ext ht))

-- Fintype instances for MatroidV and MatroidE (via explicit finite sums)
noncomputable instance instFintypeMatroidV (M : FiniteMatroid a) : Fintype (MatroidV M) := by
  classical
  let s : Finset (MatroidV M) :=
    {.src, .vC, .t0} ∪
    (Finset.univ.biUnion fun b : Bool => Finset.univ.image (MatroidV.tapHop b)) ∪
    (Finset.univ.biUnion fun s : AuxIdx M => Finset.univ.image (MatroidV.auxHop s)) ∪
    Finset.univ.image MatroidV.vRelay ∪ Finset.univ.image MatroidV.vFan ∪
    Finset.univ.image MatroidV.wRelay ∪ Finset.univ.image MatroidV.wFan ∪
    Finset.univ.image MatroidV.vDep ∪ Finset.univ.image MatroidV.tBasis ∪
    Finset.univ.image MatroidV.tSwap ∪ Finset.univ.image MatroidV.tAux
  refine ⟨s, fun v => ?_⟩
  cases v <;> simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_apply_eq_apply,
    or_true, true_or]
  · left; left; left; left; left; left; left; left; left; right; exact ⟨_, _, rfl⟩
  · left; left; left; left; left; left; left; left; right; exact ⟨_, _, rfl⟩

noncomputable instance instFintypeMatroidE (M : FiniteMatroid a) : Fintype (MatroidE M) := by
  classical
  let s : Finset (MatroidE M) :=
    {.yToVC, .qToVC, .cBottleneck} ∪
    (Finset.univ.biUnion fun b : Bool => Finset.univ.image (MatroidE.srcToTap b)) ∪
    (Finset.univ.biUnion fun s : AuxIdx M => Finset.univ.image (MatroidE.srcToAuxHop s)) ∪
    (Finset.univ.biUnion fun s : AuxIdx M => Finset.univ.image (MatroidE.auxHopToSink s)) ∪
    (Finset.univ.biUnion fun b : Bool => Finset.univ.image (MatroidE.tapToT0 b)) ∪
    (Finset.univ.biUnion fun j : Fin M.totalRank => Finset.univ.image (MatroidE.xToVRelay j)) ∪
    Finset.univ.image MatroidE.vBottleneck ∪
    Finset.univ.image MatroidE.vToWRelay ∪
    Finset.univ.image MatroidE.yToWRelay ∪
    Finset.univ.image MatroidE.wBottleneck ∪
    (Finset.univ.biUnion fun j : Fin (M.totalRank + 1) => Finset.univ.image (MatroidE.bToBasis j)) ∪
    Finset.univ.image MatroidE.yToBasis ∪
    (Finset.univ.biUnion fun F : BasisSub M => Finset.univ.image (MatroidE.vToBasis F)) ∪
    (Finset.univ.biUnion fun j : Fin (M.totalRank + 1) => Finset.univ.image (MatroidE.bToSwap j)) ∪
    Finset.univ.image MatroidE.yToSwap ∪
    (Finset.univ.biUnion fun p : BasisSwapSub M => Finset.univ.image (MatroidE.vToSwap p)) ∪
    Finset.univ.image MatroidE.wToSwap ∪
    Finset.univ.image MatroidE.wToVDep ∪
    (Finset.univ.biUnion fun p : DepSub M => Finset.univ.image (MatroidE.vToVDep p)) ∪
    Finset.univ.image MatroidE.qToVDep ∪
    Finset.univ.image MatroidE.dBottleneck
  refine ⟨s, fun e => ?_⟩
  cases e <;> simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_apply_eq_apply,
    or_true, true_or] <;>
    first
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩)))))))))))))))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩))))))))))))))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩)))))))))))))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩))))))))))))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩)))))))))))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩))))))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩))))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩)))))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩)))))
    | exact Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩))

/-- Canonical equivalence `MatroidV M ≃ Fin (Fintype.card (MatroidV M))`. -/
noncomputable def equivMatroidV (M : FiniteMatroid a) : MatroidV M ≃ Fin (Fintype.card (MatroidV M)) :=
  Fintype.equivFin (MatroidV M)

/-- Canonical equivalence `MatroidE M ≃ Fin (Fintype.card (MatroidE M))`. -/
noncomputable def equivMatroidE (M : FiniteMatroid a) : MatroidE M ≃ Fin (Fintype.card (MatroidE M)) :=
  Fintype.equivFin (MatroidE M)

/-- Sink predicate on `MatroidV M`. -/
def MatroidV.isSink {M : FiniteMatroid a} : MatroidV M → Bool
  | .t0 => true
  | .tBasis _ => true
  | .tSwap _ => true
  | .tAux _ => true
  | _ => false

/-- Source tap `Z_A` (`isB = false`) or `Z_B` (`isB = true`) in `Fin (Fintype.card (MatroidE M))`. -/
noncomputable def matroidTap (M : FiniteMatroid a) (isB : Bool) :
    Finset (Fin (Fintype.card (MatroidE M))) :=
  Finset.univ.image (fun j : Fin (M.totalRank + 1) => equivMatroidE M (.srcToTap isB j))

/-- The simple unit-capacity wiretap DAG `G_M` for a finite matroid `M`. -/
noncomputable def matroidDAG (M : FiniteMatroid a) : WiretapDAG where
  numV := Fintype.card (MatroidV M)
  numE := Fintype.card (MatroidE M)
  tail := fun e => equivMatroidV M ((equivMatroidE M).symm e).tailV
  head := fun e => equivMatroidV M ((equivMatroidE M).symm e).headV
  source := equivMatroidV M .src
  sinks := Finset.univ.filter (fun v => ((equivMatroidV M).symm v).isSink)
  wiretaps := {matroidTap M false, matroidTap M true}
  topoOrd := fun v => ((equivMatroidV M).symm v).level
  acyclic := fun e => by
    simp only [Equiv.symm_apply_apply]
    exact MatroidE.acyclic _
  sinks_nonempty := ⟨equivMatroidV M .t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MatroidV.isSink]⟩⟩
  source_not_sink := by
    rw [Finset.mem_filter]
    rintro ⟨_, h⟩
    simp [MatroidV.isSink] at h
  wiretaps_nonempty := ⟨matroidTap M false, by simp⟩

/-- `matroidDAG M` is a simple DAG (no parallel edges). -/
theorem matroidDAG_isSimple (M : FiniteMatroid a) : (matroidDAG M).IsSimple := by
  intro e₁ e₂ ht hh
  simp only [matroidDAG] at ht hh
  have ht' := (equivMatroidV M).injective ht
  have hh' := (equivMatroidV M).injective hh
  have he := MatroidE.simple _ _ ht' hh'
  exact (equivMatroidE M).symm.injective he

/-- `matroidDAG M` has two disjoint source-edge wiretap sets `Z_A, Z_B` of exact size `L = r + 1`. -/
theorem matroidDAG_two_source_taps (M : FiniteMatroid a) :
    let Z_A := matroidTap M false
    let Z_B := matroidTap M true
    (matroidDAG M).wiretaps = {Z_A, Z_B} ∧
    Z_A ⊆ (matroidDAG M).outEdges (matroidDAG M).source ∧
    Z_B ⊆ (matroidDAG M).outEdges (matroidDAG M).source ∧
    Disjoint Z_A Z_B ∧
    Z_A.card = M.totalRank + 1 ∧
    Z_B.card = M.totalRank + 1 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    let e0 : Fin (matroidDAG M).numE := (equivMatroidE M) (MatroidE.srcToTap false j)
    exact (Finset.mem_filter (s := Finset.univ)
      (p := fun e : Fin (matroidDAG M).numE => (matroidDAG M).tail e = (matroidDAG M).source)
      (a := e0)).mpr ⟨Finset.mem_univ _, by simp [e0, matroidDAG, MatroidE.tailV]⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    let e0 : Fin (matroidDAG M).numE := (equivMatroidE M) (MatroidE.srcToTap true j)
    exact (Finset.mem_filter (s := Finset.univ)
      (p := fun e : Fin (matroidDAG M).numE => (matroidDAG M).tail e = (matroidDAG M).source)
      (a := e0)).mpr ⟨Finset.mem_univ _, by simp [e0, matroidDAG, MatroidE.tailV]⟩
  · rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_image.mp heA with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp heB with ⟨j₂, _, hEq⟩
    have := (equivMatroidE M).injective hEq
    exact Bool.noConfusion (MatroidE.srcToTap.inj this).1
  · unfold matroidTap
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (MatroidE.srcToTap.inj ((equivMatroidE M).injective h)).2)]
    simp
  · unfold matroidTap
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (MatroidE.srcToTap.inj ((equivMatroidE M).injective h)).2)]
    simp

end MatroidDAGDef

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
