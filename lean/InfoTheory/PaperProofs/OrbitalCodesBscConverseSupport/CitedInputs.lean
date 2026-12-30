import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Atoms
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Published group-theoretic results used as explicit hypotheses (never as axioms).

Each input is a named `Prop` stated for *all* finite groups, in the coset form: for a finite
group `X` and a subgroup `Y`, the group `X / core_X(Y)` is the permutation group induced by `X`
on the `[X : Y]` cosets of `Y`, so `[X : core_X(Y)]` is the order of that permutation group, and
`Y` is maximal exactly when the action is primitive.

* `DixonSolvableBound` — Dixon (1967): a solvable subgroup of `S_d` has order at most
  `24^{(d-1)/3}`. We use the weaker consequence `4^{d-1}`.
* `PalfyPrimitiveBound` — Pálfy (1982) and Wolf (1982): a primitive solvable permutation group
  of degree `d` has order at most `24^{-1/3} d^{3.24399…}`. We use the weaker consequence `d^4`.
* `HLMBaseBound` — Halasi, Liebeck and Maróti (2019), Corollary 1.3: a primitive permutation
  group of degree `n` not containing `Alt(n)` has a base of size at most `max(√n, 25)`.

Each statement is checked on one instance (`dixonSolvableBound_instance`,
`palfyPrimitiveBound_instance`), the group of order two. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

universe u

/-- **Dixon's bound for solvable permutation groups** (J. D. Dixon, "The Fitting subgroup of a
linear solvable group", J. Austral. Math. Soc. 7 (1967), Theorem 3: a solvable subgroup of
`S_n` has order at most `a^{n-1}`, `a = 24^{1/3}`; published version read), coset form and weakened from
`24^{(d-1)/3}` to `4^{d-1}`: for every finite solvable group `X` and every subgroup `Y`,
`[X : core_X(Y)] ≤ 4^{[X : Y] - 1}`. -/
def DixonSolvableBound : Prop :=
  ∀ (X : Type u) [Group X] [Finite X], Group.IsSolvable X → ∀ Y : Subgroup X,
    Y.normalCore.index ≤ 4 ^ (Y.index - 1)

/-- **Pálfy's bound for primitive solvable groups** (P. P. Pálfy, "A polynomial bound for the
orders of primitive solvable groups", J. Algebra 77 (1982); T. R. Wolf, "Solvable and
nilpotent subgroups of `GL(n, q^m)`", Canad. J. Math. 34 (1982), Corollary 3.3: a solvable
primitive subgroup of `S_m` has order at most `m^{α+1} / 24^{1/3}`, `α + 1 = 3.24399…`;
published version read), coset form and weakened from
`24^{-1/3} d^{3.24399…}` to `d^4`: for every finite solvable group `X` and every maximal
subgroup `Y`, `[X : core_X(Y)] ≤ [X : Y]^4`. -/
def PalfyPrimitiveBound : Prop :=
  ∀ (X : Type u) [Group X] [Finite X], Group.IsSolvable X → ∀ Y : Subgroup X, IsCoatom Y →
    Y.normalCore.index ≤ Y.index ^ 4

/-- The conclusion of `DixonSolvableBound` holds in the group of order two, for every subgroup. -/
theorem dixonSolvableBound_instance (Y : Subgroup (Multiplicative (ZMod 2))) :
    Y.normalCore.index ≤ 4 ^ (Y.index - 1) := by
  have hcore : Y.normalCore = Y := by
    have : Y.Normal := inferInstance
    exact Y.normalCore_eq_self
  rw [hcore]
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by simp
  have hdvd : Y.index ∣ 2 := by have := Y.index_dvd_card; rwa [hcard] at this
  have hle : Y.index ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : Y.index <;> simp_all

/-- The conclusion of `PalfyPrimitiveBound` holds in the group of order two, for every
subgroup. -/
theorem palfyPrimitiveBound_instance (Y : Subgroup (Multiplicative (ZMod 2))) :
    Y.normalCore.index ≤ Y.index ^ 4 := by
  have hcore : Y.normalCore = Y := by
    have : Y.Normal := inferInstance
    exact Y.normalCore_eq_self
  rw [hcore]
  have hpos : 0 < Y.index := Subgroup.index_pos
  calc Y.index = Y.index ^ 1 := (pow_one _).symm
    _ ≤ Y.index ^ 4 := Nat.pow_le_pow_right hpos (by norm_num)

open Classical in
/-- **Halasi–Liebeck–Maróti base-size bound** (Z. Halasi, M. W. Liebeck, A. Maróti, "Base sizes
of primitive groups: bounds with explicit constants", J. Algebra 521 (2019), Corollary 1.3;
arXiv:1802.06972v1 read): a primitive permutation group of degree `n` that does not contain
`Alt(n)` has a base of size at most `max(√n, 25)`. Coset form: `X` acts primitively on the
cosets of a maximal subgroup `Y`, with kernel `core_X(Y)`; a base of `b` points `g_i Y` is a
family of `b` conjugates `g_i Y g_i⁻¹` whose intersection lies in `core_X(Y)`. -/
def HLMBaseBound : Prop :=
  ∀ (X : Type u) [Group X] [Finite X] (Y : Subgroup X), IsCoatom Y →
    (letI : Fintype (X ⧸ Y) := Fintype.ofFinite _
     ¬ (alternatingGroup (X ⧸ Y) ≤ (MulAction.toPermHom X (X ⧸ Y)).range)) →
    ∃ (b : ℕ) (g : Fin b → X), (b : ℝ) ≤ max (Real.sqrt Y.index) 25 ∧
      ⨅ i, Y.map (MulAut.conj (g i)).toMonoidHom ≤ Y.normalCore

/-- The conclusion of `HLMBaseBound` holds for the trivial subgroup of the group of order two
(base `{1}`). -/
theorem hlmBaseBound_instance :
    ∃ (b : ℕ) (g : Fin b → Multiplicative (ZMod 2)),
      (b : ℝ) ≤ max (Real.sqrt (⊥ : Subgroup (Multiplicative (ZMod 2))).index) 25 ∧
      ⨅ i, (⊥ : Subgroup (Multiplicative (ZMod 2))).map (MulAut.conj (g i)).toMonoidHom ≤
        (⊥ : Subgroup (Multiplicative (ZMod 2))).normalCore := by
  refine ⟨1, fun _ => 1, ?_, ?_⟩
  · push_cast
    exact le_max_of_le_right (by norm_num)
  · refine (iInf_le _ 0).trans ?_
    rw [Subgroup.map_bot]
    exact bot_le

/-- **Subgroups of index `n` in `A_n` and `S_n`** (Dixon and Mortimer, *Permutation Groups*,
GTM 163, Springer, 1996, Chapter 5, Section 2; not read directly. Restatements read:
N. Caplinger, "Large totally symmetric sets", arXiv:2208.09050v1, Section 4, fact (2): "For
`n ≠ 6`, every index `n` subgroup of `S_n` is a point stabilizer", citing Dixon–Mortimer
Ch. 5 §2; J. Guo, Y. Liu, H. Xiong, "Abelian composition factors of finite rational groups",
arXiv:2610.09368v1, Lemma 9.9: for `n ≥ 9` a proper subgroup of `A_n` is a point stabilizer
or has index at least `C(n, 2)`, from Dixon–Mortimer Theorem 5.2A with `r = 2`). Stated for
`n ≥ 9` (the published range is `n ≥ 5`, `n ≠ 6`): if `Alt(Ω) ≤ Y ≤ Sym(Ω)` (so `Y` is `A_n` or
`S_n`) and `V ≤ Y` has index `n = |Ω|`, then `V` is the stabilizer in `Y` of a point. -/
def AltIndexStab : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] [DecidableEq Ω], 9 ≤ Fintype.card Ω →
    ∀ Y V : Subgroup (Equiv.Perm Ω), alternatingGroup Ω ≤ Y → V ≤ Y →
      V.relIndex Y = Fintype.card Ω →
        ∃ ω : Ω, V = Y ⊓ MulAction.stabilizer (Equiv.Perm Ω) ω

/-- `AltIndexStab` is not vacuous: on nine points, the stabilizer of a point in `S_9` meets
its hypotheses (index `9`) and its conclusion. -/
theorem altIndexStab_instance :
    alternatingGroup (Fin 9) ≤ (⊤ : Subgroup (Equiv.Perm (Fin 9))) ∧
      (MulAction.stabilizer (Equiv.Perm (Fin 9)) (0 : Fin 9)).relIndex ⊤ = Fintype.card (Fin 9) ∧
      ∃ ω : Fin 9, MulAction.stabilizer (Equiv.Perm (Fin 9)) (0 : Fin 9) =
        ⊤ ⊓ MulAction.stabilizer (Equiv.Perm (Fin 9)) ω := by
  refine ⟨le_top, ?_, ⟨0, by rw [top_inf_eq]⟩⟩
  rw [Subgroup.relIndex_top_right, MulAction.index_stabilizer_of_transitive,
    Nat.card_eq_fintype_card]

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
