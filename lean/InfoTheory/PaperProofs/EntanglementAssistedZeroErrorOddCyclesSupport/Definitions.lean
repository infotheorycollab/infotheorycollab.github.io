import InfoTheory.Core.ZeroError
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.MatrixHelpers
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Operational Capacities and Packing Relaxations

Formalizes Definition 1 and the graph/ensemble preliminaries of Section 2:
- `EAZeroErrorCode`, `alphaStar` ($\alpha_*(G)$)
- `QuantumIndepCode`, `alphaQ` ($\alpha_q(G)$)
- `ProjPacking`, `alphaP` ($\alpha_p(G)$)
- `StateWeightedPacking`, `betaStar` ($\beta_*(G)$)
- `FracEACode`, `alphaStarFrac` ($\alpha_*^{\mathrm{frac}}(G)$)
- `GOrthogonalEnsemble`, `IsPOVM`, `optDiscrimProb` ($P_{\mathrm{succ}}^{\mathrm{opt}}$)
- `fracCliqueCoverNumber` ($\bar{\chi}_f(G)$), `disjointCopies` ($r \cdot G$),
  `nonNeighborSubgraph` ($G[N^c(x)]$).
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

open InfoTheory

/-- `x ≃_G y`: equal or adjacent in `G`. -/
def adjOrEq {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  x = y ∨ G.Adj x y

/-- Disjoint union `r · G := \overline{K_r} ⊠ G` of `r` copies of `G`. -/
def disjointCopies {V : Type*} (r : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin r × V) :=
  strongProd (⊥ : SimpleGraph (Fin r)) G

/-- The induced subgraph `G[N^c(x)]` on non-neighbors of `x`. -/
def nonNeighborSubgraph {V : Type*} (G : SimpleGraph V) (x : V) :
    SimpleGraph { u : V // u ≠ x ∧ ¬ G.Adj u x } :=
  G.induce { u : V | u ≠ x ∧ ¬ G.Adj u x }

/-- A fractional clique cover of `G` with `t` cliques `K_j` and nonnegative weights `w_j`. -/
structure FracCliqueCover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  numCliques : ℕ
  clique : Fin numCliques → Finset V
  weight : Fin numCliques → ℝ
  isClique : ∀ j, G.IsClique (clique j : Set V)
  nonneg : ∀ j, 0 ≤ weight j
  covers : ∀ x : V, 1 ≤ ∑ j : Fin numCliques, if x ∈ clique j then weight j else 0

/-- Fractional clique cover number `\bar{\chi}_f(G)`. -/
noncomputable def fracCliqueCoverNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  sInf { s : ℝ | ∃ C : FracCliqueCover G, s = ∑ j : Fin C.numCliques, C.weight j }

/-- An entanglement-assisted (EA) zero-error code of size `m` in dimension `d` on `G`. -/
structure EAZeroErrorCode {V : Type*} [Fintype V] (G : SimpleGraph V) (m d : ℕ) where
  hm : 0 < m
  hd : 0 < d
  S : Fin m → V → Matrix (Fin d) (Fin d) ℂ
  H : Matrix (Fin d) (Fin d) ℂ
  pos : ∀ i x, (S i x).PosSemidef
  sum_eq : ∀ i, ∑ x : V, S i x = H
  trace_H : H.trace = 1
  ortho : ∀ i j x y, i ≠ j → adjOrEq G x y → S i x * S j y = 0

/-- Entanglement-assisted independence number `\alpha_*(G)`. -/
noncomputable def alphaStar {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup { m : ℕ | ∃ d : ℕ, Nonempty (EAZeroErrorCode G m d) }

/-- A projective quantum independence code of size `m` in dimension `d` on `G`. -/
structure QuantumIndepCode {V : Type*} [Fintype V] (G : SimpleGraph V) (m d : ℕ) where
  hm : 0 < m
  hd : 0 < d
  E : Fin m → V → Matrix (Fin d) (Fin d) ℂ
  herm : ∀ i x, (E i x).IsHermitian
  idemp : ∀ i x, E i x * E i x = E i x
  sum_eq : ∀ i, ∑ x : V, E i x = 1
  ortho : ∀ i j x y, i ≠ j → adjOrEq G x y → E i x * E j y = 0

/-- Quantum independence number `\alpha_q(G)`. -/
noncomputable def alphaQ {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup { m : ℕ | ∃ d : ℕ, Nonempty (QuantumIndepCode G m d) }

/-- A projective packing of `G` in dimension `d`. -/
structure ProjPacking {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) where
  hd : 0 < d
  P : V → Matrix (Fin d) (Fin d) ℂ
  herm : ∀ x, (P x).IsHermitian
  idemp : ∀ x, P x * P x = P x
  ortho : ∀ x y, G.Adj x y → P x * P y = 0

/-- Projective packing number `\alpha_p(G)`. -/
noncomputable def alphaP {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup { r : ℝ | ∃ (d : ℕ) (C : ProjPacking G d),
    r = (∑ x : V, (C.P x).trace.re) / (d : ℝ) }

/-- A state-weighted orthogonal packing of `G` in dimension `d`. -/
structure StateWeightedPacking {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) where
  hd : 0 < d
  M : V → Matrix (Fin d) (Fin d) ℂ
  H : Matrix (Fin d) (Fin d) ℂ
  pos : ∀ x, (M x).PosSemidef
  le_H : ∀ x, (H - M x).PosSemidef
  trace_H_pos : 0 < H.trace.re
  ortho : ∀ x y, G.Adj x y → M x * M y = 0

/-- State-weighted orthogonal packing number `\beta_*(G)`. -/
noncomputable def betaStar {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup { r : ℝ | ∃ (d : ℕ) (C : StateWeightedPacking G d),
    r = (∑ x : V, (C.M x).trace.re) / C.H.trace.re }

/-- A fractional entanglement-assisted packing code on `G`. -/
structure FracEACode {V : Type*} [Fintype V] (G : SimpleGraph V) (m d : ℕ) where
  hm : 0 < m
  hd : 0 < d
  S : Fin m → V → Matrix (Fin d) (Fin d) ℂ
  H : Matrix (Fin d) (Fin d) ℂ
  pos : ∀ i x, (S i x).PosSemidef
  sum_le : ∀ i, (H - ∑ x : V, S i x).PosSemidef
  trace_H_pos : 0 < H.trace.re
  ortho : ∀ i j x y, i ≠ j → adjOrEq G x y → S i x * S j y = 0

/-- Fractional entanglement-assisted packing number `\alpha_*^{\mathrm{frac}}(G)`. -/
noncomputable def alphaStarFrac {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup { r : ℝ | ∃ (m d : ℕ) (C : FracEACode G m d),
    r = (∑ i : Fin m, ∑ x : V, (C.S i x).trace.re) / C.H.trace.re }

/-- A `G`-orthogonal quantum ensemble on `ℂ^d`. -/
structure GOrthogonalEnsemble {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) where
  hd : 0 < d
  M : V → Matrix (Fin d) (Fin d) ℂ
  pos : ∀ x, (M x).PosSemidef
  sum_trace_one : ∑ x : V, (M x).trace.re = 1
  ortho : ∀ x y, G.Adj x y → M x * M y = 0

/-- A finite POVM on `ℂ^d` indexed by `V`. -/
def IsPOVM (V : Type*) [Fintype V] {d : ℕ} (Y : V → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ x, (Y x).PosSemidef) ∧ ∑ x : V, Y x = 1

/-- Optimal minimum-error discrimination probability `P_{\mathrm{succ}}^{\mathrm{opt}}({M_x})`. -/
noncomputable def optDiscrimProb {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (E : GOrthogonalEnsemble G d) : ℝ :=
  sSup { r : ℝ | ∃ Y : V → Matrix (Fin d) (Fin d) ℂ,
    IsPOVM V Y ∧ r = ∑ x : V, (Y x * E.M x).trace.re }

/-- Every orthogonal projection (`Pᴴ = P` and `P * P = P`) is positive semidefinite. -/
lemma posSemidef_of_herm_idemp {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hH : P.IsHermitian) (hI : P * P = P) : P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hH.eq, hI]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- In a `QuantumIndepCode`, projections for the same message `i` and distinct vertices `x ≠ y`
    are pairwise orthogonal (`E_{i,x} E_{i,y} = 0`), because `∑_z E_{i,z} = I_d`. -/
lemma quantumIndepCode_same_msg_ortho {V : Type*} [Fintype V] {G : SimpleGraph V} {m d : ℕ}
    (C : QuantumIndepCode G m d) (i : Fin m) {x y : V} (hxy : x ≠ y) :
    C.E i x * C.E i y = 0 := by
  classical
  have hpos : ∀ z : V, (C.E i z).PosSemidef :=
    fun z => posSemidef_of_herm_idemp (C.herm i z) (C.idemp i z)
  have hsum : ∑ z ∈ Finset.univ.erase x, C.E i z = 1 - C.E i x := by
    have h1 := Finset.add_sum_erase Finset.univ (fun z => C.E i z) (Finset.mem_univ x)
    rw [C.sum_eq i] at h1
    exact eq_sub_of_add_eq' h1
  have hconj : ∑ z ∈ Finset.univ.erase x, C.E i x * C.E i z * C.E i x = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_sub, Matrix.mul_one, C.idemp i x,
      sub_self, Matrix.zero_mul]
  have htr : ∑ z ∈ Finset.univ.erase x, (C.E i x * C.E i z * C.E i x).trace.re = 0 := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) hconj
    simpa [Matrix.trace_sum, Complex.re_sum] using h
  have hnn : ∀ z ∈ Finset.univ.erase x, 0 ≤ (C.E i x * C.E i z * C.E i x).trace.re := by
    intro z _
    have hpsd : (C.E i x * C.E i z * C.E i x).PosSemidef := by
      have h1 : C.E i x * C.E i z * C.E i x = C.E i x * C.E i z * (C.E i x)ᴴ := by
        rw [(C.herm i x).eq]
      rw [h1]
      exact (hpos z).mul_mul_conjTranspose_same (C.E i x)
    exact trace_re_nonneg_of_posSemidef hpsd
  have hy_tr : (C.E i x * C.E i y * C.E i x).trace.re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htr y (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
  have hprod : ((C.E i x * C.E i y)ᴴ * (C.E i x * C.E i y)).trace.re = 0 := by
    rw [Matrix.conjTranspose_mul, (C.herm i x).eq, (C.herm i y).eq]
    have hcyc : (C.E i y * C.E i x * (C.E i x * C.E i y)).trace =
        (C.E i x * C.E i y * C.E i x).trace := by
      calc (C.E i y * C.E i x * (C.E i x * C.E i y)).trace
          = (C.E i y * (C.E i x * C.E i x) * C.E i y).trace := by simp only [Matrix.mul_assoc]
        _ = (C.E i y * C.E i x * C.E i y).trace := by rw [C.idemp i x]
        _ = (C.E i x * C.E i y * C.E i y).trace := by
            rw [Matrix.trace_mul_comm (C.E i y * C.E i x) (C.E i y), ← Matrix.mul_assoc,
              Matrix.trace_mul_comm (C.E i y * C.E i y) (C.E i x), Matrix.mul_assoc]
        _ = (C.E i x * (C.E i y * C.E i y)).trace := by simp only [Matrix.mul_assoc]
        _ = (C.E i x * C.E i y).trace := by rw [C.idemp i y]
        _ = (C.E i x * C.E i x * C.E i y).trace := by rw [C.idemp i x]
        _ = (C.E i x * C.E i y * C.E i x).trace := by
            rw [Matrix.trace_mul_comm (C.E i x * C.E i x) (C.E i y), ← Matrix.mul_assoc,
              Matrix.trace_mul_comm (C.E i y * C.E i x) (C.E i x), Matrix.mul_assoc]
    rw [hcyc, hy_tr]
  have h0 : (C.E i x * C.E i y)ᴴ * (C.E i x * C.E i y) = 0 :=
    posSemidef_eq_zero_of_trace_re_eq_zero (Matrix.posSemidef_conjTranspose_mul_self _) hprod
  ext a b
  have hsum_sq : ∑ r : Fin d, ∑ s : Fin d, ‖(C.E i x * C.E i y) r s‖ ^ 2 = 0 := by
    rw [← trace_conjTranspose_mul_self_re, h0]; simp
  have ha : ∑ s : Fin d, ‖(C.E i x * C.E i y) a s‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg fun s _ => sq_nonneg _)).mp
      hsum_sq a (Finset.mem_univ a)
  have hab : ‖(C.E i x * C.E i y) a b‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg _)).mp ha b (Finset.mem_univ b)
  simpa using hab

end InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles
