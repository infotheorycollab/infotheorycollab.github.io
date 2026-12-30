import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CitedInputs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Coordinate form of the finite censored fixed-output linear program. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

/-- An edge between two successive-in-order vertices of a finite censored DAG. -/
abbrev Edge (n : ℕ) := {e : Fin (n + 2) × Fin (n + 2) // e.1 < e.2}

/-- An edge coordinate, interpreted as zero for a pair outside the DAG. -/
def edgeEval (n i j : ℕ) : (Edge n → ℝ) →ₗ[ℝ] ℝ :=
  if h : i < j ∧ j ≤ n + 1 then
    LinearMap.proj (⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h.1⟩ : Edge n)
  else 0

/-- The net outflow at an ordinary vertex. -/
def conservationEval (n i : ℕ) : (Edge n → ℝ) →ₗ[ℝ] ℝ :=
  (∑ j ∈ Finset.Icc (i + 1) (n + 1), edgeEval n i j) -
    ∑ k ∈ Finset.range i, edgeEval n k i

/-- The weighted incoming mass at an output vertex. -/
def outputEval (q : ℝ) (n j : ℕ) : (Edge n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ Finset.range j, censoredWeight q n i j • edgeEval n i j

/-- The LP objective, the negative censored conditional entropy. -/
def objectiveEval (q : ℝ) (n : ℕ) : (Edge n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j ∈ Finset.Icc 1 (n + 1), ∑ i ∈ Finset.range j,
    (-negMulLog (censoredWeight q n i j)) • edgeEval n i j

/-- The two systems of equality constraints, net outflow and output mass. -/
def constraintEval (q : ℝ) (n : ℕ) : (Edge n → ℝ) →ₗ[ℝ] ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
  (LinearMap.pi (fun i : Fin (n + 1) => conservationEval n (i : ℕ))).prod
    (LinearMap.pi (fun j : Fin (n + 1) => outputEval q n ((j : ℕ) + 1)))

variable {q : ℝ} {n : ℕ}

/-- The proper edge entries of the existing censored flow representation. -/
def coordinates (F : CensoredFlow q n) (e : Edge n) : ℝ := F.pi e.1.1 e.1.2

theorem edgeEval_coordinates (F : CensoredFlow q n) (i j : ℕ) :
    edgeEval n i j F.coordinates = F.pi i j := by
  by_cases hij : i < j ∧ j ≤ n + 1
  · simp [edgeEval, hij, coordinates]
  · rw [edgeEval, dif_neg hij]
    change 0 = F.pi i j
    by_cases h : j ≤ i
    · exact (F.upper i j h).symm
    · exact (F.bound i j (by omega)).symm

theorem outputEval_coordinates (F : CensoredFlow q n) (j : ℕ) :
    outputEval q n j F.coordinates = F.outP j := by
  simp only [outputEval, CensoredFlow.outP, LinearMap.sum_apply, LinearMap.smul_apply,
    F.edgeEval_coordinates, smul_eq_mul, mul_comm]

theorem objectiveEval_coordinates (F : CensoredFlow q n) :
    objectiveEval q n F.coordinates = -F.condEnt := by
  simp only [objectiveEval, CensoredFlow.condEnt, LinearMap.sum_apply, LinearMap.smul_apply,
    F.edgeEval_coordinates, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, mul_comm]

theorem conservationEval_coordinates (F : CensoredFlow q n) (i : ℕ) (hi : i ≤ n) :
    conservationEval n i F.coordinates = if i = 0 then 1 else 0 := by
  simp only [conservationEval, LinearMap.sub_apply, LinearMap.sum_apply, F.edgeEval_coordinates,
    F.out_sum i hi]
  by_cases h : i = 0
  · subst i
    simp [F.rho_zero]
  · simp [F.in_sum i (by omega) (by omega), h]

/-- Any nonnegative coordinate vector with the correct net outflow defines
an actual censored unit flow. -/
def ofCoordinates (x : Edge n → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hC : ∀ i : ℕ, i ≤ n → conservationEval n i x = if i = 0 then 1 else 0) : CensoredFlow q n where
  pi i j := edgeEval n i j x
  rho i := if i = 0 then 1 else ∑ k ∈ Finset.range i, edgeEval n k i x
  nonneg i j := by
    unfold edgeEval
    split_ifs
    · exact hx _
    · exact le_rfl
  upper i j hij := by simp [edgeEval, not_lt_of_ge hij]
  bound i j hj := by simp [edgeEval, not_le_of_gt hj]
  rho_zero := by simp
  out_sum i hi := by
    have h := hC i hi
    simp only [conservationEval, LinearMap.sub_apply, LinearMap.sum_apply] at h
    by_cases h0 : i = 0
    · subst i
      simpa using h
    · rw [if_neg h0] at h ⊢
      exact sub_eq_zero.mp h
  in_sum j hj _ := by simp [show j ≠ 0 by omega]

theorem coordinates_ofCoordinates (x : Edge n → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hC : ∀ i : ℕ, i ≤ n → conservationEval n i x = if i = 0 then 1 else 0) :
    (ofCoordinates (q := q) x hx hC).coordinates = x := by
  funext e
  obtain ⟨⟨i, j⟩, hij⟩ := e
  have hj : (j : ℕ) ≤ n + 1 := by have := j.isLt; omega
  have hi : (i : ℕ) < (j : ℕ) := hij
  simp [coordinates, ofCoordinates, edgeEval, hi, hj]

/-- The LP fibre of an existing censored flow is exactly the set of
nonnegative coordinate vectors of censored flows with its output law. -/
theorem exists_coordinates_of_constraintEval (F : CensoredFlow q n) (x : Edge n → ℝ)
    (hx : ∀ e, 0 ≤ x e) (h : constraintEval q n x = constraintEval q n F.coordinates) :
    ∃ G : CensoredFlow q n, G.coordinates = x ∧
      ∀ j, 1 ≤ j → j ≤ n + 1 → G.outP j = F.outP j := by
  have hC (i : ℕ) (hi : i ≤ n) : conservationEval n i x = if i = 0 then 1 else 0 := by
    let k : Fin (n + 1) := ⟨i, by omega⟩
    have hEq := congrFun (congrArg Prod.fst h) k
    change conservationEval n i x = conservationEval n i F.coordinates at hEq
    exact hEq.trans (F.conservationEval_coordinates i hi)
  let G : CensoredFlow q n := ofCoordinates x hx hC
  have hG : G.coordinates = x := coordinates_ofCoordinates x hx hC
  refine ⟨G, hG, fun j hj hjn => ?_⟩
  let k : Fin (n + 1) := ⟨j - 1, by omega⟩
  have hEq := congrFun (congrArg Prod.snd h) k
  change outputEval q n (j - 1 + 1) x = outputEval q n (j - 1 + 1) F.coordinates at hEq
  rw [show j - 1 + 1 = j by omega, ← hG, G.outputEval_coordinates, F.outputEval_coordinates] at hEq
  exact hEq

private theorem edge_le_visit (F : CensoredFlow q n) {i j : ℕ} (hij : i < j) (hj : j ≤ n + 1) :
    F.pi i j ≤ F.rho i := by
  rw [← F.out_sum i (by omega)]
  exact Finset.single_le_sum (fun k _ => F.nonneg i k) (Finset.mem_Icc.mpr ⟨hij, hj⟩)

private theorem visit_le_pow (F : CensoredFlow q n) {j : ℕ} (hj : j ≤ n + 1) : F.rho j ≤ (2 : ℝ) ^ j := by
  have hgeom (k : ℕ) : (∑ i ∈ Finset.range k, (2 : ℝ) ^ i) = 2 ^ k - 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj0 : j = 0
    · simp [hj0, F.rho_zero]
    rw [← F.in_sum j (by omega) hj]
    calc
      _ ≤ ∑ i ∈ Finset.range j, (2 : ℝ) ^ i := Finset.sum_le_sum (fun i hi => by
        have hij := Finset.mem_range.mp hi
        exact (F.edge_le_visit hij hj).trans (ih i hij (hij.le.trans hj)))
      _ ≤ _ := by rw [hgeom]; linarith

/-- All feasible censored edge vectors share a compact bounding box. -/
theorem coordinates_mem_box (F : CensoredFlow q n) :
    F.coordinates ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (2 ^ (n + 1))) := by
  intro e _
  refine ⟨F.nonneg _ _, ?_⟩
  obtain ⟨⟨i, j⟩, hij⟩ := e
  have hj : (j : ℕ) ≤ n + 1 := by have := j.isLt; omega
  have hij' : (i : ℕ) < (j : ℕ) := hij
  have hi : (i : ℕ) ≤ n + 1 := hij'.le.trans hj
  exact ((F.edge_le_visit hij' hj).trans (F.visit_le_pow hi)).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)

/-- The coordinate linear program attains its maximum at every feasible
censored output. -/
theorem exists_maximizing_coordinates (F : CensoredFlow q n) :
    ∃ x : Edge n → ℝ, (∀ e, 0 ≤ x e) ∧ constraintEval q n x = constraintEval q n F.coordinates ∧
      ∀ y : Edge n → ℝ, (∀ e, 0 ≤ y e) → constraintEval q n y = constraintEval q n F.coordinates →
        objectiveEval q n y ≤ objectiveEval q n x := by
  let A := constraintEval q n
  let c := objectiveEval q n
  let K := {x : Edge n → ℝ | (∀ e, 0 ≤ x e) ∧ A x = A F.coordinates}
  have hne : K.Nonempty := ⟨F.coordinates, fun e => F.nonneg e.1.1 e.1.2, rfl⟩
  have hClosed : IsClosed K := by
    have heq : K = (⋂ e : Edge n, {x : Edge n → ℝ | 0 ≤ x e}) ∩ {x | A x = A F.coordinates} := by
      ext x
      simp [K]
    rw [heq]
    exact (isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))).inter
      (isClosed_eq A.continuous_of_finiteDimensional continuous_const)
  have hB : K ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (2 ^ (n + 1))) := by
    intro x hx
    obtain ⟨G, hG, _⟩ := F.exists_coordinates_of_constraintEval x hx.1 hx.2
    rw [← hG]
    exact G.coordinates_mem_box
  have hcompact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hClosed hB
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hne c.continuous_of_finiteDimensional.continuousOn
  exact ⟨x, hx.1, hx.2, fun y hy hA => hmax ⟨hy, hA⟩⟩

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``CensoredFlow.objectiveEval_coordinates, ``CensoredFlow.exists_coordinates_of_constraintEval,
      ``CensoredFlow.exists_maximizing_coordinates] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
