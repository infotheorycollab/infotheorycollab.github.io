import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CitedInputs

/-! Strictly positive feasible perturbations on every finite censored DAG. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

private def futureVisit (n i : ℕ) : ℝ :=
  if i = 0 then 1 else ((n + 2 - i : ℕ) : ℝ)⁻¹

private lemma futureVisit_nonneg (n i : ℕ) : 0 ≤ futureVisit n i := by
  unfold futureVisit
  split_ifs <;> positivity

private lemma futureVisit_pos (n i : ℕ) (hi : i ≤ n + 1) : 0 < futureVisit n i := by
  unfold futureVisit
  split_ifs
  · exact zero_lt_one
  · exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))

private lemma futureVisit_in_sum (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n + 1) :
    (∑ i ∈ Finset.range j, futureVisit n i / ((n + 1 - i : ℕ) : ℝ)) = futureVisit n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst j
      simp [futureVisit, one_div]
    have hj1 : 1 ≤ j := by omega
    rw [Finset.sum_range_succ, ih hj1 (by omega)]
    have hsub : n + 2 - (j + 1) = n + 1 - j := by omega
    have hadd : n + 2 - j = n + 1 - j + 1 := by omega
    simp only [futureVisit, hj0, Nat.succ_ne_zero, ↓reduceIte, hsub, hadd, Nat.cast_add,
      Nat.cast_one]
    have hpos : 0 < ((n + 1 - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp

/-- At each vertex, assign the outgoing visit mass uniformly among the
later vertices, including the sink. -/
def uniformFuture (q : ℝ) (n : ℕ) : CensoredFlow q n where
  pi i j := if i < j ∧ j ≤ n + 1 then futureVisit n i / ((n + 1 - i : ℕ) : ℝ) else 0
  rho i := futureVisit n i
  nonneg i j := by
    split_ifs
    · exact div_nonneg (futureVisit_nonneg n i) (Nat.cast_nonneg _)
    · exact le_rfl
  upper i j hij := by simp [not_lt_of_ge hij]
  bound i j hj := by simp [not_le_of_gt hj]
  rho_zero := by simp [futureVisit]
  out_sum i hi := by
    have hconst (j : ℕ) (hj : j ∈ Finset.Icc (i + 1) (n + 1)) :
        (if i < j ∧ j ≤ n + 1 then futureVisit n i / ((n + 1 - i : ℕ) : ℝ) else 0) =
          futureVisit n i / ((n + 1 - i : ℕ) : ℝ) := by
      exact if_pos ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    rw [show n + 1 + 1 - (i + 1) = n + 1 - i by omega]
    have hne : ((n + 1 - i : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n + 1 - i)).ne'
    field_simp
  in_sum j hj hjn := by
    have hconst (i : ℕ) (hi : i ∈ Finset.range j) :
        (if i < j ∧ j ≤ n + 1 then futureVisit n i / ((n + 1 - i : ℕ) : ℝ) else 0) =
          futureVisit n i / ((n + 1 - i : ℕ) : ℝ) :=
      if_pos ⟨Finset.mem_range.mp hi, hjn⟩
    rw [Finset.sum_congr rfl hconst, futureVisit_in_sum n j hj hjn]

theorem uniformFuture_pos (q : ℝ) (n : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ n + 1) :
    0 < (uniformFuture q n).pi i j := by
  simp only [uniformFuture, hij, hj, and_self, ↓reduceIte]
  exact div_pos (futureVisit_pos n i (hij.le.trans hj)) (Nat.cast_pos.mpr (by omega))

variable {q : ℝ} {n : ℕ}

/-- Mixtures preserve the finite flow equalities. -/
def convexMix (F G : CensoredFlow q n) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : CensoredFlow q n where
  pi i j := (1 - δ) * F.pi i j + δ * G.pi i j
  rho i := (1 - δ) * F.rho i + δ * G.rho i
  nonneg i j := add_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) (F.nonneg i j)) (mul_nonneg hδ0 (G.nonneg i j))
  upper i j hij := by rw [F.upper i j hij, G.upper i j hij]; ring
  bound i j hj := by rw [F.bound i j hj, G.bound i j hj]; ring
  rho_zero := by rw [F.rho_zero, G.rho_zero]; ring
  out_sum i hi := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F.out_sum i hi, G.out_sum i hi]
  in_sum j hj1 hjn := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F.in_sum j hj1 hjn, G.in_sum j hj1 hjn]

theorem convexMix_outP (F G : CensoredFlow q n) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (j : ℕ) :
    (F.convexMix G δ hδ0 hδ1).outP j = (1 - δ) * F.outP j + δ * G.outP j := by
  simp only [CensoredFlow.outP, convexMix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem convexMix_condEnt (F G : CensoredFlow q n) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (F.convexMix G δ hδ0 hδ1).condEnt = (1 - δ) * F.condEnt + δ * G.condEnt := by
  simp only [CensoredFlow.condEnt, convexMix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- Perturbing a feasible flow by any positive amount towards `uniformFuture`
makes all proper edges positive. Its output moves by exactly the same
convex interpolation. -/
theorem exists_positive_nearby (F : CensoredFlow q n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ G : CensoredFlow q n, (∀ i j, i < j → j ≤ n + 1 → 0 < G.pi i j) ∧
      (∀ j, G.outP j = (1 - δ) * F.outP j + δ * (uniformFuture q n).outP j) ∧
      G.condEnt = (1 - δ) * F.condEnt + δ * (uniformFuture q n).condEnt := by
  refine ⟨F.convexMix (uniformFuture q n) δ hδ0.le hδ1, ?_,
    F.convexMix_outP _ δ hδ0.le hδ1, F.convexMix_condEnt _ δ hδ0.le hδ1⟩
  intro i j hij hj
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hδ1) (F.nonneg i j))
    (mul_pos hδ0 (uniformFuture_pos q n hij hj))

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``CensoredFlow.uniformFuture_pos, ``CensoredFlow.exists_positive_nearby] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
