import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WardenMarginal

/-! The operational integer maximum and its KL covertness constraint. -/

open InfoTheory InfoTheory.Bridge Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- The finite-alphabet KL budget in nats against the innocent output law,
with the absolute-continuity condition included. -/
def averageKLCover (W : DMC Bool Z) (n : ℕ) (δ : ℝ) (R : (Fin n → Z) → ℝ) : Prop :=
  (∀ z, R z ≠ 0 → 0 < innocentWardenLaw W n z) ∧
    (∑ z, R z * Real.log (R z / innocentWardenLaw W n z)) ≤ δ

theorem averageKLCover_iff (W : DMC Bool Z) (n : ℕ) (δ : ℝ) (R : ProbDist (Fin n → Z))
    (hW : ∀ z, 0 < W.trans false z) :
    averageKLCover W n δ R.pmf ↔ klNats R (iidDist (dmcRow W false) n) ≤ δ := by
  have hN (z : Fin n → Z) : 0 < innocentWardenLaw W n z := by
    change 0 < ∏ i : Fin n, W.trans false (z i)
    exact prod_pos fun i _ => hW (z i)
  have hsum : klNats R (iidDist (dmcRow W false) n) =
      ∑ z, R.pmf z * Real.log (R.pmf z / innocentWardenLaw W n z) := by
    rw [klNats_eq_sum]
    apply sum_congr rfl
    intro z _
    have he : (iidDist (dmcRow W false) n).pmf z = innocentWardenLaw W n z := rfl
    rw [he]
    split_ifs with hz
    · simp [le_antisymm hz (R.nonneg z)]
    · rfl
  rw [hsum]
  exact ⟨And.right, fun h => ⟨fun z _ => hN z, h⟩⟩

/-- A nonempty set of feasible message counts has an attained maximum at
each finite blocklength, even when the key size is unrestricted. -/
theorem averageCovertMax_attained [DecidableEq Y]
    (B : DMC Bool Y) (W : DMC Bool Z) (n : ℕ) {ε : ℝ} (hε : ε < 1)
    (Cover : ((Fin n → Z) → ℝ) → Prop)
    (hne : (averageCovertSizes B W n ε Cover).Nonempty) :
    IsGreatest (averageCovertSizes B W n ε Cover) (averageCovertMax B W n ε Cover) := by
  obtain ⟨C, hC⟩ := averageCovertSizes_bddAbove B W n hε Cover
  have hfinite : (averageCovertSizes B W n ε Cover).Finite := by
    refine ((Set.finite_Iic ⌈C⌉₊).image (fun i : ℕ => (i : ℝ))).subset ?_
    intro x hx
    have hC' : x ≤ C := hC hx
    obtain ⟨m, K, enc, dec, _, _, hr, _, _⟩ := hx
    refine ⟨m, ?_, hr.symm⟩
    rw [hr] at hC'
    exact_mod_cast (hC'.trans (Nat.le_ceil C))
  exact hne.isGreatest_csSup hfinite

/-- The all-innocent singleton code makes the feasible KL set nonempty. -/
theorem averageKLCover_singleton [DecidableEq Y] (B : DMC Bool Y) (W : DMC Bool Z)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hW : ∀ z, 0 < W.trans false z) :
    (1 : ℝ) ∈ averageCovertSizes B W n ε (averageKLCover W n δ) := by
  refine ⟨1, 1, fun _ _ _ => false, fun _ _ => 0, by omega, by omega, by norm_num, ?_, ?_⟩
  · simpa [dmcAvgError, Subsingleton.elim (α := Fin 1)] using hε
  · have he : keyedWardenLaw W (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin n) => false) =
        innocentWardenLaw W n := by
      funext z
      simp [keyedWardenLaw, keylessWardenLaw, innocentWardenLaw]
    rw [he]
    refine ⟨?_, ?_⟩
    · intro z _
      change 0 < ∏ i : Fin n, W.trans false (z i)
      exact prod_pos fun i _ => hW (z i)
    · simpa using hδ

/-- A bound on each feasible message count transfers to the logarithm of
the attained operational maximum. -/
theorem averageKLMax_log_le_of_code_bound [DecidableEq Y]
    (B : DMC Bool Y) (W : DMC Bool Z) (n : ℕ) {ε δ L : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hδ : 0 ≤ δ)
    (hW : ∀ z, 0 < W.trans false z)
    (hbound : ∀ {m K : ℕ} (hm : 0 < m) (hK : 0 < K)
      (enc : Fin K → Fin m → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin m),
      (∑ k, dmcAvgError B n m (enc k) (dec k)) / K ≤ ε →
      (letI : Nonempty (Fin K × Fin m) := ⟨⟨⟨0,hK⟩,⟨0,hm⟩⟩⟩
       klNats (codebookWardenLaw W ProbDist.uniform (fun a : Fin K × Fin m => enc a.1 a.2))
         (iidDist (dmcRow W false) n) ≤ δ) → Real.log m ≤ L) :
    Real.log (averageCovertMax B W n ε (averageKLCover W n δ)) ≤ L := by
  have hh := averageCovertMax_attained B W n hε₁ (averageKLCover W n δ)
    ⟨1, averageKLCover_singleton B W n hε₀ hδ hW⟩
  obtain ⟨m,K,enc,dec,hm,hK,he,herr,hcov⟩ := hh.1
  rw [he]
  have h := codebookWardenLaw_uniform_eq_keyed hm hK W enc
  letI : Nonempty (Fin K × Fin m) := ⟨⟨⟨0,hK⟩,⟨0,hm⟩⟩⟩
  rw [← h] at hcov
  exact hbound hm hK enc dec herr ((averageKLCover_iff W n δ _ hW).mp hcov)

open Lean in
run_cmd do
  for result in #[``averageKLCover_iff, ``averageCovertMax_attained,
      ``averageKLCover_singleton, ``averageKLMax_log_le_of_code_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
