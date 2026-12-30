import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalInterfererProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalIndependentCoins
import Lean.Util.CollectAxioms

/-! Projection of the independent access and arrival laws to two coordinates. -/

open Set MeasureTheory unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem mpr_map_atom_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : PMF X) (f : X → Y) (hf : Measurable f) (y : Y) :
    ((P.map f) y).toReal = P.toMeasure.real {x | f x = y} := by
  rw [← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton y), measureReal_def,
    PMF.toMeasure_map_apply _ _ _ hf (MeasurableSet.singleton y)]
  rfl

/-- The two actual access bits are independent Bernoulli coins. -/
theorem mpr_attempts_pair {N : ℕ} (p : Fin N → ℝ) (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1)
    (i j : Fin N) (hij : i ≠ j) :
    (mprAttemptsPMF p hp).map (fun B => (B i, B j)) =
      mprIndependentPair (mprBernoulli (⟨p i, hp i⟩ : I)) (mprBernoulli (⟨p j, hp j⟩ : I)) := by
  classical
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [mpr_map_atom_real _ _ ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
  let B₀ : Fin N → Bool := fun k => if k = i then b.1 else b.2
  have hset : {B : Fin N → Bool | (B i, B j) = b} = {B | ∀ k ∈ ({i, j} : Finset _), B k = B₀ k} := by
    ext B
    constructor
    · intro hB k hk
      have hi := congrArg Prod.fst hB
      have hj := congrArg Prod.snd hB
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [B₀] using hi
      · have hj' := Finset.mem_singleton.mp hk
        subst k
        simpa [B₀, Ne.symm hij] using hj
    · intro hB
      apply Prod.ext
      · simpa [B₀] using hB i (by simp)
      · simpa [B₀, Ne.symm hij] using hB j (by simp)
  rw [hset, mpr_attempts_pattern_mass, Finset.prod_pair hij]
  obtain ⟨bᵢ, bⱼ⟩ := b
  rw [mpr_independent_pair_apply, ENNReal.toReal_mul, mpr_bernoulli_apply, mpr_bernoulli_apply]
  simp only [B₀, ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
  change mprAttemptWeight (p i) bᵢ * mprAttemptWeight (p j) bⱼ =
    (ENNReal.ofReal (mprAttemptWeight (p i) bᵢ)).toReal *
      (ENNReal.ofReal (mprAttemptWeight (p j) bⱼ)).toReal
  rw [ENNReal.toReal_ofReal (mprAttemptWeight_nonneg (p i) (hp i) bᵢ),
    ENNReal.toReal_ofReal (mprAttemptWeight_nonneg (p j) (hp j) bⱼ)]

/-- The two actual arrival batches have the independent pair law. -/
theorem mpr_product_arrivals_pair {N : ℕ} (A : Fin N → PMF ℕ)
    (i j : Fin N) (hij : i ≠ j) :
    (mprProductArrivals A).map (mprQueuePair i j) = mprIndependentPair (A i) (A j) := by
  classical
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  change ((mprProductArrivals A).map (fun a => (a i, a j)) z).toReal = _
  rw [mpr_map_atom_real _ _ ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
  let Z : Fin N → Set ℕ := fun k => if k = i then {z.1} else {z.2}
  have hset : {a : Fin N → ℕ | (a i, a j) = z} =
      {a | ∀ k ∈ ({i, j} : Finset _), a k ∈ Z k} := by
    ext a
    constructor
    · intro ha k hk
      have hi := congrArg Prod.fst ha
      have hj := congrArg Prod.snd ha
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [Z, mprQueuePair] using hi
      · have hj' := Finset.mem_singleton.mp hk
        subst k
        simpa [Z, Ne.symm hij, mprQueuePair] using hj
    · intro ha
      apply Prod.ext
      · simpa [Z, mprQueuePair] using ha i (by simp)
      · simpa [Z, Ne.symm hij, mprQueuePair] using ha j (by simp)
  rw [hset, mpr_productArrivals_event_mass, Finset.prod_pair hij]
  obtain ⟨x, y⟩ := z
  rw [mpr_independent_pair_apply, ENNReal.toReal_mul]
  simp [Z, Ne.symm hij, measureReal_def, PMF.toMeasure_apply_singleton]

theorem mpr_bernoulli_product_arrivals_pair {N : ℕ} (lam : Fin N → I)
    (i j : Fin N) (hij : i ≠ j) :
    (mprProductArrivals (fun k => (mprBernoulli (lam k)).map Bool.toNat)).map (mprQueuePair i j) =
      (mprIndependentPair (mprBernoulli (lam i)) (mprBernoulli (lam j))).map
        (fun a => (a.1.toNat, a.2.toNat)) := by
  rw [mpr_product_arrivals_pair _ _ _ hij]
  simp only [mprIndependentPair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  rfl

/-- Extracting just the two relevant access bits gives the potential service law. -/
theorem mpr_mark_interferer_law {N : ℕ} {Ω : Type*} (p : Fin N → ℝ)
    (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) (P : PMF Ω)
    (i j : Fin N) (hij : i ≠ j) (eᵢ eⱼ : Ω → Bool) :
    mprMarkInterfererLaw p hp P i j eᵢ eⱼ =
      P.bind fun w => (mprIndependentPair (mprBernoulli (⟨p i, hp i⟩ : I))
        (mprBernoulli (⟨p j, hp j⟩ : I))).map fun b => (b.1 && eᵢ w, b.2 && eⱼ w) := by
  rw [mprMarkInterfererLaw, ← mpr_attempts_pair p hp i j hij]
  simp only [PMF.map_comp]
  exact PMF.bind_comm (mprAttemptsPMF p hp) P (fun B w => PMF.pure (B i && eᵢ w, B j && eⱼ w))

open Lean Elab Command in
run_cmd do
  for n in [``mpr_attempts_pair, ``mpr_product_arrivals_pair, ``mpr_bernoulli_product_arrivals_pair,
      ``mpr_mark_interferer_law] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
