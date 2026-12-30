import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationStability

/-! # Fixed-prior optimization of the one-letter tilted Marton dual -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-- Zero-tilt dual objective optimized at the specified input prior. -/
noncomputable def dualFuncAtPrior {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (α : ℝ) (p : ProbDist X) : ℝ :=
  sSup {v | ∃ (kU kV : ℕ) (P : ProbDist (Fin kU × Fin kV × X)),
    P.map (fun t => t.2.2) = p ∧ v = dualFuncG T α (fun _ => 0) P}

private theorem dual_fixed_prior_nonempty {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (α : ℝ) (p : ProbDist X) :
    {v | ∃ (kU kV : ℕ) (P : ProbDist (Fin kU × Fin kV × X)),
      P.map (fun t => t.2.2) = p ∧ v = dualFuncG T α (fun _ => 0) P}.Nonempty := by
  let P : ProbDist (Fin 1 × Fin 1 × X) := p.map (fun x => (0, 0, x))
  refine ⟨_, 1, 1, P, ?_, rfl⟩
  rw [show P = p.map (fun x => (0, 0, x)) from rfl, map_comp_eq]
  classical
  refine probDist_eq_of_pmf_eq fun x => ?_
  simp [ProbDist.map]

/-- Fixed-prior dual values are bounded by the unrestricted zero-tilt dual. -/
theorem dualFuncAtPrior_le_dualFuncB {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (T : BroadcastChannel X Y Z)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : ProbDist X) :
    dualFuncAtPrior T α p ≤ dualFuncB T α (fun _ => 0) := by
  refine csSup_le (dual_fixed_prior_nonempty T α p) ?_
  rintro _ ⟨kU, kV, P, _, rfl⟩
  exact dualFuncG_le_dualFuncB T hα₀ hα₁ _ P

/-- Each finite joint law bounds the fixed-prior dual at its own input marginal. -/
theorem dualFuncG_le_dualFuncAtPrior {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (T : BroadcastChannel X Y Z)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (P : ProbDist (U × V × X)) :
    dualFuncG T α (fun _ => 0) P ≤ dualFuncAtPrior T α (P.map (fun t => t.2.2)) := by
  let eU := Fintype.equivFin U
  let eV := Fintype.equivFin V
  let R := P.map (fun t => (eU t.1, eV t.2.1, t.2.2))
  have hR : R.map (fun t => t.2.2) = P.map (fun t => t.2.2) := by
    rw [show R = P.map (fun t => (eU t.1, eV t.2.1, t.2.2)) from rfl, map_comp_eq]
    rfl
  have hVal := dualFuncG_equiv T α (fun _ => 0) eU eV P
  change dualFuncG T α (fun _ => 0) R = _ at hVal
  rw [← hVal]
  refine le_csSup ⟨dualFuncB T α (fun _ => 0), ?_⟩ ⟨_, _, R, hR, rfl⟩
  rintro _ ⟨kU, kV, Q, _, rfl⟩
  exact dualFuncG_le_dualFuncB T hα₀ hα₁ _ Q

/-- Optimizing over priors after adding the prior expectation gives the actual tilted dual. -/
theorem dualFuncB_eq_sup_prior {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (T : BroadcastChannel X Y Z)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b : X → ℝ) :
    dualFuncB T α b = sSup (Set.range (fun p : ProbDist X =>
      dualFuncAtPrior T α p + ∑ x, p.pmf x * b x)) := by
  classical
  let E (p : ProbDist X) := ∑ x, p.pmf x * b x
  have hTilt kU kV (P : ProbDist (Fin kU × Fin kV × X)) :
      dualFuncG T α b P =
        dualFuncG T α (fun _ => 0) P + E (P.map (fun t => t.2.2)) := by
    rw [dualFuncG_add_tilt, sum_pmf_mul_comp P (fun t => t.2.2) b]
  have hUpper (p : ProbDist X) : dualFuncAtPrior T α p + E p ≤ dualFuncB T α b := by
    have h : dualFuncAtPrior T α p ≤ dualFuncB T α b - E p := by
      refine csSup_le (dual_fixed_prior_nonempty T α p) ?_
      rintro _ ⟨kU, kV, P, hp, rfl⟩
      have h := dualFuncG_le_dualFuncB T hα₀ hα₁ b P
      rw [hTilt, hp] at h
      linarith only [h]
    linarith only [h]
  let S := Set.range (fun p : ProbDist X => dualFuncAtPrior T α p + E p)
  have hBdd : BddAbove S := ⟨dualFuncB T α b, by rintro _ ⟨p, rfl⟩; exact hUpper p⟩
  apply le_antisymm
  · change sSup _ ≤ sSup S
    refine csSup_le ⟨_, 1, 1, ProbDist.uniform, rfl⟩ ?_
    rintro _ ⟨kU, kV, P, rfl⟩
    let p := P.map (fun t => t.2.2)
    have hp : dualFuncG T α (fun _ => 0) P ≤ dualFuncAtPrior T α p := by
      refine le_csSup ⟨dualFuncB T α (fun _ => 0), ?_⟩ ⟨kU, kV, P, rfl, rfl⟩
      rintro _ ⟨_, _, Q, _, rfl⟩
      exact dualFuncG_le_dualFuncB T hα₀ hα₁ _ Q
    rw [hTilt]
    change dualFuncG T α (fun _ => 0) P + E p ≤ _
    calc
      _ ≤ dualFuncAtPrior T α p + E p := by linarith only [hp]
      _ ≤ _ := le_csSup hBdd ⟨p, rfl⟩
  · refine csSup_le ⟨_, (ProbDist.uniform : ProbDist X), rfl⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact hUpper p

/-- A supporting slope of the fixed-prior concave envelope calibrates the binary tilt. -/
theorem dualFuncB_binary_tilt_of_support {Y Z : Type*} [Fintype Y] [Fintype Z]
    [Nonempty Y] [Nonempty Z] (T : BroadcastChannel Bool Y Z)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (β : ℝ) (p : ProbDist Bool)
    (hSupport : ∀ q, concaveEnv (dualFuncAtPrior T α) q + β * q.pmf true ≤
      concaveEnv (dualFuncAtPrior T α) p + β * p.pmf true) :
    dualFuncB T α (fun x => if x then β else 0) =
      concaveEnv (dualFuncAtPrior T α) p + β * p.pmf true := by
  have hBdd : BddAbove (Set.range (dualFuncAtPrior T α)) :=
    ⟨dualFuncB T α (fun _ => 0), by
      rintro _ ⟨q, rfl⟩
      exact dualFuncAtPrior_le_dualFuncB T hα₀ hα₁ q⟩
  rw [dualFuncB_eq_sup_prior T hα₀ hα₁]
  have h (q : ProbDist Bool) : (∑ x : Bool, q.pmf x * (if x then β else 0)) = β * q.pmf true := by
    rw [Fintype.sum_bool]
    simp [mul_comm]
  simp_rw [h]
  exact concaveEnv_tilt_sup_eq hBdd true β p hSupport

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncAtPrior_le_dualFuncB,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_le_dualFuncAtPrior,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncB_eq_sup_prior,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncB_binary_tilt_of_support] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
