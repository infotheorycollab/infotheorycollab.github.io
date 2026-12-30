import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.AsyncRayMesh
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalMacEvaluation
import Mathlib.Data.Rat.Floor

/-! Executable rational approximation of the asynchronous ray capacity. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.PartiallyAsynchronousMac Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y] [Nonempty X₁] [Nonempty X₂]

/-- The rational mass table represented by the mesh counts. -/
def asyncRayGridMass {X : Type*} [Fintype X] {t : ℕ}
    (c : SimplexCounts X t) (x : X) : ℚ :=
  (c.val x).val / (t : ℚ)

private theorem asyncRayGridMass_cast {X : Type*} [Fintype X] {t : ℕ}
    (c : SimplexCounts X t) (ht : 0 < t) (x : X) :
    (asyncRayGridMass c x : ℝ) = (c.toProbDist ht).pmf x := by
  simp [asyncRayGridMass, SimplexCounts.toProbDist]

private theorem asyncRayMinimum_cast (f : SubsetId → ℚ) (w₁ w₂ : ℚ) :
    (asyncRayMinimum (A := ℚ) f w₁ w₂ : ℝ) =
      asyncRayMinimum (fun S => (f S : ℝ)) (w₁ : ℝ) (w₂ : ℝ) := by
  simp only [asyncRayMinimum, Rat.cast_min, Rat.cast_add, Rat.cast_div]

/-- Evaluate every product law on the rational simplex mesh and return the
    largest of the rational approximate ray objectives. -/
def rationalAsyncRayGrid (w : (X₁ × X₂) → Y → ℚ) (w₁ w₂ : ℚ) (n : ℕ) : ℚ :=
  let t := asyncRayGridDen (Fintype.card X₁) (Fintype.card X₂) n
  let I := SimplexCounts X₁ t × SimplexCounts X₂ t
  let f := fun c : I => asyncRayMinimum
    (fun S => rationalMacFApprox n S (asyncRayGridMass c.1) (asyncRayGridMass c.2) w) w₁ w₂
  (Finset.univ : Finset I).sup' Finset.univ_nonempty f

/-- At precision index `n`, the grid and information errors together are at most
    `(24 + 8 |X₁||X₂||Y| + 4) / (n min(w₁,w₂))`. -/
theorem rationalAsyncRayGrid_error [Nonempty Y] (W : MACChannel X₁ X₂ Y)
    {w : (X₁ × X₂) → Y → ℚ} (hw : ∀ x y, (w x y : ℝ) = W.trans x y)
    {w₁ w₂ : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {n : ℕ} (hn : 0 < n) :
    |(rationalAsyncRayGrid w w₁ w₂ n : ℝ) - cAsyncRay W w₁ w₂| ≤
      ((asyncRayGridError (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y) : ℝ) + 4) /
        ((n : ℝ) * min (w₁ : ℝ) (w₂ : ℝ)) := by
  let μ := min (w₁ : ℝ) (w₂ : ℝ)
  let B := asyncRayGridError (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y)
  let t := asyncRayGridDen (Fintype.card X₁) (Fintype.card X₂) n
  have ht : 0 < t := asyncRayGridDen_pos _ _ hn
  let I := SimplexCounts X₁ t × SimplexCounts X₂ t
  let f := fun c : I => asyncRayMinimum
    (fun S => rationalMacFApprox n S (asyncRayGridMass c.1) (asyncRayGridMass c.2) w) w₁ w₂
  let Φ := fun c : I => asyncRayObjective W (w₁ : ℝ) (w₂ : ℝ)
    (c.1.toProbDist ht) (c.2.toProbDist ht)
  let C := cAsyncRay W (w₁ : ℝ) (w₂ : ℝ)
  let U := (rationalAsyncRayGrid w w₁ w₂ n : ℝ)
  have h₁ : 0 < (w₁ : ℝ) := by exact_mod_cast hw₁
  have h₂ : 0 < (w₂ : ℝ) := by exact_mod_cast hw₂
  have hμ : 0 < μ := lt_min h₁ h₂
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum :
      (4 * (1 / (n : ℝ))) / μ + ((B : ℝ) / (n : ℝ)) / μ = ((B : ℝ) + 4) / ((n : ℝ) * μ) := by
    field_simp [hμ.ne', hn'.ne']
    <;> ring
  have herr (c : I) : |(f c : ℝ) - Φ c| ≤ (4 * (1 / (n : ℝ))) / μ := by
    change |((asyncRayMinimum _ _ _ : ℚ) : ℝ) - asyncRayMinimum _ _ _| ≤ _
    rw [asyncRayMinimum_cast]
    exact asyncRayMinimum_error h₁ h₂ fun S =>
      rationalMacFApprox_error W (c.1.toProbDist ht) (c.2.toProbDist ht)
        (asyncRayGridMass_cast c.1 ht) (asyncRayGridMass_cast c.2 ht) hw S hn
  have hmax := cAsyncRay_isGreatest_objective W h₁ h₂
  have hΦ (c : I) : Φ c ≤ C := hmax.2 ⟨_, _, rfl⟩
  obtain ⟨imax, himax, hU⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  have hUeq : U = (f imax : ℝ) := congrArg (fun a : ℚ => (a : ℝ)) hU
  have hUle : U - C ≤ (4 * (1 / (n : ℝ))) / μ := by
    have h := (abs_le.mp (herr imax)).2
    linarith only [h, hΦ imax, hUeq]
  obtain ⟨p, q, hC⟩ := hmax.1
  let c : I := (simplexRound (Classical.arbitrary X₁) p t, simplexRound (Classical.arbitrary X₂) q t)
  have hround : |C - Φ c| ≤ ((B : ℝ) / (n : ℝ)) / μ := by
    change C = _ at hC
    rw [hC, asyncRayObjective]
    exact asyncRayMinimum_error h₁ h₂
      (asyncRay_macF_grid_error W p q (Classical.arbitrary X₁) (Classical.arbitrary X₂) hn)
  have hf : (f c : ℝ) ≤ U := by
    exact Rat.cast_le.2 (Finset.le_sup' f (Finset.mem_univ c))
  have hlow : C - U ≤ (4 * (1 / (n : ℝ))) / μ + ((B : ℝ) / (n : ℝ)) / μ := by
    have h := (abs_le.mp (herr c)).1
    have hr := (abs_le.mp hround).2
    linarith only [h, hr, hf]
  change |U - C| ≤ ((B : ℝ) + 4) / ((n : ℝ) * μ)
  rw [← hsum, abs_le]
  have hB : 0 ≤ ((B : ℝ) / (n : ℝ)) / μ := by positivity
  exact ⟨by linarith only [hlow], by linarith only [hUle, hB]⟩

/-- Select an accuracy index by rational arithmetic alone. -/
def rationalAsyncRayIndex (k₁ k₂ kY : ℕ) (w₁ w₂ ε : ℚ) : ℕ :=
  ⌈((asyncRayGridError k₁ k₂ kY : ℚ) + 4) / (min w₁ w₂ * ε)⌉₊ + 1

/-- Approximate the asynchronous ray capacity at a specified rational tolerance. -/
def rationalAsyncRayApprox (w : (X₁ × X₂) → Y → ℚ) (w₁ w₂ ε : ℚ) : ℚ :=
  rationalAsyncRayGrid w w₁ w₂
    (rationalAsyncRayIndex (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y) w₁ w₂ ε)

/-- The executable rational evaluator meets every positive rational tolerance. -/
theorem rationalAsyncRayApprox_error [Nonempty Y] (W : MACChannel X₁ X₂ Y)
    {w : (X₁ × X₂) → Y → ℚ} (hw : ∀ x y, (w x y : ℝ) = W.trans x y)
    {w₁ w₂ ε : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hε : 0 < ε) :
    |(rationalAsyncRayApprox w w₁ w₂ ε : ℝ) - cAsyncRay W w₁ w₂| ≤ (ε : ℝ) := by
  let B := asyncRayGridError (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y)
  let n := rationalAsyncRayIndex (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y) w₁ w₂ ε
  let μ := min (w₁ : ℝ) (w₂ : ℝ)
  have hn : 0 < n := by unfold n rationalAsyncRayIndex; omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ : 0 < μ := lt_min (Rat.cast_pos.mpr hw₁) (Rat.cast_pos.mpr hw₂)
  have hε' : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hceil : ((B : ℚ) + 4) / (min w₁ w₂ * ε) ≤ (n : ℚ) := by
    refine (Nat.le_ceil _).trans ?_
    have hstep : ⌈((B : ℚ) + 4) / (min w₁ w₂ * ε)⌉₊ ≤ n := by
      exact Nat.le_succ _
    exact Nat.cast_le.mpr hstep
  have hreal : ((B : ℝ) + 4) / (μ * (ε : ℝ)) ≤ (n : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hceil
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_min, Rat.cast_natCast,
      Rat.cast_ofNat, μ] using h
  have hbound := (div_le_iff₀ (mul_pos hμ hε')).1 hreal
  change |(rationalAsyncRayGrid w w₁ w₂ n : ℝ) - cAsyncRay W w₁ w₂| ≤ _
  refine (rationalAsyncRayGrid_error W hw hw₁ hw₂ hn).trans ?_
  change ((B : ℝ) + 4) / ((n : ℝ) * μ) ≤ (ε : ℝ)
  rw [div_le_iff₀ (mul_pos hn' hμ)]
  nlinarith only [hbound]

/-- Row-normalize the integer weights of the rational instance encoding. -/
def asyncRayChannelMass {k₁ k₂ kY : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (x : Fin k₁ × Fin k₂) (y : Fin kY) : ℚ :=
  (v x.1 x.2 y : ℚ) / (∑ y' : Fin kY, (v x.1 x.2 y' : ℚ))

/-- Runnable numerical procedure on the integer channel representation and
    positive rational ray weights and tolerance. -/
def rationalAsyncRayFromWeights {k₁ k₂ kY : ℕ} [NeZero k₁] [NeZero k₂]
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (w₁ w₂ ε : ℚ) : ℚ :=
  rationalAsyncRayApprox (asyncRayChannelMass v) w₁ w₂ ε

/-- Uniform computability on the rational instances used in Theorem 3(2). -/
theorem rationalAsyncRayFromWeights_error {k₁ k₂ kY : ℕ}
    [NeZero k₁] [NeZero k₂] [NeZero kY]
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x y, 0 < ∑ z, v x y z)
    {w₁ w₂ ε : ℚ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hε : 0 < ε) :
    |(rationalAsyncRayFromWeights v w₁ w₂ ε : ℝ) - cAsyncRay (macOfWeights v hv) w₁ w₂| ≤ (ε : ℝ) := by
  apply rationalAsyncRayApprox_error (macOfWeights v hv) _ hw₁ hw₂ hε
  intro x y
  simp [asyncRayChannelMass, macOfWeights]

open Lean in
run_cmd do
  for decl in [``rationalAsyncRayGrid_error, ``rationalAsyncRayApprox_error,
      ``rationalAsyncRayFromWeights_error] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
