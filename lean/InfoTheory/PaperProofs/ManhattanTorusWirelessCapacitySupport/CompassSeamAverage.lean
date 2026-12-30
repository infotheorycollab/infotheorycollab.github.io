import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassRouting
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSeam

/-! Averaging the phases of a valid periodic pattern gives the exact
finite-side-length factor of the one-cell idle-border construction. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

/-- The compass density of a rectangular periodic transmission pattern. -/
def periodicCompassRate (p q : ℕ) [NeZero p] [NeZero q]
    (A : CompassSlot (ZMod p × ZMod q) (Fin 4)) (d : Fin 4) : ℝ :=
  (∑ u : ZMod p × ZMod q, if A u = some d then (1 : ℝ) else 0) /
    (Fintype.card (ZMod p × ZMod q) : ℝ)

/-- Fraction of starting vertices whose link in a given compass direction
has both endpoints off the idle seam. -/
def compassSeamFactor (m : ℕ) : ℝ :=
  (↑((m - 2) * (m - 1) : ℕ) : ℝ) / (m : ℝ) ^ 2

/-- Each compass link of an active collision slot succeeds exactly when
the transmitter selects that direction. -/
theorem activeCollisionLinkService (m : ℕ) [NeZero m] (hm : 3 ≤ m) (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (hA : ActiveCollisionSlot (manhattanStep m) M A) (u : ZMod m × ZMod m) (d : Fin 4) :
    collisionLinkService (manhattanStep m) M A (u, u + manhattanStep m d) =
      if A u = some d then 1 else 0 := by
  have hs : collisionLinkSucceeds (manhattanStep m) M A (u, u + manhattanStep m d) ↔
      A u = some d := by
    constructor
    · rintro ⟨⟨e, he, hstep⟩, _, _⟩
      have hed : d = e := manhattanStep_injective m hm (add_left_cancel hstep)
      simpa only [hed] using he
    · intro hd
      exact ⟨⟨d, hd, rfl⟩, hA u d hd⟩
  simp only [collisionLinkService, hs]

/-- Uniform phase averaging achieves the scaled periodic compass vector
on every square torus of side m ≥ 3, with no period-divisibility assumption. -/
theorem periodicCompassRate_seam_mem (m p q M : ℕ) [NeZero m] [NeZero p] [NeZero q]
    (hm : 3 ≤ m) (A : CompassSlot (ZMod p × ZMod q) (Fin 4))
    (hA : ValidPeriodicCompassSlot p q M A) :
    compassSeamFactor m • periodicCompassRate p q A ∈
      convexHull ℝ (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M) := by
  classical
  let V := ZMod m × ZMod m
  let P := ZMod p × ZMod q
  let v := (Fintype.card V : ℝ)
  let n := (Fintype.card P : ℝ)
  let R := convexHull ℝ (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)
  let B := restrictPeriodicCompassSlot m p q A
  let svc (phase : P) := collisionLinkService (manhattanStep m) M (B phase)
  let rate := fun (phase : P) => compassService (manhattanStep m) (svc phase)
  have hn : 0 < n := by
    change 0 < (Fintype.card P : ℝ)
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty P from ⟨0⟩))
  have hw : ∑ _ : P, n⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hrate (phase : P) : rate phase ∈ R :=
    subset_convexHull ℝ _ ⟨svc phase, ⟨B phase, rfl⟩, rfl⟩
  have hav := (convex_convexHull ℝ
    (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)).sum_mem
    (w := fun _ : P => n⁻¹) (z := rate) (t := Finset.univ)
    (fun _ _ => inv_nonneg.mpr hn.le) hw (fun phase _ => hrate phase)
  have hs (phase : P) (u : V) (d : Fin 4) :
      svc phase (u, u + manhattanStep m d) =
        if A (seamPhase m p q u + phase) = some d ∧ seamLinkInterior m u d then 1 else 0 := by
    rw [show svc phase = collisionLinkService (manhattanStep m) M (B phase) from rfl,
      activeCollisionLinkService m hm M (B phase) (restrictPeriodicCompassSlot_active m p q M hm A hA phase)]
    simp only [B, restrictPeriodicCompassSlot_eq_some]
  have he : (∑ phase : P, n⁻¹ • rate phase) =
      compassSeamFactor m • periodicCompassRate p q A := by
    funext d
    let total := ∑ phase : P, if A phase = some d then (1 : ℝ) else 0
    let k := (↑((m - 2) * (m - 1)) : ℝ)
    have hrow (u : V) : (∑ phase : P, svc phase (u, u + manhattanStep m d)) =
        if seamLinkInterior m u d then total else 0 := by
      simp_rw [hs]
      by_cases hu : seamLinkInterior m u d
      · simp only [hu, and_true, ite_true, total]
        exact Fintype.sum_equiv (Equiv.addLeft (seamPhase m p q u)) _ _ (fun _ => rfl)
      · simp [hu]
    have hsum : (∑ phase : P, ∑ u : V, svc phase (u, u + manhattanStep m d)) = k * total := by
      rw [Finset.sum_comm]
      simp_rw [hrow]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, seamLinkInterior_card m hm d]
    have hv : v = (m : ℝ) ^ 2 := by
      simp [v, V, Fintype.card_prod, ZMod.card, pow_two]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ phase : P, n⁻¹ * ((∑ u : V, svc phase (u, u + manhattanStep m d)) / v)) =
      (k / (m : ℝ) ^ 2) * (total / n)
    rw [← Finset.mul_sum, ← Finset.sum_div, hsum, hv]
    ring
  exact he ▸ hav

/-- The convex hull of all rectangular periodic patterns is achieved up to
the one-cell seam factor on every finite square torus. -/
theorem periodicCompassHull_seam_subset (m M : ℕ) [NeZero m] (hm : 3 ≤ m) :
    let patterns : Set (Fin 4 → ℝ) := {r | ∃ (p q : ℕ) (hp : NeZero p) (hq : NeZero q)
      (A : CompassSlot (ZMod p × ZMod q) (Fin 4)), ValidPeriodicCompassSlot p q M A ∧
      @periodicCompassRate p q hp hq A = r}
    (fun r : Fin 4 → ℝ => compassSeamFactor m • r) '' convexHull ℝ patterns ⊆
      convexHull ℝ (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M) := by
  dsimp only
  let R := convexHull ℝ (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)
  rintro _ ⟨r, hr, rfl⟩
  apply convexHull_min _ ((convex_convexHull ℝ _).smul_preimage (compassSeamFactor m)) hr
  rintro _ ⟨p, q, hp, hq, A, hA, rfl⟩
  exact periodicCompassRate_seam_mem m p q M hm A hA

open Lean Elab Command in
run_cmd do
  for n in [``activeCollisionLinkService, ``periodicCompassRate_seam_mem,
      ``periodicCompassHull_seam_subset] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
