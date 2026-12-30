import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSeamAverage

/-! Exact periodic achievability when both periods divide the torus side. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

private def periodicPhaseHom (m p q : ℕ) (hp : p ∣ m) (hq : q ∣ m) :
    (ZMod m × ZMod m) →+ (ZMod p × ZMod q) :=
  (ZMod.castHom hp (ZMod p)).toAddMonoidHom.prodMap
    (ZMod.castHom hq (ZMod q)).toAddMonoidHom

private theorem periodicPhaseHom_step (m p q : ℕ) (hp : p ∣ m) (hq : q ∣ m) (d : Fin 4) :
    periodicPhaseHom m p q hp hq (manhattanStep m d) = rectangularCompassStep p q d := by
  fin_cases d <;> simp [periodicPhaseHom, manhattanStep, rectangularCompassStep,
    ZMod.cast_one hp, ZMod.cast_one hq, ZMod.cast_neg hp, ZMod.cast_neg hq]

private theorem periodicSlot_pullback_active (m p q M : ℕ) [NeZero m]
    (f : (ZMod m × ZMod m) →+ (ZMod p × ZMod q))
    (hf : ∀ d, f (manhattanStep m d) = rectangularCompassStep p q d)
    (A : CompassSlot (ZMod p × ZMod q) (Fin 4)) (hA : ValidPeriodicCompassSlot p q M A)
    (phase : ZMod p × ZMod q) :
    ActiveCollisionSlot (manhattanStep m) M (fun u => A (f u + phase)) := by
  classical
  let B : CompassSlot (ZMod m × ZMod m) (Fin 4) := fun u => A (f u + phase)
  intro u d hu
  let v := u + manhattanStep m d
  have he : f v + phase = f u + phase + rectangularCompassStep p q d := by
    dsimp [v]
    rw [f.map_add, hf]
    abel
  have hB : B u = some d := hu
  obtain ⟨hlisten, hreceive⟩ := hA (f u + phase) d hB
  rw [← he] at hlisten hreceive
  refine ⟨hlisten, ?_⟩
  let candidates := periodicIncoming p q A (f v + phase)
  have hsub : heardTransmitters (manhattanStep m) B v ⊆
      candidates.image (fun e => v - manhattanStep m e) := by
    intro s hs
    simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hactive, e, hstep⟩ := hs
    have hp : f v + phase - rectangularCompassStep p q e = f s + phase := by
      rw [hstep, f.map_add, hf]
      abel
    have hdir : e ∈ candidates := by simpa [candidates, periodicIncoming, hp, B] using hactive
    exact Finset.mem_image.mpr ⟨e, hdir, (eq_sub_of_add_eq hstep.symm).symm⟩
  exact (Finset.card_mono hsub).trans (Finset.card_image_le.trans hreceive)

/-- Each rectangular periodic rate is achieved without seam loss when both
periods divide m. -/
theorem periodicCompassRate_mem_of_dvd (m p q M : ℕ) [NeZero m] [NeZero p] [NeZero q]
    (hm : 3 ≤ m) (hp : p ∣ m) (hq : q ∣ m) (A : CompassSlot (ZMod p × ZMod q) (Fin 4))
    (hA : ValidPeriodicCompassSlot p q M A) :
    periodicCompassRate p q A ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M) := by
  classical
  let V := ZMod m × ZMod m
  let P := ZMod p × ZMod q
  let n := (Fintype.card P : ℝ)
  let f := periodicPhaseHom m p q hp hq
  let S := collisionScheduleServices (manhattanStep m) M
  let B : P → CompassSlot V (Fin 4) := fun phase u => A (f u + phase)
  let svc := fun phase => collisionLinkService (manhattanStep m) M (B phase)
  let c := ∑ phase : P, n⁻¹ • svc phase
  have hn : 0 < n := by
    change 0 < (Fintype.card P : ℝ)
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty P from ⟨0⟩))
  have hw : (∑ _ : P, n⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hc : c ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (w := fun _ : P => n⁻¹) (z := svc) (t := Finset.univ)
      (fun _ _ => inv_nonneg.mpr hn.le) hw (fun phase _ => subset_convexHull ℝ S ⟨B phase, rfl⟩)
  have hservice (phase : P) (u : V) (d : Fin 4) :
      svc phase (u, u + manhattanStep m d) = if A (f u + phase) = some d then 1 else 0 :=
    activeCollisionLinkService m hm M (B phase)
      (periodicSlot_pullback_active m p q M f (periodicPhaseHom_step m p q hp hq) A hA phase) u d
  have hlocal (u : V) (d : Fin 4) :
      c (u, u + manhattanStep m d) = periodicCompassRate p q A d := by
    simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hservice, ← Finset.mul_sum]
    have he : (∑ phase : P, if A (f u + phase) = some d then (1 : ℝ) else 0) =
        ∑ phase : P, if A phase = some d then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.addLeft (f u)) _ _ (fun _ => rfl)
    rw [he]
    exact (div_eq_inv_mul _ _).symm
  have hav : compassService (manhattanStep m) c = periodicCompassRate p q A := by
    funext d
    simp only [compassService, hlocal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hv : 0 < (Fintype.card V : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty V from ⟨0⟩))
    rw [mul_comm, mul_div_cancel_right₀ _ hv.ne']
  rw [← compassServiceRegion_eq_convexHull]
  exact ⟨c, hc, hav⟩

open Lean Elab Command in
run_cmd do
  let n := ``periodicCompassRate_mem_of_dvd
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
