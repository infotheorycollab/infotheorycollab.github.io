import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TranslationSchedules

/-! Restriction of a periodic one-hop pattern to a square torus with an idle
row and column. Neighbor directions remain distinct on the physical grid
even when the pattern's rectangular period identifies some of them. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

/-- The compass steps in the phase cell of a rectangular periodic pattern. -/
def rectangularCompassStep (p q : ℕ) (d : Fin 4) : ZMod p × ZMod q :=
  match d.val with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | _ => (0, -1)

/-- The four incoming directions with transmitting neighbors in the infinite
periodic lattice. The count is indexed by direction, as opposite neighbors
can have the same phase when the corresponding period is two. -/
def periodicIncoming (p q : ℕ) (A : CompassSlot (ZMod p × ZMod q) (Fin 4))
    (v : ZMod p × ZMod q) : Finset (Fin 4) :=
  Finset.univ.filter fun d => (A (v - rectangularCompassStep p q d)).isSome

/-- A valid periodic pattern on the physical lattice. -/
def ValidPeriodicCompassSlot (p q M : ℕ) (A : CompassSlot (ZMod p × ZMod q) (Fin 4)) : Prop :=
  ∀ u d, A u = some d →
    A (u + rectangularCompassStep p q d) = none ∧
      (periodicIncoming p q A (u + rectangularCompassStep p q d)).card ≤ M

/-- The retained square omits a single row and a single column. -/
def seamInterior (m : ℕ) (v : ZMod m × ZMod m) : Prop :=
  v.1 ≠ 0 ∧ v.2 ≠ 0

instance decidableSeamInterior (m : ℕ) (v : ZMod m × ZMod m) :
    Decidable (seamInterior m v) :=
  inferInstanceAs (Decidable (v.1 ≠ 0 ∧ v.2 ≠ 0))

/-- The starting point and endpoint of the retained direction are interior. -/
def seamLinkInterior (m : ℕ) (u : ZMod m × ZMod m) (d : Fin 4) : Prop :=
  seamInterior m u ∧ seamInterior m (u + manhattanStep m d)

instance decidableSeamLinkInterior (m : ℕ) (u : ZMod m × ZMod m) (d : Fin 4) :
    Decidable (seamLinkInterior m u d) :=
  inferInstanceAs (Decidable (seamInterior m u ∧ seamInterior m (u + manhattanStep m d)))

/-- Map the ordinary integer representatives into the periodic phase cell. -/
def seamPhase (m p q : ℕ) (u : ZMod m × ZMod m) : ZMod p × ZMod q :=
  ((u.1.val : ZMod p), (u.2.val : ZMod q))

private theorem seamCoord_add_one {m : ℕ} [NeZero m] (p : ℕ) (hm : 3 ≤ m)
    (x : ZMod m) (hx : x + 1 ≠ 0) :
    ((x + 1).val : ZMod p) = (x.val : ZMod p) + 1 := by
  have hlt : x.val + 1 < m := by
    by_contra! h
    have he : x.val + 1 = m := by have := x.val_lt; omega
    apply hx
    calc
      x + 1 = ((x.val + 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      _ = 0 := by rw [he, ZMod.natCast_self]
  rw [ZMod.val_add, ZMod.val_one'' (by omega : m ≠ 1), Nat.mod_eq_of_lt hlt,
    Nat.cast_add, Nat.cast_one]

private theorem seamCoord_add_neg_one {m : ℕ} [NeZero m] (p : ℕ) (hm : 3 ≤ m)
    (x : ZMod m) (hx : x ≠ 0) :
    ((x + -1).val : ZMod p) = (x.val : ZMod p) + -1 := by
  have he : x + -1 + 1 = x := by abel
  have h := seamCoord_add_one p hm (x + -1) (by simpa only [he] using hx)
  rw [he] at h
  rw [h]
  abel

/-- The phase representation preserves a compass edge when neither endpoint
is on the idle seam. -/
theorem seamPhase_add_step (m p q : ℕ) [NeZero m] (hm : 3 ≤ m)
    (u : ZMod m × ZMod m) (d : Fin 4) (hu : seamLinkInterior m u d) :
    seamPhase m p q (u + manhattanStep m d) =
      seamPhase m p q u + rectangularCompassStep p q d := by
  fin_cases d
  · apply Prod.ext
    · exact seamCoord_add_one p hm u.1 hu.2.1
    · simp [seamPhase, manhattanStep, rectangularCompassStep]
  · apply Prod.ext
    · exact seamCoord_add_neg_one p hm u.1 hu.1.1
    · simp [seamPhase, manhattanStep, rectangularCompassStep]
  · apply Prod.ext
    · simp [seamPhase, manhattanStep, rectangularCompassStep]
    · exact seamCoord_add_one q hm u.2 hu.2.2
  · apply Prod.ext
    · simp [seamPhase, manhattanStep, rectangularCompassStep]
    · exact seamCoord_add_neg_one q hm u.2 hu.1.2

/-- Copy the phase-shifted pattern on the interior and retain transmissions
whose destinations are also interior. -/
def restrictPeriodicCompassSlot (m p q : ℕ) (A : CompassSlot (ZMod p × ZMod q) (Fin 4))
    (phase : ZMod p × ZMod q) : CompassSlot (ZMod m × ZMod m) (Fin 4) :=
  fun u => (A (seamPhase m p q u + phase)).filter (seamLinkInterior m u ·)

/-- Exactly the interior transmissions of the phase-shifted pattern survive. -/
theorem restrictPeriodicCompassSlot_eq_some (m p q : ℕ) (A : CompassSlot (ZMod p × ZMod q) (Fin 4))
    (phase : ZMod p × ZMod q) (u : ZMod m × ZMod m) (d : Fin 4) :
    restrictPeriodicCompassSlot m p q A phase u = some d ↔
      A (seamPhase m p q u + phase) = some d ∧ seamLinkInterior m u d := by
  simp [restrictPeriodicCompassSlot, Option.filter_eq_some_iff]

/-- The one-cell seam restriction gives an active slot for every phase. -/
theorem restrictPeriodicCompassSlot_active (m p q M : ℕ) [NeZero m] (hm : 3 ≤ m)
    (A : CompassSlot (ZMod p × ZMod q) (Fin 4)) (hA : ValidPeriodicCompassSlot p q M A)
    (phase : ZMod p × ZMod q) :
    ActiveCollisionSlot (manhattanStep m) M (restrictPeriodicCompassSlot m p q A phase) := by
  classical
  let B := restrictPeriodicCompassSlot m p q A phase
  intro u d h
  obtain ⟨ht, hu⟩ := (restrictPeriodicCompassSlot_eq_some m p q A phase u d).mp h
  let v := u + manhattanStep m d
  have hv : seamInterior m v := hu.2
  have he : seamPhase m p q v + phase =
      seamPhase m p q u + phase + rectangularCompassStep p q d := by
    rw [seamPhase_add_step m p q hm u d hu]
    abel
  obtain ⟨hlisten, hreceive⟩ := hA (seamPhase m p q u + phase) d ht
  rw [← he] at hlisten hreceive
  refine ⟨by simp [restrictPeriodicCompassSlot, show A (seamPhase m p q
    (u + manhattanStep m d) + phase) = none from hlisten], ?_⟩
  let candidates := periodicIncoming p q A (seamPhase m p q v + phase)
  have hsub : heardTransmitters (manhattanStep m) B v ⊆
      candidates.image (fun e => v - manhattanStep m e) := by
    intro s hs
    simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hactive, e, hstep⟩ := hs
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hactive
    obtain ⟨hpattern, hsrc⟩ := (restrictPeriodicCompassSlot_eq_some m p q A phase s j).mp hj
    have hadj : seamLinkInterior m s e := ⟨hsrc.1, hstep ▸ hv⟩
    have hphase := seamPhase_add_step m p q hm s e hadj
    rw [← hstep] at hphase
    have hfrom : seamPhase m p q v + phase - rectangularCompassStep p q e =
        seamPhase m p q s + phase := by rw [hphase]; abel
    have hdir : e ∈ candidates := by
      unfold candidates periodicIncoming
      simp [hfrom, hpattern]
    exact Finset.mem_image.mpr ⟨e, hdir, eq_sub_of_add_eq hstep.symm |>.symm⟩
  exact (Finset.card_mono hsub).trans (Finset.card_image_le.trans hreceive)

/-- Exactly (m - 2)(m - 1) starting vertices keep a directed edge of each
compass direction off the seam. -/
theorem seamLinkInterior_card (m : ℕ) [NeZero m] (hm : 3 ≤ m) (d : Fin 4) :
    (Finset.univ.filter fun u => seamLinkInterior m u d).card = (m - 2) * (m - 1) := by
  let ordinary := (Finset.univ : Finset (ZMod m)).erase 0
  let axis (a : ZMod m) := ordinary.erase (-a)
  have hOne : (1 : ZMod m) ≠ 0 := by
    intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega : m ≠ 1), ZMod.val_zero] at he
    omega
  have hordinary : ordinary.card = m - 1 := by simp [ordinary, ZMod.card]
  have haxis (a : ZMod m) (ha : a ≠ 0) : (axis a).card = m - 2 := by
    have hmem : -a ∈ ordinary := by simp [ordinary, ha]
    change (ordinary.erase (-a)).card = m - 2
    rw [Finset.card_erase_of_mem hmem, hordinary]
    omega
  fin_cases d
  · change (Finset.univ.filter fun u => seamLinkInterior m u 0).card = _
    have hs : (Finset.univ.filter fun u => seamLinkInterior m u 0) = axis 1 ×ˢ ordinary := by
      ext u
      simp [axis, ordinary, seamLinkInterior, seamInterior, manhattanStep, add_eq_zero_iff_eq_neg,
        and_left_comm, and_comm] <;> tauto
    rw [hs, Finset.card_product, haxis 1 hOne, hordinary]
  · change (Finset.univ.filter fun u => seamLinkInterior m u 1).card = _
    have hs : (Finset.univ.filter fun u => seamLinkInterior m u 1) = axis (-1) ×ˢ ordinary := by
      ext u
      simp [axis, ordinary, seamLinkInterior, seamInterior, manhattanStep, add_eq_zero_iff_eq_neg,
        and_left_comm, and_comm] <;> tauto
    rw [hs, Finset.card_product, haxis (-1) (neg_ne_zero.mpr hOne), hordinary]
  · change (Finset.univ.filter fun u => seamLinkInterior m u 2).card = _
    have hs : (Finset.univ.filter fun u => seamLinkInterior m u 2) = ordinary ×ˢ axis 1 := by
      ext u
      simp [axis, ordinary, seamLinkInterior, seamInterior, manhattanStep, add_eq_zero_iff_eq_neg,
        and_left_comm, and_comm] <;> tauto
    rw [hs, Finset.card_product, haxis 1 hOne, hordinary, mul_comm]
  · change (Finset.univ.filter fun u => seamLinkInterior m u 3).card = _
    have hs : (Finset.univ.filter fun u => seamLinkInterior m u 3) = ordinary ×ˢ axis (-1) := by
      ext u
      simp [axis, ordinary, seamLinkInterior, seamInterior, manhattanStep, add_eq_zero_iff_eq_neg,
        and_left_comm, and_comm] <;> tauto
    rw [hs, Finset.card_product, haxis (-1) (neg_ne_zero.mpr hOne), hordinary, mul_comm]

open Lean Elab Command in
run_cmd do
  for n in [``seamPhase_add_step, ``restrictPeriodicCompassSlot_eq_some,
      ``restrictPeriodicCompassSlot_active, ``seamLinkInterior_card] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
