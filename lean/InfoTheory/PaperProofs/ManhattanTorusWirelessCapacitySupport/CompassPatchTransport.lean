import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassDischarging

/-! From the exact shift-invariant patch inequalities to the two global
compass facets. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

/-- A patch uses x-major, then y-major order. The base-three digits encode
idle, listening, and transmitting vertices as 0, 1, and 2. -/
def compassPatchDigit (code index : ℕ) : ℕ :=
  code / 3 ^ (8 - index) % 3

/-- Positions within the patch adjacent to a given position. -/
def compassPatchOrthogonal (i : Fin 9) : List (Fin 9) :=
  ![[3, 1], [4, 0, 2], [5, 1], [0, 6, 4], [1, 7, 3, 5],
    [2, 8, 4], [3, 7], [4, 6, 8], [5, 7]] i

/-- A listening position has at most M transmitting neighbors within the patch. -/
def compassPatchValid (M code : ℕ) : Bool :=
  decide (∀ i : Fin 9, compassPatchDigit code i = 1 →
    (compassPatchOrthogonal i).countP (fun (j : Fin 9) => compassPatchDigit code j.val == 2) ≤ M)

/-- The maximum compass weight of a compatible reception for the center. -/
def compassPatchReward (w : Fin 4 → ℕ) (code : ℕ) : ℕ :=
  if compassPatchDigit code 4 = 2 then
    max (max (if compassPatchDigit code 7 = 1 then w 0 else 0)
             (if compassPatchDigit code 1 = 1 then w 1 else 0))
        (max (if compassPatchDigit code 5 = 1 then w 2 else 0)
             (if compassPatchDigit code 3 = 1 then w 3 else 0))
  else 0

/-- The base-three index of a subpatch, in the order of its coordinates. -/
def compassPatchIndex (code : ℕ) (positions : List ℕ) : ℕ :=
  positions.foldl (fun n i => 3 * n + compassPatchDigit code i) 0

/-- Scaled local inequality from the two shift-invariant potentials. -/
def compassPatchCharge (w : Fin 4 → ℕ) (horizontal vertical : Array ℤ) (code : ℕ) : ℤ :=
  12 * (compassPatchReward w code : ℤ) +
    (horizontal[compassPatchIndex code [0, 1, 2, 3, 4, 5]]?.getD 0 -
     horizontal[compassPatchIndex code [3, 4, 5, 6, 7, 8]]?.getD 0) +
    (vertical[compassPatchIndex code [0, 1, 3, 4, 6, 7]]?.getD 0 -
     vertical[compassPatchIndex code [1, 2, 4, 5, 7, 8]]?.getD 0)

private def patchWord (g : Fin 9 → Fin 3) : ℕ :=
  (g 0).val * 6561 + (g 1).val * 2187 + (g 2).val * 729 +
  (g 3).val * 243 + (g 4).val * 81 + (g 5).val * 27 +
  (g 6).val * 9 + (g 7).val * 3 + (g 8).val

private theorem patchWord_lt (g : Fin 9 → Fin 3) : patchWord g < 19683 := by
  have h0 := (g 0).isLt
  have h1 := (g 1).isLt
  have h2 := (g 2).isLt
  have h3 := (g 3).isLt
  have h4 := (g 4).isLt
  have h5 := (g 5).isLt
  have h6 := (g 6).isLt
  have h7 := (g 7).isLt
  have h8 := (g 8).isLt
  unfold patchWord
  omega

private theorem patchDigit_word (g : Fin 9 → Fin 3) (i : Fin 9) :
    compassPatchDigit (patchWord g) i = (g i).val := by
  have h0 := (g 0).isLt
  have h1 := (g 1).isLt
  have h2 := (g 2).isLt
  have h3 := (g 3).isLt
  have h4 := (g 4).isLt
  have h5 := (g 5).isLt
  have h6 := (g 6).isLt
  have h7 := (g 7).isLt
  have h8 := (g 8).isLt
  fin_cases i <;> norm_num [compassPatchDigit, patchWord] <;> omega

private def patchPosition {m : ℕ} (v : ZMod m × ZMod m) (i : Fin 9) : ZMod m × ZMod m :=
  (v.1 + (↑(i.val / 3) : ZMod m) - 1, v.2 + (↑(i.val % 3) : ZMod m) - 1)

private theorem patchPosition_injective {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : ZMod m × ZMod m) : Function.Injective (patchPosition v) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hx : (↑(i.val / 3) : ZMod m) = ↑(j.val / 3) := by
    have he := congrArg Prod.fst h
    change v.1 + (↑(i.val / 3) : ZMod m) - 1 = v.1 + ↑(j.val / 3) - 1 at he
    exact add_left_cancel (sub_left_inj.mp he)
  have hy : (↑(i.val % 3) : ZMod m) = ↑(j.val % 3) := by
    have he := congrArg Prod.snd h
    change v.2 + (↑(i.val % 3) : ZMod m) - 1 = v.2 + ↑(j.val % 3) - 1 at he
    exact add_left_cancel (sub_left_inj.mp he)
  have hix := congrArg ZMod.val hx
  have hiy := congrArg ZMod.val hy
  rw [ZMod.val_natCast_of_lt (by omega : i.val / 3 < m),
    ZMod.val_natCast_of_lt (by omega : j.val / 3 < m)] at hix
  rw [ZMod.val_natCast_of_lt (by omega : i.val % 3 < m),
    ZMod.val_natCast_of_lt (by omega : j.val % 3 < m)] at hiy
  apply Fin.ext
  omega

private def patchStepZ (d : Fin 4) : ℤ × ℤ := ![(1,0), (-1,0), (0,1), (0,-1)] d

private theorem patch_position_near_integer (i j : Fin 9) (h : j ∈ compassPatchOrthogonal i) :
    ∃ d : Fin 4, (↑(i.val / 3) : ℤ) = ↑(j.val / 3) + (patchStepZ d).1 ∧
      (↑(i.val % 3) : ℤ) = ↑(j.val % 3) + (patchStepZ d).2 := by
  revert h
  decide +kernel +revert

private theorem patch_position_near {m : ℕ} (v : ZMod m × ZMod m) (i j : Fin 9)
    (h : j ∈ compassPatchOrthogonal i) :
    ∃ d, patchPosition v i = patchPosition v j + manhattanStep m d := by
  obtain ⟨d, hx, hy⟩ := patch_position_near_integer i j h
  refine ⟨d, Prod.ext ?_ ?_⟩
  · have he := congrArg (fun z : ℤ => (z : ZMod m)) hx
    simp only [Int.cast_natCast, Int.cast_add] at he
    have hs : ((patchStepZ d).1 : ZMod m) = (manhattanStep m d).1 := by
      fin_cases d <;> norm_num [patchStepZ, manhattanStep]
    simp only [patchPosition, Prod.fst_add, he, hs]
    abel
  · have he := congrArg (fun z : ℤ => (z : ZMod m)) hy
    simp only [Int.cast_natCast, Int.cast_add] at he
    have hs : ((patchStepZ d).2 : ZMod m) = (manhattanStep m d).2 := by
      fin_cases d <;> norm_num [patchStepZ, manhattanStep]
    simp only [patchPosition, Prod.snd_add, he, hs]
    abel

private def compassPatchLabel {m : ℕ} [NeZero m] (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) : Fin 3 :=
  if (A v).isSome then 2 else if (heardTransmitters (manhattanStep m) A v).card ≤ M then 1 else 0

private theorem patchLabel_transmitting {m : ℕ} [NeZero m] (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    compassPatchLabel M A v = 2 ↔ (A v).isSome := by
  cases h : A v with
  | none => simp [compassPatchLabel, h]; split <;> decide
  | some j => simp [compassPatchLabel, h]

private theorem patchLabel_listening {m : ℕ} [NeZero m] (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    compassPatchLabel M A v = 1 ↔
      A v = none ∧ (heardTransmitters (manhattanStep m) A v).card ≤ M := by
  cases h : A v <;> simp [compassPatchLabel, h]

private def slotPatchWord {m : ℕ} [NeZero m] (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) : ℕ :=
  patchWord (fun i => compassPatchLabel M A (patchPosition v i))

private theorem slotPatchDigit_val {m : ℕ} [NeZero m] (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) (i : Fin 9) :
    compassPatchDigit (slotPatchWord M A v) i = (compassPatchLabel M A (patchPosition v i)).val :=
  patchDigit_word _ i

private theorem slotPatchWord_valid {m : ℕ} [NeZero m] (hm : 3 ≤ m) (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    compassPatchValid M (slotPatchWord M A v) = true := by
  classical
  apply decide_eq_true
  intro i hi
  have hr : compassPatchLabel M A (patchPosition v i) = 1 :=
    Fin.ext ((slotPatchDigit_val M A v i).symm.trans hi)
  have hheard := ((patchLabel_listening M A _).mp hr).2
  let neighbors : List (Fin 9) := (compassPatchOrthogonal i).filter fun (j : Fin 9) =>
    compassPatchDigit (slotPatchWord M A v) j.val == 2
  let place : Fin 9 ↪ ZMod m × ZMod m := ⟨patchPosition v, patchPosition_injective hm v⟩
  have hN : (compassPatchOrthogonal i).Nodup := by fin_cases i <;> decide +kernel
  have hcard : (neighbors.toFinset.map place).card = neighbors.length := by
    rw [Finset.card_map, List.toFinset_card_of_nodup (hN.filter _)]
  have hsub : neighbors.toFinset.map place ⊆ heardTransmitters (manhattanStep m) A (patchPosition v i) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
    have hj' : j ∈ neighbors := List.mem_toFinset.mp hj
    obtain ⟨hjorth, hjtx⟩ := List.mem_filter.mp hj'
    have hjtag : compassPatchLabel M A (patchPosition v j) = 2 :=
      Fin.ext ((slotPatchDigit_val M A v j).symm.trans (beq_iff_eq.mp hjtx))
    simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(patchLabel_transmitting M A _).mp hjtag, patch_position_near v i j hjorth⟩
  rw [List.countP_eq_length_filter]
  change neighbors.length ≤ M
  rw [← hcard]
  exact (Finset.card_mono hsub).trans hheard

private def targetIndex (d : Fin 4) : Fin 9 := ![7, 1, 5, 3] d

private theorem patchPosition_center {m : ℕ} (v : ZMod m × ZMod m) : patchPosition v 4 = v := by
  apply Prod.ext <;> norm_num [patchPosition]

private theorem patchPosition_target {m : ℕ} (v : ZMod m × ZMod m) (d : Fin 4) :
    patchPosition v (targetIndex d) = v + manhattanStep m d := by
  fin_cases d <;> apply Prod.ext <;> norm_num [patchPosition, targetIndex, manhattanStep] <;> ring

private theorem slotPatchReward_upper {m : ℕ} [NeZero m] (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (hA : ActiveCollisionSlot (manhattanStep m) M A)
    (w : Fin 4 → ℕ) (v : ZMod m × ZMod m) :
    compassReward (fun d => (w d : ℝ)) A v ≤ (compassPatchReward w (slotPatchWord M A v) : ℝ) := by
  cases hv : A v with
  | none => simp [compassReward, hv]
  | some d =>
    have hu : compassPatchLabel M A v = 2 := (patchLabel_transmitting M A v).mpr (by simp [hv])
    have ht : compassPatchLabel M A (v + manhattanStep m d) = 1 :=
      (patchLabel_listening M A _).mpr (hA v d hv)
    have hd : compassPatchDigit (slotPatchWord M A v) (targetIndex d) = 1 := by
      rw [slotPatchDigit_val, patchPosition_target, ht]
      rfl
    have hc : compassPatchDigit (slotPatchWord M A v) 4 = 2 := by
      change compassPatchDigit (slotPatchWord M A v) ((4 : Fin 9) : ℕ) = _
      rw [slotPatchDigit_val, patchPosition_center, hu]
      rfl
    simp only [compassReward, hv, Option.elim_some, Nat.cast_le]
    unfold compassPatchReward
    simp only [hc, ite_true]
    fin_cases d
    · change compassPatchDigit (slotPatchWord M A v) 7 = 1 at hd
      simp only [hd, ite_true]
      exact (le_max_left _ _).trans (le_max_left _ _)
    · change compassPatchDigit (slotPatchWord M A v) 1 = 1 at hd
      simp only [hd, ite_true]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · change compassPatchDigit (slotPatchWord M A v) 5 = 1 at hd
      simp only [hd, ite_true]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · change compassPatchDigit (slotPatchWord M A v) 3 = 1 at hd
      simp only [hd, ite_true]
      exact (le_max_right _ _).trans (le_max_right _ _)

private theorem slotPatchIndex_horizontal {m : ℕ} [NeZero m] (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    compassPatchIndex (slotPatchWord M A (v - manhattanStep m 0)) [3,4,5,6,7,8] =
      compassPatchIndex (slotPatchWord M A v) [0,1,2,3,4,5] := by
  have h (i : Fin 6) :
      patchPosition (v - manhattanStep m 0) (⟨i.val + 3, by omega⟩ : Fin 9) =
        patchPosition v (⟨i.val, by omega⟩ : Fin 9) := by
    fin_cases i <;> apply Prod.ext <;> norm_num [patchPosition, manhattanStep] <;> ring
  have hd (i : Fin 6) :
      compassPatchDigit (slotPatchWord M A (v - manhattanStep m 0)) (i.val + 3) =
        compassPatchDigit (slotPatchWord M A v) i.val := by
    change compassPatchDigit _ ((⟨i.val + 3, by omega⟩ : Fin 9) : ℕ) =
      compassPatchDigit _ ((⟨i.val, by omega⟩ : Fin 9) : ℕ)
    rw [slotPatchDigit_val, slotPatchDigit_val, h]
  have h₀ := hd 0
  have h₁ := hd 1
  have h₂ := hd 2
  have h₃ := hd 3
  have h₄ := hd 4
  have h₅ := hd 5
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  simp only [compassPatchIndex, List.foldl_cons, List.foldl_nil, h₀, h₁, h₂, h₃, h₄, h₅]

private theorem slotPatchIndex_vertical {m : ℕ} [NeZero m] (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    compassPatchIndex (slotPatchWord M A (v - manhattanStep m 2)) [1,2,4,5,7,8] =
      compassPatchIndex (slotPatchWord M A v) [0,1,3,4,6,7] := by
  let j : Fin 6 → Fin 9 := ![0,1,3,4,6,7]
  have h (i : Fin 6) :
      patchPosition (v - manhattanStep m 2) (j i + 1) = patchPosition v (j i) := by
    fin_cases i <;> apply Prod.ext <;> norm_num [patchPosition, manhattanStep, j] <;> ring
  have hd (i : Fin 6) :
      compassPatchDigit (slotPatchWord M A (v - manhattanStep m 2)) ((j i + 1 : Fin 9) : ℕ) =
        compassPatchDigit (slotPatchWord M A v) (j i : ℕ) := by
    rw [slotPatchDigit_val, slotPatchDigit_val, h]
  have h₀ := hd 0
  have h₁ := hd 1
  have h₂ := hd 2
  have h₃ := hd 3
  have h₄ := hd 4
  have h₅ := hd 5
  norm_num [j] at h₀ h₁ h₂ h₃ h₄ h₅
  simp only [compassPatchIndex, List.foldl_cons, List.foldl_nil, h₀, h₁, h₂, h₃, h₄, h₅]

/-- The exact finite check that each valid coded patch obeys its scaled charge bound. -/
def ExactCompassPatchBound (M rhs : ℕ) (w : Fin 4 → ℕ) (H V : Array ℤ) : Prop :=
  ∀ code < 19683, compassPatchValid M code = true →
    compassPatchCharge w H V code ≤ 12 * (rhs : ℤ)

/-- The local integer patch certificate implies its global weighted compass
inequality, through exact telescoping on the torus. -/
theorem compass_facet_of_patch_certificate (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (M rhs : ℕ) (w : Fin 4 → ℕ) (H V : Array ℤ)
    (hcert : ExactCompassPatchBound M rhs w H V)
    {r : Fin 4 → ℝ} (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)) :
    compassDot (fun d => (w d : ℝ)) r ≤ rhs := by
  apply compass_facet_of_localCharge hm M _ _ _ hr
  intro A hA
  let E (v : ZMod m × ZMod m) : ℝ :=
    ((H[compassPatchIndex (slotPatchWord M A v) [3,4,5,6,7,8]]?.getD 0 : ℤ) : ℝ) / 12
  let N (v : ZMod m × ZMod m) : ℝ :=
    ((V[compassPatchIndex (slotPatchWord M A v) [1,2,4,5,7,8]]?.getD 0 : ℤ) : ℝ) / 12
  refine ⟨E, N, fun v => ?_⟩
  have hloc := hcert (slotPatchWord M A v) (patchWord_lt _) (slotPatchWord_valid hm M A v)
  have hReal : (compassPatchCharge w H V (slotPatchWord M A v) : ℝ) ≤ 12 * (rhs : ℝ) := by
    exact_mod_cast hloc
  unfold compassPatchCharge at hReal
  push_cast at hReal
  have hrew := slotPatchReward_upper M A hA w v
  dsimp only [E, N]
  rw [slotPatchIndex_horizontal, slotPatchIndex_vertical]
  linarith only [hReal, hrew]

open Lean Elab Command in
run_cmd do
  let n := ``compass_facet_of_patch_certificate
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
