import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.AnnularPrefix
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BitOneCylinder

/-! Single-prefix exact-shell lifts with a correction outside the prefix. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

/-- Extending a word on one prefix block preserves its weight. Adding a
fixed word that vanishes on that block adds its weight while retaining
an injective restriction to the original block. -/
theorem prefix_exact_shell_with_correction {t n r w : ℕ} (a : BitVector t)
    (g : Word (t+n)) (hg : g ∈ reedMullerCode (t+n) (r+t))
    (hzero : ∀ y : BitVector n, g (Fin.append a y) = 0) :
    weightCount (indexedReedMuller n r) w ≤
      weightCount (indexedReedMuller (t+n) (r+t)) (w+rmWordWeight g) := by
  classical
  let C := reedMullerCode (t+n) (r+t)
  let J := {c : reedMullerCode n r // rmWordWeight c.val = w}
  letI : Fintype J := Fintype.ofFinite _
  let source (c : J) : C := ⟨prefixWord a c.val.val,prefixWord_mem a c.val.property⟩
  let main : Set (BitVector (t+n)) := {x | ∃ y : BitVector n, x = Fin.append a y}
  have hInj : Function.Injective (fun c : J => fun x : main => (source c).val x.val) := by
    intro c d h
    apply Subtype.ext
    apply Subtype.ext
    funext y
    have he := congrFun h ⟨Fin.append a y,⟨y,rfl⟩⟩
    change prefixWord a c.val.val (Fin.append a y) = prefixWord a d.val.val (Fin.append a y) at he
    simpa [prefixWord_apply_append] using he
  have hOff (c : J) (x : BitVector (t+n)) (hx : x ∉ main) : (source c).val x = 0 := by
    have hne : reservePrefix (show t ≤ t+n by omega) x ≠ a := by
      intro he
      let y : BitVector n := fun j => x (Fin.natAdd t j)
      apply hx
      refine ⟨y,?_⟩
      rw [← he]
      exact Fin.append_castAdd_natAdd.symm
    unfold source prefixWord
    exact ite_eq_right hne
  have hWeight (c : J) : rmWordWeight (source c).val = w :=
    (prefixWord_weight a c.val.val).trans c.property
  have hFix (c : J) : ∃ z ∈ C, rmWordWeight z = w+rmWordWeight g-rmWordWeight (source c).val ∧
      ∀ x ∈ main, z x = 0 := by
    refine ⟨g,hg,by rw [hWeight]; omega,?_⟩
    rintro x ⟨y,rfl⟩
    exact hzero y
  have h := card_le_exact_shell_of_reserved_corrections C main source hInj hOff
    (fun c => by rw [hWeight]; omega) hFix
  rw [indexedReedMuller_weightCount,indexedReedMuller_weightCount]
  simpa only [J,C,Nat.card_eq_fintype_card] using h

private theorem exists_bitOne_cylinder_at_dimension {s m r : ℕ}
    (hs : 0 < s) (hsm : s+s ≤ m) (hm : 100 ≤ m) (hr : m ≤ 2*r) :
    ∃ g : Word m, g ∈ reedMullerCode m r ∧
      (2 ∣ rmWordWeight g ∧ ¬4 ∣ rmWordWeight g) ∧
      (rmWordWeight g:ℝ)/(2:ℝ)^m ≤ 3/(2:ℝ)^((m:ℝ)/7) ∧
      ∀ x, reservePrefix hsm x ∈ outsideTwoCylinders s → g x = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hsm
  exact exists_bitOne_cylinder_gadget hs hm hr

/-- At least two fixed zero coordinates put the zero prefix outside
both valuation-one cylinders. Thus the congruence correction is
available for a shrinking-weight shell without affecting restriction. -/
theorem exists_bitOne_gadget_outside_zero_prefix {p n r : ℕ}
    (hp : 2 ≤ p) (hm : 100 ≤ p+n) (hr : p+n ≤ 2*r) :
    ∃ g : Word (p+n), g ∈ reedMullerCode (p+n) r ∧
      (2 ∣ rmWordWeight g ∧ ¬4 ∣ rmWordWeight g) ∧
      (rmWordWeight g:ℝ)/(2:ℝ)^(p+n) ≤ 3/(2:ℝ)^(((p+n:ℕ):ℝ)/7) ∧
      ∀ y : BitVector n, g (Fin.append (0 : BitVector p) y) = 0 := by
  have htwo : 1+1 ≤ p+n := by omega
  obtain ⟨g,hCode,hVal,hWeight,hZero⟩ := exists_bitOne_cylinder_at_dimension
    (s := 1) (by decide) htwo hm hr
  refine ⟨g,hCode,hVal,hWeight,?_⟩
  intro y
  apply hZero
  have h : reservePrefix htwo (Fin.append (0 : BitVector p) y) =
      Fin.append (0 : BitVector 1) (0 : BitVector 1) := by
    have hzero : Fin.append (0 : BitVector 1) (0 : BitVector 1) = 0 := by decide
    rw [hzero]
    funext i
    let j : Fin p := ⟨i.val,i.isLt.trans_le hp⟩
    have hj : Fin.castLE htwo i = Fin.castAdd n j := Fin.ext rfl
    rw [reservePrefix,hj,Fin.append_left]
    rfl
  rw [h,append_mem_outsideTwoCylinders_iff]
  exact ⟨by decide,by decide⟩

open Lean in
run_cmd do
  for name in #[``prefix_exact_shell_with_correction, ``exists_bitOne_gadget_outside_zero_prefix] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
