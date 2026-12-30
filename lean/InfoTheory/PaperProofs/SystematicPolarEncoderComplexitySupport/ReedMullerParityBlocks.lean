import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerParitySymmetry

/-! The zero-head block and its factorization through the middle weight layer. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

abbrev RMZeroHead (r : ℕ) := {w : Word (2 * r) // wordWeight w ≤ r}
abbrev RMOneHead (r : ℕ) := {w : Word (2 * r) // wordWeight w + 1 ≤ r}
abbrev RMMiddleLayer (r : ℕ) := {w : Word (2 * r) // wordWeight w = r}

theorem wordWeight_cons {m : ℕ} (b : Bool) (w : Word m) :
    wordWeight (Fin.cons b w) = (if b then 1 else 0) + wordWeight w := by
  unfold wordWeight
  rw [Fin.sum_univ_succ]
  simp

def rmHeadZero (r : ℕ) (w : RMZeroHead r) : SelfDualRMInfo r :=
  ⟨Fin.cons false w.val, by simpa [wordWeight_cons] using w.property⟩

def rmHeadOne (r : ℕ) (w : RMOneHead r) : SelfDualRMInfo r :=
  ⟨Fin.cons true w.val, by simpa [wordWeight_cons, add_comm] using w.property⟩

private theorem wordCons_le {m : ℕ} {a b : Bool} {u v : Word m} :
    (Fin.cons a u : Word (m + 1)) ≤ (Fin.cons b v : Word (m + 1)) ↔ a ≤ b ∧ u ≤ v := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
  · rintro ⟨hab, huv⟩ i
    exact Fin.cases (by simpa using hab) (fun j => by simpa using huv j) i

private theorem wordComplement_cons {m : ℕ} (b : Bool) (w : Word m) :
    wordComplement (Fin.cons b w) = Fin.cons (!b) (wordComplement w) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- No Boolean interval can contribute when the complemented row and the
information column both came from words with first bit one. -/
theorem complementedParity_oneHead_zero (r : ℕ) (u v : RMOneHead r) :
    complementedParity r (rmHeadOne r u) (rmHeadOne r v) = 0 := by
  rw [complementedParity_entry_sum]
  apply Finset.sum_eq_zero
  intro w _
  apply ite_eq_right
  rintro ⟨_, hlo, hhi⟩
  have h := (hlo 0).trans (hhi 0)
  exact (by decide : ¬ (true ≤ false)) h

noncomputable def rmMiddleDisjoint (r : ℕ) : Matrix (RMZeroHead r) (RMMiddleLayer r) (ZMod 2) :=
  fun u w => if w.val ≤ wordComplement u.val then 1 else 0

noncomputable def rmMiddleContainment (r : ℕ) : Matrix (RMMiddleLayer r) (RMZeroHead r) (ZMod 2) :=
  fun w v => if v.val ≤ w.val then 1 else 0

/-- The zero-head block factors through the middle layer: smaller tail
weights occur twice in its parity sum and cancel. -/
theorem complementedParity_zeroHead_factor (r : ℕ) (u v : RMZeroHead r) :
    complementedParity r (rmHeadZero r u) (rmHeadZero r v) =
      (rmMiddleDisjoint r * rmMiddleContainment r) u v := by
  classical
  rw [complementedParity_entry_sum, Matrix.mul_apply]
  change (∑ w : Word (2 * r + 1), if wordWeight w ≤ r ∧ Fin.cons false v.val ≤ w ∧
      w ≤ wordComplement (Fin.cons false u.val) then (1 : ZMod 2) else 0) = _
  let e : Bool × Word (2 * r) ≃ Word (2 * r + 1) := Fin.consEquiv (fun _ => Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hpoint (w : Word (2 * r)) :
      (∑ b : Bool, if wordWeight (e (b,w)) ≤ r ∧ Fin.cons false v.val ≤ e (b,w) ∧
          e (b,w) ≤ wordComplement (Fin.cons false u.val) then (1 : ZMod 2) else 0) =
        if wordWeight w = r ∧ v.val ≤ w ∧ w ≤ wordComplement u.val then 1 else 0 := by
    rw [Fintype.sum_bool]
    simp only [e, Fin.consEquiv_apply, wordWeight_cons, wordComplement_cons, Bool.not_false, wordCons_le]
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases h₁ : v.val ≤ w <;> by_cases h₂ : w ≤ wordComplement u.val
    · by_cases hw : wordWeight w = r
      · simp [hw, h₁, h₂]
      · by_cases hsmall : wordWeight w < r
        · have hstep : 1 + wordWeight w ≤ r := by omega
          simp [h₁, h₂, hw, hsmall.le, hstep, htwo]
        · have hlarge : ¬ (wordWeight w ≤ r) := by omega
          have hstep : ¬ (1 + wordWeight w ≤ r) := by omega
          simp [h₁, h₂, hw, hlarge, hstep]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  simp_rw [hpoint]
  let f (w : Word (2 * r)) : ZMod 2 :=
    (if w ≤ wordComplement u.val then 1 else 0) * (if v.val ≤ w then 1 else 0)
  change _ = ∑ w : RMMiddleLayer r, f w.val
  have hs := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Word (2 * r))))
    (p := fun w => wordWeight w = r) f
  simp only [Finset.subtype_univ] at hs
  rw [hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : wordWeight w = r <;> by_cases h₁ : v.val ≤ w <;>
    by_cases h₂ : w ≤ wordComplement u.val <;> simp [hw, h₁, h₂, f]


private theorem word_eq_of_le_of_eq_weight {m : ℕ} {x y : Word m}
    (hxy : x ≤ y) (hweight : wordWeight x = wordWeight y) : x = y := by
  have hpoint (i : Fin m) : (if x i then 1 else 0 : ℕ) ≤ if y i then 1 else 0 := by
    have hi := hxy i
    have hf : ¬ (true ≤ false) := by decide
    cases hx : x i <;> cases hy : y i <;> simp_all
  have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hpoint i)).1 hweight
  funext i
  have hi := h i (Finset.mem_univ i)
  cases hx : x i <;> cases hy : y i <;> simp_all

private def leftDifference {m : ℕ} (x y : Word m) : Word m :=
  fun i => x i && !y i

private theorem le_leftDifference_iff {m : ℕ} (w x y : Word m) :
    w ≤ leftDifference x y ↔ w ≤ x ∧ w ≤ wordComplement y := by
  have hf : ¬ (true ≤ false) := by decide
  constructor
  · intro h
    constructor <;> intro i <;> specialize h i
    all_goals cases hw : w i <;> cases hx : x i <;> cases hy : y i <;>
      simp_all [leftDifference, wordComplement]
  · rintro ⟨hx, hy⟩ i
    specialize hx i
    specialize hy i
    cases hw : w i <;> cases hxi : x i <;> cases hyi : y i <;>
      simp_all [leftDifference, wordComplement]

private theorem leftDifference_zero_iff {m : ℕ} (x y : Word m) :
    leftDifference x y = (fun _ => false) ↔ x ≤ y := by
  have hf : ¬ (true ≤ false) := by decide
  constructor
  · intro h i
    have hi := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp_all [leftDifference]
  · intro h
    funext i
    have hi := h i
    cases hx : x i <;> cases hy : y i <;> simp [leftDifference, hx, hy]
    exact hf (by simpa only [hx, hy] using hi)

/-- The middle-layer factors multiply in the other order to the identity. -/
theorem rmMiddle_containment_mul_disjoint (r : ℕ) :
    rmMiddleContainment r * rmMiddleDisjoint r = 1 := by
  classical
  ext u v
  let z := leftDifference u.val v.val
  let bottom : Word (2 * r) := fun _ => false
  have h (w : Word (2 * r)) : w ≤ u.val ∧ w ≤ wordComplement v.val ↔ w ≤ z :=
    (le_leftDifference_iff w u.val v.val).symm
  calc
    _ = ∑ w : Word (2 * r), if w ≤ z then (1 : ZMod 2) else 0 := by
      rw [Matrix.mul_apply]
      let f (w : Word (2 * r)) : ZMod 2 :=
        (if w ≤ u.val then 1 else 0) * (if v.val ≤ wordComplement w then 1 else 0)
      change (∑ w : RMZeroHead r, f w.val) = _
      have hflip (w : Word (2 * r)) : v.val ≤ wordComplement w ↔ w ≤ wordComplement v.val := by
        constructor <;> intro hw i <;> specialize hw i
        all_goals
          have hf : ¬ (true ≤ false) := by decide
          cases hw' : w i <;> cases hv' : v.val i <;> simp_all [wordComplement]
      have hs := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Word (2 * r))))
        (p := fun w => wordWeight w ≤ r) f
      simp only [Finset.subtype_univ] at hs
      rw [hs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h₁ : w ≤ u.val <;> by_cases h₂ : w ≤ wordComplement v.val
      · have hp : wordWeight w ≤ r := (wordWeight_mono h₁).trans u.property.le
        simp [hp, f, hflip, h₁, h₂, ← h]
      · by_cases hp : wordWeight w ≤ r <;>
          simp [hp, f, hflip, h₁, h₂, ← h]
      · by_cases hp : wordWeight w ≤ r <;>
          simp [hp, f, hflip, h₁, h₂, ← h]
      · by_cases hp : wordWeight w ≤ r <;>
          simp [hp, f, hflip, h₁, h₂, ← h]
    _ = ((zeta (2 * r) * zeta (2 * r)) : Matrix (Word (2 * r)) (Word (2 * r)) (ZMod 2)) z bottom := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro w _
      have hb : bottom ≤ w := fun i => Bool.false_le (w i)
      simp [zeta_entry, hb]
    _ = _ := by
      rw [zeta_involutive, Matrix.one_apply, Matrix.one_apply]
      have hz : z = bottom ↔ u = v := by
        rw [leftDifference_zero_iff]
        exact ⟨fun huv => Subtype.ext (word_eq_of_le_of_eq_weight huv (u.property.trans v.property.symm)),
          fun h => h ▸ le_rfl⟩
      simp [hz]

/-- Consequently the zero-head block is idempotent. -/
theorem complementedParity_zeroHead_idempotent (r : ℕ) :
    let A := (complementedParity r).submatrix (rmHeadZero r) (rmHeadZero r)
    A * A = A := by
  have h : (complementedParity r).submatrix (rmHeadZero r) (rmHeadZero r) =
      rmMiddleDisjoint r * rmMiddleContainment r := by
    ext u v
    exact complementedParity_zeroHead_factor r u v
  change (complementedParity r).submatrix (rmHeadZero r) (rmHeadZero r) *
    (complementedParity r).submatrix (rmHeadZero r) (rmHeadZero r) = _
  rw [h]
  calc
    _ = rmMiddleDisjoint r * (rmMiddleContainment r * rmMiddleDisjoint r) * rmMiddleContainment r := by
      simp [Matrix.mul_assoc]
    _ = _ := by rw [rmMiddle_containment_mul_disjoint, Matrix.mul_one]


end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
