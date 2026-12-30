import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfileGeometry
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedShortWords

/-! Complete natural-code enumeration of the finite rational phase-profile meshes. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- The radix for a single cell with `size` counts between zero and the denominator. -/
def codedProfileRadix (size denominator : ℕ) : ℕ := (denominator + 1) ^ size

theorem codedProfileRadix_primrec {A : Type*} [Primcodable A] {size denominator : A → ℕ}
    (hs : Primrec size) (hd : Primrec denominator) :
    Primrec (fun x => codedProfileRadix (size x) (denominator x)) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.succ.comp hd) hs

/-- The encoded simplex counts in one cell. -/
def codedProfileCell (size denominator code i : ℕ) : ℕ :=
  codedWordDigit (codedProfileRadix size denominator) code i

theorem codedProfileCell_primrec {A : Type*} [Primcodable A] {size denominator code i : A → ℕ}
    (hs : Primrec size) (hd : Primrec denominator) (hc : Primrec code) (hi : Primrec i) :
    Primrec (fun x => codedProfileCell (size x) (denominator x) (code x) (i x)) :=
  codedWordDigit_primrec (codedProfileRadix_primrec hs hd) hc hi

/-- An individual mass numerator in an encoded phase profile. -/
def codedProfileCount (size denominator code i x : ℕ) : ℕ :=
  codedWordDigit (denominator + 1) (codedProfileCell size denominator code i) x

theorem codedProfileCount_primrec {A : Type*} [Primcodable A]
    {size denominator code i x : A → ℕ}
    (hs : Primrec size) (hd : Primrec denominator) (hc : Primrec code) (hi : Primrec i) (hx : Primrec x) :
    Primrec (fun a => codedProfileCount (size a) (denominator a) (code a) (i a) (x a)) :=
  codedWordDigit_primrec (Primrec.succ.comp hd) (codedProfileCell_primrec hs hd hc hi) hx

/-- Check the simplex sum at every cell. -/
def codedPhaseProfileValid (m size denominator code : ℕ) : Bool :=
  (List.range m).all fun i => decide (codedCountsValid size denominator (codedProfileCell size denominator code i))

theorem codedPhaseProfileValid_primrec {A : Type*} [Primcodable A] {m size denominator code : A → ℕ}
    (hm : Primrec m) (hs : Primrec size) (hd : Primrec denominator) (hc : Primrec code) :
    Primrec (fun x => codedPhaseProfileValid (m x) (size x) (denominator x) (code x)) :=
  Primrec.list_all (Primrec.list_range.comp hm)
    ((codedCountsValid_primrec (hs.comp Primrec.fst) (hd.comp Primrec.fst)
      (codedProfileCell_primrec (hs.comp Primrec.fst) (hd.comp Primrec.fst)
        (hc.comp Primrec.fst) Primrec.snd)).decide.to₂)

/-- All valid profile codes in the bounded range. -/
def codedPhaseProfiles (m size denominator : ℕ) : List ℕ :=
  (List.range (codedProfileRadix size denominator ^ m)).filter
    (codedPhaseProfileValid m size denominator ·)

theorem codedPhaseProfiles_primrec {A : Type*} [Primcodable A] {m size denominator : A → ℕ}
    (hm : Primrec m) (hs : Primrec size) (hd : Primrec denominator) :
    Primrec (fun x => codedPhaseProfiles (m x) (size x) (denominator x)) := by
  have hp : PrimrecPred (fun x : A × ℕ => codedPhaseProfileValid (m x.1) (size x.1) (denominator x.1) x.2 = true) := by
    refine ⟨inferInstance, ?_⟩
    simpa using codedPhaseProfileValid_primrec (hm.comp Primrec.fst) (hs.comp Primrec.fst)
      (hd.comp Primrec.fst) Primrec.snd
  simpa only [codedPhaseProfiles, Bool.decide_coe] using profileListFilter_primrec
    (p := fun x i => codedPhaseProfileValid (m x) (size x) (denominator x) i = true)
    (Primrec.list_range.comp ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
      (codedProfileRadix_primrec hs hd) hm)) hp

/-- Encode a typed profile by encoding each cell, then encoding the word of cells. -/
def encodeCodedPhaseProfile {m size denominator : ℕ}
    (p : Fin m → SimplexCounts (Fin size) denominator) :
    Fin (codedProfileRadix size denominator ^ m) :=
  finFunctionFinEquiv fun i => finFunctionFinEquiv (p i).val

theorem codedProfileCell_encode {m size denominator : ℕ}
    (p : Fin m → SimplexCounts (Fin size) denominator) (i : Fin m) :
    codedProfileCell size denominator (encodeCodedPhaseProfile p).val i.val =
      (finFunctionFinEquiv (p i).val).val := by
  unfold codedProfileCell
  rw [codedWordDigit_eq (encodeCodedPhaseProfile p) i]
  change (finFunctionFinEquiv.symm (finFunctionFinEquiv (fun j => finFunctionFinEquiv (p j).val)) i).val = _
  rw [Equiv.symm_apply_apply]

theorem codedPhaseProfiles_mem_encode {m size denominator : ℕ}
    (p : Fin m → SimplexCounts (Fin size) denominator) :
    (encodeCodedPhaseProfile p).val ∈ codedPhaseProfiles m size denominator := by
  rw [codedPhaseProfiles, List.mem_filter, List.mem_range]
  refine ⟨(encodeCodedPhaseProfile p).isLt, ?_⟩
  rw [codedPhaseProfileValid, List.all_eq_true]
  intro i hi
  let j : Fin m := ⟨i, List.mem_range.mp hi⟩
  rw [decide_eq_true_eq, codedProfileCell_encode p j, codedCountsValid_iff]
  simpa using (p j).property

theorem codedProfileCount_encode {m size denominator : ℕ}
    (p : Fin m → SimplexCounts (Fin size) denominator) (i : Fin m) (x : Fin size) :
    codedProfileCount size denominator (encodeCodedPhaseProfile p).val i.val x.val = ((p i).val x).val := by
  unfold codedProfileCount
  rw [codedProfileCell_encode, codedWordDigit_eq]
  simp

/-- Extract the typed profile represented by a member of the enumerated list. -/
def decodeCodedPhaseProfile {m size denominator u : ℕ} (hu : u ∈ codedPhaseProfiles m size denominator) :
    Fin m → SimplexCounts (Fin size) denominator := by
  rw [codedPhaseProfiles, List.mem_filter, List.mem_range, codedPhaseProfileValid, List.all_eq_true] at hu
  let code : Fin (codedProfileRadix size denominator ^ m) := ⟨u, hu.1⟩
  intro i
  let cell := finFunctionFinEquiv.symm code i
  refine ⟨finFunctionFinEquiv.symm cell, (codedCountsValid_iff cell).mp ?_⟩
  have hvalid := of_decide_eq_true (hu.2 i.val (List.mem_range.mpr i.isLt))
  simpa only [cell, ← codedWordDigit_eq, code, codedProfileCell] using hvalid

theorem codedProfileCount_decode {m size denominator u : ℕ} (hu : u ∈ codedPhaseProfiles m size denominator)
    (i : Fin m) (x : Fin size) :
    codedProfileCount size denominator u i.val x.val = ((decodeCodedPhaseProfile hu i).val x).val := by
  rfl

theorem codedPhaseProfiles_surj {m size denominator u : ℕ} (hu : u ∈ codedPhaseProfiles m size denominator) :
    ∃ p : Fin m → SimplexCounts (Fin size) denominator, (encodeCodedPhaseProfile p).val = u := by
  refine ⟨decodeCodedPhaseProfile hu, ?_⟩
  let U : Fin (codedProfileRadix size denominator ^ m) :=
    ⟨u, List.mem_range.mp (List.mem_filter.mp hu).1⟩
  change (finFunctionFinEquiv (fun i => finFunctionFinEquiv
    (finFunctionFinEquiv.symm (finFunctionFinEquiv.symm U i)))).val = u
  have h : (fun i => finFunctionFinEquiv (finFunctionFinEquiv.symm (finFunctionFinEquiv.symm U i))) =
      finFunctionFinEquiv.symm U := by
    funext i
    exact Equiv.apply_symm_apply _ _
  rw [h]
  exact congrArg Fin.val (Equiv.apply_symm_apply
    (finFunctionFinEquiv : (Fin m → Fin (codedProfileRadix size denominator)) ≃
      Fin (codedProfileRadix size denominator ^ m)) U)

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedPhaseProfiles_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedPhaseProfiles_mem_encode,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileCount_encode,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileCount_decode,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedPhaseProfiles_surj] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
