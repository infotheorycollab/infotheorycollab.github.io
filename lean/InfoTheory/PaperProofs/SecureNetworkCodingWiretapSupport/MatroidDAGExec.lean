import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidDAG
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableEncodings

/-!
# Computable Matroid-to-DAG Encoder (`matroidDAGExec` & `matroidToDAGCode`)

Constructs an explicit, canonical, bitmask-indexed wiretap DAG `matroidDAGExec M` for any finite
matroid `M : FiniteMatroid a` that is:
1. Canonically isomorphic to `matroidDAG M` (`matroidDAGExec_iso`), hence preserving `IsSimple`,
   `HasTwoEqualDisjointSourceTaps`, `weakSecrecyCap`, and `perfectSecrecyCap`;
2. Computably encoded directly from `encodeMatroid ⟨a, M⟩` via a `Computable` function
   `matroidToDAGRawCode : ℕ → ℕ` (`encodeDAG (matroidDAGExec M) = matroidToDAGRawCode (encodeMatroid ⟨a, M⟩)`).
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory

/-! ## 1. Bitmask Helpers on `ℕ` (Computable) -/

/-- Test bit `i` of `mask` using elementary division/mod (clearly `Computable`). -/
def testBitNat (mask i : ℕ) : Bool :=
  decide ((mask / 2 ^ i) % 2 = 1)

lemma testBitNat_eq (mask i : ℕ) : testBitNat mask i = mask.testBit i := by
  unfold testBitNat
  rw [Nat.testBit_eq_decide_div_mod_eq]

lemma computable_nat_pow2 : Computable (fun n : ℕ => 2 ^ n) := by
  have h : Computable (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) n) :=
    Computable.nat_rec Computable.id (Computable.const 1)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => simp [pow_succ', ih]

private lemma comp_nat_le_m : Computable₂ (fun a b : ℕ => decide (a ≤ b)) := by
  have h1 : Computable (fun p : ℕ × ℕ => Nat.casesOn (motive := fun _ => Bool) (p.1 - p.2) true (fun _ => false)) :=
    Computable.nat_casesOn (f := fun p : ℕ × ℕ => p.1 - p.2) (g := fun _ => true) (h := fun _ _ => false)
      Primrec.nat_sub.to_comp (Computable.const true) (Computable.const false).to₂
  exact h1.of_eq fun p => by
    by_cases h : p.1 ≤ p.2
    · have h0 : p.1 - p.2 = 0 := Nat.sub_eq_zero_of_le h
      simp [h, h0]
    · have hpos : 0 < p.1 - p.2 := Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [h, hk]

private lemma comp_bool_and_m : Computable₂ (fun a b : Bool => a && b) :=
  (Computable.cond Computable.fst Computable.snd (Computable.const false)).of_eq fun p => by
    cases p.1 <;> rfl

lemma computable_nat_eq : Computable₂ (fun a b : ℕ => decide (a = b)) := by
  have h := comp_bool_and_m.comp comp_nat_le_m (comp_nat_le_m.comp Computable.snd Computable.fst)
  exact h.of_eq fun p => by
    by_cases he : p.1 = p.2
    · rw [he]; simp
    · simp only [he, decide_false]
      by_cases h1 : p.1 ≤ p.2
      · have h2 : ¬ p.2 ≤ p.1 := by omega
        simp [h1, h2]
      · simp [h1]

lemma computable_testBitNat : Computable₂ testBitNat := by
  unfold testBitNat
  exact computable_nat_eq.comp
    (Primrec.nat_mod.to_comp.comp
      (Primrec.nat_div.to_comp.comp Computable.fst (computable_nat_pow2.comp Computable.snd))
      (Computable.const 2))
    (Computable.const 1)

/-- Number of bits `< a` set in `mask`. -/
def popcountMask (a mask : ℕ) : ℕ :=
  ((List.range a).filter (fun i => testBitNat mask i)).length

lemma computable_popcountMask : Computable₂ popcountMask := by
  unfold popcountMask
  exact Computable.list_length.comp
    (comp_list_filter (Primrec.list_range.to_comp.comp Computable.fst)
      (computable_testBitNat.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂)

lemma popcountMask_eq_card (a mask : ℕ) :
    popcountMask a mask = (bitmaskToFinset a mask).card := by
  unfold popcountMask bitmaskToFinset
  have h1 : ((List.range a).filter (fun i => testBitNat mask i)).length =
      ((List.finRange a).filter (fun i : Fin a => mask.testBit i.1)).length := by
    have hmap : List.range a = (List.finRange a).map Fin.val := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    rw [hmap, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun i _ => ?_
    exact testBitNat_eq mask i.1
  rw [h1]
  have hnd : ((List.finRange a).filter (fun i : Fin a => mask.testBit i.1)).Nodup :=
    (List.nodup_finRange a).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp [List.mem_filter, List.mem_finRange]

lemma matroidRankList_getD {a : ℕ} (M : FiniteMatroid a) {mask : ℕ} (hmask : mask < 2 ^ a) :
    (matroidRankList M).getD mask 0 = M.rank (bitmaskToFinset a mask) := by
  unfold matroidRankList
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmask]
  rfl

/-! ## 2. Canonical Vertex and Edge Tags for `MatroidV M` and `MatroidE M` -/

/-- Canonical tag for `DepSub M`. -/
def depTag {a : ℕ} {M : FiniteMatroid a} (p : DepSub M) : ℕ :=
  Nat.pair p.1.1.1 (finsetToBitmask p.1.2)

/-- Canonical tag for `AuxIdx M`. -/
def auxTag {a : ℕ} {M : FiniteMatroid a} : AuxIdx M → ℕ
  | none => 0
  | some p => depTag p + 1

/-- Canonical injective `ℕ`-tag for every vertex of `MatroidV M`. -/
def matroidVTag {a : ℕ} {M : FiniteMatroid a} : MatroidV M → ℕ
  | .src => Nat.pair 0 0
  | .tapHop b j => Nat.pair 1 (Nat.pair (if b then 1 else 0) j.1)
  | .auxHop s j => Nat.pair 2 (Nat.pair (auxTag s) j.1)
  | .vRelay i => Nat.pair 3 i.1
  | .vFan i => Nat.pair 4 i.1
  | .wRelay i => Nat.pair 5 i.1
  | .wFan i => Nat.pair 6 i.1
  | .vC => Nat.pair 7 0
  | .vDep p => Nat.pair 8 (depTag p)
  | .t0 => Nat.pair 9 0
  | .tBasis F => Nat.pair 10 (finsetToBitmask F.1)
  | .tSwap p => Nat.pair 11 (Nat.pair (finsetToBitmask p.1.1) p.1.2.1)
  | .tAux s => Nat.pair 12 (auxTag s)

lemma depTag_injective {a : ℕ} {M : FiniteMatroid a} : Function.Injective (depTag (M := M)) := by
  intro ⟨⟨i₁, J₁⟩, _⟩ ⟨⟨i₂, J₂⟩, _⟩ h
  unfold depTag at h
  have h1 := congrArg (fun n => n.unpair.1) h
  have h2 := congrArg (fun n => n.unpair.2) h
  simp only [Nat.unpair_pair] at h1 h2
  have hi : i₁ = i₂ := Fin.ext h1
  have hJ : J₁ = J₂ := by
    rw [← bitmaskToFinset_finsetToBitmask J₁, ← bitmaskToFinset_finsetToBitmask J₂, h2]
  subst hi; subst hJ; rfl

lemma auxTag_injective {a : ℕ} {M : FiniteMatroid a} : Function.Injective (auxTag (M := M)) := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> simp [auxTag] at h
  · rfl
  · exact congrArg some (depTag_injective h)

lemma matroidVTag_injective {a : ℕ} {M : FiniteMatroid a} :
    Function.Injective (matroidVTag (M := M)) := by
  intro v₁ v₂ h
  have h1 := congrArg (fun n => n.unpair.1) h
  have h2 := congrArg (fun n => n.unpair.2) h
  cases v₁ <;> cases v₂ <;> simp only [matroidVTag, Nat.unpair_pair] at h1 h2 <;>
    try (exfalso; omega)
  · rfl
  · rename_i b₁ j₁ b₂ j₂
    have hb := congrArg (fun n => n.unpair.1) h2
    have hj := congrArg (fun n => n.unpair.2) h2
    simp only [Nat.unpair_pair] at hb hj
    have hb' : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hb <;> rfl
    subst hb'; exact congrArg _ (Fin.ext hj)
  · rename_i s₁ j₁ s₂ j₂
    have hs := congrArg (fun n => n.unpair.1) h2
    have hj := congrArg (fun n => n.unpair.2) h2
    simp only [Nat.unpair_pair] at hs hj
    rw [auxTag_injective hs, Fin.ext hj]
  · exact congrArg _ (Fin.ext h2)
  · exact congrArg _ (Fin.ext h2)
  · exact congrArg _ (Fin.ext h2)
  · exact congrArg _ (Fin.ext h2)
  · rfl
  · exact congrArg _ (depTag_injective h2)
  · rfl
  · rename_i F₁ F₂
    apply congrArg MatroidV.tBasis; apply Subtype.ext
    rw [← bitmaskToFinset_finsetToBitmask F₁.1, ← bitmaskToFinset_finsetToBitmask F₂.1, h2]
  · rename_i p₁ p₂
    have hF := congrArg (fun n => n.unpair.1) h2
    have hi := congrArg (fun n => n.unpair.2) h2
    simp only [Nat.unpair_pair] at hF hi
    apply congrArg MatroidV.tSwap; apply Subtype.ext; apply Prod.ext
    · rw [← bitmaskToFinset_finsetToBitmask p₁.1.1, ← bitmaskToFinset_finsetToBitmask p₂.1.1, hF]
    · exact Fin.ext hi
  · exact congrArg _ (auxTag_injective h2)

/-- Canonical injective `(ℕ × ℕ)`-tag for every edge of `MatroidE M`. -/
def matroidETag {a : ℕ} {M : FiniteMatroid a} (e : MatroidE M) : ℕ × ℕ :=
  (matroidVTag e.tailV, matroidVTag e.headV)

lemma matroidETag_injective {a : ℕ} {M : FiniteMatroid a} :
    Function.Injective (matroidETag (M := M)) := by
  intro e₁ e₂ h
  have ht := matroidVTag_injective (congrArg Prod.fst h)
  have hh := matroidVTag_injective (congrArg Prod.snd h)
  exact MatroidE.simple e₁ e₂ ht hh

/-- Whether a vertex tag corresponds to a sink (`t0`, `tBasis`, `tSwap`, `tAux`). -/
def isSinkTag (t : ℕ) : Bool :=
  decide (9 ≤ t.unpair.1)

lemma isSinkTag_matroidVTag {a : ℕ} {M : FiniteMatroid a} (v : MatroidV M) :
    isSinkTag (matroidVTag v) = v.isSink := by
  cases v <;> simp [isSinkTag, matroidVTag, MatroidV.isSink]

/-! ## 3. Computable Raw Construction of Vertex/Edge Tag Lists -/

/-- List of basis bitmasks from `(a, rt)`. -/
def rawBases (a : ℕ) (rt : List ℕ) : List ℕ :=
  let r := rt.getD (2 ^ a - 1) 0
  (List.range (2 ^ a)).filter (fun F => decide (rt.getD F 0 = r) && decide (popcountMask a F = r))

/-- List of basis-swap pairs `(F, i)` from `(a, rt)`. -/
def rawSwaps (a : ℕ) (rt : List ℕ) : List (ℕ × ℕ) :=
  (rawBases a rt).flatMap (fun F => ((List.range a).filter (fun i => testBitNat F i)).map (fun i => (F, i)))

/-- List of dependence pairs `(i, J)` from `(a, rt)`. -/
def rawDeps (a : ℕ) (rt : List ℕ) : List (ℕ × ℕ) :=
  (List.range a).flatMap (fun i =>
    ((List.range (2 ^ a)).filter (fun J =>
      decide (rt.getD J 0 = popcountMask a J) &&
      !(testBitNat J i) &&
      decide (rt.getD (J + 2 ^ i) 0 = popcountMask a J))).map (fun J => (i, J)))

/-- List of auxiliary tags (`0` for `C`, `Nat.pair i J + 1` for `D_{i,J}`). -/
def rawAuxTags (a : ℕ) (rt : List ℕ) : List ℕ :=
  0 :: (rawDeps a rt).map (fun p => Nat.pair p.1 p.2 + 1)

/-- Canonical `Nodup` list of all vertex tags for `(a, rt)`. -/
def rawVTags (a : ℕ) (rt : List ℕ) : List ℕ :=
  let r := rt.getD (2 ^ a - 1) 0
  let auxs := rawAuxTags a rt
  let bases := rawBases a rt
  let swaps := rawSwaps a rt
  let deps := rawDeps a rt
  [Nat.pair 0 0] ++
  ((List.range (r + 1)).map (fun j => Nat.pair 1 (Nat.pair 0 j))) ++
  ((List.range (r + 1)).map (fun j => Nat.pair 1 (Nat.pair 1 j))) ++
  (auxs.flatMap (fun s => (List.range r).map (fun j => Nat.pair 2 (Nat.pair s j)))) ++
  ((List.range a).map (fun i => Nat.pair 3 i)) ++
  ((List.range a).map (fun i => Nat.pair 4 i)) ++
  ((List.range a).map (fun i => Nat.pair 5 i)) ++
  ((List.range a).map (fun i => Nat.pair 6 i)) ++
  [Nat.pair 7 0] ++
  (deps.map (fun p => Nat.pair 8 (Nat.pair p.1 p.2))) ++
  [Nat.pair 9 0] ++
  (bases.map (fun F => Nat.pair 10 F)) ++
  (swaps.map (fun p => Nat.pair 11 (Nat.pair p.1 p.2))) ++
  (auxs.map (fun s => Nat.pair 12 s))

/-- Canonical `Nodup` list of all edge `(tailTag, headTag)` pairs for `(a, rt)`.
Crucially, `srcToTap false (0..r)` are edges `0..r` and `srcToTap true (0..r)` are edges `r+1..2r+1`. -/
def rawEPairs (a : ℕ) (rt : List ℕ) : List (ℕ × ℕ) :=
  let r := rt.getD (2 ^ a - 1) 0
  let auxs := rawAuxTags a rt
  let bases := rawBases a rt
  let swaps := rawSwaps a rt
  let deps := rawDeps a rt
  let srcT := Nat.pair 0 0
  let yT := Nat.pair 1 (Nat.pair 0 r)
  let qT := Nat.pair 1 (Nat.pair 1 r)
  -- First 2(r+1) edges: Z_A (0..r) and Z_B (r+1..2r+1)
  ((List.range (r + 1)).map (fun j => (srcT, Nat.pair 1 (Nat.pair 0 j)))) ++
  ((List.range (r + 1)).map (fun j => (srcT, Nat.pair 1 (Nat.pair 1 j)))) ++
  -- srcToAuxHop & auxHopToSink
  (auxs.flatMap (fun s => (List.range r).map (fun j => (srcT, Nat.pair 2 (Nat.pair s j))))) ++
  (auxs.flatMap (fun s => (List.range r).map (fun j => (Nat.pair 2 (Nat.pair s j), Nat.pair 12 s)))) ++
  -- tapToT0
  ((List.range (r + 1)).map (fun j => (Nat.pair 1 (Nat.pair 0 j), Nat.pair 9 0))) ++
  ((List.range (r + 1)).map (fun j => (Nat.pair 1 (Nat.pair 1 j), Nat.pair 9 0))) ++
  -- xToVRelay
  ((List.range r).flatMap (fun j => (List.range a).map (fun i => (Nat.pair 1 (Nat.pair 0 j), Nat.pair 3 i)))) ++
  -- vBottleneck, vToWRelay, yToWRelay, wBottleneck
  ((List.range a).map (fun i => (Nat.pair 3 i, Nat.pair 4 i))) ++
  ((List.range a).map (fun i => (Nat.pair 4 i, Nat.pair 5 i))) ++
  ((List.range a).map (fun i => (yT, Nat.pair 5 i))) ++
  ((List.range a).map (fun i => (Nat.pair 5 i, Nat.pair 6 i))) ++
  -- bToBasis, yToBasis, vToBasis
  ((List.range (r + 1)).flatMap (fun j => bases.map (fun F => (Nat.pair 1 (Nat.pair 1 j), Nat.pair 10 F)))) ++
  (bases.map (fun F => (yT, Nat.pair 10 F))) ++
  (bases.flatMap (fun F => ((List.range a).filter (fun i => testBitNat F i)).map (fun i => (Nat.pair 4 i, Nat.pair 10 F)))) ++
  -- bToSwap, yToSwap, vToSwap, wToSwap
  ((List.range (r + 1)).flatMap (fun j => swaps.map (fun p => (Nat.pair 1 (Nat.pair 1 j), Nat.pair 11 (Nat.pair p.1 p.2))))) ++
  (swaps.map (fun p => (yT, Nat.pair 11 (Nat.pair p.1 p.2)))) ++
  (swaps.flatMap (fun p =>
    ((List.range a).filter (fun j => testBitNat p.1 j && !(decide (j = p.2)))).map
      (fun j => (Nat.pair 4 j, Nat.pair 11 (Nat.pair p.1 p.2))))) ++
  (swaps.map (fun p => (Nat.pair 6 p.2, Nat.pair 11 (Nat.pair p.1 p.2)))) ++
  -- yToVC, qToVC, cBottleneck
  [(yT, Nat.pair 7 0), (qT, Nat.pair 7 0), (Nat.pair 7 0, Nat.pair 12 0)] ++
  -- wToVDep, vToVDep, qToVDep, dBottleneck
  (deps.map (fun p => (Nat.pair 6 p.1, Nat.pair 8 (Nat.pair p.1 p.2)))) ++
  (deps.flatMap (fun p =>
    ((List.range a).filter (fun j => testBitNat p.2 j)).map
      (fun j => (Nat.pair 4 j, Nat.pair 8 (Nat.pair p.1 p.2))))) ++
  (deps.map (fun p => (qT, Nat.pair 8 (Nat.pair p.1 p.2)))) ++
  (deps.map (fun p => (Nat.pair 8 (Nat.pair p.1 p.2), Nat.pair 12 (Nat.pair p.1 p.2 + 1))))

/-- Order-preserving computable deduplication keeping the first occurrence of each element. -/
def dedupExec {α : Type*} [DecidableEq α] (L : List α) : List α :=
  (L.foldl (fun acc x => if acc.any (fun y => decide (y = x)) then acc else x :: acc) []).reverse

lemma dedupExec_foldl_spec {α : Type*} [DecidableEq α] (L acc : List α) (hacc : acc.Nodup) :
    let res := L.foldl (fun a x => if a.any (fun y => decide (y = x)) then a else x :: a) acc
    res.Nodup ∧ (∀ z, z ∈ res ↔ z ∈ acc ∨ z ∈ L) := by
  induction L generalizing acc with
  | nil => exact ⟨hacc, fun z => by simp⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hx : acc.any (fun y => decide (y = x)) = true
    · rw [if_pos hx]
      have hxmem : x ∈ acc := by
        rcases List.any_eq_true.mp hx with ⟨y, hy, heq⟩
        exact (of_decide_eq_true heq) ▸ hy
      obtain ⟨hnd, hmem⟩ := ih acc hacc
      refine ⟨hnd, fun z => (hmem z).trans ?_⟩
      simp only [List.mem_cons]
      constructor
      · rintro (hz | hz); exact Or.inl hz; exact Or.inr (Or.inr hz)
      · rintro (hz | rfl | hz); exact Or.inl hz; exact Or.inl hxmem; exact Or.inr hz
    · rw [if_neg hx]
      have hxnot : x ∉ acc := by
        intro hmem; apply hx
        exact List.any_eq_true.mpr ⟨x, hmem, decide_eq_true rfl⟩
      obtain ⟨hnd, hmem⟩ := ih (x :: acc) (List.nodup_cons.mpr ⟨hxnot, hacc⟩)
      refine ⟨hnd, fun z => (hmem z).trans ?_⟩
      simp only [List.mem_cons]; tauto

lemma dedupExec_nodup {α : Type*} [DecidableEq α] (L : List α) : (dedupExec L).Nodup := by
  unfold dedupExec
  rw [List.nodup_reverse]
  exact (dedupExec_foldl_spec L [] List.nodup_nil).1

lemma mem_dedupExec {α : Type*} [DecidableEq α] {L : List α} {x : α} :
    x ∈ dedupExec L ↔ x ∈ L := by
  unfold dedupExec
  rw [List.mem_reverse]
  have h := (dedupExec_foldl_spec L [] List.nodup_nil).2 x
  simpa using h

lemma dedupExec_append_prefix {α : Type*} [DecidableEq α] (P Q : List α) (hP : P.Nodup) :
    ∃ R, dedupExec (P ++ Q) = P ++ R := by
  unfold dedupExec
  have hpref : ∀ (L acc : List α),
      ∃ R, (L.foldl (fun a x => if a.any (fun y => decide (y = x)) then a else x :: a) acc).reverse =
        acc.reverse ++ R := by
    intro L
    induction L with
    | nil => intro acc; exact ⟨[], by simp⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hx : acc.any (fun y => decide (y = x)) = true
      · rw [if_pos hx]; exact ih acc
      · rw [if_neg hx]
        obtain ⟨R, hR⟩ := ih (x :: acc)
        refine ⟨x :: R, ?_⟩
        rw [hR, List.reverse_cons, List.append_assoc]; rfl
  have hPfold : ∀ (P acc : List α), P.Nodup → (∀ x ∈ P, x ∉ acc) →
      P.foldl (fun a x => if a.any (fun y => decide (y = x)) then a else x :: a) acc = P.reverse ++ acc := by
    intro P
    induction P with
    | nil => intro acc _ _; simp
    | cons x xs ih =>
      intro acc hnd hdisj
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have hxnot : ¬ acc.any (fun y => decide (y = x)) = true := by
        intro h
        rcases List.any_eq_true.mp h with ⟨y, hy, heq⟩
        exact hdisj x (List.mem_cons_self ..) ((of_decide_eq_true heq) ▸ hy)
      rw [if_neg hxnot]
      rw [ih (x :: acc) hnd.2 (fun y hy => by
        rw [List.mem_cons]; rintro (rfl | hy')
        · exact hnd.1 hy
        · exact hdisj y (List.mem_cons_of_mem x hy) hy')]
      simp [List.reverse_cons, List.append_assoc]
  rw [List.foldl_append, hPfold P [] hP (fun _ _ => by simp)]
  obtain ⟨R, hR⟩ := hpref Q (P.reverse ++ [])
  refine ⟨R, ?_⟩
  simpa using hR

/-- Computable sinks bitmask from a vertex tag list `vTags`. -/
def sinksMaskRaw (vTags : List ℕ) : ℕ :=
  (List.range vTags.length).foldl
    (fun acc idx => if isSinkTag (vTags.getD idx 0) then acc + 2 ^ idx else acc) 0

/-- Computable raw DAG encoder from `(a, rt)` directly to `encodeDAG (matroidDAGExec M)`. -/
def matroidToDAGRawFromPair (a : ℕ) (rt : List ℕ) : ℕ :=
  let r := rt.getD (2 ^ a - 1) 0
  let vTags := dedupExec (rawVTags a rt)
  let ePairs := dedupExec (rawEPairs a rt)
  let numV := vTags.length
  let numE := ePairs.length
  let sinksMask := sinksMaskRaw vTags
  let tailList := ePairs.map (fun p => vTags.idxOf p.1)
  let headList := ePairs.map (fun p => vTags.idxOf p.2)
  let tapAMask := 2 ^ (r + 1) - 1
  let tapBMask := (2 ^ (r + 1) - 1) * 2 ^ (r + 1)
  Encodable.encode (numV, numE, (0 : ℕ), sinksMask, tailList, headList, [tapAMask, tapBMask])

/-- Computable raw DAG encoder `encodeMatroid ⟨a, M⟩ ↦ encodeDAG (matroidDAGExec M)`. -/
def matroidToDAGRawCode (n : ℕ) : ℕ :=
  Option.casesOn (Encodable.decode (α := ℕ × List ℕ) n) 0 (fun p => matroidToDAGRawFromPair p.1 p.2)

/-- Lift a bitmask `m'` on `nonLoops` back to the original ground set. -/
def liftMaskRaw (nonLoops : List ℕ) (m' : ℕ) : ℕ :=
  (List.range nonLoops.length).foldl
    (fun acc j => if testBitNat m' j then acc + 2 ^ (nonLoops.getD j 0) else acc) 0

/-- Computable loop-deletion on encoded matroids `(a, rt) ↦ (a', rt')`. -/
def deleteLoopsRaw (a : ℕ) (rt : List ℕ) : ℕ × List ℕ :=
  let nonLoops := (List.range a).filter (fun i => !(decide (rt.getD (2 ^ i) 0 = 0)))
  let a' := nonLoops.length
  let rt' := (List.range (2 ^ a')).map (fun m' => rt.getD (liftMaskRaw nonLoops m') 0)
  (a', rt')

/-- Computable loop-deletion encoder `encodeMatroid ⟨a, M⟩ ↦ encodeMatroid ⟨M.nonLoops.card, M.deleteLoops⟩`. -/
def deleteLoopsCode (n : ℕ) : ℕ :=
  Option.casesOn (Encodable.decode (α := ℕ × List ℕ) n) 0 (fun p => Encodable.encode (deleteLoopsRaw p.1 p.2))

/-- Full computable matroid-to-DAG encoder: deletes loops and builds `encodeDAG (matroidDAGExec M.deleteLoops)`. -/
def matroidToDAGCode (n : ℕ) : ℕ :=
  matroidToDAGRawCode (deleteLoopsCode n)

/-! ## 4. Computability of `matroidToDAGRawCode`, `deleteLoopsCode`, and `matroidToDAGCode` -/

lemma computable_dedupExec {α : Type*} [Primcodable α] [DecidableEq α] :
    Computable (dedupExec : List α → List α) := by
  unfold dedupExec
  have heq : Computable₂ (fun x y : α => decide (x = y)) :=
    (computable_nat_eq.comp (Computable.encode.comp Computable.fst)
      (Computable.encode.comp Computable.snd)).of_eq fun p => by
        congr 1; exact propext Encodable.encode_inj
  have hstep : Computable₂ (fun (_ : List α) (p : List α × α) =>
      if p.1.any (fun y => decide (y = p.2)) then p.1 else p.2 :: p.1) := by
    have hcond : Computable (fun p : List α × α =>
        cond (p.1.any (fun y => decide (y = p.2))) p.1 (p.2 :: p.1)) :=
      Computable.cond
        (comp_list_any Computable.fst (heq.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂)
        Computable.fst
        (Computable.list_cons.comp Computable.snd Computable.fst)
    exact (hcond.comp Computable.snd).to₂.of_eq fun _ => by simp
  exact Computable.list_reverse.comp
    (comp_list_foldl Computable.id (Computable.const ([] : List α)) hstep)

private lemma comp_bool_and : Computable₂ (fun a b : Bool => a && b) :=
  (Computable.cond Computable.fst Computable.snd (Computable.const false)).of_eq fun p => by
    cases p.1 <;> rfl

private lemma comp_bool_not : Computable (fun a : Bool => !a) :=
  (Computable.cond Computable.id (Computable.const false) (Computable.const true)).of_eq fun a => by
    cases a <;> rfl

private lemma comp_nat_pair : Computable₂ Nat.pair :=
  (Computable.encode (α := ℕ × ℕ)).of_eq fun p => rfl
private lemma comp_nat_add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
private lemma comp_nat_sub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
private lemma comp_nat_mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
private lemma comp_list_range : Computable List.range := Primrec.list_range.to_comp
private lemma comp_list_getD0 : Computable₂ (fun (l : List ℕ) (n : ℕ) => l.getD n 0) :=
  (Primrec.list_getD (0 : ℕ)).to_comp
private lemma comp_list_idxOf : Computable₂ (List.idxOf : ℕ → List ℕ → ℕ) :=
  (Primrec.list_idxOf (α := ℕ)).to_comp

lemma computable_rawBases : Computable₂ rawBases := by
  unfold rawBases
  have hr : Computable (fun p : ℕ × List ℕ => p.2.getD (2 ^ p.1 - 1) 0) :=
    comp_list_getD0.comp Computable.snd
      (comp_nat_sub.comp (computable_nat_pow2.comp Computable.fst) (Computable.const 1))
  refine comp_list_filter (comp_list_range.comp (computable_nat_pow2.comp Computable.fst)) ?_
  exact (comp_bool_and.comp
    (computable_nat_eq.comp
      (comp_list_getD0.comp (Computable.snd.comp Computable.fst) Computable.snd)
      (hr.comp Computable.fst))
    (computable_nat_eq.comp
      (computable_popcountMask.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (hr.comp Computable.fst))).to₂

lemma computable_rawSwaps : Computable₂ rawSwaps := by
  unfold rawSwaps
  refine comp_list_flatMap computable_rawBases ?_
  refine (comp_list_map
    (comp_list_filter (comp_list_range.comp (Computable.fst.comp Computable.fst))
      (computable_testBitNat.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂)
    (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂

lemma computable_rawDeps : Computable₂ rawDeps := by
  unfold rawDeps
  refine comp_list_flatMap (comp_list_range.comp Computable.fst) ?_
  refine (comp_list_map
    (comp_list_filter (comp_list_range.comp (computable_nat_pow2.comp (Computable.fst.comp Computable.fst)))
      (comp_bool_and.comp
        (comp_bool_and.comp
          (computable_nat_eq.comp
            (comp_list_getD0.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd)
            (computable_popcountMask.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd))
          (comp_bool_not.comp
            (computable_testBitNat.comp Computable.snd (Computable.snd.comp Computable.fst))))
        (computable_nat_eq.comp
          (comp_list_getD0.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
            (comp_nat_add.comp Computable.snd (computable_nat_pow2.comp (Computable.snd.comp Computable.fst))))
          (computable_popcountMask.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd))).to₂)
    (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂

lemma computable_rawAuxTags : Computable₂ rawAuxTags := by
  unfold rawAuxTags
  exact Computable.list_cons.comp (Computable.const 0)
    (comp_list_map computable_rawDeps
      (comp_nat_add.comp (comp_nat_pair.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)) (Computable.const 1)).to₂)

lemma computable_rawVTags : Computable₂ rawVTags := by
  unfold rawVTags
  have hr : Computable (fun p : ℕ × List ℕ => p.2.getD (2 ^ p.1 - 1) 0) :=
    comp_list_getD0.comp Computable.snd
      (comp_nat_sub.comp (computable_nat_pow2.comp Computable.fst) (Computable.const 1))
  have hr1 : Computable (fun p : ℕ × List ℕ => p.2.getD (2 ^ p.1 - 1) 0 + 1) :=
    comp_nat_add.comp hr (Computable.const 1)
  have hb0 : Computable (fun _ : ℕ × List ℕ => [Nat.pair 0 0]) := Computable.const _
  have hb1a : Computable (fun p : ℕ × List ℕ =>
      (List.range (p.2.getD (2 ^ p.1 - 1) 0 + 1)).map (fun j => Nat.pair 1 (Nat.pair 0 j))) :=
    comp_list_map (comp_list_range.comp hr1)
      (comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 0) Computable.snd)).to₂
  have hb1b : Computable (fun p : ℕ × List ℕ =>
      (List.range (p.2.getD (2 ^ p.1 - 1) 0 + 1)).map (fun j => Nat.pair 1 (Nat.pair 1 j))) :=
    comp_list_map (comp_list_range.comp hr1)
      (comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 1) Computable.snd)).to₂
  have hb2 : Computable (fun p : ℕ × List ℕ =>
      (rawAuxTags p.1 p.2).flatMap (fun s => (List.range (p.2.getD (2 ^ p.1 - 1) 0)).map
        (fun j => Nat.pair 2 (Nat.pair s j)))) :=
    comp_list_flatMap computable_rawAuxTags
      (comp_list_map (comp_list_range.comp (hr.comp Computable.fst))
        (comp_nat_pair.comp (Computable.const 2)
          (comp_nat_pair.comp (Computable.snd.comp Computable.fst) Computable.snd)).to₂).to₂
  have hb3 : Computable (fun p : ℕ × List ℕ => (List.range p.1).map (fun i => Nat.pair 3 i)) :=
    comp_list_map (comp_list_range.comp Computable.fst)
      (comp_nat_pair.comp (Computable.const 3) Computable.snd).to₂
  have hb4 : Computable (fun p : ℕ × List ℕ => (List.range p.1).map (fun i => Nat.pair 4 i)) :=
    comp_list_map (comp_list_range.comp Computable.fst)
      (comp_nat_pair.comp (Computable.const 4) Computable.snd).to₂
  have hb5 : Computable (fun p : ℕ × List ℕ => (List.range p.1).map (fun i => Nat.pair 5 i)) :=
    comp_list_map (comp_list_range.comp Computable.fst)
      (comp_nat_pair.comp (Computable.const 5) Computable.snd).to₂
  have hb6 : Computable (fun p : ℕ × List ℕ => (List.range p.1).map (fun i => Nat.pair 6 i)) :=
    comp_list_map (comp_list_range.comp Computable.fst)
      (comp_nat_pair.comp (Computable.const 6) Computable.snd).to₂
  have hb7 : Computable (fun _ : ℕ × List ℕ => [Nat.pair 7 0]) := Computable.const _
  have hb8 : Computable (fun p : ℕ × List ℕ =>
      (rawDeps p.1 p.2).map (fun d => Nat.pair 8 (Nat.pair d.1 d.2))) :=
    comp_list_map computable_rawDeps
      (comp_nat_pair.comp (Computable.const 8)
        (comp_nat_pair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))).to₂
  have hb9 : Computable (fun _ : ℕ × List ℕ => [Nat.pair 9 0]) := Computable.const _
  have hb10 : Computable (fun p : ℕ × List ℕ => (rawBases p.1 p.2).map (fun F => Nat.pair 10 F)) :=
    comp_list_map computable_rawBases (comp_nat_pair.comp (Computable.const 10) Computable.snd).to₂
  have hb11 : Computable (fun p : ℕ × List ℕ =>
      (rawSwaps p.1 p.2).map (fun s => Nat.pair 11 (Nat.pair s.1 s.2))) :=
    comp_list_map computable_rawSwaps
      (comp_nat_pair.comp (Computable.const 11)
        (comp_nat_pair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))).to₂
  have hb12 : Computable (fun p : ℕ × List ℕ => (rawAuxTags p.1 p.2).map (fun s => Nat.pair 12 s)) :=
    comp_list_map computable_rawAuxTags (comp_nat_pair.comp (Computable.const 12) Computable.snd).to₂
  exact (((((((((((((hb0.comp Computable.id |> fun h => Computable.list_append.comp h hb1a)
    |> fun h => Computable.list_append.comp h hb1b)
    |> fun h => Computable.list_append.comp h hb2)
    |> fun h => Computable.list_append.comp h hb3)
    |> fun h => Computable.list_append.comp h hb4)
    |> fun h => Computable.list_append.comp h hb5)
    |> fun h => Computable.list_append.comp h hb6)
    |> fun h => Computable.list_append.comp h hb7)
    |> fun h => Computable.list_append.comp h hb8)
    |> fun h => Computable.list_append.comp h hb9)
    |> fun h => Computable.list_append.comp h hb10)
    |> fun h => Computable.list_append.comp h hb11)
    |> fun h => Computable.list_append.comp h hb12)

lemma computable_rawEPairs : Computable₂ rawEPairs := by
  unfold rawEPairs
  have hr : Computable (fun p : ℕ × List ℕ => p.2.getD (2 ^ p.1 - 1) 0) :=
    comp_list_getD0.comp Computable.snd
      (comp_nat_sub.comp (computable_nat_pow2.comp Computable.fst) (Computable.const 1))
  have hr1 : Computable (fun p : ℕ × List ℕ => p.2.getD (2 ^ p.1 - 1) 0 + 1) :=
    comp_nat_add.comp hr (Computable.const 1)
  have hyT : Computable (fun p : ℕ × List ℕ => Nat.pair 1 (Nat.pair 0 (p.2.getD (2 ^ p.1 - 1) 0))) :=
    comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 0) hr)
  have hqT : Computable (fun p : ℕ × List ℕ => Nat.pair 1 (Nat.pair 1 (p.2.getD (2 ^ p.1 - 1) 0))) :=
    comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 1) hr)
  have e1 : Computable (fun p : ℕ × List ℕ =>
      (List.range (p.2.getD (2 ^ p.1 - 1) 0 + 1)).map (fun j => (Nat.pair 0 0, Nat.pair 1 (Nat.pair 0 j)))) :=
    comp_list_map (comp_list_range.comp hr1)
      (Computable.pair (Computable.const (Nat.pair 0 0))
        (comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 0) Computable.snd))).to₂
  have e2 : Computable (fun p : ℕ × List ℕ =>
      (List.range (p.2.getD (2 ^ p.1 - 1) 0 + 1)).map (fun j => (Nat.pair 0 0, Nat.pair 1 (Nat.pair 1 j)))) :=
    comp_list_map (comp_list_range.comp hr1)
      (Computable.pair (Computable.const (Nat.pair 0 0))
        (comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 1) Computable.snd))).to₂
  have e3 : Computable (fun p : ℕ × List ℕ =>
      (rawAuxTags p.1 p.2).flatMap (fun s => (List.range (p.2.getD (2 ^ p.1 - 1) 0)).map
        (fun j => (Nat.pair 0 0, Nat.pair 2 (Nat.pair s j))))) :=
    comp_list_flatMap computable_rawAuxTags
      (comp_list_map (comp_list_range.comp (hr.comp Computable.fst))
        (Computable.pair (Computable.const (Nat.pair 0 0))
          (comp_nat_pair.comp (Computable.const 2)
            (comp_nat_pair.comp (Computable.snd.comp Computable.fst) Computable.snd))).to₂).to₂
  have e4 : Computable (fun p : ℕ × List ℕ =>
      (rawAuxTags p.1 p.2).flatMap (fun s => (List.range (p.2.getD (2 ^ p.1 - 1) 0)).map
        (fun j => (Nat.pair 2 (Nat.pair s j), Nat.pair 12 s)))) :=
    comp_list_flatMap computable_rawAuxTags
      (comp_list_map (comp_list_range.comp (hr.comp Computable.fst))
        (Computable.pair
          (comp_nat_pair.comp (Computable.const 2)
            (comp_nat_pair.comp (Computable.snd.comp Computable.fst) Computable.snd))
          (comp_nat_pair.comp (Computable.const 12) (Computable.snd.comp Computable.fst))).to₂).to₂
  have e5 : Computable (fun p : ℕ × List ℕ =>
      (List.range (p.2.getD (2 ^ p.1 - 1) 0 + 1)).map (fun j => (Nat.pair 1 (Nat.pair 0 j), Nat.pair 9 0))) :=
    comp_list_map (comp_list_range.comp hr1)
      (Computable.pair
        (comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 0) Computable.snd))
        (Computable.const (Nat.pair 9 0))).to₂
  have e6 : Computable (fun p : ℕ × List ℕ =>
      (List.range (p.2.getD (2 ^ p.1 - 1) 0 + 1)).map (fun j => (Nat.pair 1 (Nat.pair 1 j), Nat.pair 9 0))) :=
    comp_list_map (comp_list_range.comp hr1)
      (Computable.pair
        (comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 1) Computable.snd))
        (Computable.const (Nat.pair 9 0))).to₂
  have e7 : Computable (fun p : ℕ × List ℕ =>
      (List.range (p.2.getD (2 ^ p.1 - 1) 0)).flatMap (fun j => (List.range p.1).map
        (fun i => (Nat.pair 1 (Nat.pair 0 j), Nat.pair 3 i)))) :=
    comp_list_flatMap (comp_list_range.comp hr)
      (comp_list_map (comp_list_range.comp (Computable.fst.comp Computable.fst))
        (Computable.pair
          (comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 0) (Computable.snd.comp Computable.fst)))
          (comp_nat_pair.comp (Computable.const 3) Computable.snd)).to₂).to₂
  have e8 : Computable (fun p : ℕ × List ℕ => (List.range p.1).map (fun i => (Nat.pair 3 i, Nat.pair 4 i))) :=
    comp_list_map (comp_list_range.comp Computable.fst)
      (Computable.pair (comp_nat_pair.comp (Computable.const 3) Computable.snd)
        (comp_nat_pair.comp (Computable.const 4) Computable.snd)).to₂
  have e9 : Computable (fun p : ℕ × List ℕ => (List.range p.1).map (fun i => (Nat.pair 4 i, Nat.pair 5 i))) :=
    comp_list_map (comp_list_range.comp Computable.fst)
      (Computable.pair (comp_nat_pair.comp (Computable.const 4) Computable.snd)
        (comp_nat_pair.comp (Computable.const 5) Computable.snd)).to₂
  have e10 : Computable (fun p : ℕ × List ℕ =>
      (List.range p.1).map (fun i => (Nat.pair 1 (Nat.pair 0 (p.2.getD (2 ^ p.1 - 1) 0)), Nat.pair 5 i))) :=
    comp_list_map (comp_list_range.comp Computable.fst)
      (Computable.pair (hyT.comp Computable.fst) (comp_nat_pair.comp (Computable.const 5) Computable.snd)).to₂
  have e11 : Computable (fun p : ℕ × List ℕ => (List.range p.1).map (fun i => (Nat.pair 5 i, Nat.pair 6 i))) :=
    comp_list_map (comp_list_range.comp Computable.fst)
      (Computable.pair (comp_nat_pair.comp (Computable.const 5) Computable.snd)
        (comp_nat_pair.comp (Computable.const 6) Computable.snd)).to₂
  have e12 : Computable (fun p : ℕ × List ℕ =>
      (List.range (p.2.getD (2 ^ p.1 - 1) 0 + 1)).flatMap (fun j => (rawBases p.1 p.2).map
        (fun F => (Nat.pair 1 (Nat.pair 1 j), Nat.pair 10 F)))) :=
    comp_list_flatMap (comp_list_range.comp hr1)
      (comp_list_map (computable_rawBases.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
        (Computable.pair
          (comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 1) (Computable.snd.comp Computable.fst)))
          (comp_nat_pair.comp (Computable.const 10) Computable.snd)).to₂).to₂
  have e13 : Computable (fun p : ℕ × List ℕ =>
      (rawBases p.1 p.2).map (fun F => (Nat.pair 1 (Nat.pair 0 (p.2.getD (2 ^ p.1 - 1) 0)), Nat.pair 10 F))) :=
    comp_list_map computable_rawBases
      (Computable.pair (hyT.comp Computable.fst) (comp_nat_pair.comp (Computable.const 10) Computable.snd)).to₂
  have e14 : Computable (fun p : ℕ × List ℕ =>
      (rawBases p.1 p.2).flatMap (fun F =>
        ((List.range p.1).filter (fun i => testBitNat F i)).map (fun i => (Nat.pair 4 i, Nat.pair 10 F)))) :=
    comp_list_flatMap computable_rawBases
      (comp_list_map
        (comp_list_filter (comp_list_range.comp (Computable.fst.comp Computable.fst))
          (computable_testBitNat.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂)
        (Computable.pair (comp_nat_pair.comp (Computable.const 4) Computable.snd)
          (comp_nat_pair.comp (Computable.const 10) (Computable.snd.comp Computable.fst))).to₂).to₂
  have e15 : Computable (fun p : ℕ × List ℕ =>
      (List.range (p.2.getD (2 ^ p.1 - 1) 0 + 1)).flatMap (fun j => (rawSwaps p.1 p.2).map
        (fun q => (Nat.pair 1 (Nat.pair 1 j), Nat.pair 11 (Nat.pair q.1 q.2))))) :=
    comp_list_flatMap (comp_list_range.comp hr1)
      (comp_list_map (computable_rawSwaps.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
        (Computable.pair
          (comp_nat_pair.comp (Computable.const 1) (comp_nat_pair.comp (Computable.const 1) (Computable.snd.comp Computable.fst)))
          (comp_nat_pair.comp (Computable.const 11)
            (comp_nat_pair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))).to₂).to₂
  have e16 : Computable (fun p : ℕ × List ℕ =>
      (rawSwaps p.1 p.2).map (fun q => (Nat.pair 1 (Nat.pair 0 (p.2.getD (2 ^ p.1 - 1) 0)), Nat.pair 11 (Nat.pair q.1 q.2)))) :=
    comp_list_map computable_rawSwaps
      (Computable.pair (hyT.comp Computable.fst)
        (comp_nat_pair.comp (Computable.const 11)
          (comp_nat_pair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))).to₂
  have e17 : Computable (fun p : ℕ × List ℕ =>
      (rawSwaps p.1 p.2).flatMap (fun q =>
        ((List.range p.1).filter (fun j => testBitNat q.1 j && !(decide (j = q.2)))).map
          (fun j => (Nat.pair 4 j, Nat.pair 11 (Nat.pair q.1 q.2))))) :=
    comp_list_flatMap computable_rawSwaps
      (comp_list_map
        (comp_list_filter (comp_list_range.comp (Computable.fst.comp Computable.fst))
          (comp_bool_and.comp
            (computable_testBitNat.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
            (comp_bool_not.comp
              (computable_nat_eq.comp Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst))))).to₂)
        (Computable.pair (comp_nat_pair.comp (Computable.const 4) Computable.snd)
          (comp_nat_pair.comp (Computable.const 11)
            (comp_nat_pair.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
              (Computable.snd.comp (Computable.snd.comp Computable.fst))))).to₂).to₂
  have e18 : Computable (fun p : ℕ × List ℕ =>
      (rawSwaps p.1 p.2).map (fun q => (Nat.pair 6 q.2, Nat.pair 11 (Nat.pair q.1 q.2)))) :=
    comp_list_map computable_rawSwaps
      (Computable.pair (comp_nat_pair.comp (Computable.const 6) (Computable.snd.comp Computable.snd))
        (comp_nat_pair.comp (Computable.const 11)
          (comp_nat_pair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))).to₂
  have e19 : Computable (fun p : ℕ × List ℕ =>
      [(Nat.pair 1 (Nat.pair 0 (p.2.getD (2 ^ p.1 - 1) 0)), Nat.pair 7 0),
       (Nat.pair 1 (Nat.pair 1 (p.2.getD (2 ^ p.1 - 1) 0)), Nat.pair 7 0),
       (Nat.pair 7 0, Nat.pair 12 0)]) :=
    Computable.list_cons.comp
      (Computable.pair hyT (Computable.const (Nat.pair 7 0)))
      (Computable.list_cons.comp
        (Computable.pair hqT (Computable.const (Nat.pair 7 0)))
        (Computable.const [(Nat.pair 7 0, Nat.pair 12 0)]))
  have e20 : Computable (fun p : ℕ × List ℕ =>
      (rawDeps p.1 p.2).map (fun d => (Nat.pair 6 d.1, Nat.pair 8 (Nat.pair d.1 d.2)))) :=
    comp_list_map computable_rawDeps
      (Computable.pair (comp_nat_pair.comp (Computable.const 6) (Computable.fst.comp Computable.snd))
        (comp_nat_pair.comp (Computable.const 8)
          (comp_nat_pair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))).to₂
  have e21 : Computable (fun p : ℕ × List ℕ =>
      (rawDeps p.1 p.2).flatMap (fun d =>
        ((List.range p.1).filter (fun j => testBitNat d.2 j)).map
          (fun j => (Nat.pair 4 j, Nat.pair 8 (Nat.pair d.1 d.2))))) :=
    comp_list_flatMap computable_rawDeps
      (comp_list_map
        (comp_list_filter (comp_list_range.comp (Computable.fst.comp Computable.fst))
          (computable_testBitNat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂)
        (Computable.pair (comp_nat_pair.comp (Computable.const 4) Computable.snd)
          (comp_nat_pair.comp (Computable.const 8)
            (comp_nat_pair.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
              (Computable.snd.comp (Computable.snd.comp Computable.fst))))).to₂).to₂
  have e22 : Computable (fun p : ℕ × List ℕ =>
      (rawDeps p.1 p.2).map (fun d => (Nat.pair 1 (Nat.pair 1 (p.2.getD (2 ^ p.1 - 1) 0)), Nat.pair 8 (Nat.pair d.1 d.2)))) :=
    comp_list_map computable_rawDeps
      (Computable.pair (hqT.comp Computable.fst)
        (comp_nat_pair.comp (Computable.const 8)
          (comp_nat_pair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))).to₂
  have e23 : Computable (fun p : ℕ × List ℕ =>
      (rawDeps p.1 p.2).map (fun d => (Nat.pair 8 (Nat.pair d.1 d.2), Nat.pair 12 (Nat.pair d.1 d.2 + 1)))) :=
    comp_list_map computable_rawDeps
      (Computable.pair
        (comp_nat_pair.comp (Computable.const 8)
          (comp_nat_pair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))
        (comp_nat_pair.comp (Computable.const 12)
          (comp_nat_add.comp (comp_nat_pair.comp (Computable.fst.comp Computable.snd)
            (Computable.snd.comp Computable.snd)) (Computable.const 1)))).to₂
  exact (((((((((((((((((((((Computable.list_append.comp e1 e2
    |> fun h => Computable.list_append.comp h e3)
    |> fun h => Computable.list_append.comp h e4)
    |> fun h => Computable.list_append.comp h e5)
    |> fun h => Computable.list_append.comp h e6)
    |> fun h => Computable.list_append.comp h e7)
    |> fun h => Computable.list_append.comp h e8)
    |> fun h => Computable.list_append.comp h e9)
    |> fun h => Computable.list_append.comp h e10)
    |> fun h => Computable.list_append.comp h e11)
    |> fun h => Computable.list_append.comp h e12)
    |> fun h => Computable.list_append.comp h e13)
    |> fun h => Computable.list_append.comp h e14)
    |> fun h => Computable.list_append.comp h e15)
    |> fun h => Computable.list_append.comp h e16)
    |> fun h => Computable.list_append.comp h e17)
    |> fun h => Computable.list_append.comp h e18)
    |> fun h => Computable.list_append.comp h e19)
    |> fun h => Computable.list_append.comp h e20)
    |> fun h => Computable.list_append.comp h e21)
    |> fun h => Computable.list_append.comp h e22)
    |> fun h => Computable.list_append.comp h e23)

lemma computable_isSinkTag : Computable isSinkTag := by
  unfold isSinkTag
  have hle : Computable₂ (fun a b : ℕ => decide (a ≤ b)) := by
    have h1 : Computable (fun p : ℕ × ℕ => Nat.casesOn (motive := fun _ => Bool) (p.1 - p.2) true (fun _ => false)) :=
      Computable.nat_casesOn (f := fun p : ℕ × ℕ => p.1 - p.2) (g := fun _ => true) (h := fun _ _ => false)
        Primrec.nat_sub.to_comp (Computable.const true) (Computable.const false).to₂
    exact h1.of_eq fun p => by
      by_cases h : p.1 ≤ p.2
      · have h0 : p.1 - p.2 = 0 := Nat.sub_eq_zero_of_le h
        simp [h, h0]
      · have hpos : 0 < p.1 - p.2 := Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp [h, hk]
  exact hle.comp (Computable.const 9) (Computable.fst.comp Primrec.unpair.to_comp)

lemma computable_sinksMaskRaw : Computable sinksMaskRaw := by
  unfold sinksMaskRaw
  have hstep : Computable₂ (fun (vTags : List ℕ) (q : ℕ × ℕ) =>
      if isSinkTag (vTags.getD q.2 0) then q.1 + 2 ^ q.2 else q.1) := by
    have hc : Computable (fun x : List ℕ × (ℕ × ℕ) =>
        cond (isSinkTag (x.1.getD x.2.2 0)) (x.2.1 + 2 ^ x.2.2) x.2.1) :=
      Computable.cond
        (computable_isSinkTag.comp (comp_list_getD0.comp Computable.fst (Computable.snd.comp Computable.snd)))
        (comp_nat_add.comp (Computable.fst.comp Computable.snd)
          (computable_nat_pow2.comp (Computable.snd.comp Computable.snd)))
        (Computable.fst.comp Computable.snd)
    exact hc.to₂.of_eq fun _ => by simp
  exact comp_list_foldl (comp_list_range.comp Computable.list_length) (Computable.const 0) hstep

lemma computable_matroidToDAGRawFromPair : Computable₂ matroidToDAGRawFromPair := by
  unfold matroidToDAGRawFromPair
  have hr : Computable (fun p : ℕ × List ℕ => p.2.getD (2 ^ p.1 - 1) 0) :=
    comp_list_getD0.comp Computable.snd
      (comp_nat_sub.comp (computable_nat_pow2.comp Computable.fst) (Computable.const 1))
  have hvTags : Computable (fun p : ℕ × List ℕ => dedupExec (rawVTags p.1 p.2)) :=
    computable_dedupExec.comp computable_rawVTags
  have hePairs : Computable (fun p : ℕ × List ℕ => dedupExec (rawEPairs p.1 p.2)) :=
    computable_dedupExec.comp computable_rawEPairs
  have hnumV : Computable (fun p : ℕ × List ℕ => (dedupExec (rawVTags p.1 p.2)).length) :=
    Computable.list_length.comp hvTags
  have hnumE : Computable (fun p : ℕ × List ℕ => (dedupExec (rawEPairs p.1 p.2)).length) :=
    Computable.list_length.comp hePairs
  have hsinksMask : Computable (fun p : ℕ × List ℕ => sinksMaskRaw (dedupExec (rawVTags p.1 p.2))) :=
    computable_sinksMaskRaw.comp hvTags
  have htailList : Computable (fun p : ℕ × List ℕ =>
      (dedupExec (rawEPairs p.1 p.2)).map (fun e => (dedupExec (rawVTags p.1 p.2)).idxOf e.1)) :=
    comp_list_map hePairs
      (comp_list_idxOf.comp (Computable.fst.comp Computable.snd) (hvTags.comp Computable.fst)).to₂
  have hheadList : Computable (fun p : ℕ × List ℕ =>
      (dedupExec (rawEPairs p.1 p.2)).map (fun e => (dedupExec (rawVTags p.1 p.2)).idxOf e.2)) :=
    comp_list_map hePairs
      (comp_list_idxOf.comp (Computable.snd.comp Computable.snd) (hvTags.comp Computable.fst)).to₂
  have hpowR1 : Computable (fun p : ℕ × List ℕ => 2 ^ (p.2.getD (2 ^ p.1 - 1) 0 + 1)) :=
    computable_nat_pow2.comp (comp_nat_add.comp hr (Computable.const 1))
  have htapA : Computable (fun p : ℕ × List ℕ => 2 ^ (p.2.getD (2 ^ p.1 - 1) 0 + 1) - 1) :=
    comp_nat_sub.comp hpowR1 (Computable.const 1)
  have htapB : Computable (fun p : ℕ × List ℕ =>
      (2 ^ (p.2.getD (2 ^ p.1 - 1) 0 + 1) - 1) * 2 ^ (p.2.getD (2 ^ p.1 - 1) 0 + 1)) :=
    comp_nat_mul.comp htapA hpowR1
  have hwt : Computable (fun p : ℕ × List ℕ =>
      [2 ^ (p.2.getD (2 ^ p.1 - 1) 0 + 1) - 1,
       (2 ^ (p.2.getD (2 ^ p.1 - 1) 0 + 1) - 1) * 2 ^ (p.2.getD (2 ^ p.1 - 1) 0 + 1)]) :=
    Computable.list_cons.comp htapA (Computable.list_cons.comp htapB (Computable.const []))
  exact Computable.encode.comp
    (Computable.pair hnumV (Computable.pair hnumE (Computable.pair (Computable.const 0)
      (Computable.pair hsinksMask (Computable.pair htailList (Computable.pair hheadList hwt))))))

lemma computable_matroidToDAGRawCode : Computable matroidToDAGRawCode := by
  unfold matroidToDAGRawCode
  exact Computable.option_casesOn (Computable.decode (α := ℕ × List ℕ)) (Computable.const 0)
    (computable_matroidToDAGRawFromPair.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂

lemma computable_liftMaskRaw : Computable₂ liftMaskRaw := by
  unfold liftMaskRaw
  have hstep : Computable₂ (fun (pm : List ℕ × ℕ) (q : ℕ × ℕ) =>
      if testBitNat pm.2 q.2 then q.1 + 2 ^ (pm.1.getD q.2 0) else q.1) := by
    have hc : Computable (fun x : (List ℕ × ℕ) × (ℕ × ℕ) =>
        cond (testBitNat x.1.2 x.2.2) (x.2.1 + 2 ^ (x.1.1.getD x.2.2 0)) x.2.1) :=
      Computable.cond
        (computable_testBitNat.comp (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))
        (comp_nat_add.comp (Computable.fst.comp Computable.snd)
          (computable_nat_pow2.comp
            (comp_list_getD0.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd))))
        (Computable.fst.comp Computable.snd)
    exact hc.to₂.of_eq fun _ => by simp
  exact comp_list_foldl (comp_list_range.comp (Computable.list_length.comp Computable.fst))
    (Computable.const 0) hstep

lemma computable_deleteLoopsRaw : Computable₂ deleteLoopsRaw := by
  unfold deleteLoopsRaw
  have hNL : Computable (fun p : ℕ × List ℕ =>
      (List.range p.1).filter (fun i => !(decide (p.2.getD (2 ^ i) 0 = 0)))) :=
    comp_list_filter (comp_list_range.comp Computable.fst)
      (comp_bool_not.comp (computable_nat_eq.comp
        (comp_list_getD0.comp (Computable.snd.comp Computable.fst) (computable_nat_pow2.comp Computable.snd))
        (Computable.const 0))).to₂
  have ha' : Computable (fun p : ℕ × List ℕ =>
      ((List.range p.1).filter (fun i => !(decide (p.2.getD (2 ^ i) 0 = 0)))).length) :=
    Computable.list_length.comp hNL
  have hrt' : Computable (fun p : ℕ × List ℕ =>
      (List.range (2 ^ ((List.range p.1).filter (fun i => !(decide (p.2.getD (2 ^ i) 0 = 0)))).length)).map
        (fun m' => p.2.getD
          (liftMaskRaw ((List.range p.1).filter (fun i => !(decide (p.2.getD (2 ^ i) 0 = 0)))) m') 0)) :=
    comp_list_map (comp_list_range.comp (computable_nat_pow2.comp ha'))
      (comp_list_getD0.comp (Computable.snd.comp Computable.fst)
        (computable_liftMaskRaw.comp (hNL.comp Computable.fst) Computable.snd)).to₂
  exact Computable.pair ha' hrt'

lemma computable_deleteLoopsCode : Computable deleteLoopsCode := by
  unfold deleteLoopsCode
  exact Computable.option_casesOn (Computable.decode (α := ℕ × List ℕ)) (Computable.const 0)
    (Computable.encode.comp
      (computable_deleteLoopsRaw.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))).to₂

lemma computable_matroidToDAGCode : Computable matroidToDAGCode :=
  computable_matroidToDAGRawCode.comp computable_deleteLoopsCode

/-! ## 5. Executable `matroidDAGExec`, Isomorphism to `matroidDAG`, and `encodeDAG` Equality -/

/-- Build an equivalence `α ≃ Fin L.length` from an injective tag `tag : α → β` and a `Nodup` list
`L : List β` whose elements are precisely the image of `tag`. -/
noncomputable def equivFinOfTagList {α β : Type*} [DecidableEq β]
    (tag : α → β) (htag : Function.Injective tag)
    (L : List β) (hnd : L.Nodup)
    (hmem : ∀ y, y ∈ L ↔ ∃ x : α, tag x = y) : α ≃ Fin L.length where
  toFun x := ⟨L.idxOf (tag x), List.idxOf_lt_length_of_mem ((hmem _).mpr ⟨x, rfl⟩)⟩
  invFun i := ((hmem L[i.1]).mp (List.getElem_mem i.2)).choose
  left_inv x := by
    apply htag
    have hidx : L.idxOf (tag x) < L.length := List.idxOf_lt_length_of_mem ((hmem _).mpr ⟨x, rfl⟩)
    have hspec := ((hmem L[L.idxOf (tag x)]).mp (List.getElem_mem hidx)).choose_spec
    exact hspec.trans (List.getElem_idxOf hidx)
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hspec := ((hmem L[i.1]).mp (List.getElem_mem i.2)).choose_spec
    rw [hspec]
    exact List.Nodup.idxOf_getElem hnd i.1 i.2

lemma matroidRankList_totalRank {a : ℕ} (M : FiniteMatroid a) :
    (matroidRankList M).getD (2 ^ a - 1) 0 = M.totalRank := by
  have hlt : 2 ^ a - 1 < 2 ^ a := Nat.sub_lt (by positivity) Nat.one_pos
  rw [matroidRankList_getD M hlt]
  unfold FiniteMatroid.totalRank
  congr 1
  have hu : finsetToBitmask (Finset.univ : Finset (Fin a)) = 2 ^ a - 1 := by
    clear M hlt
    unfold finsetToBitmask
    induction a with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [ih]
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
  rw [← hu, bitmaskToFinset_finsetToBitmask]

lemma mem_rawBases_iff {a : ℕ} (M : FiniteMatroid a) (F : ℕ) :
    F ∈ rawBases a (matroidRankList M) ↔ ∃ B : BasisSub M, finsetToBitmask B.1 = F := by
  unfold rawBases
  rw [matroidRankList_totalRank M, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hFlt, hrank, hcard⟩
    rw [matroidRankList_getD M hFlt] at hrank
    rw [popcountMask_eq_card] at hcard
    refine ⟨⟨bitmaskToFinset a F, ⟨hrank.trans hcard.symm, hcard⟩⟩, finsetToBitmask_bitmaskToFinset hFlt⟩
  · rintro ⟨B, rfl⟩
    have hlt := finsetToBitmask_lt B.1
    refine ⟨hlt, ?_, ?_⟩
    · rw [matroidRankList_getD M hlt, bitmaskToFinset_finsetToBitmask]
      exact B.2.1.trans B.2.2
    · rw [popcountMask_eq_card, bitmaskToFinset_finsetToBitmask]
      exact B.2.2

lemma mem_rawSwaps_iff {a : ℕ} (M : FiniteMatroid a) (p : ℕ × ℕ) :
    p ∈ rawSwaps a (matroidRankList M) ↔
      ∃ q : BasisSwapSub M, finsetToBitmask q.1.1 = p.1 ∧ q.1.2.1 = p.2 := by
  unfold rawSwaps
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, mem_rawBases_iff]
  constructor
  · rintro ⟨F, ⟨B, rfl⟩, i, ⟨hi, hbit⟩, hEq⟩
    rcases p with ⟨p1, p2⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    rw [testBitNat_eq, finsetToBitmask_testBit B.1 ⟨i, hi⟩, decide_eq_true_eq] at hbit
    exact ⟨⟨(B.1, ⟨i, hi⟩), B.2, hbit⟩, rfl, rfl⟩
  · rintro ⟨q, h1, h2⟩
    refine ⟨finsetToBitmask q.1.1, ⟨⟨q.1.1, q.2.1⟩, rfl⟩, q.1.2.1, ⟨q.1.2.2, ?_⟩, Prod.ext h1 h2⟩
    rw [testBitNat_eq, finsetToBitmask_testBit q.1.1 q.1.2, decide_eq_true_eq]
    exact q.2.2

lemma mem_rawDeps_iff {a : ℕ} (M : FiniteMatroid a) (p : ℕ × ℕ) :
    p ∈ rawDeps a (matroidRankList M) ↔
      ∃ q : DepSub M, q.1.1.1 = p.1 ∧ finsetToBitmask q.1.2 = p.2 := by
  unfold rawDeps
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, J, ⟨hJlt, ⟨h1, hnot⟩, h2⟩, hEq⟩
    rcases p with ⟨p1, p2⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    rw [matroidRankList_getD M hJlt, popcountMask_eq_card] at h1
    rw [testBitNat_eq] at hnot
    have hi_not : (⟨i, hi⟩ : Fin a) ∉ bitmaskToFinset a J := by
      simp [bitmaskToFinset, hnot]
    have hins_mask : finsetToBitmask (insert (⟨i, hi⟩ : Fin a) (bitmaskToFinset a J)) = J + 2 ^ i := by
      unfold finsetToBitmask
      rw [Finset.sum_insert hi_not, add_comm]
      exact congrArg (· + 2 ^ i) (finsetToBitmask_bitmaskToFinset hJlt)
    have hins_lt : J + 2 ^ i < 2 ^ a := by
      rw [← hins_mask]; exact finsetToBitmask_lt _
    rw [matroidRankList_getD M hins_lt, ← hins_mask, bitmaskToFinset_finsetToBitmask,
        popcountMask_eq_card] at h2
    refine ⟨⟨(⟨i, hi⟩, bitmaskToFinset a J), ?_⟩, rfl, finsetToBitmask_bitmaskToFinset hJlt⟩
    unfold FiniteMatroid.depPairs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hi_not, h2⟩
  · rintro ⟨q, h1, h2⟩
    have hq := (Finset.mem_filter.mp q.2).2
    have hJlt := finsetToBitmask_lt q.1.2
    have hnot : testBitNat (finsetToBitmask q.1.2) q.1.1.1 = false := by
      rw [testBitNat_eq, finsetToBitmask_testBit, decide_eq_false_iff_not]; exact hq.2.1
    have hins_mask : finsetToBitmask (insert q.1.1 q.1.2) = finsetToBitmask q.1.2 + 2 ^ q.1.1.1 := by
      unfold finsetToBitmask; rw [Finset.sum_insert hq.2.1, add_comm]
    have hins_lt : finsetToBitmask q.1.2 + 2 ^ q.1.1.1 < 2 ^ a := by
      rw [← hins_mask]; exact finsetToBitmask_lt _
    refine ⟨q.1.1.1, q.1.1.2, finsetToBitmask q.1.2, ⟨hJlt, ⟨?_, hnot⟩, ?_⟩, Prod.ext h1 h2⟩
    · rw [matroidRankList_getD M hJlt, bitmaskToFinset_finsetToBitmask, popcountMask_eq_card,
          bitmaskToFinset_finsetToBitmask]
      exact hq.1
    · rw [matroidRankList_getD M hins_lt, ← hins_mask, bitmaskToFinset_finsetToBitmask,
          popcountMask_eq_card, bitmaskToFinset_finsetToBitmask]
      exact hq.2.2

lemma mem_rawAuxTags_iff {a : ℕ} (M : FiniteMatroid a) (s : ℕ) :
    s ∈ rawAuxTags a (matroidRankList M) ↔ ∃ x : AuxIdx M, auxTag x = s := by
  unfold rawAuxTags
  simp only [List.mem_cons, List.mem_map, mem_rawDeps_iff]
  constructor
  · rintro (rfl | ⟨p, ⟨q, h1, h2⟩, rfl⟩)
    · exact ⟨none, rfl⟩
    · refine ⟨some q, ?_⟩
      simp [auxTag, depTag, h1, h2]
  · rintro ⟨x, rfl⟩
    cases x with
    | none => exact Or.inl rfl
    | some q =>
      right
      exact ⟨(q.1.1.1, finsetToBitmask q.1.2), ⟨q, rfl, rfl⟩, rfl⟩

lemma mem_rawVTags_iff {a : ℕ} (M : FiniteMatroid a) (t : ℕ) :
    t ∈ rawVTags a (matroidRankList M) ↔ ∃ v : MatroidV M, matroidVTag v = t := by
  unfold rawVTags
  rw [matroidRankList_totalRank M]
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap, List.mem_range,
    mem_rawAuxTags_iff, mem_rawBases_iff, mem_rawSwaps_iff, mem_rawDeps_iff]
  constructor
  · intro h
    rcases h with ((((((((((((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨s, ⟨x, rfl⟩, j, hj, rfl⟩) |
      ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl) |
      ⟨p, ⟨q, h1, h2⟩, rfl⟩) | rfl) | ⟨F, ⟨B, rfl⟩, rfl⟩) | ⟨p, ⟨q, h1, h2⟩, rfl⟩) | ⟨s, ⟨x, rfl⟩, rfl⟩
    · exact ⟨.src, rfl⟩
    · exact ⟨.tapHop false ⟨j, hj⟩, rfl⟩
    · exact ⟨.tapHop true ⟨j, hj⟩, rfl⟩
    · exact ⟨.auxHop x ⟨j, hj⟩, rfl⟩
    · exact ⟨.vRelay ⟨i, hi⟩, rfl⟩
    · exact ⟨.vFan ⟨i, hi⟩, rfl⟩
    · exact ⟨.wRelay ⟨i, hi⟩, rfl⟩
    · exact ⟨.wFan ⟨i, hi⟩, rfl⟩
    · exact ⟨.vC, rfl⟩
    · exact ⟨.vDep q, by simp [matroidVTag, depTag, h1, h2]⟩
    · exact ⟨.t0, rfl⟩
    · exact ⟨.tBasis B, rfl⟩
    · exact ⟨.tSwap q, by simp [matroidVTag, h1, h2]⟩
    · exact ⟨.tAux x, rfl⟩
  · rintro ⟨v, rfl⟩
    cases v with
    | src => left; left; left; left; left; left; left; left; left; left; left; left; left; rfl
    | tapHop b j =>
      cases b
      · left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨j.1, j.2, rfl⟩
      · left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨j.1, j.2, rfl⟩
    | auxHop s j =>
      left; left; left; left; left; left; left; left; left; left; right; exact ⟨auxTag s, ⟨s, rfl⟩, j.1, j.2, rfl⟩
    | vRelay i => left; left; left; left; left; left; left; left; left; right; exact ⟨i.1, i.2, rfl⟩
    | vFan i => left; left; left; left; left; left; left; left; right; exact ⟨i.1, i.2, rfl⟩
    | wRelay i => left; left; left; left; left; left; left; right; exact ⟨i.1, i.2, rfl⟩
    | wFan i => left; left; left; left; left; left; right; exact ⟨i.1, i.2, rfl⟩
    | vC => left; left; left; left; left; right; rfl
    | vDep q => left; left; left; left; right; exact ⟨(q.1.1.1, finsetToBitmask q.1.2), ⟨q, rfl, rfl⟩, rfl⟩
    | t0 => left; left; left; right; rfl
    | tBasis B => left; left; right; exact ⟨finsetToBitmask B.1, ⟨B, rfl⟩, rfl⟩
    | tSwap q => left; right; exact ⟨(finsetToBitmask q.1.1, q.1.2.1), ⟨q, rfl, rfl⟩, rfl⟩
    | tAux s => right; exact ⟨auxTag s, ⟨s, rfl⟩, rfl⟩

lemma mem_rawEPairs_iff {a : ℕ} (M : FiniteMatroid a) (p : ℕ × ℕ) :
    p ∈ rawEPairs a (matroidRankList M) ↔ ∃ e : MatroidE M, matroidETag e = p := by
  unfold rawEPairs
  rw [matroidRankList_totalRank M]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_rawAuxTags_iff, mem_rawBases_iff, mem_rawSwaps_iff, mem_rawDeps_iff]
  constructor
  · intro h
    rcases h with (((((((((((((((((((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨s, ⟨x, rfl⟩, j, hj, rfl⟩) |
      ⟨s, ⟨x, rfl⟩, j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, i, hi, rfl⟩) |
      ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, F, ⟨B, rfl⟩, rfl⟩) |
      ⟨F, ⟨B, rfl⟩, rfl⟩) | ⟨F, ⟨B, rfl⟩, i, ⟨hi, hbit⟩, rfl⟩) | ⟨j, hj, q', ⟨q, h1, h2⟩, rfl⟩) |
      ⟨q', ⟨q, h1, h2⟩, rfl⟩) | ⟨q', ⟨q, h1, h2⟩, j, ⟨hj, hbit, hne⟩, rfl⟩) | ⟨q', ⟨q, h1, h2⟩, rfl⟩) |
      (rfl | rfl | rfl)) | ⟨d, ⟨q, h1, h2⟩, rfl⟩) | ⟨d, ⟨q, h1, h2⟩, j, ⟨hj, hbit⟩, rfl⟩) |
      ⟨d, ⟨q, h1, h2⟩, rfl⟩) | ⟨d, ⟨q, h1, h2⟩, rfl⟩
    · exact ⟨.srcToTap false ⟨j, hj⟩, rfl⟩
    · exact ⟨.srcToTap true ⟨j, hj⟩, rfl⟩
    · exact ⟨.srcToAuxHop x ⟨j, hj⟩, rfl⟩
    · exact ⟨.auxHopToSink x ⟨j, hj⟩, rfl⟩
    · exact ⟨.tapToT0 false ⟨j, hj⟩, rfl⟩
    · exact ⟨.tapToT0 true ⟨j, hj⟩, rfl⟩
    · exact ⟨.xToVRelay ⟨j, hj⟩ ⟨i, hi⟩, rfl⟩
    · exact ⟨.vBottleneck ⟨i, hi⟩, rfl⟩
    · exact ⟨.vToWRelay ⟨i, hi⟩, rfl⟩
    · exact ⟨.yToWRelay ⟨i, hi⟩, rfl⟩
    · exact ⟨.wBottleneck ⟨i, hi⟩, rfl⟩
    · exact ⟨.bToBasis ⟨j, hj⟩ B, rfl⟩
    · exact ⟨.yToBasis B, rfl⟩
    · rw [testBitNat_eq, finsetToBitmask_testBit B.1 ⟨i, hi⟩, decide_eq_true_eq] at hbit
      exact ⟨.vToBasis B ⟨⟨i, hi⟩, hbit⟩, rfl⟩
    · exact ⟨.bToSwap ⟨j, hj⟩ q, by simp [matroidETag, MatroidE.tailV, MatroidE.headV, matroidVTag, h1, h2]⟩
    · exact ⟨.yToSwap q, by simp [matroidETag, MatroidE.tailV, MatroidE.headV, matroidVTag, h1, h2]⟩
    · rw [← h1, testBitNat_eq, finsetToBitmask_testBit q.1.1 ⟨j, hj⟩, decide_eq_true_eq] at hbit
      have hne' : (⟨j, hj⟩ : Fin a) ≠ q.1.2 := fun h => hne (by rw [← h2]; exact congrArg Fin.val h)
      exact ⟨.vToSwap q ⟨⟨j, hj⟩, Finset.mem_erase.mpr ⟨hne', hbit⟩⟩,
        by simp [matroidETag, MatroidE.tailV, MatroidE.headV, matroidVTag, h1, h2]⟩
    · exact ⟨.wToSwap q, by simp [matroidETag, MatroidE.tailV, MatroidE.headV, matroidVTag, h1, h2]⟩
    · exact ⟨.yToVC, rfl⟩
    · exact ⟨.qToVC, rfl⟩
    · exact ⟨.cBottleneck, rfl⟩
    · exact ⟨.wToVDep q, by simp [matroidETag, MatroidE.tailV, MatroidE.headV, matroidVTag, depTag, h1, h2]⟩
    · rw [← h2, testBitNat_eq, finsetToBitmask_testBit q.1.2 ⟨j, hj⟩, decide_eq_true_eq] at hbit
      exact ⟨.vToVDep q ⟨⟨j, hj⟩, hbit⟩,
        by simp [matroidETag, MatroidE.tailV, MatroidE.headV, matroidVTag, depTag, h1, h2]⟩
    · exact ⟨.qToVDep q, by simp [matroidETag, MatroidE.tailV, MatroidE.headV, matroidVTag, depTag, h1, h2]⟩
    · exact ⟨.dBottleneck q, by simp [matroidETag, MatroidE.tailV, MatroidE.headV, matroidVTag, auxTag, depTag, h1, h2]⟩
  · rintro ⟨e, rfl⟩
    cases e with
    | srcToTap b j =>
      cases b
      · left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; exact ⟨j.1, j.2, rfl⟩
      · left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨j.1, j.2, rfl⟩
    | srcToAuxHop s j =>
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨auxTag s, ⟨s, rfl⟩, j.1, j.2, rfl⟩
    | auxHopToSink s j =>
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨auxTag s, ⟨s, rfl⟩, j.1, j.2, rfl⟩
    | tapToT0 b j =>
      cases b
      · left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨j.1, j.2, rfl⟩
      · left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨j.1, j.2, rfl⟩
    | xToVRelay j i =>
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨j.1, j.2, i.1, i.2, rfl⟩
    | vBottleneck i =>
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨i.1, i.2, rfl⟩
    | vToWRelay i =>
      left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨i.1, i.2, rfl⟩
    | yToWRelay i =>
      left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨i.1, i.2, rfl⟩
    | wBottleneck i =>
      left; left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨i.1, i.2, rfl⟩
    | bToBasis j B =>
      left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨j.1, j.2, finsetToBitmask B.1, ⟨B, rfl⟩, rfl⟩
    | yToBasis B =>
      left; left; left; left; left; left; left; left; left; left; right; exact ⟨finsetToBitmask B.1, ⟨B, rfl⟩, rfl⟩
    | vToBasis B i =>
      left; left; left; left; left; left; left; left; left; right
      refine ⟨finsetToBitmask B.1, ⟨B, rfl⟩, i.1.1, ⟨i.1.2, ?_⟩, rfl⟩
      rw [testBitNat_eq, finsetToBitmask_testBit B.1 i.1, decide_eq_true_eq]; exact i.2
    | bToSwap j q =>
      left; left; left; left; left; left; left; left; right
      exact ⟨j.1, j.2, (finsetToBitmask q.1.1, q.1.2.1), ⟨q, rfl, rfl⟩, rfl⟩
    | yToSwap q =>
      left; left; left; left; left; left; left; right
      exact ⟨(finsetToBitmask q.1.1, q.1.2.1), ⟨q, rfl, rfl⟩, rfl⟩
    | vToSwap q j =>
      left; left; left; left; left; left; right
      refine ⟨(finsetToBitmask q.1.1, q.1.2.1), ⟨q, rfl, rfl⟩, j.1.1, ⟨j.1.2, ?_, ?_⟩, rfl⟩
      · rw [testBitNat_eq, finsetToBitmask_testBit q.1.1 j.1, decide_eq_true_eq]
        exact (Finset.mem_erase.mp j.2).2
      · intro h; exact (Finset.mem_erase.mp j.2).1 (Fin.ext h)
    | wToSwap q =>
      left; left; left; left; left; right
      exact ⟨(finsetToBitmask q.1.1, q.1.2.1), ⟨q, rfl, rfl⟩, rfl⟩
    | yToVC => left; left; left; left; right; left; rfl
    | qToVC => left; left; left; left; right; right; left; rfl
    | cBottleneck => left; left; left; left; right; right; right; rfl
    | wToVDep q =>
      left; left; left; right; exact ⟨(q.1.1.1, finsetToBitmask q.1.2), ⟨q, rfl, rfl⟩, rfl⟩
    | vToVDep q j =>
      left; left; right
      refine ⟨(q.1.1.1, finsetToBitmask q.1.2), ⟨q, rfl, rfl⟩, j.1.1, ⟨j.1.2, ?_⟩, rfl⟩
      rw [testBitNat_eq, finsetToBitmask_testBit q.1.2 j.1, decide_eq_true_eq]; exact j.2
    | qToVDep q =>
      left; right; exact ⟨(q.1.1.1, finsetToBitmask q.1.2), ⟨q, rfl, rfl⟩, rfl⟩
    | dBottleneck q =>
      right; exact ⟨(q.1.1.1, finsetToBitmask q.1.2), ⟨q, rfl, rfl⟩, rfl⟩

/-- Canonical deduplicated vertex tag list for `M`. -/
def matroidVTagsExec {a : ℕ} (M : FiniteMatroid a) : List ℕ :=
  dedupExec (rawVTags a (matroidRankList M))

/-- Canonical deduplicated edge tag list for `M`. -/
def matroidEPairsExec {a : ℕ} (M : FiniteMatroid a) : List (ℕ × ℕ) :=
  dedupExec (rawEPairs a (matroidRankList M))

lemma matroidVTagsExec_eq {a : ℕ} (M : FiniteMatroid a) :
    matroidVTagsExec M = dedupExec (rawVTags a (matroidRankList M)) := rfl

lemma matroidEPairsExec_eq {a : ℕ} (M : FiniteMatroid a) :
    matroidEPairsExec M = dedupExec (rawEPairs a (matroidRankList M)) := rfl

attribute [irreducible] matroidVTagsExec matroidEPairsExec

/-- Canonical vertex equivalence `MatroidV M ≃ Fin (matroidVTagsExec M).length`. -/
noncomputable def equivMatroidVExec {a : ℕ} (M : FiniteMatroid a) :
    MatroidV M ≃ Fin (matroidVTagsExec M).length :=
  equivFinOfTagList matroidVTag matroidVTag_injective
    (matroidVTagsExec M) (by rw [matroidVTagsExec_eq]; exact dedupExec_nodup _)
    (fun t => by rw [matroidVTagsExec_eq]; exact mem_dedupExec.trans (mem_rawVTags_iff M t))

/-- Canonical edge equivalence `MatroidE M ≃ Fin (matroidEPairsExec M).length`. -/
noncomputable def equivMatroidEExec {a : ℕ} (M : FiniteMatroid a) :
    MatroidE M ≃ Fin (matroidEPairsExec M).length :=
  equivFinOfTagList matroidETag matroidETag_injective
    (matroidEPairsExec M) (by rw [matroidEPairsExec_eq]; exact dedupExec_nodup _)
    (fun p => by rw [matroidEPairsExec_eq]; exact mem_dedupExec.trans (mem_rawEPairs_iff M p))

/-- Source tap `Z_A` (`isB = false`) or `Z_B` (`isB = true`) in `matroidDAGExec M`. -/
noncomputable def matroidTapExec {a : ℕ} (M : FiniteMatroid a) (isB : Bool) :
    Finset (Fin (matroidEPairsExec M).length) :=
  Finset.univ.image (fun j : Fin (M.totalRank + 1) => equivMatroidEExec M (.srcToTap isB j))

/-- Canonical bitmask-indexed wiretap DAG `matroidDAGExec M` isomorphic to `matroidDAG M`. -/
noncomputable def matroidDAGExec {a : ℕ} (M : FiniteMatroid a) : WiretapDAG where
  numV := (matroidVTagsExec M).length
  numE := (matroidEPairsExec M).length
  tail := fun e => equivMatroidVExec M ((equivMatroidEExec M).symm e).tailV
  head := fun e => equivMatroidVExec M ((equivMatroidEExec M).symm e).headV
  source := equivMatroidVExec M .src
  sinks := Finset.univ.filter (fun v => ((equivMatroidVExec M).symm v).isSink)
  wiretaps := {matroidTapExec M false, matroidTapExec M true}
  topoOrd := fun v => ((equivMatroidVExec M).symm v).level
  acyclic := fun e => by simp only [Equiv.symm_apply_apply]; exact MatroidE.acyclic _
  sinks_nonempty := ⟨equivMatroidVExec M .t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MatroidV.isSink]⟩⟩
  source_not_sink := by rw [Finset.mem_filter]; rintro ⟨_, h⟩; simp [MatroidV.isSink] at h
  wiretaps_nonempty := ⟨matroidTapExec M false, by simp⟩

private lemma matroidTapExec_map_eq {a : ℕ} (M : FiniteMatroid a) (b : Bool) :
    (matroidTapExec M b).map ((equivMatroidEExec M).symm.trans (equivMatroidE M)).toEmbedding =
      matroidTap M b := by
  ext e
  rw [Finset.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩
    rw [matroidTapExec, Finset.mem_image] at he'
    rcases he' with ⟨j, _, rfl⟩
    rw [matroidTap, Finset.mem_image]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    simp only [Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.symm_apply_apply]
  · intro he
    rw [matroidTap, Finset.mem_image] at he
    rcases he with ⟨j, _, rfl⟩
    refine ⟨equivMatroidEExec M (.srcToTap b j), ?_, ?_⟩
    · rw [matroidTapExec, Finset.mem_image]; exact ⟨j, Finset.mem_univ j, rfl⟩
    · simp only [Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.symm_apply_apply]

private lemma matroidDAGExec_sinks_map {a : ℕ} (M : FiniteMatroid a) :
    (Finset.univ.filter (fun u : Fin (matroidVTagsExec M).length => ((equivMatroidVExec M).symm u).isSink = true)).map
        ((equivMatroidVExec M).symm.trans (equivMatroidV M)).toEmbedding =
      Finset.univ.filter (fun u : Fin (Fintype.card (MatroidV M)) => ((equivMatroidV M).symm u).isSink = true) := by
  ext v
  rw [Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hw
    refine ⟨Finset.mem_univ _, ?_⟩
    have htrans : (equivMatroidV M).symm (((equivMatroidVExec M).symm.trans (equivMatroidV M)) w) =
        (equivMatroidVExec M).symm w := by
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    change ((equivMatroidV M).symm (((equivMatroidVExec M).symm.trans (equivMatroidV M)) w)).isSink = true
    rw [htrans]; exact hw.2
  · rintro ⟨_, hv⟩
    refine ⟨equivMatroidVExec M ((equivMatroidV M).symm v), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; exact hv⟩
    · change ((equivMatroidVExec M).symm.trans (equivMatroidV M)) (equivMatroidVExec M ((equivMatroidV M).symm v)) = v
      rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private lemma matroidDAGExec_wiretaps_map {a : ℕ} (M : FiniteMatroid a) :
    ({matroidTapExec M false, matroidTapExec M true} : Finset (Finset (Fin (matroidEPairsExec M).length))).image
        (fun Z => Z.map ((equivMatroidEExec M).symm.trans (equivMatroidE M)).toEmbedding) =
      {matroidTap M false, matroidTap M true} := by
  rw [Finset.image_insert, Finset.image_singleton, matroidTapExec_map_eq, matroidTapExec_map_eq]

private lemma matroidDAGExec_tail_map {a : ℕ} (M : FiniteMatroid a)
    (e : Fin (matroidEPairsExec M).length) :
    ((equivMatroidVExec M).symm.trans (equivMatroidV M))
      (equivMatroidVExec M ((equivMatroidEExec M).symm e).tailV) =
    equivMatroidV M ((equivMatroidE M).symm
      (((equivMatroidEExec M).symm.trans (equivMatroidE M)) e)).tailV := by
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.symm_apply_apply]

private lemma matroidDAGExec_head_map {a : ℕ} (M : FiniteMatroid a)
    (e : Fin (matroidEPairsExec M).length) :
    ((equivMatroidVExec M).symm.trans (equivMatroidV M))
      (equivMatroidVExec M ((equivMatroidEExec M).symm e).headV) =
    equivMatroidV M ((equivMatroidE M).symm
      (((equivMatroidEExec M).symm.trans (equivMatroidE M)) e)).headV := by
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Canonical isomorphism `matroidDAGExec M ≅ matroidDAG M`. -/
noncomputable def matroidDAGExec_iso {a : ℕ} (M : FiniteMatroid a) :
    WiretapDAG.Iso (matroidDAGExec M) (matroidDAG M) where
  vEquiv := (equivMatroidVExec M).symm.trans (equivMatroidV M)
  eEquiv := (equivMatroidEExec M).symm.trans (equivMatroidE M)
  map_source := by
    exact (Equiv.trans_apply (equivMatroidVExec M).symm (equivMatroidV M) _).trans
      (congrArg (equivMatroidV M) (Equiv.symm_apply_apply (equivMatroidVExec M) .src))
  map_sinks := matroidDAGExec_sinks_map M
  map_tail := matroidDAGExec_tail_map M
  map_head := matroidDAGExec_head_map M
  map_wiretaps := matroidDAGExec_wiretaps_map M

set_option maxHeartbeats 600000 in
/-- Exact encoding agreement: `encodeDAG (matroidDAGExec M) = matroidToDAGRawCode (encodeMatroid ⟨a, M⟩)`. -/
theorem encodeDAG_matroidDAGExec {a : ℕ} (M : FiniteMatroid a) :
    encodeDAG (matroidDAGExec M) = matroidToDAGRawCode (encodeMatroid ⟨a, M⟩) := by
  have hRHS : matroidToDAGRawCode (encodeMatroid ⟨a, M⟩) =
      Encodable.encode (
        (matroidVTagsExec M).length,
        (matroidEPairsExec M).length,
        (0 : ℕ),
        sinksMaskRaw (matroidVTagsExec M),
        (matroidEPairsExec M).map (fun p => (matroidVTagsExec M).idxOf p.1),
        (matroidEPairsExec M).map (fun p => (matroidVTagsExec M).idxOf p.2),
        [2 ^ (M.totalRank + 1) - 1, (2 ^ (M.totalRank + 1) - 1) * 2 ^ (M.totalRank + 1)]) := by
    unfold matroidToDAGRawCode encodeMatroid
    rw [Encodable.encodek]
    dsimp only [matroidToDAGRawFromPair]
    rw [matroidRankList_totalRank M, ← matroidVTagsExec_eq M, ← matroidEPairsExec_eq M]
  rw [hRHS]
  unfold encodeDAG
  set vTags := matroidVTagsExec M
  set ePairs := matroidEPairsExec M
  have hsrc : (equivMatroidVExec M .src).1 = 0 := by
    have hpref : ∃ R, vTags = [Nat.pair 0 0] ++ R := by
      rw [show vTags = dedupExec (rawVTags a (matroidRankList M)) from matroidVTagsExec_eq M]
      have hraw : ∃ Q, rawVTags a (matroidRankList M) = [Nat.pair 0 0] ++ Q := by
        simp only [rawVTags, List.append_assoc]; exact ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ := hraw
      rw [hQ]
      exact dedupExec_append_prefix [Nat.pair 0 0] Q (List.nodup_singleton _)
    obtain ⟨R, hR⟩ := hpref
    change (vTags.idxOf (matroidVTag (M := M) .src)) = 0
    rw [hR]; simp [matroidVTag]
  have hsinks : finsetToBitmask (Finset.univ.filter (fun v : Fin vTags.length =>
      ((equivMatroidVExec M).symm v).isSink)) = sinksMaskRaw vTags := by
    unfold finsetToBitmask sinksMaskRaw
    have hfold : ∀ (k : ℕ) (hk : k ≤ vTags.length),
        (List.range k).foldl (fun acc idx => if isSinkTag (vTags.getD idx 0) then acc + 2 ^ idx else acc) 0 =
        ∑ v ∈ (Finset.univ.filter (fun v : Fin vTags.length =>
            v.1 < k ∧ ((equivMatroidVExec M).symm v).isSink)), 2 ^ v.1 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_concat, ih (Nat.le_of_succ_le hk)]
        have hlt : k < vTags.length := hk
        have hget : vTags.getD k 0 = vTags[k] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        have hv_tag : matroidVTag ((equivMatroidVExec M).symm ⟨k, hlt⟩) = vTags[k] := by
          have hmemV : vTags[k] ∈ matroidVTagsExec M := List.getElem_mem hlt
          exact ((by rw [matroidVTagsExec_eq]; exact mem_dedupExec.trans (mem_rawVTags_iff M vTags[k]) :
            vTags[k] ∈ matroidVTagsExec M ↔ ∃ v : MatroidV M, matroidVTag v = vTags[k]).mp hmemV).choose_spec
        have hsink_eq : isSinkTag (vTags.getD k 0) = ((equivMatroidVExec M).symm ⟨k, hlt⟩).isSink := by
          rw [hget, ← hv_tag, isSinkTag_matroidVTag]
        rw [hsink_eq]
        have hsplit : Finset.univ.filter (fun v : Fin vTags.length =>
              v.1 < k + 1 ∧ ((equivMatroidVExec M).symm v).isSink) =
            (if ((equivMatroidVExec M).symm ⟨k, hlt⟩).isSink = true then {⟨k, hlt⟩} else ∅) ∪
            Finset.univ.filter (fun v : Fin vTags.length =>
              v.1 < k ∧ ((equivMatroidVExec M).symm v).isSink) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hsk
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hvlt, hvsk⟩
              by_cases hvk : v.1 = k
              · left; exact Fin.ext hvk
              · right; exact ⟨by omega, hvsk⟩
            · rintro (rfl | ⟨hvlt, hvsk⟩)
              · exact ⟨Nat.lt_succ_self k, hsk⟩
              · exact ⟨Nat.lt_succ_of_lt hvlt, hvsk⟩
          · simp only [Finset.notMem_empty, false_or]
            constructor
            · rintro ⟨hvlt, hvsk⟩
              refine ⟨?_, hvsk⟩
              by_contra hge
              have hvk : v = ⟨k, hlt⟩ := Fin.ext (show v.1 = k by omega)
              rw [hvk] at hvsk; exact hsk hvsk
            · rintro ⟨hvlt, hvsk⟩; exact ⟨Nat.lt_succ_of_lt hvlt, hvsk⟩
        rw [hsplit]
        split_ifs with hsk
        · rw [Finset.sum_union]
          · simp [add_comm]
          · rw [Finset.disjoint_singleton_left, Finset.mem_filter]; intro h; exact Nat.lt_irrefl k h.2.1
        · simp
    rw [hfold vTags.length le_rfl]
    congr 1; ext v; simp
  have htail : (List.finRange ePairs.length).map (fun e => (equivMatroidVExec M ((equivMatroidEExec M).symm e).tailV).1) =
      ePairs.map (fun p => vTags.idxOf p.1) := by
    apply List.ext_getElem
    · simp [ePairs]
    · intro i hi1 hi2
      have hiE : i < ePairs.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_finRange]
      have hspec : matroidETag ((equivMatroidEExec M).symm ⟨i, hiE⟩) = ePairs[i]'hiE := by
        have hmemE : ePairs[i]'hiE ∈ matroidEPairsExec M := List.getElem_mem hiE
        exact ((by rw [matroidEPairsExec_eq]; exact mem_dedupExec.trans (mem_rawEPairs_iff M (ePairs[i]'hiE)) :
          ePairs[i]'hiE ∈ matroidEPairsExec M ↔ ∃ e : MatroidE M, matroidETag e = ePairs[i]'hiE).mp hmemE).choose_spec
      have ht : matroidVTag ((equivMatroidEExec M).symm ⟨i, hiE⟩).tailV = (ePairs[i]'hiE).1 :=
        congrArg Prod.fst hspec
      change vTags.idxOf (matroidVTag ((equivMatroidEExec M).symm ⟨i, hiE⟩).tailV) = vTags.idxOf (ePairs[i]'hiE).1
      rw [ht]
  have hhead : (List.finRange ePairs.length).map (fun e => (equivMatroidVExec M ((equivMatroidEExec M).symm e).headV).1) =
      ePairs.map (fun p => vTags.idxOf p.2) := by
    apply List.ext_getElem
    · simp [ePairs]
    · intro i hi1 hi2
      have hiE : i < ePairs.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_finRange]
      have hspec : matroidETag ((equivMatroidEExec M).symm ⟨i, hiE⟩) = ePairs[i]'hiE := by
        have hmemE : ePairs[i]'hiE ∈ matroidEPairsExec M := List.getElem_mem hiE
        exact ((by rw [matroidEPairsExec_eq]; exact mem_dedupExec.trans (mem_rawEPairs_iff M (ePairs[i]'hiE)) :
          ePairs[i]'hiE ∈ matroidEPairsExec M ↔ ∃ e : MatroidE M, matroidETag e = ePairs[i]'hiE).mp hmemE).choose_spec
      have hh : matroidVTag ((equivMatroidEExec M).symm ⟨i, hiE⟩).headV = (ePairs[i]'hiE).2 :=
        congrArg Prod.snd hspec
      change vTags.idxOf (matroidVTag ((equivMatroidEExec M).symm ⟨i, hiE⟩).headV) = vTags.idxOf (ePairs[i]'hiE).2
      rw [hh]
  have hwt : (List.range (2 ^ ePairs.length)).filter
      (fun mask => decide (bitmaskToFinset ePairs.length mask ∈ ({matroidTapExec M false, matroidTapExec M true} : Finset _))) =
      [2 ^ (M.totalRank + 1) - 1, (2 ^ (M.totalRank + 1) - 1) * 2 ^ (M.totalRank + 1)] := by
    set r := M.totalRank
    let P := ((List.range (r + 1)).map (fun j => (Nat.pair 0 0, Nat.pair 1 (Nat.pair 0 j)))) ++
             ((List.range (r + 1)).map (fun j => (Nat.pair 0 0, Nat.pair 1 (Nat.pair 1 j))))
    have hP_nd : P.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.Nodup.map (fun x y h => ?_) List.nodup_range,
              List.Nodup.map (fun x y h => ?_) List.nodup_range, ?_⟩
      · have h2 := congrArg (fun p : ℕ × ℕ => p.2.unpair.2.unpair.2) h
        simpa [Nat.unpair_pair] using h2
      · have h2 := congrArg (fun p : ℕ × ℕ => p.2.unpair.2.unpair.2) h
        simpa [Nat.unpair_pair] using h2
      · intro x hx y hy hEq
        subst hEq
        rcases List.mem_map.mp hx with ⟨j₁, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨j₂, _, hEq2⟩
        have h1 := congrArg (fun p : ℕ × ℕ => p.2.unpair.2.unpair.1) hEq2
        simp [Nat.unpair_pair] at h1
    have hpref : ∃ R, ePairs = P ++ R := by
      rw [show ePairs = dedupExec (rawEPairs a (matroidRankList M)) from matroidEPairsExec_eq M]
      have hraw : ∃ Q, rawEPairs a (matroidRankList M) = P ++ Q := by
        have hstep : ∀ (X Y : List (ℕ × ℕ)), (∃ Q, X = P ++ Q) → ∃ Q, X ++ Y = P ++ Q :=
          fun X Y ⟨Q, hQ⟩ => ⟨Q ++ Y, by rw [hQ, List.append_assoc]⟩
        unfold rawEPairs
        rw [matroidRankList_totalRank M]
        iterate 21 apply hstep
        exact ⟨[], (List.append_nil _).symm⟩
      obtain ⟨Q, hQ⟩ := hraw
      rw [hQ]
      exact dedupExec_append_prefix P Q hP_nd
    obtain ⟨R, hR⟩ := hpref
    have hndE : ePairs.Nodup := by rw [show ePairs = dedupExec _ from matroidEPairsExec_eq M]; exact dedupExec_nodup _
    have hidxA : ∀ j : Fin (r + 1), (equivMatroidEExec M (.srcToTap false j)).1 = j.1 := by
      intro j
      change ePairs.idxOf (Nat.pair 0 0, Nat.pair 1 (Nat.pair 0 j.1)) = j.1
      have hget : ePairs[j.1]'(by rw [hR]; simp [P]; omega) = (Nat.pair 0 0, Nat.pair 1 (Nat.pair 0 j.1)) := by
        simp only [hR, P, List.append_assoc]
        rw [List.getElem_append_left (by simp; exact Nat.lt_succ_iff.mp j.2)]
        simp
      rw [← hget]
      exact List.Nodup.idxOf_getElem hndE j.1 _
    have hidxB : ∀ j : Fin (r + 1), (equivMatroidEExec M (.srcToTap true j)).1 = r + 1 + j.1 := by
      intro j
      change ePairs.idxOf (Nat.pair 0 0, Nat.pair 1 (Nat.pair 1 j.1)) = r + 1 + j.1
      have hget : ePairs[r + 1 + j.1]'(by rw [hR]; simp [P]; omega) = (Nat.pair 0 0, Nat.pair 1 (Nat.pair 1 j.1)) := by
        have h1len : ((List.range (r + 1)).map (fun j => (Nat.pair 0 0, Nat.pair 1 (Nat.pair 0 j)))).length = r + 1 := by
          simp
        simp only [hR, P, List.append_assoc]
        rw [List.getElem_append_right (by rw [h1len]; omega)]
        have hsub : r + 1 + j.1 - ((List.range (r + 1)).map (fun j => (Nat.pair 0 0, Nat.pair 1 (Nat.pair 0 j)))).length = j.1 := by
          rw [h1len]; omega
        simp only [hsub]
        rw [List.getElem_append_left (by simp; exact Nat.lt_succ_iff.mp j.2)]
        simp
      rw [← hget]
      exact List.Nodup.idxOf_getElem hndE (r + 1 + j.1) _
    have hsum_pow : ∀ n : ℕ, ∑ j : Fin n, 2 ^ j.1 = 2 ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    have hmaskA : finsetToBitmask (matroidTapExec M false) = 2 ^ (r + 1) - 1 := by
      unfold finsetToBitmask matroidTapExec
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => (MatroidE.srcToTap.inj ((equivMatroidEExec M).injective h)).2)]
      simp_rw [hidxA]; exact hsum_pow (r + 1)
    have hmaskB : finsetToBitmask (matroidTapExec M true) = (2 ^ (r + 1) - 1) * 2 ^ (r + 1) := by
      unfold finsetToBitmask matroidTapExec
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => (MatroidE.srcToTap.inj ((equivMatroidEExec M).injective h)).2)]
      have hterm : ∀ j : Fin (r + 1), 2 ^ (equivMatroidEExec M (.srcToTap true j)).1 = 2 ^ j.1 * 2 ^ (r + 1) := fun j => by
        rw [hidxB j, pow_add, mul_comm]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul, hsum_pow (r + 1)]
    have hAB_lt : 2 ^ (r + 1) - 1 < (2 ^ (r + 1) - 1) * 2 ^ (r + 1) := by
      have h2 : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      have h1 : 1 ≤ 2 ^ (r + 1) - 1 := by omega
      nlinarith
    have hB_lt : (2 ^ (r + 1) - 1) * 2 ^ (r + 1) < 2 ^ ePairs.length := by
      rw [← hmaskB]; exact finsetToBitmask_lt _
    have hfilt2 : ∀ (N m₁ m₂ : ℕ) (p : ℕ → Bool), m₁ < m₂ → m₂ < N →
        (∀ x < N, p x = true ↔ x = m₁ ∨ x = m₂) →
        (List.range N).filter p = [m₁, m₂] := by
      intro N m₁ m₂ p h12 h2N hp
      have hsort : ((List.range N).filter p).Pairwise (· < ·) := List.pairwise_lt_range.filter p
      have hmem : ∀ x, x ∈ (List.range N).filter p ↔ x = m₁ ∨ x = m₂ := by
        intro x; rw [List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨hxN, hpx⟩; exact (hp x hxN).mp hpx
        · rintro (hx | hx)
          · subst hx; exact ⟨by omega, (hp x (by omega)).mpr (Or.inl rfl)⟩
          · subst hx; exact ⟨h2N, (hp x h2N).mpr (Or.inr rfl)⟩
      rcases hL : (List.range N).filter p with _ | ⟨x, xs⟩
      · have := (hmem m₁).mpr (Or.inl rfl); rw [hL] at this; simp at this
      · rcases xs with _ | ⟨y, ys⟩
        · have hm1 := (hmem m₁).mpr (Or.inl rfl); rw [hL, List.mem_singleton] at hm1
          have hm2 := (hmem m₂).mpr (Or.inr rfl); rw [hL, List.mem_singleton] at hm2
          omega
        · rcases ys with _ | ⟨z, zs⟩
          · rw [hL, List.pairwise_cons] at hsort
            have hxy : x < y := hsort.1 y (List.mem_cons_self ..)
            have hx := (hmem x).mp (by rw [hL]; simp)
            have hy := (hmem y).mp (by rw [hL]; simp)
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | omega
          · exfalso
            rw [hL, List.pairwise_cons] at hsort
            have hxy : x < y := hsort.1 y (List.mem_cons_self ..)
            have hxz : x < z := hsort.1 z (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [List.pairwise_cons] at hsort
            have hyz : y < z := hsort.2.1 z (List.mem_cons_self ..)
            have hx := (hmem x).mp (by rw [hL]; simp)
            have hy := (hmem y).mp (by rw [hL]; simp)
            have hz := (hmem z).mp (by rw [hL]; simp)
            omega
    apply hfilt2 (2 ^ ePairs.length) (2 ^ (r + 1) - 1) ((2 ^ (r + 1) - 1) * 2 ^ (r + 1)) _ hAB_lt hB_lt
    intro x hx
    simp only [decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (heq | heq)
      · left; rw [← hmaskA, ← heq, finsetToBitmask_bitmaskToFinset hx]
      · right; rw [← hmaskB, ← heq, finsetToBitmask_bitmaskToFinset hx]
    · rintro (rfl | rfl)
      · left; rw [← hmaskA, bitmaskToFinset_finsetToBitmask]
      · right; rw [← hmaskB, bitmaskToFinset_finsetToBitmask]
  exact congrArg Encodable.encode
    (Prod.ext rfl (Prod.ext rfl (Prod.ext hsrc (Prod.ext hsinks (Prod.ext htail (Prod.ext hhead hwt))))))

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
