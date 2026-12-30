import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.MultiPageCopy
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.PortEntropy

/-! Generic `CopyLayout` entropy distributions, mask-level page/spine actions,
and injectivity of the canonical key encoding. -/

open InfoTheory
open InfoTheory.Bridge
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

/-- Two functions with identical fibers induce the same Shannon entropy. -/
theorem shannonEntropy_map_eq_of_fiber {Ω β γ : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (f : Ω → β) (g : Ω → γ) (hfg : ∀ x y, f x = f y ↔ g x = g y) :
    shannonEntropy (P.map f) = shannonEntropy (P.map g) := by
  classical
  by_cases hne : Nonempty Ω
  · obtain ⟨x₀⟩ := hne
    let φ : β → γ := fun b => if h : ∃ x, f x = b then g h.choose else g x₀
    let ψ : γ → β := fun c => if h : ∃ x, g x = c then f h.choose else f x₀
    have hφ : ∀ x, φ (f x) = g x := fun x => by
      have hex : ∃ y, f y = f x := ⟨x, rfl⟩
      simp only [φ, dif_pos hex]
      exact (hfg hex.choose x).mp hex.choose_spec
    have hψ : ∀ x, ψ (g x) = f x := fun x => by
      have hex : ∃ y, g y = g x := ⟨x, rfl⟩
      simp only [ψ, dif_pos hex]
      exact (hfg hex.choose x).mpr hex.choose_spec
    have h1 : shannonEntropy (P.map g) ≤ shannonEntropy (P.map f) := by
      have hcomp : P.map g = (P.map f).map φ := by
        rw [map_comp_eq]; congr 1; funext x; exact (hφ x).symm
      rw [hcomp]; exact shannonEntropy_map_le φ (P.map f)
    have h2 : shannonEntropy (P.map f) ≤ shannonEntropy (P.map g) := by
      have hcomp : P.map f = (P.map g).map ψ := by
        rw [map_comp_eq]; congr 1; funext x; exact (hψ x).symm
      rw [hcomp]; exact shannonEntropy_map_le ψ (P.map g)
    exact le_antisymm h2 h1
  · exfalso
    have h0 : ∑ x : Ω, P.pmf x = 0 := Finset.sum_eq_zero fun x _ => (hne ⟨x⟩).elim
    linarith [P.sum_one]

/-- Mask-indexed subset entropy for any uniform finite-valued tuple distribution. -/
def maskEnt {n : ℕ} {α : Type*} [Fintype α] (P : ProbDist (Fin n → α)) (m : ℕ) : ℝ :=
  subsetEntropy P (maskSubset n m)

theorem maskEnt_eq_maskEntropy {n k : ℕ} (P : ProbDist (Fin n → Fin k)) (m : ℕ) :
    maskEnt P m = maskEntropy P m := rfl

/-- Composite atom extracted from a parent tuple by a bitmask. -/
def subTuple {N : ℕ} {α : Type*} (mask : ℕ) (x : Fin N → α) : Fin N → Option α :=
  fun i => if mask.testBit i.val then some (x i) else none

theorem maskEnt_eq_subTuple {N : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin N → α)) (m : ℕ) :
    maskEnt P m = shannonEntropy (P.map (subTuple m)) := by
  unfold maskEnt subsetEntropy
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  constructor
  · intro h
    funext i
    simp only [subTuple]
    by_cases hb : m.testBit i.val
    · simp only [hb, ↓reduceIte]
      have hi : i ∈ maskSubset N m := by simp [maskSubset, hb]
      exact congrArg some (congrFun h ⟨i, hi⟩)
    · simp [hb]
  · intro h
    funext ⟨i, hi⟩
    have hb : m.testBit i.val = true := by simpa [maskSubset] using hi
    have h' := congrFun h i
    simp only [subTuple, hb, ↓reduceIte] at h'
    exact Option.some.inj h'

/-- Bitwise characterization of `selected`. -/
theorem selected_testBit (atoms : List ℕ) (m k : ℕ) :
    (selected atoms m).testBit k = true ↔
      ∃ i, ∃ hi : i < atoms.length, m.testBit i = true ∧ atoms[i].testBit k = true := by
  unfold selected
  suffices ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun s i => s ||| atoms[i]!) acc).testBit k = true ↔
        acc.testBit k = true ∨ ∃ i ∈ l, atoms[i]!.testBit k = true by
    rw [this]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hm⟩, ha⟩
      exact ⟨i, hi, hm, by simpa [getElem!_pos atoms i hi] using ha⟩
    · rintro ⟨i, hi, hm, ha⟩
      exact ⟨i, ⟨hi, hm⟩, by simpa [getElem!_pos atoms i hi] using ha⟩
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a t ih =>
    intro acc
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h1 | h2) | ⟨i, hi, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨a, Or.inl rfl, h2⟩
      · exact Or.inr ⟨i, Or.inr hi, h3⟩
    · rintro (h1 | ⟨i, rfl | hi, h3⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr ⟨i, hi, h3⟩

/-- Bitwise characterization of `permute p m` when `p` is a list of distinct indices `< n`. -/
theorem permute_testBit {p : List ℕ} {m k : ℕ} :
    (permute p m).testBit k = true ↔
      ∃ i, ∃ hi : i < p.length, m.testBit i = true ∧ p[i] = k := by
  unfold permute
  rw [selected_testBit]
  simp only [List.length_map, List.getElem_map, Nat.testBit_two_pow, decide_eq_true_eq]

/-- A list of length `n` representing a permutation of `Fin n`. -/
def isPermList (n : ℕ) (p : List ℕ) : Bool :=
  p.length == n && (List.range n).all fun k => p.contains k

theorem isPermList_lt {n : ℕ} {p : List ℕ} (hp : isPermList n p = true) {i : ℕ} (hi : i < n) :
    p[i]'(by
      have hlen : p.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp).1
      omega) < n := by
  have hlen : p.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp).1
  have hall : ∀ k < n, k ∈ p := by
    intro k hk
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 k (List.mem_range.mpr hk)
    simpa [List.contains_iff_mem] using h
  have hsub : (List.range n).toFinset ⊆ p.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hall x (List.mem_range.mp (List.mem_toFinset.mp hx)))
  have hfeq : (List.range n).toFinset = p.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      calc p.toFinset.card ≤ p.length := List.toFinset_card_le p
        _ = n := hlen
        _ = (List.range n).toFinset.card := by
          rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range])
  have hmem : p[i]'(by omega) ∈ (List.range n).toFinset := by
    rw [hfeq]; exact List.mem_toFinset.mpr (List.getElem_mem _)
  exact List.mem_range.mp (List.mem_toFinset.mp hmem)

/-- Convert a valid permutation list `p` of length `n` into an `Equiv.Perm (Fin n)`. -/
def listToPerm {n : ℕ} (p : List ℕ) (hp : isPermList n p = true) : Equiv.Perm (Fin n) := by
  have hlen : p.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp).1
  have hsurj : Function.Surjective (fun i : Fin n => (⟨p[i.val]'(by omega), isPermList_lt hp i.isLt⟩ : Fin n)) := by
    intro y
    have hmem : y.val ∈ p := by
      have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 y.val (List.mem_range.mpr y.isLt)
      simpa [List.contains_iff_mem] using h
    obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, by omega⟩, Fin.ext hval⟩
  exact Equiv.ofBijective _ ((Finite.injective_iff_surjective).mpr hsurj |> fun hinj => ⟨hinj, hsurj⟩)

theorem listToPerm_apply {n : ℕ} {p : List ℕ} (hp : isPermList n p = true) (i : Fin n) :
    (listToPerm p hp i).val = p[i.val]'(by
      have hlen : p.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp).1
      omega) := rfl

theorem maskSubset_permute {n : ℕ} {p : List ℕ} (hp : isPermList n p = true) (m : ℕ) :
    maskSubset n (permute p m) = (maskSubset n m).image (listToPerm p hp) := by
  have hlen : p.length = n := by simpa [isPermList] using (Bool.and_eq_true_iff.mp hp).1
  ext j
  simp only [maskSubset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    permute_testBit]
  constructor
  · rintro ⟨i, hi, hm, hval⟩
    refine ⟨⟨i, by omega⟩, hm, Fin.ext ?_⟩
    simpa [listToPerm_apply] using hval
  · rintro ⟨i, hm, rfl⟩
    exact ⟨i.val, by omega, hm, (listToPerm_apply hp i).symm⟩

/-- Relabeling a finite tuple distribution by a permutation `σ` shifts `maskEnt` by `permute`. -/
def relabelDist {n : ℕ} {α : Type*} [Fintype α]
    (σ : Equiv.Perm (Fin n)) (P : ProbDist (Fin n → α)) : ProbDist (Fin n → α) :=
  P.map (fun x i => x (σ i))

theorem maskEnt_relabelDist {n : ℕ} {α : Type*} [Fintype α]
    {p : List ℕ} (hp : isPermList n p = true) (P : ProbDist (Fin n → α)) (m : ℕ) :
    maskEnt (relabelDist (listToPerm p hp) P) m = maskEnt P (permute p m) := by
  rw [maskEnt_eq_subTuple, maskEnt_eq_subTuple]
  unfold relabelDist
  rw [map_comp_eq]
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  constructor
  · intro h
    funext j
    simp only [subTuple]
    by_cases hb : (permute p m).testBit j.val
    · simp only [hb, ↓reduceIte]
      have hj : j ∈ maskSubset n (permute p m) := by simp [maskSubset, hb]
      rw [maskSubset_permute hp] at hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hmi : m.testBit i.val = true := by simpa [maskSubset] using hi
      have h' := congrFun h i
      simp only [Function.comp_apply, subTuple, hmi, ↓reduceIte] at h'
      exact h'
    · simp [hb]
  · intro h
    funext i
    simp only [Function.comp_apply, subTuple]
    by_cases hmi : m.testBit i.val
    · simp only [hmi, ↓reduceIte]
      have hj : listToPerm p hp i ∈ maskSubset n (permute p m) := by
        rw [maskSubset_permute hp]
        exact Finset.mem_image_of_mem _ (by simp [maskSubset, hmi])
      have hbj : (permute p m).testBit (listToPerm p hp i).val = true := by
        simpa [maskSubset] using hj
      have h' := congrFun h (listToPerm p hp i)
      simp only [subTuple, hbj, ↓reduceIte] at h'
      exact h'
    · simp [hmi]

/-- Split a parent tuple into its `(spine, page)` composite tuples for layout `l`. -/
def splitTuple (l : CopyLayout) {N : ℕ} {α : Type*} (x : Fin N → α) :
    (Fin l.spine.length → (Fin N → Option α)) × (Fin l.page.length → (Fin N → Option α)) :=
  (fun i => subTuple l.spine[i.val] x, fun j => subTuple l.page[j.val] x)

def splitDist (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α] (P : ProbDist (Fin N → α)) :
    ProbDist ((Fin l.spine.length → (Fin N → Option α)) ×
              (Fin l.page.length → (Fin N → Option α))) :=
  P.map (splitTuple l)

/-- Flatten a spine-and-pages tuple into a `Fin l.width`-indexed tuple of composite atoms. -/
def flattenCopy (l : CopyLayout) {A : Type*}
    (z : (Fin l.spine.length → A) × (Fin l.copies → Fin l.page.length → A)) :
    Fin l.width → A :=
  fun idx =>
    if h : idx.val < l.spine.length then
      z.1 ⟨idx.val, h⟩
    else
      let rem := idx.val - l.spine.length
      have hp : 0 < l.page.length := by
        have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
        by_contra h0
        have hp0 : l.page.length = 0 := by omega
        simp [hp0] at hw; omega
      let j := rem / l.page.length
      let r := rem % l.page.length
      have hj : j < l.copies := by
        have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
        have hrem : rem < l.page.length * l.copies := by omega
        exact Nat.div_lt_of_lt_mul hrem
      z.2 ⟨j, hj⟩ ⟨r, Nat.mod_lt rem hp⟩

/-- Multi-page copy distribution with optional per-page permutations `ps` on each copy. -/
def flatCopyDistPerm (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α]
    (ps : Fin l.copies → Equiv.Perm (Fin l.page.length))
    (P : ProbDist (Fin N → α)) : ProbDist (Fin l.width → (Fin N → Option α)) :=
  (multiPageCopy (splitDist l P) l.copies).map fun z =>
    flattenCopy l (z.1, fun j r => z.2 j (ps j r))

/-- Unpermuted multi-page copy distribution for layout `l`. -/
def flatCopyDist (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin N → α)) : ProbDist (Fin l.width → (Fin N → Option α)) :=
  flatCopyDistPerm l (fun _ => 1) P

/-- Helper: bit `S + P_len * j + r` of `m` equals bit `r` of `(l.pageMasks m)[j]`. -/
theorem pageMask_testBit (l : CopyLayout) (m : ℕ) {j r : ℕ}
    (hj : j < l.copies) (hr : r < l.page.length) :
    ((l.pageMasks m)[j]'(by simp [CopyLayout.pageMasks, hj])).testBit r =
      m.testBit (l.spine.length + l.page.length * j + r) := by
  simp only [CopyLayout.pageMasks, List.getElem_map, List.getElem_range]
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have h2 : (2 ^ l.page.length - 1).testBit r = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hr
  simp [h2]

theorem spineMask_testBit (l : CopyLayout) (m : ℕ) {i : ℕ} (hi : i < l.spine.length) :
    (l.spineMask m).testBit i = m.testBit i := by
  unfold CopyLayout.spineMask
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem spineMask_testBit_ge (l : CopyLayout) (m : ℕ) {i : ℕ} (hi : l.spine.length ≤ i) :
    (l.spineMask m).testBit i = false := by
  unfold CopyLayout.spineMask
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  have : ¬ (i < l.spine.length) := by omega
  simp [this]

/-- Key fiber equivalence: projecting `(spineTuple, pageTuple)` by `(sp, pg)` has the same
information as `subTuple (l.toParent sp pg)`. -/
theorem splitDist_projected_entropy (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin N → α)) (sp pg : ℕ) :
    shannonEntropy ((splitDist l P).map fun z =>
      (fun i : Fin l.spine.length => if sp.testBit i.val then some (z.1 i) else none,
       fun r : Fin l.page.length => if pg.testBit r.val then some (z.2 r) else none)) =
    maskEnt P (l.toParent sp pg) := by
  rw [maskEnt_eq_subTuple]
  unfold splitDist
  rw [map_comp_eq]
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  constructor
  · intro h
    funext k
    simp only [subTuple]
    by_cases hk : (l.toParent sp pg).testBit k.val
    · simp only [hk, ↓reduceIte]
      unfold CopyLayout.toParent at hk
      rw [Nat.testBit_or, Bool.or_eq_true] at hk
      rcases hk with hsp | hpg
      · rw [selected_testBit] at hsp
        obtain ⟨i, hi, hspi, hatom⟩ := hsp
        have h1 := congrFun (congrArg Prod.fst h) ⟨i, hi⟩
        simp only [Function.comp_apply, splitTuple, hspi, ↓reduceIte] at h1
        have h2 := congrFun (Option.some.inj h1) k
        simp only [subTuple, hatom, ↓reduceIte] at h2
        exact h2
      · rw [selected_testBit] at hpg
        obtain ⟨r, hr, hpgr, hatom⟩ := hpg
        have h1 := congrFun (congrArg Prod.snd h) ⟨r, hr⟩
        simp only [Function.comp_apply, splitTuple, hpgr, ↓reduceIte] at h1
        have h2 := congrFun (Option.some.inj h1) k
        simp only [subTuple, hatom, ↓reduceIte] at h2
        exact h2
    · simp [hk]
  · intro h
    apply Prod.ext
    · funext i
      simp only [Function.comp_apply, splitTuple]
      by_cases hspi : sp.testBit i.val
      · simp only [hspi, ↓reduceIte]
        congr 1; funext k
        simp only [subTuple]
        by_cases hatom : l.spine[i.val].testBit k.val
        · simp only [hatom, ↓reduceIte]
          have hk : (l.toParent sp pg).testBit k.val = true := by
            unfold CopyLayout.toParent
            rw [Nat.testBit_or, Bool.or_eq_true]
            left; rw [selected_testBit]; exact ⟨i.val, i.isLt, hspi, hatom⟩
          have h' := congrFun h k
          simp only [subTuple, hk, ↓reduceIte] at h'
          exact h'
        · simp [hatom]
      · simp [hspi]
    · funext r
      simp only [Function.comp_apply, splitTuple]
      by_cases hpgr : pg.testBit r.val
      · simp only [hpgr, ↓reduceIte]
        congr 1; funext k
        simp only [subTuple]
        by_cases hatom : l.page[r.val].testBit k.val
        · simp only [hatom, ↓reduceIte]
          have hk : (l.toParent sp pg).testBit k.val = true := by
            unfold CopyLayout.toParent
            rw [Nat.testBit_or, Bool.or_eq_true]
            right; rw [selected_testBit]; exact ⟨r.val, r.isLt, hpgr, hatom⟩
          have h' := congrFun h k
          simp only [subTuple, hk, ↓reduceIte] at h'
          exact h'
        · simp [hatom]
      · simp [hpgr]

/-- Spine-only entropy of `splitDist l P` equals `maskEnt P (l.toParent (2^S - 1) 0)`. -/
theorem splitDist_fst_entropy (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin N → α)) :
    shannonEntropy (splitDist l P).fst =
      maskEnt P (l.toParent (2 ^ l.spine.length - 1) 0) := by
  rw [← splitDist_projected_entropy l P (2 ^ l.spine.length - 1) 0]
  have hfst : (splitDist l P).fst = (splitDist l P).map Prod.fst := by
    cases hQ : splitDist l P
    unfold ProbDist.fst ProbDist.map
    congr 1; funext a
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; simp [hne]
    · simp
  rw [hfst]
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  constructor
  · intro h
    apply Prod.ext
    · funext i
      have hb : (2 ^ l.spine.length - 1).testBit i.val = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true i.isLt
      simp [hb, congrFun h i]
    · funext r; simp
  · intro h
    funext i
    have hb : (2 ^ l.spine.length - 1).testBit i.val = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true i.isLt
    have h1 := congrFun (congrArg Prod.fst h) i
    simp only [hb, ↓reduceIte] at h1
    exact Option.some.inj h1

/-- Apply a permutation `σ` of `Fin n` to a bitmask `pg` (mapping bit `r` to bit `σ r`). -/
def permMask {n : ℕ} (σ : Equiv.Perm (Fin n)) (pg : ℕ) : ℕ :=
  ((List.range n).filter fun r => pg.testBit r).foldl
    (fun s r => s ||| if h : r < n then 2 ^ (σ ⟨r, h⟩).val else 0) 0

theorem permMask_testBit {n : ℕ} (σ : Equiv.Perm (Fin n)) (pg : ℕ) (r : Fin n) :
    (permMask σ pg).testBit (σ r).val = pg.testBit r.val := by
  unfold permMask
  suffices ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun s k => s ||| if h : k < n then 2 ^ (σ ⟨k, h⟩).val else 0) acc).testBit (σ r).val = true ↔
        acc.testBit (σ r).val = true ∨ r.val ∈ l by
    cases hpg : pg.testBit r.val
    · rw [Bool.eq_false_iff]
      intro htrue
      have := (this _ 0).mp htrue
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_filter,
        List.mem_range, r.isLt, true_and, hpg] at this
    · rw [this]
      right
      simp [List.mem_filter, List.mem_range, r.isLt, hpg]
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a t ih =>
    intro acc
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    by_cases ha : a < n
    · simp only [dif_pos ha, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro ((hacc | heq) | ht)
        · exact Or.inl hacc
        · right; left
          have hfin : (⟨a, ha⟩ : Fin n) = r := σ.injective (Fin.ext heq)
          exact congrArg Fin.val hfin.symm
        · exact Or.inr (Or.inr ht)
      · rintro (hacc | (rfl | ht))
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ht
    · simp only [dif_neg ha, Nat.zero_testBit, Bool.false_eq_true, or_false]
      constructor
      · rintro (hacc | ht)
        · exact Or.inl hacc
        · exact Or.inr (Or.inr ht)
      · rintro (hacc | (rfl | ht))
        · exact Or.inl hacc
        · exact (ha r.isLt).elim
        · exact Or.inr ht

/-- Permuting the page coordinates by `σ` inside `splitDist l P` corresponds to `permMask σ`. -/
theorem splitDist_perm_projected_entropy (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin N → α)) (σ : Equiv.Perm (Fin l.page.length)) (sp pg : ℕ) :
    shannonEntropy ((splitDist l P).map fun z =>
      (fun i : Fin l.spine.length => if sp.testBit i.val then some (z.1 i) else none,
       fun r : Fin l.page.length => if pg.testBit r.val then some (z.2 (σ r)) else none)) =
    maskEnt P (l.toParent sp (permMask σ pg)) := by
  rw [← splitDist_projected_entropy l P sp (permMask σ pg)]
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  constructor
  · intro h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    apply Prod.ext
    · exact h1
    · funext r
      have hr := congrFun h2 (σ.symm r)
      have hbit : (permMask σ pg).testBit r.val = pg.testBit (σ.symm r).val := by
        simpa [Equiv.apply_symm_apply] using permMask_testBit σ pg (σ.symm r)
      simp only [hbit]
      simpa [Equiv.apply_symm_apply] using hr
  · intro h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    apply Prod.ext
    · exact h1
    · funext r
      have hr := congrFun h2 (σ r)
      have hbit : (permMask σ pg).testBit (σ r).val = pg.testBit r.val := permMask_testBit σ pg r
      simpa [hbit] using hr

/-- Single-page marginal equality for `flatCopyDistPerm` (with `j₀` depending only on `m`). -/
theorem flatCopyDistPerm_marginal (l : CopyLayout)
    (ps : Fin l.copies → Equiv.Perm (Fin l.page.length))
    (m : ℕ) (hcopies : 0 < l.copies)
    (hle : (nonemptyPages l m).length ≤ 1) :
    ∃ j₀ : Fin l.copies, ∀ {N : ℕ} {α : Type*} [Fintype α] (P : ProbDist (Fin N → α)),
      maskEnt (flatCopyDistPerm l ps P) m =
        maskEnt P (l.toParent (l.spineMask m) (permMask (ps j₀) ((nonemptyPages l m).headD 0))) := by
  -- Find an index `j₀` carrying the unique nonempty page (or `⟨0, hcopies⟩` if all pages are 0).
  have hex : ∃ j₀ : Fin l.copies,
      (∀ j : Fin l.copies, j ≠ j₀ →
        (l.pageMasks m)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) = 0) ∧
      (l.pageMasks m)[j₀.val]'(by simp [CopyLayout.pageMasks, j₀.isLt]) =
        (nonemptyPages l m).headD 0 := by
    by_cases hall : ∀ j : Fin l.copies,
        (l.pageMasks m)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) = 0
    · refine ⟨⟨0, hcopies⟩, fun j _ => hall j, ?_⟩
      have hemp : nonemptyPages l m = [] := by
        unfold nonemptyPages
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hj' : j < l.copies := by simpa [CopyLayout.pageMasks] using hj
        simp [hall ⟨j, hj'⟩]
      simp [hemp, hall ⟨0, hcopies⟩]
    · push_neg at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hmem : (l.pageMasks m)[j₀.val]'(by simp [CopyLayout.pageMasks, j₀.isLt]) ∈ nonemptyPages l m := by
        unfold nonemptyPages
        rw [List.mem_filter]
        exact ⟨List.getElem_mem _, by simp [hj₀]⟩
      have hlen1 : (nonemptyPages l m).length = 1 := by
        have hpos : 0 < (nonemptyPages l m).length := List.length_pos_of_mem hmem
        omega
      obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen1
      have hv_eq : (l.pageMasks m)[j₀.val]'(by simp [CopyLayout.pageMasks, j₀.isLt]) = v := by
        rw [hv] at hmem; exact List.mem_singleton.mp hmem
      refine ⟨j₀, ?_, by simp [hv, hv_eq]⟩
      intro j hjne
      by_contra hjnz
      have hj1 : j.val ∈ (List.range l.copies).filter (fun k => ((l.pageMasks m)[k]! != 0)) := by
        rw [List.mem_filter, List.mem_range]
        refine ⟨j.isLt, ?_⟩
        have hlen : j.val < (l.pageMasks m).length := by simp [CopyLayout.pageMasks, j.isLt]
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; simp [hjnz]
      have hj2 : j₀.val ∈ (List.range l.copies).filter (fun k => ((l.pageMasks m)[k]! != 0)) := by
        rw [List.mem_filter, List.mem_range]
        refine ⟨j₀.isLt, ?_⟩
        have hlen : j₀.val < (l.pageMasks m).length := by simp [CopyLayout.pageMasks, j₀.isLt]
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; simp [hj₀]
      have hnd : ((List.range l.copies).filter (fun k => ((l.pageMasks m)[k]! != 0))).Nodup :=
        List.nodup_range.filter _
      have h2 : 2 ≤ ((List.range l.copies).filter (fun k => ((l.pageMasks m)[k]! != 0))).toFinset.card := by
        have hpair : ({j.val, j₀.val} : Finset ℕ) ⊆
            ((List.range l.copies).filter (fun k => ((l.pageMasks m)[k]! != 0))).toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
        calc 2 = ({j.val, j₀.val} : Finset ℕ).card :=
            (Finset.card_pair (fun h => hjne (Fin.ext h))).symm
          _ ≤ _ := Finset.card_le_card hpair
      rw [List.toFinset_card_of_nodup hnd] at h2
      have heq_len : ((List.range l.copies).filter (fun k => ((l.pageMasks m)[k]! != 0))).length =
          (nonemptyPages l m).length := by
        unfold nonemptyPages CopyLayout.pageMasks
        rw [List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro k hk
        have hk' : k < l.copies := List.mem_range.mp hk
        have hlen : k < ((List.range l.copies).map fun j =>
            (m >>> (l.spine.length + l.page.length * j)) &&& (2 ^ l.page.length - 1)).length := by
          simp [hk']
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        simp [List.getElem_map, List.getElem_range]
      omega
  obtain ⟨j₀, hzero, hval⟩ := hex
  refine ⟨j₀, fun P => ?_⟩
  rw [← splitDist_perm_projected_entropy l P (ps j₀) (l.spineMask m) ((nonemptyPages l m).headD 0)]
  rw [← multiPageCopy_projected_marginal (splitDist l P) j₀
    (fun s i => if (l.spineMask m).testBit i.val then some (s i) else none)
    (fun p r => if ((nonemptyPages l m).headD 0).testBit r.val then some (p (ps j₀ r)) else none)]
  rw [maskEnt_eq_subTuple]
  unfold flatCopyDistPerm
  rw [map_comp_eq]
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  constructor
  · intro h
    apply Prod.ext
    · funext i
      by_cases hbi : (l.spineMask m).testBit i.val
      · simp only [hbi, ↓reduceIte]
        have hm : m.testBit i.val = true := by rwa [← spineMask_testBit l m i.isLt]
        have h' := congrFun h ⟨i.val, by have := i.isLt; unfold CopyLayout.width; omega⟩
        simp only [Function.comp_apply, subTuple, hm, ↓reduceIte, flattenCopy, i.isLt, ↓reduceDIte] at h'
        exact h'
      · simp [hbi]
    · funext r
      by_cases hbr : ((nonemptyPages l m).headD 0).testBit r.val
      · simp only [hbr, ↓reduceIte]
        have hidx_lt : l.spine.length + l.page.length * j₀.val + r.val < l.width := by
          unfold CopyLayout.width
          have h1 : l.page.length * j₀.val + r.val < l.page.length * (j₀.val + 1) := by
            have := r.isLt; nlinarith
          have h2 : l.page.length * (j₀.val + 1) ≤ l.page.length * l.copies :=
            Nat.mul_le_mul_left _ j₀.isLt
          omega
        have hm : m.testBit (l.spine.length + l.page.length * j₀.val + r.val) = true := by
          rw [← pageMask_testBit l m j₀.isLt r.isLt, hval]; exact hbr
        have h' := congrFun h ⟨l.spine.length + l.page.length * j₀.val + r.val, hidx_lt⟩
        have hnot : ¬ (l.spine.length + l.page.length * j₀.val + r.val < l.spine.length) := by omega
        have hrem : l.spine.length + l.page.length * j₀.val + r.val - l.spine.length =
            l.page.length * j₀.val + r.val := by omega
        have hdiv : (l.page.length * j₀.val + r.val) / l.page.length = j₀.val := by
          rw [Nat.mul_add_div (by have := r.isLt; omega), Nat.div_eq_of_lt r.isLt, add_zero]
        have hmod : (l.page.length * j₀.val + r.val) % l.page.length = r.val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        simp only [Function.comp_apply, subTuple, hm, ↓reduceIte, flattenCopy, hnot, ↓reduceDIte] at h'
        simpa [hrem, hdiv, hmod] using h'
      · dsimp only; rw [ite_eq_right hbr, ite_eq_right hbr]
  · intro h
    funext idx
    simp only [Function.comp_apply, subTuple]
    by_cases hm : m.testBit idx.val
    · simp only [hm, ↓reduceIte, flattenCopy]
      by_cases hlt : idx.val < l.spine.length
      · simp only [hlt, ↓reduceDIte]
        have hbi : (l.spineMask m).testBit idx.val = true := by
          rw [spineMask_testBit l m hlt]; exact hm
        have h1 := congrFun (congrArg Prod.fst h) ⟨idx.val, hlt⟩
        simp only [hbi, ↓reduceIte] at h1
        exact h1
      · simp only [hlt, ↓reduceDIte]
        have hp : 0 < l.page.length := by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
          by_contra h0; have hp0 : l.page.length = 0 := by omega
          simp [hp0] at hw; omega
        set rem := idx.val - l.spine.length
        set j := rem / l.page.length
        set r := rem % l.page.length
        have hj : j < l.copies := by
          have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
          have hrem : rem < l.page.length * l.copies := by omega
          exact Nat.div_lt_of_lt_mul hrem
        have hr : r < l.page.length := Nat.mod_lt rem hp
        have hidx_eq : idx.val = l.spine.length + l.page.length * j + r := by
          have hdm : l.page.length * j + r = rem := Nat.div_add_mod rem l.page.length
          omega
        have hpm_bit : ((l.pageMasks m)[j]'(by simp [CopyLayout.pageMasks, hj])).testBit r = true := by
          rw [pageMask_testBit l m hj hr, ← hidx_eq]; exact hm
        have hj_eq : (⟨j, hj⟩ : Fin l.copies) = j₀ := by
          by_contra hne
          have hz := hzero ⟨j, hj⟩ hne
          simp [hz] at hpm_bit
        have hbr : ((nonemptyPages l m).headD 0).testBit r = true := by
          rw [← hval]
          have hje : j = j₀.val := congrArg Fin.val hj_eq
          simpa [hje] using hpm_bit
        have h1 := congrFun (congrArg Prod.snd h) ⟨r, hr⟩
        simp only [hbr, ↓reduceIte] at h1
        have hfin : (⟨(idx.val - l.spine.length) / l.page.length, hj⟩ : Fin l.copies) = j₀ := hj_eq
        simpa only [hfin] using h1
    · simp [hm]

/-- Conditional independence equality for `flatCopyDistPerm`. -/
theorem flatCopyDistPerm_independent (l : CopyLayout) {N : ℕ} {α : Type*} [Fintype α]
    (ps : Fin l.copies → Equiv.Perm (Fin l.page.length))
    (P : ProbDist (Fin N → α)) (m : ℕ)
    (hsp : l.spineMask m = 2 ^ l.spine.length - 1) :
    let active : List ℕ := (List.range l.copies).filter fun j =>
      ((l.pageMasks m)[j]! != 0)
    maskEnt (flatCopyDistPerm l ps P) m +
        ((nonemptyPages l m).length - 1 : ℝ) * maskEnt P (l.toParent (2 ^ l.spine.length - 1) 0) =
      (active.map fun j =>
        if h : j < l.copies then
          maskEnt P (l.toParent (2 ^ l.spine.length - 1)
            (permMask (ps ⟨j, h⟩) ((l.pageMasks m)[j]'(by simp [CopyLayout.pageMasks, h]))))
        else 0).sum := by
  classical
  intro active
  have hact_len : active.length = (nonemptyPages l m).length := by
    unfold nonemptyPages CopyLayout.pageMasks
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro k hk
    have hk' : k < l.copies := List.mem_range.mp hk
    have hlen : k < (l.pageMasks m).length := by simp [CopyLayout.pageMasks, hk']
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    simp [CopyLayout.pageMasks, List.getElem_map, List.getElem_range]
  have hact_nd : active.Nodup := List.nodup_range.filter _
  have hact_lt : ∀ i : Fin active.length, active[i.val] < l.copies := fun i => by
    have hmem : active[i.val] ∈ active := List.getElem_mem i.isLt
    exact List.mem_range.mp (List.mem_filter.mp hmem).1
  let e : Fin active.length ↪ Fin l.copies :=
    ⟨fun i => ⟨active[i.val], hact_lt i⟩, fun i j hij => by
      have hval : active[i.val] = active[j.val] := congrArg Fin.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hact_nd).mp hval)⟩
  let pgAt (i : Fin active.length) : ℕ :=
    (l.pageMasks m)[(e i).val]'(by simp [CopyLayout.pageMasks, (e i).isLt])
  let f (i : Fin active.length) (p : Fin l.page.length → (Fin N → Option α)) :
      Fin l.page.length → Option (Fin N → Option α) :=
    fun r => if (pgAt i).testBit r.val then some (p (ps (e i) r)) else none
  have hsel := multiPageCopy_selected_entropy (splitDist l P) e f
  -- Identify LHS first term with `maskEnt (flatCopyDistPerm l ps P) m`.
  have hlhs : maskEnt (flatCopyDistPerm l ps P) m =
      shannonEntropy ((multiPageCopy (splitDist l P) l.copies).map
        (fun x => (x.1, fun i => f i (x.2 (e i))))) := by
    rw [maskEnt_eq_subTuple]
    unfold flatCopyDistPerm
    rw [map_comp_eq]
    apply shannonEntropy_map_eq_of_fiber
    intro x y
    constructor
    · intro h
      apply Prod.ext
      · funext i
        have hm : m.testBit i.val = true := by
          rw [← spineMask_testBit l m i.isLt, hsp, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true i.isLt
        have h' := congrFun h ⟨i.val, by have := i.isLt; unfold CopyLayout.width; omega⟩
        simp only [Function.comp_apply, subTuple, hm, ↓reduceIte, flattenCopy, i.isLt, ↓reduceDIte] at h'
        exact Option.some.inj h'
      · funext i r
        simp only [f]
        by_cases hbr : (pgAt i).testBit r.val
        · simp [hbr]
          have hidx_lt : l.spine.length + l.page.length * (e i).val + r.val < l.width := by
            unfold CopyLayout.width
            have h1 : l.page.length * (e i).val + r.val < l.page.length * ((e i).val + 1) := by
              have := r.isLt; nlinarith
            have h2 : l.page.length * ((e i).val + 1) ≤ l.page.length * l.copies :=
              Nat.mul_le_mul_left _ (e i).isLt
            omega
          have hm : m.testBit (l.spine.length + l.page.length * (e i).val + r.val) = true := by
            rw [← pageMask_testBit l m (e i).isLt r.isLt]; exact hbr
          have h' := congrFun h ⟨l.spine.length + l.page.length * (e i).val + r.val, hidx_lt⟩
          have hnot : ¬ (l.spine.length + l.page.length * (e i).val + r.val < l.spine.length) := by omega
          have hrem : l.spine.length + l.page.length * (e i).val + r.val - l.spine.length =
              l.page.length * (e i).val + r.val := by omega
          have hdiv : (l.page.length * (e i).val + r.val) / l.page.length = (e i).val := by
            rw [Nat.mul_add_div (by have := r.isLt; omega), Nat.div_eq_of_lt r.isLt, add_zero]
          have hmod : (l.page.length * (e i).val + r.val) % l.page.length = r.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          simp only [Function.comp_apply, subTuple, hm, ↓reduceIte, flattenCopy, hnot, ↓reduceDIte] at h'
          simpa [hrem, hdiv, hmod] using h'
        · simp [hbr]
    · intro h
      funext idx
      simp only [Function.comp_apply, subTuple]
      by_cases hm : m.testBit idx.val
      · simp only [hm, ↓reduceIte, flattenCopy]
        by_cases hlt : idx.val < l.spine.length
        · simp only [hlt, ↓reduceDIte]
          exact congrArg some (congrFun (congrArg Prod.fst h) ⟨idx.val, hlt⟩)
        · simp only [hlt, ↓reduceDIte]
          have hp : 0 < l.page.length := by
            have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
            by_contra h0; have hp0 : l.page.length = 0 := by omega
            simp [hp0] at hw; omega
          set rem := idx.val - l.spine.length
          set j := rem / l.page.length
          set r := rem % l.page.length
          have hj : j < l.copies := by
            have hw : idx.val < l.spine.length + l.page.length * l.copies := idx.isLt
            have hrem : rem < l.page.length * l.copies := by omega
            exact Nat.div_lt_of_lt_mul hrem
          have hr : r < l.page.length := Nat.mod_lt rem hp
          have hidx_eq : idx.val = l.spine.length + l.page.length * j + r := by
            have hdm : l.page.length * j + r = rem := Nat.div_add_mod rem l.page.length
            omega
          have hpm_bit : ((l.pageMasks m)[j]'(by simp [CopyLayout.pageMasks, hj])).testBit r = true := by
            rw [pageMask_testBit l m hj hr, ← hidx_eq]; exact hm
          have hj_nz : (l.pageMasks m)[j]'(by simp [CopyLayout.pageMasks, hj]) ≠ 0 := by
            intro h0; simp [h0] at hpm_bit
          have hj_mem : j ∈ active := by
            rw [List.mem_filter, List.mem_range]
            have hlen : j < (l.pageMasks m).length := by simp [CopyLayout.pageMasks, hj]
            refine ⟨hj, ?_⟩
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; simp [hj_nz]
          obtain ⟨k, hk, hkj⟩ := List.getElem_of_mem hj_mem
          have hek : (e ⟨k, hk⟩).val = j := hkj
          have hbr : (pgAt ⟨k, hk⟩).testBit r = true := by
            unfold pgAt; simpa [hek] using hpm_bit
          have h1 := congrFun (congrFun (congrArg Prod.snd h) ⟨k, hk⟩) ⟨r, hr⟩
          simp only [f, hbr, ↓reduceIte] at h1
          have hek_fin : e ⟨k, hk⟩ = ⟨j, hj⟩ := Fin.ext hek
          simpa [hek_fin] using h1
      · simp [hm]
  -- Identify each RHS term with `maskEnt P (l.toParent (2^S - 1) (permMask (ps (e i)) (pgAt i)))`.
  have hrhs (i : Fin active.length) :
      shannonEntropy ((splitDist l P).map (fun x => (x.1, f i x.2))) =
        maskEnt P (l.toParent (2 ^ l.spine.length - 1) (permMask (ps (e i)) (pgAt i))) := by
    rw [← splitDist_perm_projected_entropy l P (ps (e i)) (2 ^ l.spine.length - 1) (pgAt i)]
    apply shannonEntropy_map_eq_of_fiber
    intro x y
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      apply Prod.ext
      · funext s
        have hb : (2 ^ l.spine.length - 1).testBit s.val = true := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true s.isLt
        simp [hb, congrFun h1 s]
      · exact h2
    · intro h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      apply Prod.ext
      · funext s
        have hb : (2 ^ l.spine.length - 1).testBit s.val = true := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true s.isLt
        have hs := congrFun h1 s
        simp only [hb, ↓reduceIte] at hs
        exact Option.some.inj hs
      · exact h2
  rw [hlhs, ← hact_len, ← splitDist_fst_entropy l P, hsel]
  simp_rw [hrhs]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map]
    have hlt := hact_lt ⟨i, by simpa using h1⟩
    simp only [dif_pos hlt]
    rfl

/-- `key sp pages` is injective on `(sp, pages)` when all entries of `pages` are `< 8`
and `pages` has a fixed length. -/
theorem key_injective : ∀ {n : ℕ} {sp₁ sp₂ : ℕ} {ps₁ ps₂ : List ℕ},
    ps₁.length = n → ps₂.length = n →
    (∀ x ∈ ps₁, x < 8) → (∀ x ∈ ps₂, x < 8) →
    ps₁.Pairwise (· ≤ ·) → ps₂.Pairwise (· ≤ ·) →
    (ps₁.foldl (fun u x => 8 * u + x) sp₁) = (ps₂.foldl (fun u x => 8 * u + x) sp₂) →
    sp₁ = sp₂ ∧ ps₁ = ps₂ := by
  intro n
  induction n with
  | zero =>
    intro sp₁ sp₂ ps₁ ps₂ h1 h2 _ _ _ _ heq
    cases ps₁ <;> cases ps₂ <;> simp_all
  | succ n ih =>
    intro sp₁ sp₂ ps₁ ps₂ h1 h2 hb1 hb2 hs1 hs2 heq
    -- Peel off the LAST element of `ps₁` and `ps₂` using `List.dropLast_append_getLast`!
    have hne1 : ps₁ ≠ [] := by intro h; simp [h] at h1
    have hne2 : ps₂ ≠ [] := by intro h; simp [h] at h2
    let a₁ := ps₁.dropLast
    let x₁ := ps₁.getLast hne1
    let a₂ := ps₂.dropLast
    let x₂ := ps₂.getLast hne2
    have hp1 : ps₁ = a₁ ++ [x₁] := (List.dropLast_append_getLast hne1).symm
    have hp2 : ps₂ = a₂ ++ [x₂] := (List.dropLast_append_getLast hne2).symm
    rw [hp1, hp2] at heq
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at heq
    have hx1 : x₁ < 8 := hb1 x₁ (List.getLast_mem hne1)
    have hx2 : x₂ < 8 := hb2 x₂ (List.getLast_mem hne2)
    have hx : x₁ = x₂ := by omega
    have hfold : a₁.foldl (fun u x => 8 * u + x) sp₁ = a₂.foldl (fun u x => 8 * u + x) sp₂ := by omega
    have ha1_len : a₁.length = n := by simp [a₁, h1]
    have ha2_len : a₂.length = n := by simp [a₂, h2]
    have ha1_b : ∀ x ∈ a₁, x < 8 := fun x hx => hb1 x (by rw [hp1]; exact List.mem_append_left _ hx)
    have ha2_b : ∀ x ∈ a₂, x < 8 := fun x hx => hb2 x (by rw [hp2]; exact List.mem_append_left _ hx)
    have ha1_s : a₁.Pairwise (· ≤ ·) := by
      rw [hp1] at hs1; exact (List.pairwise_append.mp hs1).1
    have ha2_s : a₂.Pairwise (· ≤ ·) := by
      rw [hp2] at hs2; exact (List.pairwise_append.mp hs2).1
    obtain ⟨hsp, ha⟩ := ih ha1_len ha2_len ha1_b ha2_b ha1_s ha2_s hfold
    exact ⟨hsp, by rw [hp1, hp2, ha, hx]⟩

/-- `insertPage` preserves `Perm`, length, and sortedness. -/
theorem insertPage_perm (p : ℕ) (l : List ℕ) : (insertPage p l).Perm (p :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
    unfold insertPage
    split
    · exact List.Perm.refl _
    · exact (ih.cons q).trans (List.Perm.swap p q qs)

theorem insertPage_pairwise (p : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertPage p l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertPage]
  | cons q qs ih =>
    unfold insertPage
    split
    · rename_i hpq
      rw [List.pairwise_cons] at hl ⊢
      exact ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hqs
        · exact hpq
        · exact le_trans hpq (hl.1 x hqs), List.pairwise_cons.mpr hl⟩
    · rename_i hnot
      rw [List.pairwise_cons] at hl ⊢
      refine ⟨fun x hx => ?_, ih hl.2⟩
      have hmem := (insertPage_perm p qs).subset hx
      rcases List.mem_cons.mp hmem with rfl | hqs
      · omega
      · exact hl.1 x hqs

theorem foldr_insertPage_perm (l : List ℕ) : (l.foldr insertPage []).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons p ps ih => exact (insertPage_perm p _).trans (ih.cons p)

theorem foldr_insertPage_pairwise (l : List ℕ) : (l.foldr insertPage []).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p ps ih => exact insertPage_pairwise p ih

/-- `key sp₁ ps₁ = key sp₂ ps₂` (for fixed length and entries `< 8`) implies `sp₁ = sp₂` and `ps₁.Perm ps₂`. -/
theorem key_eq_iff_perm {sp₁ sp₂ : ℕ} {ps₁ ps₂ : List ℕ}
    (hlen : ps₁.length = ps₂.length)
    (hb1 : ∀ x ∈ ps₁, x < 8) (hb2 : ∀ x ∈ ps₂, x < 8)
    (heq : key sp₁ ps₁ = key sp₂ ps₂) :
    sp₁ = sp₂ ∧ ps₁.Perm ps₂ := by
  unfold key at heq
  have hp1 := foldr_insertPage_perm ps₁
  have hp2 := foldr_insertPage_perm ps₂
  obtain ⟨hsp, hsort⟩ := key_injective (n := ps₁.length)
    hp1.length_eq (hp2.length_eq.trans hlen.symm)
    (fun x hx => hb1 x (hp1.subset hx)) (fun x hx => hb2 x (hp2.subset hx))
    (foldr_insertPage_pairwise ps₁) (foldr_insertPage_pairwise ps₂) heq
  exact ⟨hsp, hp1.symm.trans (hsort ▸ hp2)⟩

/-- Reconstruct a mask `< 2^l.width` from its spine mask and page masks. -/
def buildMask (l : CopyLayout) (sp : ℕ) (pages : List ℕ) : ℕ :=
  sp ||| ((List.range pages.length).foldl
    (fun acc j => acc ||| (pages[j]! <<< (l.spine.length + l.page.length * j))) 0)

theorem mask_eq_of_spine_and_pages (l : CopyLayout) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < 2 ^ l.width) (hm₂ : m₂ < 2 ^ l.width)
    (hsp : l.spineMask m₁ = l.spineMask m₂)
    (hpg : l.pageMasks m₁ = l.pageMasks m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hlt : k < l.width
  · by_cases hs : k < l.spine.length
    · rw [← spineMask_testBit l m₁ hs, ← spineMask_testBit l m₂ hs, hsp]
    · have hp : 0 < l.page.length := by
        unfold CopyLayout.width at hlt
        by_contra h0; have hp0 : l.page.length = 0 := by omega
        simp [hp0] at hlt; omega
      set rem := k - l.spine.length
      set j := rem / l.page.length
      set r := rem % l.page.length
      have hj : j < l.copies := by
        unfold CopyLayout.width at hlt
        have hrem : rem < l.page.length * l.copies := by omega
        exact Nat.div_lt_of_lt_mul hrem
      have hr : r < l.page.length := Nat.mod_lt rem hp
      have hk_eq : k = l.spine.length + l.page.length * j + r := by
        have hdm : l.page.length * j + r = rem := Nat.div_add_mod rem l.page.length; omega
      rw [hk_eq, ← pageMask_testBit l m₁ hj hr, ← pageMask_testBit l m₂ hj hr]
      have hlen1 : j < (l.pageMasks m₁).length := by simp [CopyLayout.pageMasks, hj]
      have hlen2 : j < (l.pageMasks m₂).length := by simp [CopyLayout.pageMasks, hj]
      have hjeq : (l.pageMasks m₁)[j]'hlen1 = (l.pageMasks m₂)[j]'hlen2 := by
        congr 1
      rw [hjeq]
  · have h1 : m₁.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : m₂.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
