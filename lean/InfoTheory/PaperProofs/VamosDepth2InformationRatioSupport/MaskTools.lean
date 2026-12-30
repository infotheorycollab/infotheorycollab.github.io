import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.VamosSymmetries

/-! Mask reconstruction, bounds on parent masks, and averaging rules used in the
symmetrization of the coupled copy extensions. -/

open InfoTheory
open InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

/-- Any permutation of two lists of length `n` is realized by a permutation of positions. -/
theorem list_perm_exists_equiv {α : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    ∃ σ : Equiv.Perm (Fin L₁.length), ∀ j : Fin L₁.length,
      L₁[j.val] = L₂[(σ j).val]'(h.length_eq ▸ (σ j).isLt) := by
  induction h with
  | nil => exact ⟨1, fun j => j.elim0⟩
  | @cons x l₁ l₂ h' ih =>
    obtain ⟨σ, hσ⟩ := ih
    let σ' : Equiv.Perm (Fin (l₁.length + 1)) :=
      { toFun := fun i => Fin.cases 0 (fun k => (σ k).succ) i
        invFun := fun i => Fin.cases 0 (fun k => (σ.symm k).succ) i
        left_inv := fun i => by cases i using Fin.cases <;> simp
        right_inv := fun i => by cases i using Fin.cases <;> simp }
    refine ⟨σ', fun j => ?_⟩
    cases j using Fin.cases with
    | zero => rfl
    | succ k => simpa [σ'] using hσ k
  | @swap x y l =>
    refine ⟨Equiv.swap ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩, fun j => ?_⟩
    rcases j with ⟨_ | _ | k, hk⟩
    · simp
    · simp
    · have hfix : Equiv.swap (⟨0, Nat.succ_pos _⟩ : Fin (y :: x :: l).length)
          ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      simp only [hfix]
      rfl
  | @trans l₁ l₂ l₃ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁
    obtain ⟨σ₂, hσ₂⟩ := ih₂
    let e : Fin l₁.length ≃ Fin l₂.length := finCongr h₁.length_eq
    refine ⟨σ₁.trans (e.trans (σ₂.trans e.symm)), fun j => ?_⟩
    rw [hσ₁ j]
    simpa [e] using hσ₂ (e (σ₁ j))

theorem pages_perm_exists_equiv {n : ℕ} {L₁ L₂ : List ℕ} (h₁ : L₁.length = n)
    (h₂ : L₂.length = n) (h : L₁.Perm L₂) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n,
      L₁[j.val]'(by rw [h₁]; exact j.isLt) = L₂[(σ j).val]'(by rw [h₂]; exact (σ j).isLt) := by
  subst h₁
  exact list_perm_exists_equiv h

theorem pageMasks_length (l : CopyLayout) (m : ℕ) : (l.pageMasks m).length = l.copies := by
  simp [CopyLayout.pageMasks]

theorem pageMasks_lt {l : CopyLayout} {m x : ℕ} (hx : x ∈ l.pageMasks m) :
    x < 2 ^ l.page.length := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

theorem spineMask_lt (l : CopyLayout) (m : ℕ) : l.spineMask m < 2 ^ l.spine.length := by
  unfold CopyLayout.spineMask
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

theorem testBit_false_of_lt {x n b : ℕ} (hx : x < 2 ^ n) (hb : n ≤ b) : x.testBit b = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hb))

/-- Reconstruct a mask with prescribed spine and page masks. -/
theorem exists_mask_of_spine_pages (l : CopyLayout) (sp : ℕ) (pages : List ℕ)
    (hsp : sp < 2 ^ l.spine.length) (hlen : pages.length = l.copies)
    (hpg : ∀ x ∈ pages, x < 2 ^ l.page.length) :
    ∃ m < 2 ^ l.width, l.spineMask m = sp ∧ l.pageMasks m = pages := by
  let fold : ℕ → ℕ := fun k =>
    (List.range k).foldl (fun acc j => acc ||| (pages[j]! <<< (l.spine.length + l.page.length * j))) 0
  have hsucc (k : ℕ) :
      fold (k + 1) = fold k ||| (pages[k]! <<< (l.spine.length + l.page.length * k)) := by
    simp [fold, List.range_succ]
  have hpk (k : ℕ) (hk : k < l.copies) : pages[k]! < 2 ^ l.page.length := by
    have hkl : k < pages.length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
    exact hpg pages[k] (List.getElem_mem hkl)
  have hfold : ∀ k ≤ l.copies, ∀ b, (fold k).testBit b = true ↔
      ∃ j < k, l.spine.length + l.page.length * j ≤ b ∧
        b < l.spine.length + l.page.length * j + l.page.length ∧
        pages[j]!.testBit (b - (l.spine.length + l.page.length * j)) = true := by
    intro k hk
    induction k with
    | zero => intro b; simp [fold]
    | succ k ih =>
      intro b
      rw [hsucc, Nat.testBit_or, Bool.or_eq_true, ih (by omega), Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, h⟩ | ⟨hge, hbit⟩)
        · exact ⟨j, by omega, h⟩
        · refine ⟨k, by omega, hge, ?_, hbit⟩
          by_contra hnot
          rw [testBit_false_of_lt (hpk k (by omega)) (by omega)] at hbit
          exact Bool.false_ne_true hbit
      · rintro ⟨j, hj, hlo, hhi, hbit⟩
        by_cases hjk : j < k
        · exact Or.inl ⟨j, hjk, hlo, hhi, hbit⟩
        · obtain rfl : j = k := by omega
          exact Or.inr ⟨hlo, hbit⟩
  have hfold_lt : fold l.copies < 2 ^ l.width := by
    apply Nat.lt_pow_two_of_testBit
    intro b hb
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨j, hj, _, hhi, _⟩ := (hfold l.copies le_rfl b).mp ht
    have := Nat.mul_le_mul_left l.page.length (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at this
    unfold CopyLayout.width at hb
    omega
  refine ⟨sp ||| fold l.copies, ?_, ?_, ?_⟩
  · refine Nat.or_lt_two_pow (lt_of_lt_of_le hsp (Nat.pow_le_pow_right (by omega) ?_)) hfold_lt
    unfold CopyLayout.width
    omega
  · apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < l.spine.length
    · have hf : (fold l.copies).testBit b = false := by
        rw [Bool.eq_false_iff]
        intro ht
        obtain ⟨j, _, hlo, _⟩ := (hfold l.copies le_rfl b).mp ht
        omega
      rw [spineMask_testBit l _ hb, Nat.testBit_or, hf, Bool.or_false]
    · rw [spineMask_testBit_ge l _ (by omega), testBit_false_of_lt hsp (by omega)]
  · apply List.ext_getElem (by rw [pageMasks_length, hlen])
    intro j hj1 hj2
    have hjc : j < l.copies := by simpa [pageMasks_length] using hj1
    have hget : pages[j]! = pages[j] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < l.page.length
    · rw [pageMask_testBit l _ hjc hr, Nat.testBit_or, testBit_false_of_lt hsp (by omega),
        Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      rw [hfold l.copies le_rfl]
      constructor
      · rintro ⟨j', hj', hlo, hhi, hbit⟩
        have hjj : j = j' := by
          rcases Nat.lt_trichotomy j j' with h | h | h
          · have := Nat.mul_le_mul_left l.page.length (Nat.succ_le_of_lt h)
            rw [Nat.mul_succ] at this; omega
          · exact h
          · have := Nat.mul_le_mul_left l.page.length (Nat.succ_le_of_lt h)
            rw [Nat.mul_succ] at this; omega
        subst hjj
        rw [show l.spine.length + l.page.length * j + r - (l.spine.length + l.page.length * j) = r by
          omega, hget] at hbit
        exact hbit
      · intro hbit
        refine ⟨j, hjc, by omega, by omega, ?_⟩
        rw [show l.spine.length + l.page.length * j + r - (l.spine.length + l.page.length * j) = r by
          omega, hget]
        exact hbit
    · rw [testBit_false_of_lt (pageMasks_lt (List.getElem_mem hj1)) (by omega),
        testBit_false_of_lt (hpg _ (List.getElem_mem hj2)) (by omega)]

theorem selected_lt {atoms : List ℕ} {n : ℕ} (h : ∀ a ∈ atoms, a < 2 ^ n) (m : ℕ) :
    selected atoms m < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  rw [Bool.eq_false_iff]
  intro ht
  obtain ⟨i, hi, _, h2⟩ := (selected_testBit atoms m b).mp ht
  rw [testBit_false_of_lt (h _ (List.getElem_mem hi)) hb] at h2
  exact Bool.false_ne_true h2

theorem toParent_lt {l : CopyLayout} {n : ℕ} (hs : ∀ a ∈ l.spine, a < 2 ^ n)
    (hp : ∀ a ∈ l.page, a < 2 ^ n) (sp pg : ℕ) : l.toParent sp pg < 2 ^ n :=
  Nat.or_lt_two_pow (selected_lt hs sp) (selected_lt hp pg)

/-- The identity list acts as the identity on masks. -/
theorem permute_range {n x : ℕ} (hx : x < 2 ^ n) : permute (List.range n) x = x := by
  apply Nat.eq_of_testBit_eq
  intro b
  apply Bool.eq_iff_iff.mpr
  rw [permute_testBit]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [List.getElem_range] at h2
    subst h2
    exact h1
  · intro h1
    have hb : b < n := by
      by_contra hb
      rw [testBit_false_of_lt hx (by omega)] at h1
      exact Bool.false_ne_true h1
    exact ⟨b, by simpa using hb, h1, by simp⟩

theorem permMask_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ) : permMask σ x < 2 ^ n := by
  unfold permMask
  suffices ∀ (L : List ℕ) (acc : ℕ), acc < 2 ^ n →
      L.foldl (fun s r => s ||| if h : r < n then 2 ^ (σ ⟨r, h⟩).val else 0) acc < 2 ^ n from
    this _ 0 (by positivity)
  intro L
  induction L with
  | nil => intro acc h; exact h
  | cons a t ih =>
    intro acc h
    rw [List.foldl_cons]
    refine ih _ (Nat.or_lt_two_pow h ?_)
    split
    · exact Nat.pow_lt_pow_right (by omega) (σ _).isLt
    · positivity

theorem permMask_one {n x : ℕ} (hx : x < 2 ^ n) : permMask (1 : Equiv.Perm (Fin n)) x = x := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < n
  · exact permMask_testBit (1 : Equiv.Perm (Fin n)) x ⟨b, hb⟩
  · rw [testBit_false_of_lt (permMask_lt _ x) (by omega), testBit_false_of_lt hx (by omega)]

theorem headD_nonemptyPages_lt (l : CopyLayout) (m : ℕ) :
    (nonemptyPages l m).headD 0 < 2 ^ l.page.length := by
  unfold nonemptyPages
  cases h : (l.pageMasks m).filter (· != 0) with
  | nil => simp
  | cons a t =>
    have ha : a ∈ (l.pageMasks m).filter (· != 0) := by rw [h]; exact List.mem_cons_self ..
    exact pageMasks_lt (List.mem_filter.mp ha).1

/-- The nonempty page masks, listed by the labels of the pages that carry them. -/
theorem active_sum (l : CopyLayout) (m : ℕ) (f g : ℕ → ℝ)
    (h : ∀ j (hj : j < l.copies), g j = f ((l.pageMasks m)[j]'(by rw [pageMasks_length]; exact hj))) :
    (((List.range l.copies).filter fun j => ((l.pageMasks m)[j]! != 0)).map g).sum =
      ((nonemptyPages l m).map f).sum := by
  have hget (j : ℕ) (hj : j < l.copies) :
      (l.pageMasks m)[j]! = (l.pageMasks m)[j]'(by rw [pageMasks_length]; exact hj) := by
    rw [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [pageMasks_length]; exact hj)]; rfl
  have hpm : l.pageMasks m = (List.range l.copies).map fun j => (l.pageMasks m)[j]! := by
    apply List.ext_getElem (by simp [pageMasks_length])
    intro j h1 h2
    have hj : j < l.copies := by simpa [pageMasks_length] using h1
    simp only [List.getElem_map, List.getElem_range]
    exact (hget j hj).symm
  have hne : nonemptyPages l m = ((List.range l.copies).filter fun j =>
      ((l.pageMasks m)[j]! != 0)).map fun j => (l.pageMasks m)[j]! := by
    unfold nonemptyPages
    conv_lhs => rw [hpm, List.filter_map]
    rfl
  rw [hne, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' : j < l.copies := List.mem_range.mp (List.mem_filter.mp hj).1
  rw [h j hj', Function.comp_apply, hget j hj']

theorem page_length (c : Case) {b : Block} (hb : b ≠ .base) : (c.layout b).page.length = 3 := by
  cases b with
  | base => exact absurd rfl hb
  | depthOne => cases c <;> rfl
  | first => cases c <;> rfl
  | second => rfl

theorem pageMasks_lt_eight (c : Case) {b : Block} (hb : b ≠ .base) (m : ℕ) :
    ∀ x ∈ (c.layout b).pageMasks m, x < 8 := by
  intro x hx
  have h := pageMasks_lt hx
  rw [page_length c hb] at h
  exact h

/-- The mask `m'` is obtained from `m` by acting on the spine by `s` and on each page by `t`. -/
def ActsOn (l : CopyLayout) (s t : List ℕ) (m m' : ℕ) : Prop :=
  l.spineMask m' = permute s (l.spineMask m) ∧ l.pageMasks m' = (l.pageMasks m).map (permute t)

theorem ActsOn.page {l : CopyLayout} {s t : List ℕ} {m m' : ℕ} (h : ActsOn l s t m m')
    (j : Fin l.copies) :
    (l.pageMasks m')[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) =
      permute t ((l.pageMasks m)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt])) := by
  simp [h.2]

theorem exists_actsOn (l : CopyLayout) {s t : List ℕ} (hs : isPermList l.spine.length s = true)
    (ht : isPermList l.page.length t = true) (m : ℕ) : ∃ m' < 2 ^ l.width, ActsOn l s t m m' := by
  obtain ⟨m', hm', h1, h2⟩ := exists_mask_of_spine_pages l (permute s (l.spineMask m))
    ((l.pageMasks m).map (permute t)) (permute_lt_two_pow hs _)
    (by rw [List.length_map, pageMasks_length]) (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact permute_lt_two_pow ht y)
  exact ⟨m', hm', h1, h2⟩

/-! ### Averaging over the dealer stabilizer -/

theorem dealer_cases (c : Case) : c.dealer = 0 ∨ c.dealer = 4 := by
  cases c <;> simp [Case.dealer]

theorem avgStab_mul {e : ℕ} (a : ℝ) (f : List ℕ → ℝ) :
    a * avgStab e f = avgStab e (fun p => a * f p) := by
  unfold avgStab
  rw [← mul_div_assoc, List.sum_map_mul_left]

theorem avgStab_div {e : ℕ} (f : List ℕ → ℝ) (a : ℝ) :
    avgStab e (fun p => f p / a) = avgStab e f / a := by
  rw [div_eq_inv_mul, avgStab_mul]
  simp only [div_eq_inv_mul]

theorem avgStab_list_sum {e : ℕ} (he : e = 0 ∨ e = 4) (L : List ℕ) (F : ℕ → List ℕ → ℝ) :
    (L.map fun x => avgStab e (F x)).sum = avgStab e (fun p => (L.map fun x => F x p).sum) := by
  induction L with
  | nil => simp [avgStab_const he 0]
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, ← avgStab_add]

theorem stabilizer_perm {e : ℕ} {p : List ℕ} (hp : p ∈ stabilizer e) : isPermList 8 p = true :=
  mem_pairPermutations_isPerm (List.mem_filter.mp hp).1

theorem stabilizer_comp_mem {e : ℕ} (he : e = 0 ∨ e = 4) {p q : List ℕ} (hp : p ∈ stabilizer e)
    (hq : q ∈ stabilizer e) : compPermList p q ∈ stabilizer e := by
  have hg : stabIsGroup e = true := by
    rcases he with rfl | rfl
    · exact stabilizer_group_valid.1
    · exact stabilizer_group_valid.2
  have hp' := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg).2 p hp)).2
  simpa [List.contains_iff_mem] using List.all_eq_true.mp hp' q hq

/-- Relabeling by a further stabilizer element does not change a stabilizer average. -/
theorem avgStab_shift {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {q : List ℕ}
    (hq : q ∈ stabilizer c.dealer) (hqp : isPermList 8 q = true)
    (F : ProbDist (Fin 8 → Fin k) → ℝ) :
    avgStab c.dealer (fun p => F (relabelDist (listToPerm q hqp) (relabelByList p P))) =
      avgStab c.dealer (fun p => F (relabelByList p P)) := by
  rw [← avgStab_comp_right (dealer_cases c) hq (fun p => F (relabelByList p P))]
  apply avgStab_congr
  intro p hp
  have hp' := stabilizer_perm hp
  have hpq := stabilizer_perm (stabilizer_comp_mem (dealer_cases c) hp hq)
  simp only [relabelByList, dite_eq_left hp', dite_eq_left hpq]
  rw [relabelDist_comp hp' hqp hpq]

/-- An induced list gives the action on the atoms of a layout. -/
theorem induced_perm {p atoms s : List ℕ} (h : induced p atoms = some s)
    (hs : isPermList atoms.length s = true) (i : Fin atoms.length) :
    atoms[(listToPerm s hs i).val]'(listToPerm s hs i).isLt = permute p atoms[i.val] := by
  obtain ⟨_, hspec⟩ := induced_spec h
  obtain ⟨_, hval⟩ := hspec i.val i.isLt
  simpa [listToPerm_apply] using hval

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
