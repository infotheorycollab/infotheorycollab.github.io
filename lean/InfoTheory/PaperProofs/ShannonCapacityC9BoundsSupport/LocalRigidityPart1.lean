import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.NearMaxClassification
import Mathlib.Tactic

/-!
# Local Rigidity Part 1: Line-Discharging (Lemma 3) and Distinct-Anchor Clique Cover (Lemma 4)

Formalizes:
* Product-code setup in `C_9^{⊠ 3k}` (`k ≥ 1`) with neighborhood factorization `|N_Q(w)| ≥ 3^|I(w)|`.
* Lemma 3 (`lem:line-discharging`):
  - `line_slice_le_eight`: `3 * |L ∩ D₂| ≤ |D₂|` and `|L ∩ D₂| ≤ 8` on every combinatorial line `L`.
  - `line_discharging`: `3 * |D₂| + 8 * |X₁| ≤ 8 * |D|` (i.e. `|D| - |X₁| ≥ (3/8)|D₂|`).
* Lemma 4 (`lem:dacc`):
  - `DACCProperty`: the 18,823-mask distinct-anchor clique cover + 4-mask rigidity certificate.
  - `bBound`: Table 3 single-group upper bound `b(s)`.
  - `single_two_block_group_bound`: for any nonempty 2-block group `K` with `s = |D(K)| ≤ 26`,
    `s ∈ {9} ∪ [12, 26]` and `|K| ≤ b(s)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidityPart1

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.PlaneGeometry
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.SliceStability
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.NearMaxClassification

/-! ## Product-Code Setup in `C_9^{⊠ 3k}` -/

/-- Vertex type of `(C_9^{⊠ 3})^{⊠ k}`. -/
abbrev Vk (k : ℕ) := Fin k → V3

/-- The `k`-block graph `(C_9^{⊠ 3})^{⊠ k}`. -/
abbrev Gk (k : ℕ) : SimpleGraph (Vk k) := strongPower G3 k

/-- Standard product code `Q = P^k`. -/
def Qstd (k : ℕ) : Finset (Vk k) :=
  Finset.univ.filter fun u => ∀ r : Fin k, u r ∈ P3

lemma mem_Qstd {k : ℕ} {u : Vk k} : u ∈ Qstd k ↔ ∀ r : Fin k, u r ∈ P3 := by
  simp [Qstd]

theorem Qstd_card (k : ℕ) : (Qstd k).card = 81 ^ k := by
  have hEq : Qstd k = Fintype.piFinset (fun _ : Fin k => P3) := by
    ext u; simp [Qstd, Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset]
  simp [P3, plane_card]

theorem Qstd_isIndepSet (k : ℕ) : IsIndepSet (Gk k) (Qstd k) := by
  intro u hu v hv ⟨hne, hconf⟩
  rw [mem_Qstd] at hu hv
  apply hne
  funext r
  rcases hconf r with heq | hadj
  · exact heq
  · exact False.elim (plane_isIndepSet (by unfold isPlaneSlope; decide) (u r) (hu r) (v r) (hv r) hadj)

/-- Outside-block index set `I(w) = {r : w r ∉ P}`. -/
def outBlocks {k : ℕ} (w : Vk k) : Finset (Fin k) :=
  Finset.univ.filter fun r => w r ∉ P3

/-- `Q`-neighborhood of a single vertex `w`. -/
def nbrQ {k : ℕ} (w : Vk k) : Finset (Vk k) :=
  (Qstd k).filter fun u => u = w ∨ (Gk k).Adj u w

/-- `Q`-neighborhood of a set of vertices `X`. -/
def nbrQSet {k : ℕ} (X : Finset (Vk k)) : Finset (Vk k) :=
  X.biUnion nbrQ

/-- Confusability in `Gk k` is coordinatewise `conf3`. -/
lemma conf_Gk_iff {k : ℕ} {u v : Vk k} :
    (u = v ∨ (Gk k).Adj u v) ↔ ∀ r : Fin k, conf3 (u r) (v r) := by
  constructor
  · rintro (rfl | ⟨_, h⟩) r
    · exact conf3_refl _
    · exact h r
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr ⟨huv, h⟩

/-- Factorization of `N_Q(w)` across blocks. -/
lemma mem_nbrQ_iff {k : ℕ} {u w : Vk k} :
    u ∈ nbrQ w ↔ ∀ r : Fin k, if w r ∈ P3 then u r = w r else u r ∈ planeNbr3 (w r) := by
  simp only [nbrQ, Finset.mem_filter, mem_Qstd, conf_Gk_iff]
  constructor
  · rintro ⟨huP, hconf⟩ r
    split_ifs with hwr
    · rcases hconf r with heq | hadj
      · exact heq
      · exact False.elim (plane_isIndepSet (by unfold isPlaneSlope; decide) (u r) (huP r) (w r) hwr hadj)
    · exact Finset.mem_filter.mpr ⟨huP r, hconf r⟩
  · intro h
    refine ⟨fun r => ?_, fun r => ?_⟩
    · have hr := h r
      split_ifs at hr with hwr
      · exact hr ▸ hwr
      · exact (Finset.mem_filter.mp hr).1
    · have hr := h r
      split_ifs at hr with hwr
      · exact hr ▸ conf3_refl _
      · exact (Finset.mem_filter.mp hr).2

/-- Every vertex `w` satisfies `|N_Q(w)| = ∏_{r ∈ I(w)} |N_P(w_r)| ≥ 3^|I(w)|`. -/
theorem nbrQ_card_ge_three_pow {k : ℕ} (w : Vk k) :
    3 ^ (outBlocks w).card ≤ (nbrQ w).card := by
  let fiber : Fin k → Finset V3 := fun r =>
    if w r ∈ P3 then {w r} else planeNbr3 (w r)
  have hEq : nbrQ w = Fintype.piFinset fiber := by
    ext u
    rw [mem_nbrQ_iff, Fintype.mem_piFinset]
    refine forall_congr' fun r => ?_
    dsimp [fiber]
    split_ifs <;> simp
  rw [hEq, Fintype.card_piFinset]
  have hsplit : ∏ r : Fin k, (fiber r).card =
      (∏ r ∈ outBlocks w, (fiber r).card) * (∏ r ∈ Finset.univ \ outBlocks w, (fiber r).card) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [hsplit]
  have h1 : ∏ r ∈ Finset.univ \ outBlocks w, (fiber r).card = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    simp only [outBlocks, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_not] at hr
    simp [fiber, hr]
  rw [h1, mul_one]
  calc 3 ^ (outBlocks w).card
      = ∏ _r ∈ outBlocks w, 3 := by simp
    _ ≤ ∏ r ∈ outBlocks w, (fiber r).card := by
        refine Finset.prod_le_prod' fun r hr => ?_
        have hr' : w r ∉ P3 := (Finset.mem_filter.mp hr).2
        dsimp only [fiber]
        rw [if_neg hr', syndrome_degree_law hr']
        split_ifs <;> omega

/-- If `S` is independent in `Gk k`, then `nbrQSet (S \ Qstd k) ⊆ Qstd k \ S`. -/
lemma nbrQSet_subset_deleted {k : ℕ} {S : Finset (Vk k)} (hS : IsIndepSet (Gk k) S) :
    nbrQSet (S \ Qstd k) ⊆ Qstd k \ S := by
  intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨w, hw, huw⟩
  rw [Finset.mem_sdiff] at hw ⊢
  rw [nbrQ, Finset.mem_filter] at huw
  refine ⟨huw.1, fun huS => ?_⟩
  rcases huw.2 with rfl | hadj
  · exact hw.2 huw.1
  · exact hS u huS w hw.1 hadj

/-- Under `|Q \ S| ≤ 26`, every `w ∈ S \ Q` has `|I(w)| ∈ {1, 2}`. -/
lemma outBlocks_card_one_or_two {k : ℕ} {S : Finset (Vk k)}
    (hS : IsIndepSet (Gk k) S) (hD : (Qstd k \ S).card ≤ 26)
    {w : Vk k} (hw : w ∈ S \ Qstd k) :
    (outBlocks w).card = 1 ∨ (outBlocks w).card = 2 := by
  have hsub : nbrQ w ⊆ Qstd k \ S :=
    (Finset.subset_biUnion_of_mem nbrQ hw).trans (nbrQSet_subset_deleted hS)
  have hle : 3 ^ (outBlocks w).card ≤ 26 :=
    (nbrQ_card_ge_three_pow w).trans ((Finset.card_le_card hsub).trans hD)
  have hpos : 1 ≤ (outBlocks w).card := by
    by_contra h0
    have hemp : outBlocks w = ∅ := Finset.card_eq_zero.mp (by omega)
    have hwQ : w ∈ Qstd k := by
      rw [mem_Qstd]; intro r; by_contra hr
      have : r ∈ outBlocks w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [hemp] at this; exact Finset.notMem_empty r this
    exact (Finset.mem_sdiff.mp hw).2 hwQ
  have hlt3 : (outBlocks w).card < 3 := by
    by_contra hge
    have : 27 ≤ 3 ^ (outBlocks w).card := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (outBlocks w).card := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

/-- 1-block outsiders `X₁` and 2-block outsiders `X₂`. -/
def X1Set {k : ℕ} (S : Finset (Vk k)) : Finset (Vk k) :=
  (S \ Qstd k).filter fun w => (outBlocks w).card = 1

def X2Set {k : ℕ} (S : Finset (Vk k)) : Finset (Vk k) :=
  (S \ Qstd k).filter fun w => (outBlocks w).card = 2

def D1Set {k : ℕ} (S : Finset (Vk k)) : Finset (Vk k) := nbrQSet (X1Set S)
def D2Set {k : ℕ} (S : Finset (Vk k)) : Finset (Vk k) := nbrQSet (X2Set S)

/-! ## Lemma 3: Line-Slice and Line-Discharging Lemmas -/

/-- Combinatorial line along block `i` with fixed coordinates `c` on all blocks `r ≠ i`. -/
def combLine {k : ℕ} (i : Fin k) (c : Vk k) : Finset (Vk k) :=
  (Qstd k).filter fun u => ∀ r : Fin k, r ≠ i → u r = c r

/-- Lemma 3(1) (Line-Slice Lemma): for any set `T ⊆ X₂` (in particular `T = X₂`),
    every combinatorial line `L` satisfies `3 * |L ∩ N_Q(T)| ≤ |N_Q(T)|`. -/
theorem line_slice_le_third {k : ℕ} (T : Finset (Vk k))
    (hT : ∀ w ∈ T, (outBlocks w).card = 2) (i : Fin k) (c : Vk k) :
    3 * (combLine i c ∩ nbrQSet T).card ≤ (nbrQSet T).card := by
  classical
  let A := combLine i c ∩ nbrQSet T
  -- Helper: for every `u ∈ A`, there exist `w ∈ T` and `j ∈ outBlocks w` with `u ∈ nbrQ w` and `j ≠ i`.
  have hex_wj : ∀ u ∈ A, ∃ (w : Vk k) (j : Fin k), w ∈ T ∧ u ∈ nbrQ w ∧ j ∈ outBlocks w ∧ j ≠ i := by
    intro u hu
    rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hu).2 with ⟨w, hwT, huw⟩
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (hT w hwT)
    by_cases hai : a = i
    · exact ⟨w, b, hwT, huw, heq ▸ by simp, fun hbi => hab (hai.trans hbi.symm)⟩
    · exact ⟨w, a, hwT, huw, heq ▸ by simp, hai⟩
  let wOf (u : Vk k) : Vk k := if hu : u ∈ A then (hex_wj u hu).choose else c
  let jOf (u : Vk k) : Fin k := if hu : u ∈ A then (hex_wj u hu).choose_spec.choose else i
  have hwj_spec : ∀ u (hu : u ∈ A),
      wOf u ∈ T ∧ u ∈ nbrQ (wOf u) ∧ jOf u ∈ outBlocks (wOf u) ∧ jOf u ≠ i := fun u hu => by
    dsimp only [wOf, jOf]
    rw [dif_pos hu, dif_pos hu]
    exact (hex_wj u hu).choose_spec.choose_spec
  let fiberOf (u : Vk k) : Finset (Vk k) :=
    (planeNbr3 (wOf u (jOf u))).image fun x => Function.update u (jOf u) x
  have hsub : A.biUnion fiberOf ⊆ nbrQSet T := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨u, huA, hvf⟩
    rcases Finset.mem_image.mp hvf with ⟨x, hx, rfl⟩
    obtain ⟨hwT, huw, hjout, _⟩ := hwj_spec u huA
    refine Finset.mem_biUnion.mpr ⟨wOf u, hwT, ?_⟩
    rw [mem_nbrQ_iff] at huw ⊢
    intro r
    by_cases hrj : r = jOf u
    · rw [hrj]
      have hnotP : wOf u (jOf u) ∉ P3 := (Finset.mem_filter.mp hjout).2
      rw [if_neg hnotP, Function.update_self]
      exact hx
    · rw [Function.update_of_ne hrj]
      exact huw r
  have hdisj : Set.PairwiseDisjoint (↑A : Set (Vk k)) fiberOf := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
    rcases Finset.mem_image.mp hv₁ with ⟨x₁, _, hx₁⟩
    rcases Finset.mem_image.mp hv₂ with ⟨x₂, _, hx₂⟩
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₂).1).2
    have hji1 : i ≠ jOf u₁ := (hwj_spec u₁ hu₁).2.2.2.symm
    have hji2 : i ≠ jOf u₂ := (hwj_spec u₂ hu₂).2.2.2.symm
    have hvi1 : v i = u₁ i := by rw [← hx₁, Function.update_of_ne hji1]
    have hvi2 : v i = u₂ i := by rw [← hx₂, Function.update_of_ne hji2]
    funext r
    by_cases hri : r = i
    · subst hri; exact hvi1.symm.trans hvi2
    · exact (h1 r hri).trans (h2 r hri).symm
  have hcard3 : ∀ u ∈ A, 3 ≤ (fiberOf u).card := by
    intro u huA
    have hinj : Function.Injective (fun x => Function.update u (jOf u) x) :=
      fun x₁ x₂ h => by simpa using congrFun h (jOf u)
    rw [Finset.card_image_of_injective _ hinj]
    have hnotP : wOf u (jOf u) ∉ P3 := (Finset.mem_filter.mp (hwj_spec u huA).2.2.1).2
    rw [syndrome_degree_law hnotP]
    split_ifs <;> omega
  calc 3 * A.card = ∑ _u ∈ A, 3 := by simp [mul_comm]
    _ ≤ ∑ u ∈ A, (fiberOf u).card := Finset.sum_le_sum hcard3
    _ = (A.biUnion fiberOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (nbrQSet T).card := Finset.card_le_card hsub

/-- Lemma 3(1) corollary: under `|D| ≤ 26`, `|L ∩ D₂| ≤ |D₂| / 3 ≤ 8`. -/
theorem line_slice_le_eight {k : ℕ} {S : Finset (Vk k)}
    (hS : IsIndepSet (Gk k) S) (hD : (Qstd k \ S).card ≤ 26)
    (i : Fin k) (c : Vk k) :
    (combLine i c ∩ D2Set S).card ≤ (D2Set S).card / 3 ∧
    (combLine i c ∩ D2Set S).card ≤ 8 := by
  have h3 := line_slice_le_third (X2Set S) (fun w hw => (Finset.mem_filter.mp hw).2) i c
  change 3 * (combLine i c ∩ D2Set S).card ≤ (D2Set S).card at h3
  have hD2_le : (D2Set S).card ≤ 26 := by
    have hsub : D2Set S ⊆ Qstd k \ S :=
      (Finset.biUnion_subset_biUnion_of_subset_left nbrQ (Finset.filter_subset _ _)).trans
        (nbrQSet_subset_deleted hS)
    exact (Finset.card_le_card hsub).trans hD
  exact ⟨by omega, by omega⟩

/-- One-block group `G(i, c)`: all `w ∈ X₁(S)` whose unique outside block is `i`
    and whose coordinates on `r ≠ i` match `c`. -/
def oneBlockGroup {k : ℕ} (S : Finset (Vk k)) (i : Fin k) (c : Vk k) : Finset (Vk k) :=
  (X1Set S).filter fun w => outBlocks w = {i} ∧ ∀ r : Fin k, r ≠ i → w r = c r

/-- Pairwise disjointness of `N_Q(G(i₁, c₁))` and `N_Q(G(i₂, c₂))` for distinct one-block groups. -/
lemma oneBlockGroup_nbr_disjoint {k : ℕ} {S : Finset (Vk k)} (hS : IsIndepSet (Gk k) S)
    {i₁ i₂ : Fin k} {c₁ c₂ : Vk k}
    (hne : (i₁ ≠ i₂) ∨ ∃ r : Fin k, r ≠ i₁ ∧ c₁ r ≠ c₂ r) :
    Disjoint (nbrQSet (oneBlockGroup S i₁ c₁)) (nbrQSet (oneBlockGroup S i₂ c₂)) := by
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
  rcases Finset.mem_biUnion.mp hu₁ with ⟨w₁, hw₁, huw₁⟩
  rcases Finset.mem_biUnion.mp hu₂ with ⟨w₂, hw₂, huw₂⟩
  rw [oneBlockGroup, Finset.mem_filter] at hw₁ hw₂
  rw [mem_nbrQ_iff] at huw₁ huw₂
  have hw₁S : w₁ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₁.1).1).1
  have hw₂S : w₂ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₂.1).1).1
  rcases hne with hi | ⟨r, hri, hcr⟩
  · -- Distinct active blocks `i₁ ≠ i₂`: `w₁` and `w₂` are confusable in every block!
    have hw_ne : w₁ ≠ w₂ := by
      intro heq
      have h1 : i₁ ∈ outBlocks w₁ := hw₁.2.1 ▸ Finset.mem_singleton_self i₁
      have h2 : i₁ ∈ outBlocks w₂ := heq ▸ h1
      rw [hw₂.2.1, Finset.mem_singleton] at h2
      exact hi h2
    apply hS w₁ hw₁S w₂ hw₂S
    refine ⟨hw_ne, fun r => ?_⟩
    have h1 := huw₁ r
    have h2 := huw₂ r
    by_cases hr1 : r = i₁
    · subst hr1
      have hr1_mem : r ∈ outBlocks w₁ := hw₁.2.1.symm ▸ Finset.mem_singleton_self r
      have hr1_out : w₁ r ∉ P3 := (Finset.mem_filter.mp hr1_mem).2
      have hr2_in : w₂ r ∈ P3 := by
        by_contra h
        have : r ∈ outBlocks w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hw₂.2.1, Finset.mem_singleton] at this
        exact hi this
      rw [if_neg hr1_out] at h1
      rw [if_pos hr2_in] at h2
      have := (Finset.mem_filter.mp h1).2
      rw [h2] at this
      exact conf3_symm this
    · have hr1_in : w₁ r ∈ P3 := by
        by_contra h
        have : r ∈ outBlocks w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hw₁.2.1, Finset.mem_singleton] at this
        exact hr1 this
      rw [if_pos hr1_in] at h1
      by_cases hr2 : r = i₂
      · subst hr2
        have hr2_mem : r ∈ outBlocks w₂ := hw₂.2.1.symm ▸ Finset.mem_singleton_self r
        have hr2_out : w₂ r ∉ P3 := (Finset.mem_filter.mp hr2_mem).2
        rw [if_neg hr2_out] at h2
        have := (Finset.mem_filter.mp h2).2
        rw [h1] at this
        exact this
      · have hr2_in : w₂ r ∈ P3 := by
          by_contra h
          have : r ∈ outBlocks w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hw₂.2.1, Finset.mem_singleton] at this
          exact hr2 this
        rw [if_pos hr2_in] at h2
        rw [← h1, h2]
        exact conf3_refl _
  · -- Same active block `i₁ = i₂` (or we have `r ≠ i₁` with `c₁ r ≠ c₂ r`):
    by_cases hi : i₁ = i₂
    · subst hi
      have hr1_in : w₁ r ∈ P3 := by
        by_contra h
        have : r ∈ outBlocks w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hw₁.2.1, Finset.mem_singleton] at this
        exact hri this
      have hr2_in : w₂ r ∈ P3 := by
        by_contra h
        have : r ∈ outBlocks w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hw₂.2.1, Finset.mem_singleton] at this
        exact hri this
      have h1 := huw₁ r; rw [if_pos hr1_in] at h1
      have h2 := huw₂ r; rw [if_pos hr2_in] at h2
      exact hcr ((hw₁.2.2 r hri).symm.trans (h1.symm.trans (h2.trans (hw₂.2.2 r hri))))
    · -- Already handled by `i₁ ≠ i₂` case: just call recursively via `Or.inl hi`
      have hw_ne : w₁ ≠ w₂ := by
        intro heq
        have h1 : i₁ ∈ outBlocks w₁ := hw₁.2.1 ▸ Finset.mem_singleton_self i₁
        have h2 : i₁ ∈ outBlocks w₂ := heq ▸ h1
        rw [hw₂.2.1, Finset.mem_singleton] at h2
        exact hi h2
      apply hS w₁ hw₁S w₂ hw₂S
      refine ⟨hw_ne, fun m => ?_⟩
      have h1 := huw₁ m; have h2 := huw₂ m
      by_cases hm1 : m = i₁
      · subst hm1
        have hm1_mem : m ∈ outBlocks w₁ := hw₁.2.1.symm ▸ Finset.mem_singleton_self m
        have hm1_out : w₁ m ∉ P3 := (Finset.mem_filter.mp hm1_mem).2
        have hm2_in : w₂ m ∈ P3 := by
          by_contra h
          have : m ∈ outBlocks w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hw₂.2.1, Finset.mem_singleton] at this; exact hi this
        rw [if_neg hm1_out] at h1; rw [if_pos hm2_in] at h2
        have := (Finset.mem_filter.mp h1).2; rw [h2] at this; exact conf3_symm this
      · have hm1_in : w₁ m ∈ P3 := by
          by_contra h
          have : m ∈ outBlocks w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hw₁.2.1, Finset.mem_singleton] at this; exact hm1 this
        rw [if_pos hm1_in] at h1
        by_cases hm2 : m = i₂
        · subst hm2
          have hm2_mem : m ∈ outBlocks w₂ := hw₂.2.1.symm ▸ Finset.mem_singleton_self m
          have hm2_out : w₂ m ∉ P3 := (Finset.mem_filter.mp hm2_mem).2
          rw [if_neg hm2_out] at h2
          have := (Finset.mem_filter.mp h2).2; rw [h1] at this; exact this
        · have hm2_in : w₂ m ∈ P3 := by
            by_contra h
            have : m ∈ outBlocks w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hw₂.2.1, Finset.mem_singleton] at this; exact hm2 this
          rw [if_pos hm2_in] at h2; rw [← h1, h2]; exact conf3_refl _

/-- Key single-group discharging bound: for any nonempty one-block group `G` with `a = |G|`,
    `f = |N_Q(G)| ≤ 26`, `c = |N_Q(G) ∩ D₂| ≤ min f 8`, we have `8 * (c + a) ≤ 8 * f + 5 * c`. -/
lemma single_oneBlockGroup_discharge (hl : LeafOutsiderBounds) {a f c : ℕ}
    (ha_pos : 1 ≤ a) (hf26 : f ≤ 26) (hcf : c ≤ f) (hc8 : c ≤ 8)
    (ha_le : a ≤ a1 f) :
    8 * (c + a) ≤ 8 * f + 5 * c := by
  have hf3 : 3 ≤ f := by
    by_contra hlt
    have h0 : a1 f = 0 := by
      obtain ⟨h0, h1, h2, _⟩ := a1_exact_values hl
      have : f = 0 ∨ f = 1 ∨ f = 2 := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    omega
  have hdef2 : a + 2 ≤ f := by
    have := a1_linear_d_sub_2 hl hf3 (by omega)
    omega
  by_cases hc4 : c ≤ 4
  · omega
  · by_cases ha2 : a ≤ 2
    · omega
    · have hf5 : 5 ≤ f := by
        by_contra hlt
        have hle2 : a1 f ≤ 2 := by
          obtain ⟨_, _, _, h3, h4, _⟩ := a1_exact_values hl
          have : f = 3 ∨ f = 4 := by omega
          rcases this with rfl | rfl <;> omega
        omega
      have hdef3 : a + 3 ≤ f := by
        have := a1_linear_d_sub_3 hl hf5 (by omega)
        omega
      omega

/-- Every 1-block outsider group `oneBlockGroup S i c` has size `≤ a₁(|N_Q(group)|)`. -/
private lemma oneBlockGroup_card_le_a1 {k : ℕ} {S : Finset (Vk k)}
    (hS : IsIndepSet (Gk k) S) (i : Fin k) (c : Vk k) :
    (oneBlockGroup S i c).card ≤ a1 (nbrQSet (oneBlockGroup S i c)).card := by
  have hproj_inj : Set.InjOn (fun v : Vk k => v i) ((oneBlockGroup S i c : Finset (Vk k)) : Set (Vk k)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_coe, oneBlockGroup, Finset.mem_filter] at hv₁ hv₂
    funext r
    by_cases hri : r = i
    · subst hri; exact heq
    · exact (hv₁.2.2 r hri).trans (hv₂.2.2 r hri).symm
  have hY_card : ((oneBlockGroup S i c).image fun v => v i).card = (oneBlockGroup S i c).card :=
    Finset.card_image_of_injOn hproj_inj
  rw [← hY_card]
  refine card_le_a1 ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rw [oneBlockGroup, Finset.mem_filter] at hv
    have hi_mem : i ∈ outBlocks v := hv.2.1.symm ▸ Finset.mem_singleton_self i
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi_mem).2⟩
  · intro x₁ hx₁ x₂ hx₂ hadj
    rcases Finset.mem_image.mp hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨v₂, hv₂, rfl⟩
    rw [oneBlockGroup, Finset.mem_filter] at hv₁ hv₂
    have hv₁S : v₁ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₁.1).1).1
    have hv₂S : v₂ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₂.1).1).1
    apply hS v₁ hv₁S v₂ hv₂S
    refine ⟨fun heq => G3.irrefl (heq ▸ hadj), fun r => ?_⟩
    by_cases hri : r = i
    · subst hri; exact Or.inr hadj
    · rw [hv₁.2.2 r hri, hv₂.2.2 r hri]; exact conf3_refl _
  · have hlift_inj : Function.Injective (fun x : V3 => Function.update c i x) :=
      fun x₁ x₂ h => by simpa using congrFun h i
    rw [← Finset.card_image_of_injective (planeNbrSet3 ((oneBlockGroup S i c).image fun v => v i)) hlift_inj]
    refine Finset.card_le_card ?_
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_biUnion.mp hx with ⟨y, hy, hxy⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
    rw [oneBlockGroup, Finset.mem_filter] at hv
    rw [mem_nbrQ_iff]
    intro r
    by_cases hri : r = i
    · subst hri
      have hi_mem : r ∈ outBlocks v := hv.2.1.symm ▸ Finset.mem_singleton_self r
      have hi_out : v r ∉ P3 := (Finset.mem_filter.mp hi_mem).2
      rw [if_neg hi_out]; simpa using hxy
    · have hr_in : v r ∈ P3 := by
        by_contra h
        have : r ∈ outBlocks v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hv.2.1, Finset.mem_singleton] at this; exact hri this
      rw [if_pos hr_in, Function.update_of_ne hri]
      exact (hv.2.2 r hri).symm

/-- Discharging inequality for a single nonempty 1-block outsider group `oneBlockGroup S i c`. -/
private lemma oneBlockGroup_discharge_step (hl : LeafOutsiderBounds) {k : ℕ} {S : Finset (Vk k)}
    (hS : IsIndepSet (Gk k) S) (hD : (Qstd k \ S).card ≤ 26)
    (i : Fin k) (c : Vk k) (hne : (oneBlockGroup S i c).Nonempty) :
    8 * ((nbrQSet (oneBlockGroup S i c) ∩ D2Set S).card + (oneBlockGroup S i c).card) ≤
    8 * (nbrQSet (oneBlockGroup S i c)).card + 5 * (nbrQSet (oneBlockGroup S i c) ∩ D2Set S).card := by
  have ha_pos : 1 ≤ (oneBlockGroup S i c).card := Finset.card_pos.mpr hne
  have hf26 : (nbrQSet (oneBlockGroup S i c)).card ≤ 26 := by
    have hsub : nbrQSet (oneBlockGroup S i c) ⊆ Qstd k \ S := by
      have h1 : oneBlockGroup S i c ⊆ S \ Qstd k :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      exact (Finset.biUnion_subset_biUnion_of_subset_left nbrQ h1).trans (nbrQSet_subset_deleted hS)
    exact (Finset.card_le_card hsub).trans hD
  have hcf : (nbrQSet (oneBlockGroup S i c) ∩ D2Set S).card ≤ (nbrQSet (oneBlockGroup S i c)).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hsub_line : nbrQSet (oneBlockGroup S i c) ⊆ combLine i c := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩
    rw [oneBlockGroup, Finset.mem_filter] at hv
    rw [mem_nbrQ_iff] at huv
    rw [combLine, Finset.mem_filter, mem_Qstd]
    refine ⟨fun r => ?_, fun r hri => ?_⟩
    · have hr := huv r
      split_ifs at hr with hvr
      · exact hr ▸ hvr
      · exact (Finset.mem_filter.mp hr).1
    · have hvr : v r ∈ P3 := by
        by_contra h
        have : r ∈ outBlocks v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hv.2.1, Finset.mem_singleton] at this; exact hri this
      have hr := huv r; rw [if_pos hvr] at hr
      exact hr.trans (hv.2.2 r hri)
  have hc8 : (nbrQSet (oneBlockGroup S i c) ∩ D2Set S).card ≤ 8 :=
    (Finset.card_le_card (Finset.inter_subset_inter_right hsub_line)).trans
      (line_slice_le_eight hS hD i c).2
  exact single_oneBlockGroup_discharge hl ha_pos hf26 hcf hc8 (oneBlockGroup_card_le_a1 hS i c)

/-- Lemma 3(2) (Line-Discharging Lemma): under `|D| ≤ 26`,
    `3 * |D₂| + 8 * |X₁| ≤ 8 * |D|` (i.e. `|D| - |X₁| ≥ (3/8) |D₂|`). -/
theorem line_discharging (hl : LeafOutsiderBounds) {k : ℕ} {S : Finset (Vk k)}
    (hS : IsIndepSet (Gk k) S) (hD : (Qstd k \ S).card ≤ 26) :
    3 * (D2Set S).card + 8 * (X1Set S).card ≤ 8 * (Qstd k \ S).card := by
  classical
  by_cases hX1_empty : X1Set S = ∅
  · have hD2_sub : D2Set S ⊆ Qstd k \ S :=
      (Finset.biUnion_subset_biUnion_of_subset_left nbrQ (Finset.filter_subset _ _)).trans
        (nbrQSet_subset_deleted hS)
    have hle := Finset.card_le_card hD2_sub
    rw [hX1_empty, Finset.card_empty]
    omega
  · obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.mpr hX1_empty
    have h1_w0 : (outBlocks w0).card = 1 := (Finset.mem_filter.mp hw0).2
    have hk_pos : 0 < k := by
      obtain ⟨i0, _⟩ := Finset.card_eq_one.mp h1_w0
      exact Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 i0)
    -- Clean canonical key on `X1Set S`: `key w = (i, Function.update w i 0)` where `outBlocks w = {i}`
    let key (w : Vk k) : Fin k × Vk k :=
      if hw : (outBlocks w).card = 1 then
        let i := (Finset.card_eq_one.mp hw).choose
        (i, Function.update w i 0)
      else (⟨0, hk_pos⟩, w)
    let Keys : Finset (Fin k × Vk k) := (X1Set S).image key
    let G (p : Fin k × Vk k) : Finset (Vk k) := oneBlockGroup S p.1 p.2
    -- Every `w ∈ X1Set S` lies in `G (key w)`, and `G p` are pairwise disjoint across `Keys`
    have hkey_spec : ∀ w ∈ X1Set S,
        outBlocks w = {(key w).1} ∧ (∀ r : Fin k, r ≠ (key w).1 → w r = (key w).2 r) := by
      intro w hw
      have h1 : (outBlocks w).card = 1 := (Finset.mem_filter.mp hw).2
      dsimp only [key]
      rw [dif_pos h1]
      exact ⟨(Finset.card_eq_one.mp h1).choose_spec, fun r hr => (Function.update_of_ne hr _ _).symm⟩
    have hX1_eq : X1Set S = Keys.biUnion G := by
      ext w
      simp only [Finset.mem_biUnion, G, oneBlockGroup, Finset.mem_filter]
      constructor
      · intro hw
        have hk := hkey_spec w hw
        exact ⟨key w, Finset.mem_image_of_mem key hw, hw, hk.1, hk.2⟩
      · rintro ⟨_, _, hw, _, _⟩; exact hw
    have hG_disj : Set.PairwiseDisjoint (↑Keys : Set (Fin k × Vk k)) G := by
      intro p₁ hp₁ p₂ hp₂ hne
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => hne ?_
      dsimp only [G] at hw₁ hw₂
      rw [oneBlockGroup, Finset.mem_filter] at hw₁ hw₂
      have hi : p₁.1 = p₂.1 := Finset.singleton_injective (hw₁.2.1.symm.trans hw₂.2.1)
      rcases Finset.mem_image.mp hp₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨u₂, hu₂, rfl⟩
      have h1 : (outBlocks u₁).card = 1 := (Finset.mem_filter.mp hu₁).2
      have h2 : (outBlocks u₂).card = 1 := (Finset.mem_filter.mp hu₂).2
      refine Prod.ext hi (funext fun r => ?_)
      by_cases hri : r = (key u₁).1
      · subst hri
        dsimp only [key]
        rw [dif_pos h1, dif_pos h2]
        have hi' : (Finset.card_eq_one.mp h1).choose = (Finset.card_eq_one.mp h2).choose := by
          simpa [key, dif_pos h1, dif_pos h2] using hi
        simp [hi']
      · exact (hw₁.2.2 r hri).symm.trans (hw₂.2.2 r (hi ▸ hri))
    have hNbr_disj : Set.PairwiseDisjoint (↑Keys : Set (Fin k × Vk k)) (fun p => nbrQSet (G p)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      apply oneBlockGroup_nbr_disjoint hS
      by_cases hi : p₁.1 = p₂.1
      · right
        by_contra hall; push_neg at hall
        apply hne
        rcases Finset.mem_image.mp hp₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨u₂, hu₂, rfl⟩
        have h1 : (outBlocks u₁).card = 1 := (Finset.mem_filter.mp hu₁).2
        have h2 : (outBlocks u₂).card = 1 := (Finset.mem_filter.mp hu₂).2
        refine Prod.ext hi (funext fun r => ?_)
        by_cases hri : r = (key u₁).1
        · subst hri
          dsimp only [key]; rw [dif_pos h1, dif_pos h2]
          have hi' : (Finset.card_eq_one.mp h1).choose = (Finset.card_eq_one.mp h2).choose := by
            simpa [key, dif_pos h1, dif_pos h2] using hi
          simp [hi']
        · exact hall r hri
      · exact Or.inl hi
    -- For each `p ∈ Keys`: `a_p = |G p|`, `f_p = |nbrQSet (G p)|`, `c_p = |(nbrQSet (G p)) ∩ D2Set S|`
    have hD1_eq : D1Set S = Keys.biUnion (fun p => nbrQSet (G p)) := by
      ext u; simp only [D1Set, nbrQSet, Finset.mem_biUnion, hX1_eq]
      constructor
      · rintro ⟨w, ⟨p, hp, hw⟩, huw⟩; exact ⟨p, hp, w, hw, huw⟩
      · rintro ⟨p, hp, w, hw, huw⟩; exact ⟨w, ⟨p, hp, hw⟩, huw⟩
    have hX1_sum : (X1Set S).card = ∑ p ∈ Keys, (G p).card := by
      rw [hX1_eq, Finset.card_biUnion hG_disj]
    have hD1_sum : (D1Set S).card = ∑ p ∈ Keys, (nbrQSet (G p)).card := by
      rw [hD1_eq, Finset.card_biUnion hNbr_disj]
    have hInter_sum : (D1Set S ∩ D2Set S).card = ∑ p ∈ Keys, (nbrQSet (G p) ∩ D2Set S).card := by
      have hEq : D1Set S ∩ D2Set S = Keys.biUnion (fun p => nbrQSet (G p) ∩ D2Set S) := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_biUnion, hD1_eq]
        constructor
        · rintro ⟨⟨p, hp, hup⟩, hu2⟩; exact ⟨p, hp, hup, hu2⟩
        · rintro ⟨p, hp, hup, hu2⟩; exact ⟨⟨p, hp, hup⟩, hu2⟩
      rw [hEq, Finset.card_biUnion]
      intro p₁ hp₁ p₂ hp₂ hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hNbr_disj hp₁ hp₂ hne)
    have hterm : ∀ p ∈ Keys,
        8 * ((nbrQSet (G p) ∩ D2Set S).card + (G p).card) ≤
        8 * (nbrQSet (G p)).card + 5 * (nbrQSet (G p) ∩ D2Set S).card := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
      have hk := hkey_spec w hw
      exact oneBlockGroup_discharge_step hl hS hD (key w).1 (key w).2
        ⟨w, Finset.mem_filter.mpr ⟨hw, hk.1, hk.2⟩⟩
    -- Sum `hterm` over `Keys` and combine with `|D| ≥ |D₁ ∪ D₂| = |D₁| + |D₂| - |D₁ ∩ D₂|`
    have hsum_le :
        8 * ((D1Set S ∩ D2Set S).card + (X1Set S).card) ≤
        8 * (D1Set S).card + 5 * (D1Set S ∩ D2Set S).card := by
      rw [hInter_sum, hX1_sum, hD1_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm
    have hD12_sub : D1Set S ∪ D2Set S ⊆ Qstd k \ S := by
      refine Finset.union_subset ?_ ?_
      · exact (Finset.biUnion_subset_biUnion_of_subset_left nbrQ (Finset.filter_subset _ _)).trans
          (nbrQSet_subset_deleted hS)
      · exact (Finset.biUnion_subset_biUnion_of_subset_left nbrQ (Finset.filter_subset _ _)).trans
          (nbrQSet_subset_deleted hS)
    have hD_ge := Finset.card_le_card hD12_sub
    have hiu := Finset.card_union_add_card_inter (D1Set S) (D2Set S)
    have hinter_le : (D1Set S ∩ D2Set S).card ≤ (D2Set S).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega

/-! ## Lemma 4: Distinct-Anchor Clique Cover and Single Two-Block Group Bound `b(s)` -/

/-- Outsiders whose entire `P`-neighborhood lies in `U`: `A(U) = {x ∈ O : N_P(x) ⊆ U}`. -/
def allowedOutsiders (U : Finset V3) : Finset V3 :=
  outsiders3.filter fun x => planeNbr3 x ⊆ U

/-- The Distinct-Anchor Clique Cover and 4-element mask rigidity certificate
    (Lemma 4(1), certified across all 18,823 connected masks of size `≤ 8` in `code/verify_paper.py`). -/
structure DACCProperty : Prop where
  cover : ∀ U : Finset V3, U ⊆ P3 → U.card ≤ 8 →
    ∃ (q : ℕ) (C : Fin q → Finset V3) (u : Fin q → V3),
      q ≤ a1 U.card ∧
      Function.Injective u ∧
      (∀ t, u t ∈ U) ∧
      (∀ t, ∀ x ∈ C t, ∀ y ∈ C t, conf3 x y) ∧
      (∀ t, ∀ x ∈ C t, u t ∈ planeNbr3 x) ∧
      (∀ x ∈ allowedOutsiders U, ∃ t, x ∈ C t)
  mask4_rigid : ∀ U : Finset V3, U ⊆ P3 → U.card = 4 →
    (∃ x ∈ allowedOutsiders U, ∃ y ∈ allowedOutsiders U, ¬ conf3 x y) →
    (allowedOutsiders U).card = 2 ∧ ∀ x ∈ allowedOutsiders U, (planeNbr3 x).card = 3

/-- Table 3: Certified single two-block group upper bound `b(s)` for `s = |D(K)| ≤ 26`. -/
def bBound (s : ℕ) : ℕ :=
  match s with
  | 9 => 1
  | 12 | 13 | 14 => 2
  | 15 => 3
  | 16 | 17 | 18 | 19 => 4
  | 20 => 5
  | 21 | 22 => 6
  | 23 | 24 => 7
  | 25 | 26 => 8
  | _ => 0

/-- Exact computable `a₁(d)` for `d ≤ 8` (matching Corollary 1). -/
def a1Small (d : ℕ) : ℕ :=
  match d with
  | 3 => 1
  | 4 | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 5
  | _ => 0

lemma a1Small_eq_a1 (hl : LeafOutsiderBounds) {d : ℕ} (hd : d ≤ 8) :
    a1Small d = a1 d := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := a1_exact_values hl
  interval_cases d <;> simp [a1Small, *]

/-- Recursive exact DP for `max { ∑_{t=1}^q a1Small(d_t) : 3 ≤ d_t ≤ maxD, ∑ d_t ≤ budget }`. -/
def maxSumA1 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | q + 1, maxD, budget =>
    ((List.range (maxD + 1)).filter (fun d => 3 ≤ d ∧ d + 3 * q ≤ budget)).foldl
      (fun acc d => max acc (a1Small d + maxSumA1 q maxD (budget - d))) 0

lemma sum_a1Small_le_maxSumA1 {q maxD budget : ℕ} (d : Fin q → ℕ)
    (hlo : ∀ t, 3 ≤ d t) (hhi : ∀ t, d t ≤ maxD) (hsum : ∑ t : Fin q, d t ≤ budget) :
    ∑ t : Fin q, a1Small (d t) ≤ maxSumA1 q maxD budget := by
  induction q generalizing budget with
  | zero => simp [maxSumA1]
  | succ q ih =>
    rw [Fin.sum_univ_succ] at hsum ⊢
    have hd0_lo : 3 ≤ d 0 := hlo 0
    have hd0_hi : d 0 ≤ maxD := hhi 0
    have htail_ge : 3 * q ≤ ∑ t : Fin q, d t.succ := by
      calc 3 * q = ∑ _t : Fin q, 3 := by simp [mul_comm]
        _ ≤ ∑ t : Fin q, d t.succ := Finset.sum_le_sum fun t _ => hlo t.succ
    have hd0_le : d 0 + 3 * q ≤ budget := by omega
    have hrest : ∑ t : Fin q, a1Small (d t.succ) ≤ maxSumA1 q maxD (budget - d 0) :=
      ih (fun t => d t.succ) (fun t => hlo t.succ) (fun t => hhi t.succ) (by omega)
    have hfold_ge : ∀ (L : List ℕ) (init : ℕ) (f : ℕ → ℕ) (x : ℕ),
        x ∈ L → f x ≤ L.foldl (fun acc y => max acc (f y)) init := by
      intro L
      induction L with
      | nil => intro _ _ _ h; simp at h
      | cons a tl ihtl =>
        intro init f x hx
        simp only [List.foldl_cons]
        have hmono : ∀ (M : List ℕ) (u v : ℕ), u ≤ v →
            u ≤ M.foldl (fun acc y => max acc (f y)) v := by
          intro M
          induction M with
          | nil => intro u v h; exact h
          | cons b rest ihr =>
            intro u v h; simp only [List.foldl_cons]
            exact ihr u (max v (f b)) (h.trans (le_max_left _ _))
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact hmono tl (f x) (max init (f x)) (le_max_right _ _)
        · exact ihtl (max init (f a)) f x hxtl
    have hmem : d 0 ∈ (List.range (maxD + 1)).filter (fun x => 3 ≤ x ∧ x + 3 * q ≤ budget) := by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hd0_lo, hd0_le⟩
    have hle := hfold_ge _ 0 (fun x => a1Small x + maxSumA1 q maxD (budget - x)) (d 0) hmem
    unfold maxSumA1
    omega

/-- Exact finite check that for all admissible `(s, m, n)` with `9 ≤ s ≤ 26`, `3 ≤ m, n ≤ s / 3`,
    `s ≤ m * n`, the DP bound (with the `m = n = 4, s ≤ 15` refinement) is `≤ bBound s`. -/
private lemma dp_bounds_match_table3 :
    ∀ s ∈ List.range 27, 9 ≤ s →
    ∀ m ∈ List.range 9, 3 ≤ m → 3 * m ≤ s →
    ∀ n ∈ List.range 9, 3 ≤ n → 3 * n ≤ s →
      s ≤ m * n →
      (if m = 4 ∧ n = 4 ∧ s ≤ 15 then (if s ≤ 14 then 2 else 3)
       else min (maxSumA1 (a1Small m) n (s - 3 * (m - a1Small m)))
                (maxSumA1 (a1Small n) m (s - 3 * (n - a1Small n)))) ≤ bBound s := by
  decide +kernel

/-- `D(K) = ⋃_{(x,y) ∈ K} N_P(x) × N_P(y)` for a two-block group `K ⊆ O × O`. -/
private def twoBlockDK (K : Finset (V3 × V3)) : Finset (V3 × V3) :=
  K.biUnion fun p => planeNbr3 p.1 ×ˢ planeNbr3 p.2

/-- Row multiplicity `d_u = |{v ∈ P : (u, v) ∈ D(K)}|`. -/
private def twoBlockDRow (K : Finset (V3 × V3)) (u : V3) : ℕ :=
  (P3.filter fun v => (u, v) ∈ twoBlockDK K).card

/-- Column multiplicity `e_v = |{u ∈ P : (u, v) ∈ D(K)}|`. -/
private def twoBlockECol (K : Finset (V3 × V3)) (v : V3) : ℕ :=
  (P3.filter fun u => (u, v) ∈ twoBlockDK K).card

/-- Active row set `U = {u ∈ P : d_u ≥ 3}`. -/
private def twoBlockU (K : Finset (V3 × V3)) : Finset V3 :=
  P3.filter fun u => 3 ≤ twoBlockDRow K u

/-- Active column set `W = {v ∈ P : e_v ≥ 3}`. -/
private def twoBlockW (K : Finset (V3 × V3)) : Finset V3 :=
  P3.filter fun v => 3 ≤ twoBlockECol K v

private lemma twoBlockDK_mem_P3 {K : Finset (V3 × V3)} {u v : V3}
    (hp : (u, v) ∈ twoBlockDK K) : u ∈ P3 ∧ v ∈ P3 := by
  rcases Finset.mem_biUnion.mp hp with ⟨p, _, hp'⟩
  rw [Finset.mem_product] at hp'
  exact ⟨(Finset.mem_filter.mp hp'.1).1, (Finset.mem_filter.mp hp'.2).1⟩

private lemma twoBlock_mem_allowedU {K : Finset (V3 × V3)}
    (hKO : ∀ p ∈ K, p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3) {p : V3 × V3} (hp : p ∈ K) :
    p.1 ∈ allowedOutsiders (twoBlockU K) := by
  rw [allowedOutsiders, Finset.mem_filter]
  refine ⟨(hKO p hp).1, fun u hu => ?_⟩
  rw [twoBlockU, Finset.mem_filter]
  refine ⟨(Finset.mem_filter.mp hu).1, ?_⟩
  have hyP : p.2 ∉ P3 := (Finset.mem_sdiff.mp (hKO p hp).2).2
  have hy3 : 3 ≤ (planeNbr3 p.2).card := by rw [syndrome_degree_law hyP]; split_ifs <;> omega
  refine hy3.trans (Finset.card_le_card fun v hv => ?_)
  rw [Finset.mem_filter]
  exact ⟨(Finset.mem_filter.mp hv).1, Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_product.mpr ⟨hu, hv⟩⟩⟩

private lemma twoBlock_mem_allowedW {K : Finset (V3 × V3)}
    (hKO : ∀ p ∈ K, p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3) {p : V3 × V3} (hp : p ∈ K) :
    p.2 ∈ allowedOutsiders (twoBlockW K) := by
  rw [allowedOutsiders, Finset.mem_filter]
  refine ⟨(hKO p hp).2, fun v hv => ?_⟩
  rw [twoBlockW, Finset.mem_filter]
  refine ⟨(Finset.mem_filter.mp hv).1, ?_⟩
  have hxP : p.1 ∉ P3 := (Finset.mem_sdiff.mp (hKO p hp).1).2
  have hx3 : 3 ≤ (planeNbr3 p.1).card := by rw [syndrome_degree_law hxP]; split_ifs <;> omega
  refine hx3.trans (Finset.card_le_card fun u hu => ?_)
  rw [Finset.mem_filter]
  exact ⟨(Finset.mem_filter.mp hu).1, Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_product.mpr ⟨hu, hv⟩⟩⟩

private lemma twoBlockDK_sub_UW {K : Finset (V3 × V3)}
    (hKO : ∀ p ∈ K, p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3) :
    twoBlockDK K ⊆ twoBlockU K ×ˢ twoBlockW K := by
  rintro ⟨u, v⟩ h
  rcases Finset.mem_biUnion.mp h with ⟨p, hp, hp'⟩
  rw [Finset.mem_product] at hp' ⊢
  exact ⟨(Finset.mem_filter.mp (twoBlock_mem_allowedU hKO hp)).2 hp'.1,
         (Finset.mem_filter.mp (twoBlock_mem_allowedW hKO hp)).2 hp'.2⟩

private lemma twoBlock_sum_row {K : Finset (V3 × V3)}
    (hKO : ∀ p ∈ K, p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3) :
    ∑ u ∈ twoBlockU K, twoBlockDRow K u = (twoBlockDK K).card := by
  have hsub := twoBlockDK_sub_UW hKO
  have hEq : twoBlockDK K = (twoBlockU K).biUnion fun u =>
      ((P3.filter fun v => (u, v) ∈ twoBlockDK K).image fun v => (u, v)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨u, (Finset.mem_product.mp (hsub h)).1, v, ⟨(twoBlockDK_mem_P3 h).2, h⟩, rfl, rfl⟩
    · rintro ⟨u', _, v', ⟨_, h⟩, rfl, rfl⟩; exact h
  conv_rhs => rw [hEq]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    rfl
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private lemma twoBlock_sum_col {K : Finset (V3 × V3)}
    (hKO : ∀ p ∈ K, p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3) :
    ∑ v ∈ twoBlockW K, twoBlockECol K v = (twoBlockDK K).card := by
  have hsub := twoBlockDK_sub_UW hKO
  have hEq : twoBlockDK K = (twoBlockW K).biUnion fun v =>
      ((P3.filter fun u => (u, v) ∈ twoBlockDK K).image fun u => (u, v)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨v, (Finset.mem_product.mp (hsub h)).2, u, ⟨(twoBlockDK_mem_P3 h).1, h⟩, rfl, rfl⟩
    · rintro ⟨v', _, u', ⟨_, h⟩, rfl, rfl⟩; exact h
  conv_rhs => rw [hEq]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    rfl
  · intro v₁ _ v₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    rcases Finset.mem_image.mp hp₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨u₂, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

/-- U-side DACC bound for any two-block group `K`. -/
private lemma twoBlock_U_dacc_bound (hl : LeafOutsiderBounds) (hdacc : DACCProperty)
    (K : Finset (V3 × V3))
    (hKO : ∀ p ∈ K, p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3)
    (hKInd : IsIndepSet (strongProd G3 G3) K)
    (hm_ge3 : 3 ≤ (twoBlockU K).card) (hm_le8 : (twoBlockU K).card ≤ 8)
    (hn_le8 : (twoBlockW K).card ≤ 8) :
    K.card ≤ maxSumA1 (a1Small (twoBlockU K).card) (twoBlockW K).card
      ((twoBlockDK K).card - 3 * ((twoBlockU K).card - a1Small (twoBlockU K).card)) := by
  have hsubUW := twoBlockDK_sub_UW hKO
  have hsum_row := twoBlock_sum_row hKO
  obtain ⟨q, C, u, hq_le, hu_inj, hu_mem, hC_clq, hC_anc, hC_cov⟩ :=
    hdacc.cover (twoBlockU K) (Finset.filter_subset _ _) hm_le8
  rw [← a1Small_eq_a1 hl hm_le8] at hq_le
  have hK_sub : K ⊆ (Finset.univ : Finset (Fin q)).biUnion fun t => K.filter fun p => p.1 ∈ C t := by
    intro p hp
    obtain ⟨t, ht⟩ := hC_cov p.1 (twoBlock_mem_allowedU hKO hp)
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, ht⟩⟩
  have hslice_le : ∀ t : Fin q,
      (K.filter fun p => p.1 ∈ C t).card ≤ a1Small (twoBlockDRow K (u t)) := by
    intro t
    have hinj : Set.InjOn Prod.snd ((K.filter fun p => p.1 ∈ C t : Finset (V3 × V3)) : Set (V3 × V3)) := by
      intro p₁ hp₁ p₂ hp₂ (heq : p₁.2 = p₂.2)
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      by_contra hne
      exact hKInd p₁ hp₁.1 p₂ hp₂.1 ⟨hne, hC_clq t p₁.1 hp₁.2 p₂.1 hp₂.2, Or.inl heq⟩
    have hcard_eq : (K.filter fun p => p.1 ∈ C t).card =
        ((K.filter fun p => p.1 ∈ C t).image Prod.snd).card :=
      (Finset.card_image_of_injOn hinj).symm
    have hd_le_W : twoBlockDRow K (u t) ≤ (twoBlockW K).card := by
      refine Finset.card_le_card fun v hv => ?_
      exact (Finset.mem_product.mp (hsubUW (Finset.mem_filter.mp hv).2)).2
    rw [hcard_eq, a1Small_eq_a1 hl (hd_le_W.trans hn_le8)]
    refine card_le_a1 ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact (hKO p (Finset.mem_filter.mp hp).1).2
    · intro y₁ hy₁ y₂ hy₂ hadj
      rcases Finset.mem_image.mp hy₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨p₂, hp₂, rfl⟩
      rw [Finset.mem_filter] at hp₁ hp₂
      exact hKInd p₁ hp₁.1 p₂ hp₂.1
        ⟨fun h => G3.irrefl (h ▸ hadj), hC_clq t p₁.1 hp₁.2 p₂.1 hp₂.2, Or.inr hadj⟩
    · refine Finset.card_le_card fun v hv => ?_
      rcases Finset.mem_biUnion.mp hv with ⟨y, hy, hvy⟩
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨(Finset.mem_filter.mp hvy).1,
        Finset.mem_biUnion.mpr ⟨p, hp.1, Finset.mem_product.mpr ⟨hC_anc t p.1 hp.2, hvy⟩⟩⟩
  have hK_le_q : K.card ≤ ∑ t : Fin q, a1Small (twoBlockDRow K (u t)) :=
    (Finset.card_le_card hK_sub).trans
      ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun t _ => hslice_le t))
  have ha1_le_m : a1Small (twoBlockU K).card ≤ (twoBlockU K).card := by
    have : (twoBlockU K).card = 3 ∨ (twoBlockU K).card = 4 ∨ (twoBlockU K).card = 5 ∨
        (twoBlockU K).card = 6 ∨ (twoBlockU K).card = 7 ∨ (twoBlockU K).card = 8 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] <;> decide
  set Uimg : Finset V3 := Finset.univ.image u
  have hUimg_sub : Uimg ⊆ twoBlockU K := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact hu_mem t
  have hUimg_card : Uimg.card = q := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hrem_card : a1Small (twoBlockU K).card - q ≤ (twoBlockU K \ Uimg).card := by
    rw [Finset.card_sdiff_of_subset hUimg_sub, hUimg_card]; omega
  obtain ⟨Upad, hUpad_sub, hUpad_card⟩ := Finset.exists_subset_card_eq hrem_card
  set Ufull : Finset V3 := Uimg ∪ Upad
  have hdisj_pad : Disjoint Uimg Upad :=
    Disjoint.mono_right hUpad_sub disjoint_sdiff_self_right
  have hUfull_sub : Ufull ⊆ twoBlockU K :=
    Finset.union_subset hUimg_sub (hUpad_sub.trans Finset.sdiff_subset)
  have hUfull_card : Ufull.card = a1Small (twoBlockU K).card := by
    rw [Finset.card_union_of_disjoint hdisj_pad, hUimg_card, hUpad_card]; omega
  have hsum_Ufull : ∑ x ∈ Ufull, twoBlockDRow K x ≤
      (twoBlockDK K).card - 3 * ((twoBlockU K).card - a1Small (twoBlockU K).card) := by
    have hsp : ∑ x ∈ Ufull, twoBlockDRow K x + ∑ x ∈ twoBlockU K \ Ufull, twoBlockDRow K x =
        (twoBlockDK K).card := by
      rw [← hsum_row, ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hUfull_sub]
    have hrem3 : 3 * ((twoBlockU K).card - a1Small (twoBlockU K).card) ≤
        ∑ x ∈ twoBlockU K \ Ufull, twoBlockDRow K x := by
      have hc : (twoBlockU K \ Ufull).card = (twoBlockU K).card - a1Small (twoBlockU K).card := by
        rw [Finset.card_sdiff_of_subset hUfull_sub, hUfull_card]
      rw [← hc]
      calc 3 * (twoBlockU K \ Ufull).card = ∑ _x ∈ twoBlockU K \ Ufull, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ twoBlockU K \ Ufull, twoBlockDRow K x := Finset.sum_le_sum fun x hx =>
          (Finset.mem_filter.mp (Finset.sdiff_subset hx)).2
    omega
  have hK_le_Ufull : K.card ≤ ∑ x ∈ Ufull, a1Small (twoBlockDRow K x) := by
    calc K.card ≤ ∑ t : Fin q, a1Small (twoBlockDRow K (u t)) := hK_le_q
      _ = ∑ x ∈ Uimg, a1Small (twoBlockDRow K x) := by
          simpa [Uimg] using (Finset.sum_image (f := fun x => a1Small (twoBlockDRow K x))
            (g := u) (s := Finset.univ) (fun a _ b _ h => hu_inj h)).symm
      _ ≤ ∑ x ∈ Ufull, a1Small (twoBlockDRow K x) := Finset.sum_le_sum_of_subset Finset.subset_union_left
  obtain ⟨e⟩ := (Fintype.card_eq.mp (by rw [Fintype.card_coe, hUfull_card, Fintype.card_fin] :
    Fintype.card Ufull = Fintype.card (Fin (a1Small (twoBlockU K).card))))
  have hsum_eq1 : ∑ t : Fin (a1Small (twoBlockU K).card), a1Small (twoBlockDRow K (e.symm t).1) =
      ∑ x ∈ Ufull, a1Small (twoBlockDRow K x) := by
    rw [← Finset.sum_coe_sort Ufull (fun x => a1Small (twoBlockDRow K x))]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hsum_eq2 : ∑ t : Fin (a1Small (twoBlockU K).card), twoBlockDRow K (e.symm t).1 =
      ∑ x ∈ Ufull, twoBlockDRow K x := by
    rw [← Finset.sum_coe_sort Ufull (twoBlockDRow K)]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  rw [← hsum_eq1] at hK_le_Ufull
  refine hK_le_Ufull.trans (sum_a1Small_le_maxSumA1 (fun t => twoBlockDRow K (e.symm t).1)
    ?_ ?_ (hsum_eq2.symm ▸ hsum_Ufull))
  · intro t; exact (Finset.mem_filter.mp (hUfull_sub (e.symm t).2)).2
  · intro t
    refine Finset.card_le_card fun v hv => ?_
    exact (Finset.mem_product.mp (hsubUW (Finset.mem_filter.mp hv).2)).2

set_option linter.constructorNameAsVariable false in
/-- Special case `|U| = |W| = 4` and `s ≤ 15` of Lemma 4(2). -/
private lemma twoBlock_44_bound (hl : LeafOutsiderBounds) (hdacc : DACCProperty)
    (K : Finset (V3 × V3))
    (hKO : ∀ p ∈ K, p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3)
    (hKInd : IsIndepSet (strongProd G3 G3) K)
    (hU4 : (twoBlockU K).card = 4) (hW4 : (twoBlockW K).card = 4)
    (hs15 : (twoBlockDK K).card ≤ 15) :
    K.card ≤ if (twoBlockDK K).card ≤ 14 then 2 else 3 := by
  have hsubUW := twoBlockDK_sub_UW hKO
  by_cases hUclq : ∀ x ∈ allowedOutsiders (twoBlockU K), ∀ y ∈ allowedOutsiders (twoBlockU K), conf3 x y
  · have hinj : Set.InjOn Prod.snd (K : Set (V3 × V3)) := by
      intro p₁ hp₁ p₂ hp₂ (heq : p₁.2 = p₂.2)
      by_contra hne
      exact hKInd p₁ hp₁ p₂ hp₂
        ⟨hne, hUclq p₁.1 (twoBlock_mem_allowedU hKO hp₁) p₂.1 (twoBlock_mem_allowedU hKO hp₂), Or.inl heq⟩
    have hle2 : K.card ≤ 2 := by
      rw [← Finset.card_image_of_injOn hinj]
      have ha1_4 : a1 4 = 2 := (a1_exact_values hl).2.2.2.2.1
      rw [← ha1_4]
      refine card_le_a1 ?_ ?_ ?_
      · intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩; exact (hKO p hp).2
      · intro y₁ hy₁ y₂ hy₂ hadj
        rcases Finset.mem_image.mp hy₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨p₂, hp₂, rfl⟩
        exact hKInd p₁ hp₁ p₂ hp₂
          ⟨fun h => G3.irrefl (h ▸ hadj),
            hUclq p₁.1 (twoBlock_mem_allowedU hKO hp₁) p₂.1 (twoBlock_mem_allowedU hKO hp₂), Or.inr hadj⟩
      · have hsub : planeNbrSet3 (K.image Prod.snd) ⊆ twoBlockW K := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨y, hy, hvy⟩
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          exact (Finset.mem_filter.mp (twoBlock_mem_allowedW hKO hp)).2 hvy
        exact (Finset.card_le_card hsub).trans (by omega)
    split_ifs <;> omega
  · by_cases hWclq : ∀ x ∈ allowedOutsiders (twoBlockW K), ∀ y ∈ allowedOutsiders (twoBlockW K), conf3 x y
    · have hinj : Set.InjOn Prod.fst (K : Set (V3 × V3)) := by
        intro p₁ hp₁ p₂ hp₂ (heq : p₁.1 = p₂.1)
        by_contra hne
        exact hKInd p₁ hp₁ p₂ hp₂
          ⟨hne, Or.inl heq, hWclq p₁.2 (twoBlock_mem_allowedW hKO hp₁) p₂.2 (twoBlock_mem_allowedW hKO hp₂)⟩
      have hle2 : K.card ≤ 2 := by
        rw [← Finset.card_image_of_injOn hinj]
        have ha1_4 : a1 4 = 2 := (a1_exact_values hl).2.2.2.2.1
        rw [← ha1_4]
        refine card_le_a1 ?_ ?_ ?_
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact (hKO p hp).1
        · intro x₁ hx₁ x₂ hx₂ hadj
          rcases Finset.mem_image.mp hx₁ with ⟨p₁, hp₁, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨p₂, hp₂, rfl⟩
          exact hKInd p₁ hp₁ p₂ hp₂
            ⟨fun h => G3.irrefl (h ▸ hadj), Or.inr hadj,
              hWclq p₁.2 (twoBlock_mem_allowedW hKO hp₁) p₂.2 (twoBlock_mem_allowedW hKO hp₂)⟩
        · have hsub : planeNbrSet3 (K.image Prod.fst) ⊆ twoBlockU K := by
            intro u hu
            rcases Finset.mem_biUnion.mp hu with ⟨x, hx, hux⟩
            rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
            exact (Finset.mem_filter.mp (twoBlock_mem_allowedU hKO hp)).2 hux
          exact (Finset.card_le_card hsub).trans (by omega)
      split_ifs <;> omega
    · push_neg at hUclq hWclq
      obtain ⟨hAU2, hAUdeg⟩ := hdacc.mask4_rigid (twoBlockU K) (Finset.filter_subset _ _) hU4 hUclq
      obtain ⟨hAW2, hAWdeg⟩ := hdacc.mask4_rigid (twoBlockW K) (Finset.filter_subset _ _) hW4 hWclq
      obtain ⟨x₁, x₂, hx12, hAU_eq⟩ := Finset.card_eq_two.mp hAU2
      obtain ⟨y₁, y₂, hy12, hAW_eq⟩ := Finset.card_eq_two.mp hAW2
      have hK_sub_prod : K ⊆ allowedOutsiders (twoBlockU K) ×ˢ allowedOutsiders (twoBlockW K) := by
        intro p hp
        rw [Finset.mem_product]
        exact ⟨twoBlock_mem_allowedU hKO hp, twoBlock_mem_allowedW hKO hp⟩
      have hK_le4 : K.card ≤ 4 := by
        have := Finset.card_le_card hK_sub_prod
        rw [Finset.card_product, hAU2, hAW2] at this; exact this
      have hx1_mem : x₁ ∈ allowedOutsiders (twoBlockU K) := hAU_eq.symm ▸ Finset.mem_insert_self x₁ {x₂}
      have hx2_mem : x₂ ∈ allowedOutsiders (twoBlockU K) :=
        hAU_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
      have hy1_mem : y₁ ∈ allowedOutsiders (twoBlockW K) := hAW_eq.symm ▸ Finset.mem_insert_self y₁ {y₂}
      have hy2_mem : y₂ ∈ allowedOutsiders (twoBlockW K) :=
        hAW_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
      have hx1_sub : planeNbr3 x₁ ⊆ twoBlockU K := (Finset.mem_filter.mp hx1_mem).2
      have hx2_sub : planeNbr3 x₂ ⊆ twoBlockU K := (Finset.mem_filter.mp hx2_mem).2
      have hy1_sub : planeNbr3 y₁ ⊆ twoBlockW K := (Finset.mem_filter.mp hy1_mem).2
      have hy2_sub : planeNbr3 y₂ ⊆ twoBlockW K := (Finset.mem_filter.mp hy2_mem).2
      have hx1_miss : (twoBlockU K \ planeNbr3 x₁).card = 1 := by
        rw [Finset.card_sdiff_of_subset hx1_sub, hU4, hAUdeg x₁ (hAU_eq ▸ by simp)]
      have hx2_miss : (twoBlockU K \ planeNbr3 x₂).card = 1 := by
        rw [Finset.card_sdiff_of_subset hx2_sub, hU4, hAUdeg x₂ (hAU_eq ▸ by simp)]
      have hy1_miss : (twoBlockW K \ planeNbr3 y₁).card = 1 := by
        rw [Finset.card_sdiff_of_subset hy1_sub, hW4, hAWdeg y₁ (hAW_eq ▸ by simp)]
      have hy2_miss : (twoBlockW K \ planeNbr3 y₂).card = 1 := by
        rw [Finset.card_sdiff_of_subset hy2_sub, hW4, hAWdeg y₂ (hAW_eq ▸ by simp)]
      obtain ⟨u₁, hu1_eq⟩ := Finset.card_eq_one.mp hx1_miss
      obtain ⟨u₂, hu2_eq⟩ := Finset.card_eq_one.mp hx2_miss
      obtain ⟨w₁, hw1_eq⟩ := Finset.card_eq_one.mp hy1_miss
      obtain ⟨w₂, hw2_eq⟩ := Finset.card_eq_one.mp hy2_miss
      have hu12 : u₁ ≠ u₂ := by
        intro heq
        have hnbr_eq : planeNbr3 x₁ = planeNbr3 x₂ := by
          rw [← Finset.sdiff_sdiff_eq_self hx1_sub, ← Finset.sdiff_sdiff_eq_self hx2_sub, hu1_eq, hu2_eq, heq]
        have hx1P : x₁ ∉ P3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1_mem).1).2
        have hx2P : x₂ ∉ P3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2_mem).1).2
        exact hx12 (outsider_nbr_injective hx1P hx2P hnbr_eq)
      have hw12 : w₁ ≠ w₂ := by
        intro heq
        have hnbr_eq : planeNbr3 y₁ = planeNbr3 y₂ := by
          rw [← Finset.sdiff_sdiff_eq_self hy1_sub, ← Finset.sdiff_sdiff_eq_self hy2_sub, hw1_eq, hw2_eq, heq]
        have hy1P : y₁ ∉ P3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy1_mem).1).2
        have hy2P : y₂ ∉ P3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy2_mem).1).2
        exact hy12 (outsider_nbr_injective hy1P hy2P hnbr_eq)
      by_cases hK2 : K.card ≤ 2
      · split_ifs <;> omega
      · have hK3 : 3 ≤ K.card := by omega
        have hmem_nbr_U : ∀ u ∈ twoBlockU K, (u ≠ u₁ → u ∈ planeNbr3 x₁) ∧ (u ≠ u₂ → u ∈ planeNbr3 x₂) := by
          intro u hu; constructor
          · intro hne; by_contra h; exact hne (Finset.mem_singleton.mp (hu1_eq ▸ Finset.mem_sdiff.mpr ⟨hu, h⟩))
          · intro hne; by_contra h; exact hne (Finset.mem_singleton.mp (hu2_eq ▸ Finset.mem_sdiff.mpr ⟨hu, h⟩))
        have hmem_nbr_W : ∀ v ∈ twoBlockW K, (v ≠ w₁ → v ∈ planeNbr3 y₁) ∧ (v ≠ w₂ → v ∈ planeNbr3 y₂) := by
          intro v hv; constructor
          · intro hne; by_contra h; exact hne (Finset.mem_singleton.mp (hw1_eq ▸ Finset.mem_sdiff.mpr ⟨hv, h⟩))
          · intro hne; by_contra h; exact hne (Finset.mem_singleton.mp (hw2_eq ▸ Finset.mem_sdiff.mpr ⟨hv, h⟩))
        have hsub_corners : (twoBlockU K ×ˢ twoBlockW K) \ twoBlockDK K ⊆
            ((allowedOutsiders (twoBlockU K) ×ˢ allowedOutsiders (twoBlockW K)) \ K).image
              (fun p => (if p.1 = x₁ then u₂ else u₁, if p.2 = y₁ then w₂ else w₁)) := by
          rintro ⟨u, v⟩ huv
          rw [Finset.mem_sdiff, Finset.mem_product] at huv
          have hnot_cov : ∀ p ∈ K, u ∉ planeNbr3 p.1 ∨ v ∉ planeNbr3 p.2 := fun p hp => by
            by_contra h; push_neg at h
            exact huv.2 (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_product.mpr h⟩)
          have hex_for_y : ∀ y ∈ allowedOutsiders (twoBlockW K), ∃ x ∈ allowedOutsiders (twoBlockU K), (x, y) ∈ K := by
            intro y hy
            by_contra hnone; push_neg at hnone
            have hdisj : Disjoint K (allowedOutsiders (twoBlockU K) ×ˢ {y}) := by
              rw [Finset.disjoint_left]
              rintro ⟨a, b⟩ hab h2
              rw [Finset.mem_product, Finset.mem_singleton] at h2
              exact hnone a h2.1 (h2.2 ▸ hab)
            have hun : K ∪ (allowedOutsiders (twoBlockU K) ×ˢ {y}) ⊆
                allowedOutsiders (twoBlockU K) ×ˢ allowedOutsiders (twoBlockW K) :=
              Finset.union_subset hK_sub_prod
                (Finset.product_subset_product subset_rfl (Finset.singleton_subset_iff.mpr hy))
            have hle := Finset.card_le_card hun
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
              Finset.card_singleton, hAU2, hAW2] at hle
            omega
          have hex_for_x : ∀ x ∈ allowedOutsiders (twoBlockU K), ∃ y ∈ allowedOutsiders (twoBlockW K), (x, y) ∈ K := by
            intro x hx
            by_contra hnone; push_neg at hnone
            have hdisj : Disjoint K ({x} ×ˢ allowedOutsiders (twoBlockW K)) := by
              rw [Finset.disjoint_left]
              rintro ⟨a, b⟩ hab h2
              rw [Finset.mem_product, Finset.mem_singleton] at h2
              exact hnone b h2.2 (h2.1 ▸ hab)
            have hun : K ∪ ({x} ×ˢ allowedOutsiders (twoBlockW K)) ⊆
                allowedOutsiders (twoBlockU K) ×ˢ allowedOutsiders (twoBlockW K) :=
              Finset.union_subset hK_sub_prod
                (Finset.product_subset_product (Finset.singleton_subset_iff.mpr hx) subset_rfl)
            have hle := Finset.card_le_card hun
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
              Finset.card_singleton, hAU2, hAW2] at hle
            omega
          have hu_case : u = u₁ ∨ u = u₂ := by
            by_contra h; push_neg at h
            have hu1 := (hmem_nbr_U u huv.1.1).1 h.1
            have hu2 := (hmem_nbr_U u huv.1.1).2 h.2
            have hv_one : v ∈ planeNbr3 y₁ ∨ v ∈ planeNbr3 y₂ := by
              by_cases hvw1 : v = w₁
              · right; exact (hmem_nbr_W v huv.1.2).2 (hvw1 ▸ hw12)
              · left; exact (hmem_nbr_W v huv.1.2).1 hvw1
            rcases hv_one with hv1 | hv2
            · obtain ⟨x, hx, hxK⟩ := hex_for_y y₁ (hAW_eq ▸ by simp)
              have hx_in : u ∈ planeNbr3 x := by
                rw [hAU_eq, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              exact (hnot_cov (x, y₁) hxK).elim (fun h => h hx_in) (fun h => h hv1)
            · obtain ⟨x, hx, hxK⟩ := hex_for_y y₂ (hAW_eq ▸ by simp)
              have hx_in : u ∈ planeNbr3 x := by
                rw [hAU_eq, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              exact (hnot_cov (x, y₂) hxK).elim (fun h => h hx_in) (fun h => h hv2)
          have hv_case : v = w₁ ∨ v = w₂ := by
            by_contra h; push_neg at h
            have hv1 := (hmem_nbr_W v huv.1.2).1 h.1
            have hv2 := (hmem_nbr_W v huv.1.2).2 h.2
            have hu_one : u ∈ planeNbr3 x₁ ∨ u ∈ planeNbr3 x₂ := by
              by_cases huu1 : u = u₁
              · right; exact (hmem_nbr_U u huv.1.1).2 (huu1 ▸ hu12)
              · left; exact (hmem_nbr_U u huv.1.1).1 huu1
            rcases hu_one with hu1 | hu2
            · obtain ⟨y, hy, hyK⟩ := hex_for_x x₁ (hAU_eq ▸ by simp)
              have hy_in : v ∈ planeNbr3 y := by
                rw [hAW_eq, Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> assumption
              exact (hnot_cov (x₁, y) hyK).elim (fun h => h hu1) (fun h => h hy_in)
            · obtain ⟨y, hy, hyK⟩ := hex_for_x x₂ (hAU_eq ▸ by simp)
              have hy_in : v ∈ planeNbr3 y := by
                rw [hAW_eq, Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> assumption
              exact (hnot_cov (x₂, y) hyK).elim (fun h => h hu2) (fun h => h hy_in)
          rw [Finset.mem_image]
          rcases hu_case with rfl | rfl <;> rcases hv_case with rfl | rfl
          · refine ⟨(x₂, y₂), ?_, by simp [hx12.symm, hy12.symm]⟩
            rw [Finset.mem_sdiff, Finset.mem_product]
            exact ⟨⟨hx2_mem, hy2_mem⟩, fun hK => (hnot_cov (x₂, y₂) hK).elim
              (fun h => h ((hmem_nbr_U u huv.1.1).2 hu12))
              (fun h => h ((hmem_nbr_W v huv.1.2).2 hw12))⟩
          · refine ⟨(x₂, y₁), ?_, by simp [hx12.symm]⟩
            rw [Finset.mem_sdiff, Finset.mem_product]
            exact ⟨⟨hx2_mem, hy1_mem⟩, fun hK => (hnot_cov (x₂, y₁) hK).elim
              (fun h => h ((hmem_nbr_U u huv.1.1).2 hu12))
              (fun h => h ((hmem_nbr_W v huv.1.2).1 hw12.symm))⟩
          · refine ⟨(x₁, y₂), ?_, by simp [hy12.symm]⟩
            rw [Finset.mem_sdiff, Finset.mem_product]
            exact ⟨⟨hx1_mem, hy2_mem⟩, fun hK => (hnot_cov (x₁, y₂) hK).elim
              (fun h => h ((hmem_nbr_U u huv.1.1).1 hu12.symm))
              (fun h => h ((hmem_nbr_W v huv.1.2).2 hw12))⟩
          · refine ⟨(x₁, y₁), ?_, by simp⟩
            rw [Finset.mem_sdiff, Finset.mem_product]
            exact ⟨⟨hx1_mem, hy1_mem⟩, fun hK => (hnot_cov (x₁, y₁) hK).elim
              (fun h => h ((hmem_nbr_U u huv.1.1).1 hu12.symm))
              (fun h => h ((hmem_nbr_W v huv.1.2).1 hw12.symm))⟩
        have hmiss_le : ((twoBlockU K ×ˢ twoBlockW K) \ twoBlockDK K).card ≤ 4 - K.card := by
          calc ((twoBlockU K ×ˢ twoBlockW K) \ twoBlockDK K).card
              ≤ (((allowedOutsiders (twoBlockU K) ×ˢ allowedOutsiders (twoBlockW K)) \ K).image _).card :=
                Finset.card_le_card hsub_corners
            _ ≤ ((allowedOutsiders (twoBlockU K) ×ˢ allowedOutsiders (twoBlockW K)) \ K).card :=
                Finset.card_image_le
            _ = 4 - K.card := by
                rw [Finset.card_sdiff_of_subset hK_sub_prod, Finset.card_product, hAU2, hAW2]
        have hUW_sdiff : ((twoBlockU K ×ˢ twoBlockW K) \ twoBlockDK K).card =
            16 - (twoBlockDK K).card := by
          rw [Finset.card_sdiff_of_subset hsubUW, Finset.card_product, hU4, hW4]
        split_ifs <;> omega

/-- Lemma 4(2): Every nonempty single two-block group `K ⊆ (O × O)` with `s = |D(K)| ≤ 26`
    satisfies `s ∈ {9} ∪ [12, 26]` and `|K| ≤ b(s)`. -/
theorem single_two_block_group_bound (hl : LeafOutsiderBounds) (hdacc : DACCProperty)
    (K : Finset (V3 × V3))
    (hKO : ∀ p ∈ K, p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3)
    (hKInd : IsIndepSet (strongProd G3 G3) K)
    (hKne : K.Nonempty)
    (hs26 : (K.biUnion fun p => planeNbr3 p.1 ×ˢ planeNbr3 p.2).card ≤ 26) :
    let s := (K.biUnion fun p => planeNbr3 p.1 ×ˢ planeNbr3 p.2).card
    (s = 9 ∨ (12 ≤ s ∧ s ≤ 26)) ∧ K.card ≤ bBound s := by
  intro s
  have hs_eq : s = (twoBlockDK K).card := rfl
  have hs_le_mn : s ≤ (twoBlockU K).card * (twoBlockW K).card := by
    have := Finset.card_le_card (twoBlockDK_sub_UW hKO)
    rwa [Finset.card_product] at this
  have hm_ge3 : 3 ≤ (twoBlockU K).card := by
    obtain ⟨p, hp⟩ := hKne
    have hxP : p.1 ∉ P3 := (Finset.mem_sdiff.mp (hKO p hp).1).2
    have hx3 : 3 ≤ (planeNbr3 p.1).card := by rw [syndrome_degree_law hxP]; split_ifs <;> omega
    exact hx3.trans (Finset.card_le_card (Finset.mem_filter.mp (twoBlock_mem_allowedU hKO hp)).2)
  have hn_ge3 : 3 ≤ (twoBlockW K).card := by
    obtain ⟨p, hp⟩ := hKne
    have hyP : p.2 ∉ P3 := (Finset.mem_sdiff.mp (hKO p hp).2).2
    have hy3 : 3 ≤ (planeNbr3 p.2).card := by rw [syndrome_degree_law hyP]; split_ifs <;> omega
    exact hy3.trans (Finset.card_le_card (Finset.mem_filter.mp (twoBlock_mem_allowedW hKO hp)).2)
  have h3m_le : 3 * (twoBlockU K).card ≤ s := by
    rw [hs_eq, ← twoBlock_sum_row hKO]
    calc 3 * (twoBlockU K).card = ∑ _u ∈ twoBlockU K, 3 := by simp [mul_comm]
      _ ≤ ∑ u ∈ twoBlockU K, twoBlockDRow K u :=
        Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
  have h3n_le : 3 * (twoBlockW K).card ≤ s := by
    rw [hs_eq, ← twoBlock_sum_col hKO]
    calc 3 * (twoBlockW K).card = ∑ _v ∈ twoBlockW K, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ twoBlockW K, twoBlockECol K v :=
        Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
  have hm_le8 : (twoBlockU K).card ≤ 8 := by omega
  have hn_le8 : (twoBlockW K).card ≤ 8 := by omega
  have hs_ge9 : 9 ≤ s := by omega
  have hs_valid : s = 9 ∨ (12 ≤ s ∧ s ≤ 26) := by
    by_contra h
    have h1011 : s = 10 ∨ s = 11 := by omega
    have hm3 : (twoBlockU K).card = 3 := by omega
    have hn3 : (twoBlockW K).card = 3 := by omega
    rw [hm3, hn3] at hs_le_mn
    omega
  refine ⟨hs_valid, ?_⟩
  have hdp := dp_bounds_match_table3 s (List.mem_range.mpr (by omega)) hs_ge9
    (twoBlockU K).card (List.mem_range.mpr (by omega)) hm_ge3 h3m_le
    (twoBlockW K).card (List.mem_range.mpr (by omega)) hn_ge3 h3n_le hs_le_mn
  by_cases h44 : (twoBlockU K).card = 4 ∧ (twoBlockW K).card = 4 ∧ s ≤ 15
  · rw [if_pos h44] at hdp
    exact (twoBlock_44_bound hl hdacc K hKO hKInd h44.1 h44.2.1 h44.2.2).trans hdp
  · rw [if_neg h44] at hdp
    have hU := twoBlock_U_dacc_bound hl hdacc K hKO hKInd hm_ge3 hm_le8 hn_le8
    -- W-side bound by applying `twoBlock_U_dacc_bound` to `K' = K.image Prod.swap`
    let K' := K.image Prod.swap
    have hswap_inj : Function.Injective (Prod.swap : V3 × V3 → V3 × V3) := Prod.swap_injective
    have hK'_card : K'.card = K.card := Finset.card_image_of_injective K hswap_inj
    have hK'O : ∀ p ∈ K', p.1 ∈ outsiders3 ∧ p.2 ∈ outsiders3 := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      exact ⟨(hKO q hq).2, (hKO q hq).1⟩
    have hK'Ind : IsIndepSet (strongProd G3 G3) K' := by
      intro p₁ hp₁ p₂ hp₂ hadj
      rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, rfl⟩
      exact hKInd q₁ hq₁ q₂ hq₂ ⟨fun h => hadj.1 (h ▸ rfl), hadj.2.2, hadj.2.1⟩
    have hDK'_mem : ∀ u v, (u, v) ∈ twoBlockDK K' ↔ (v, u) ∈ twoBlockDK K := by
      intro u v
      simp only [twoBlockDK, Finset.mem_biUnion, Finset.mem_product, K', Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, h1, h2⟩; exact ⟨q, hq, h2, h1⟩
      · rintro ⟨q, hq, h1, h2⟩; exact ⟨q.swap, ⟨q, hq, rfl⟩, h2, h1⟩
    have hDK'_card : (twoBlockDK K').card = (twoBlockDK K).card := by
      have hEq : twoBlockDK K' = (twoBlockDK K).image Prod.swap := by
        ext ⟨u, v⟩
        rw [hDK'_mem, Finset.mem_image]
        exact ⟨fun h => ⟨(v, u), h, rfl⟩, by rintro ⟨⟨a, b⟩, hab, h⟩; cases h; exact hab⟩
      rw [hEq, Finset.card_image_of_injective _ hswap_inj]
    have hU'_eq : twoBlockU K' = twoBlockW K := by
      ext v
      rw [twoBlockU, twoBlockW, Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      dsimp only [twoBlockDRow, twoBlockECol]
      have : (P3.filter fun u => (v, u) ∈ twoBlockDK K') = (P3.filter fun u => (u, v) ∈ twoBlockDK K) := by
        ext u; simp only [Finset.mem_filter, hDK'_mem]
      rw [this]
    have hW'_eq : twoBlockW K' = twoBlockU K := by
      ext u
      rw [twoBlockU, twoBlockW, Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      dsimp only [twoBlockDRow, twoBlockECol]
      have : (P3.filter fun v => (v, u) ∈ twoBlockDK K') = (P3.filter fun v => (u, v) ∈ twoBlockDK K) := by
        ext v; simp only [Finset.mem_filter, hDK'_mem]
      rw [this]
    have hW := twoBlock_U_dacc_bound hl hdacc K' hK'O hK'Ind
      (hU'_eq ▸ hn_ge3) (hU'_eq ▸ hn_le8) (hW'_eq ▸ hm_le8)
    rw [hK'_card, hU'_eq, hW'_eq, hDK'_card] at hW
    exact (le_min hU hW).trans hdp

end InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidityPart1
