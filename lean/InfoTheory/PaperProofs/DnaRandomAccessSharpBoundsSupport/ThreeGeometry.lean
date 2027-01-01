import Mathlib.Tactic.FinCases
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.Interpolation
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.ExactA3

/-! Projective incidence bookkeeping for the three-coordinate stability bound.
The pencil through a fixed line partitions all remaining lines, without any
assumption of a uniform distribution within supports. -/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds.Three
open Finset Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
local notation "S" => Submodule F (Fin 3 → F)
local notation "L" => ProjLine F 3
local notation "I" => Fin 3

def planes (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  univ.filter (fun U : Submodule F (Fin 3 → F) => Module.finrank F U = 2)

def coord (F : Type*) [Field F] (i : I) := coordPlane F i
def axis (F : Type*) [Field F] (i : I) := stdBasisLine F i
def other (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  (univ : Finset (ProjLine F 3)).filter (fun A => A ∉ Set.range (axis F))

def nonCoord (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  (planes F).filter (fun U => U ∉ Set.range (coord F))

def p (P : ProjDist F 3) (i : I) := P.prob (axis F i)
def off (P : ProjDist F 3) (A : L) := if A ∈ Set.range (axis F) then 0 else P.prob A
def mass (v : L → ℝ) (U : S) := ∑ A : L with A.1 ≤ U, v A
def w (P : ProjDist F 3) (i : I) := mass (off P) (coord F i)
def pair (v : L → ℝ) (U : S) := (mass v U)^2 - mass (fun A => (v A)^2) U
def axesIn (U : S) := univ.filter (fun i : I => (axis F i).1 ≤ U)

omit [Fintype F] [DecidableEq F] in
lemma coord_test (i j : I) : (axis F j).1 ≤ coord F i ↔ j ≠ i := axis_le_plane i j

omit [Fintype F] [DecidableEq F] in
lemma coord_inj : Function.Injective (coord F) := by
  intro i j h
  by_contra hn
  have he := (coord_test (F := F) j i).mpr hn
  rw [← h, coord_test] at he
  exact he rfl

omit [Fintype F] [DecidableEq F] in
lemma coord_ne (i : I) : coord F i ≠ ⊤ := by
  intro h
  exact (coord_test (F := F) i i).mp (by rw [h]; exact le_top) rfl

lemma coord_mem (i : I) : coord F i ∈ planes F := by
  have hl := (axes_le_plane (F := F) (univ.erase i) i).mpr (notMem_erase _ _)
  have h := Submodule.finrank_mono hl
  rw [rank_axes, card_erase_of_mem (mem_univ _), card_fin] at h
  have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (coord_ne (F := F) i))
  rw [finrank_top, Module.finrank_fin_fun] at hu
  exact mem_filter.mpr ⟨mem_univ _, by unfold coord; unfold coord at hu; omega⟩

lemma plane_ne_top {U : S} (hu : U ∈ planes F) : U ≠ ⊤ := by
  intro h
  have he := (mem_filter.mp hu).2
  rw [h, finrank_top, Module.finrank_fin_fun] at he
  omega

omit [Fintype F] [DecidableEq F] in
lemma line_ne_top (A : L) : A.1 ≠ ⊤ := by
  intro h
  have he := A.2
  rw [h, finrank_top, Module.finrank_fin_fun] at he
  omega

omit [Fintype F] [DecidableEq F] in
lemma line_le {A B : L} : A.1 ≤ B.1 ↔ A = B :=
  ⟨fun h => Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (A.2.trans B.2.symm)),
    fun h => by rw [h]⟩

lemma plane_span {A B : L} (h : A ≠ B) : A.1 ⊔ B.1 ∈ planes F := by
  have hv := (sup_line_isSubspaceCover (le_top : A.1 ≤ ⊤) le_top
    (show ¬ B.1 ≤ A.1 from fun e => h (line_le.mp e).symm)).1.2
  exact mem_filter.mpr ⟨mem_univ _, by rw [← hv, A.2]⟩

lemma plane_eq {U V : S} (hu : U ∈ planes F) (hv : V ∈ planes F) (h : U ≤ V) :
    U = V := Submodule.eq_of_le_of_finrank_eq h
  ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

lemma axesIn_small {U : S} (hu : U ∈ nonCoord F) : (axesIn U).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hij
  obtain ⟨l, hil, hjl⟩ : ∃ l : I, i ≠ l ∧ j ≠ l := by
    revert hij
    clear hi hj
    fin_cases i <;> fin_cases j <;> decide
  have h := plane_span (show axis F i ≠ axis F j from fun e => hij (axis_inj e))
  have he := plane_eq h (mem_filter.mp hu).1 (sup_le (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hc := plane_eq h (coord_mem l) (sup_le ((coord_test l i).mpr hil) ((coord_test l j).mpr hjl))
  exact (mem_filter.mp hu).2 ⟨l, hc.symm.trans he⟩

lemma plane_partition (f : S → ℝ) :
    ∑ U ∈ planes F, f U = ∑ i : I, f (coord F i) + ∑ U ∈ nonCoord F, f U := by
  have he : (planes F).filter (fun U => U ∈ Set.range (coord F)) = univ.image (coord F) := by
    ext U
    simp only [mem_filter, mem_image, mem_univ, true_and, Set.mem_range]
    exact ⟨fun h => h.2, fun ⟨i, hi⟩ => ⟨hi ▸ coord_mem i, i, hi⟩⟩
  have h := sum_filter_add_sum_filter_not (planes F) (fun U => U ∈ Set.range (coord F)) f
  rw [he, sum_image coord_inj.injOn] at h
  exact h.symm

lemma axis_partition (f : L → ℝ) :
    ∑ A, f A = ∑ i : I, f (axis F i) + ∑ A ∈ other F, f A := by
  have he : univ.filter (fun A : L => A ∈ Set.range (axis F)) = univ.image (axis F) := by ext; simp
  have h := sum_filter_add_sum_filter_not univ (fun A : L => A ∈ Set.range (axis F)) f
  rw [he, sum_image (show Function.Injective (axis F) from axis_inj).injOn] at h
  exact h.symm

lemma pencil (v : L → ℝ) (A : L) :
    ∑ U ∈ planes F with A.1 ≤ U, (mass v U - v A) = (∑ B, v B) - v A := by
  let s := (univ : Finset L).erase A
  let t := (planes F).filter (fun U => A.1 ≤ U)
  have hh : ∀ B ∈ s, A.1 ⊔ B.1 ∈ t := fun B hb =>
    mem_filter.mpr ⟨plane_span (mem_erase.mp hb).1.symm, le_sup_left⟩
  rw [← sum_erase_eq_sub (mem_univ A), ← sum_fiberwise_of_maps_to
    (g := fun B : L => A.1 ⊔ B.1) hh]
  apply sum_congr rfl
  intro U hU
  have ha : A ∈ univ.filter (fun B : L => B.1 ≤ U) :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hU).2⟩
  rw [mass, ← sum_erase_eq_sub ha]
  apply sum_congr _ (fun _ _ => rfl)
  ext B
  simp only [s, mem_erase, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨⟨h.1, trivial⟩, plane_eq (plane_span h.1.symm) (mem_filter.mp hU).1
      (sup_le (mem_filter.mp hU).2 h.2)⟩, fun h => ⟨h.1.1, h.2 ▸ le_sup_right⟩⟩

omit [DecidableEq F] in
lemma pair_identity (v : L → ℝ) (U : S) :
    pair v U = ∑ A : L with A.1 ≤ U, v A * (mass v U - v A) := by
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, ← sq]
  unfold pair mass
  rw [sq]

lemma pairs_all (v : L → ℝ) :
    ∑ U ∈ planes F, pair v U = (∑ A, v A)^2 - ∑ A, (v A)^2 := by
  simp_rw [pair_identity, sum_filter]
  rw [sum_comm]
  have he : ∀ A : L, ∑ U ∈ planes F, (if A.1 ≤ U then v A * (mass v U - v A) else 0)
      = v A * ((∑ B, v B) - v A) := by
    intro A
    rw [← sum_filter, ← mul_sum, pencil]
  simp_rw [he, mul_sub, sum_sub_distrib, ← sum_mul, ← sq]

lemma off_axis (P : ProjDist F 3) (i : I) : off P (axis F i) = 0 :=
  ite_eq_left (show axis F i ∈ Set.range (axis F) from ⟨i,rfl⟩)

lemma off_nonneg (P : ProjDist F 3) (A : L) : 0 ≤ off P A := by
  unfold off
  split
  · exact le_rfl
  · exact P.nonneg _

lemma off_sum (P : ProjDist F 3) :
    ∑ A, off P A = 1 - ∑ i, p P i := by
  have h := axis_partition P.prob
  rw [P.sum_one] at h
  rw [axis_partition]
  have he : ∀ A ∈ other F, off P A = P.prob A :=
    fun A ha => ite_eq_right (mem_filter.mp ha).2
  rw [sum_congr rfl he]
  simp only [off_axis, sum_const_zero, zero_add, p]
  linarith

lemma mass_split (P : ProjDist F 3) (U : S) :
    subProb P U = (∑ i ∈ axesIn U, p P i) + mass (off P) U := by
  unfold subProb mass axesIn
  simp_rw [sum_filter]
  rw [axis_partition, axis_partition (fun A : L => if A.1 ≤ U then off P A else 0)]
  simp only [off_axis, ite_self, sum_const_zero, zero_add, p]
  congr 1
  apply sum_congr rfl
  intro A ha
  simp [off, (mem_filter.mp ha).2]

lemma coord_mass (P : ProjDist F 3) (i : I) :
    subProb P (coord F i) = (∑ j, p P j) - p P i + w P i := by
  rw [mass_split, ← sum_erase_eq_sub (mem_univ i)]
  have he : axesIn (coord F i) = univ.erase i := by ext; simp [axesIn, coord_test]
  rw [he]
  rfl

lemma off_pencil (P : ProjDist F 3) (i : I) :
    ∑ U ∈ nonCoord F with (axis F i).1 ≤ U, mass (off P) U =
      w P i + (1 - ∑ j, p P j - ∑ j, w P j) := by
  have h := pencil (off P) (axis F i)
  simp only [off_axis, sub_zero, off_sum] at h
  rw [sum_filter, plane_partition] at h
  simp only [coord_test, ← sum_filter] at h
  have he : univ.filter (fun j => i ≠ j) = univ.erase i := by ext; simp [ne_comm]
  rw [he, sum_erase_eq_sub (mem_univ i)] at h
  unfold w
  linarith

def zeros (A : L) := univ.filter (fun i : I => A.1 ≤ coord F i)

lemma zero_small (A : L) (ha : A ∈ other F) : (zeros A).card ≤ 1 := by
  unfold zeros
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hij
  obtain ⟨l, hl⟩ : ∃ l : I, ∀ m : I, m ≠ i → m ≠ j → m = l := by
    revert hij
    clear hi hj
    fin_cases i <;> fin_cases j <;> decide
  have hle : A.1 ≤ (axis F l).1 := by
    intro x hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨x l, ?_⟩
    ext m
    by_cases hm : m = l
    · subst m; simp [stdBasisVec]
    have hz : x m = 0 := by
      by_cases e : m = i
      · subst m; exact (mem_filter.mp hi).2 hx
      by_cases e' : m = j
      · subst m; exact (mem_filter.mp hj).2 hx
      exact (hm (hl m e e')).elim
    simp [stdBasisVec, hm, hz]
  exact (mem_filter.mp ha).2 ⟨l, (line_le.mp hle).symm⟩

lemma wSum (P : ProjDist F 3) :
    (∑ i, p P i) + (∑ i, w P i) ≤ 1 := by
  have he := zero_small (F := F)
  rw [← le_sub_iff_add_le', ← off_sum]
  unfold w mass
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro A _
  by_cases h : A ∈ Set.range (axis F)
  · obtain ⟨i,rfl⟩ := h; simp [off_axis]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left (off_nonneg P A)
    (by exact_mod_cast he A (mem_filter.mpr ⟨mem_univ _, h⟩))

lemma proper_split (f : S → ℝ) :
    ∑ V : S with V ≠ ⊤, f V = f ⊥ + ∑ A : L, f A.1 + ∑ U ∈ planes F, f U := by
  have he : ∑ A : L, f A.1 = ∑ V ∈ univ.filter (fun V : S => Module.finrank F V = 1), f V := by
    apply sum_bij (fun A _ => A.1)
    · exact fun A _ => mem_filter.mpr ⟨mem_univ _, A.2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun V hv => ⟨⟨V,(mem_filter.mp hv).2⟩, mem_univ _, rfl⟩
    · exact fun _ _ => rfl
  have hb : f ⊥ = ∑ V : S, if V = ⊥ then f V else 0 := by simp
  rw [he, hb, planes, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro V _
  by_cases ht : V = ⊤
  · subst V
    have hn : (⊤ : S) ≠ ⊥ := by
      intro h; have e := congrArg (fun U : S => Module.finrank F U) h; simp at e
    simp [hn]
  have hd := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [finrank_top, Module.finrank_fin_fun] at hd
  have h0 : V = ⊥ ↔ Module.finrank F V = 0 := Submodule.finrank_eq_zero.symm
  simp only [h0]
  split_ifs <;> first | omega | ring

lemma proper_restrict (f : S → ℝ) (hf : f ⊤ = 0) :
    ∑ U : S, f U = f ⊥ + ∑ A : L, f A.1 + ∑ U ∈ planes F, f U := by
  rw [← proper_split, sum_filter]
  exact sum_congr rfl fun V _ => by by_cases h : V = ⊤ <;> simp [h,hf]

lemma plane_time (P : ProjDist F 3) {U : S} (hu : U ∈ planes F) :
    occTime P U = odds (subProb P U) - mass (fun A => odds (P.prob A)) U := by
  have hn := plane_ne_top hu
  have h := sum_occTime_le_eq_inv P hn
  rw [sum_filter, proper_restrict _ (by simp [hn])] at h
  have hv : ∑ V ∈ planes F, (if V ≤ U then occTime P V else 0) = occTime P U := by
    rw [sum_eq_single U]
    · simp
    · exact fun V hV hne => ite_eq_right (fun hle => hne (plane_eq hV hu hle))
    · exact fun hnot => (hnot hu).elim
  rw [hv, ite_eq_left bot_le, occTime_bot] at h
  have he : (1 - subProb P U)⁻¹ = 1 + odds (subProb P U) := by
    have hp := sub_pos.mpr (subProb_lt_one P hn)
    unfold odds
    field_simp
    ring
  rw [he] at h
  simp_rw [show ∀ A : L, occTime P A.1 = odds (P.prob A) from
    fun A => occTime_line P A (line_ne_top A)] at h
  rw [mass, sum_filter]
  linarith

omit [Fintype F] [DecidableEq F] in
lemma num_formula (V : S) : (numOmitted V : ℝ) = 3 - (axesIn V).card := by
  have he : ∀ i : I, (axis F i).1 ≤ V ↔ stdBasisVec F i ∈ V :=
    fun _ => Submodule.span_singleton_le_iff_mem _ _
  have h : (axesIn V).card + numOmitted V = 3 := by
    unfold axesIn numOmitted
    simp_rw [he]
    rw [card_filter_add_card_filter_not, card_fin]
  exact_mod_cast (show (numOmitted V : ℝ) = 3 - (axesIn V).card from by
    have hc : ((axesIn V).card : ℝ) + numOmitted V = 3 := by exact_mod_cast h
    linarith)

lemma num_coord (i : I) : numOmitted (coord F i) = 1 := by
  have he : axesIn (coord F i) = univ.erase i := by ext; simp [axesIn, coord_test]
  have h := num_formula (coord F i)
  rw [he, card_erase_of_mem (mem_univ i), card_fin] at h
  norm_num at h
  exact_mod_cast h

lemma num_axis (i : I) : numOmitted (axis F i).1 = 2 := by
  have he : axesIn (axis F i).1 = {i} := by
    ext j
    simp only [axesIn, mem_filter, mem_univ, true_and, line_le, mem_singleton, (show Function.Injective (axis F) from axis_inj).eq_iff]
  have h := num_formula (axis F i).1
  rw [he, card_singleton] at h
  norm_num at h
  exact_mod_cast h

lemma num_other (A : L) (ha : A ∈ other F) : numOmitted A.1 = 3 := by
  have he : axesIn A.1 = ∅ := by
    ext j
    simp only [axesIn, mem_filter, mem_univ, true_and, line_le, notMem_empty, iff_false]
    exact fun e => (mem_filter.mp ha).2 ⟨j,e⟩
  have h := num_formula A.1
  rw [he, card_empty] at h
  norm_num at h
  exact_mod_cast h
lemma odds_split (P : ProjDist F 3) (U : S) :
    mass (fun A => odds (P.prob A)) U =
    (∑ i ∈ axesIn U, odds (p P i)) + mass (fun A => odds (off P A)) U := by
  unfold mass axesIn
  simp_rw [sum_filter]
  rw [axis_partition, axis_partition (fun A : L => if A.1 ≤ U then odds (off P A) else 0)]
  simp only [off_axis, show odds 0 = 0 by simp [odds], ite_self, sum_const_zero, zero_add, p]
  congr 1
  apply sum_congr rfl
  intro A ha
  simp [off, (mem_filter.mp ha).2]

lemma odds_pair {ι : Type*} [Fintype ι] (x : ι → ℝ) (h : ∀ i, 0 ≤ x i)
    (hx : ∑ i, x i < 1) :
    (∑ i, x i)^2 - ∑ i, (x i)^2 ≤ odds (∑ i, x i) - ∑ i, odds (x i) := by
  let r := ∑ i, x i
  have hr : 0 < 1 - r := sub_pos.mpr hx
  have hle : ∀ i, x i ≤ r := fun i => single_le_sum (f := x) (fun j _ => h j) (mem_univ i)
  have hh : ∀ i, (r - x i) * x i ≤ (1 / (1-r)) * x i - odds (x i) := by
    intro i
    have hd : 0 < 1 - x i := by linarith [hle i]
    have he : (1 / (1-r)) * x i - odds (x i) =
        (r - x i) * x i / ((1-r) * (1-x i)) := by unfold odds; field_simp; ring
    rw [he, le_div_iff₀ (mul_pos hr hd)]
    have hu : (1-r) * (1-x i) ≤ 1 := by
      nlinarith [mul_nonneg (h i) hr.le, hle i, h i]
    exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr (hle i)) (h i)) hu
  have ha := sum_le_sum (s := univ) (fun i _ => hh i)
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum] at ha
  simpa [r, odds, div_eq_mul_inv, sq, mul_comm] using ha

omit [DecidableEq F] in
lemma mass_on (v : L → ℝ) (U : S) (f : ℝ → ℝ) (h : f 0 = 0) :
    (∑ A : L, f (if A.1 ≤ U then v A else 0)) = mass (fun A => f (v A)) U := by
  rw [mass, sum_filter]
  exact sum_congr rfl fun A _ => by split <;> simp [h]

lemma plane_lower (P : ProjDist F 3) {U : S} (hu : U ∈ nonCoord F) :
    3 * pair (off P) U + ∑ i ∈ axesIn U, (h3 (p P i) - 2) * mass (off P) U ≤
      (numOmitted U : ℝ) * occTime P U := by
  have hm := (mem_filter.mp hu).1
  have hlt := subProb_lt_one P (plane_ne_top hm)
  let x (A : L) := if A.1 ≤ U then off P A else 0
  have hn : ∀ A, 0 ≤ x A := by intro A; unfold x; split; exact off_nonneg P A; exact le_rfl
  have hs : ∑ A, x A = mass (off P) U := (sum_filter _ _).symm
  have ho : ∑ A, odds (x A) = mass (fun A => odds (off P A)) U :=
    mass_on _ _ _ (by simp [odds])
  have hq : ∑ A, x A ^ 2 = mass (fun A => (off P A)^2) U :=
    mass_on _ _ (fun a => a^2) (by norm_num)
  rw [plane_time P hm, num_formula, odds_split, mass_split, pair]
  rw [mass_split] at hlt
  rcases (Nat.eq_zero_or_pos (axesIn U).card) with he | he
  · have he' := card_eq_zero.mp he
    simp only [he', card_empty, Nat.cast_zero, sum_empty, zero_add, sub_zero, add_zero] at hlt ⊢
    have ht := odds_pair x hn (hs ▸ hlt)
    rw [hs, ho, hq] at ht
    linarith
  · obtain ⟨i,hi⟩ := card_eq_one.mp (show (axesIn U).card = 1 by have := axesIn_small hu; omega)
    simp only [hi, card_singleton, Nat.cast_one, sum_singleton] at hlt ⊢
    have hp : 0 ≤ p P i := P.nonneg _
    have hm0 : 0 ≤ mass (off P) U := by rw [← hs]; exact sum_nonneg fun _ _ => hn _
    have ht := lem_type2_amgm hp (by linarith) x hn (by linarith)
    dsimp only at ht
    rw [hs,ho,hq] at ht
    unfold h3
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
def triple (P : ProjDist F 3) := 1 - (∑ i, p P i) - ∑ i, w P i

lemma nonCoord_lower (P : ProjDist F 3) :
    3 * ((1 - ∑ i, p P i)^2 - ∑ A, off P A ^ 2 - ∑ i, w P i ^ 2) + 3 * (∑ i, mass (fun A => off P A ^ 2) (coord F i)) +
      ∑ i, (h3 (p P i) - 2) * (w P i + triple P) ≤
      ∑ U ∈ nonCoord F, (numOmitted U : ℝ) * occTime P U := by
  have he := pairs_all (off P)
  rw [plane_partition, off_sum] at he
  have hh : ∑ i : I, pair (off P) (coord F i) =
      (∑ i, w P i ^ 2) - ∑ i, mass (fun A => off P A ^ 2) (coord F i) := by
    simp only [pair, w, sum_sub_distrib]
  have h := sum_le_sum (s := nonCoord F) (fun U hu => plane_lower P hu)
  rw [sum_add_distrib, ← mul_sum] at h
  have hc : ∑ U ∈ nonCoord F, ∑ i ∈ axesIn U, (h3 (p P i) - 2) * mass (off P) U =
      ∑ i, (h3 (p P i) - 2) * (w P i + triple P) := by
    unfold axesIn triple
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, ← mul_sum, off_pencil]
  rw [hc] at h
  linarith
lemma sum_triple (v : I → ℝ) :
    ∑ i : I, ∑ j ∈ univ.erase i, v j = 2 * ∑ j, v j := by
  simp_rw [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
  norm_num
  ring

lemma line_total (P : ProjDist F 3) :
    ∑ A : L, (numOmitted A.1 : ℝ) * occTime P A.1 =
      2 * (∑ i, odds (p P i)) + 3 * ∑ A, odds (off P A) := by
  rw [axis_partition, axis_partition (fun A => odds (off P A))]
  simp only [num_axis, off_axis, show odds 0 = 0 by simp [odds], sum_const_zero, zero_add,
    Nat.cast_ofNat, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => congrArg ((2 : ℝ) * ·)
      (occTime_line P (axis F i) (line_ne_top _))
  · apply sum_congr rfl
    intro A ha
    rw [num_other A ha, occTime_line P A (line_ne_top _), off, ite_eq_right (mem_filter.mp ha).2]
    norm_num [odds]

lemma coord_total (P : ProjDist F 3) :
    ∑ i : I, (numOmitted (coord F i) : ℝ) * occTime P (coord F i) =
      (∑ i : I, 1 / (1 - subProb P (coord F i))) - 3 -
      2 * (∑ i, odds (p P i)) - ∑ i, mass (fun A => odds (off P A)) (coord F i) := by
  have h : ∀ i : I, occTime P (coord F i) =
      1 / (1 - subProb P (coord F i)) - 1 -
      (∑ j ∈ univ.erase i, odds (p P j)) - mass (fun A => odds (off P A)) (coord F i) := by
    intro i
    rw [plane_time P (coord_mem i), odds_split,
      show axesIn (coord F i) = univ.erase i by ext; simp [axesIn, coord_test]]
    have hh := sub_pos.mpr (subProb_lt_one P (coord_ne (F := F) i))
    have he : odds (subProb P (coord F i)) = 1 / (1 - subProb P (coord F i)) - 1 := by
      unfold odds
      field_simp
      ring
    rw [he]
    ring
  simp only [num_coord, Nat.cast_one, one_mul, h, sum_sub_distrib, sum_const, card_fin,
    nsmul_eq_mul, sum_triple]
  norm_num

lemma line_lower (P : ProjDist F 3) :
    3 * (1 - ∑ i, p P i) - (∑ i, w P i) + 3 * (∑ A, off P A ^ 2) -
      3 * (∑ i, mass (fun A => off P A ^ 2) (coord F i)) ≤
      3 * (∑ A, odds (off P A)) - ∑ i, mass (fun A => odds (off P A)) (coord F i) := by
  have hlo : ∀ A : L, off P A + off P A^2 ≤ odds (off P A) := by
    intro A
    have hn := off_nonneg P A
    have hu : off P A < 1 := by
      unfold off
      split
      · norm_num
      simpa only [subProb_line] using subProb_lt_one P (line_ne_top A)
    unfold odds
    rw [le_div_iff₀ (sub_pos.mpr hu)]
    nlinarith [pow_nonneg hn 3]
  let e := fun A => odds (off P A) - off P A - off P A^2
  have he : ∀ A, 0 ≤ e A := fun A => by unfold e; linarith [hlo A]
  have hb : ∀ i : I, mass (fun A => odds (off P A)) (coord F i) ≤
      w P i + 3 * mass (fun A => off P A^2) (coord F i) + ∑ A, e A := by
    intro i
    have ht : mass e (coord F i) ≤ ∑ A, e A :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => he a)
    have hz : 0 ≤ mass (fun A => off P A^2) (coord F i) :=
      sum_nonneg fun _ _ => sq_nonneg _
    unfold w
    have hs : mass e (coord F i) = mass (fun A => odds (off P A)) (coord F i) -
        mass (off P) (coord F i) - mass (fun A => off P A^2) (coord F i) := by
      simp [mass, e, sum_sub_distrib]
    linarith
  have ha := sum_le_sum (s := univ) (fun i _ => hb i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul, e, sum_sub_distrib] at ha
  norm_num at ha
  rw [off_sum] at ha
  linarith

/-- Exact support-profile minorant of the iid total expectation. -/
theorem profile_lower (P : ProjDist F 3) :
    F3_profile (p P) (w P) ≤ ∑ i, expTau P i := by
  have htop : (numOmitted (⊤ : S) : ℝ) * occTime P ⊤ = 0 := by simp [numOmitted]
  have hbot : numOmitted (⊥ : S) = 3 := by
    have h : ∀ i : I, stdBasisVec F i ≠ 0 := by
      intro i e
      have := congr_fun e i
      simp [stdBasisVec] at this
    simp [numOmitted, h]
  rw [sum_expTau_eq_sum_numOmitted, proper_restrict _ htop, hbot, occTime_bot, line_total,
    plane_partition, coord_total]
  have ha := nonCoord_lower P
  have hb := line_lower P
  have he : (∑ i, (h3 (p P i) - 2) * (w P i + triple P)) =
      ∑ i, h3 (p P i) * (w P i + triple P) - 2 * ((∑ i, w P i) + 3 * triple P) := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const,
      card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [he] at ha
  simp only [F3_profile, ← coord_mass, Nat.cast_ofNat, mul_one]
  unfold triple at ha
  linarith only [ha,hb]

/-- Theorem 1(1) for every full-rank projective law, with no restriction on within-support masses. -/
theorem projective_stability (P : ProjDist F 3) {a : ℝ}
    (lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (hi : a < (83979090530899093136 / 10 ^ 20 : ℝ))
    (ha : P_A3 a = 0) :
    A3_of_a a + (1/6 : ℝ) * ((∑ i, (p P i - (1-a))^2) +
      ∑ i, (w P i - w2_of_a a)^2) ≤ Tavg P := by
  have h := thm_A3_global_stability lo hi ha (p P) (w P)
    (fun i => P.nonneg _) (fun i => sum_nonneg fun A _ => off_nonneg P A) (wSum P)
    (fun i => by rw [← coord_mass]; exact subProb_lt_one P (coord_ne _))
    (fun i => by unfold p; rw [← subProb_line]; exact subProb_lt_one P (line_ne_top _))
  unfold Tavg
  norm_num
  linarith only [h, profile_lower P]

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds.Three
