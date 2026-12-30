module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Quadrilateral
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.FlatPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Exact top-order pair projections
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

/-!
## The gap above the first Reed–Muller weight

Split a word of weight less than three halves of the minimum across a
varying coordinate. Induction makes the smaller slice minimum. Every
period of that slice is a period of the whole word, since otherwise
the derivative has weight at least twice the original minimum. Thus the
larger slice contains exactly one translate of the smaller.
-/

variable {n : ℕ}

theorem diff_degree (y : Cube m) {c : Cube m → ZMod 2} (hc : Degree r c) :
    Degree (r-1) (fun x => c (x ∆ y) + c x) := by
  induction y using Finset.induction_on with
  | empty =>
    have he (x : Cube m) : x ∆ ∅ = x := by ext; simp [mem_symmDiff]
    simp_rw [he,CharTwo.add_self_eq_zero]
    intro J _
    simp [anf]
  | @insert j y hj ih =>
    have he (x : Cube m) : x ∆ insert j y = flip ∅ j x ∆ y := by
      ext
      simp only [mem_symmDiff,mem_insert,mem_flip,empty_subset]
      grind
    have ht := degree_add (degree_flip (A := ∅) (by simp) j ih) (derivative_degree j hc)
    have hsum (x) : c (flip ∅ j x ∆ y) + c (flip ∅ j x) + (c (flip ∅ j x) + c x) =
        c (x ∆ insert j y) + c x := by
      rw [he,add_assoc,← add_assoc (c (flip ∅ j x)) (c (flip ∅ j x)),
        CharTwo.add_self_eq_zero,zero_add]
    simpa only [hsum] using ht

theorem support_min {D : Finset (Cube m)} (hn : n ≤ m)
    (hc : Degree (m-n) (bits D)) (hd : D.Nonempty) : 2^n ≤ D.card := by
  obtain ⟨x,hx⟩ := hd
  have h := min_weight hc ⟨x,by simp [bits,hx]⟩
  have he : univ.filter (fun x => bits D x ≠ 0) = D := by ext; simp [bits]
  rwa [he,show m-(m-n) = n by omega] at h

theorem many_period {D A : Finset (Cube m)} (hn : n ≤ m)
    (hc : Degree (m-n) (bits D)) (ha : A ⊆ D)
    (hsize : D.card < 2^n + A.card)
    (v : Cube m) (hv : ∀ x ∈ A, x ∆ v ∈ D) :
    ∀ x, x ∆ v ∈ D ↔ x ∈ D := by
  by_cases he : n = m
  · subst n
    by_cases hd : D.Nonempty
    · have h := support_min le_rfl hc hd
      have hd' : D = univ := eq_of_subset_of_card_le (subset_univ _)
        (by simpa [Fintype.card_finset] using h)
      simp [hd']
    simp [not_nonempty_iff_eq_empty.mp hd]
  let E := univ.filter (fun x => bits D (x ∆ v) + bits D x ≠ 0)
  have hh : E ⊆ (D \ A) ∪ (D \ A).image (translate v) := by
    intro x hx
    have h := (mem_filter.mp hx).2
    by_cases h₁ : x ∈ D
    · by_cases h₂ : x ∈ A
      · exact (h (by simp [bits,h₁,hv x h₂,CharTwo.add_self_eq_zero])).elim
      exact mem_union_left _ (mem_sdiff.mpr ⟨h₁,h₂⟩)
    have h₂ : x ∆ v ∈ D := by
      by_contra h'
      exact h (by simp [bits,h₁,h'])
    have hinv : x ∆ v ∆ v = x := (translate v).left_inv x
    have h₃ : x ∆ v ∉ A := by
      intro ha'
      have hd := hv _ ha'
      rw [hinv] at hd
      contradiction
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨h₂,h₃⟩,hinv⟩)
  intro x
  have hz : bits D (x ∆ v) + bits D x = 0 := by
    by_contra h
    have he' := min_weight (diff_degree v hc) ⟨x,h⟩
    rw [show m-(m-n-1) = n+1 by omega,pow_succ] at he'
    have hle := he'.trans ((card_le_card hh).trans (card_union_le _ _))
    rw [card_image_of_injective _ (translate v).injective,card_sdiff_of_subset ha] at hle
    have := card_le_card ha
    omega
  by_cases h₁ : x ∆ v ∈ D <;> by_cases h₂ : x ∈ D <;> simp [bits,h₁,h₂] at *

theorem min_period {D : Finset (Cube m)} (hn : n ≤ m)
    (hc : Degree (m-n) (bits D)) (hd : D.card = 2^n)
    {x y : Cube m} (hx : x ∈ D) (hy : y ∈ D) (z : Cube m) :
    z ∆ (x ∆ y) ∈ D ↔ z ∈ D := by
  apply many_period hn hc (singleton_subset_iff.mpr hx) (by simp [hd])
  intro t ht
  rw [mem_singleton.mp ht,show x ∆ (x ∆ y) = y by ext; simp only [mem_symmDiff]; grind]
  exact hy

def sliceBit (D : Finset (Cube m)) (j : Fin m) (b : Prop) [Decidable b] :=
  D.filter fun x => j ∈ x ↔ b

theorem degree_slice {D : Finset (Cube m)} (hc : Degree r (bits D)) (j : Fin m)
    (b : Prop) [Decidable b] : Degree (r+1) (bits (sliceBit D j b)) := by
  have hm := degree_mul_mono (K := {j}) (t := r+1) hc (by simp)
  by_cases hb : b
  · have he : bits (sliceBit D j b) = fun x => bits D x * mono {j} x := by
      funext x
      by_cases hx : x ∈ D <;> by_cases hy : j ∈ x <;> simp [bits,sliceBit,hb,hx,mono,hy]
    rwa [he]
  · have he : bits (sliceBit D j b) = fun x => bits D x + bits D x * mono {j} x := by
      funext x
      by_cases hx : x ∈ D <;> by_cases hy : j ∈ x <;>
        simp [bits,sliceBit,hb,hx,mono,hy,CharTwo.add_self_eq_zero]
    rw [he]
    exact degree_add (fun K h => hc K (by omega)) hm

theorem slice_gap {D : Finset (Cube m)} (hn : n+1 ≤ m)
    (hc : Degree (m-(n+1)) (bits D)) (hs : D.card < 3 * 2^n)
    (j : Fin m) (b : Prop) [Decidable b]
    (ha : (sliceBit D j b).card = 2^n) (hb : (sliceBit D j (¬b)).Nonempty) :
    D.card = 2^(n+1) := by
  let A := sliceBit D j b
  let B := sliceBit D j (¬b)
  have hsub : A ⊆ D := filter_subset _ _
  have hsize : D.card < 2^(n+1) + A.card := by rw [pow_succ]; change A.card = _ at ha; omega
  have hna : n ≤ m := by omega
  have hdeg : Degree (m-n) (bits A) := by
    rw [show m-n = m-(n+1)+1 by omega]
    exact degree_slice hc j b
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [show A.card = _ from ha]; positivity)
  obtain ⟨y,hy⟩ := hb
  have maps (z) (hz : z ∈ B) : A.image (translate (x ∆ z)) ⊆ B := by
    intro u hu
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hu
    have hper := many_period hn hc hsub hsize (x ∆ a)
      (fun w hw => hsub ((min_period hna hdeg ha hx ha' w).mpr hw))
    change a ∆ (x ∆ z) ∈ B
    apply mem_filter.mpr
    constructor
    · rw [show a ∆ (x ∆ z) = z ∆ (x ∆ a) by ext; simp only [mem_symmDiff]; grind]
      exact (hper z).mpr (mem_filter.mp hz).1
    · have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hz).2
      have ha'' := (mem_filter.mp ha').2
      simp only [mem_symmDiff]
      grind
  have hsplit : D.card = A.card + B.card := by
    have he : D = A ∪ B := by ext; simp only [A,B,sliceBit,mem_union,mem_filter]; tauto
    have hd : Disjoint A B := by
      apply disjoint_left.mpr
      intro t ht ht'
      have h₁ := (mem_filter.mp ht).2
      have h₂ := (mem_filter.mp ht').2
      tauto
    exact (congrArg card he).trans (card_union_of_disjoint hd)
  have he : B = A.image (translate (x ∆ y)) := by
    apply Subset.antisymm _ (maps y hy)
    intro z hz
    by_contra hne
    have hdis : Disjoint (A.image (translate (x ∆ y))) (A.image (translate (x ∆ z))) := by
      apply disjoint_left.mpr
      intro t ht ht'
      obtain ⟨a,ha',rfl⟩ := mem_image.mp ht
      obtain ⟨a',ha'',heq⟩ := mem_image.mp ht'
      apply hne
      refine mem_image.mpr ⟨x ∆ (a ∆ a'),(min_period hna hdeg ha ha' ha'' x).mpr hx,?_⟩
      change a' ∆ (x ∆ z) = a ∆ (x ∆ y) at heq
      change x ∆ (a ∆ a') ∆ (x ∆ y) = z
      ext i
      have hei := Finset.ext_iff.mp heq i
      simp only [mem_symmDiff] at hei ⊢
      grind
    have hle := card_le_card (union_subset (maps y hy) (maps z hz))
    rw [card_union_of_disjoint hdis,card_image_of_injective _ (translate _).injective,
      card_image_of_injective _ (translate _).injective] at hle
    change A.card = _ at ha
    omega
  rw [hsplit,he,card_image_of_injective _ (translate _).injective,ha,pow_succ]
  omega

theorem second_weight {D : Finset (Cube m)} (hn : n ≤ m)
    (hc : Degree (m-n) (bits D)) (hd : D.Nonempty)
    (hs : 2 * D.card < 3 * 2^n) : D.card = 2^n := by
  induction n generalizing D with
  | zero =>
    have := card_pos.mpr hd
    rw [pow_zero] at *
    omega
  | succ n ih =>
    rw [pow_succ] at hs
    have hsize : D.card < 3 * 2^n := by omega
    have hle := support_min hn hc hd
    have htwo : 1 < D.card := by
      have hp : 0 < 2^n := by positivity
      rw [pow_succ] at hle
      omega
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp htwo
    have hj : ∃ j, ¬(j ∈ x ↔ j ∈ y) := by
      by_contra! he
      exact hxy (Finset.ext he)
    obtain ⟨j,hj⟩ := hj
    have ha : (sliceBit D j (j ∈ x)).Nonempty := ⟨x,mem_filter.mpr ⟨hx,Iff.rfl⟩⟩
    have hb : (sliceBit D j (j ∉ x)).Nonempty := ⟨y,mem_filter.mpr ⟨hy,by tauto⟩⟩
    have he (b : Prop) [Decidable b] (h : (sliceBit D j b).Nonempty)
        (h' : (sliceBit D j (¬b)).Nonempty) (hl : 2 * (sliceBit D j b).card < 3 * 2^n) :
        D.card = 2^(n+1) :=
      slice_gap hn hc hsize j b (ih (by omega) (by
        rw [show m-n = m-(n+1)+1 by omega]
        exact degree_slice hc j b) h hl) h'
    have hsplit : (sliceBit D j (j ∈ x)).card + (sliceBit D j (j ∉ x)).card = D.card := by
      have ht := card_filter_add_card_filter_not (s := D) (fun z => j ∈ z ↔ j ∈ x)
      have he : sliceBit D j (j ∉ x) = D.filter (fun a => ¬ (j ∈ a ↔ j ∈ x)) := by
        ext
        simp only [sliceBit,mem_filter]
        tauto
      rw [he]
      exact ht
    by_cases h : 2 * (sliceBit D j (j ∈ x)).card < 3 * 2^n
    · exact he _ ha hb h
    exact he _ hb (by simpa [sliceBit] using ha) (by omega)

/-!
## Charging a recovery coset

Either a dual support is large, its intersection with the standard flat
has at most half the points, or it is periodic along the flat. A lower
bound on the average price of each outside coset handles the last case.
-/

theorem half_or_period {D : Finset (Cube m)} (hr : r < m)
    (hc : Degree (m-r-1) (bits D)) (hd : D.card = 2^(r+1)) (I : Cube m)
    (hh : I.powerset.card < 2 * (D ∩ I.powerset).card) :
    ∀ v ∈ I.powerset, ∀ x, x ∆ v ∈ D ↔ x ∈ D := by
  intro v hv
  let A := D ∩ I.powerset
  have sub : A.image (translate v) ⊆ I.powerset := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp (mem_inter.mp hx).2) (mem_powerset.mp hv)))
  have hi : (A ∩ A.image (translate v)).Nonempty := by
    apply card_pos.mp
    have h := card_union_add_card_inter A (A.image (translate v))
    rw [card_image_of_injective _ (translate v).injective] at h
    have hle := card_le_card (union_subset (show A ⊆ I.powerset from inter_subset_right) sub)
    change I.powerset.card < 2 * A.card at hh
    omega
  obtain ⟨y,hy⟩ := hi
  obtain ⟨ha,hb⟩ := mem_inter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have he : x ∆ (translate v x) = v := by
    change x ∆ (x ∆ v) = v
    ext; simp only [mem_symmDiff]; grind
  rw [show m-r-1 = m-(r+1) by omega] at hc
  simpa only [he] using min_period (show r+1 ≤ m by omega) hc hd
    (mem_inter.mp hx).1 (mem_inter.mp ha).1

theorem flat_average {I : Cube m} {D : Finset (Cube m)}
    (hper : ∀ v ∈ I.powerset, ∀ x, x ∆ v ∈ D ↔ x ∈ D)
    {w : Cube m → ℝ} {c : ℝ}
    (hw : ∀ x ∉ I.powerset, I.powerset.card * c ≤ ∑ v ∈ I.powerset, w (x ∆ v)) :
    ((D \ I.powerset).card : ℝ) * c ≤ ∑ x ∈ D \ I.powerset, w x := by
  let S := D \ I.powerset
  have hi (v) (hv : v ∈ I.powerset) : S.image (translate v) = S := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ (translate v).injective])
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    refine mem_sdiff.mpr ⟨(hper v hv x).mpr (mem_sdiff.mp hx).1,?_⟩
    intro h
    apply (mem_sdiff.mp hx).2
    have he : translate v x ∆ v = x := (translate v).left_inv x
    rw [← he]
    exact mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp h) (mem_powerset.mp hv)))
  have h := sum_le_sum (s := S) fun x hx => hw x (mem_sdiff.mp hx).2
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  have he (v) (hv : v ∈ I.powerset) : ∑ x ∈ S, w (x ∆ v) = ∑ x ∈ S, w x := by
    simpa only [hi v hv] using!
      (sum_image (f := w) ((translate v).injective.injOn (s := S))).symm
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by rw [card_powerset]; positivity)

theorem flat_charge (hr : r < m) {I : Object r m} {w : Cube m → ℝ} {b z c p : ℝ}
    (hn : ∀ x, 0 ≤ w x) (hl : ∀ x ∉ I.val.powerset, z ≤ w x)
    (hu : ∀ x ∈ I.val.powerset, w x ≤ b)
    (hw : ∀ x ∉ I.val.powerset, I.val.powerset.card * c ≤ ∑ v ∈ I.val.powerset, w (x ∆ v))
    (hz : 0 ≤ z) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : p = ∑ x ∈ I.val.powerset, w x)
    (hhigh : p ≤ (3 * 2^r - 2^I.val.card)*z)
    (hlow : 2^I.val.card * b ≤ (2 * 2^(r+1) - 2^I.val.card)*z)
    (havg : p ≤ (2^(r+1) - 2^I.val.card)*c)
    (R) (hR : Recover (monomial r m) I R) : p ≤ ∑ x ∈ R, w x := by
  by_cases he : R = I.val.powerset
  · rw [he,hp]
  let V := I.val.powerset
  let D := R ∆ V
  have eq : bits D = fun x => bits R x + bits V x := by
    funext x
    by_cases a : x ∈ R <;> by_cases b : x ∈ V <;>
      simp [D,bits,mem_symmDiff,a,b,CharTwo.add_self_eq_zero]
  have hdeg : Degree (m-r-1) (bits D) := by rw [eq]; exact (coset I hr).mp hR
  have hd : D.Nonempty := by
    obtain ⟨x,hx⟩ := bits_ne he
    have hh : bits D x ≠ 0 := by rw [eq]; exact hx
    exact ⟨x,by by_contra hn'; simp [bits,hn'] at hh⟩
  have ho : D \ V ⊆ R := by
    intro x hx
    simp only [D,mem_symmDiff,mem_sdiff] at hx
    tauto
  have hcard : ((D \ V).card : ℝ) + (D ∩ V).card = D.card := by
    exact_mod_cast card_sdiff_add_card_inter D V
  have hsize : (V.card : ℝ) = 2^I.val.card := by simp [V]
  have hle : ((D ∩ V).card : ℝ) ≤ 2^I.val.card := by
    rw [← hsize]
    exact_mod_cast card_le_card (show D ∩ V ⊆ V from inter_subset_right)
  have hcharge : ((D \ V).card : ℝ) * z ≤ ∑ x ∈ D \ V, w x := by
    simpa using sum_le_sum (s := D \ V) (fun x hx => hl x (mem_sdiff.mp hx).2)
  have hsub := sum_le_sum_of_subset_of_nonneg ho (f := w) (fun x _ _ => hn _)
  by_cases hbig : 3 * 2^r ≤ D.card
  · have hbig' : 3 * (2:ℝ)^r ≤ D.card := by exact_mod_cast hbig
    exact hhigh.trans ((mul_le_mul_of_nonneg_right (by linarith) hz).trans (hcharge.trans hsub))
  have hm := second_weight (show r+1 ≤ m by omega)
    (show Degree (m-(r+1)) (bits D) by rw [← Nat.sub_sub]; exact hdeg) hd
    (by rw [pow_succ]; omega)
  have hm' : (D.card : ℝ) = 2^(r+1) := by exact_mod_cast hm
  by_cases hh : V.card < 2 * (D ∩ V).card
  · have hi := flat_average (half_or_period hr hdeg hm I.val hh) hw
    exact havg.trans ((mul_le_mul_of_nonneg_right (by linarith) hc).trans (hi.trans hsub))
  have hh' : 2 * ((D ∩ V).card : ℝ) ≤ 2^I.val.card := by
    rw [← hsize]
    exact_mod_cast le_of_not_gt hh
  have hi : (∑ x ∈ D ∩ V, w x) ≤ ((D ∩ V).card : ℝ)*b := by
    simpa using sum_le_sum (s := D ∩ V) (fun x hx => hu x (mem_inter.mp hx).2)
  have hsplit : (D \ V) ∪ (V \ (D ∩ V)) = R := by
    ext; simp only [mem_union,mem_sdiff,mem_inter,D,mem_symmDiff]; tauto
  have hdis : Disjoint (D \ V) (V \ (D ∩ V)) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [← hsplit,sum_union hdis,sum_sdiff_eq_sub inter_subset_right]
  change p = ∑ x ∈ V, w x at hp
  linarith [mul_le_mul_of_nonneg_right hh' hb,mul_le_mul_of_nonneg_right
    (show 2 * 2^(r+1) - 2^I.val.card ≤ 2 * ((D \ V).card : ℝ) by linarith) hz]

/-!
## Individual rates inside a coordinate flat

For a coordinate block containing the requested object, count all
minimum complementary routes in the block. A controlled toggle makes
the count constant outside the object's standard recovery.
-/

theorem local_budget (hr : r < m) {I : Object r m} {U : Cube m} (hi : I.val ⊆ U)
    (hu : r+1 ≤ U.card) {w : Cube m → ℝ} {p : Object r m → ℝ}
    (hp : Dual (monomial r m) w p) :
    (2^U.card - 2^I.val.card) * p I ≤
      (2^(r+1) - 2^I.val.card) * ((∑ x ∈ U.powerset, w x) - ∑ x ∈ I.val.powerset, w x) := by
  classical
  let S := U.powerset \ I.val.powerset
  let H := S.powerset.filter fun R =>
      Recover (monomial r m) I R ∧ R.card + 2^I.val.card = 2^(r+1)
  let L := fun x => ∑ R ∈ H, mark R x
  have memH (R) : R ∈ H ↔ R ⊆ S ∧ Recover (monomial r m) I R ∧
      R.card + 2^I.val.card = 2^(r+1) := by simp [H]
  have hcard (R) (hR : R ∈ H) : (R.card : ℝ) = 2^(r+1)-2^I.val.card := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast ((memH R).mp hR).2.2
  have hH : 0 < (H.card : ℝ) := by
    obtain ⟨T,hT,htu,ht⟩ := exists_subsuperset_card_eq hi
      (le_trans I.property (Nat.le_succ _)) hu
    apply Nat.cast_pos.mpr
    apply card_pos.mpr
    refine ⟨T.powerset \ I.val.powerset,(memH _).mpr ⟨sdiff_subset_sdiff_left _ (flat_sub htu),
      complement_route hr I hT ht,?_⟩⟩
    rw [← card_powerset,card_sdiff_add_card_eq_card (flat_sub hT),card_powerset,ht]
  have flipL (a) (ha : a ∉ I.val) (j) (hj : j ∈ U) (he : j ≠ a) (x) :
      L (flip {a} j x) = L x := by
    let g := change {a} j (by simpa)
    have hst : Stabilizes I.val U g := shear_stabilizes he ⟨fun h => (ha h).elim,fun _ => hj⟩
    let f := fun R : Finset (Cube m) => R.image g
    have hmap (R) (hR : R ∈ H) : f R ∈ H := by
      obtain ⟨hs,hrec,hk⟩ := (memH _).mp hR
      refine (memH _).mpr ⟨?_,recover_shear hr I a j he (fun h => (ha h).elim) hrec,?_⟩
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        have hh := hs hz
        simpa only [S,mem_sdiff,mem_powerset,hst.2.1,hst.2.2] using hh
      · unfold f; rwa [card_image_of_injective _ g.injective]
    have hinv (R) : f (f R) = R := by
      unfold f
      rw [image_image,show g ∘ g = id by funext z; exact g.left_inv z,image_id]
    have himage : H.image f = H := by
      apply eq_of_subset_of_card_le
      · exact image_subset_iff.mpr hmap
      · rw [card_image_of_injective _ (Function.LeftInverse.injective (show Function.LeftInverse f f from hinv))]
    change ∑ R ∈ H, mark R (g x) = _
    rw [← himage,sum_image (Function.LeftInverse.injective (show Function.LeftInverse f f from hinv)).injOn]
    exact sum_congr rfl fun R _ => by simp [mark,f,g.injective.mem_finset_image]
  have const (x) (hx : x ∈ S) : L x = L U := by
    obtain ⟨a,hax,ha⟩ := not_subset.mp (mt mem_powerset.mpr (mem_sdiff.mp hx).2)
    have hxu := mem_powerset.mp (mem_sdiff.mp hx).1
    have h (y : Cube m) (h₁ : y ⊆ U) (h₂ : a ∈ y) : L y = L {a} := by
      have he := reduce_weight a U (flipL a ha) y h₂
      rwa [show y \ U.erase a = {a} by ext; simp only [mem_sdiff,mem_erase,mem_singleton]; grind] at he
    exact (h x hxu hax).trans (h U Subset.rfl (hxu hax)).symm
  have cost (v : Cube m → ℝ) :
      ∑ R ∈ H, ∑ x ∈ R, v x = (∑ x ∈ S, v x) * L U := by
    have h (R) (hR : R ∈ H) : ∑ x ∈ R, v x = ∑ x ∈ S, v x * mark R x := by
      have he : S.filter (fun x => x ∈ R) = R :=
        filter_mem_eq_inter.trans (inter_eq_right.mpr ((memH R).mp hR).1)
      simp_rw [mark,mul_ite,mul_one,mul_zero]
      rw [← sum_filter,he]
    rw [sum_congr rfl h,sum_comm,sum_mul]
    exact sum_congr rfl fun x hx => by rw [← mul_sum]; exact congrArg (v x * ·) (const x hx)
  have hs : (S.card : ℝ) = 2^U.card - 2^I.val.card := by
    unfold S
    rw [card_sdiff_of_subset (flat_sub hi),Nat.cast_sub (card_le_card (flat_sub hi))]
    simp
  have hh := cost (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [sum_congr rfl hcard,sum_const,nsmul_eq_mul,hs] at hh
  have hw := sum_le_sum (s := H) fun R hR => hp _ _ ((memH _).mp hR).2.1
  rw [sum_const,nsmul_eq_mul,cost] at hw
  have hn : (0:ℝ) ≤ 2^U.card - 2^I.val.card := by rw [← hs]; positivity
  apply le_of_mul_le_mul_left _ hH
  rw [mul_left_comm,← mul_assoc (H.card : ℝ),hh]
  have hv := mul_le_mul_of_nonneg_left hw hn
  unfold S at hv
  rw [sum_sdiff_eq_sub (flat_sub hi)] at hv
  linarith

theorem top_corner (hr : r < m) {I J : Object r m} (hj : J.val.card = r)
    (hl : I.val.card < J.val.card) (hu : r+1 ≤ (I.val ∪ J.val).card) :
    PairProjection I J (intercept r (I.val ∪ J.val).card I.val.card)
      ((2^m - 2^(I.val ∪ J.val).card) / 2^r) := by
  let U := I.val ∪ J.val
  have hne : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  have hi := pow_step I.property
  have hn : (0:ℝ) ≤ 2^m - 2^U.card := sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num)
    (by simpa using card_le_univ U))
  apply (six_orbits hr I J (intercept_pos (by omega) I.property).le
    (div_nonneg hn (by positivity : (0:ℝ) ≤ 2^r))).mpr
  refine ⟨fun h => (hne h).elim,?_⟩
  intro w p _ _ hp
  rw [pair_sum_demand hne]
  have h₁ := hp _ _ (standard_recovery I)
  have h₂ := local_budget hr (I := I) (U := U) subset_union_left hu hp
  have h₃ := top_budget (I := J) (J := U) hj subset_union_right hp
  have h₄ : p I * ((2^U.card - 2^I.val.card) / (2^(r+1) - 2^I.val.card)) ≤
      (∑ x ∈ U.powerset,w x) - ∑ x ∈ I.val.powerset,w x := by
    rw [← mul_div_assoc,div_le_iff₀ hi]
    linarith
  have h₅ : p J * ((2^m - 2^U.card) / 2^r) ≤ (∑ x,w x) - ∑ x ∈ U.powerset,w x := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < 2^r)]
    linarith
  unfold intercept
  rw [mul_add,mul_one]
  unfold U at *
  linarith

/-!
## Four prices for the extra facet when the larger object has top order
-/

structure TopPrices (s t u d c p a b z : ℝ) : Prop where
  le_c : c ≤ 1
  pos_c : 0 < c
  pos_z : 0 ≤ z
  le_z : z ≤ 1
  za : z ≤ a
  zb : z ≤ b
  stdI : (s-d)*a = p
  stdJ : (t-d)*b = t
  meanI : d*b + (s-d)*z = s*c
  meanJ : d*a + (t-d)*z = t
  bigI : p ≤ (3*t-s)*z
  bigJ : t ≤ (3*t-t)*z
  lowI : s*a ≤ (2*(2*t)-s)*z
  lowJ : t*b ≤ (2*(2*t)-t)*z
  avgI : p = (2*t-s)*c
  slope : p * (u+2*t-2*s) = u*(2*t-s)

theorem make_prices {s t u d : ℝ} (hd : 0 < d) (hs : 4*d ≤ s) (ht : 2*s ≤ t)
    (hu : s*t = u*d) :
    ∃ c p a b z, TopPrices s t u d c p a b z := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have hsd : 0 < s-d := by linarith
  have htd : 0 < t-d := by linarith
  have hu' : 4*t ≤ u := by
    apply le_of_mul_le_mul_right _ hd
    nlinarith
  have hv : 0 < u+2*t-2*s := by linarith
  let c := u/(u+2*t-2*s)
  let p := (2*t-s)*c
  let a := p/(s-d)
  let b := t/(t-d)
  let z := (t-d*a)/(t-d)
  have ce : (u+2*t-2*s)*c = u := mul_div_cancel₀ _ hv.ne'
  have ch : c ≤ 1 := (div_le_one hv).mpr (by linarith)
  have cl : 2 ≤ 3*c := by
    apply le_of_mul_le_mul_left _ hv
    linarith
  have cp : 0 < c := by linarith
  have ae : (s-d)*a = p := mul_div_cancel₀ _ hsd.ne'
  have be : (t-d)*b = t := mul_div_cancel₀ _ htd.ne'
  have ze : (t-d)*z = t-d*a := mul_div_cancel₀ _ htd.ne'
  have bh : 3*b ≤ 4 := by
    apply le_of_mul_le_mul_left _ htd
    linarith
  have bl : 1 ≤ b := by
    apply le_of_mul_le_mul_left _ htd
    linarith
  have pe : p = (2*t-s)*c := rfl
  have ah : s*a ≤ 4/3*p := by
    have ap : 0 < a := div_pos (mul_pos (by linarith) cp) hsd
    nlinarith [mul_le_mul_of_nonneg_right hs ap.le]
  have al : 1 ≤ a := by
    apply le_of_mul_le_mul_left _ hsd
    nlinarith [mul_le_mul_of_nonneg_right cl (show 0 ≤ 2*t-s by linarith)]
  have mi : d*b + (s-d)*z = s*c := by
    apply mul_left_cancel₀ htd.ne'
    have hce := congrArg (fun x => d*x) ce
    have hst := congrArg (fun x => x*c) hu
    have h₁ : d*((t-d)*b) = d*t := by rw [be]
    have h₂ : (s-d)*((t-d)*z) = (s-d)*(t-d*a) := by rw [ze]
    have h₃ : d*((s-d)*a) = d*((2*t-s)*c) := by rw [ae,pe]
    linarith
  have zh : z ≤ 1 := by
    apply le_of_mul_le_mul_left _ htd
    nlinarith
  have bc : s*b ≤ (s+2*d)*c := by
    apply le_of_mul_le_mul_left _ htd
    have hce : d*((u+2*t-2*s)*c) = d*u := by rw [ce]
    have hst : s*t*c = u*d*c := by rw [hu]
    have hb : s*((t-d)*b) = s*t := by rw [be]
    have hpos := mul_nonneg (mul_nonneg hd.le (show 0 ≤ s-2*d by linarith)) cp.le
    linarith
  have zl : 5*c ≤ 6*z := by
    apply le_of_mul_le_mul_left _ (mul_pos hs' hsd)
    have h₁ := mul_le_mul_of_nonneg_left bc hd.le
    have h₂ : s*(d*b+(s-d)*z) = s*(s*c) := by rw [mi]
    have h₃ := mul_nonneg (show 0 ≤ s*(s-d)-12*d*d by
      nlinarith [mul_nonneg (show 0 ≤ s-4*d by linarith) (show 0 ≤ s+3*d by linarith)]) cp.le
    linarith
  have zp : 0 ≤ z := by linarith
  refine ⟨c,p,a,b,z,ch,cp,zp,zh,by linarith,by linarith,ae,be,mi,by linarith,
    ?_,?_,?_,?_,pe,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left zl (show 0 ≤ 3*t-s by linarith),
      mul_nonneg ht'.le cp.le,mul_nonneg hs'.le cp.le]
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2*z by linarith) ht'.le]
  · nlinarith [mul_le_mul_of_nonneg_left zl (show 0 ≤ 4*t-s by linarith),
      mul_nonneg ht'.le cp.le,mul_nonneg hs'.le cp.le]
  · nlinarith [mul_le_mul_of_nonneg_left (show b ≤ 3*z by linarith) ht'.le]
  · rw [pe,mul_assoc,mul_comm c,ce,mul_comm]

noncomputable def topPrice (I J : Cube m) (a b z : ℝ) (x : Cube m) : ℝ :=
  if x ⊆ I then if x ⊆ J then 0 else a
  else if x ⊆ J then b else if x ⊆ I ∪ J then z else 1

theorem top_swap (I J : Cube m) (a b z : ℝ) :
    topPrice I J a b z = topPrice J I b a z := by
  funext x
  unfold topPrice
  rw [union_comm J I]
  split_ifs <;> rfl

theorem top_std (I J : Cube m) (a b z : ℝ) :
    ∑ x ∈ I.powerset, topPrice I J a b z x = (2^I.card-2^(I ∩ J).card)*a := by
  have hsub := flat_sub (show I ∩ J ⊆ I from inter_subset_left)
  rw [← sum_sdiff hsub]
  have hz : ∑ x ∈ (I ∩ J).powerset, topPrice I J a b z x = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hh := subset_inter_iff.mp (mem_powerset.mp hx)
    simp [topPrice,hh.1,hh.2]
  rw [hz,add_zero]
  apply constant_diff inter_subset_left
  intro x hx
  have hi := mem_powerset.mp (mem_sdiff.mp hx).1
  have hj : ¬ x ⊆ J := fun h => (mem_sdiff.mp hx).2 (mem_powerset.mpr (subset_inter hi h))
  simp [topPrice,hi,hj]

theorem shift_sum {I : Cube m} {x : Cube m} (hx : x ⊆ I) (f : Cube m → ℝ) :
    ∑ v ∈ I.powerset, f (v ∆ x) = ∑ v ∈ I.powerset, f v := by
  have hi : I.powerset.image (translate x) = I.powerset := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ (translate x).injective])
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr (symmDiff_subset_union.trans (union_subset (mem_powerset.mp hv) hx))
  simpa only [hi] using! (sum_image (f := f) ((translate x).injective.injOn (s := I.powerset))).symm

theorem top_mean {I J : Cube m} {a b z c : ℝ}
    (he : 2^(I ∩ J).card * b + (2^I.card - 2^(I ∩ J).card)*z = 2^I.card * c)
    (hc : c ≤ 1) (x : Cube m) (hx : x ∉ I.powerset) :
    I.powerset.card * c ≤ ∑ v ∈ I.powerset, topPrice I J a b z (x ∆ v) := by
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have hi (v) (hv : v ⊆ I) : ¬ x ∆ v ⊆ I := by
    intro h
    apply hx
    apply mem_powerset.mpr
    intro j hj
    by_cases h' : j ∈ v
    · exact hv h'
    exact h (mem_symmDiff.mpr (.inl ⟨hj,h'⟩))
  by_cases hu : x ⊆ I ∪ J
  · have hs : x \ J ⊆ I := fun _ h =>
      (mem_union.mp (hu (mem_sdiff.mp h).1)).resolve_right (mem_sdiff.mp h).2
    rw [← he,← shift_sum hs (fun v => topPrice I J a b z (x ∆ v))]
    let f := fun v : Cube m => if v ∈ (I ∩ J).powerset then b else z
    have eq (v) (hv : v ∈ I.powerset) : topPrice I J a b z (x ∆ (v ∆ (x \ J))) = f v := by
      have h := mem_powerset.mp hv
      have h₁ := symmDiff_subset_union.trans (union_subset h hs)
      have h₂ := symmDiff_subset_union.trans (union_subset hu (h₁.trans subset_union_left))
      have h₃ : x ∆ (v ∆ (x \ J)) ⊆ J ↔ v ⊆ J := by
        simp only [Finset.subset_iff,mem_symmDiff,mem_sdiff]
        grind
      simp [topPrice,hi _ h₁,h₂,h₃,f,subset_inter_iff,h]
    rw [sum_congr rfl eq]
    have hsub := flat_sub (show I ∩ J ⊆ I from inter_subset_left)
    rw [← sum_sdiff hsub]
    have h₁ : ∑ x ∈ I.powerset \ (I ∩ J).powerset, f x =
        (2^I.card - 2^(I ∩ J).card)*z :=
      constant_diff inter_subset_left (fun x hx => ite_eq_right (mem_sdiff.mp hx).2)
    have h₂ : ∑ x ∈ (I ∩ J).powerset, f x = 2^(I ∩ J).card * b := by
      refine (sum_congr rfl (g := fun _ => b) (fun x hx => ite_eq_left hx)).trans ?_
      simp
    rw [h₁,h₂,add_comm]
  · have eq (v) (hv : v ∈ I.powerset) : topPrice I J a b z (x ∆ v) = 1 := by
      have h := mem_powerset.mp hv
      have h₁ : ¬ x ∆ v ⊆ I ∪ J := by
        intro h'
        apply hu
        intro j hj
        by_cases he : j ∈ v
        · exact mem_union_left _ (h he)
        exact h' (mem_symmDiff.mpr (.inl ⟨hj,he⟩))
      simp [topPrice,hi _ h,h₁,show ¬ x ∆ v ⊆ J from fun he => h₁ (he.trans subset_union_right)]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem top_total {I J : Cube m} {a b z : ℝ}
    (hb : (2^J.card - 2^(I ∩ J).card)*b = 2^J.card)
    (hz : 2^(I ∩ J).card*a + (2^J.card-2^(I ∩ J).card)*z = 2^J.card) :
    ∑ x, topPrice I J a b z x = 2^m := by
  let U := I ∪ J
  let T := (I ∩ J)
  let w := topPrice I J a b z
  have hu : 2^U.card * (2:ℝ)^T.card = 2^I.card * 2^J.card := by
    rw [← pow_add,← pow_add,show U.card + T.card = _ from card_union_add_card_inter I J]
  have hj : ∑ x ∈ J.powerset, w x = 2^J.card := by
    unfold w
    rw [top_swap,top_std,inter_comm,hb]
  have hs : ∑ x ∈ U.powerset \ J.powerset, w x = 2^U.card - 2^J.card := by
    have hi : I.powerset \ T.powerset ⊆ U.powerset \ J.powerset := by
      intro x hx
      have h := mem_powerset.mp (mem_sdiff.mp hx).1
      refine mem_sdiff.mpr ⟨mem_powerset.mpr (h.trans subset_union_left),?_⟩
      exact fun he => (mem_sdiff.mp hx).2 (mem_powerset.mpr (subset_inter h (mem_powerset.mp he)))
    have ha : ∑ x ∈ I.powerset \ T.powerset, w x = (2^I.card - 2^T.card)*a := by
      refine constant_diff inter_subset_left fun x hx => ?_
      have h := mem_powerset.mp (mem_sdiff.mp hx).1
      have h' : ¬ x ⊆ J := fun he =>
        (mem_sdiff.mp hx).2 (mem_powerset.mpr (subset_inter h he))
      simp [w,topPrice,h,h']
    rw [← sum_sdiff hi,ha]
    have he (x) (hx : x ∈ (U.powerset \ J.powerset) \ (I.powerset \ T.powerset)) : w x = z := by
      have h := (mem_sdiff.mp hx).1
      have hu := mem_powerset.mp (mem_sdiff.mp h).1
      have hj := mt mem_powerset.mpr (mem_sdiff.mp h).2
      have hn : ¬ x ⊆ I := fun he => (mem_sdiff.mp hx).2 (mem_sdiff.mpr
        ⟨mem_powerset.mpr he,fun h' => hj ((mem_powerset.mp h').trans inter_subset_right)⟩)
      simp [w,topPrice,hn,hj,show x ⊆ I ∪ J from hu]
    have h₁ := flat_sub (show J ⊆ U from subset_union_right)
    have h₂ := flat_sub (show T ⊆ I from inter_subset_left)
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_sdiff_of_subset hi,
      Nat.cast_sub (card_le_card hi),card_sdiff_of_subset h₁,card_sdiff_of_subset h₂,
      Nat.cast_sub (card_le_card h₁),Nat.cast_sub (card_le_card h₂)]
    simp only [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_left_cancel₀ (show (2:ℝ)^T.card ≠ 0 by positivity)
    have hz' : 2^T.card*a + (2^J.card-2^T.card)*z = 2^J.card := hz
    have h₃ : (2^I.card-2^T.card)*(2^T.card*a + (2^J.card-2^T.card)*z) =
        (2^I.card-2^T.card)*2^J.card := by rw [hz']
    have h₄ : 2^U.card * (2:ℝ)^T.card*z = 2^I.card * 2^J.card*z := by rw [hu]
    linarith
  have h₀ (x) (hx : x ∈ univ \ U.powerset) : w x = 1 := by
    have hu : ¬ x ⊆ I ∪ J := mt mem_powerset.mpr (mem_sdiff.mp hx).2
    simp [w,topPrice,hu,show ¬ x ⊆ J from fun h => hu (h.trans subset_union_right),
      show ¬ x ⊆ I from fun h => hu (h.trans subset_union_left)]
  change ∑ x, w x = _
  rw [← sum_sdiff (subset_univ U.powerset),sum_congr rfl h₀,sum_const,nsmul_eq_mul,mul_one,
    card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),
    card_univ,Fintype.card_finset,Fintype.card_fin,card_powerset,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,← sum_sdiff (flat_sub (show J ⊆ U from subset_union_right)),hs,hj]
  ring

theorem top_standard_upper (I J : Cube m) {a b z : ℝ} (ha : 0 ≤ a) :
    ∀ x ∈ I.powerset, topPrice I J a b z x ≤ a := by
  intro x hx
  unfold topPrice
  rw [ite_eq_left (mem_powerset.mp hx)]
  split <;> first | assumption | exact le_rfl

theorem top_floor (I J : Cube m) {a b z : ℝ} (hz : z ≤ 1) (hb : z ≤ b) :
    ∀ x ∉ I.powerset, z ≤ topPrice I J a b z x := by
  intro x hx
  unfold topPrice
  rw [ite_eq_right (mt mem_powerset.mpr hx)]
  split_ifs <;> first | assumption | exact le_rfl

theorem top_facet (hr : r < m) {I J : Object r m} (hj : J.val.card = r)
    (hl : I.val.card < J.val.card) (hk : 2 ≤ (I.val \ J.val).card)
    {x y : ℝ} (hp : PairProjection I J x y) :
    (2^(I.val ∪ J.val).card * (2^(r+1) - 2^I.val.card) /
      (2^(I.val ∪ J.val).card + 2^(r+1) - 2 * 2^I.val.card)) * x + 2^r*y ≤ 2^m := by
  let s := (2:ℝ)^I.val.card
  let t := (2:ℝ)^J.val.card
  let u := (2:ℝ)^(I.val ∪ J.val).card
  let d := (2:ℝ)^(I.val ∩ J.val).card
  have hd : 0 < d := by unfold d; positivity
  have hs : 4*d ≤ s := by
    have hh := card_sdiff_add_card_inter I.val J.val
    unfold d s
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ht : 2*s ≤ t := by
    unfold s t
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hl
  have hu : s*t = u*d := by
    unfold s t u d
    rw [← pow_add,← pow_add,card_union_add_card_inter]
  obtain ⟨c,p,a,b,z,h⟩ := make_prices hd hs ht hu
  let w := topPrice I.val J.val a b z
  have ha := h.pos_z.trans h.za
  have hb := h.pos_z.trans h.zb
  have hn (x) : 0 ≤ w x := by
    unfold w topPrice
    split_ifs <;> first | assumption | exact le_rfl | exact h.pos_z | exact zero_le_one
  have hv : 2^(r+1) = 2*t := by unfold t; rw [hj,pow_succ,mul_comm]
  have ht' : (2:ℝ)^r = t := by unfold t; rw [hj]
  have hi : ∀ R, Recover (monomial r m) I R → p ≤ ∑ x ∈ R, w x := by
    refine flat_charge hr hn (top_floor _ _ h.le_z h.zb) (top_standard_upper _ _ ha)
      (top_mean h.meanI h.le_c) h.pos_z ha h.pos_c.le ?_ ?_ ?_ ?_
    · unfold w; rw [top_std]; exact h.stdI.symm
    · rw [ht']; exact h.bigI
    · rw [hv]; exact h.lowI
    · rw [hv]; exact h.avgI.le
  have hj' : ∀ R, Recover (monomial r m) J R → t ≤ ∑ x ∈ R, w x := by
    have he : 2^(J.val ∩ I.val).card * a + (2^J.val.card - 2^(J.val ∩ I.val).card)*z =
        2^J.val.card * 1 := by rw [inter_comm,mul_one]; exact h.meanJ
    have hw : w = topPrice J.val I.val b a z := top_swap _ _ _ _ _
    rw [hw] at hn ⊢
    refine flat_charge hr hn (top_floor _ _ h.le_z h.za) (top_standard_upper _ _ hb)
      (top_mean he le_rfl) h.pos_z hb zero_le_one ?_ ?_ ?_ ?_
    · rw [top_std,inter_comm]; exact h.stdJ.symm
    · rw [ht']; exact h.bigJ
    · rw [hv]; exact h.lowJ
    · rw [hv,mul_one]; change t ≤ 2*t-t; linarith
  have hne : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  have hp' := pair_bound hne hp w hn hi hj'
  have hpos : 0 < u+2*t-2*s := by
    have hu' : 0 < u := by unfold u; positivity
    linarith
  have heq : u*(2*t-s)/(u+2*t-2*s) = p := (div_eq_iff hpos.ne').mpr h.slope.symm
  rw [hv,ht',heq]
  exact hp'.trans_eq (top_total h.stdJ h.meanJ)

theorem top_polytope (hr : r+2 ≤ m) {I J : Object r m} (hj : J.val.card = r)
    (hl : I.val.card < J.val.card) (hk : 2 ≤ (I.val \ J.val).card) :
    pairRegion I J = quad (intercept r m I.val.card) (intercept r m J.val.card)
      (intercept r (I.val ∪ J.val).card I.val.card)
      ((2^m - 2^(I.val ∪ J.val).card) / 2^r) := by
  let U := I.val ∪ J.val
  have hu : r+1 ≤ U.card := by
    have he : U = (I.val \ J.val) ∪ J.val := by ext; simp [U]
    rw [he,card_union_of_disjoint sdiff_disjoint]
    omega
  have h : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  have hr' : r < m := by omega
  apply Set.Subset.antisymm _ (pair_hull hr' h (top_corner hr' hj hl hu))
  rintro ⟨x,y⟩ hp
  change PairProjection I J x y at hp
  have h₁ := pair_distance hr' hl hp
  have h₂ := top_facet hr' hj hl hk hp
  have hi := pow_step I.property
  have ht : 0 < (2:ℝ)^r := by positivity
  have hz := intercept_pos (show r < U.card from hu) I.property
  have hn : (0:ℝ) ≤ 2^m - 2^U.card := sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num)
    (by simpa using card_le_univ U))
  have hy := div_nonneg hn ht.le
  let c := (2:ℝ)^U.card * (2^(r+1)-2^I.val.card) / (2^U.card + 2^(r+1) - 2*2^I.val.card)
  have he (n : ℕ) : (2^(r+1)-2^I.val.card)*intercept r n I.val.card =
      2^n+2^(r+1)-2*2^I.val.card := by
    unfold intercept
    rw [mul_add,mul_div_cancel₀ _ hi.ne']
    ring
  have ht' : (2:ℝ)^r*intercept r m J.val.card = 2^m := by
    rw [hj]
    unfold intercept
    rw [pow_succ,show (2:ℝ)^r*2-2^r = 2^r by ring,mul_add,mul_div_cancel₀ _ ht.ne']
    ring
  have hq : c * intercept r U.card I.val.card = 2^U.card := by
    unfold c
    rw [← he U.card]
    field_simp
  have hh : (2:ℝ)^(r+1)-2^J.val.card = 2^r := by rw [hj,pow_succ]; ring
  rw [hh] at h₁
  obtain ⟨f,hf,rfl,rfl⟩ := hp
  apply inside_quad (b := (2:ℝ)^r) (c := c) (intercept_pos hr' I.property)
    (intercept_pos hr' J.property) hz.le hy (add_pos_of_pos_of_nonneg hz hy)
    hi ht (hf.nonneg _) (hf.nonneg _)
  · rw [mul_div_cancel₀ _ ht.ne',he,he]
    ring
  · rw [hq,mul_div_cancel₀ _ ht.ne',ht']
    ring
  · rwa [he]
  · rwa [ht']

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
