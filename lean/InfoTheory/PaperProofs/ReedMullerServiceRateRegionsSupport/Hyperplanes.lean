module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Inversion
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Parity cuts and averages over hyperplanes inside a coordinate flat

The normal may be any nonempty subset of the free coordinates. Summing
over these normals lets one separate the price of a smaller coordinate
flat from the price of the ambient flat.
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {r m : ℕ}

def dot (A x : Cube m) : ZMod 2 := ∑ j ∈ A, mono {j} x

def plane (J A : Cube m) := J.powerset.filter (fun x => dot A x = 0)

theorem dot_eq (A x : Cube m) : dot A x = ((A ∩ x).card : ZMod 2) := by
  have h : A.filter (fun j => j ∈ x) = A ∩ x := by ext; simp
  simp only [dot,mono,singleton_subset_iff,← sum_filter,h,sum_const,nsmul_eq_mul,mul_one]

theorem dot_comm (A x : Cube m) : dot A x = dot x A := by rw [dot_eq,dot_eq,inter_comm]

theorem dot_translate {A : Cube m} {j : Fin m} (hj : j ∈ A) (x : Cube m) :
    dot A (x ∆ {j}) = dot A x + 1 := by
  have he (y : Cube m) : dot A y = dot (A.erase j) y + mono {j} y :=
    (sum_erase_add A (fun k => mono {k} y) hj).symm
  have h : dot (A.erase j) (x ∆ {j}) = dot (A.erase j) x := by
    refine sum_congr rfl fun i hi => ?_
    simp [mono,mem_symmDiff,(mem_erase.mp hi).1]
  rw [he,h,he x,add_assoc]
  by_cases hj' : j ∈ x <;> simp [mono,hj',CharTwo.add_self_eq_zero]

theorem plane_half {A J : Cube m} (h : (A ∩ J).Nonempty) :
    (plane J A).card * 2 = 2^J.card := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨ha,hJ⟩ := mem_inter.mp hj
  have hs (x : Cube m) : x ∆ {j} ⊆ J ↔ x ⊆ J := by
    simp only [Finset.subset_iff,mem_symmDiff,mem_singleton]
    grind
  have he : (plane J A).card = (J.powerset.filter (fun x => dot A x ≠ 0)).card := by
    refine card_equiv (translate {j}) ?_
    intro x
    change x ∈ plane J A ↔ x ∆ {j} ∈ J.powerset.filter (fun t => dot A t ≠ 0)
    simp only [plane,mem_filter,mem_powerset,hs,dot_translate ha]
    exact and_congr_right' ((show ∀ z : ZMod 2, z = 0 ↔ z + 1 ≠ 0 by decide) _)
  have hh := card_filter_add_card_filter_not (s := J.powerset) (fun x => dot A x = 0)
  rw [card_powerset] at hh
  rw [mul_two]
  exact (congrArg ((plane J A).card + ·) he).trans hh

theorem mask_degree {c : Cube m → ZMod 2} (hc : Degree r c) (A : Cube m) :
    Degree (r+1) (fun x => c x * (1 + dot A x)) := by
  simp only [dot,mul_add,mul_one,mul_sum]
  refine degree_add (fun J hj => hc _ (by omega)) ?_
  exact degree_sum A (c := fun j x => c x * mono {j} x)
    (fun j _ => degree_mul_mono hc (by simp))

theorem plane_degree (J A : Cube m) :
    Degree (m - J.card + 1) (bits (plane J A)) := by
  have he : bits (plane J A) = fun x => bits J.powerset x * (1 + dot A x) := by
    funext x
    by_cases hx : dot A x = 0
    · simp [bits,plane,hx]
    · have h1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hx
      simp [bits,plane,h1,CharTwo.add_self_eq_zero]
  rw [he]
  exact mask_degree (flat_degree J) A

def origin (r m : ℕ) : Object r m := ⟨∅, by simp⟩

theorem plane_route (hr : r+2 ≤ m) {J : Cube m} (hj : J.card = r+2) (A : Cube m) :
    Recover (monomial r m) (origin r m) ((plane J A).erase ∅) := by
  apply (coset _ (by omega)).mpr
  have h0 : ∅ ∈ plane J A := by simp [plane,dot_eq]
  have he : (fun x => bits ((plane J A).erase ∅) x + bits (origin r m).val.powerset x) =
      bits (plane J A) := by
    funext x
    by_cases hx : x = ∅
    · subst x
      simp only [bits,h0,origin,powerset_empty,mem_singleton,notMem_erase,↓reduceIte,zero_add]
    · simp [bits,origin,hx]
  rw [he,show m-r-1 = m-J.card+1 by omega]
  exact plane_degree J A

theorem parity_incidence (hr : r < m) {I : Object r m} {R : Finset (Cube m)}
    (hR : Recover (monomial r m) I R) (h0 : ∅ ∉ R) :
    2^r ≤ (R ∩ plane univ univ).card + (plane I.val univ).card := by
  let c (x : Cube m) := bits R x + bits I.val.powerset x
  let h (x : Cube m) := c x * (1 + dot univ x)
  have hd : Degree (m-r-1+1) h := mask_degree ((coset I hr).mp hR) univ
  have hne : h ∅ ≠ 0 := by simp [h,c,h0,dot_eq,bits]
  have hh := min_weight hd ⟨∅,hne⟩
  rw [show m - (m-r-1+1) = r by omega] at hh
  refine hh.trans (le_trans (card_le_card ?_) (card_union_le _ _))
  intro x hx
  have hn := (mem_filter.mp hx).2
  have he : dot univ x = 0 := by
    by_contra hc
    have h1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hc
    simp [h,h1,CharTwo.add_self_eq_zero] at hn
  by_cases hR : x ∈ R
  · simp [plane,hR,he]
  by_cases hI : x ∈ I.val.powerset
  · exact mem_union_right _ (mem_filter.mpr ⟨hI,he⟩)
  simp only [h,c,bits,ite_eq_right hR,ite_eq_right hI,add_zero,zero_mul,ne_eq,not_true_eq_false] at hn

theorem plane_average {I J : Cube m} (hij : I ⊆ J) (w : Cube m → ℝ) :
    2 * (∑ A ∈ (J \ I).powerset, ∑ x ∈ plane J A, w x) =
      2^(J \ I).card * ((∑ x ∈ J.powerset, w x) + ∑ x ∈ I.powerset, w x) := by
  let T := J \ I
  have h0 (x : Cube m) (hx : x ∈ J.powerset) :
      2 * (∑ A ∈ T.powerset, if dot A x = 0 then w x else 0) =
      2^T.card * (w x + if x ∈ I.powerset then w x else 0) := by
    simp_rw [fun A => dot_comm A x]
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
    by_cases he : x ∈ I.powerset
    · have h : plane T x = T.powerset := by
        refine filter_true_of_mem fun A ha => ?_
        have hz : x ∩ A = ∅ := by
          apply disjoint_iff_inter_eq_empty.mp
          exact disjoint_left.mpr fun i hi hi' =>
            (mem_sdiff.mp (mem_powerset.mp ha hi')).2 (mem_powerset.mp he hi)
        simp [dot_eq,hz]
      rw [ite_eq_left he]
      unfold plane at h
      rw [h,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      ring
    · obtain ⟨i,hi,hn⟩ := not_subset.mp (mt mem_powerset.mpr he)
      have hh : (x ∩ T).Nonempty := ⟨i,mem_inter.mpr ⟨hi,
        mem_sdiff.mpr ⟨mem_powerset.mp hx hi,hn⟩⟩⟩
      have hn' : 2 * ((plane T x).card : ℝ) = 2 ^ T.card := by
        rw [mul_comm]
        exact_mod_cast plane_half hh
      unfold plane at hn'
      rw [hn',ite_eq_right he,add_zero]
  have hf : J.powerset.filter (fun x => x ∈ I.powerset) = I.powerset :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr
      (fun _ h => mem_powerset.mpr ((mem_powerset.mp h).trans hij)))
  unfold plane
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine (sum_congr rfl h0).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_filter,hf]

theorem plane_budget (hr : r+2 ≤ m) {J : Cube m} (hj : J.card = r+2)
    (I : Cube m) (hij : I ⊆ J) {w : Cube m → ℝ} {p : Object r m → ℝ}
    (hp : Dual (monomial r m) w p) :
    (2 * 2^(r+1) - 2^I.card) * (p (origin r m) + w ∅) ≤
    2^(r+1) * (∑ x ∈ I.powerset, w x) +
      (2^(r+1) - 2^I.card) * (∑ x ∈ J.powerset, w x) := by
  let T := J \ I
  let z := p (origin r m) + w ∅
  have h1 (A : Cube m) : z ≤ ∑ x ∈ plane J A, w x := by
    have h0 : ∅ ∈ plane J A := by simp [plane,dot_eq]
    rw [← sum_erase_add _ _ h0]
    exact add_le_add (hp _ _ (plane_route hr hj A)) le_rfl
  have he : plane J ∅ = J.powerset := by ext; simp [plane,dot_eq]
  have h2 := sum_le_sum (s := T.powerset.erase ∅) (fun A _ => h1 A)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (by simp),Nat.cast_sub
    (card_pos.mpr ⟨∅,by simp⟩),card_powerset,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h2
  have h3 := sum_erase_add T.powerset (fun A => ∑ x ∈ plane J A,w x) (a := ∅) (by simp)
  rw [he] at h3
  have h4 := plane_average hij w
  have h5 : (2 : ℝ)^I.card * 2^T.card = 2 * 2^(r+1) := by
    rw [← pow_add,show I.card + T.card = r+2 by
      unfold T
      rw [card_sdiff_of_subset hij,Nat.add_sub_of_le (card_le_card hij),hj],
      pow_succ _ (r+1),mul_comm]
  change (2 * 2^(r+1) - 2^I.card) * z ≤ _
  have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 : ℝ)^I.card by positivity)
  rw [show J \ I = T from rfl] at h4
  linear_combination h6 + 2^I.card * h3 + (2^I.card / 2) * h4 +
    ((∑ x ∈ I.powerset, w x) / 2 + (∑ x ∈ J.powerset, w x) / 2 - z) * h5

theorem parity_weighted (hr : r < m) (hr1 : 1 ≤ r) {a : Object r m → ℝ}
    (ha : Serves (monomial r m) (fun _ => 1) a) :
    (∑ I, (2 ^ (r+1) - (2 : ℝ)^I.val.card) * a I) - a (origin r m)
      ≤ 2^m + 2^(r+1) - 4 := by
  let E := plane (univ : Cube m) univ
  let b : ℝ := 2^(r+1)-4
  have hb : 0 ≤ b := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ r+1 by omega)
    norm_num at h
    exact sub_nonneg.mpr h
  let w (x : Cube m) : ℝ := (if x ∈ E then 2 else 0) + if x = ∅ then b else 0
  let p (I : Object r m) : ℝ := 2^(r+1)-2^I.val.card - if I = origin r m then 1 else 0
  have hw (x : Cube m) : 0 ≤ w x := by unfold w; split_ifs <;> linarith
  have he : ∅ ∈ E := by simp [E,plane,dot_eq]
  have pval (I : Object r m) : p I = 2^(r+1) - 2 * (plane I.val univ).card := by
    by_cases hi : I = origin r m
    · subst I
      have h : plane (∅ : Cube m) univ = {∅} := by ext x; simp [plane,dot_eq]; rintro rfl; simp
      simp [p,origin,h]
      ring
    · have hne : I.val ≠ ∅ := fun h => hi (Subtype.ext h)
      have hh : ((plane I.val univ).card : ℝ)*2 = 2^I.val.card := by
        exact_mod_cast plane_half (A := univ) (J := I.val) (by
          simpa using nonempty_iff_ne_empty.mpr hne)
      unfold p
      rw [ite_eq_right hi,sub_zero,← hh,mul_comm]
  have hd : Dual (monomial r m) w p := by
    intro I R hR
    rw [pval]
    by_cases h0 : ∅ ∈ R
    · have hI : (1 : ℝ) ≤ (plane I.val univ).card := by
        exact_mod_cast (show 1 ≤ (plane I.val univ).card from card_pos.mpr ⟨∅,by simp [plane,dot_eq]⟩)
      refine le_trans ?_ (single_le_sum (f := w) (fun x _ => hw x) h0)
      simp only [w,he,↓reduceIte,b]
      linarith
    · have hh : (2 : ℝ)^r ≤ (R ∩ E).card + ((plane I.val univ).card : ℝ) := by
        exact_mod_cast parity_incidence hr hR h0
      unfold w
      rw [sum_add_distrib,sum_ite_eq',ite_eq_right h0,add_zero,← sum_filter,
        filter_mem_eq_inter,sum_const,nsmul_eq_mul,pow_succ]
      linarith
  have hE : (E.card : ℝ)*2 = 2^m := by
    have h := plane_half (A := (univ : Cube m)) (J := univ)
      (by exact ⟨⟨0,by omega⟩,by simp⟩)
    rw [card_univ,Fintype.card_fin] at h
    exact_mod_cast h
  have h := hd.bound hw ha
  simp only [p,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,
    ↓reduceIte,mul_one,w,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,b] at h
  simp only [sub_mul,sum_sub_distrib]
  linarith

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
