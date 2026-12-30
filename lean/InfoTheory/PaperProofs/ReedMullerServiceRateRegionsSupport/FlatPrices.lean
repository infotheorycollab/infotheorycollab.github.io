module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Hyperplanes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two dual estimates from families of disjoint and averaged routes

Top-order demands can use any translate of their coordinate flat. Lower
orders can spread their nonsingleton demand uniformly over the complement
of their coordinate flat. These estimates hold simultaneously for every
nonnegative price vector.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

def translateFlat (I y : Cube m) := I.powerset.image (fun z => z ∪ y)

theorem shift_inj {I y : Cube m} (hy : Disjoint I y) :
    Set.InjOn (fun z => z ∪ y) (I.powerset : Set (Cube m)) := by
  intro x hx z hz he
  have h1 := mem_powerset.mp hx
  have h2 := mem_powerset.mp hz
  have hd := disjoint_left.mp hy
  ext i
  have hi : i ∈ x ∪ y ↔ i ∈ z ∪ y := by rw [show x ∪ y = z ∪ y from he]
  simp only [mem_union] at hi
  grind

theorem shift_recovers (I : Object r m) (hi : I.val.card = r) {y : Cube m}
    (hy : Disjoint I.val y) : Recover (monomial r m) I (translateFlat I.val y) := by
  intro J
  unfold translateFlat
  rw [sum_image (shift_inj hy)]
  have term (z : Cube m) : monomial r m J (z ∪ y) = mono (J.val \ y) z := by
    have he : J.val ⊆ z ∪ y ↔ J.val \ y ⊆ z := by
      simp only [Finset.subset_iff,mem_union,mem_sdiff]; grind
    simp only [monomial,mono,he]
  simp_rw [term]
  change anf (mono (J.val \ y)) I.val = _
  rw [anf_mono]
  have hh : J.val \ y = I.val ↔ J = I := by
    constructor
    · intro he
      have hsub : I.val ⊆ J.val := he ▸ sdiff_subset
      exact Subtype.ext (eq_of_subset_of_card_le hsub (by rw [hi]; exact J.property)).symm
    · rintro rfl
      exact sdiff_eq_self_of_disjoint hy
  simp only [hh]

theorem top_budget {I : Object r m} (hi : I.val.card = r)
    {J : Cube m} (hij : I.val ⊆ J) {w : Cube m → ℝ} {p : Object r m → ℝ}
    (hp : Dual (monomial r m) w p) :
    (2^m - 2^J.card) * p I ≤ 2^r * ((∑ x,w x) - ∑ x ∈ J.powerset,w x) := by
  let U := univ \ J.powerset
  let F (x : Cube m) := x \ I.val
  let T := U.image F
  have hF (x : Cube m) (hx : x ∈ U) : U.filter (fun z => F z = F x) =
      translateFlat I.val (F x) := by
    have hx' := (mem_sdiff.mp hx).2
    ext z
    simp only [U,F,mem_filter,mem_sdiff,mem_univ,true_and,mem_powerset,
      translateFlat,mem_image]
    constructor
    · rintro ⟨_,he⟩
      refine ⟨z ∩ I.val,inter_subset_right,?_⟩
      rw [← he]
      ext; simp
    · rintro ⟨u,hu,rfl⟩
      constructor
      · intro he
        exact hx' (mem_powerset.mpr fun i h => by
          by_cases hi : i ∈ I.val
          · exact hij hi
          · exact he (mem_union_right _ (mem_sdiff.mpr ⟨h,hi⟩)))
      · ext
        simp only [mem_sdiff,mem_union]
        grind
  have h (y : Cube m) (hy : y ∈ T) :
      ∑ _ ∈ U.filter (fun z => F z = y), p I ≤
      ∑ x ∈ U.filter (fun z => F z = y), 2^r * w x := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hd : Disjoint I.val (F x) := disjoint_sdiff_self_right
    rw [hF x hx,← mul_sum,sum_const,nsmul_eq_mul]
    have he : (translateFlat I.val (F x)).card = 2^r := by
      unfold translateFlat
      rw [card_image_of_injOn (shift_inj hd),card_powerset,hi]
    rw [he,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (hp _ _ (shift_recovers I hi hd)) (by positivity)
  have hh := sum_le_sum h
  have hmap : ∀ x ∈ U, F x ∈ T := fun x hx => mem_image_of_mem _ hx
  rw [sum_fiberwise_of_maps_to hmap,sum_fiberwise_of_maps_to hmap,sum_const,nsmul_eq_mul,
    ← mul_sum] at hh
  unfold U at hh
  rw [card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),
    card_univ,Fintype.card_finset,Fintype.card_fin,card_powerset,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_ofNat,sum_sdiff_eq_sub (subset_univ _)] at hh
  exact hh

theorem outside_budget (hr : r < m) {I : Object r m} (hi : I.val.card < r)
    {w : Cube m → ℝ} {p : Object r m → ℝ} (hp : Dual (monomial r m) w p) :
    (2^m - 2^I.val.card) * p I ≤
      (2^(r+1) - 2^I.val.card) * ((∑ x, w x) - ∑ x ∈ I.val.powerset, w x) := by
  let a := request I 1
  let H := actions (monomial r m) a
  let W (x : Cube m) := ∑ g ∈ H, w (g.2 x)
  have hW : Invariant (monomial r m) a W := invariant_sum _ _ _
  have hfix (g) (hg : g ∈ H) : g.1 I = I := by
    have h := (mem_actions.mp hg).1 I
    by_contra he
    simp [a,request,he] at h
  have hrec (g) (hg : g ∈ H) (R) (hR : Recover (monomial r m) I R) :
      Recover (monomial r m) I (R.image g.2) := by
    have h := (mem_actions.mp hg).2 I (by simp [a,request]) R hR
    rwa [hfix g hg] at h
  have hV (g) (hg : g ∈ H) : I.val.powerset.image g.2 = I.val.powerset := by
    by_contra hne
    have h := nonstandard_size hr (hrec g hg _ (standard_recovery I)) hne
    rw [card_image_of_injective _ g.2.injective,card_powerset,pow_succ] at h
    have hh := pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hi
    omega
  have hout : univ ∉ I.val.powerset := by
    intro hx
    have h := card_le_card (mem_powerset.mp hx)
    rw [card_univ,Fintype.card_fin] at h
    omega
  have weight (T : Finset (Cube m)) (ht : I.val.powerset ⊆ T) :
      ∑ x ∈ T \ I.val.powerset,W x = ((T.card : ℝ) - 2^I.val.card) * W univ := by
    have hh := card_le_card ht
    rw [card_powerset] at hh
    refine (sum_congr rfl (fun x hx => invariant_outside hr hW (mem_sdiff.mp hx).2 hout)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset ht,card_powerset,Nat.cast_sub hh,
      Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨J,hJ,_,hj⟩ := exists_subsuperset_card_eq (subset_univ I.val)
    (show I.val.card ≤ r+1 by omega) (by rw [card_univ,Fintype.card_fin]; omega)
  have hh : (H.card : ℝ) * p I ≤ (2^(r+1) - 2^I.val.card) * W univ := by
    have ht := weight J.powerset (fun _ h => mem_powerset.mpr ((mem_powerset.mp h).trans hJ))
    rw [card_powerset,hj,Nat.cast_pow,Nat.cast_ofNat] at ht
    rw [← ht,← nsmul_eq_mul,← sum_const]
    unfold W
    rw [sum_comm (s := J.powerset \ I.val.powerset)]
    refine sum_le_sum fun g hg => ?_
    have h := hp _ _ (hrec g hg _ (complement_route hr I hJ hj))
    rwa [sum_image g.2.injective.injOn] at h
  have htotal := weight univ (subset_univ _)
  rw [card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    sum_sdiff_eq_sub (subset_univ _)] at htotal
  have full : (∑ x,W x) = (H.card : ℝ) * ∑ x,w x := by
    unfold W
    rw [sum_comm]
    exact (sum_congr rfl (fun g _ => Equiv.sum_comp g.2 w)).trans (by rw [sum_const,nsmul_eq_mul])
  have flat : (∑ x ∈ I.val.powerset,W x) = (H.card : ℝ) * ∑ x ∈ I.val.powerset,w x := by
    unfold W
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun g hg => by rw [← sum_image g.2.injective.injOn,hV g hg]
  rw [full,flat,← mul_sub] at htotal
  have hpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,mem_actions.mpr (auto_id _ _)⟩)
  have hn : (0 : ℝ) ≤ 2^m - 2^I.val.card :=
    sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (hi.le.trans hr.le))
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_left_comm, mul_left_comm (H.card : ℝ),htotal, mul_left_comm (2^(r+1) - (2 : ℝ)^I.val.card)]
  exact mul_le_mul_of_nonneg_left hh hn

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
