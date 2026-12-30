module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.PairBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Attainment of the universal corner

A coordinate flat containing the union carries the first object's
second route. A flat avoiding the union outside the second object
carries all remaining traffic at a common outside price.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

theorem pair_sum_demand {I J : Object r m} (h : I ≠ J) (u v : ℝ) (p : Object r m → ℝ) :
    ∑ K, p K * pairDemand I J u v K = p I * u + p J * v := by
  have eq (K : Object r m) : p K * pairDemand I J u v K =
      (if K = I then p I * u else 0) + if K = J then p J * v else 0 := by
    by_cases a : K = I
    · subst K; simp [pairDemand,h]
    by_cases b : K = J
    · subst K; simp [pairDemand,a]
    simp [pairDemand,a,b]
  simp_rw [eq]
  simp [sum_add_distrib]

theorem flat_sub {I J : Cube m} (h : I ⊆ J) : I.powerset ⊆ J.powerset :=
  fun _ hx => mem_powerset.mpr ((mem_powerset.mp hx).trans h)

theorem outside_pair {I J : Cube m} {w : Cube m → ℝ}
    (hw : ∀ x y, orbitIndex I J x = orbitIndex I J y → w x = w y)
    {x y : Cube m} (hx : x ∉ (I ∪ J).powerset) (hy : y ∉ (I ∪ J).powerset) :
    w x = w y := by
  apply hw
  simp only [mem_powerset] at hx hy
  have outside (z : Cube m) (hz : ¬ z ⊆ I ∪ J) : orbitIndex I J z = 5 := by
    unfold orbitIndex
    have hz' : z ≠ ∅ := by rintro rfl; simp at hz
    rw [ite_eq_right hz',ite_eq_right (fun he => hz ((he.trans inter_subset_left).trans subset_union_left)),
      ite_eq_right (fun he => hz (he.trans subset_union_left)),
      ite_eq_right (fun he => hz (he.trans subset_union_right)),ite_eq_right hz]
  rw [outside x hx,outside y hy]

theorem constant_diff {V U : Cube m} (h : U ⊆ V) {w : Cube m → ℝ} {b : ℝ}
    (he : ∀ x ∈ V.powerset \ U.powerset, w x = b) :
    ∑ x ∈ V.powerset \ U.powerset, w x = (2^V.card - 2^U.card)*b := by
  refine (sum_congr rfl he).trans ?_
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (flat_sub h),
    Nat.cast_sub (card_le_card (flat_sub h)),card_powerset,card_powerset]
  simp

theorem pair_corner (hr : r+2 ≤ m) {I J : Object r m} (hl : I.val.card < J.val.card)
    (hu : (I.val ∪ J.val).card ≤ r+1) (hk : (I.val \ J.val).card ≤ m-r-1) :
    PairProjection I J 2 (intercept r m J.val.card - 2) := by
  let U := I.val ∪ J.val
  have hJ : J.val ⊆ U := subset_union_right
  have hI : I.val ⊆ U := subset_union_left
  have hj := J.property
  have h : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  have hp := pow_step hj
  have hratio : intercept r m J.val.card - 2 =
      (2^m - 2^(r+1)) / (2^(r+1) - 2^J.val.card) := by
    unfold intercept
    field_simp
    ring
  have hn : (0:ℝ) ≤ 2^m - 2^(r+1) := sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [hratio]
  apply (six_orbits (by omega) I J (by norm_num) (div_nonneg hn hp.le)).mpr
  refine ⟨fun he => (h he).elim,?_⟩
  intro w p _ hw hd
  rw [pair_sum_demand h]
  let b := w univ
  have ho (x : Cube m) (hx : x ∉ U.powerset) : w x = b := by
    apply outside_pair hw hx
    intro he
    have hh := card_le_card (mem_powerset.mp he)
    rw [card_univ,Fintype.card_fin] at hh
    omega
  obtain ⟨W,hw',_,hW⟩ := exists_subsuperset_card_eq (subset_univ U) hu
    (by rw [card_univ,Fintype.card_fin]; omega)
  have h₁ := hd I _ (standard_recovery I)
  have h₂ := hd I _ (complement_route (by omega) I (hI.trans hw') hW)
  rw [sum_sdiff_eq_sub (flat_sub (hI.trans hw'))] at h₂
  have h₃ := constant_diff hw' (fun x hx => ho x (mem_sdiff.mp hx).2)
  rw [sum_sdiff_eq_sub (flat_sub hw'),hW] at h₃
  have ht : ∑ x, w x = ∑ x ∈ U.powerset, w x + (2^m - 2^U.card)*b := by
    have he := constant_diff (subset_univ U) (fun x hx => ho x (mem_sdiff.mp hx).2)
    rw [sum_sdiff_eq_sub (flat_sub (subset_univ U)),card_univ,Fintype.card_fin,
      show (univ : Cube m).powerset = univ by ext; simp] at he
    linarith
  have hcard : U.card = (I.val \ J.val).card + J.val.card := by
    have eq : U = (I.val \ J.val) ∪ J.val := by ext; simp [U]
    rw [eq,card_union_of_disjoint sdiff_disjoint]
  obtain ⟨T,hT,ht'⟩ := exists_subset_card_eq (show r+1-J.val.card ≤ Uᶜ.card from
    (by rw [card_compl,Fintype.card_fin]; omega))
  let V := J.val ∪ T
  have hv : J.val ⊆ V := subset_union_left
  have hV : V.card = r+1 := by
    have hdj : Disjoint J.val T := disjoint_left.mpr fun _ hy hz =>
      mem_compl.mp (hT hz) (hJ hy)
    rw [show V = J.val ∪ T by rfl,card_union_of_disjoint hdj]
    omega
  have h₄ := hd J _ (complement_route (by omega) J hv hV)
  have hv' (x) (hx : x ∈ V.powerset \ J.val.powerset) : w x = b := by
    apply ho
    intro he
    apply (mem_sdiff.mp hx).2
    apply mem_powerset.mpr
    intro i hi
    rcases mem_union.mp (mem_powerset.mp (mem_sdiff.mp hx).1 hi) with h | h
    · exact h
    exact (mem_compl.mp (hT h) (mem_powerset.mp he hi)).elim
  rw [constant_diff hv hv',hV] at h₄
  have hvle := mul_le_mul_of_nonneg_right h₄ (div_nonneg hn hp.le)
  rw [show (2^(r+1) - 2^J.val.card) * b * ((2^m - 2^(r+1)) / (2^(r+1) - 2^J.val.card)) =
      (2^m - 2^(r+1))*b by field_simp] at hvle
  linarith

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
