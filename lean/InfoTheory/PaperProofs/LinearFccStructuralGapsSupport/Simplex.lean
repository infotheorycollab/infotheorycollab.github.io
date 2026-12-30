module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Residual
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Covers

/-! Full column maps and repetition of the simplex code. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l d t a : ℕ}
    {F : V K k →ₗ[K] V K l}

theorem full_map (K : Type) [Field K] [DecidableEq K] [Fintype K] (l : ℕ) :
    ∃ k > l, ∃ F : V K k →ₗ[K] V K l, syndromeBall F 1 = Set.univ := by
  obtain ⟨k,hk,F,hf⟩ := realize_directions (univ : Finset (V K l))
    (K := K) ⟨mem_univ _, fun _ _ _ => mem_univ _⟩ (LinearEquiv.refl K _)
  exact ⟨k,hk,F,Set.eq_univ_iff_forall.mpr fun y => mem_outcomes.mp
    (hf.symm ▸ mem_image.mpr ⟨y,mem_univ _,rfl⟩)⟩

omit [Fintype K] in
theorem full_surj (h : syndromeBall F t = Set.univ) : Function.Surjective F := by
  intro y
  obtain ⟨x,hx,_⟩ := Set.eq_univ_iff_forall.mp h y
  exact ⟨x,hx⟩

theorem full_iff_card : syndromeBall F 1 = Set.univ ↔
    (points F).card = projectiveSize (Fintype.card K) l := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hh : (Fintype.card K-1)*projectiveSize (Fintype.card K) l = Fintype.card K^l-1 := by
    rw [mul_comm]
    exact geom_sum_mul_of_one_le hq.le _
  have hv : Fintype.card (V K l) = Fintype.card K ^ l := by simp [V]
  constructor
  · intro h
    have he : outcomes F 1 = univ :=
      eq_univ_of_forall (fun y => mem_outcomes.mpr (Set.eq_univ_iff_forall.mp h y))
    have hc := congrArg card he
    rw [outcomes_card,card_univ,hv] at hc
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card K-1) (by omega)
  intro he
  have hu : outcomes F 1 = univ := by
    apply eq_univ_of_card
    rw [outcomes_card,he,hh,hv]
    have : 0 < Fintype.card K^l := by positivity
    omega
  exact Set.eq_univ_iff_forall.mpr fun y => mem_outcomes.mp (hu.symm ▸ mem_univ _)

theorem full_reduced (K : Type) [Field K] [DecidableEq K] [Fintype K] (l : ℕ) :
    ∃ F : V K (projectiveSize (Fintype.card K) l) →ₗ[K] V K l,
      syndromeBall F 1 = Set.univ := by
  obtain ⟨k,_,F,hf⟩ := full_map K l
  obtain ⟨a,_,_,_,ha⟩ := representative_columns F
  rw [←full_iff_card.mp hf]
  exact ⟨_,full_iff_card.mpr ((congrArg card ha).trans (full_iff_card.mp hf))⟩

def pairing (x : V K l) : V K l →ₗ[K] K := ∑ i, x i • LinearMap.proj i

omit [DecidableEq K] [Fintype K] in
theorem pairing_apply (x y : V K l) : pairing x y = ∑ i, x i * y i := by
  simp [pairing,LinearMap.sum_apply]

omit [DecidableEq K] in
theorem slice_size (x : V K (l+1)) (hx : x ≠ 0) :
    ∃ v, pairing x v = 1 ∧ Nat.card ↥(LinearMap.ker (pairing x)) = Fintype.card K ^ l := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have h : pairing x (axis i) = x i := by simp [pairing_apply,axis]
  have hs : Function.Surjective (pairing x) := by
    intro c
    exact ⟨(c / x i) • axis i,by rw [map_smul,h,smul_eq_mul,div_mul_cancel₀ _ hi]⟩
  obtain ⟨v,hv⟩ := hs 1
  have hd := (pairing x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,finrank_pi,Fintype.card_fin,
    add_comm 1] at hd
  exact ⟨v,hv,by rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := K),Nat.add_right_cancel hd]⟩

theorem simplex_weight {F : V K k →ₗ[K] V K (l+1)}
    (hf : syndromeBall F 1 = Set.univ) {x : V K (l+1)} (hx : x ≠ 0) :
    Fintype.card K^l ≤ hammingNorm (fun i => pairing x (F (axis i))) := by
  classical
  obtain ⟨v,hv,hk⟩ := slice_size x hx
  let U := LinearMap.ker (pairing x)
  have hrep (u : U) : ∃ i, pairing x (F (axis i)) ≠ 0 ∧
      (pairing x (F (axis i)))⁻¹ • F (axis i) = v + u.val := by
    obtain ⟨z,hz,hw⟩ := Set.eq_univ_iff_forall.mp hf (v+u.val)
    have h : pairing x (F z) = 1 := by
      rw [hz,map_add,hv,show pairing x u.val = 0 from u.property,add_zero]
    have hn : z ≠ 0 := by rintro rfl; simp at h
    have := hammingNorm_pos_iff.mpr hn
    obtain ⟨i,c,_,rfl⟩ := one_axis (x := z) (by omega)
    rw [map_smul,map_smul,smul_eq_mul] at h
    rw [map_smul] at hz
    exact ⟨i,right_ne_zero_of_mul_eq_one h,by rw [← inv_eq_of_mul_eq_one_left h] at hz;exact hz⟩
  choose f hf' he using hrep
  have hi : Function.Injective f := by
    intro u w huv
    have h := he u
    rw [huv,he] at h
    exact Subtype.ext (add_left_cancel h.symm)
  let S := univ.filter fun i => pairing x (F (axis i)) ≠ 0
  have hc := Fintype.card_le_of_injective (fun u => (⟨f u,mem_filter.mpr
    ⟨mem_univ _,hf' u⟩⟩ : ↥S)) (fun _ _ h => hi (congrArg Subtype.val h))
  rw [Fintype.card_coe,← Nat.card_eq_fintype_card,hk] at hc
  exact hc

omit [Fintype K] in
theorem copies_weight (x : V K l) (a : ℕ) :
    hammingNorm (copies K l a x) = hammingNorm x * a := by
  unfold hammingNorm
  rw [card_filter,card_filter,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [copies,LinearMap.pi_apply,LinearMap.proj_apply,Equiv.symm_apply_apply]
  simp [sum_mul]

theorem simplex_length (K : Type) [Field K] [DecidableEq K] [Fintype K] (l a : ℕ) :
    linearLength K (l+1) (a*Fintype.card K^l) ≤
      a*projectiveSize (Fintype.card K) (l+1) := by
  obtain ⟨F,hf⟩ := full_reduced K (l+1)
  let g := LinearMap.pi fun i => pairing (F (axis i))
  rw [mul_comm a (projectiveSize _ _)]
  apply linear_length_le (f := (copies K _ a).comp g)
  intro x hx
  have he : g x = fun i => pairing x (F (axis i)) := by
    funext i; simp [g,pairing_apply,mul_comm]
  rw [LinearMap.comp_apply,copies_weight,he,mul_comm a]
  exact Nat.mul_le_mul_right _ (simplex_weight hf hx)

theorem griesmer_collapse {F : V K k →ₗ[K] V K (l+1)} (hf : Function.Surjective F)
    (ha : 2*t = a * Fintype.card K^l) :
    let b := a*projectiveSize (Fintype.card K) (l+1)
    red F t .free = b ∧ red F t .linear = b ∧ red F t .cosetLinear = b ∧
      (gaps F t).2 = 0 := by
  have h₁ := coset_linear_bound (t := t) F
  have h₂ := free_length (t := t) hf
  rw [ha] at h₁ h₂
  have h₃ := h₁.trans (simplex_length K l a)
  have h₄ := griesmer_length K l a
  have h₅ := (basic_order F t).2.1
  have h₆ := (max_le_iff.mp (basic_order F t).2.2).1
  simp only [gaps]
  omega

theorem valuation_collapse (hl : 0 < l) (hf : Function.Surjective F)
    (hd : Fintype.card K^(l-1) ∣ 2*t) :
    let b := 2*t/Fintype.card K^(l-1) * ((Fintype.card K^l-1)/(Fintype.card K-1))
    red F t .free = b ∧ red F t .linear = b ∧ red F t .cosetLinear = b ∧
      (gaps F t).2 = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [←projective_eq Fintype.one_lt_card]
  exact griesmer_collapse hf (Nat.div_mul_cancel hd).symm

end InfoTheory.PaperProofs.LinearFccStructuralGaps
