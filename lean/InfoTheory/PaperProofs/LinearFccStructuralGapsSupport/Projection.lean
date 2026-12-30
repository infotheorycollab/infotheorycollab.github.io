module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Growth
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Uniform projection dimension for all radii. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] {k l r t R : ℕ}
variable {F : V K k →ₗ[K] V K l}

def slack (q l : ℕ) := if q = 2 then l/2-1 else (l+1)/2-1

theorem redundancy_lower (_ht : 0 < t) (hl : 0 < l) (hf : Function.Surjective F) :
    2*t ≤ red F t .unrestricted := by
  obtain ⟨i,hi⟩ := has_column hl hf
  obtain ⟨p,hp⟩ := attained F t .unrestricted
  have hh := hp (axis i) 0 (by simpa using hi)
  have hw : hammingNorm (axis i : V K k) = 1 := by
    simpa using axis_weight i (1:K) one_ne_zero
  rw [hammingDist_zero_right,hw] at hh
  have hle := hammingDist_le_card_fintype (x := p (axis i)) (y := p 0)
  rw [Fintype.card_fin] at hle
  omega

theorem points_rank (hl : 0 < l) (hf : Function.Surjective F) : l ≤ (points F).card := by
  obtain ⟨i,hi⟩ := has_column hl hf
  have hn := card_pos.mpr (show (points F).Nonempty from ⟨_,mem_points.mpr ⟨i,hi,rfl⟩⟩)
  obtain ⟨a,_,_,_,ha⟩ := representative_columns F
  have hg := covered_surjective (G := columns F a) (covered_points hn ha.ge) hf
  have hh := rank_ker _ hg
  simp only [V,finrank_pi,Fintype.card_fin] at hh
  omega

theorem pair_arith {q b : ℕ} (hq : 1 < q) (hr : 2 ≤ r) (hb : b ≤ q^r)
    (hl : r+slack q l < l) : b.choose 2 + 1 < q^(r+slack q l+1) := by
  have hp : 4 ≤ q^r := by
    exact (show 4 = 2^2 by decide).le.trans
      ((Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) hr))
  have h : 2*(b.choose 2 + 1) < q^(2*r) := by
    rw [two_mul r,pow_add]
    have hc := Nat.choose_le_choose 2 hb
    rw [Nat.choose_two_right (q^r)] at hc
    have hm : q^r * (q^r-1) = q^r*q^r - q^r := by rw [Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_left (q^r) (by omega : 0 < q^r)
    omega
  by_cases he : q = 2
  · have hs : 2*r ≤ r+slack q l+1+1 := by unfold slack at *; simp [he] at hl ⊢;omega
    have hh := h.trans_le (Nat.pow_le_pow_right (by omega) hs)
    subst q
    rw [pow_succ,mul_comm _ 2] at hh
    omega
  have hs : 2*r ≤ r+slack q l+1 := by unfold slack at *;simp [he] at hl ⊢;omega
  exact lt_of_le_of_lt (by omega) (h.trans_le (Nat.pow_le_pow_right (by omega) hs))

variable [Fintype K]

theorem projection (ht : 0 < t) (hl : 0 < l) (hf : Function.Surjective F)
    (hR : R = red F t .unrestricted + slack (Fintype.card K) l) :
    ∃ G : V K l →ₗ[K] V K R, ∀ y ∈ syndromeBall F (2*t), y ≠ 0 → G y ≠ 0 := by
  rcases lt_or_ge R l with hh | hh
  · obtain ⟨p,hp⟩ := attained F t .unrestricted
    have hr := redundancy_lower ht hl hf
    apply project hh.le
    rw [hR] at hh ⊢
    exact (pair_count _ _).trans_lt
      (pair_arith Fintype.one_lt_card (by omega) (unrestricted_count hp) hh)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
  let g := join (LinearMap.id : V K l →ₗ[K] _) (0 : V K l →ₗ[K] V K n)
  refine ⟨g,fun y _ hy he => ?_⟩
  have hh := join_dist (LinearMap.id : V K l →ₗ[K] _) (0 : V K l →ₗ[K] V K n) y 0
  rw [show join _ _ y = 0 from he,map_zero,hammingDist_self] at hh
  exact hy (hammingDist_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hh.symm))

theorem small_span (h : (outcomes F 1).card + Fintype.card K^(l-1) < Fintype.card K^l) :
    MissingSpans F := by
  classical
  apply span_iff_no_hyperplane.mpr
  rintro ⟨f,hf,ha⟩
  have hd := f.finrank_range_add_finrank_ker
  have hpos := Submodule.one_le_finrank_iff.mpr
    (show LinearMap.range f ≠ ⊥ from mt LinearMap.range_eq_bot.mp hf)
  rw [finrank_pi,Fintype.card_fin] at hd
  let S := (univ : Finset ↥(LinearMap.ker f)).image Subtype.val
  have hs : S.card ≤ Fintype.card K^(l-1) := by
    apply card_image_le.trans
    rw [card_univ,Module.card_eq_pow_finrank (K := K)]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have hu : univ ⊆ outcomes F 1 ∪ S := by
    intro y _
    rw [mem_union,mem_outcomes]
    by_cases he : f y = 0
    · exact Or.inr (mem_image.mpr ⟨⟨y,he⟩,mem_univ _,rfl⟩)
    exact Or.inl (ha y he)
  have hh := (card_le_card hu).trans (card_union_le _ _)
  simp only [card_univ,V,Fintype.card_fun,Fintype.card_fin] at hh
  omega

theorem projection_one (G : V K l →ₗ[K] V K R)
    (hG : ∀ y ∈ syndromeBall F 2, y ≠ 0 → G y ≠ 0)
    (h : (outcomes F 1).card + Fintype.card K^(R-1) < Fintype.card K^R) :
    Feasible F 1 R .cosetLinear := by
  have hs := small_span ((Nat.add_le_add_right (outcomes_comp F G 1) _).trans_lt h)
  obtain ⟨p,hp⟩ := span_feasible hs
  refine ⟨p.comp G,linear_valid_iff.mpr fun x hx => ?_⟩
  by_cases hw : hammingNorm x ≤ 2
  · exact linear_valid_iff.mp hp x (hG _ ⟨x,rfl,hw⟩ hx)
  omega

theorem one_error_strict (hl : 0 < l) (hf : Function.Surjective F) :
    (outcomes F 1).card + red F 1 .unrestricted*(Fintype.card K-1) ≤
      Fintype.card K^red F 1 .unrestricted := by
  have h := (count_iff hl hf).mp le_rfl
  obtain ⟨i,hi⟩ := has_column hl hf
  have hn := card_pos.mpr (show (points F).Nonempty from ⟨_,mem_points.mpr ⟨i,hi,rfl⟩⟩)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hpos := Nat.mul_pos (Nat.sub_pos_of_lt hq) hn
  rw [heavy_card] at h
  rw [outcomes_card]
  omega

theorem strict_span {b q : ℕ} (hq : 1 < q) (h : b < q^r) (hr : r < R) :
    b+q^(R-1) < q^R := by
  have h1 := h.trans_le (Nat.pow_le_pow_right (by omega) (show r ≤ R-1 by omega))
  have he : q^R = q^(R-1)*q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he]
  exact lt_of_lt_of_le (show b+q^(R-1) < q^(R-1)*2 by omega)
    (Nat.mul_le_mul_left _ hq)

theorem one_ceiling_aux (hl : 0 < l) (hf : Function.Surjective F)
    (hh : 0 < slack (Fintype.card K) l) :
    red F 1 .cosetLinear ≤ red F 1 .unrestricted + slack (Fintype.card K) l := by
  have hr := redundancy_lower (by decide : 0 < 1) hl hf
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hp := Nat.mul_pos (show 0 < red F 1 .unrestricted by omega)
    (Nat.sub_pos_of_lt hq)
  have hs := one_error_strict hl hf
  obtain ⟨G,hG⟩ := projection (by decide : 0 < 1) hl hf rfl
  exact red_le (projection_one G hG (strict_span hq (r := red F 1 .unrestricted)
    (by omega) (by omega)))


theorem one_ceiling (hl : 0 < l) (hf : Function.Surjective F)
    (hex : Fintype.card K = 2 → l ≠ 3) :
    (gaps F 1).1 ≤ slack (Fintype.card K) l := by
  have hcl := (max_le_iff.mp (basic_order F 1).2.2).2
  have hp := parity_upper F
  have hr := redundancy_lower (by decide : 0 < 1) hl hf
  simp only [gaps]
  by_cases hh : 0 < slack (Fintype.card K) l
  · have := one_ceiling_aux hl hf hh
    omega
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hl' : l ≤ 2 := by unfold slack at hh; split at hh <;> omega
  by_cases he : red F 1 .unrestricted = 2
  · by_cases hl2 : l = 2
    · subst l
      have h3 : 3 ≤ Fintype.card K := by
        by_contra! h
        have h2 := (threshold_iff hl hf (r := 2)).mp he.le
        rw [show Fintype.card K = 2 by omega] at h2
        have := points_rank hl hf
        omega
      have hs := one_error_strict hl hf
      rw [he] at hs
      have h := red_le (span_feasible (F := F) (small_span (by
        rw [show 2-1 = 1 from rfl,pow_one];omega)))
      omega
    omega
  omega

theorem one_binary_three {F : V K k →ₗ[K] V K 3} (hq : Fintype.card K = 2)
    (hf : Function.Surjective F) : (gaps F 1).1 ≤ 1 := by
  have hcl := (max_le_iff.mp (basic_order F 1).2.2).2
  have hp := parity_upper F
  have hr : 2 < red F 1 .unrestricted := by
    by_contra! hn
    have h2 := (threshold_iff (by decide) hf).mp hn
    rw [hq] at h2
    have := points_rank (by decide) hf
    omega
  simp only [gaps]
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
