module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Geometry

/-! The single-error count, for both unrestricted and linear parities. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {K : Type} [Field K] [DecidableEq K] {k n l r t : ℕ}
variable {F : V K k →ₗ[K] V K l}

theorem wt_scale {a : K} (ha : a ≠ 0) (x : V K k) :
    hammingNorm (a • x) = hammingNorm x := by
  simp [hammingNorm,ha]

theorem two_axis {x : V K k} (hx : hammingNorm x = 2) :
    ∃ i j : Fin k, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0 ∧
      x = x i • (axis i : V K k) + x j • (axis j : V K k) := by
  obtain ⟨i,j,hij,h⟩ := card_eq_two.mp hx
  have hm (a) : x a ≠ 0 ↔ a = i ∨ a = j := by
    simpa using (show a ∈ univ.filter (fun b => x b ≠ 0) ↔ a ∈ ({i,j} : Finset (Fin k))
      from by rw [h])
  refine ⟨i,j,hij,(hm i).mpr (.inl rfl),(hm j).mpr (.inr rfl),?_⟩
  funext a
  by_cases hi : a = i
  · subst a; simp [axis,hij.symm]
  by_cases hj : a = j
  · subst a; simp [axis,hij]
  have hz : x a = 0 := by simpa [hi,hj] using (hm a).not
  simp [axis,Ne.symm hi,Ne.symm hj,hz]

def fromCols (z : Fin k → V K r) : V K k →ₗ[K] V K r where
  toFun x := ∑ i, x i • z i
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' b x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul,smul_sum]

omit [DecidableEq K] in
theorem fromCols_axis (z : Fin k → V K r) (i : Fin k) :
    fromCols z (axis i) = z i := by simp [fromCols,axis,ite_smul]

theorem valid_columns {z : Fin k → V K r} (hw : ∀ i, 2 ≤ hammingNorm (z i))
    (hi : Function.Injective (fun i => K ∙ z i)) :
    Valid F 1 (fromCols z) := by
  have hone (x : V K k) (hx : hammingNorm x = 1) : 2 ≤ hammingNorm (fromCols z x) := by
    obtain ⟨i,c,hc,rfl⟩ := one_axis hx
    rw [map_smul,wt_scale hc,fromCols_axis]
    exact hw i
  apply valid_one (fun x _ h => hone x h)
  intro x hx h
  have hn := hammingNorm_pos_iff.mpr (show x ≠ 0 from fun he => hx (by rw [he,map_zero]))
  by_cases h1 : hammingNorm x = 1
  · exact hammingNorm_pos_iff.mp (lt_of_lt_of_le (by decide) (hone _ h1))
  obtain ⟨i,j,hij,hi',hj',he⟩ := two_axis (x := x) (by omega)
  intro hzero
  rw [he,map_add,map_smul,map_smul,fromCols_axis,fromCols_axis] at hzero
  have hsm : x i • z i = (-x j) • z j := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hzero
  apply hij
  apply hi
  change K ∙ z i = K ∙ z j
  rw [← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hi'),hsm,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hj'))]

variable [Fintype K]

def heavy (K : Type) [Field K] [DecidableEq K] [Fintype K] (r : ℕ) :=
  (ball (0 : V K r) 1)ᶜ

theorem heavy_mem {x : V K r} : x ∈ heavy K r ↔ 2 ≤ hammingNorm x := by
  rw [heavy,mem_compl,ball_iff,hammingDist_zero_left]; omega

theorem heavy_card (K : Type) [Field K] [DecidableEq K] [Fintype K] (r : ℕ) :
    (heavy K r).card = (Fintype.card K)^r - (1+r*(Fintype.card K-1)) := by
  rw [heavy,card_compl,card_ball]
  simp [sum_range_succ]

theorem heavy_count {p : V K k → V K r} (hp : Valid F 1 p) :
    (Fintype.card K-1) * (points F).card ≤ (heavy K r).card := by
  refine (packing_bound le_rfl hp).trans ?_
  classical
  unfold packingNumber
  apply Finset.sup_le
  intro P h
  have h' := (mem_filter.mp h).2
  exact card_le_card fun x hx => heavy_mem.mpr (h'.1 x hx)

theorem heavy_columns (n : ℕ) (h : (Fintype.card K-1)*n ≤ (heavy K r).card) :
    ∃ z : Fin n → V K r, (∀ i, 2 ≤ hammingNorm (z i)) ∧ Function.Injective (fun i => K ∙ z i) := by
  let a := (heavy K r).equivFin.symm
  let D : V K (heavy K r).card →ₗ[K] V K r := fromCols fun i => (a i).val
  have hD (i) : D (axis i) = (a i).val := fromCols_axis _ i
  have hs : heavy K r ⊆ shell D 1 := by
    intro x hx
    obtain ⟨i,hi⟩ := a.surjective ⟨x,hx⟩
    apply shell_one.mpr
    refine ⟨hammingNorm_pos_iff.mp (lt_of_lt_of_le (by decide) (heavy_mem.mp hx)), axis i,
      (hD i).trans (congrArg Subtype.val hi),?_⟩
    simpa using axis_weight i (1 : K) one_ne_zero
  have hle := h.trans (card_le_card hs)
  rw [shell_one_card] at hle
  have hn := Nat.le_of_mul_le_mul_left hle (Nat.sub_pos_of_lt Fintype.one_lt_card)
  obtain ⟨b,_,_,hb,_⟩ := representative_columns D
  refine ⟨fun i => D (axis (b (Fin.castLE hn i))),?_,hb.comp (Fin.castLE_injective hn)⟩
  intro i
  simp only [hD]
  exact heavy_mem.mp (a _).property

theorem linear_of_count (hl : 0 < l) (hf : Function.Surjective F)
    (h : (Fintype.card K-1) * (points F).card ≤ (heavy K r).card) :
    Feasible F 1 r .linear := by
  obtain ⟨a,_,_,_,ha⟩ := representative_columns F
  obtain ⟨z,hw,hi⟩ := heavy_columns _ h
  obtain ⟨i,hi'⟩ := has_column hl hf
  have hn := card_pos.mpr (show (points F).Nonempty from ⟨_,mem_points.mpr ⟨i,hi',rfl⟩⟩)
  exact transfer (covered_points hn ha.ge) (by intro h; cases h) ⟨fromCols z,valid_columns hw hi⟩

theorem count_iff (hl : 0 < l) (hf : Function.Surjective F) :
    red F 1 .unrestricted ≤ r ↔ (Fintype.card K-1)*(points F).card ≤ (heavy K r).card := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := attained F 1 .unrestricted
    obtain ⟨p',hp'⟩ := pad h hp
    exact heavy_count hp'
  intro h
  exact (le_min_iff.mp (basic_order F 1).1).1.trans (red_le (linear_of_count hl hf h))

theorem threshold_iff (hl : 0 < l) (hf : Function.Surjective F) :
    red F 1 .unrestricted ≤ r ↔
      (points F).card ≤ ((Fintype.card K)^r-1)/(Fintype.card K-1)-r := by
  rw [count_iff hl hf,heavy_card]
  obtain ⟨i,hi⟩ := has_column hl hf
  have hn := card_pos.mpr (show (points F).Nonempty from ⟨_,mem_points.mpr ⟨i,hi,rfl⟩⟩)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hpos := Nat.mul_pos (Nat.sub_pos_of_lt hq) hn
  rw [show (points F).card ≤ ((Fintype.card K)^r-1)/(Fintype.card K-1)-r ↔
    ((points F).card+r)*(Fintype.card K-1) ≤ (Fintype.card K)^r-1 from by
        rw [← Nat.le_div_iff_mul_le (by omega)]; omega,
    add_mul,mul_comm (points F).card]
  omega

/-- Ho's threshold, with equality for unrestricted systematic codes. -/
theorem one_error_formula (hl : 0 < l) (hf : Function.Surjective F) :
    red F 1 .unrestricted = red F 1 .linear ∧
    red F 1 .linear = sInf {r : ℕ | (points F).card ≤
      ((Fintype.card K)^r-1)/(Fintype.card K-1)-r} := by
  let S := {s : ℕ | (points F).card ≤ ((Fintype.card K)^s-1)/(Fintype.card K-1)-s}
  have hm : red F 1 .unrestricted ∈ S := (threshold_iff hl hf).mp le_rfl
  have h₁ := Nat.sInf_le hm
  have h₂ := red_le (linear_of_count hl hf ((count_iff hl hf).mp le_rfl))
  have h₃ := (le_min_iff.mp (basic_order F 1).1).1
  have h₄ := (threshold_iff hl hf).mpr (Nat.sInf_mem (show S.Nonempty from ⟨_,hm⟩))
  change _ ∧ red F 1 .linear = sInf S
  omega

theorem regime_thresholds (hl : 0 < l) (hf : Function.Surjective F) :
    let Λ := fun s => ((Fintype.card K)^s-1)/(Fintype.card K-1)-s
    let m := red F 1 .unrestricted
    (m = l+1 ↔ Λ l < (points F).card) ∧
    (m = l ↔ Λ (l-1) < (points F).card ∧ (points F).card ≤ Λ l) ∧
    (m ≤ l-1 ↔ (points F).card ≤ Λ (l-1)) := by
  have h₁ := threshold_iff (r := l) hl hf
  have h₂ := threshold_iff (r := l-1) hl hf
  have h₃ := parity_upper F
  have h₄ := (le_min_iff.mp (basic_order F 1).1).2
  have h₅ := (max_le_iff.mp (basic_order F 1).2.2).2
  dsimp only
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
end
