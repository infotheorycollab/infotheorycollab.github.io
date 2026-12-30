module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Hyperplane

/-! Radius-two decoding regions. Splitting a low-weight word and its
parity proves necessity and sufficiency for arbitrary binary rank. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l r : ℕ}
    {F : V K k →ₗ[K] V K l} {P : V K k →ₗ[K] V K r}

def region (F : V K k →ₗ[K] V K l) (P : V K k →ₗ[K] V K r) (s : V K l) :=
  {w | ∃ x, F x = s ∧ hammingNorm x + hammingDist (P x) w ≤ 2}

def pairSet (F : V K k →ₗ[K] V K l) (P : V K k →ₗ[K] V K r) (s : V K l) :=
  {w | ∃ i j, F (axis i) + F (axis j) = s ∧ P (axis i) + P (axis j) = w}

def Tset (F : V K k →ₗ[K] V K l) (P : V K k →ₗ[K] V K r) (s : V K l) :=
  {w | ∃ i, F (axis i) = s ∧ hammingDist (P (axis i)) w ≤ 1} ∪ pairSet F P s

theorem wt_xor (hq : Fintype.card K = 2) (x y : V K k) :
    hammingNorm (x+y) = hammingDist x y := by
  have he : y = -y := eq_neg_of_add_eq_zero_left (cube_add hq y)
  rw [← wt_sub,sub_eq_add_neg,← he]

omit [Fintype K] in
theorem split_weight {x : V K k} {m n : ℕ} (h : hammingNorm x ≤ m+n) :
    ∃ u v, hammingNorm u ≤ m ∧ hammingNorm v ≤ n ∧ x = u+v := by
  obtain ⟨_,_,⟨u,rfl,hu⟩,⟨v,rfl,hv⟩,he⟩ := split_ball
    (show x ∈ syndromeBall (identity K k) (m+n) from ⟨x,rfl,h⟩)
  exact ⟨u,v,hu,hv,he⟩

theorem region_iff (hq : Fintype.card K = 2) :
    Valid F 2 P ↔ ∀ s u w, w ∈ region F P s → w ∈ region F P u → s = u := by
  constructor
  · rintro h _ _ w ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    by_contra hn
    have hd := h x y hn
    have hh := hammingDist_triangle (P x) w (P y)
    rw [hammingDist_comm w] at hh
    have he := wt_of_sub x y
    rw [wt_sub] at he
    omega
  intro h x y hne
  by_contra! hh
  rw [← wt_xor hq,← wt_xor hq (P x),← map_add] at hh
  let a := min 2 (hammingNorm (x+y))
  let b := hammingNorm (x+y)-a
  obtain ⟨u,v,hu,hv,he⟩ := split_weight (show hammingNorm (x+y) ≤ a+b by unfold b a;omega)
  obtain ⟨c,d,hc,hd,hp⟩ := split_weight
    (show hammingNorm (P (x+y)) ≤ (2-a)+(2-b) by unfold b a;omega)
  have h₁ : P u+c ∈ region F P (F u) := by
    refine ⟨u,rfl,?_⟩
    rw [← wt_xor hq,← add_assoc,cube_add hq,zero_add]
    unfold a at *
    omega
  have h₂ : P u+c ∈ region F P (F v) := by
    refine ⟨v,rfl,?_⟩
    rw [← wt_xor hq,← add_assoc,add_comm (P v),← map_add,← he,hp,add_comm c,
      add_assoc,cube_add hq,add_zero]
    unfold b a at *
    omega
  have hh' := h _ _ _ h₁ h₂
  have he' := congrArg F he
  rw [map_add,map_add,hh',cube_add hq] at he'
  exact hne (add_right_cancel (he'.trans (cube_add hq _).symm))

theorem region_nonzero (hq : Fintype.card K = 2) {s : V K l} (hs : s ≠ 0) :
    region F P s = Tset F P s := by
  ext w
  constructor
  · rintro ⟨x,hx,hw⟩
    have hn : hammingNorm x ≠ 0 := by
      intro h
      rw [hammingNorm_eq_zero.mp h,map_zero] at hx
      exact hs hx.symm
    rcases (show hammingNorm x = 1 ∨ hammingNorm x = 2 by omega) with h|h
    · obtain ⟨i,c,hc,rfl⟩ := one_axis h
      rw [(binary_values hq c).resolve_left hc,one_smul] at hx hw h
      exact .inl ⟨i,hx,by omega⟩
    obtain ⟨i,j,_,hi,hj,he⟩ := two_axis h
    rw [(binary_values hq _).resolve_left hi,(binary_values hq _).resolve_left hj,one_smul,
      one_smul] at he
    exact .inr ⟨i,j,by rw [← map_add,← he,hx],by
      rw [← map_add,← he];exact hammingDist_eq_zero.mp (by omega)⟩
  rintro (⟨i,hi,hw⟩|⟨i,j,hij,hw⟩)
  · exact ⟨axis i,hi,by rw [weight_axis];omega⟩
  exact ⟨axis i+axis j,by rw [map_add,hij],by
    rw [map_add,hw,hammingDist_self,add_zero]
    exact (wt_triangle _ _).trans (by rw [weight_axis,weight_axis])⟩

theorem region_zero (hq : Fintype.card K = 2) (hd : Distinct F) :
    region F P 0 = {w | hammingNorm w ≤ 2} := by
  ext w
  constructor
  · rintro ⟨x,hx,hw⟩
    rcases (show hammingNorm x = 0 ∨ hammingNorm x = 1 ∨ hammingNorm x = 2 by omega)
      with h|h|h
    · simpa [hammingNorm_eq_zero.mp h] using hw
    · obtain ⟨i,c,hc,rfl⟩ := one_axis h
      rw [(binary_values hq c).resolve_left hc,one_smul] at hx
      exact False.elim (hd.1 i hx)
    obtain ⟨i,j,hij,hi,hj,he⟩ := two_axis h
    rw [he,(binary_values hq _).resolve_left hi,(binary_values hq _).resolve_left hj,one_smul,
      one_smul,map_add] at hx
    exact False.elim (hij (hd.2 (add_right_cancel (hx.trans (cube_add hq _).symm))))
  intro hw
  exact ⟨0,map_zero F,by simpa using (show hammingNorm w ≤ 2 from hw)⟩

theorem disjoint_criterion (hq : Fintype.card K = 2) (hd : Distinct F) :
    Valid F 2 P ↔
    (∀ i, 4 ≤ hammingNorm (P (axis i))) ∧
    (∀ i j, i ≠ j → 3 ≤ hammingDist (P (axis i)) (P (axis j))) ∧
    (∀ s, s ≠ 0 → ∀ w ∈ Tset F P s, 2 < hammingNorm w) ∧
    (∀ s u, s ≠ 0 → u ≠ 0 → s ≠ u → Disjoint (Tset F P s) (Tset F P u)) := by
  constructor
  · intro h
    obtain ⟨hw,hs⟩ := singleton_bounds hd h (map_zero P)
    have he := (region_iff hq).mp h
    refine ⟨hw,hs,?_,?_⟩
    · intro s hn w hm
      by_contra! hh
      exact hn (he s 0 w (by rw [region_nonzero hq hn];exact hm)
        (by rw [region_zero hq hd];exact hh))
    intro s u hn hu hne
    rw [← region_nonzero hq hn,← region_nonzero hq hu,Set.disjoint_left]
    exact fun _ hx hy => hne (he _ _ _ hx hy)
  rintro ⟨_,_,hw,hdj⟩
  apply (region_iff hq).mpr
  intro s u w hs hu
  by_contra hn
  by_cases hs' : s = 0
  · subst s
    rw [region_zero hq hd] at hs
    rw [region_nonzero hq (Ne.symm hn)] at hu
    exact (not_lt_of_ge hs) (hw u (Ne.symm hn) w hu)
  rw [region_nonzero hq hs'] at hs
  by_cases hu' : u = 0
  · subst u
    rw [region_zero hq hd] at hu
    exact (not_lt_of_ge hu) (hw s hs' w hs)
  rw [region_nonzero hq hu'] at hu
  exact Set.disjoint_left.mp (hdj s u hs' hu' hn) hs hu

end InfoTheory.PaperProofs.LinearFccStructuralGaps
