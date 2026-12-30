module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Projection
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Blocks

/-! From scalar-stable two-summand coverings to one-error gap witnesses. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K W : Type} [Field K] [DecidableEq K] [Fintype K] [AddCommGroup W] [Module K W]
    {k l b r t : ℕ}

def ClosedDirections (K : Type) [Field K] [Module K W] (S : Finset W) :=
  0 ∈ S ∧ ∀ a : K, ∀ y ∈ S, a • y ∈ S

def Covers (S : Finset W) := ∀ v : W, ∃ x ∈ S, ∃ y ∈ S, x+y = v

def SphereCover (K : Type) [Field K] [Fintype K] [DecidableEq K] (l b : ℕ) :=
  ∃ k > l, ∃ F : V K k →ₗ[K] V K l, syndromeBall F 2 = Set.univ ∧ (outcomes F 1).card ≤ b

def Attains (K : Type) [Field K] [DecidableEq K] (l b : ℕ) :=
  ∃ k > l, ∃ F : V K k →ₗ[K] V K l, Function.Surjective F ∧ (gaps F 1).1 = b

omit [Fintype K] in
theorem column_in_ball (F : V K k →ₗ[K] V K l) (i : Fin k) :
    F (axis i) ∈ syndromeBall F 1 :=
  ⟨axis i,rfl,by simpa using (axis_weight i (1 : K) one_ne_zero).le⟩

theorem realize_directions (S : Finset W) (h : ClosedDirections K S)
    (e : W ≃ₗ[K] V K l) :
    ∃ k > l, ∃ F : V K k →ₗ[K] V K l, outcomes F 1 = S.image e := by
  let u := S.equivFin.symm
  let z : Fin (S.card+(l+1)) → V K l := Fin.addCases (motive := fun _ => V K l)
    (fun i => e (u i).val) (fun _ => 0)
  have hz (i) : z i ∈ S.image e := by
    cases i using Fin.addCases with
    | left i => simp [z]
    | right _ => exact mem_image.mpr ⟨0,h.1,by simp [z]⟩
  refine ⟨_,show l < S.card+(l+1) by omega,fromCols z,?_⟩
  ext y
  rw [mem_outcomes]
  constructor
  · rintro ⟨x,rfl,hx⟩
    rcases hx.eq_or_lt with he|he
    · obtain ⟨i,a,_,rfl⟩ := one_axis he
      obtain ⟨v,hv,hu⟩ := mem_image.mp (hz i)
      exact mem_image.mpr ⟨_,h.2 a _ hv,by rw [map_smul,map_smul,fromCols_axis,hu]⟩
    have hx0 := hammingNorm_eq_zero.mp (show hammingNorm x = 0 by omega)
    exact mem_image.mpr ⟨0,h.1,by rw [hx0,map_zero,map_zero]⟩
  intro hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi⟩ := u.surjective ⟨x,hx⟩
  have he := column_in_ball (fromCols z) (Fin.castAdd (l+1) i)
  rwa [fromCols_axis,show z _ = e x by simp [z,hi]] at he

omit [Fintype K] in
theorem two_full {S : Finset W} (hc : Covers S) (e : W ≃ₗ[K] V K l)
    {F : V K k →ₗ[K] V K l} (hh : ∀ x ∈ S, e x ∈ syndromeBall F 1) :
    syndromeBall F 2 = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro y
  obtain ⟨w,rfl⟩ := e.surjective y
  obtain ⟨x,hx,z,hz,rfl⟩ := hc w
  rw [map_add]
  exact add_ball (hh _ hx) (hh _ hz)

theorem sphere_cover [FiniteDimensional K W] {S : Finset W} (h : ClosedDirections K S)
    (hc : Covers S) (hs : S.card ≤ b) (hd : finrank K W = l) : SphereCover K l b := by
  let e := LinearEquiv.ofFinrankEq (R := K) W (V K l) (by simp [V,hd])
  obtain ⟨k,hk,F,hF⟩ := realize_directions S h e
  refine ⟨k,hk,F,two_full hc e ?_,by rw [hF];exact card_image_le.trans hs⟩
  exact fun _ hx => mem_outcomes.mp (hF.symm ▸ mem_image_of_mem e hx)

theorem unrestricted_upper {F : V K k →ₗ[K] V K l}
    (hl : 0 < l) (hf : Function.Surjective F)
    (h : (outcomes F 1).card + r*(Fintype.card K-1) ≤ Fintype.card K^r) :
    red F 1 .unrestricted ≤ r := by
  rw [count_iff hl hf,heavy_card]
  rw [outcomes_card] at h
  omega

theorem cover_witness (hl : 0 < l) (hs : SphereCover K l b)
    (hb : b+r*(Fintype.card K-1) ≤ Fintype.card K^r) :
    ∃ k > l, ∃ F : V K k →ₗ[K] V K l, Function.Surjective F ∧
      syndromeBall F 2 = Set.univ ∧ red F 1 .unrestricted ≤ r ∧ l-r ≤ (gaps F 1).1 := by
  obtain ⟨k,hk,F,hf,hb'⟩ := hs
  obtain ⟨h₁,h₂⟩ := full_coset_lower (t := 1) hf
  have hr := unrestricted_upper (r := r) hl h₁ (by omega)
  exact ⟨k,hk,F,h₁,hf,hr,by simp only [gaps];omega⟩

theorem cover_attains (hl : 0 < l) (hs : SphereCover K l b)
    (hb : b+r*(Fintype.card K-1) ≤ Fintype.card K^r)
    (hex : Fintype.card K = 2 → l ≠ 3) (he : slack (Fintype.card K) l = l-r) :
    Attains K l (l-r) := by
  obtain ⟨k,hk,F,hf,_,_,hr⟩ := cover_witness hl hs hb
  exact ⟨k,hk,F,hf,le_antisymm ((one_ceiling hl hf hex).trans he.le) hr⟩

theorem blocks_cover (K : Type) [Field K] [DecidableEq K] [Fintype K] (m n : ℕ) :
    SphereCover K (m+n) (Fintype.card K ^ m + Fintype.card K ^ n - 1) := by
  let A : Finset (V K m × V K n) := univ.image fun x => (x,0)
  let B : Finset (V K m × V K n) := univ.image fun y => (0,y)
  have ha : A.card ≤ Fintype.card K ^ m := card_image_le.trans (by simp [V])
  have hb : B.card ≤ Fintype.card K ^ n := card_image_le.trans (by simp [V])
  have h0 : (0 : V K m × V K n) ∈ A ∩ B := by simp [A,B,Prod.zero_eq_mk]
  have hc := card_union_add_card_inter A B
  have hp := card_pos.mpr ⟨_,h0⟩
  apply sphere_cover (S := A ∪ B) _ _ (by omega) (by simp [finrank_prod,V])
  · refine ⟨mem_union.mpr (Or.inl (mem_inter.mp h0).1),fun a x hx => ?_⟩
    simp only [A,B,mem_union,mem_image] at hx
    rcases hx with ⟨x,_,rfl⟩|⟨y,_,rfl⟩
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨a • x,mem_univ _,by simp⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨a • y,mem_univ _,by simp⟩))
  rintro ⟨x,y⟩
  exact ⟨(x,0),mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ _))),
    (0,y),mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ _))), by simp⟩

theorem compact_cover (hl : 0 < l) (hs : SphereCover K l b)
    (hb : b+r*(Fintype.card K-1) ≤ Fintype.card K^r)
    (hex : Fintype.card K = 2 → l ≠ 3) (he : slack (Fintype.card K) l = l-r) :
    ∃ ν, ν ≤ (Fintype.card K^r-1)/(Fintype.card K-1)-r ∧
      ∃ F : V K ν →ₗ[K] V K l, Function.Surjective F ∧
        (points F).card = ν ∧ syndromeBall F 2 = Set.univ ∧ (gaps F 1).1 = l-r := by
  obtain ⟨k,hk,F,hf,hb',hr,hg⟩ := cover_witness hl hs hb
  obtain ⟨a,_,_,_,ha⟩ := representative_columns F
  obtain ⟨hs,_,hgap,heq⟩ := duplicate_column_invariance hl hf ha 1
  exact ⟨_,(threshold_iff hl hf).mp hr,_,hs,congrArg card ha,(heq 2).trans hb',
    (congrArg Prod.fst hgap).trans (le_antisymm ((one_ceiling hl hf hex).trans he.le) hg)⟩

/-- All vectors have a representation on at most two of the designated lines.
Repeated generators and zero coefficients are allowed. -/
def Saturating (K : Type) [Field K] [Module K W] {n : ℕ} (z : Fin n → W) : Prop :=
  ∀ x : W, ∃ i j : Fin n, ∃ a b : K, a • z i + b • z j = x

theorem from_sat {n : ℕ} {z : Fin n → W} [FiniteDimensional K W]
    (hs : Saturating K z) (hd : finrank K W = l) :
    SphereCover K l (n*(Fintype.card K-1)+1) := by
  classical
  let f (p : Fin n × K) := p.2 • z p.1
  let S := insert 0 ((univ ×ˢ (univ.erase (0:K))).image f)
  have he (i : Fin n) (a : K) : a • z i ∈ S := by
    by_cases ha : a = 0
    · simp [S,ha]
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨(i,a),by simp [ha],rfl⟩))
  apply sphere_cover (S := S) _ _ _ hd
  · refine ⟨mem_insert_self _ _,fun a x hx => ?_⟩
    rcases mem_insert.mp hx with rfl|hx
    · simp [S]
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    simpa [f,mul_smul] using he p.1 (a*p.2)
  · intro x
    obtain ⟨i,j,a,b,hh⟩ := hs x
    exact ⟨_,he i a,_,he j b,hh⟩
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact card_image_le.trans (by simp [card_erase_of_mem])

end InfoTheory.PaperProofs.LinearFccStructuralGaps
