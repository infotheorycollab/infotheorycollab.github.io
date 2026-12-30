module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Disjoint

/-! The normalized check H and its sixteen-element cosets. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
    {F : V K 31 →ₗ[K] V K 5} {P : V K 31 →ₗ[K] V K 9}
    {H : V K 9 →ₗ[K] V K 5}

omit [Fintype K] [DecidableEq K] in
theorem normalized_check (hf : Function.Surjective F) (hp : Function.Surjective P)
    (hv : finrank K ((LinearMap.ker F).map P) = 4) :
    ∃ H : V K 9 →ₗ[K] V K 5, Function.Surjective H ∧ H.comp P = F ∧
      LinearMap.ker H = (LinearMap.ker F).map P := by
  let U := LinearMap.ker F
  let Q := P.comp U.subtype
  have h₁ := rank_ker F hf
  have h₂ := rank_ker P hp
  have h₃ := Q.finrank_range_add_finrank_ker
  have h₄ : (LinearMap.ker Q).map U.subtype ≤ LinearMap.ker P := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have he : LinearMap.range Q = U.map P := by
    unfold Q
    rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [he,hv] at h₃
  change 5 + finrank K U = _ at h₁
  have hker : LinearMap.ker P ≤ LinearMap.ker F := by
    rw [← Submodule.eq_of_le_of_finrank_eq h₄ (by rw [Submodule.finrank_map_subtype_eq];omega)]
    exact U.map_subtype_le _
  obtain ⟨H,hH⟩ := factor_kernel hp hker
  have hs : Function.Surjective H := by
    intro s
    obtain ⟨x,rfl⟩ := hf s
    exact ⟨P x,DFunLike.congr_fun hH x⟩
  refine ⟨H,hs,hH,Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · rintro _ ⟨x,hx,rfl⟩
    change H.comp P x = 0
    rw [hH]
    exact hx
  have hr := rank_ker H hs
  rw [show finrank K (V K 9) = 9 by simp [V]] at hr
  omega

def fiber9 (H : V K 9 →ₗ[K] V K 5) (s : V K 5) :=
  univ.filter (fun w => H w = s)

theorem fiber_size (hq : Fintype.card K = 2) (hs : Function.Surjective H)
    (s : V K 5) : (fiber9 H s).card = 16 := by
  classical
  have hr := rank_ker H hs
  rw [show finrank K (V K 9) = 9 by simp [V]] at hr
  let := Fintype.ofFinite (LinearMap.ker H)
  obtain ⟨x,hx⟩ := hs s
  let e (v : LinearMap.ker H) := (v : V K 9) + x
  have he : univ.image e = fiber9 H s := by
    ext y
    simp only [mem_image,mem_univ,true_and,fiber9,mem_filter]
    constructor
    · rintro ⟨v,rfl⟩
      rw [show e v = (v : V K 9) + x from rfl,map_add,LinearMap.mem_ker.mp v.property,
        zero_add,hx]
    intro hy
    exact ⟨⟨y-x,by rw [LinearMap.mem_ker,map_sub,hy,hx,sub_self]⟩,sub_add_cancel _ _⟩
  have hi : Function.Injective e := fun _ _ h => Subtype.ext (add_right_cancel h)
  rw [← he,card_image_of_injective _ hi,card_univ,Module.card_eq_pow_finrank (K := K),
    show finrank K (LinearMap.ker H) = 4 by omega,hq]
  decide

omit [Fintype K] [DecidableEq K] in
theorem pairs_fiber (hH : H.comp P = F) {s : V K 5} {w : V K 9}
    (hw : w ∈ pairSet F P s) : H w = s := by
  obtain ⟨i,j,he,rfl⟩ := hw
  rw [← map_add,← LinearMap.comp_apply,hH,map_add,he]

omit [Fintype K] [DecidableEq K] in
theorem pairs_disjoint (hH : H.comp P = F) {s t : V K 5} (hst : s ≠ t) :
    Disjoint (pairSet F P s) (pairSet F P t) :=
  Set.disjoint_left.mpr fun _ hx hy => hst ((pairs_fiber hH hx).symm.trans (pairs_fiber hH hy))

def Leaders (F : V K 31 →ₗ[K] V K 5) (x : V K 5 → V K 31) :=
  x 0 = 0 ∧ ∀ s, F (x s) = s ∧ hammingNorm (x s) ≤ 1

omit [Fintype K] in
theorem leaders_exist (hb : syndromeBall F 1 = Set.univ) : ∃ x, Leaders F x := by
  choose x hx hw using fun s => (show ∃ y, F y = s ∧ hammingNorm y ≤ 1 from
    (show s ∈ syndromeBall F 1 by rw [hb];trivial))
  refine ⟨fun s => if s = 0 then 0 else x s,by simp,fun s => ?_⟩
  by_cases h : s = 0
  · simp [h]
  simp [h,hx,hw]

variable {x : V K 5 → V K 31}

omit [Fintype K] in
theorem leader_mem (hx : Leaders F x) (P : V K 31 →ₗ[K] V K 9)
    (s : V K 5) : P (x s) ∈ region F P s :=
  ⟨x s,(hx.2 s).1,by simpa using (hx.2 s).2.trans (by decide : 1 ≤ 2)⟩

omit [Fintype K] in
theorem shifted_mem (hx : Leaders F x) (P : V K 31 →ₗ[K] V K 9)
    (s : V K 5) (i : Fin 9) : P (x s) + axis i ∈ region F P s := by
  refine ⟨x s,(hx.2 s).1,?_⟩
  rw [hammingDist_comm,← wt_sub,add_sub_cancel_left,weight_axis]
  exact Nat.add_le_add_right (hx.2 s).2 1

end InfoTheory.PaperProofs.LinearFccStructuralGaps
