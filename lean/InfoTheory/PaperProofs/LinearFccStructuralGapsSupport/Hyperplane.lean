module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Golay

/-! The nine finite fiber bounds imply spanning, full rank and the image bound. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

def planeCap : ℕ → ℕ
  | 1 => 24
  | 2 => 26
  | 3 => 28
  | 4 => 29
  | 5 => 27
  | 6 => 28
  | 7 => 29
  | 8 => 30
  | _ => 27

def PlaneCertificate (K : Type) [Field K] [DecidableEq K] :=
  ∀ h : V K 9 →ₗ[K] K, h ≠ 0 → ∀ P : Finset (V K 9), Packing 2 P →
    (∀ x ∈ P, h x = 0) → P.card ≤ planeCap (hammingNorm (fun i => h (axis i)))

theorem planeCap_lt (n : ℕ) : planeCap n < 31 := by
  unfold planeCap
  split <;> decide

omit [Fintype K] in
theorem packing_span (hc : PlaneCertificate K) {z : Fin 31 → V K 9}
    (hw : ∀ i, 4 ≤ hammingNorm (z i))
    (hs : ∀ i j, i ≠ j → 3 ≤ hammingDist (z i) (z j)) :
    Submodule.span K (Set.range z) = ⊤ := by
  let U := Submodule.span K (Set.range z)
  change U = ⊤
  by_contra hn
  obtain ⟨x,hx⟩ : ∃ x, x ∉ U := by
    by_contra! hU
    exact hn (top_unique fun x _ => hU x)
  have hq : U.mkQ x ≠ 0 := by simpa using hx
  obtain ⟨u,hu⟩ := Projective.exists_dual_ne_zero K hq
  have he : u.comp U.mkQ ≠ 0 := fun h => hu (DFunLike.congr_fun h x)
  have hpack : Packing 2 (univ.image z) := by
    constructor
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact hw i
    intro v hv w hw' hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw'
    exact hs _ _ (fun h => hne (congrArg z h))
  have hi : Function.Injective z := by
    intro i j h
    by_contra hn'
    have h' := hs _ _ hn'
    simp [h] at h'
  have h := hc _ he _ hpack (by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    have hm : z i ∈ U := Submodule.subset_span ⟨i,rfl⟩
    rw [LinearMap.comp_apply,show U.mkQ (z i) = 0 from
      Submodule.Quotient.mk_eq_zero U |>.mpr hm,map_zero])
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at h
  exact (not_lt_of_ge h) (planeCap_lt _)

variable {F : V K 31 →ₗ[K] V K 5}

omit [Fintype K] in
theorem parity_span (hc : PlaneCertificate K) (hd : Distinct F)
    {p : V K 31 → V K 9} (hp : Valid F 2 p) (h0 : p 0 = 0) :
    Submodule.span K (Set.range fun i => p (axis i)) = ⊤ :=
  packing_span hc (singleton_bounds hd hp h0).1 (singleton_bounds hd hp h0).2

omit [Fintype K] in
theorem parity_rank (hc : PlaneCertificate K) (hf : Function.Surjective F) (hd : Distinct F)
    {P : V K 31 →ₗ[K] V K 9} (hp : Valid F 2 P) :
    Function.Surjective P ∧ finrank K (LinearMap.range P) = 9 ∧
      4 ≤ finrank K ((LinearMap.ker F).map P) := by
  have h : Submodule.span K (Set.range fun i => P (axis i)) ≤ LinearMap.range P :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩)
  rw [parity_span hc hd hp (map_zero P)] at h
  have hs := LinearMap.range_eq_top.mp (top_unique h)
  refine ⟨hs,by rw [top_unique h];simp [V],?_⟩
  let U := LinearMap.ker F
  let Q := P.comp U.subtype
  have h₁ := rank_ker F hf
  have h₂ := rank_ker P hs
  have h₃ := Q.finrank_range_add_finrank_ker
  have h₄ : finrank K (LinearMap.ker Q) ≤ finrank K (LinearMap.ker P) := by
    rw [← Submodule.finrank_map_subtype_eq U]
    apply Submodule.finrank_mono
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have he : LinearMap.range Q = U.map P := by
    unfold Q
    rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [he] at h₃
  change 5 + finrank K U = _ at h₁
  change 4 ≤ finrank K (U.map P)
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
