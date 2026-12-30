module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Systematic
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Projection

/-! Classical-code inequalities at the systematic, coset and free endpoints. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] {k l d t r : ℕ}
variable {F : V K k →ₗ[K] V K l}

theorem linear_length_le {f : V K k →ₗ[K] V K r}
    (h : ∀ x, x ≠ 0 → d ≤ hammingNorm (f x)) : linearLength K k d ≤ r := by
  apply Nat.sInf_le (s := {n : ℕ | ∃ g : V K k →ₗ[K] V K n, ∀ x y, x ≠ y →
    d ≤ hammingDist (g x) (g y)})
  refine ⟨f,fun x y hn => ?_⟩
  rw [← wt_sub,← map_sub]
  exact h _ (sub_ne_zero.mpr hn)

theorem length_mono {d' : ℕ} (hd : d ≤ d') : linearLength K k d ≤ linearLength K k d' := by
  obtain ⟨f,hf⟩ := linearLength_attained K k d'
  exact linear_length_le (f := f) fun x hx => hd.trans (by simpa using hf x 0 hx)

theorem free_length (hf : Function.Surjective F) :
    l + red F t .free = linearLength K l (2*t+1) := by
  have he : red F t .free = red (identity K l) t .free := by
    unfold red
    congr 1
    ext n
    exact (free_iff hf).trans (free_iff (F := identity K l) Function.surjective_id).symm
  apply le_antisymm
  · rw [he,← length_systematic_linear]
    exact Nat.add_le_add_left (basic_order _ _).2.1 _
  obtain ⟨g,hg⟩ := (free_iff hf).mp (attained F t .free)
  exact linear_length_le (f := g) fun x hx => by simpa using hg x 0 hx

theorem coset_linear_bound (F : V K k →ₗ[K] V K l) :
    red F t .cosetLinear ≤ linearLength K l (2*t) := by
  obtain ⟨g,hg⟩ := linearLength_attained K l (2*t)
  apply red_le
  refine ⟨g,fun x y h => ?_⟩
  have hn : 0 < hammingDist x y := hammingDist_pos.mpr (fun he => h (congrArg F he))
  have hh := hg _ _ h
  simp only [LinearMap.comp_apply]
  omega

theorem systematic_gap_bound (hf : Function.Surjective F) :
    (gaps F t).2 ≤ l - (linearLength K l (2*t+1) - linearLength K l (2*t)) := by
  have h := free_length (t := t) hf
  have h₁ := (max_le_iff.mp (basic_order F t).2.2).1
  have h₂ := coset_linear_bound (t := t) F
  have h₃ := length_mono (K := K) (k := l) (show 2*t ≤ 2*t+1 by omega)
  simp only [gaps]
  omega

theorem coset_linear_full (hf : Function.Surjective F) (hb : syndromeBall F 1 = Set.univ) :
    red F t .cosetLinear = linearLength K l (2*t) := by
  apply le_antisymm (coset_linear_bound F)
  obtain ⟨g,hg⟩ := attained F t .cosetLinear
  apply linear_length_le (f := g)
  intro x hx
  have h := coset_distance (p := g) hf hg (i := 1) (by rw [hb];trivial) (show x ≠ 0 from hx)
  rw [map_zero,hammingDist_zero_right] at h
  omega

variable [Fintype K]

omit [DecidableEq K] in
theorem info_set (hf : Function.Surjective F) :
    ∃ e : V K l ≃ₗ[K] V K l, Covered e.toLinearMap F := by
  classical
  let S := Set.range fun i => F (axis i)
  have hS : Submodule.span K S = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hf y
    rw [pi_eq_sum_univ x,map_sum]
    exact Submodule.sum_mem _ (fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent K S
  let b : Basis s K (V K l) := Basis.mk hi (by rw [Subtype.range_val,he,hS])
  have hc : Fintype.card s = l := by rw [← finrank_eq_card_basis b];simp [V]
  let e := Fintype.equivFinOfCardEq hc
  let a := b.reindex e
  refine ⟨a.equivFun.symm,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hs (e.symm i).property
  have ha : a i = F (axis j) := by simpa [a,b] using hj.symm
  have he' : a.equivFun (a i) = axis i := funext (a.equivFun_self i)
  exact ⟨j,1,by rw [one_smul,← ha,← he'];exact a.equivFun.symm_apply_apply _⟩

theorem unrestricted_class_lower (hf : Function.Surjective F) :
    classicalLength K l (2*t+1) ≤ l + red F t .unrestricted := by
  obtain ⟨e,he⟩ := info_set hf
  obtain ⟨p,hp⟩ := transfer he (show Mode.unrestricted ≠ .free by intro h; cases h) (attained F t .unrestricted)
  have h : Feasible (identity K l) t (red F t .unrestricted) .unrestricted :=
    ⟨p,fun x y hxy => hp _ _ (e.injective.ne hxy)⟩
  exact length_systematic.1.trans (Nat.add_le_add_left (red_le h) _)

end InfoTheory.PaperProofs.LinearFccStructuralGaps
