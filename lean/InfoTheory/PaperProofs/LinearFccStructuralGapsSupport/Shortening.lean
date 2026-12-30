module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Johnson

/-! Puncturing, shortening and endpoint comparisons. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n m k l d r t : ℕ}

def ClassicalAt (K : Type) [Field K] [DecidableEq K] (n k d : ℕ) :=
  ∃ f : V K k → V K n, ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y)

def LinearAt (K : Type) [Field K] [DecidableEq K] (n k d : ℕ) :=
  ∃ f : V K k →ₗ[K] V K n, ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y)

omit [Fintype K] in
theorem linear_at_le (h : LinearAt K n k d) : linearLength K k d ≤ n :=
  Nat.sInf_le (s := {n | LinearAt K n k d}) h

omit [Fintype K] in
theorem classical_at_le (h : ClassicalAt K n k d) : classicalLength K k d ≤ n :=
  Nat.sInf_le (s := {n | ClassicalAt K n k d}) h

omit [Fintype K] in
theorem linear_pad (h : linearLength K k d ≤ n) : LinearAt K n k d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨f,hf⟩ := linearLength_attained K k d
  exact ⟨join f (0 : V K k →ₗ[K] V K r),fun x y hne => by
    rw [join_dist];exact (hf _ _ hne).trans (Nat.le_add_right _ _)⟩

omit [Fintype K] in
theorem systematic_of_linear (hd : 0 < d) (h : LinearAt K (k+r) k d) :
    SystematicAt K k d r := by
  obtain ⟨g,hg⟩ := h
  have hi : Function.Injective g := by
    intro x y h
    by_contra hn
    have hh := hg _ _ hn
    rw [h,hammingDist_self] at hh
    omega
  have he : finrank K (LinearMap.range g) = k := by
    rw [LinearMap.finrank_range_of_inj hi];simp [V]
  have hs := systematic_subspace (d := d) (LinearMap.range g) (by
    rintro _ ⟨x,rfl⟩ hx
    simpa using hg x 0 (fun h => hx (by rw [h,map_zero])))
  rwa [he,Fintype.card_fin,Nat.add_sub_cancel_left] at hs

omit [Fintype K] in
theorem linear_shorter (hd : 0 < d) (hk : k ≤ m) (h : LinearAt K (m+r) m d) :
    LinearAt K (k+r) k d := by
  obtain ⟨p,hp⟩ := systematic_at_shorten (systematic_of_linear hd h) hk
  exact ⟨join LinearMap.id p,fun x y h => by rw [join_dist];exact hp _ _ h⟩

omit [Field K] [Fintype K] in
theorem drop_distance (x y : V K (n+1)) :
    hammingDist x y = hammingDist (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) +
      if x (Fin.last n) ≠ y (Fin.last n) then 1 else 0 := by
  rw [dist_sum,Fin.sum_univ_castSucc,dist_sum]
  rfl

omit [Fintype K] in
theorem linear_puncture (h : LinearAt K (n+1) k (d+1)) : LinearAt K n k d := by
  obtain ⟨g,hg⟩ := h
  let f : V K (n+1) →ₗ[K] V K n := LinearMap.pi fun i => LinearMap.proj i.castSucc
  refine ⟨f.comp g,fun x y hxy => ?_⟩
  have hh := hg _ _ hxy
  rw [drop_distance] at hh
  change d ≤ hammingDist (g x ∘ Fin.castSucc) (g y ∘ Fin.castSucc)
  split at hh <;> omega

theorem one_shorter (h : ClassicalAt K (n+1) (k+1) d) :
    ClassicalAt K n k d := by
  obtain ⟨g,hg⟩ := h
  let f := fun x => g x (Fin.last n)
  let S (y : K) := univ.filter fun x => f x = y
  have he : (univ : Finset (V K (k+1))).card = ∑ y, (S y).card :=
    card_eq_sum_card_fiberwise (f := f) (fun _ _ => mem_univ _)
  have hh : ∃ y, Fintype.card (V K k) ≤ Fintype.card ↥(S y) := by
    by_contra! hn
    have hl := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun y _ =>
      (show (S y).card < Fintype.card (V K k) by simpa using hn y))
    rw [← he] at hl
    simp [V,pow_succ,mul_comm] at hl
  obtain ⟨y,hy⟩ := hh
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hy
  refine ⟨fun x => g (e x).val ∘ Fin.castSucc,fun x z h => ?_⟩
  have h₁ (x : V K k) : g (e x).val (Fin.last n) = y := (mem_filter.mp (e x).property).2
  have h₂ := hg (e x).val (e z).val (fun hh => h (e.injective (Subtype.ext hh)))
  rw [drop_distance,h₁,h₁] at h₂
  simpa using h₂

theorem classical_shorter (hk : k ≤ m) (h : ClassicalAt K (m+r) m d) :
    ClassicalAt K (k+r) k d := by
  induction m,hk using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    apply ih
    rw [show m+1+r = m+r+1 by omega] at h
    exact one_shorter h

def EndpointOptimal (K : Type) [Field K] [DecidableEq K] (k t r : ℕ) :=
  classicalLength K k (2*t+1) = k+r ∧
    red (identity K k) t .unrestricted = r ∧ linearLength K k (2*t+1) = k+r

omit [Fintype K] in
theorem endpoint_optimal (hl : k+r ≤ classicalLength K k (2*t+1))
    (hu : LinearAt K (k+r) k (2*t+1)) : EndpointOptimal K k t r := by
  have hh := length_systematic (K := K) (k := k) (t := t)
  have := linear_at_le hu
  unfold EndpointOptimal
  omega

theorem force_packing {F : V K k →ₗ[K] V K l} (ht : 0 < t)
    (h : packingNumber K r t < (Fintype.card K-1)*(points F).card) :
    r+1 ≤ red F t .unrestricted := by
  by_contra! hn
  obtain ⟨p,hp⟩ := attained F t .unrestricted
  obtain ⟨p',hp'⟩ := pad (Nat.le_of_lt_succ hn) hp
  exact h.not_ge (packing_bound ht hp')

theorem exact_packing {F : V K k →ₗ[K] V K l} (ht : 0 < t)
    (h : packingNumber K r t < (Fintype.card K-1)*(points F).card)
    (hu : LinearAt K (r+1) l (2*t)) :
    red F t .unrestricted = r+1 ∧ red F t .linear = r+1 ∧ red F t .coset = r+1 ∧
      (gaps F t).1 = 0 := by
  have h₁ := force_packing (F := F) ht h
  have h₂ := (coset_linear_bound (t := t) F).trans (linear_at_le hu)
  have h₃ := le_min_iff.mp (basic_order F t).1
  have h₄ := max_le_iff.mp (basic_order F t).2.2
  simp only [gaps]
  omega

omit [Fintype K] in
theorem unrestricted_fcc_bound {F : V K k →ₗ[K] V K l}
    (h : Feasible (identity K k) t r .unrestricted) :
    red F t .unrestricted ≤ r := by
  obtain ⟨p,hp⟩ := h
  exact red_le (m := .unrestricted) ⟨p,fun x y hxy => hp x y
    (fun he => hxy (congrArg F he))⟩

end InfoTheory.PaperProofs.LinearFccStructuralGaps
