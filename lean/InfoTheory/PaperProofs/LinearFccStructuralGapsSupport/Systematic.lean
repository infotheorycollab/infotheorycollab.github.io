module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.NormCodes
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Packing

/-! Systematic shortening at any information set and the classical obstruction. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] {ι : Type} [Fintype ι] {k l n t r d : ℕ}

theorem puncture_sum (W : Submodule K (ι → K)) (f : Fin k → ι)
    (hf : Function.Injective f) :
    ∃ g : W →ₗ[K] V K (Fintype.card ι-k), ∀ x y : W,
      hammingDist x.val y.val = hammingDist (x.val ∘ f) (y.val ∘ f) + hammingDist (g x) (g y) := by
  classical
  let S := univ.image f
  have h : Fintype.card ↥(Sᶜ : Finset ι) = Fintype.card ι - k := by
    rw [Fintype.card_coe,card_compl,show S = univ.image f from rfl,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq h).symm
  let g : W →ₗ[K] V K (Fintype.card ι-k) :=
    LinearMap.pi fun i => (LinearMap.proj (e i).val).comp W.subtype
  refine ⟨g,fun x y => ?_⟩
  let v (i : ι) := if x.val i ≠ y.val i then 1 else (0:ℕ)
  have hs : ∑ i ∈ S, v i = hammingDist (x.val ∘ f) (y.val ∘ f) := by
    rw [dist_sum,sum_image hf.injOn]
    rfl
  have he : ∑ i ∈ Sᶜ, v i = hammingDist (g x) (g y) := by
    rw [dist_sum,← sum_attach]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [← he,← hs,sum_add_sum_compl]
  exact card_filter _ _

def SystematicAt (K : Type) [Field K] [DecidableEq K] (k d r : ℕ) : Prop :=
  ∃ p : V K k →ₗ[K] V K r, ∀ x y, x ≠ y → d ≤ hammingDist x y + hammingDist (p x) (p y)

theorem systematic_subspace (W : Submodule K (ι → K))
    (hd : ∀ c ∈ W, c ≠ 0 → d ≤ hammingNorm c) :
    SystematicAt K (finrank K W) d (Fintype.card ι - finrank K W) := by
  obtain ⟨f,hf,e,he⟩ := coordinate_basis W
  obtain ⟨g,hg⟩ := puncture_sum W f hf
  refine ⟨g.comp e.symm.toLinearMap,?_⟩
  intro x y h
  have hx (x : V K (finrank K W)) : (e.symm x).val ∘ f = x := by
    funext i
    exact (he _ i).symm.trans (congrFun (e.apply_symm_apply x) i)
  have hh := hg (e.symm x) (e.symm y)
  rw [hx,hx,hammingDist_eq_hammingNorm,neg_add_eq_sub] at hh
  apply le_trans _ hh.le
  exact hd _ (W.sub_mem (e.symm y).property (e.symm x).property)
    (sub_ne_zero.mpr (fun hxy => h (e.symm.injective (Subtype.ext hxy.symm))))

theorem systematic_at_shorten (h : SystematicAt K n d r) (hk : k ≤ n) :
    SystematicAt K k d r := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨p,hp⟩ := h
  let b := join (LinearMap.id : V K k →ₗ[K] _) (0 : V K k →ₗ[K] V K a)
  have hb (x y : V K k) : hammingDist (b x) (b y) = hammingDist x y := by
    simp [b,join_dist]
  refine ⟨p.comp b,fun x y h => ?_⟩
  have hn : b x ≠ b y := by
    intro he
    have hh := hb x y
    rw [he,hammingDist_self] at hh
    exact h (hammingDist_eq_zero.mp hh.symm)
  simpa [hb] using hp _ _ hn

theorem shorten_systematic (h : SystematicAt K n (2*t+1) r)
    (F : V K k →ₗ[K] V K l) (hk : k ≤ n) : Feasible F t r .linear := by
  obtain ⟨p,hp⟩ := systematic_at_shorten h hk
  exact ⟨p,fun x y h => hp _ _ (fun he => h (congrArg F he))⟩

theorem shorten_checks {A : Type} [AddCommGroup A] [Module K A] {H : ι → A}
    (h : CodeParams K H n r (2*t+1)) (F : V K k →ₗ[K] V K l)
    (hk : k+r ≤ n) : red F t .linear ≤ r := by
  obtain ⟨hn,hr,hd⟩ := h
  exact (red_le (shorten_systematic (systematic_subspace _ hd) F (by omega))).trans (by omega)

def linearLength (K : Type) [Field K] [DecidableEq K] (k d : ℕ) :=
  sInf {n : ℕ | ∃ f : V K k →ₗ[K] V K n, ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y)}

theorem code_length {A : Type} [AddCommGroup A] [Module K A] {H : ι → A}
    (h : CodeParams K H n r d) (hk : k+r ≤ n) : linearLength K k d ≤ k+r := by
  obtain ⟨hn,hr,hd⟩ := h
  obtain ⟨p,hp⟩ := systematic_at_shorten (systematic_subspace _ hd)
    (show k ≤ finrank K (LinearMap.ker (checks K H)) by omega)
  have hn' : k+(Fintype.card ι - finrank K (LinearMap.ker (checks K H))) ≤ k+r := by omega
  refine le_trans ?_ hn'
  apply Nat.sInf_le (s := {n : ℕ | ∃ f : V K k →ₗ[K] V K n, ∀ x y, x ≠ y →
    d ≤ hammingDist (f x) (f y)})
  exact ⟨join LinearMap.id p,fun x y h => by rw [join_dist]; exact hp x y h⟩

def identity (K : Type) [Field K] (k : ℕ) := (LinearMap.id : V K k →ₗ[K] V K k)

theorem linearLength_attained (K : Type) [Field K] [DecidableEq K] (k d : ℕ) :
    ∃ f : V K k →ₗ[K] V K (linearLength K k d), ∀ x y, x ≠ y →
      d ≤ hammingDist (f x) (f y) :=
  Nat.sInf_mem (s := {n : ℕ | ∃ f : V K k →ₗ[K] V K n, ∀ x y, x ≠ y →
      d ≤ hammingDist (f x) (f y)}) ⟨_, copies K k d, fun _ _ hxy => copies_dist hxy _⟩

theorem length_systematic_linear :
    k + red (identity K k) t .linear = linearLength K k (2*t+1) := by
  apply le_antisymm
  · obtain ⟨f,hf⟩ := linearLength_attained K k (2*t+1)
    have hi : Function.Injective f := by
      intro x y h
      by_contra hn
      have hh := hf x y hn
      rw [h,hammingDist_self] at hh
      omega
    have hd : finrank K (LinearMap.range f) = k := by
      rw [LinearMap.finrank_range_of_inj hi]; simp [V]
    have hk := (LinearMap.range f).finrank_le
    rw [hd,finrank_pi,Fintype.card_fin] at hk
    have hh := systematic_subspace (d := 2*t+1) (LinearMap.range f) (by
      rintro _ ⟨x,rfl⟩ hn
      simpa using hf x 0 (fun h => hn (by rw [h,map_zero])))
    rw [hd,Fintype.card_fin] at hh
    have hle := red_le (F := LinearMap.id) (t := t) (m := .linear) hh
    unfold identity
    omega
  · obtain ⟨p,hp⟩ := attained (identity K k) t .linear
    apply Nat.sInf_le (s := {n : ℕ | ∃ f : V K k →ₗ[K] V K n, ∀ x y, x ≠ y →
      2*t+1 ≤ hammingDist (f x) (f y)})
    exact ⟨join LinearMap.id p,fun x y h => by rw [join_dist]; exact hp x y h⟩

theorem length_systematic :
    classicalLength K k (2*t+1) ≤ k + red (identity K k) t .unrestricted ∧
    k + red (identity K k) t .unrestricted ≤ linearLength K k (2*t+1) := by
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp⟩ := attained (identity K k) t .unrestricted
    apply Nat.sInf_le (s := {n : ℕ | ∃ f : V K k → V K n, ∀ x y, x ≠ y →
      2*t+1 ≤ hammingDist (f x) (f y)})
    refine ⟨fun x => Fin.addCases (motive := fun _ => K) x (p x),fun x y h => ?_⟩
    rw [dist_sum,Fin.sum_univ_add]
    simpa [dist_sum] using hp x y h
  rw [←length_systematic_linear]
  exact Nat.add_le_add_left ((basic_order _ _).1.trans (min_le_left _ _)) _

theorem linear_class_bound (F : V K k →ₗ[K] V K l) :
    k + red F t .linear ≤ linearLength K k (2*t+1) := by
  rw [←length_systematic_linear]
  exact Nat.add_le_add_left (red_le (shorten_systematic (attained (identity K k) t .linear)
    F le_rfl)) _

theorem kernel_collapse (F : V K k →ₗ[K] V K l)
    (h : red (identity K k) t .unrestricted = linearLength K k (2*t+1) - k)
    (hs : red F t .unrestricted < red F t .linear) :
    red F t .unrestricted < red (identity K k) t .unrestricted := by
  have := linear_class_bound (t := t) F
  omega

theorem kernel_collapse_of_optimal (F : V K k →ₗ[K] V K l)
    (h : classicalLength K k (2*t+1) = linearLength K k (2*t+1))
    (hs : red F t .unrestricted < red F t .linear) :
    red F t .unrestricted < red (identity K k) t .unrestricted := by
  have := length_systematic (K := K) (k := k) (t := t)
  exact kernel_collapse F (by omega) hs

end InfoTheory.PaperProofs.LinearFccStructuralGaps
