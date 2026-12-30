module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Packing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Connectivity, hyperplane obstructions and the one-error regimes. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] {k n l r t : ℕ}
variable {F : V K k →ₗ[K] V K l} {p : V K l → V K r}

theorem ball_zero (F : V K k →ₗ[K] V K l) (t : ℕ) :
    0 ∈ syndromeBall F t := ⟨0,map_zero F, by simp⟩

theorem ball_mono {i j : ℕ} (h : i ≤ j) :
    syndromeBall F i ⊆ syndromeBall F j :=
  fun _ ⟨x,hx,hw⟩ => ⟨x,hx,hw.trans h⟩

theorem ball_smul {v : V K l} (h : v ∈ syndromeBall F t) (c : K) :
    c • v ∈ syndromeBall F t := by
  obtain ⟨x,hx,hw⟩ := h
  refine ⟨c • x, by rw [map_smul,hx], le_trans ?_ hw⟩
  have hd := hammingDist_smul_le_hammingDist (x := x) (y := 0) (k := c)
  simpa using hd

theorem ball_sub {v w : V K l} {i j : ℕ} (h : v ∈ syndromeBall F i)
    (h' : w ∈ syndromeBall F j) : v - w ∈ syndromeBall F (i + j) := by
  obtain ⟨x,hx,hw⟩ := h
  obtain ⟨y,hy,hy'⟩ := h'
  exact ⟨x-y,by rw [map_sub,hx,hy], (wt_of_sub x y).trans (Nat.add_le_add hw hy')⟩

theorem coset_distance (hf : Function.Surjective F) (hp : Valid F t (p ∘ F))
    {i : ℕ} {v w : V K l} (h : v - w ∈ syndromeBall F i) (hne : v ≠ w) :
    2*t+1 ≤ i + hammingDist (p v) (p w) := by
  obtain ⟨x,hx,hw⟩ := h
  obtain ⟨y,rfl⟩ := hf w
  have he : F (x+y) = v := by rw [map_add,hx,sub_add_cancel]
  have hd := hp (x+y) y (by rwa [he])
  simp only [Function.comp_apply,he,← wt_sub,add_sub_cancel_right] at hd
  rw [←wt_sub]
  omega

theorem full_injective (hf : Function.Surjective F) (hp : Valid F t (p ∘ F))
    (hfull : syndromeBall F (2*t) = Set.univ) : Function.Injective p := by
  intro v w h
  by_contra hne
  have hd := coset_distance hf hp (i := 2*t) (by rw [hfull]; exact Set.mem_univ _) hne
  rw [h,hammingDist_self] at hd
  omega

theorem hyperplane_full (hf : Function.Surjective F) (ht : 1 ≤ t)
    (H : Submodule K (V K l)) (hh : H ≠ ⊤)
    (ho : ∀ v, v ∉ H → v ∈ syndromeBall F (2*t-1)) :
    syndromeBall F (2*t) = Set.univ := by
  have ha : ∃ i, F (axis i) ∉ H := by
    by_contra! he
    apply hh
    apply top_unique
    intro v _
    obtain ⟨x,rfl⟩ := hf v
    rw [pi_eq_sum_univ x]
    rw [map_sum]
    exact H.sum_mem fun i _ => by rw [map_smul]; exact H.smul_mem _ (he i)
  obtain ⟨i,hi⟩ := ha
  have hi' : F (axis i) ∈ syndromeBall F 1 :=
    ⟨axis i,rfl,by simpa using (axis_weight i (1 : K) one_ne_zero).le⟩
  apply Set.eq_univ_of_forall
  intro v
  by_cases hv : v ∈ H
  · have hout : v + F (axis i) ∉ H := by
      intro h
      exact hi (by simpa using H.sub_mem h hv)
    have hs := ball_sub (ho _ hout) hi'
    rw [add_sub_cancel_right, Nat.sub_add_cancel (by omega)] at hs
    exact hs
  exact ball_mono (by omega) (ho v hv)

theorem connected (S : Set (V K r)) (x : V K r) (hx : x ∈ S)
    (hs : ∀ y ∈ S, ∀ z, hammingDist z y ≤ 1 → z ∈ S) : S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  let d := y-x
  have hm (s : Finset (Fin r)) : (∑ i ∈ s, d i • (axis i : V K r)) + x ∈ S := by
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | @insert a s h ih =>
      rw [sum_insert h,add_assoc]
      apply hs _ ih
      rw [←wt_sub,add_sub_cancel_right]
      by_cases ha : d a = 0
      · simp [ha]
      exact (axis_weight a _ ha).le
  have h := hm univ
  have he : ∑ i, d i • (axis i : V K r) = d := (pi_eq_sum_univ d).symm
  rwa [he,show d = y-x from rfl,sub_add_cancel] at h

variable [Fintype K]

omit [DecidableEq K] in
theorem length_injective (h : Function.Injective p) : l ≤ r := by
  have hcard := Fintype.card_le_of_injective p h
  simp only [V,Fintype.card_fun,Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hcard

theorem hyperplane_bound (hf : Function.Surjective F) (ht : 1 ≤ t)
    (H : Submodule K (V K l)) (hh : H ≠ ⊤)
    (ho : ∀ v, v ∉ H → v ∈ syndromeBall F (2*t-1)) :
    syndromeBall F (2*t) = Set.univ ∧ l+1 ≤ red F t .coset := by
  have hf' := hyperplane_full hf ht H hh ho
  refine ⟨hf',?_⟩
  suffices hs : ∀ {m : ℕ} (g : V K l → V K m), Valid F t (g ∘ F) → l+1 ≤ m by
    obtain ⟨g,hg⟩ := attained F t .coset
    exact hs g hg
  intro m g hg
  have hinj := full_injective hf hg hf'
  have hle := length_injective hinj
  by_contra! hn
  obtain rfl : l = m := by omega
  have surj := Finite.surjective_of_injective hinj
  have hS : g '' (H : Set (V K l)) = Set.univ := by
    refine connected _ (g 0) ⟨0,H.zero_mem,rfl⟩ ?_
    rintro _ ⟨y,hy,rfl⟩ z hz
    obtain ⟨u,rfl⟩ := surj z
    suffices u ∈ H from ⟨u,this,rfl⟩
    by_contra hu
    have hsub : u-y ∉ H := fun h => hu (by simpa using H.add_mem h hy)
    have hd := coset_distance hf hg (ho _ hsub) (by rintro rfl; contradiction)
    omega
  apply hh
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := (show g x ∈ g '' (H : Set (V K l)) from hS.symm ▸ Set.mem_univ _)
  exact hinj he ▸ hy


/-- The missing projective points are represented by all vectors outside B₁. -/
def MissingSpans (F : V K k →ₗ[K] V K l) :=
  Submodule.span K (syndromeBall F 1)ᶜ = ⊤

/-- A hyperplane is the kernel of a nonzero functional. -/
def NoHyperplane (F : V K k →ₗ[K] V K l) :=
  ¬ ∃ u : V K l →ₗ[K] K, u ≠ 0 ∧ ∀ x, u x ≠ 0 → x ∈ syndromeBall F 1

omit [Fintype K] in
theorem span_iff_no_hyperplane : MissingSpans F ↔ NoHyperplane F := by
  constructor
  · rintro h ⟨u,hu,hb⟩
    have hs : Submodule.span K (syndromeBall F 1)ᶜ ≤ LinearMap.ker u :=
      Submodule.span_le.mpr fun x hx => by
        change u x = 0
        exact not_not.mp fun hn => hx (hb x hn)
    rw [show Submodule.span K (syndromeBall F 1)ᶜ = ⊤ from h] at hs
    exact hu (LinearMap.ker_eq_top.mp (top_unique hs))
  intro h
  let U := Submodule.span K (syndromeBall F 1)ᶜ
  change U = ⊤
  by_contra hn
  obtain ⟨x,hx⟩ : ∃ x, x ∉ U := by
    by_contra! hU
    exact hn (top_unique fun x _ => hU x)
  have hq : U.mkQ x ≠ 0 := by simpa using hx
  obtain ⟨u,hu⟩ := Projective.exists_dual_ne_zero K hq
  apply h
  refine ⟨u.comp U.mkQ, fun he => hu (DFunLike.congr_fun he x), ?_⟩
  intro v hv
  by_contra hn'
  have hm : v ∈ U := Submodule.subset_span hn'
  apply hv
  rw [LinearMap.comp_apply,show U.mkQ v = 0 from Submodule.Quotient.mk_eq_zero U |>.mpr hm,map_zero]

theorem avoiding_basis (h : MissingSpans F) :
    ∃ b : V K l ≃ₗ[K] V K l,
      ∀ y ∈ syndromeBall F 1, y ≠ 0 → 2 ≤ hammingNorm (b y) := by
  classical
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent K (syndromeBall F 1)ᶜ
  let b : Basis s K (V K l) := Basis.mk hi (by
    rw [Subtype.range_val,he]; exact ge_of_eq h)
  have hc : Fintype.card s = l := by rw [← finrank_eq_card_basis b]; simp [V]
  let e := Fintype.equivFinOfCardEq hc
  let a := b.reindex e
  have ha (i : Fin l) : a i ∉ syndromeBall F 1 := by
    have hs' := hs (e.symm i).property
    simpa [a,b] using hs'
  refine ⟨a.equivFun,?_⟩
  intro y hy hy0
  have hpos := hammingNorm_pos_iff.mpr (show a.equivFun y ≠ 0 by simpa using hy0)
  by_contra! hn
  obtain ⟨i,c,hc',hcy⟩ := one_axis (x := a.equivFun y) (by omega)
  have he' : a.equivFun (a i) = axis i := funext (a.equivFun_self i)
  have hv : y = c • a i := a.equivFun.injective (by rw [map_smul,he',hcy])
  rw [hv] at hy
  exact ha i (by simpa [inv_smul_smul₀ hc'] using ball_smul hy c⁻¹)

omit [Fintype K] in
theorem linear_valid_iff {u : V K k →ₗ[K] V K r} :
    Valid F t u ↔ ∀ x, F x ≠ 0 → 2*t+1 ≤ hammingNorm x + hammingNorm (u x) := by
  constructor
  · intro h x hx
    simpa using h x 0 (by simpa using hx)
  intro h x y hxy
  have hd := h (x-y) (by rwa [map_sub,sub_ne_zero])
  rwa [map_sub,wt_sub,wt_sub] at hd

omit [Fintype K] in
theorem valid_one {u : V K k →ₗ[K] V K r}
    (h1 : ∀ x, F x ≠ 0 → hammingNorm x = 1 → 2 ≤ hammingNorm (u x))
    (h2 : ∀ x, F x ≠ 0 → hammingNorm x ≤ 2 → u x ≠ 0) :
    Valid F 1 u := by
  apply linear_valid_iff.mpr
  intro x hx
  have hw : 0 < hammingNorm x := hammingNorm_pos_iff.mpr fun h => hx (by rw [h,map_zero])
  by_cases h : hammingNorm x = 1
  · have := h1 _ hx h; omega
  by_cases h' : hammingNorm x ≤ 2
  · have := hammingNorm_pos_iff.mpr (h2 _ hx h'); omega
  omega

theorem span_feasible (h : MissingSpans F) : Feasible F 1 l .cosetLinear := by
  obtain ⟨b,hb⟩ := avoiding_basis h
  refine ⟨b.toLinearMap, valid_one ?_ ?_⟩
  · exact fun x hx hw => hb (F x) ⟨x,rfl,hw.le⟩ hx
  exact fun x hx _ => show b (F x) ≠ 0 by simpa using hx

omit [Fintype K] in
theorem parity_upper (F : V K k →ₗ[K] V K l) :
    red F 1 .cosetLinear ≤ l+1 := by
  let s : V K l →ₗ[K] V K 1 := LinearMap.pi fun _ => ∑ i, LinearMap.proj i
  let b := join LinearMap.id s
  have hwt (y : V K l) (hy : y ≠ 0) : 2 ≤ hammingNorm (b y) := by
    rw [← hammingDist_zero_right, ← map_zero b, join_dist,
      map_zero,map_zero,hammingDist_zero_right,hammingDist_zero_right,LinearMap.id_apply]
    have hpos := hammingNorm_pos_iff.mpr hy
    by_cases h : hammingNorm y = 1
    · obtain ⟨i,c,hc,he⟩ := one_axis h
      have hn : s y ≠ 0 := by
        intro he'
        have hh := congrFun he' 0
        simp [s, LinearMap.sum_apply, he, axis] at hh
        exact hc hh
      have := hammingNorm_pos_iff.mpr hn
      omega
    omega
  refine red_le ⟨b, linear_valid_iff.mpr ?_⟩
  intro x hx
  have hw := hammingNorm_pos_iff.mpr (show x ≠ 0 from fun h => hx (by rw [h,map_zero]))
  have := hwt _ hx
  rw [LinearMap.comp_apply]
  omega

omit [Fintype K] in
theorem regime_I (h : red F 1 .unrestricted = l+1) : (gaps F 1).1 = 0 := by
  have hu := parity_upper F
  have := (max_le_iff.mp (basic_order F 1).2.2).2
  simp only [gaps]
  omega

theorem regime_II (hf : Function.Surjective F) (h : red F 1 .unrestricted = l) :
    ((gaps F 1).1 = 0 ↔ red F 1 .cosetLinear = l) ∧
    (red F 1 .cosetLinear = l ↔ MissingSpans F) ∧
    (MissingSpans F ↔ NoHyperplane F) ∧
    (¬MissingSpans F → (gaps F 1).1 = 1) := by
  have hu := parity_upper F
  have h₁ := (max_le_iff.mp (basic_order F 1).2.2).2
  have h₂ := (le_min_iff.mp (basic_order F 1).1).2
  have hh := span_iff_no_hyperplane (F := F)
  by_cases hm : MissingSpans F
  · have hb := red_le (span_feasible hm)
    exact ⟨by simp only [gaps]; omega, iff_of_true (by omega) hm,hh, fun hn => (hn hm).elim⟩
  have hb := (hyperplane_bound hf (t := 1) le_rfl
    (Submodule.span K (syndromeBall F 1)ᶜ) hm (fun x hx =>
      not_not.mp fun hn => hx (Submodule.subset_span hn))).2
  exact ⟨by simp only [gaps]; omega, iff_of_false (by omega) hm,hh,fun _ => by
    simp only [gaps]; omega⟩

/- Refine a possibly rank-deficient map to a quotient of prescribed rank. -/
omit [DecidableEq K] [Fintype K] in
theorem refine_kernel (u : V K l →ₗ[K] V K r) (hr : r ≤ l) :
    ∃ g : V K l →ₗ[K] V K r, Function.Surjective g ∧
      LinearMap.ker g ≤ LinearMap.ker u := by
  have hdim := u.finrank_range_add_finrank_ker
  have hle := (LinearMap.range u).finrank_le
  rw [show finrank K (V K l) = l by simp [V]] at hdim
  rw [show finrank K (V K r) = r by simp [V]] at hle
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank
    (show l-r ≤ finrank K (LinearMap.ker u) by omega)
  let W := Submodule.span K (Set.range v)
  let U := W.map (LinearMap.ker u).subtype
  have hU : finrank K U = l-r := by
    unfold U W
    rw [Submodule.finrank_map_subtype_eq,finrank_span_eq_card hv,Fintype.card_fin]
  have hd : finrank K (V K l ⧸ U) = finrank K (V K r) := by
    have hd' := U.finrank_quotient_add_finrank
    rw [hU] at hd'
    simp only [V,finrank_pi,Fintype.card_fin] at hd' ⊢
    omega
  let b := LinearEquiv.ofFinrankEq _ _ hd
  refine ⟨b.toLinearMap.comp U.mkQ,b.surjective.comp U.mkQ_surjective,?_⟩
  intro x hx
  have hu : x ∈ U := by
    rw [LinearMap.mem_ker,LinearMap.comp_apply] at hx
    exact (Submodule.Quotient.mk_eq_zero U).mp (b.injective (hx.trans (map_zero b).symm))
  obtain ⟨y,_,rfl⟩ := hu
  exact y.property

omit [DecidableEq K] [Fintype K] in
theorem factor_kernel (hf : Function.Surjective F) {u : V K k →ₗ[K] V K r}
    (h : LinearMap.ker F ≤ LinearMap.ker u) :
    ∃ b : V K l →ₗ[K] V K r, b.comp F = u := by
  obtain ⟨s,hs⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨u.comp s,?_⟩
  apply LinearMap.ext
  intro x
  have he : F (s (F x)) = F x := DFunLike.congr_fun hs _
  have hx : u (s (F x) - x) = 0 := h (show s (F x) - x ∈ LinearMap.ker F by
    rw [LinearMap.mem_ker,map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at hx
  exact hx

/-- The quotient A represents the enlarged kernel. Its B₁ consists of
the projected columns and their scalar multiples, including zero. -/
def RelativeCriterion (F : V K k →ₗ[K] V K l) (r : ℕ) : Prop :=
  ∃ A : V K k →ₗ[K] V K r, Function.Surjective A ∧ LinearMap.ker F ≤ LinearMap.ker A ∧
    finrank K (LinearMap.ker A) = k-r ∧
    (∀ x ∈ LinearMap.ker A, x ∉ LinearMap.ker F → 3 ≤ hammingNorm x) ∧
    MissingSpans A

theorem regime_III (hf : Function.Surjective F) (hr : r ≤ l)
    (hr' : red F 1 .unrestricted = r) :
    red F 1 .cosetLinear = r ↔ RelativeCriterion F r := by
  constructor
  · intro he
    have hu := attained F 1 .cosetLinear
    rw [he] at hu
    obtain ⟨u,hu⟩ := hu
    obtain ⟨g,hg,hgu⟩ := refine_kernel u hr
    obtain ⟨b,hb⟩ := factor_kernel hg hgu
    let A := g.comp F
    have ha : Function.Surjective A := hg.comp hf
    have hfa : LinearMap.ker F ≤ LinearMap.ker A := by
      intro x hx
      change g (F x) = 0
      rw [show F x = 0 from hx,map_zero]
    have hd := rank_ker A ha
    rw [show finrank K (V K k) = k by simp [V]] at hd
    refine ⟨A,ha,hfa,by omega,?_,?_⟩
    · intro x hx he'
      have h := linear_valid_iff.mp hu x he'
      have hz : u (F x) = 0 := hgu (show F x ∈ LinearMap.ker g from hx)
      simpa [hz] using h
    by_contra hn
    have h := (hyperplane_bound ha (t := 1) le_rfl
      (Submodule.span K (syndromeBall A 1)ᶜ) hn (fun x hx =>
        not_not.mp fun h => hx (Submodule.subset_span h))).2
    have hvalid : Valid A 1 (b ∘ A) := by
      have hfunc : b ∘ A = ⇑(u.comp F) := funext fun x => DFunLike.congr_fun hb (F x)
      rw [hfunc]
      exact fun x y hxy => hu x y (fun e => hxy (congrArg g e))
    exact (Nat.not_succ_le_self r) (h.trans (red_le ⟨b,hvalid⟩))
  rintro ⟨A,_,hfa,_,hd,hm⟩
  obtain ⟨b,hb⟩ := factor_kernel hf hfa
  obtain ⟨a,ha⟩ := avoiding_basis hm
  have hle := (le_min_iff.mp (basic_order F 1).1).2
  have hle' := (max_le_iff.mp (basic_order F 1).2.2).2
  refine le_antisymm (red_le ⟨a.toLinearMap.comp b,?_⟩) (by omega)
  rw [LinearMap.comp_assoc,hb]
  have hn (x) (hx : F x ≠ 0) (hw : hammingNorm x ≤ 2) : A x ≠ 0 := by
    intro he
    have := hd x he hx
    omega
  refine valid_one (fun x hx hw => ha _ ⟨x,rfl,hw.le⟩ (hn x hx (by omega))) ?_
  intro x hx hw
  exact show a (A x) ≠ 0 by simpa using hn x hx hw

end InfoTheory.PaperProofs.LinearFccStructuralGaps
end
