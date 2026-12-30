module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.LogBounds

/-! The affine quadratic norm cap and its Cartesian powers. Project each
suspected dependence to every copy of the quadratic extension. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra K L] [DecidableEq K] {s : ℕ}

theorem quadratic_distance (hd : finrank K L = 2) {c : L → K} (hn : c ≠ 0)
    (h₀ : checks K (fun _ : L => (1:K)) c = 0)
    (h₁ : checks K (fun x : L => x) c = 0)
    (h₂ : checks K (Algebra.norm K : L → K) c = 0) : 4 ≤ hammingNorm c := by
  apply norm_distance (Q := K) (m := 2) _ hn
  intro S
  obtain ⟨a,ha⟩ : ∃ a : Fin 2, S = ∅ ∨ S = univ ∨
      S = ({0} : Finset (Fin 2)).image (a + ·) := by revert S;decide
  rcases ha with rfl|rfl|rfl
  · exact const_moment K h₀
  · exact norm_moment hd h₂
  apply rotate hd _ a
  simpa [rotated,vanishes,conjugate_exp,checks_iff] using h₁

def capH (K : Type) [Field K] [Algebra K L] (x : V L s) : K × V L s × V K s :=
  (1,x,fun i => Algebra.norm K (x i))

omit [Fintype K] [DecidableEq K] [Algebra K L] [Field L] in
theorem check_push {ι : Type} [Fintype ι] [DecidableEq L] {A : Type} [AddCommGroup A]
    [Module K A] (c : ι → K) (g : ι → L) (p : L → A) :
    checks K p (fun y => ∑ x ∈ univ.filter (fun x => g x = y), c x) =
      checks K (p ∘ g) c := by
  simp only [checks,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,sum_smul]
  rw [← sum_fiberwise_of_maps_to (g := g) (s := univ) (t := univ)
    (fun _ _ => mem_univ _) (fun x => c x • p (g x))]
  exact sum_congr rfl (fun y _ => sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2])

theorem cap_distance (hd : finrank K L = 2) {c : V L s → K}
    (hc : checks K (capH K) c = 0) (hn : c ≠ 0) : 4 ≤ hammingNorm c := by
  classical
  by_contra! hw
  let T := univ.filter fun x => c x ≠ 0
  have ht : T.card < 4 := hw
  change checks K (fun x : V L s => ((1:K),x,fun i => Algebra.norm K (x i))) c = 0 at hc
  simp only [checks_pair,Prod.mk.injEq,Prod.zero_eq_mk] at hc
  obtain ⟨h₀,h₁,h₂⟩ := hc
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hxt : x ∈ T := mem_filter.mpr ⟨mem_univ _,hx⟩
  have htwo : ∃ y ∈ T, y ≠ x := by
    by_contra! h
    have he : ∑ i, c i = 0 := by simpa [checks] using h₀
    rw [sum_eq_single x] at he
    · exact hx he
    · intro i _ hi
      exact by_contra fun h' => hi (h _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
    simp
  obtain ⟨y,hy,hyx⟩ := htwo
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hyx
  let g : V L s → L := fun x => x i
  let C (z : L) := ∑ x ∈ univ.filter (fun x => g x = z), c x
  let U := T.image g
  have hu : 2 ≤ U.card :=
    one_lt_card.mpr ⟨_,mem_image_of_mem g hy,_,mem_image_of_mem g hxt,hi⟩
  have hsum (z : L) : C z = ∑ x ∈ T.filter (fun x => g x = z), c x := by
    symm
    apply sum_subset (by intro x hx;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
    intro x hx h
    exact by_contra fun hh => h (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,(mem_filter.mp hx).2⟩)
  have hC : C ≠ 0 := by
    intro he
    have hge (z) (hz : z ∈ U) : 2 ≤ (T.filter fun x => g x = z).card := by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have hp := card_pos.mpr (show (T.filter fun x => g x = g w).Nonempty from
        ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩)
      by_contra! hh
      obtain ⟨v,hv⟩ := card_eq_one.mp (show (T.filter fun x => g x = g w).card = 1 by omega)
      have hz := hsum (g w)
      rw [he,hv,sum_singleton] at hz
      have hv' : v ∈ T := (mem_filter.mp (show v ∈ T.filter (fun x => g x = g w) by
        rw [hv];simp)).1
      exact (mem_filter.mp hv').2 hz.symm
    have hh := sum_le_sum hge
    rw [sum_const,smul_eq_mul,← card_eq_sum_card_image] at hh
    omega
  have hwt : hammingNorm C ≤ U.card := by
    apply card_le_card
    intro z hz
    by_contra he
    apply (mem_filter.mp hz).2
    rw [hsum]
    exact sum_eq_zero (fun x hx => (he (mem_image.mpr ⟨x,mem_filter.mp hx⟩)).elim)
  have hh := quadratic_distance hd hC (by unfold C;rw [check_push c g];exact h₀)
    (by unfold C;rw [check_push c g];simpa [g,checks,sum_apply] using congrFun h₁ i)
    (by unfold C;rw [check_push c g];simpa [g,checks,sum_apply] using congrFun h₂ i)
  exact (not_lt.mpr (hh.trans (hwt.trans card_image_le))) ht

theorem cap_code (hd : finrank K L = 2) (s : ℕ) :
    CodeParams K (capH K : V L s → _) (Fintype.card K^(2*s)) (3*s+1) 4 := by
  apply check_bound
  · simp [V,Module.card_eq_pow_finrank (K := K) (V := L),hd,pow_mul]
  · simp [V,finrank_prod,finrank_pi_fintype,hd]
    omega
  exact fun _ hc hn => cap_distance hd hc hn

theorem cap_family (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Family K 4 2 3 := by
  intro s _ k hk
  apply with_extension K (by decide : 0 < 2)
  intro L _ _ _ hd
  exact code_length (cap_code hd s) hk

theorem nonbinary_systematic (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    SysUpper K 2 1 2 ∧ (Fintype.card K = 3 → SysLower K 2 1 1) ∧ SysLower K 2 4 3 := by
  refine ⟨family_systematic_upper (t := 2) (u := 2) (a := 3) (by decide)
    (by decide) (cap_family K),fun hq => ?_,cubic_systematic K⟩
  have hh := general_systematic K (show 0 < 2 by decide)
  rw [hq] at hh
  exact hh

omit [DecidableEq K] in
theorem quadratic_norm (hd : finrank K L = 2) (z : L) :
    algebraMap K L (Algebra.norm K z) = z^(Fintype.card K+1) := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow,hd,Nat.card_eq_fintype_card]
  simp [prod_range_succ,pow_succ,mul_comm]

omit [DecidableEq K] in
theorem nonadditive (hd : finrank K L = 2) :
    ∃ z : L, Algebra.norm K (z+1) - Algebra.norm K z - 1 ≠ 0 := by
  by_contra! hh
  have h (z : L) : z^Fintype.card K + z = 0 := by
    have h' := congrArg (algebraMap K L) (hh z)
    have he : (z+1)^Fintype.card K = z^Fintype.card K+1 := by
      simpa [FiniteField.coe_frobeniusAlgHom] using map_add (FiniteField.frobeniusAlgHom K L) z 1
    rw [map_sub,map_sub,map_one,map_zero,quadratic_norm hd,quadratic_norm hd,pow_succ,
      he,pow_succ] at h'
    linear_combination h'
  have hsur : Function.Surjective (Algebra.linearMap K L) := by
    intro z
    apply frob_fixed (K := K)
    have h1 := h 1
    rw [one_pow] at h1
    linear_combination h z - z*h1
  have h' := LinearMap.finrank_le_finrank_of_surjective hsur
  rw [hd,finrank_self] at h'
  omega

omit [DecidableEq K] in
theorem quadratic_cap (hd : finrank K L = 2) (x y : L) (hne : x ≠ y) (a : K)
    (he : Algebra.norm K (x+a • (y-x)) =
      Algebra.norm K x + a * (Algebra.norm K y - Algebra.norm K x)) :
    a = 0 ∨ a = 1 := by
  let σ := FiniteField.frobeniusAlgHom K L
  let f := algebraMap K L
  have h (z : L) : f (Algebra.norm K z) = σ z * z := by
    rw [show f = algebraMap K L from rfl,quadratic_norm hd,pow_succ];rfl
  have h₁ := congrArg f he
  rw [map_add f,map_mul f,map_sub f,h,h,h,Algebra.smul_def,map_add,map_mul,
    AlgHom.commutes,map_sub] at h₁
  have h₂ : f a*(f a-1)*(σ (y-x)*(y-x)) = 0 := by
    rw [map_sub]
    linear_combination h₁
  have hh : σ (y-x)*(y-x) ≠ 0 :=
    mul_ne_zero ((map_ne_zero σ).mpr (sub_ne_zero.mpr hne.symm)) (sub_ne_zero.mpr hne.symm)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hh) with h|h
  · exact Or.inl ((map_eq_zero f).mp h)
  exact Or.inr (f.injective ((sub_eq_zero.mp h).trans (map_one f).symm))

omit [DecidableEq K] in
theorem cap_rank (hd : finrank K L = 2) (s : ℕ) :
    LinearMap.range (checks K (capH K : V L s → _)) = ⊤ := by
  classical
  let H := (capH K : V L s → _)
  let S := LinearMap.range (checks K H)
  have hh (x : V L s) : H x ∈ S := by
    refine ⟨Pi.single x 1,?_⟩
    simp [checks,Pi.single_apply,ite_smul]
  have hZ : ((1 : K),(0 : V L s),(0 : V K s)) ∈ S := by
    change ((1 : K),(0 : V L s),fun _ : Fin s => (0 : K)) ∈ S
    simpa [H,capH] using hh 0
  have hT (x : V L s) : ((0 : K),x,fun i => Algebra.norm K (x i)) ∈ S := by
    simpa [H,capH,Prod.mk_sub_mk] using S.sub_mem (hh x) hZ
  have h₁ (i : Fin s) (z : L) : ((0:K),(Pi.single i z : V L s),
      (Algebra.norm K z) • (axis i : V K s)) ∈ S := by
    have he : (fun j => Algebra.norm K ((Pi.single i z : V L s) j)) =
        (Algebra.norm K z) • (axis i : V K s) := by
      ext j
      by_cases h : i = j <;> simp [axis,h,eq_comm]
    rw [←he]
    exact hT _
  obtain ⟨z,hz⟩ := nonadditive hd
  have h₂ (i : Fin s) : ((0:K),(0:V L s),(axis i : V K s)) ∈ S := by
    let c := Algebra.norm K (z+1) - Algebra.norm K z - 1
    have hu := S.sub_mem (S.sub_mem (h₁ i (z+1)) (h₁ i z)) (h₁ i 1)
    have he : ((0:K),(0:V L s),c • (axis i : V K s)) ∈ S := by
      simpa [c,sub_smul,Prod.mk_sub_mk,Pi.single_add] using hu
    have hc : c ≠ 0 := hz
    simpa [inv_smul_smul₀ hc] using S.smul_mem c⁻¹ he
  have h₃ (v : V K s) : ((0:K),(0:V L s),v) ∈ S := by
    have h := S.sum_mem (t := univ) (fun i _ => S.smul_mem (v i) (h₂ i))
    have he : ∑ i, v i • (axis i : V K s) = v := by
      ext j; simp [axis,mul_ite]
    have hex27 : ∑ i, v i • ((0:K),(0:V L s),(axis i : V K s)) = (0,0,v) := by
      simp [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,he]
    rw [← hex27]
    exact h
  apply top_unique
  rintro ⟨a,x,v⟩ _
  have h₄ := S.sub_mem (hT x) (h₃ (fun i => Algebra.norm K (x i)))
  change (a,x,v) ∈ S
  simpa [Prod.mk_add_mk,Prod.mk_sub_mk] using S.add_mem (S.add_mem (S.smul_mem a hZ) h₄) (h₃ v)

omit [DecidableEq K] in
theorem cap_dimension (hd : finrank K L = 2) (s : ℕ) :
    finrank K (LinearMap.ker (checks K (capH K : V L s → _))) =
      Fintype.card K^(2*s) - (3*s+1) := by
  have h := (checks K (capH K : V L s → _)).finrank_range_add_finrank_ker
  have hD : finrank K (V L s → K) = Fintype.card K^(2*s) := by
    rw [finrank_pi];simp [V,Module.card_eq_pow_finrank (K := K) (V := L),hd,pow_mul]
  have hR : finrank K (K × V L s × V K s) = 3*s+1 := by
    simp [V,finrank_prod,finrank_pi_fintype,hd];omega
  rw [cap_rank hd,finrank_top,hR,hD] at h
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
