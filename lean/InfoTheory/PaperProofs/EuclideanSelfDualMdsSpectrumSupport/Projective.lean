module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Serre

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Polynomial Real
variable {K : Type*} [Field K] [DecidableEq K] {U : Finset K} {k : ℕ} {v : K → K} {w : K}

/-- The coordinate at infinity is the scaled top message coefficient. -/
def ExtendedDualGRS (U : Finset K) (k : ℕ) (v : K → K) (w : K) : Prop :=
  ∀ (u : K → K) (b : K), (∃ f : K[X], f.degree < k ∧
      (∀ a ∈ U, u a = v a * f.eval a) ∧ b = w * f.coeff (k-1)) ↔
    ∀ g : K[X], g.degree < k →
      (∑ a ∈ U, u a * (v a * g.eval a)) + b * (w * g.coeff (k-1)) = 0

theorem infinity_scale (hu : U.card+1 = 2*k) (h : ExtendedDualGRS U k v w)
    {x : K} (hx : x ∈ U) : v x ^ 2 * lagProd U x = -(w^2) := by
  let R := U.erase x
  have hr : R.card = 2*(k-1) := by unfold R; rw [card_erase_of_mem hx]; omega
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (show k-1 ≤ R.card by omega)
  have hb : (R \ A).card = k-1 := by rw [card_sdiff_of_subset hA]; omega
  have he (S : Finset K) (hs : S.card = k-1) :
      (Lagrange.nodal S id).degree < k ∧ (Lagrange.nodal S id).coeff (k-1) = 1 := by
    constructor
    · rw [Lagrange.degree_nodal]
      exact_mod_cast (show S.card < k by omega)
    · rw [← hs,← Lagrange.natDegree_nodal (v := @id K)]
      exact Lagrange.nodal_monic
  have hh := (h (fun a => v a * (Lagrange.nodal A id).eval a)
      (w * (Lagrange.nodal A id).coeff (k-1))).mp
      ⟨_,(he A hc).1,fun _ _ => rfl,rfl⟩ _ (he _ hb).1
  rw [(he A hc).2,(he _ hb).2,mul_one,← sq] at hh
  have hs : ∑ a ∈ U, v a ^ 2 * (∏ y ∈ R, (a-y)) + w^2 = 0 := by
    refine Eq.trans (congrArg (· + w^2) (sum_congr rfl (fun a _ => ?_))) hh
    nth_rw 1 [← sdiff_union_of_subset hA]
    rw [prod_union sdiff_disjoint,Lagrange.eval_nodal,Lagrange.eval_nodal]
    simp only [id_eq]
    ring
  rw [sum_eq_single_of_mem x hx (fun a ha hax => by
    rw [prod_eq_zero (show a ∈ R from mem_erase.mpr ⟨hax,ha⟩) (sub_self a),mul_zero])] at hs
  exact eq_neg_of_add_eq_zero_left hs

/-- Send a missing finite point to infinity and the old infinity to zero. -/
theorem finite_chart [Fintype K] (hu : U.card+1 = 2*k)
    (hsmall : U.card < Fintype.card K) (hv : ∀ a ∈ U, v a ≠ 0) (hw : w ≠ 0)
    (h : ExtendedDualGRS U k v w) :
    ∃ T : Finset K, T.card = 2*k ∧ ∃ u : K → K, (∀ a ∈ T, u a ≠ 0) ∧ SelfDualGRS T k u := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Uᶜ.card by rw [card_compl]; omega)
  replace hb := mem_compl.mp hb
  let f (x : K) := (x-b)⁻¹
  have hinj : Function.Injective f := fun x y he => sub_left_inj.mp (inv_injective he)
  have hn (x) (hx : x ∈ U) : x-b ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have hz : 0 ∉ U.image f := by
    rintro hm
    obtain ⟨x,hx,he⟩ := mem_image.mp hm
    exact inv_ne_zero (hn x hx) he
  let T := insert 0 (U.image f)
  have ht : T.card = 2*k := by
    unfold T
    rw [card_insert_of_notMem hz,card_image_of_injective _ hinj,hu]
  refine ⟨T,ht,(grs_criterion ht).mpr ?_⟩
  have he (a) (ha : a ∈ T) : quadraticChar K (lagProd T a) = quadraticChar K (lagProd T 0) := by
    rcases mem_insert.mp ha with rfl | hm
    · rfl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have hf : f x ≠ 0 := inv_ne_zero (hn x hx)
    have hz' : 0 ∉ (U.erase x).image f := fun hh => hz (image_mono f (erase_subset x U) hh)
    have he : T.erase (f x) = insert 0 ((U.erase x).image f) := by
      ext z
      simp only [T,mem_erase,mem_insert,mem_image]
      grind [Function.Injective]
    have hid : lagProd T (f x) = -lagProd T 0 * lagProd U x * (f x ^ (k-1)) ^ 2 := by
      unfold lagProd
      rw [he,prod_insert hz',sub_zero,prod_image hinj.injOn,
        show T.erase 0 = U.image f by exact erase_insert hz,
        prod_image hinj.injOn,← mul_prod_erase _ _ hx,
        prod_congr (s₂ := U.erase x) rfl (show ∀ y ∈ U.erase x,
          f x - f y = (x-y) * (f x * (0-f y)) from fun y hy => by
          have := hn x hx
          have := hn y (mem_erase.mp hy).2
          unfold f
          field_simp
          ring),
        prod_mul_distrib,prod_mul_distrib,prod_const,card_erase_of_mem hx,
        show U.card-1 = (k-1)*2 by omega,pow_mul]
      ring
    have hc := congrArg (quadraticChar K) (show v x ^ 2 * lagProd T (f x) =
        w ^ 2 * lagProd T 0 * (f x ^ (k-1)) ^ 2 by
      rw [hid]
      linear_combination -(lagProd T 0 * (f x ^ (k-1)) ^ 2) * infinity_scale hu h hx)
    rw [map_mul,map_mul,map_mul,quadraticChar_sq_one' (hv x hx),quadraticChar_sq_one' hw,
      quadraticChar_sq_one' (pow_ne_zero _ hf),one_mul,one_mul,mul_one] at hc
    exact hc
  exact fun a ha c hc => (he a ha).trans (he c hc).symm

theorem serre_extended [Fintype K] (hs : SplitSerre K) (hq : Odd (Fintype.card K))
    (hu : U.card+1 = 2*k) (hsmall : U.card < Fintype.card K)
    (hv : ∀ a ∈ U, v a ≠ 0) (hw : w ≠ 0) (h : ExtendedDualGRS U k v w) :
    let q := Fintype.card K
    (2*k) * (2 + ⌊2 * √q⌋₊) ≤ (q-1) * ⌊2 * √q⌋₊ := by
  obtain ⟨T,ht,hc⟩ := finite_chart hu hsmall hv hw h
  simpa only [ht] using serre_bound hs hq ht hc

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
