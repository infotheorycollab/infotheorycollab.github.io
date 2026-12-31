module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Grs

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] {a b : ℕ}

theorem linear_zero (x : Option F) : ∃ f : F[X], f.natDegree ≤ 1 ∧
    ∀ y, point 1 f y = 0 ↔ y = x := by
  cases x with
  | none => exact ⟨1,by simp,fun y => by cases y <;> simp [point,coeff_one]⟩
  | some x =>
    refine ⟨X-C x,by simp,?_⟩
    intro y
    cases y <;> simp [point,sub_eq_zero]

theorem point_zero_set (S : Finset (Option F)) : ∃ f : F[X], f.natDegree ≤ S.card ∧
    ∀ y, point S.card f y = 0 ↔ y ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun y => by cases y <;> simp [point]⟩
  | @insert x S hx ih =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,he'⟩ := linear_zero x
    rw [card_insert_of_notMem hx]
    exact ⟨f*g,natDegree_mul_le.trans (Nat.add_le_add hf hg),fun y => by
      rw [point_mul hf hg,mul_eq_zero,he,he',mem_insert,or_comm]⟩

variable [Fintype F] [Fintype I] {α : I → Option F} {v : I → F}

omit [Fintype I] in
theorem point_sum {f : F[X]} (hf : f.natDegree ≤ a) (hq : Fintype.card F = a+1) :
    ∑ x : Option F, point a f x = 0 := by
  have h := moment hq (Nat.zero_le a) (P := f) (by simpa using hf)
  simp only [pow_zero,mul_one,Nat.sub_zero] at h
  rw [Fintype.sum_option]
  exact (congrArg (f.coeff a + ·) h).trans (add_neg_cancel _)

theorem grs_dual (ha : Function.Injective α) (hv : ∀ i, v i ≠ 0)
    (hn : Fintype.card I = a+b+2) :
    ∃ w : I → F, (∀ i, w i ≠ 0) ∧ perp (grs α v a) = grs α w b := by
  classical
  let T := univ.image α
  have ht : T.card = Fintype.card I := (card_image_of_injective _ ha).trans card_univ
  let S := Tᶜ
  have hs : S.card + (a+b) + 1 = Fintype.card F := by
    have h := card_add_card_compl T
    rw [Fintype.card_option,ht] at h
    unfold S
    omega
  obtain ⟨D,hd,hz⟩ := point_zero_set S
  let w := fun i => point S.card D (α i)/v i
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    exact div_ne_zero (fun h => (mem_compl.mp ((hz _).mp h)) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)) (hv i)
  refine ⟨w,hw,Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · intro y hy
    obtain ⟨g,hg,eg⟩ := mem_grs.mp hy
    apply mem_dual.mpr
    intro x hx
    obtain ⟨f,hf,ef⟩ := mem_grs.mp hx
    have hfg := natDegree_mul_le.trans (Nat.add_le_add hf hg)
    let φ := point (S.card+(a+b)) (D*(f*g))
    have hφ : ∀ z, φ z = point S.card D z * (point a f z * point b g z) := by
      intro z;unfold φ;rw [point_mul hd hfg,point_mul hf hg]
    calc
      _ = ∑ i, φ (α i) := by
        apply sum_congr rfl
        intro i _
        rw [← ef,← eg,hφ]
        unfold w
        field_simp [hv i]
      _ = ∑ z ∈ T, φ z := (sum_image ha.injOn).symm
      _ = ∑ z, φ z := by
        apply sum_subset (subset_univ _)
        intro z _ h
        rw [hφ,(hz z).mpr (mem_compl.mpr h),zero_mul]
      _ = 0 := point_sum (natDegree_mul_le.trans (Nat.add_le_add hd hfg)) hs.symm
  · rw [dual_dim,grs_dim ha hv (by omega : a < Fintype.card I),
      grs_dim ha hw (by omega : b < Fintype.card I)]
    omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
