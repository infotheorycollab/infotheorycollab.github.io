module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Incidence
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module Matrix
noncomputable section
open scoped Classical

variable {F I : Type*} [Field F] [Fintype I] {C : Submodule F (I → F)}

def cross (e : ℕ) (x y : I → F) := fun i => x i * y i ^ e

def schur (e : ℕ) (C : Submodule F (I → F)) :=
  Submodule.span F {z | ∃ x ∈ C, ∃ y ∈ C, cross e x y = z}

def perp (C : Submodule F (I → F)) : Submodule F (I → F) where
  carrier := {x | ∀ y ∈ C, x ⬝ᵥ y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    rw [add_dotProduct,hx _ hz,hy _ hz,zero_add]
  smul_mem' := by
    intro a x hx z hz
    rw [smul_dotProduct,hx _ hz,smul_zero]

def powerImage (d : ℕ) (C : Submodule F (I → F)) : Set (I → F) :=
  (fun x : I → F => fun i => x i ^ d) '' (C : Set (I → F))

theorem perp_dimension (C : Submodule F (I → F)) :
    finrank F C + finrank F (perp C) ≤ Fintype.card I := by
  let L : (I → F) →ₗ[F] Dual F (I → F) := dotProductBilin F F
  let f := (L.comp (perp C).subtype).codRestrict C.dualAnnihilator
    (fun x => (Submodule.mem_dualAnnihilator _).mpr x.property)
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply dotProduct_eq_zero
    intro w
    rw [sub_dotProduct, sub_eq_zero]
    exact congrArg (fun z : C.dualAnnihilator => z.val w) h
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq C
  rw [finrank_pi] at h2
  exact (Nat.add_le_add_left h1 _).trans_eq h2

theorem perp_half (h : C ≤ perp C) : finrank F C ≤ Fintype.card I/2 := by
  have := perp_dimension C
  have := Submodule.finrank_mono h
  omega

theorem perp_eq (h : C ≤ perp C) (he : 2*finrank F C = Fintype.card I) : C = perp C := by
  have := perp_dimension C
  have := Submodule.finrank_mono h
  exact Submodule.eq_of_le_of_finrank_eq h (by omega)

theorem mem_perp_schur {e : ℕ} {w : I → F} :
    w ∈ perp (schur e C) ↔ ∀ x ∈ C, ∀ y ∈ C, form e w x y = 0 := by
  constructor
  · intro h x hx y hy
    simpa only [form,dotProduct,cross,mul_assoc] using
      h (cross e x y) (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
  intro h z hz
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hv
    simpa only [form,dotProduct,cross,mul_assoc] using h x hx y hy
  | zero => exact dotProduct_zero _
  | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,add_zero]
  | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]

def twisted (τ : F ≃+* F) (D : Submodule F (I → F)) : Submodule F (I → F) where
  carrier := {x | (fun i => τ (x i)) ∈ D}
  zero_mem' := by
    change (fun i : I => τ (0 : F)) ∈ D
    simp only [map_zero]
    exact D.zero_mem
  add_mem' := by
    intro x y hx hy
    change (fun i => τ (x i+y i)) ∈ D
    simp only [map_add]
    exact D.add_mem hx hy
  smul_mem' := by
    intro a x hx
    change (fun i => τ (a*x i)) ∈ D
    simp only [map_mul]
    exact D.smul_mem _ hx

omit [Fintype I] in
theorem polar_span {e : ℕ} {D : Submodule F (I → F)} {σ : F ≃+* F} (hs : ∀ z, σ z = z^e)
    (hn : (e = 1 ∧ (2 : F) ≠ 0) ∨ ∃ t, σ t ≠ t)
    (h : ∀ x ∈ C, cross e x x ∈ D) : schur e C ≤ D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have H (t : F) : σ t • cross e x y + t • cross e y x ∈ D := by
    have ht := D.sub_mem (D.sub_mem (h _ (C.add_mem hx (C.smul_mem t hy))) (h x hx))
      (D.smul_mem (t*σ t) (h y hy))
    convert ht using 1
    ext i
    simp only [cross,← hs,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
    ring
  have h1 := H 1
  rw [map_one,one_smul,one_smul] at h1
  rcases hn with ⟨rfl,h2⟩ | ⟨t,ht⟩
  · rw [show cross 1 y x = cross 1 x y by ext; simp [cross,mul_comm],← two_smul F] at h1
    exact (D.smul_mem_iff h2).mp h1
  have Ht := D.sub_mem (H t) (D.smul_mem t h1)
  rw [smul_add,add_sub_add_right_eq_sub,← sub_smul] at Ht
  exact (D.smul_mem_iff (sub_ne_zero.mpr ht)).mp Ht

variable [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem twist_half {τ : F ≃+* F} (h : C ≤ twisted τ (perp C)) :
    finrank F C ≤ Fintype.card I/2 := by
  let f : C → perp C := fun x => ⟨fun i => τ (x.val i), h x.property⟩
  have hi : Function.Injective f := fun x y he => Subtype.ext (funext fun i =>
    τ.injective (congrArg (fun z : perp C => z.val i) he))
  have ht := Fintype.card_le_of_injective f hi
  rw [Module.card_eq_pow_finrank (K := F) (V := C),
    Module.card_eq_pow_finrank (K := F) (V := perp C),
    Nat.pow_le_pow_iff_right Fintype.one_lt_card] at ht
  have := perp_dimension C
  omega

theorem schur_power {p l : ℕ} [CharP F p] [ExpChar F p] (hd : DivisibleBy C (delta p l))
    (he : 1+p^l < Fintype.card F-1) {x : I → F} (hx : x ∈ C) :
    (fun i => x i ^ (Fintype.card F - 2 - p^l)) ∈ perp (schur (p^l) C) :=
  mem_perp_schur.mpr fun _ hy _ hz => (oneWord_full hd he hx hy hz).2

omit [DecidableEq F] in
theorem exists_moved {e : ℕ} (he : 1 < e) (hq : e < Fintype.card F) :
    ∃ t : F, t^e ≠ t := by
  by_contra! h
  have hu : ∀ u : Fˣ, u^(e-1) = 1 := fun u => by
    apply mul_right_cancel (b := u)
    rw [← pow_succ,Nat.sub_add_cancel (by omega),one_mul]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val,h])
  have := Nat.le_of_dvd (by omega : 0 < e-1)
    ((FiniteField.forall_pow_eq_one_iff F _).mp hu)
  omega

theorem schur_four [CharP F 2] (hq : Fintype.card F = 4) (hd : DivisibleBy C 4) :
    C ≤ perp (schur 1 C) ∧ ((perp (schur 1 C) : Set (I → F)) ⊆ powerImage 2 (schur 1 C) →
      Odd (Fintype.card I) → hMax 1 C < finrank F C) := by
  constructor
  · intro x hx
    have h := schur_power (p := 2) (l := 0) hd (by omega) hx
    simpa [hq] using h
  intro hi hn
  apply lt_of_le_of_ne (hMax_le _ _)
  intro hh
  obtain ⟨v,hv⟩ := (hMax_eq_iff _ _).mp hh
  let w := fun i => (v i : F)^2
  have hw : w ∈ perp (schur 1 C) := mem_perp_schur.mpr hv
  obtain ⟨z,hz,hzw⟩ := hi hw
  have he : z = fun i => (w i)^2 := by
    ext i
    rw [← hzw,← pow_mul,show 2*2 = Fintype.card F by omega,FiniteField.pow_card]
  have ht : (Fintype.card I : F) = 0 := by
    have h := hw _ hz
    rw [he] at h
    unfold dotProduct at h
    refine Eq.trans ?_ h
    calc
      _ = ∑ _ : I, (1 : F) := by simp
      _ = _ := sum_congr rfl fun i _ => by
        rw [← pow_succ',show 2+1 = Fintype.card F-1 by omega,
          FiniteField.pow_card_sub_one_eq_one _ (pow_ne_zero _ (v i).ne_zero)]
  exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff F 2 _).mp ht))

theorem schur_five [CharP F 5] (hq : Fintype.card F = 5) (hd : DivisibleBy C 5) :
    schur 1 C ≤ perp (schur 1 C) ∧ finrank F (schur 1 C) ≤ Fintype.card I/2 ∧
    (2*finrank F (schur 1 C) = Fintype.card I → ¬5 ∣ Fintype.card I →
      hMax 1 C < finrank F C) := by
  have hs : schur 1 C ≤ perp (schur 1 C) := by
    apply polar_span (euclidean F).pow (Or.inl ⟨rfl,?_⟩)
    · intro x hx
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      have h := schur_power (p := 5) (l := 0) hd (by omega) hx
      unfold cross
      simpa [cross,hq,sq] using h
    · intro h
      have := (CharP.cast_eq_zero_iff F 5 2).mp (by simpa using h)
      omega
  refine ⟨hs,perp_half hs,?_⟩
  intro hdim hn
  apply lt_of_le_of_ne (hMax_le _ _)
  intro hh
  obtain ⟨v,hv⟩ := (hMax_eq_iff _ _).mp hh
  let w := fun i => (v i : F)^2
  have hw : w ∈ perp (schur 1 C) := mem_perp_schur.mpr hv
  have hw' : w ∈ schur 1 C := (perp_eq hs hdim).symm ▸ hw
  apply hn
  apply (CharP.cast_eq_zero_iff F 5 _).mp
  calc
    _ = ∑ _ : I, (1 : F) := by simp
    _ = w ⬝ᵥ w := sum_congr rfl fun i _ => by
      unfold w
      rw [← sq,← pow_mul,show 2*2 = Fintype.card F-1 by omega,
        FiniteField.pow_card_sub_one_eq_one _ (v i).ne_zero]
    _ = 0 := hw _ hw'

theorem schur_nine [CharP F 3] (hq : Fintype.card F = 9) (hd : DivisibleBy C 3) :
    schur 3 C ≤ perp (schur 3 C) ∧ finrank F (schur 3 C) ≤ Fintype.card I/2 := by
  suffices h : schur 3 C ≤ perp (schur 3 C) from ⟨h,perp_half h⟩
  apply polar_span (σ := frobeniusEquiv F 3) (fun _ => rfl)
    (Or.inr (exists_moved (by decide : 1 < 3) (by omega : 3 < Fintype.card F)))
  intro x hx
  have h := schur_power (p := 3) (l := 1) hd (by simp;omega) hx
  rw [hq] at h
  change (fun i => x i ^ 4) ∈ perp (schur 3 C) at h
  rw [show cross 3 x x = (fun i => x i ^ 4) by ext; simp [cross]; ring]
  exact h

theorem schur_sixteen [CharP F 2] (hq : Fintype.card F = 16) (hd : DivisibleBy C 2) :
    powerImage 2 (schur 4 C) ⊆ (perp (schur 4 C) : Set (I → F)) ∧
      finrank F (schur 4 C) ≤ Fintype.card I/2 := by
  have h : schur 4 C ≤ twisted (frobeniusEquiv F 2) (perp (schur 4 C)) := by
    apply polar_span (σ := iterateFrobeniusEquiv F 2 2) (fun _ => rfl)
      (Or.inr (exists_moved (by decide : 1 < 4) (by omega : 4 < Fintype.card F)))
    intro x hx
    have H := schur_power (p := 2) (l := 2) hd (by norm_num;omega) hx
    change (fun i => (x i * (x i)^4)^2) ∈ perp (schur 4 C)
    rw [hq] at H
    convert H using 1
    ext i
    norm_num
    ring
  refine ⟨?_,twist_half h⟩
  rintro _ ⟨x,hx,rfl⟩
  exact h hx

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module Matrix
noncomputable section
open scoped Classical

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  {D : Submodule K (I → K)}

theorem det_square [DecidableEq J] (A : Matrix J I K) (h : Fintype.card J = Fintype.card I) :
    ∃ z : K, z^2 = (A * Aᵀ).det := by
  let e := Fintype.equivOfCardEq h
  let B := A.submatrix id e
  have hm : B * Bᵀ = A * Aᵀ := by
    change A.submatrix id e * (Aᵀ).submatrix e id = _
    rw [Matrix.submatrix_mul_equiv]
    rfl
  exact ⟨B.det,by rw [← hm,det_mul,det_transpose,sq]⟩

theorem det_hyperbolic [DecidableEq J] (B : Matrix J J K) :
    (fromBlocks (0 : Matrix J J K) 1 1 B).det = (-1)^Fintype.card J := by
  let I := (1 : Matrix J J K)
  have hm : (fromBlocks I 0 I I).det = 1 := by
    rw [det_fromBlocks_zero₁₂,det_one,one_mul]
  conv_lhs => rw [← mul_one (fromBlocks (0 : Matrix J J K) 1 1 B).det,← hm,← det_mul,fromBlocks_multiply]
  simp [I,det_fromBlocks_one₁₁,show B - (1+B) = -1 by abel,det_neg]

def stack {L : Type*} (X : Matrix J I K) (Y : Matrix L I K) : Matrix (J ⊕ L) I K :=
  Matrix.of (Sum.elim X.row Y.row)

omit [Fintype J] in
theorem stack_gram {L : Type*} (X : Matrix J I K) (Y : Matrix L I K) :
    stack X Y * (stack X Y)ᵀ =
      fromBlocks (X*Xᵀ) (X*Yᵀ) (Y*Xᵀ) (Y*Yᵀ) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem det_stack [DecidableEq J] (X Y : Matrix J I K)
    (hx : X * Xᵀ = 0) (hy : X * Yᵀ = 1) :
    (stack X Y * (stack X Y)ᵀ).det = (-1)^Fintype.card J := by
  have h : Y * Xᵀ = 1 := by
    simpa using congrArg Matrix.transpose hy
  rw [stack_gram,hx,hy,h,det_hyperbolic]

theorem dual_rows (hd : D ≤ perp D) :
    ∃ X Y : Matrix (Fin (finrank K D)) I K, (∀ i, X.row i ∈ D) ∧
      X * Xᵀ = 0 ∧ X * Yᵀ = 1 := by
  let b := Module.finBasis K D
  let X : Matrix (Fin (finrank K D)) I K := Matrix.of (fun i => (b i).val)
  have hi : LinearIndependent K X.row :=
    b.linearIndependent.map' D.subtype (Submodule.ker_subtype D)
  obtain ⟨B,hB⟩ := (Matrix.mulVec_surjective_iff_exists_right_inverse (A := X)).mp
    hi.mulVec_surjective
  refine ⟨X,Bᵀ,fun i => (b i).property,?_,by rw [transpose_transpose,hB]⟩
  ext i j
  exact hd (b i).property _ (b j).property

theorem determinant_even (hd : D ≤ perp D) (hn : 2*finrank K D = Fintype.card I) :
    ∃ z : K, z^2 = (-1)^finrank K D := by
  obtain ⟨X,Y,_,hx,hy⟩ := dual_rows hd
  have h := det_square (stack X Y) (by simp [← hn,two_mul])
  rwa [det_stack X Y hx hy,Fintype.card_fin] at h

theorem determinant_odd (hd : D ≤ perp D) (hn : 2*finrank K D+1 = Fintype.card I)
    (w : I → K) (hw : w ∈ perp D) (hw0 : w ⬝ᵥ w ≠ 0) :
    ∃ z : K, z^2 = (-1)^finrank K D * (w ⬝ᵥ w) := by
  obtain ⟨X,Y,hD,hx,hy⟩ := dual_rows hd
  let Z : Matrix (Fin (finrank K D)) I K := Matrix.of
    (fun i => Y.row i - (Y.row i ⬝ᵥ w / (w ⬝ᵥ w)) • w)
  have hwX (i) : X.row i ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact hw _ (hD i)
  have hwZ (i) : Z.row i ⬝ᵥ w = 0 := by
    change (Y.row i - (Y.row i ⬝ᵥ w / (w ⬝ᵥ w)) • w) ⬝ᵥ w = 0
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hw0,sub_self]
  have hz : X * Zᵀ = 1 := by
    rw [← hy]
    ext i j
    change X.row i ⬝ᵥ (Y.row j - (Y.row j ⬝ᵥ w / (w ⬝ᵥ w)) • w) = X.row i ⬝ᵥ Y.row j
    rw [dotProduct_sub,dotProduct_smul,hwX,smul_zero,sub_zero]
  let W : Matrix Unit I K := Matrix.of (fun _ => w)
  have hzero : stack X Z * Wᵀ = 0 := by
    ext i j
    cases i with
    | inl i => exact hwX i
    | inr i => exact hwZ i
  have h := det_square (stack (stack X Z) W) (by simp [← hn,two_mul])
  rw [stack_gram,hzero,det_fromBlocks_zero₁₂,det_stack X Z hx hz,
    Fintype.card_fin,det_unique] at h
  exact h

variable {F : Type*} [Field F] {C : Submodule F (I → F)}

def embedWord (L : Subfield F) : (I → L) →ₗ[L] (I → F) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rationalPart (L : Subfield F) (C : Submodule F (I → F)) : Submodule L (I → L) :=
  (C.restrictScalars L).comap (embedWord L)

def extendedPart (L : Subfield F) (D : Submodule L (I → L)) :=
  Submodule.span F (embedWord L '' (D : Set (I → L)))

theorem embed_dot (L : Subfield F) (x y : I → L) :
    (↑(x ⬝ᵥ y) : F) = (embedWord L x) ⬝ᵥ (embedWord L y) := by
  simp [dotProduct,embedWord]

theorem rational_iso (L : Subfield F) (h : C ≤ perp C) :
    rationalPart L C ≤ perp (rationalPart L C) := by
  intro x hx y hy
  apply Subtype.ext
  rw [embed_dot]
  exact h (show embedWord L x ∈ C from hx) _ hy

omit [Fintype I] in
theorem rational_span (σ : F ≃+* F) (hi : ∀ x, σ (σ x) = x)
    (hne : ∃ t, σ t ≠ t) (h : ∀ x ∈ C, twist σ x ∈ C) :
    extendedPart (fixed σ) (rationalPart (fixed σ) C) = C := by
  let L := fixed σ
  let H := extendedPart L (rationalPart L C)
  have hr (x : I → F) (hx : x ∈ C) (hf : ∀ i, σ (x i) = x i) : x ∈ H := by
    let z : I → L := fun i => ⟨x i,hf i⟩
    exact Submodule.subset_span ⟨z,show z ∈ rationalPart L C from hx,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  intro x hx
  obtain ⟨t,ht⟩ := hne
  have h1 := hr (x + twist σ x) (C.add_mem hx (h x hx)) (by
    intro i; simp [twist,hi,add_comm])
  have h2 := hr (σ t • x + t • twist σ x)
    (C.add_mem (C.smul_mem _ hx) (C.smul_mem _ (h x hx))) (by
      intro i; simp [twist,hi,add_comm])
  have h3 := H.sub_mem h2 (H.smul_mem t h1)
  rw [smul_add,add_sub_add_right_eq_sub,← sub_smul] at h3
  exact (H.smul_mem_iff (sub_ne_zero.mpr ht)).mp h3

theorem rational_dim (σ : F ≃+* F) (he : extendedPart (fixed σ)
    (rationalPart (fixed σ) C) = C) :
    finrank (fixed σ) (rationalPart (fixed σ) C) = finrank F C := by
  let L := fixed σ
  let W := rationalPart L C
  let b := finBasis L W
  let f := (embedWord L).comp W.subtype
  let v := f ∘ b
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun h i))
  have hli : LinearIndependent L v :=
    b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hinj)
  have hl : LinearIndependent F v := by
    apply descent hli
    intro s a ha
    ext i
    have h := congrArg σ (congrFun ha i)
    have hf (j) : σ (v j i) = v j i := ((b j).val i).property
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,hf,
      Pi.zero_apply,map_zero] using h
  have hs : Submodule.span F (Set.range v) = C := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (b j).property
    conv_lhs => rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    let y : W := ⟨z,hz⟩
    change f y ∈ _
    rw [← b.sum_equivFun y,map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ (b.equivFun y j : F) (Submodule.subset_span (Set.mem_range_self j))
  have hd := finrank_span_eq_card hl
  rw [hs,Fintype.card_fin] at hd
  exact hd.symm

variable [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem schur_descends [CharP F 3] (hq : Fintype.card F = 9) :
    let L := fixed (frobeniusEquiv F 3)
    let H := schur 3 C
    extendedPart L (rationalPart L H) = H ∧ finrank L (rationalPart L H) = finrank F H := by
  let σ := frobeniusEquiv F 3
  let H := schur 3 C
  have hi : ∀ x : F, σ (σ x) = x := fun x => by
    change (x^3)^3 = x
    rw [← pow_mul,show 3*3 = Fintype.card F by omega,FiniteField.pow_card]
  suffices h : extendedPart (fixed σ) (rationalPart (fixed σ) H) = H from
    ⟨h,rational_dim σ h⟩
  apply rational_span σ hi (exists_moved (by decide : 1 < 3) (by omega : 3 < Fintype.card F))
  intro x hx
  change x ∈ schur 3 C at hx
  change twist σ x ∈ schur 3 C
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    have h : twist σ (cross 3 x y) = cross 3 y x := by
      ext i
      change σ (x i * σ (y i)) = y i * σ (x i)
      rw [map_mul,hi,mul_comm]
    rw [h]
    exact Submodule.subset_span ⟨y,hy,x,hx,rfl⟩
  | zero =>
    rw [show twist σ (0 : I → F) = 0 by ext; simp [twist]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show twist σ (x+y) = twist σ x + twist σ y by ext; simp [twist]]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [show twist σ (a • x) = σ a • twist σ x by ext; simp [twist]]
    exact Submodule.smul_mem _ _ hx

omit [Fintype F] [DecidableEq F] in
theorem char_ternary [CharP F 3] (L : Subfield F) : CharP L 3 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
  apply Subtype.ext
  change L.subtype ((3:ℕ) : L) = (0 : F)
  rw [map_natCast,CharP.cast_eq_zero F 3]

omit [Fintype F] [DecidableEq F] in
theorem nonsquare_three [CharP F 3] (L : Subfield F) (hp : ∀ x : L, x^3 = x) (x : L) :
    x^2 ≠ -1 := by
  intro hx
  have h0 : x ≠ 0 := fun h => by simp [h] at hx
  have h : (-1 : L) = 1 := mul_right_cancel₀ h0 (by
    rw [← hx,← pow_succ,one_mul]
    exact hp x)
  have := char_ternary L
  have h2 : (2 : L) = 0 := by rw [one_add_one_eq_two.symm]; exact eq_neg_iff_add_eq_zero.mp h.symm
  have := (CharP.cast_eq_zero_iff L 3 2).mp (by simpa using h2)
  omega

omit [DecidableEq F] in
theorem fixed_three [CharP F 3] : Nat.card (fixed (frobeniusEquiv F 3)) = 3 := by
  let L := fixed (frobeniusEquiv F 3)
  have := char_ternary L
  have hall (u : Lˣ) : u^2 = 1 := by
    apply mul_right_cancel (b := u)
    rw [← pow_succ,one_mul]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact Subtype.ext ((u : L).property)
  have h1 := Nat.le_of_dvd (by decide : 0 < 2)
    ((FiniteField.forall_pow_eq_one_iff L _).mp hall)
  have h2 : 1 < Fintype.card L := Fintype.one_lt_card
  have h3 : 3 ∣ Fintype.card L := (CharP.cast_eq_zero_iff L 3 _).mp
    (FiniteField.cast_card_eq_zero L)
  change Nat.card L = 3
  rw [Nat.card_eq_fintype_card]
  omega

theorem ternary_vector [CharP F 3] (hq : Fintype.card F = 9) (hh : hMax 3 C = finrank F C) :
    let L := fixed (frobeniusEquiv F 3)
    ∃ w : I → L, w ∈ perp (rationalPart L (schur 3 C)) ∧ w ⬝ᵥ w = (Fintype.card I : L) := by
  intro L
  obtain ⟨v,hv⟩ := (hMax_eq_iff _ _).mp hh
  let z : I → F := fun i => (v i : F)^4
  have hz (i) : z i ^ 2 = 1 := by
    unfold z
    rw [← pow_mul,show 4*2 = Fintype.card F-1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one _ (v i).ne_zero
  let w : I → L := fun i => ⟨z i, show z i ^ 3 = z i by rw [pow_succ,hz,one_mul]⟩
  refine ⟨w,?_,?_⟩
  · intro y hy
    apply Subtype.ext
    rw [embed_dot]
    have h : z ∈ perp (schur 3 C) := mem_perp_schur.mpr hv
    exact h _ (show embedWord L y ∈ schur 3 C from hy)
  · calc
      _ = ∑ _ : I, (1 : L) := sum_congr rfl fun i _ =>
        Subtype.ext (show z i * z i = 1 by rw [← sq,hz])
      _ = _ := by simp

theorem ternary_obstructions [CharP F 3] (hq : Fintype.card F = 9) (hd : DivisibleBy C 3) :
    let L := fixed (frobeniusEquiv F 3)
    let D := rationalPart L (schur 3 C)
    let d := finrank L D
    let n := Fintype.card I
    Nat.card L = 3 ∧ D ≤ perp D ∧ d ≤ n/2 ∧
    (2*d = n → 4 ∣ n ∧ (n % 12 = 4 ∨ n % 12 = 8 → hMax 3 C < finrank F C)) ∧
    (2*d+1 = n → n % 12 = 5 ∨ n % 12 = 7 → hMax 3 C < finrank F C) := by
  intro L D d n
  have h := (schur_nine hq hd).1
  have hD : D ≤ perp D := rational_iso L h
  have hc := char_ternary L
  have ns : ∀ z : L, z^2 ≠ -1 := nonsquare_three L fun x =>
    Subtype.ext x.property
  refine ⟨fixed_three, hD,perp_half hD,?_,?_⟩
  · intro he
    obtain ⟨z,hz⟩ := determinant_even hD he
    have heven : Even d := by
      by_contra hne
      exact ns z (hz.trans (Nat.not_even_iff_odd.mp hne).neg_one_pow)
    refine ⟨by rw [Nat.even_iff] at heven; omega,?_⟩
    intro hn
    apply lt_of_le_of_ne (hMax_le _ _)
    intro hh
    obtain ⟨w,hw,hww⟩ := ternary_vector hq hh
    have hm : w ∈ D := by rw [perp_eq hD he]; exact hw
    have hzero := hw w hm
    have h3 := (CharP.cast_eq_zero_iff L 3 n).mp (hww.symm.trans hzero)
    omega
  intro he hn
  apply lt_of_le_of_ne (hMax_le _ _)
  intro hh
  obtain ⟨w,hw,hww⟩ := ternary_vector hq hh
  have hw0 : w ⬝ᵥ w ≠ 0 := fun hzero =>
    (by omega : ¬3 ∣ n) ((CharP.cast_eq_zero_iff L 3 n).mp (hww.symm.trans hzero))
  obtain ⟨z,hz⟩ := determinant_odd hD he w hw hw0
  apply ns z
  refine hz.trans ?_
  change (-1 : L)^d * (w ⬝ᵥ w) = -1
  rw [hww]
  change (-1 : L)^d * (n : L) = -1
  rcases hn with hn | hn
  · have heven : Even d := Nat.even_iff.mpr (by omega)
    rw [heven.neg_one_pow,one_mul,eq_neg_iff_add_eq_zero,← Nat.cast_succ]
    exact (CharP.cast_eq_zero_iff L 3 _).mpr (by omega)
  · have hodd : Odd d := Nat.odd_iff.mpr (by omega)
    have hn1 : (n : L) = 1 := by
      rw [CharP.cast_eq_mod L 3,show n%3=1 by omega,Nat.cast_one]
    rw [hodd.neg_one_pow,hn1,mul_one]

end
end InfoTheory.PaperProofs.DivisibleMonomialHull
