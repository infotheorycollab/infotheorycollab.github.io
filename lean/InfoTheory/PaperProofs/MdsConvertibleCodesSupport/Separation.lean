module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.RegimeOne
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Split
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Optimizer
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Avoid

@[expose] public section
noncomputable section

/-! An all-profile dual certificate for the infinite separation family. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Separation
open Finset

variable {k f s r B H δ : ℝ}

structure Data (k f s r B H δ : ℝ) : Prop where
  spos : 0 < s
  sf : s ≤ f
  lo : 2*f+s ≤ k
  red : r = 2*k-s
  den : B = r*(k-f)+2*k*f
  base : H*B = r*(k-f)
  gap : δ*B = 2*f*s*(k-f)

namespace Data
variable (D : Data k f s r B H δ)
include D

theorem fp : 0 < f := D.spos.trans_le D.sf
theorem fk : f < k := by linarith only [D.fp,D.lo,D.spos]
theorem kp : 0 < k := D.fp.trans D.fk
theorem kr : k < r := by linarith only [D.red,D.lo,D.fp]
theorem rp : 0 < r := D.kp.trans D.kr
theorem bp : 0 < B := by
  rw [D.den]
  have := D.rp
  have := sub_pos.mpr D.fk
  have := D.kp
  have := D.fp
  positivity
theorem hp : 0 < H := by
  apply pos_of_mul_pos_left _ D.bp.le
  rw [D.base]
  exact mul_pos D.rp (sub_pos.mpr D.fk)
theorem h1 : H < 1 := by
  apply lt_of_mul_lt_mul_right _ D.bp.le
  rw [D.base,D.den,one_mul]
  have := D.kp
  have := D.fp
  exact lt_add_of_pos_right _ (by positivity)
theorem dp : 0 < δ := by
  apply pos_of_mul_pos_left _ D.bp.le
  rw [D.gap]
  have := D.fp
  have := D.spos
  have := sub_pos.mpr D.fk
  positivity
theorem ds : δ < s := by
  apply lt_of_mul_lt_mul_right _ D.bp.le
  rw [D.gap,D.den]
  have := D.fp
  have := D.spos
  have := sub_pos.mpr D.fk
  have := D.rp
  linarith only [show 0 < r*(k-f)*s by positivity,show 0 < f*f*s by positivity]
theorem gain : 2*k*H = 2*k-2*f-δ := by
  apply mul_right_cancel₀ D.bp.ne'
  linarith only [congrArg (fun x => 2*k*x) D.base, D.gap,
    congrArg (fun x => (2*k-2*f)*x) D.den,congrArg (fun x => 2*f*(k-f)*x) D.red]

theorem weights {p w : ℝ} (hf : f < p) (hk : p ≤ k)
    (hw : (1-w)*(p-f)*r = 2*k*H*f) :
    w ≤ H ∧ (B+2*f^2)*(k-p) ≤ B*(k*H-w*p) := by
  have h : B*(1-w)*(p-f) = 2*k*f*(k-f) := by
    apply mul_right_cancel₀ D.rp.ne'
    linarith only [congrArg (B*·) hw,congrArg (fun x => 2*k*f*x) D.base]
  have hy : B*(1-H) = 2*k*f := by linarith only [D.den,D.base]
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos D.bp (sub_pos.mpr hf))
    linarith only [h, congrArg (·*(p-f)) hy,
      mul_le_mul_of_nonneg_left hk (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) D.kp) D.fp).le]
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr hf)
    linarith only [congrArg (·*p) h,congrArg (fun x => x*k*(p-f)) hy,
      mul_nonneg (sq_nonneg f) (mul_nonneg (sub_nonneg.mpr hk)
        (show 0 ≤ k-(p-f) by linarith only [D.fp,hk]))]

theorem budget : k*H*B+δ*B ≤ (B+2*f^2)*(k-s) := by
  linarith only [congrArg (k*·) D.base, D.gap,congrArg (·*(k-s)) D.den,
    congrArg (fun x => s*(k-f)*x) D.red,
    mul_nonneg (sq_nonneg k) (sub_nonneg.mpr D.sf),
    mul_nonneg (sq_nonneg s) (sub_nonneg.mpr D.fk.le),
    mul_nonneg (mul_pos D.fp D.kp).le (sub_nonneg.mpr D.sf)]

theorem dual {X Y b e n g : ℝ}
    (he : 0 ≤ e) (hb : 0 ≤ b) (hn : n = 3 ∨ n ≤ 2)
    (hcap : n*f + e ≤ 2*k+s-g) (hbase : r*(1-b) ≤ 2*k+s-g)
    (hX : X ≤ n*k*H)
    (hX' : (B+2*f^2)*(n*k-(2*k+s)) ≤ B*(n*k*H-X))
    (hY : Y ≤ n*H)
    (h : r*(g-2*k*H) ≤ r*(X-2*k*H)*b + (r*Y-2*k*H-r)*e) :
    g ≤ 2*k*H := by
  by_contra! hg
  have hpos := mul_pos D.rp (sub_pos.mpr hg)
  rcases hn with rfl | hn
  · have ee : e ≤ δ := by linarith only [hcap,hg,D.gain,D.sf]
    have xx : X ≤ 2*k*H-δ := by
      apply le_of_mul_le_mul_left _ D.bp
      linarith only [D.budget,hX']
    have yy : r*Y-2*k*H-r ≤ r*b := by
      have h₂ : 0 < r-2*s := by linarith only [D.red,D.lo,D.spos,D.sf]
      linarith only [mul_le_mul_of_nonneg_left hY D.rp.le, D.red,hbase,hg,
        mul_pos h₂ (sub_pos.mpr D.h1),congrArg (·*H) D.red]
    linarith only [h,hpos,mul_le_mul_of_nonneg_right yy he,
      mul_le_mul_of_nonneg_left (show X+e ≤ 2*k*H by linarith only [ee,xx])
        (mul_nonneg D.rp.le hb)]
  · have xx : X ≤ 2*k*H :=
      hX.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn D.kp.le) D.hp.le)
    have yy : r*Y ≤ 2*k*H+r := by
      linarith only [mul_le_mul_of_nonneg_left (hY.trans
        (mul_le_mul_of_nonneg_right hn D.hp.le)) D.rp.le,
        mul_pos D.rp (sub_pos.mpr D.h1),congrArg (·*H) D.red,mul_pos D.spos D.hp]
    linarith only [h,hpos,mul_le_mul_of_nonneg_right yy he,
      mul_le_mul_of_nonneg_left xx (mul_nonneg D.rp.le hb)]

end Data

end InfoTheory.PaperProofs.MdsConvertibleCodes.Separation

/-! Reduction of the stable LP to the separation certificate. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Separation
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {k f s r : ℕ}
  {B H δ b : ℝ} {p : J → ℕ} {h : J → ℝ}

set_option maxHeartbeats 900000 in
theorem stable (D : Data k f s r B H δ) (F : Feasible r f p p b h)
    (hs : ∑ i, p i = 2*k+s) (hk : ∀ i, p i ≤ k) :
    2*(f : ℝ)+s+δ ≤ readCost r p p b h := by
  let P (i : J) : ℝ := p i
  let m (i : J) : ℝ := (min (p i) f : ℕ)
  let g := 2*(k : ℝ)+s-readCost r p p b h
  let e := (r : ℝ)-r*b-∑ i, m i*h i
  let z (i : J) := (r : ℝ)*(P i-m i) - 2*k*H*m i
  let A := univ.filter (fun i => 0 < z i)
  let w (i : J) := z i/((r : ℝ)*(P i-f))
  have pp : ∑ i, P i = 2*(k : ℝ)+s := by unfold P; exact_mod_cast hs
  have cc := F.c0
  rw [retired_self,add_zero] at cc
  have he : 0 ≤ e := sub_nonneg.mpr (le_sub_iff_add_le'.mpr cc)
  have gg : g = (∑ i, (P i-m i)*h i)-e := by
    unfold g e readCost P
    simp only [retired_self,add_zero,sub_mul,mul_sub,mul_one,sum_sub_distrib]
    unfold P at pp
    linarith only [pp]
  have act (i : J) (hi : i ∈ A) : (f : ℝ) < P i ∧ m i = f := by
    have ht := (mem_filter.mp hi).2
    by_cases ha : p i ≤ f
    · have hq : m i = P i := by unfold m P; rw [min_eq_left ha]
      unfold z at ht
      rw [hq,sub_self,mul_zero] at ht
      have := D.kp
      have := D.hp
      have : 0 ≤ P i := Nat.cast_nonneg _
      linarith only [ht,show 0 ≤ 2*(k : ℝ)*H*P i by positivity]
    · exact ⟨Nat.cast_lt.mpr (lt_of_not_ge ha),by unfold m; rw [min_eq_right (le_of_not_ge ha)]⟩
  have ww (i : J) (hi : i ∈ A) :
      0 ≤ w i ∧ w i*((r : ℝ)*(P i-f)) = z i := by
    have hx := mul_pos D.rp (sub_pos.mpr (act i hi).1)
    exact ⟨div_nonneg (mem_filter.mp hi).2.le hx.le, div_mul_cancel₀ _ hx.ne'⟩
  have pk (i : J) : P i ≤ k := Nat.cast_le.mpr (hk i)
  have wt (i : J) (hi : i ∈ A) :
      w i ≤ H ∧ (B+2*(f : ℝ)^2)*(k-P i) ≤ B*((k : ℝ)*H-w i*P i) := by
    apply D.weights (act i hi).1 (pk i)
    have hw := (ww i hi).2
    unfold z at hw
    rw [(act i hi).2] at hw
    linarith only [hw]
  have hg : (A.card : ℝ)*f + e ≤ 2*(k : ℝ)+s-g := by
    have hh : ∑ i, (P i-m i)*h i ≤ ∑ i, (P i-m i) := by
      refine sum_le_sum fun i _ => mul_le_of_le_one_right
        (sub_nonneg.mpr (Nat.cast_le.mpr (min_le_left _ _))) (F.box i).2
    have hh' : ∑ i ∈ A, (f : ℝ) ≤ ∑ i, m i := by
      apply le_trans (b := ∑ i ∈ A, m i)
      · exact le_of_eq (sum_congr rfl fun i hi => (act i hi).2.symm)
      · exact sum_le_univ_sum_of_nonneg fun i => Nat.cast_nonneg _
    rw [sum_const,nsmul_eq_mul] at hh'
    rw [sum_sub_distrib] at hh
    linarith only [gg,pp,hh,hh']
  by_cases hlt : g < 2*(k : ℝ)*H
  · unfold g at hlt
    linarith only [hlt,D.gain]
  have hn : (A.card : ℝ) = 3 ∨ (A.card : ℝ) ≤ 2 := by
    have ha : A.card < 4 := by
      by_contra! h4
      have hn' : (4 : ℝ) ≤ A.card := by exact_mod_cast h4
      linarith only [hg,he,not_lt.mp hlt,D.gain,D.ds,D.sf,
        mul_le_mul_of_nonneg_right hn' D.fp.le]
    exact_mod_cast (show A.card = 3 ∨ A.card ≤ 2 by omega)
  suffices hfinal : g ≤ 2*(k : ℝ)*H by
    unfold g at hfinal
    linarith only [hfinal,D.gain]
  refine D.dual (X := ∑ i ∈ A, w i*P i) (Y := ∑ i ∈ A, w i)
    he F.base.1 hn hg ?_ ?_ ?_ ?_ ?_
  · have ht := sum_nonneg (s := univ) fun i _ =>
      mul_nonneg (Nat.cast_nonneg (p i) (α := ℝ)) (sub_nonneg.mpr (F.box i).2)
    unfold g readCost
    rw [retired_self,add_zero]
    linarith only [ht]
  · have hh := sum_le_sum (s := A) fun i hi =>
      mul_le_mul (wt i hi).1 (pk i) (show 0 ≤ P i from Nat.cast_nonneg _) D.hp.le
    rw [sum_const,nsmul_eq_mul] at hh
    linarith only [hh]
  · have hh := sum_le_sum (s := A) fun i hi => (wt i hi).2
    rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at hh
    have hh' : ∑ i ∈ A, P i ≤ 2*(k : ℝ)+s :=
      (sum_le_univ_sum_of_nonneg (fun i => (show 0 ≤ P i from Nat.cast_nonneg _))).trans_eq pp
    linarith only [hh,mul_le_mul_of_nonneg_left hh' (add_nonneg D.bp.le
      (show 0 ≤ 2*(f : ℝ)^2 by positivity))]
  · have hh := sum_le_sum (s := A) fun i hi => (wt i hi).1
    rwa [sum_const,nsmul_eq_mul] at hh
  · have point (i : J) (hi : i ∈ A) :
        z i*h i ≤ r*b*(w i*P i)+r*e*w i := by
      have ht := singleton_cut F i
      rw [min_eq_left ((pk i).trans D.kr.le),min_eq_right (act i hi).1.le] at ht
      have hcut : (P i-f)*h i ≤ P i*b+e := by
        unfold e m P
        simp only [Nat.cast_min]
        linarith only [ht]
      rw [← (ww i hi).2]
      linarith only [mul_le_mul_of_nonneg_left hcut (mul_nonneg D.rp.le (ww i hi).1)]
    have sumZ : ∑ i, z i*h i ≤ ∑ i ∈ A, z i*h i := by
      rw [← sum_add_sum_compl A]
      exact add_le_of_nonpos_right (sum_nonpos fun i hi =>
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun hgt =>
          (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,hgt⟩)) (F.box i).1)
    have hz := sumZ.trans (sum_le_sum point)
    have hz' : ∑ i, z i*h i =
        (r : ℝ)*(g+e)-2*k*H*(r-r*b-e) := by
      rw [gg,sub_add_cancel]
      have hsum : (r : ℝ)-r*b-e = ∑ i, m i*h i := by unfold e; ring
      rw [hsum,mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold z; ring
    rw [hz',sum_add_distrib,← mul_sum,← mul_sum] at hz
    linarith only [hz]

end InfoTheory.PaperProofs.MdsConvertibleCodes.Separation

/-! The unlimited read optimum and the forced matching at s=1. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Separation
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {k f s r : ℕ}
  {B H δ b : ℝ} {p u : J → ℕ} {h : J → ℝ}

theorem retire (D : Data k f s r B H δ) (F : Feasible r f p u b h)
    (hs : ∑ i, p i = 2*k+s) (hk : ∀ i, p i ≤ k) :
    2*(f : ℝ)+s ≤ readCost r p u b h ∧
    (readCost r p u b h = 2*(f : ℝ)+s → s = 1 →
      ∃ C : Finset J, C.card = 2 ∧ u = keep C k ∧ retired p u = 1) := by
  let A := univ.filter fun i => f < u i
  let W := ∑ i ∈ A, u i
  let Z := ∑ i ∈ Aᶜ, u i
  have fk : f < k := Nat.cast_lt.mp D.fk
  have sf : s ≤ f := Nat.cast_le.mp D.sf
  have hw : W ≤ A.card*k := by
    simpa using sum_le_sum (s := A) fun i _ => (F.sub i).trans (hk i)
  have hu : W+Z ≤ 2*k+s := by
    unfold W Z
    rw [sum_add_sum_compl]
    exact (sum_le_sum (fun i _ => F.sub i)).trans_eq hs
  have gain : ((2*k+s : ℕ) : ℝ)-(W : ℝ)+A.card*(f : ℝ) ≤ readCost r p u b h := by
    have eq : ∑ i, (u i-f) + A.card*f = W := by
      have e : ∑ i, (u i-f) = ∑ i ∈ A, (u i-f) := by
        refine (sum_subset (subset_univ _) ?_).symm
        exact fun i _ hi => Nat.sub_eq_zero_of_le (le_of_not_gt fun hgt =>
          hi (mem_filter.mpr ⟨mem_univ _, hgt⟩))
      rw [e,← smul_eq_mul,← sum_const,← sum_add_distrib]
      exact sum_congr rfl fun i hi => Nat.sub_add_cancel (mem_filter.mp hi).2.le
    have eq' : ∑ i, ((u i-f : ℕ) : ℝ) + A.card*(f : ℝ) = W := by exact_mod_cast eq
    have H₀ := (basic_lp F).1
    rw [sum_sub_distrib,← Nat.cast_sum,hs] at H₀
    linarith only [H₀,eq']
  have hg : W+2*f ≤ 2*k+A.card*f := by
    rcases le_or_gt A.card 2 with hl | hl
    · have hh := Nat.mul_le_mul_right (k-f) hl
      rw [Nat.mul_sub,Nat.mul_sub] at hh
      have := Nat.mul_le_mul_left A.card fk.le
      omega
    · have hh := Nat.mul_le_mul_right f (show 3 ≤ A.card by omega)
      omega
  have hg' : (W : ℝ)+2*f ≤ 2*k+A.card*(f : ℝ) := by exact_mod_cast hg
  push_cast at gain
  refine ⟨by linarith only [gain,hg'],?_⟩
  intro he h1
  have hne : u ≠ p := by
    rintro rfl
    linarith only [stable D F hs hk,he,D.dp]
  have hw' : W+Z < 2*k+s := by
    refine lt_of_le_of_ne hu ?_
    intro e
    unfold W Z at e
    rw [sum_add_sum_compl] at e
    exact hne (funext fun i => (sum_eq_sum_iff_of_le (fun i _ => F.sub i)).mp
      (e.trans hs.symm) i (mem_univ _))
  have eq : W+2*f = 2*k+A.card*f := by
    have : (W : ℝ)+2*f = 2*k+A.card*(f : ℝ) := by linarith only [he,gain,hg']
    exact_mod_cast this
  have card : A.card = 2 := by
    rcases lt_trichotomy A.card 2 with hl | hl | hl
    · have hh := Nat.mul_le_mul_right f (show A.card ≤ 1 by omega)
      have hh' := Nat.mul_le_mul_right k (show A.card ≤ 1 by omega)
      rcases show A.card = 0 ∨ A.card = 1 by omega with h0 | h0 <;>
        rw [h0] at hw eq <;> omega
    · exact hl
    · have hh := Nat.mul_le_mul_right f (show 3 ≤ A.card by omega)
      omega
  rw [card] at eq
  have hZ : Z = 0 := by omega
  have hW : W = ∑ _i ∈ A, k := by rw [sum_const,smul_eq_mul,card]; omega
  refine ⟨A,card,?_,?_⟩
  · ext i
    by_cases hi : i ∈ A
    · simpa [keep,hi] using (sum_eq_sum_iff_of_le (fun j _ => (F.sub j).trans (hk j))).mp hW i hi
    · simpa [keep,hi] using (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (u j))).mp
        hZ i (mem_compl.mpr hi)
  · have he' : ∑ i, u i = 2*k := by rw [← sum_add_sum_compl A]; change W+Z = _; omega
    rw [retired,sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hs,he',h1]
    push_cast
    ring

end InfoTheory.PaperProofs.MdsConvertibleCodes.Separation

/-! Feasible points of the separation family. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Separation
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {k f s r : ℕ} {C : Finset J}
  {B H δ b x : ℝ} {p u : J → ℕ}

theorem pair (hp : ∀ i, u i ≤ p i) (hs : ∑ i, p i = 2*k+s)
    (hC : C.card = 2) (hc : ∀ i ∈ C, u i = k) (hf : f ≤ k)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hbx : b ≤ x) (hx : x ≤ 1)
    (h0 : (r+retired p u)*b+2*f*x ≤ r)
    (h1 : (k : ℝ)*(x-b)+f*x ≤ r*(1-b)) :
    ∃ h, h = (fun i => if i ∈ C then x else 0) ∧ Feasible r f p u b h ∧
      readCost r p u b h = r+2*(k : ℝ)+s-((r+retired p u)*b+2*k*x) := by
  let h (i : J) := if i ∈ C then x else 0
  have ht (T : Finset J) : (∑ i ∈ T, (min (u i) f : ℕ)*h i) =
      ((T ∩ C).card : ℝ)*f*x := by
    rw [mul_assoc,← nsmul_eq_mul,← sum_const]
    rw [← sum_subset (inter_subset_left (s₁ := T) (s₂ := C)) (by
      intro i hi hi'
      have hni : i ∉ C := fun h => hi' (mem_inter.mpr ⟨hi,h⟩)
      simp [h,hni])]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_inter.mp hi).2
    simp only [hc i hi',min_eq_right hf,h,ite_eq_left hi']
  refine ⟨h,rfl,⟨hp,hb,?_,?_,?_⟩,?_⟩
  · intro i
    unfold h
    split
    · exact ⟨hb.1.trans hbx,hx⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · rw [ht,univ_inter,hC,Nat.cast_ofNat]
    exact h0
  · intro T c hu hr
    let n := (T ∩ C).card
    let e := ∑ i ∈ T ∩ C, c i
    have he : (e : ℝ) ≤ r := Nat.cast_le.mpr
      ((sum_le_sum_of_subset inter_subset_left).trans hr)
    have hn : (e : ℝ) ≤ n*(k : ℝ) := by
      have hh : e ≤ ∑ _i ∈ T ∩ C, k := sum_le_sum fun i hi =>
        (hu i (mem_inter.mp hi).1).trans_eq (hc i (mem_inter.mp hi).2)
      rw [sum_const,smul_eq_mul] at hh
      exact_mod_cast hh
    have hsum : ∑ i ∈ T, (c i : ℝ)*(h i-b) ≤ e*(x-b) := by
      unfold e
      rw [Nat.cast_sum,sum_mul,← sum_filter_add_sum_filter_not T (· ∈ C)]
      have eq : T.filter (· ∈ C) = T ∩ C := by ext; simp
      rw [eq]
      refine add_le_of_le_of_nonpos (sum_le_sum fun i hi => ?_)
        (sum_nonpos fun i hi => ?_)
      · simp [h,(mem_inter.mp hi).2]
      · rw [show h i = 0 from ite_eq_right (mem_filter.mp hi).2]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hb.1)
    have hcard : (Tᶜ ∩ C).card + n = 2 := by
      unfold n
      rw [inter_comm,inter_comm T,← sdiff_eq_inter_compl]
      simp [hC]
    have hc' : ((Tᶜ ∩ C).card : ℝ)+n = 2 := by exact_mod_cast hcard
    rw [ht]
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with hn'|hn'|hn' <;>
      rw [hn'] at hn hc' <;> push_cast at hn hc'
    · rw [show ((Tᶜ ∩ C).card : ℝ) = 2 by linarith only [hc']]
      linarith only [h0,hsum,mul_nonneg (retired_nonneg hp) hb.1,
        mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hbx)]
    · rw [show ((Tᶜ ∩ C).card : ℝ) = 1 by linarith only [hc']]
      linarith only [h1,hsum,mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hbx)]
    · rw [show ((Tᶜ ∩ C).card : ℝ) = 0 by linarith only [hc']]
      linarith only [hsum,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hbx),
        mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) r)]
  · have hh : ∑ i, (u i : ℝ)*h i = ∑ _i ∈ C, (k : ℝ)*x := by
      rw [← sum_subset (subset_univ C) (by intro i _ hi; simp [h,hi])]
      exact sum_congr rfl fun i hi => by simp [hc i hi,h,hi]
    rw [read_loss,← Nat.cast_sum,hs,hh,sum_const,hC,nsmul_eq_mul]
    push_cast
    ring


theorem pair_optima (D : Data k f s r B H δ)
    (hs : ∑ i, p i = 2*k+s) (hk : ∀ i, p i ≤ k) (hC : C.card = 2)
    (hc : ∀ i ∈ C, p i = k) :
    rLP r f p p = 2*(f : ℝ)+s+δ ∧
    rLP r f p (keep C k) = 2*(f : ℝ)+s := by
  have fk : f ≤ k := Nat.cast_le.mp D.fk.le
  have sub (i : J) : keep C k i ≤ p i := by
    unfold keep
    split
    · exact (hc i (by assumption)).ge
    · exact Nat.zero_le _
  have hD : retired p (keep C k) = s := by
    rw [retired,sum_sub_distrib,← Nat.cast_sum,hs,keep_sum,hC]
    push_cast
    ring
  constructor
  · let y := (k : ℝ)*r/B
    have hy : y*B = (k : ℝ)*r := div_mul_cancel₀ _ D.bp.ne'
    have hy1 : y ≤ 1 := by
      apply le_of_mul_le_mul_right _ D.bp
      linarith only [hy,D.den,congrArg (·*(f : ℝ)) D.red,mul_pos D.fp D.spos]
    have hy0 : H ≤ y := by
      apply le_of_mul_le_mul_right _ D.bp
      linarith only [hy,D.base,mul_pos D.rp D.fp]
    have h0 : (r : ℝ)*H+2*f*y = r := by
      apply mul_right_cancel₀ D.bp.ne'
      linarith only [congrArg (fun z => 2*(f : ℝ)*z) hy,congrArg ((r : ℝ)*·) D.base,
        congrArg ((r : ℝ)*·) D.den]
    have h1 : (k : ℝ)*(y-H)+f*y ≤ r*(1-H) := by
      apply le_of_mul_le_mul_right _ D.bp
      linarith only [congrArg (fun z => ((k : ℝ)+f)*z) hy,
        congrArg (fun z => ((r : ℝ)-k)*z) D.base,congrArg ((r : ℝ)*·) D.den]
    obtain ⟨_,_,F,h⟩ := pair (p := p) (fun _ => le_rfl) hs hC hc fk
      ⟨D.hp.le,D.h1.le⟩ hy0 hy1 (by rw [retired_self,add_zero]; exact h0.le) h1
    obtain ⟨_,_,G,e⟩ := attain r f (p := p) (fun _ => le_rfl)
    refine le_antisymm ((lp_le F).trans_eq ?_) ((stable D G hs hk).trans_eq e)
    rw [h,retired_self,add_zero]
    have gain : ((k : ℝ)-f)*y = k*H := by
      apply mul_right_cancel₀ D.bp.ne'
      linarith only [congrArg (fun z => ((k : ℝ)-f)*z) hy,congrArg ((k : ℝ)*·) D.base]
    linarith only [D.gain,h0,gain]
  · let y := 1-(2*(f : ℝ)+s)/(2*k)
    have kp : 0 < 2*(k : ℝ) := by have := D.kp; positivity
    have hy : (1-y)*(2*k) = 2*f+s := by
      unfold y
      rw [sub_sub_cancel,div_mul_cancel₀ _ kp.ne']
    have hy1 : y ≤ 1 := by
      apply le_of_mul_le_mul_right _ kp
      linarith only [hy,D.fp,D.spos]
    have hy0 : 0 ≤ y := by
      apply le_of_mul_le_mul_right _ kp
      linarith only [hy,D.lo,D.kp]
    have h0 : (r+retired p (keep C k))*y+2*f*1 = r := by
      rw [hD,D.red]
      linarith only [hy]
    have h1 : (k : ℝ)*(1-y)+f*1 ≤ r*(1-y) := by
      apply le_of_mul_le_mul_right _ kp
      linarith only [congrArg (fun z => ((r : ℝ)-k)*z) hy,
        congrArg (fun z => z*(2*(f : ℝ)+s)) D.red,
        mul_le_mul_of_nonneg_left D.lo D.spos.le]
    obtain ⟨_,_,F,h⟩ := pair sub hs hC (fun i hi => by simp [keep,hi]) fk
      ⟨hy0,hy1⟩ hy1 le_rfl h0.le h1
    obtain ⟨_,_,G,e⟩ := attain r f sub
    refine le_antisymm ((lp_le F).trans_eq ?_) ((retire D G hs hk).1.trans_eq e)
    linarith only [h,h0]

theorem parameters (hk : 2*f+s ≤ k) (hs : 0 < s) (hf : s ≤ f) (hr : r+s = 2*k) :
    let D := (r : ℝ)*(k-(f : ℝ))+2*k*f
    Data k f s r D ((r : ℝ)*(k-(f : ℝ))/D) (2*(f : ℝ)*s*(k-f : ℝ)/D) := by
  have hr' : 0 < r := by omega
  have hk' : (f : ℝ) < k := Nat.cast_lt.mpr (by omega)
  have rp := Nat.cast_pos (α := ℝ) |>.mpr hr'
  have diff := sub_pos.mpr hk'
  have hred : (r : ℝ)+s = 2*k := by exact_mod_cast hr
  refine ⟨Nat.cast_pos.mpr hs,Nat.cast_le.mpr hf,by exact_mod_cast hk,by linarith only [hred],
    rfl,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes.Separation

/-! Assemble q stripes into 2q+1 columns and match all three lower bounds. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Separation
open Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {k f s r : ℕ} {B H δ : ℝ} {P U : I → J → ℕ}

omit [DecidableEq I] in
theorem bounds (D : Data k f s r B H δ) (hp : Valid (2*k+s) k P)
    (hu : ∀ i j, U i j ≤ P i j) :
    (Fintype.card I : ℝ)*(2*f+s+δ) ≤ stableRead r f P ∧
    (Fintype.card I : ℝ)*(2*(f : ℝ)+(s : ℝ)) ≤ ∑ i, rLP r f (P i) (U i) ∧
    (Fintype.card J : ℝ)*f + (Fintype.card I : ℝ)*(2*f+s+δ) ≤
      (∑ i, rLP r f (P i) (U i)) + writeCost k f U := by
  have hk (i : I) (j : J) : P i j ≤ k :=
    (single_le_sum (fun t _ => Nat.zero_le (P t j)) (mem_univ i)).trans_eq (hp.2 j)
  have hs : (Fintype.card I : ℝ)*(2*f+s+δ) ≤ stableRead r f P := by
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨_,_,F,he⟩ := attain r f (p := P i) (fun _ => le_rfl)
    exact (stable D F (hp.1 i) (hk i)).trans_eq he
  refine ⟨hs,?_,(add_le_add_right hs _).trans (total_bound r f P U hu _ _ le_rfl
    (write_eq hp f U))⟩
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨_,_,F,he⟩ := attain r f (hu i)
  exact (retire D F (hp.1 i) (hk i)).1.trans_eq he

abbrev Col (I : Type) := Option (I × Bool)

def full (i : I) : Finset (Col I) := {some (i,false),some (i,true)}

def row (k s : ℕ) (i : I) (j : Col I) : ℕ :=
  match j with
  | none => s
  | some (l,_) => if l = i then k else 0

theorem valid (hq : Fintype.card I * s = k) : Valid (2*k+s) k (row (I := I) k s) := by
  constructor
  · intro i
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp [row,two_mul,add_comm]
  · rintro (_|⟨j,b⟩)
    · simp [row,hq]
    · simp [row]

def relabel (i j : I) : Col I ≃ Col I :=
  Equiv.optionCongr (Equiv.prodCongr (Equiv.swap i j) (Equiv.refl _))

omit [Fintype I] in
theorem label (k s : ℕ) (i j : I) (l : Col I) : row k s i l = row k s j (relabel i j l) := by
  rcases l with _|⟨l,b⟩
  · rfl
  change (if l = i then k else 0) = (if Equiv.swap i j l = j then k else 0)
  simp [← Equiv.eq_symm_apply]

omit [Fintype I] in
theorem match_full (k : ℕ) (i : I) : row k 0 i = keep (full i) k := by
  ext l
  rcases l with _|⟨l,b⟩
  · simp [row,keep,full]
  cases b <;> simp [row,keep,full]

omit [Fintype I] in
theorem match_sub (k s : ℕ) (i : I) (j : Col I) : row k 0 i j ≤ row k s i j := by
  rcases j with _|⟨l,b⟩
  · exact Nat.zero_le _
  exact le_rfl

theorem attain_bounds (D : Data k f s r B H δ) (hq : Fintype.card I*s = k) :
    let Q := row (I := I) k s
    let V := row (I := I) k 0
    Valid (2*k+s) k Q ∧ (∀ i j, V i j ≤ Q i j) ∧
    stableRead r f Q = (Fintype.card I : ℝ)*(2*f+s+δ) ∧
    (∑ i, rLP r f (Q i) (V i)) = (Fintype.card I : ℝ)*(2*(f : ℝ)+(s : ℝ)) ∧
    writeCost k f Q = (2*(Fintype.card I : ℝ)+1)*f := by
  have hp := valid hq
  have hrow (i : I) := pair_optima D (hp.1 i) (fun j =>
    (single_le_sum (fun t _ => Nat.zero_le (row k s t j)) (mem_univ i)).trans_eq (hp.2 j))
    (C := full i) (by simp [full]) (by
      intro j hj
      simp [full] at hj
      rcases hj with rfl|rfl <;> simp [row])
  refine ⟨hp,match_sub k s,?_,?_,?_⟩
  · simp only [stableRead,fun i => (hrow i).1,sum_const,card_univ,nsmul_eq_mul]
  · simp only [match_full,fun i => (hrow i).2,sum_const,card_univ,nsmul_eq_mul]
  · rw [write_eq hp]
    simp [Col,mul_comm]

end InfoTheory.PaperProofs.MdsConvertibleCodes.Separation

/-! Exceptional (8,5;3,2) row. Pooled retirement is at most one
whenever two size-two matched groups are present. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Separation
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {p u : J → ℕ} {b : ℝ} {h : J → ℝ}

set_option maxHeartbeats 700000 in
theorem tiny_bound (F : Feasible 3 1 p u b h) (hs : ∑ i, p i = 5) (hp : ∀ i, p i ≤ 2) :
    (16 : ℝ)/5 ≤ readCost 3 p u b h ∧ (u = p → (23 : ℝ)/7 ≤ readCost 3 p u b h) := by
  let A := univ.filter fun i => u i = 2
  let m (i : J) : ℝ := (min (u i) 1 : ℕ)
  let D := retired p u
  let e := 3-(3+D)*b-∑ i, m i*h i
  let g := 5-readCost 3 p u b h
  have he : 0 ≤ e := by
    have hc := F.c0
    norm_num at hc
    unfold e D m
    simp only [Nat.cast_min,Nat.cast_one]
    linarith only [hc]
  have hu (i : J) := (F.sub i).trans (hp i)
  have hsum : 2*A.card ≤ ∑ i, u i := by
    apply le_trans (b := ∑ i ∈ A, u i) _ (sum_le_sum_of_subset (subset_univ _))
    rw [sum_congr rfl (g := fun _ => 2) (fun i hi => (mem_filter.mp hi).2)]
    simp [A,mul_comm]
  have hD : D + ∑ i, (u i : ℝ) = 5 := by
    unfold D retired
    rw [sum_sub_distrib,sub_add_cancel,← Nat.cast_sum,hs]
    norm_num
  have hg : g = (∑ i ∈ A, h i)-e := by
    have hh : (∑ i ∈ A, h i) = ∑ i, ((u i : ℝ)*h i-m i*h i) := by
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rcases show u i = 0 ∨ u i = 1 ∨ u i = 2 by have := hu i; omega with hi|hi|hi <;>
        simp [hi,m] ; ring
    unfold g e D
    rw [read_loss,← Nat.cast_sum,hs,hh,sum_sub_distrib]
    norm_num
    ring
  have hh : ∑ i ∈ A, h i ≤ ∑ i, m i*h i := by
    refine le_trans (b := ∑ i ∈ A, m i*h i) ?_ (sum_le_univ_sum_of_nonneg
      fun i => mul_nonneg (Nat.cast_nonneg _) (F.box i).1)
    exact le_of_eq (sum_congr rfl fun i hi => by simp [m,(mem_filter.mp hi).2])
  have h₀ : g ≤ 3-(3+D)*b-2*e := by
    unfold e at hg ⊢
    linarith only [hg,hh]
  have h₁ (i : J) (hi : i ∈ A) : h i ≤ 2*b+D*b+e := by
    have t := singleton_cut F i
    have hi' := (mem_filter.mp hi).2
    norm_num [hi'] at t
    unfold e m
    simp only [Nat.cast_min,Nat.cast_one]
    linarith only [t]
  have hg' : g ≤ (A.card : ℝ) := by
    have ht := sum_le_sum (s := A) fun i _ => (F.box i).2
    rw [sum_const,nsmul_eq_mul,mul_one] at ht
    linarith only [hg,he,ht]
  by_cases ha : A.card ≤ 1
  · have ht : (A.card : ℝ) ≤ 1 := by exact_mod_cast ha
    unfold g at hg'
    exact ⟨by linarith only [ht,hg'], fun _ => by linarith only [ht,hg']⟩
  have hU : ∑ i, u i ≤ 5 := (sum_le_sum fun i _ => F.sub i).trans_eq hs
  have ha' : A.card = 2 := by omega
  have h₂ := sum_le_sum h₁
  rw [sum_const,ha',nsmul_eq_mul,Nat.cast_ofNat] at h₂
  have hd : D ≤ 1 := by
    have ht : (4 : ℝ) ≤ ∑ i, (u i : ℝ) := by exact_mod_cast (show 4 ≤ ∑ i, u i by omega)
    linarith only [ht,hD]
  unfold g at hg h₀
  constructor
  · linarith only [hg,h₀,h₂,he,mul_le_mul_of_nonneg_right hd F.base.1]
  intro ht
  have hd0 : D = 0 := by simp [D,ht]
  rw [hd0] at h₀ h₂
  linarith only [hg,h₀,h₂,he]

theorem tiny_pair (hs : ∑ i, p i = 5) (hp : ∀ i, p i ≤ 2)
    (C : Finset J) (hC : C.card = 2) (hc : ∀ i ∈ C, p i = 2) :
    rLP 3 1 p p = 23/7 ∧ rLP 3 1 p (keep C 2) = 16/5 ∧
      ∀ (K : Type) [Field K] [Fintype K], threshold 1 2 3 1 (keep C 2) < Fintype.card K →
        ∃ x : K, Good K 1 2 x ∧ ∃ R H,
          Realized x 3 1 1 10 3 (keep C 2) (keep C 9) R H := by
  have sub (i : J) : keep C 2 i ≤ p i := by
    unfold keep
    split
    · exact (hc i (by assumption)).ge
    · exact Nat.zero_le _
  have hD : retired p (keep C 2) = 1 := by
    rw [retired,sum_sub_distrib,← Nat.cast_sum,hs,keep_sum,hC]
    norm_num
  obtain ⟨_,_,F,h⟩ := pair (k := 2) (r := 3) (f := 1) (s := 1) (b := 3/7) (x := 6/7)
    (p := p) (fun _ => le_rfl) hs hC hc (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_,_,G,e⟩ := attain 3 1 (p := p) (fun _ => le_rfl)
  refine ⟨le_antisymm ((lp_le F).trans_eq (by rw [h]; norm_num))
    (((tiny_bound G hs hp).2 rfl).trans_eq e),?_⟩
  obtain ⟨_,rfl,F',h'⟩ := pair (k := 2) (r := 3) (f := 1) (s := 1) (b := 3/10) (x := 9/10)
    sub hs hC (fun i hi => by simp [keep,hi]) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hD]; norm_num) (by norm_num)
  obtain ⟨_,_,G',e'⟩ := attain 3 1 sub
  refine ⟨le_antisymm ((lp_le F').trans_eq (by rw [h',hD]; norm_num))
    ((tiny_bound G' hs hp).1.trans_eq e'),?_⟩
  intro K _ _ hq
  refine (realize_point K F' hp (a := 10) (z := 3) (y := keep C 9)
    (D := 1) (by simpa using hD) (by norm_num) ?_ hq).2.2
  intro i
  by_cases hi : i ∈ C <;> norm_num [keep,hi]

end InfoTheory.PaperProofs.MdsConvertibleCodes.Separation

/-! Unrestricted read optimality in the separation family with one
final parity forces two full groups, one retirement, and a floor. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Separation
open Finset

variable {I J N : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype N] [DecidableEq N] {q a k r : ℕ} {P U : I → J → ℕ}

theorem necessary (hk : 3 ≤ k) (hr : r+1 = 2*k) (hI : Fintype.card I = k)
    (C : ∀ i, Row N q a (2*k+1) r 1 (P i) (U i)) (hc : ∀ j, ∑ i, P i j = k)
    (he : readTotal C = 3*(k : ℝ)) :
    a ≤ (k-1)*(2*a/(k+1)) := by
  have D := parameters (s := 1) (f := 1) hk (by decide) le_rfl hr
  have ht (i : I) := retire D (C i).feasible (C i).total
    (fun j => (single_le_sum (fun t _ => Nat.zero_le (P t j)) (mem_univ i)).trans_eq (hc j))
  have hle (i : I) (_ : i ∈ univ) : (3 : ℝ) ≤ ∑ j, (C i).rate j := by
    have h := (ht i).1.trans_eq (C i).cost
    norm_num at h
    exact h
  have hsum : ∑ _i : I, (3 : ℝ) = readTotal C := by simp [he,hI,mul_comm]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have hi := ((sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ _)).symm
  obtain ⟨A,hA,hu,hD⟩ := (ht i).2 (by rw [(C i).cost,hi]; norm_num) rfl
  have hlarge (j : J) : U i j = 0 ∨ 1 < U i j := by
    rw [hu,keep]
    split <;> omega
  have hcharge : charge 1 (U i) = 2 := by
    rw [charge,hu]
    simp only [keep_min A (show 1 ≤ k by omega)]
    simp [keep,hA]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < A.card by omega)
  have eq : U i j = k := by simp [hu,keep,hj]
  have h := (C i).matched_floor (D := 1) (by simpa using hD) hlarge
    (by rw [hi,hcharge]; norm_num) j (by omega) (by omega)
  rw [hcharge,eq,show (1:ℕ)+1 = 2 from rfl,show r-k = k-1 by omega] at h
  omega

end InfoTheory.PaperProofs.MdsConvertibleCodes.Separation

/-! Balanced nonuniform residual downloads in the one-retirement optimum. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Separation
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {k a r : ℕ}
  {T : Finset (Packet (r+1) a)} {u : J → ℕ}

omit [DecidableEq J] in
theorem pair_load (hk : 3 ≤ k) (hr : r+1 = 2*k) (hu : ∀ i, u i ≤ k)
    (H : Balanced T (3*a)) (hf : a ≤ (k-1)*(2*a/(k+1))) (p : Pattern r 1 u) :
    (live (r := r) (D := 1) T p).card + (∑ j, ((p.val.1 j).card-min (p.val.1 j).card 1)*a) ≤
        (1+∑ j, (p.val.1 j).card)*a + 0 := by
  let c := fun j => (p.val.1 j).card
  let n := charge 1 c
  have hc : (∑ j, c j) ≤ n*k := by
    unfold n charge
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rcases eq_zero_or_pos (c j) with h|h
    · simp [h]
    rw [min_eq_right h,one_mul]
    exact (show c j ≤ u j by simpa [c] using card_le_univ (p.val.1 j)).trans (hu j)
  have he : (∑ j, (c j-min (c j) 1)*a) + n*a = (∑ j, c j)*a := by
    unfold n charge
    rw [← sum_mul,← add_mul,← sum_add_distrib]
    exact congrArg (·*a) (sum_congr rfl fun j _ => Nat.sub_add_cancel (min_le_left _ _))
  suffices h : (live (r := r) (D := 1) T p).card ≤ a+n*a by
    change (live (r := r) (D := 1) T p).card + (∑ j, (c j-min (c j) 1)*a) ≤ (1+∑ j, c j)*a+0
    rw [add_mul,one_mul]
    omega
  rw [live_card]
  change load T p.val.2 ≤ a+n*a
  rcases show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega with hn|hn|hn
  · have hh := load_le T p.val.2
    rw [p.property.2] at hh
    rw [hn,zero_mul] at hc
    rw [show ∑ j, (p.val.1 j).card = 0 from Nat.eq_zero_of_le_zero hc] at hh
    simpa [hn] using hh
  · let q := 2*a/(k+1)
    let t := 2*a%(k+1)
    have he' : (k+1)*q+t = 2*a := Nat.div_add_mod _ _
    have ht : t < r+1 := (Nat.mod_lt _ (Nat.succ_pos k)).trans_le (by omega)
    have hN : 3*a ≤ (r+1)*q+t := by
      have hq : a ≤ (k-1)*q := hf
      rw [show r+1 = (k-1)+(k+1) by omega,add_mul]
      omega
    have hh := load_upper H p.val.2 hN ht
    rw [hn,one_mul] at hc
    have hp : p.val.2.card ≤ k+1 := by
      rw [p.property.2,add_comm]
      exact Nat.add_le_add_right hc _
    rw [hn,one_mul]
    exact hh.trans (by have := Nat.mul_le_mul_right q hp; omega)
  · have hh : load T p.val.2 ≤ 3*a := (card_le_card inter_subset_right).trans_eq H.1
    have := Nat.mul_le_mul_right a hn
    omega

omit [DecidableEq J] in
theorem sufficient (K : Type) [Field K] [Fintype K] (hk : 3 ≤ k) (hr : r+1 = 2*k)
    (hu : ∀ i, u i ≤ k) (hn : charge 1 u = 2) (hf : a ≤ (k-1)*(2*a/(k+1)))
    (hq : threshold 1 k r 1 u < Fintype.card K) :
    ∃ x : K, Good K 1 k x ∧ ∃ T : Finset (Packet (r+1) a),
      Balanced T (3*a) ∧ VariableRealized x r 1 1 a u (fun _ => a) T := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  obtain ⟨x,hx⟩ := geometric K h₁
  obtain ⟨T,H⟩ := balanced (Nat.succ_pos r)
    (Nat.mul_le_mul_right a (show 3 ≤ r+1 by omega))
  refine ⟨x,hx,T,H,variable_realize hx hu (fun _ => le_rfl) h₂ T
    (pad := 0) ?_ (pair_load hk hr hu H hf)⟩
  rw [← sum_mul,H.1]
  unfold charge at hn
  rw [hn]
  omega

end InfoTheory.PaperProofs.MdsConvertibleCodes.Separation
