module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Promotion
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Avoid
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section

/-! From a real minimizer to a linear array over every sufficiently
large field, with exact accounting in field symbols. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {p u : J → ℕ}
  {r f a k D z : ℕ} {d : ℝ} {h : J → ℝ} {y : J → ℕ}

def retiredCount (p u : J → ℕ) := ∑ j, (p j - u j)

omit [DecidableEq J] in
theorem retired_nat (hu : ∀ j, u j ≤ p j) : retired p u = retiredCount p u := by
  unfold retired retiredCount
  rw [Nat.cast_sum]
  exact sum_congr rfl fun j _ => (Nat.cast_sub (hu j)).symm

private theorem scale_nonneg {x : ℚ} (hx : 0 ≤ (x : ℝ)) (ha : x.den ∣ a) :
    ∃ b : ℕ, (x : ℝ)*a = b := by
  obtain ⟨t,rfl⟩ := ha
  have hn := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hx)
  refine ⟨x.num.toNat*t,?_⟩
  have hd : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  rw [Rat.cast_def,Nat.cast_mul,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ hd]
  exact congrArg (· * (t : ℝ)) (by exact_mod_cast (Int.toNat_of_nonneg hn).symm)

omit [DecidableEq J] in
theorem common_denominator (d : ℚ) (h : J → ℚ)
    (hd : 0 ≤ (d : ℝ)) (hh : ∀ j, 0 ≤ (h j : ℝ)) :
    ∃ a z : ℕ, ∃ y : J → ℕ, 0 < a ∧ (d : ℝ)*a = z ∧ ∀ j, (h j : ℝ)*a = y j := by
  let a := d.den * ∏ j, (h j).den
  have ha : 0 < a := Nat.mul_pos d.den_pos (prod_pos fun j _ => (h j).den_pos)
  obtain ⟨z,hz⟩ := scale_nonneg hd (dvd_mul_right d.den (∏ j, (h j).den))
  choose y hy using fun j => scale_nonneg (hh j) (show (h j).den ∣ a from
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => (h i).den) (mem_univ j)) _)
  exact ⟨a,z,y,ha,hz,hy⟩

def readSymbols (r D a z : ℕ) (u y : J → ℕ) :=
  (r+D)*(a-z) + ∑ j, u j*(a-y j)

omit [DecidableEq J] in
theorem read_symbols (F : Integral r f D a z u y) (hD : retired p u = D)
    (hz : d * a = z) (hy : ∀ j, h j * a = y j) :
    readCost r p u d h * a = readSymbols r D a z u y := by
  unfold readCost readSymbols
  rw [hD,add_mul,mul_assoc,sub_mul,one_mul,hz,sum_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_add,Nat.cast_sub F.residual,Nat.cast_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rw [mul_assoc,sub_mul,one_mul,hy,Nat.cast_mul,Nat.cast_sub (F.hidden j)]

/-- Every common denominator is usable. The field bound is independent of it. -/
theorem realize_point (K : Type) [Field K] [Fintype K] (F : Feasible r f p u d h)
    (hp : ∀ j, p j ≤ k) (hD : retired p u = D) (hz : d * a = z) (hy : ∀ j, h j * a = y j)
    (hq : threshold f k r D u < Fintype.card K) :
    Integral r f D a z u y ∧ readCost r p u d h * a = readSymbols r D a z u y ∧
      ∃ x : K, Good K f k x ∧ ∃ R H, Realized x r f D a z u y R H := by
  have I := integral F hD hz hy
  exact ⟨I,read_symbols I hD hz hy,linear_row K (fun j => (F.sub j).trans (hp j)) I hq⟩

theorem optimum_data (r f : ℕ) (hu : ∀ j, u j ≤ p j) :
    ∃ a z : ℕ, ∃ y : J → ℕ, 0 < a ∧ Integral r f (retiredCount p u) a z u y ∧
      rLP r f p u * a = readSymbols r (retiredCount p u) a z u y := by
  obtain ⟨d,h,H,he⟩ := rational_optimum r f hu
  obtain ⟨a,z,y,ha,hz,hy⟩ := common_denominator d h H.base.1 (fun j => (H.box j).1)
  have I := integral H (retired_nat hu) hz hy
  exact ⟨a,z,y,ha,I,by rw [← he]; exact read_symbols I (retired_nat hu) hz hy⟩

theorem optimum_row (r f : ℕ) (hu : ∀ j, u j ≤ p j) (hp : ∀ j, p j ≤ k) :
    ∃ a z : ℕ, ∃ y : J → ℕ, 0 < a ∧ Integral r f (retiredCount p u) a z u y ∧
      rLP r f p u * a = readSymbols r (retiredCount p u) a z u y ∧
      ∀ (K : Type) [Field K] [Fintype K], threshold f k r (retiredCount p u) u < Fintype.card K →
        ∃ x : K, Good K f k x ∧ ∃ R H, Realized x r f (retiredCount p u) a z u y R H := by
  obtain ⟨a,z,y,ha,I,h⟩ := optimum_data r f hu
  exact ⟨a,z,y,ha,I,h,fun K _ _ => linear_row K (fun j => (hu j).trans (hp j)) I⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Rows can reorder their matched groups independently. The same
linear forms work because all the remaining messages are pooled. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
  {p u w v : J → ℕ} {r f k : ℕ}

theorem values_relabel (r f : ℕ) (e : J ≃ J)
    (hsize : ∑ j, w j = ∑ j, p j) (he : ∀ j, v j = u (e j)) (hv : ∀ j, v j ≤ w j) :
    values r f p u ⊆ values r f w v := by
  rintro _ ⟨d,h,H,rfl⟩
  have hD : retired w v = retired p u := by
    unfold retired
    simp only [sum_sub_distrib,← Nat.cast_sum,hsize,Fintype.sum_equiv e _ _ he]
  have hs (T : Finset J) (j : J) : j ∈ T ↔ e j ∈ T.image e := by simp
  refine ⟨d,fun j => h (e j),⟨hv,H.base,fun j => H.box _,?_,?_⟩,?_⟩
  · rw [hD, Fintype.sum_equiv e _ (fun j => (min (u j) f : ℕ)*h j)
      (fun j => by rw [he])]
    exact H.c0
  · intro T c hc hT
    let c' (j : J) := c (e.symm j)
    have hcard : ∑ j ∈ T, c j = ∑ j ∈ T.image e, c' j :=
      sum_equiv e (hs T) (fun j _ => by simp [c'])
    have hcut := H.me (T.image e) c' (by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      simpa [c'] using (hc l hl).trans_eq (he l)) (hcard.symm.trans_le hT)
    refine le_trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)) hcut
    · exact sum_equiv e (hs T) fun j _ => by simp [c']
    · exact sum_equiv e (fun j => by simp) fun j _ => by rw [he]
  · unfold readCost
    rw [hD]
    exact congrArg (_ + ·) (Fintype.sum_equiv e _ _ fun j => by rw [he])

theorem lp_relabel (r f : ℕ) (e : J ≃ J)
    (hsize : ∑ j, w j = ∑ j, p j) (he : ∀ j, v j = u (e j))
    (hv : ∀ j, v j ≤ w j) (hu : ∀ j, u j ≤ p j) :
    rLP r f w v = rLP r f p u := by
  apply congrArg sInf
  exact Set.Subset.antisymm
    (values_relabel r f e.symm hsize.symm (fun j => by rw [he,e.apply_symm_apply]) hu)
    (values_relabel r f e hsize he hv)

/-- A single pair of encoders suffices. For stripe i, send its matched
groups to the canonical positions by e i, all unmatched symbols to
the D*a block. The slots and the read forms do not depend on i. -/
theorem uniform_rows (r f : ℕ) (hu : ∀ j, u j ≤ p j) (hp : ∀ j, p j ≤ k)
    (P U : I → J → ℕ) (hU : ∀ i j, U i j ≤ P i j)
    (hsize : ∀ i, ∑ j, P i j = ∑ j, p j)
    (e : I → J ≃ J) (he : ∀ i j, U i j = u (e i j)) :
    ∃ a z : ℕ, ∃ y : J → ℕ, 0 < a ∧ Integral r f (retiredCount p u) a z u y ∧
      (∑ i, rLP r f (P i) (U i)) * a =
        (Fintype.card I : ℝ) * readSymbols r (retiredCount p u) a z u y ∧
      ∀ (K : Type) [Field K] [Fintype K], threshold f k r (retiredCount p u) u < Fintype.card K →
        ∃ x : K, Good K f k x ∧ ∃ R H, Realized x r f (retiredCount p u) a z u y R H := by
  obtain ⟨a,z,y,ha,h,hcost,hcode⟩ := optimum_row r f hu hp
  refine ⟨a,z,y,ha,h,?_,hcode⟩
  have hr (i : I) := lp_relabel r f (e i) (hsize i) (he i) (hU i) hu
  simp only [hr,sum_const,card_univ,nsmul_eq_mul,mul_assoc,hcost]

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Affine perturbation replacing the vertex argument. Scale all
deficits by l, compensating in one partial group. As long as that
group stays below the base deficit it can be deleted from any ME set
without weakening the resulting bound. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {p u : J → ℕ}
  {r f k : ℕ} {d : ℝ} {h : J → ℝ}

theorem zero_empty (H : Feasible r f p u d h) :
    ∃ g, Feasible r f p u d g ∧ readCost r p u d g = readCost r p u d h ∧
      (∀ j, u j = 0 → g j = 0) ∧ (∀ j, u j ≠ 0 → g j = h j) := by
  let g (j : J) := if u j = 0 then 0 else h j
  have hg (j : J) : g j ≤ h j := by
    unfold g
    split
    · exact (H.box j).1
    · exact le_rfl
  have hm (j : J) : (min (u j) f : ℕ)*g j ≤ (min (u j) f : ℕ)*h j :=
    mul_le_mul_of_nonneg_left (hg j) (Nat.cast_nonneg _)
  refine ⟨g,⟨H.sub,H.base,?_,?_,?_⟩,?_,fun j hj => by simp [g,hj],
    fun j hj => by simp [g,hj]⟩
  · intro j
    unfold g
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact H.box j
  · exact (add_le_add le_rfl (sum_le_sum fun j _ => hm j)).trans H.c0
  · intro T c hc hs
    exact (add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hg j) le_rfl) (Nat.cast_nonneg _))
      (sum_le_sum fun j _ => hm j)).trans (H.me T c hc hs)
  · unfold readCost
    refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
    by_cases hj : u j = 0 <;> simp [g,hj]

private theorem skip_group {j : J} {g : J → ℝ} {a : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hja : g j ≤ a)
    (H : ∀ T : Finset J, j ∉ T → ∀ c : J → ℕ, (∀ i ∈ T, c i ≤ u i) → (∑ i ∈ T, c i) ≤ r →
      (∑ i ∈ T, (c i : ℝ)*(g i-a)) + (∑ i ∈ Tᶜ, (min (u i) f : ℕ)*g i) ≤ r*(1-a))
    (T : Finset J) (c : J → ℕ) (hc : ∀ i ∈ T, c i ≤ u i) (hs : (∑ i ∈ T, c i) ≤ r) :
    (∑ i ∈ T, (c i : ℝ)*(g i-a)) + (∑ i ∈ Tᶜ, (min (u i) f : ℕ)*g i) ≤ r*(1-a) := by
  by_cases hj : j ∈ T
  · refine le_trans (add_le_add ?_ ?_) (H (T.erase j) (notMem_erase _ _) c
      (fun i hi => hc i (mem_erase.mp hi).2)
      ((sum_le_sum_of_subset (erase_subset _ _)).trans hs))
    · rw [← sum_erase_add _ _ hj]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) (sub_nonpos.mpr hja))
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (hg i)
      exact fun i hi => mem_compl.mpr fun h => mem_compl.mp hi (mem_erase.mp h).2
  · exact H T hj c hc hs

def tilt (h : J → ℝ) (j : J) (l b : ℝ) (i : J) :=
  l*h i + if i = j then b else 0

omit [Fintype J] in
private theorem tilt_sum (h w : J → ℝ) (j : J) (l b : ℝ) (s : Finset J) (hj : j ∈ s) :
    (∑ i ∈ s, w i * tilt h j l b i) = l*(∑ i ∈ s, w i*h i) + w j*b := by
  unfold tilt
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',hj,↓reduceIte]
  rw [mul_sum]
  exact congrArg (· + w j*b) (sum_congr rfl fun _ _ => by ring)

theorem tilt_feasible (H : Feasible r f p u d h) (hr : 0 < r) {j : J} (hj : f ≤ u j)
    {l b : ℝ} (hl : 0 ≤ l) (hb : f*b = (1-l)*r)
    (h₀ : 0 ≤ l*h j+b) (h₁ : l*h j+b ≤ l*d)
    (hother : ∀ i, i ≠ j → l*h i ≤ 1 ∨ h i ≤ d) :
    Feasible r f p u (l*d) (tilt h j l b) := by
  have hld := mul_nonneg hl H.base.1
  have ht (i : J) : 0 ≤ tilt h j l b i := by
    by_cases hi : i = j
    · simpa [tilt,hi] using h₀
    · simpa [tilt,hi] using mul_nonneg hl (H.box i).1
  have hc : ((r : ℝ)+retired p u)*(l*d) +
      (∑ i, (min (u i) f : ℕ)*tilt h j l b i) ≤ r := by
    rw [tilt_sum _ (fun i => (min (u i) f : ℕ)) j _ _ _ (mem_univ _),min_eq_right hj]
    linarith only [hb,mul_le_mul_of_nonneg_left H.c0 hl]
  have hd : l*d ≤ 1 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : 0 < (r : ℝ))
    have hs := sum_nonneg (s := univ) fun i _ =>
      mul_nonneg (Nat.cast_nonneg (min (u i) f) : 0 ≤ ((min (u i) f : ℕ) : ℝ)) (ht i)
    linarith only [hc,hs,mul_nonneg (retired_nonneg H.sub) hld]
  have hja : tilt h j l b j ≤ l*d := by simpa [tilt] using h₁
  refine ⟨H.sub,⟨hld,hd⟩,fun i => ⟨ht i,?_⟩,hc,skip_group ht hja ?_⟩
  · by_cases hi : i = j
    · subst i; exact hja.trans hd
    simp only [tilt,hi,↓reduceIte,add_zero]
    rcases hother i hi with h' | h'
    · exact h'
    · exact (mul_le_mul_of_nonneg_left h' hl).trans hd
  · intro T hjT c hT hs
    have he : (∑ i ∈ T, (c i : ℝ)*(tilt h j l b i-l*d)) =
        l*(∑ i ∈ T, (c i : ℝ)*(h i-d)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hn : i ≠ j := fun h => hjT (h ▸ hi)
      simp only [tilt,hn,↓reduceIte,add_zero]
      ring
    rw [he,tilt_sum _ (fun i => (min (u i) f : ℕ)) j _ _ _ (mem_compl.mpr hjT),
      min_eq_right hj]
    linarith only [hb,mul_le_mul_of_nonneg_left (H.me T c hT hs) hl]

omit [DecidableEq J] in
theorem read_loss (r : ℕ) (p u : J → ℕ) (d : ℝ) (h : J → ℝ) :
    readCost r p u d h = r + (∑ j, (p j : ℝ)) -
      (((r : ℝ) + retired p u)*d + ∑ i, (u i : ℝ)*h i) := by
  simp only [readCost,retired,sum_sub_distrib,mul_sub,mul_one]
  ring

theorem tilt_cost (r : ℕ) (p u : J → ℕ) (d : ℝ) (h : J → ℝ) (j : J) (l b : ℝ) :
    readCost r p u (l*d) (tilt h j l ((1-l)*b)) = readCost r p u d h +
      (1-l)*(((r : ℝ) + retired p u)*d + (∑ i, (u i : ℝ)*h i) - u j*b) := by
  rw [read_loss,read_loss,tilt_sum _ (fun i => (u i : ℝ)) j _ _ _ (mem_univ _)]
  ring

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Move to a boundary without assuming strict complementarity,
existence of a specially chosen vertex or common partial sizes. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {p u : J → ℕ}
  {r f k : ℕ} {d : ℝ} {h : J → ℝ}

private theorem increase_scale {b y x : ℝ} (hy : 0 < y) (hb : y < b) (hx : x ≤ 1) :
    ∃ l : ℝ, 1 ≤ l ∧ 0 ≤ l*y+(1-l)*b ∧ l*x ≤ 1 ∧ (l*y+(1-l)*b = 0 ∨ l*x = 1) := by
  let a := b/(b-y)
  have hp := sub_pos.mpr hb
  have ha : 1 ≤ a := (one_le_div hp).mpr (sub_le_self _ hy.le)
  have he : a*(b-y) = b := div_mul_cancel₀ _ hp.ne'
  rcases le_or_gt (a*x) 1 with h | h
  · exact ⟨a,ha,by linarith only [he],h,Or.inl (by linarith only [he])⟩
  have hx' : 0 < x := pos_of_mul_pos_right (zero_lt_one.trans h) (zero_le_one.trans ha)
  have hl : 1/x ≤ a := (div_le_iff₀ hx').mpr h.le
  have he' := one_div_mul_cancel hx'.ne'
  exact ⟨1/x,(one_le_div hx').mpr hx,by
    linarith only [he,mul_le_mul_of_nonneg_right hl hp.le],he'.le,Or.inr he'⟩

/-- A partial group hits the promotion or retirement boundary,
or all full groups have reached deficit one simultaneously. -/
theorem pivot (H : Feasible r f p u d h) (hr : 0 < r) (hf : 0 < f) {j : J}
    (hj : f ≤ u j) (hjk : u j < k) (hpos : 0 < h j) (hlo : h j < d)
    (hother : ∀ i, u i ≠ k → h i ≤ d)
    (heq : ∀ i t, u i = k → u t = k → h i = h t) :
    ∃ a g, Feasible r f p u a g ∧ readCost r p u a g ≤ readCost r p u d h ∧
      (a ≤ g j ∨ g j = 0 ∨ ∀ i, u i = k → g i = 1) := by
  let b := (r : ℝ)/f
  have hf' := (Nat.cast_pos.mpr hf : 0 < (f : ℝ))
  have hr' := (Nat.cast_pos.mpr hr : 0 < (r : ℝ))
  have hb : 0 < b := div_pos hr' hf'
  have hb' (l : ℝ) : (f : ℝ)*((1-l)*b) = (1-l)*r := by
    rw [mul_left_comm,mul_div_cancel₀ _ hf'.ne']
  let S := ((r : ℝ)+retired p u)*d + (∑ i, (u i : ℝ)*h i) - u j*b
  rcases le_total S 0 with hs | hs
  · let l := b/(b+(d-h j))
    have hp := add_pos hb (sub_pos.mpr hlo)
    have hl : 0 ≤ l := (div_pos hb hp).le
    have hl' : l ≤ 1 := (div_le_one hp).mpr (le_add_of_nonneg_right (sub_nonneg.mpr hlo.le))
    have he : l*h j+(1-l)*b = l*d := by
      have hmul : l*(b+(d-h j)) = b := div_mul_cancel₀ _ hp.ne'
      linarith only [hmul]
    have hF := tilt_feasible H hr hj hl (hb' l)
      (he.symm ▸ mul_nonneg hl H.base.1) he.le (fun i _ => Or.inl
        ((mul_le_of_le_one_left (H.box i).1 hl').trans (H.box i).2))
    refine ⟨_,_,hF,?_,Or.inl ?_⟩
    · rw [tilt_cost]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl') hs)
    · simp [tilt,he]
  have hbj : h j < b := by
    have hw := single_le_sum (f := fun i => ((min (u i) f : ℕ) : ℝ)*h i)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (H.box i).1) (mem_univ j)
    rw [min_eq_right hj] at hw
    have hv := add_pos_of_pos_of_nonneg hr' (retired_nonneg H.sub)
    apply (lt_div_iff₀ hf').mpr
    linarith only [hw,H.c0,mul_pos hv (hpos.trans hlo)]
  have hx : ∃ x : ℝ, x ≤ 1 ∧ ∀ i, u i = k → h i = x := by
    by_cases hx : ∃ i, u i = k
    · obtain ⟨i,hi⟩ := hx
      exact ⟨h i,(H.box i).2,fun t ht => heq t i ht hi⟩
    exact ⟨0,zero_le_one,fun i hi => False.elim (hx ⟨i,hi⟩)⟩
  obtain ⟨x,hx,hex⟩ := hx
  obtain ⟨l,hl,hn,hx',he⟩ := increase_scale hpos hbj hx
  have hl' := zero_le_one.trans hl
  have h₁ : l*h j+(1-l)*b ≤ l*d :=
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hb.le)).trans
      (mul_le_mul_of_nonneg_left hlo.le hl')
  have hF := tilt_feasible H hr hj hl' (hb' l) hn h₁ (fun i _ => by
    by_cases hi : u i = k
    · exact Or.inl (by rwa [hex i hi])
    exact Or.inr (hother i hi))
  refine ⟨_,_,hF,?_,Or.inr ?_⟩
  · rw [tilt_cost]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hs)
  · rcases he with h0 | he'
    · left; simpa [tilt] using h0
    right
    intro i hi
    have hne : i ≠ j := fun he => hjk.ne (he ▸ hi)
    simp [tilt,hne,hex i hi,he']

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Average over any finite family of feasible deficits with a common
base deficit. In particular the equal-sized groups may be symmetrized. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J I : Type} [Fintype J] [DecidableEq J] {p u : J → ℕ}
  {r f k : ℕ} {d : ℝ} {h : J → ℝ}

def groupMean (S : Finset I) (g : I → J → ℝ) (j : J) :=
  (∑ i ∈ S, g i j) / S.card

omit [Fintype J] [DecidableEq J] in
private theorem weighted_mean (S : Finset I) (g : I → J → ℝ) (T : Finset J)
    (w : J → ℝ) :
    ∑ j ∈ T, w j * groupMean S g j =
      (∑ i ∈ S, ∑ j ∈ T, w j * g i j) / S.card := by
  unfold groupMean
  simp only [← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]

theorem feasible_mean (S : Finset I) (hS : S.Nonempty) (g : I → J → ℝ)
    (hg : ∀ i ∈ S, Feasible r f p u d (g i))
    (cst : ∀ i ∈ S, readCost r p u d (g i) = readCost r p u d h) :
    Feasible r f p u d (groupMean S g) ∧
      readCost r p u d (groupMean S g) = readCost r p u d h := by
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  obtain ⟨i,hi⟩ := hS
  refine ⟨⟨(hg i hi).sub,(hg i hi).base,?_,?_,?_⟩,?_⟩
  · intro j
    refine ⟨div_nonneg (sum_nonneg fun i hi => ((hg i hi).box j).1) hpos.le,
      (div_le_one hpos).mpr ?_⟩
    simpa using (sum_le_sum (s := S) (fun i hi => ((hg i hi).box j).2))
  · have H := sum_le_sum (s := S) (fun i hi => (hg i hi).c0)
    rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at H
    rw [weighted_mean,← le_sub_iff_add_le',div_le_iff₀ hpos]
    linarith only [H]
  · intro T c hc hs
    have H := sum_le_sum (s := S) (fun i hi => (hg i hi).me T c hc hs)
    simp only [mul_sub,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at H ⊢
    rw [weighted_mean,weighted_mean]
    generalize (∑ i ∈ S, ∑ j ∈ T, (c j : ℝ) * g i j) = X at *
    generalize (∑ i ∈ S, ∑ j ∈ Tᶜ, (min (u j) f : ℕ) * g i j) = Y at *
    field_simp
    linarith only [H]
  · have H := sum_congr (s₁ := S) rfl cst
    unfold readCost at H ⊢
    simp only [mul_sub,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at H ⊢
    rw [weighted_mean]
    generalize (∑ i ∈ S, ∑ j, (u j : ℝ)*g i j) = X at *
    field_simp
    linarith only [H]

theorem relabel_fixed (H : Feasible r f p u d h) (e : Equiv.Perm J) (he : ∀ j, u j = u (e j)) :
    Feasible r f p u d (fun j => h (e j)) ∧
    readCost r p u d (fun j => h (e j)) = readCost r p u d h := by
  have hs (T : Finset J) (j : J) : j ∈ T ↔ e j ∈ T.image e := by simp
  refine ⟨⟨H.sub,H.base,fun j => H.box _,?_,?_⟩,?_⟩
  · rw [Fintype.sum_equiv e _ (fun j => (min (u j) f : ℕ)*h j)
      (fun j => by rw [he j])]
    exact H.c0
  · intro T c hc hT
    let c' (j : J) := c (e.symm j)
    have hcard : ∑ j ∈ T, c j = ∑ j ∈ T.image e, c' j :=
      sum_equiv e (hs T) (fun j _ => by simp [c'])
    have hcut := H.me (T.image e) c' (by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      simpa [c'] using (hc l hl).trans_eq (he l)) (hcard.symm.trans_le hT)
    refine le_trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)) hcut
    · exact sum_equiv e (hs T) fun j _ => by simp [c']
    · exact sum_equiv e (fun j => by simp) fun j _ => by rw [he j]
  · unfold readCost
    exact congrArg (_ + ·) (Fintype.sum_equiv e _ _ fun j => by rw [he j])

theorem symmetrize (H : Feasible r f p u d h) (k : ℕ) :
    ∃ g, Feasible r f p u d g ∧ readCost r p u d g = readCost r p u d h ∧
      (∀ j, u j ≠ k → g j = h j) ∧ (∀ i j, u i = k → u j = k → g i = g j) := by
  classical
  let S := (univ : Finset (Equiv.Perm J)).filter fun e => ∀ j, u j ≠ k → e j = j
  have hS : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,fun j _ => rfl⟩⟩
  have he (e : Equiv.Perm J) (he : e ∈ S) (j : J) : u j = u (e j) := by
    by_cases hj : u j = k
    · by_cases h' : u (e j) = k
      · exact hj.trans h'.symm
      have hh := e.injective ((mem_filter.mp he).2 _ h')
      rw [hh]
    rw [(mem_filter.mp he).2 j hj]
  obtain ⟨hf,hc⟩ := feasible_mean (h := h) S hS (fun e j => h (e j))
    (fun e h' => (relabel_fixed H e (he e h')).1)
    (fun e h' => (relabel_fixed H e (he e h')).2)
  refine ⟨_,hf,hc,?_,?_⟩
  · intro j hj
    unfold groupMean
    rw [sum_congr rfl (g := fun _ => h j)
      (fun e (he : e ∈ S) => by change h (e j) = h j; rw [(mem_filter.mp he).2 j hj]),sum_const,nsmul_eq_mul,mul_comm]
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne')
  · intro i j hi hj
    let σ (e : Equiv.Perm J) := (Equiv.swap i j).trans e
    have hm (e : Equiv.Perm J) (he : e ∈ S) : σ e ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,fun v hv => ?_⟩
      have hvi : v ≠ i := fun h => hv (h ▸ hi)
      have hvj : v ≠ j := fun h => hv (h ▸ hj)
      simp only [σ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hvi hvj,
        (mem_filter.mp he).2 v hv]
    have hinv (e : Equiv.Perm J) (_ : e ∈ S) : σ (σ e) = e := by ext; simp [σ]
    unfold groupMean
    exact congrArg (· / (S.card : ℝ)) (sum_bij' (fun e _ => σ e) (fun e _ => σ e)
      hm hm hinv hinv (fun e _ => by simp [σ]))

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Direct two-group stability. A single slack-adjusted change of
deficits replaces vertex selection and the integer increment argument. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

private theorem balance {a b c r f x y d : ℝ}
    (ha : f < a) (hf : 0 < f) (hr : 0 < r) (hc : 0 ≤ c)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : 0 ≤ y) (hyd : y ≤ d) (hd : d ≤ 1)
    (h₀ : (r+c)*d + f*(x+y) ≤ r)
    (h₁ : (r-min r a)*d + min r a*x + f*y ≤ r) :
    ∃ X D, X ∈ Set.Icc (0 : ℝ) 1 ∧ D ∈ Set.Icc (0 : ℝ) 1 ∧ y ≤ D ∧
      r*D + f*(X+y) = r ∧ (r-min r a)*D + min r a*X + f*y ≤ r ∧
      (r+c)*d+a*x+b*y ≤ r*D+a*X+(b+c)*y := by
  let L := r-((r+c)*d+f*(x+y))
  have hL : 0 ≤ L := sub_nonneg.mpr h₀
  have hcy := mul_nonneg hc hy
  have haf := sub_pos.mpr ha
  let X := if r ≤ a then x else max 0 (x-(L+c*y)/(a-f))
  have hX : X ∈ Set.Icc (0 : ℝ) x := by
    unfold X
    split
    · exact ⟨hx.1,le_rfl⟩
    exact ⟨le_max_left _ _,max_le hx.1 (sub_le_self _ (div_nonneg (add_nonneg hL hcy) haf.le))⟩
  let D := (r-f*(X+y))/r
  have he : r*D+f*(X+y) = r := by unfold D; rw [mul_div_cancel₀ _ hr.ne']; ring
  have hD : d ≤ D := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [he,h₀,mul_nonneg hc (hy.trans hyd),mul_le_mul_of_nonneg_left hX.2 hf.le]
  have hD' : D ≤ 1 := (div_le_one hr).mpr
    (sub_le_self _ (mul_nonneg hf.le (add_nonneg hX.1 hy)))
  refine ⟨X,D,⟨hX.1,hX.2.trans hx.2⟩,⟨hy.trans (hyd.trans hD),hD'⟩,hyd.trans hD,he,?_,?_⟩
  · rcases le_or_gt r a with hh | hh
    · rw [min_eq_left hh] at h₁ ⊢
      simp only [X,ite_eq_left hh] at he ⊢
      linarith only [h₁]
    rw [min_eq_right hh.le] at h₁ ⊢
    suffices hs : (r*(a-f)+a*f)*X ≤ a*(r-f*y) by
      apply le_of_mul_le_mul_left _ hr
      linarith only [hs,congrArg (a*·) he,congrArg (r*·) he]
    have ha' := hf.trans ha
    have hp : 0 ≤ r*(a-f)+a*f :=
      add_nonneg (mul_nonneg hr.le (sub_nonneg.mpr ha.le)) (mul_nonneg ha'.le hf.le)
    have hfy : f*y ≤ r := by
      linarith only [h₀,mul_nonneg (add_nonneg hr.le hc)
        (hy.trans hyd),mul_nonneg hf.le hx.1]
    have hw : (r*(a-f)+a*f)*x-a*(r-f*y) ≤ r*(L+c*y) := by
      by_cases hsmall : a*y ≤ r-a
      · linarith only [mul_le_mul_of_nonneg_left hx.2 hp,mul_le_mul_of_nonneg_left hsmall hf.le,
          mul_nonneg hr.le (add_nonneg hL hcy)]
      have hl : (r-a)*d ≤ r*y :=
        ((mul_le_of_le_one_right (sub_nonneg.mpr hh.le) hd).trans (le_of_not_ge hsmall)).trans
          (mul_le_mul_of_nonneg_right hh.le hy)
      have hL' : L = r-((r+c)*d+f*(x+y)) := rfl
      linarith only [mul_le_mul_of_nonneg_left h₁ hr.le,
        congrArg ((r-a)*·) hL',mul_le_mul_of_nonneg_left hl hc,mul_nonneg ha'.le hL]
    unfold X
    rw [ite_eq_right hh.not_ge,mul_max_of_nonneg _ _ hp,mul_zero]
    refine max_le (mul_nonneg ha'.le (sub_nonneg.mpr hfy)) ?_
    have heq := mul_div_cancel₀ (L+c*y) haf.ne'
    have hfrac := div_nonneg (add_nonneg hL hcy) haf.le
    linarith only [hw,congrArg (r*·) heq,mul_nonneg (mul_nonneg ha'.le hf.le) hfrac]
  · have hdiff : (a-f)*(x-X) ≤ L+c*y := by
      rcases le_or_gt r a with hh | hh
      · simpa [X,hh] using add_nonneg hL hcy
      have hX' : x-X ≤ (L+c*y)/(a-f) := by
        unfold X
        rw [ite_eq_right hh.not_ge]
        exact sub_le_comm.mp (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_left hX' haf.le).trans_eq (mul_div_cancel₀ _ haf.ne')
    unfold L at hdiff
    linarith only [he,hdiff]

end InfoTheory.PaperProofs.MdsConvertibleCodes
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset
variable {J : Type} [Fintype J] [DecidableEq J] {p u : J → ℕ}
  {r f : ℕ} {d : ℝ} {h : J → ℝ}

private theorem no_high (F : Feasible r f p u d h) (hr : 0 < r)
    (hl : ∀ i, f < u i → h i ≤ d) : rLP r f p p ≤ readCost r p u d h := by
  let g (i : J) := if f < u i then h i else 0
  have hg (i : J) : 0 ≤ g i := by unfold g; split; exact (F.box i).1; exact le_rfl
  have hg' (i : J) : g i ≤ d := by unfold g; split; exact hl i ‹_›; exact F.base.1
  let P := ∑ i, ((min (p i) f : ℕ) : ℝ)*g i
  let Q := ∑ i, ((min (u i) f : ℕ) : ℝ)*h i
  have hP : 0 ≤ P := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hg i)
  have hQ : P ≤ Q := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f < u i
    · rw [min_eq_right hi.le,min_eq_right (hi.le.trans (F.sub i))]
      simp [g,hi]
    simp only [g,ite_eq_right hi,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (F.box i).1
  have hgain : (∑ i, (u i : ℝ)*h i) - Q ≤ (∑ i, (p i : ℝ)*g i) - P := by
    unfold Q P
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f < u i
    · rw [min_eq_right hi.le,min_eq_right (hi.le.trans (F.sub i))]
      simp only [g,ite_eq_left hi]
      exact sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (F.sub i)) (F.box i).1) le_rfl
    simp [g,hi,min_eq_left (le_of_not_gt hi)]
  let D := ((r : ℝ)-P)/r
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have he : (r : ℝ)*D = r-P := mul_div_cancel₀ _ hr'.ne'
  have hD : d ≤ D := by
    apply le_of_mul_le_mul_left _ hr'
    unfold Q at hQ
    linarith only [F.c0,hQ,he,mul_nonneg (retired_nonneg F.sub) F.base.1]
  have G : Feasible r f p p D g := by
    refine ⟨fun _ => le_rfl,⟨F.base.1.trans hD,
      (div_le_one hr').mpr (sub_le_self _ hP)⟩,fun i => ⟨hg i,(hg' i).trans F.base.2⟩,?_,?_⟩
    · rw [retired_self,add_zero,he]
      unfold P
      exact le_of_eq (sub_add_cancel _ _)
    intro T c _ _
    have ha : (∑ i ∈ T, (c i : ℝ)*(g i-D)) ≤ 0 :=
      sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (sub_nonpos.mpr ((hg' i).trans hD))
    have hb : (∑ i ∈ Tᶜ, ((min (p i) f : ℕ) : ℝ)*g i) ≤ P :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (hg i)
    linarith only [ha,hb,he]
  refine (lp_le G).trans ?_
  rw [read_loss,read_loss,retired_self,add_zero,he]
  unfold Q at hgain
  linarith only [hgain,F.c0]

theorem single_high (j : J) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1)
    (hlo : ∀ i, i ≠ j → h i ≤ d)
    (h₀ : (r : ℝ)*d + (∑ i, (min (p i) f : ℕ)*h i) ≤ r)
    (h₁ : ((min r (p j) : ℕ) : ℝ)*(h j-d) +
      (∑ i ∈ univ.erase j, (min (p i) f : ℕ)*h i) ≤ (r : ℝ)*(1-d)) :
    Feasible r f p p d h := by
  refine ⟨fun _ => le_rfl,hd,hh,by simpa using h₀,?_⟩
  intro T c hc hs
  have hmain (i : J) (hi : i ≠ j) : (c i : ℝ)*(h i-d) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (hlo i hi))
  have hnonneg (i : J) : 0 ≤ (min (p i) f : ℕ)*h i :=
    mul_nonneg (Nat.cast_nonneg _) (hh i).1
  by_cases hact : j ∈ T ∧ d ≤ h j
  · obtain ⟨hj,hdy⟩ := hact
    refine le_trans (add_le_add ?_ ?_) h₁
    · rw [← sum_erase_add _ _ hj]
      refine (add_le_of_nonpos_left (sum_nonpos fun i hi => hmain i (mem_erase.mp hi).1)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_min
        ((single_le_sum (fun i _ => Nat.zero_le (c i)) hj).trans hs) (hc j hj)))
        (sub_nonneg.mpr hdy)
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_erase.mpr
      ⟨fun he => mem_compl.mp hi (he ▸ hj),mem_univ _⟩) (fun i _ _ => hnonneg i)
  have ha : (∑ i ∈ T, (c i : ℝ)*(h i-d)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    by_cases he : i = j
    · subst i
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (sub_nonpos.mpr (le_of_not_ge fun h => hact ⟨hi,h⟩))
    exact hmain i he
  refine (add_le_of_nonpos_left ha).trans ((sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => hnonneg i)).trans ?_)
  linarith only [h₀]

end InfoTheory.PaperProofs.MdsConvertibleCodes
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset
variable {J : Type} [Fintype J] [DecidableEq J] {p u : J → ℕ}
  {r f : ℕ} {d : ℝ} {h : J → ℝ}

private theorem pair_full (F : Feasible r f p u d h) (hr : 0 < r) (hf : 0 < f)
    {i j : J} (hi : univ.erase j = {i}) (hj : u j = p j) (ha : f < u j)
    (hlo : h i ≤ d) (hzero : f ≤ u i ∨ h i = 0) :
    rLP r f p p ≤ readCost r p u d h := by
  have hi' : i ≠ j := (mem_erase.mp (show i ∈ univ.erase j by rw [hi]; simp)).1
  have hsum (w : J → ℝ) : (∑ v, w v) = w i + w j := by
    rw [← sum_erase_add _ _ (mem_univ j),hi,sum_singleton]
  have hmin : ((min (u i) f : ℕ) : ℝ)*h i = f*h i := by
    rcases hzero with hl | hl
    · rw [min_eq_right hl]
    rw [hl,mul_zero,mul_zero]
  have hmin' : ((min (p i) f : ℕ) : ℝ)*h i = f*h i := by
    rcases hzero with hl | hl
    · rw [min_eq_right (hl.trans (F.sub i))]
    rw [hl,mul_zero,mul_zero]
  have hret : retired p u = (p i : ℝ)-u i := by
    rw [retired,hsum,hj,sub_self,add_zero]
  have h₀ := F.c0
  rw [hsum,hret,hmin,min_eq_right ha.le] at h₀
  have h₁ := F.me {j} (fun _ => min r (u j)) (by
    intro v hv
    rw [mem_singleton.mp hv]
    exact min_le_right _ _) (by simp)
  have hset : ({j} : Finset J)ᶜ = {i} := by
    rw [← hi]
    ext; simp
  rw [sum_singleton,hset,sum_singleton,hmin,Nat.cast_min] at h₁
  obtain ⟨X,D,hX,hD,hdy,he,hbound,hgain⟩ :=
    balance (b := (u i : ℝ)) (c := (p i : ℝ)-u i)
      (Nat.cast_lt.mpr ha) (Nat.cast_pos.mpr hf) (Nat.cast_pos.mpr hr)
      (sub_nonneg.mpr (Nat.cast_le.mpr (F.sub i))) (F.box j) (F.box i).1 hlo F.base.2
      (by linarith only [h₀]) (by linarith only [h₁])
  let g (v : J) := if v = j then X else h i
  have gi : g i = h i := ite_eq_right hi'
  have gj : g j = X := ite_eq_left rfl
  have G : Feasible r f p p D g := by
    apply single_high j hD
    · intro v
      unfold g
      split
      · exact hX
      exact F.box i
    · intro v hv
      simpa [g,hv] using hdy
    · rw [hsum,gi,gj,hmin',← hj,min_eq_right ha.le]
      linarith only [he]
    rw [hi,sum_singleton,gi,gj,hmin',← hj,Nat.cast_min]
    linarith only [hbound]
  refine (lp_le G).trans ?_
  rw [read_loss,read_loss,retired_self,add_zero,hret,
    hsum (fun v => (p v : ℝ)*g v),hsum (fun v => (u v : ℝ)*h v),gi,gj,← hj]
  linarith only [hgain]

private theorem pair_reduced (F : Feasible r f p u d h) (hr : 0 < r) (hf : 0 < f)
    (hJ : Fintype.card J = 2)
    (hmax : ∀ j, f < u j → d < h j → u j = p j) :
    rLP r f p p ≤ readCost r p u d h := by
  by_cases he : ∃ j, f < u j ∧ d < h j
  · obtain ⟨j,hj,hx⟩ := he
    have hfull := hmax j hj hx
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (univ.erase j : Finset J).card = 1 by
      rw [card_erase_of_mem (mem_univ j),card_univ,hJ])
    have hij : i ≠ j := (mem_erase.mp (show i ∈ univ.erase j by rw [hi]; simp)).1
    rcases le_or_gt (u i) f with hl | hl
    · by_cases hz : u i = 0
      · obtain ⟨g,G,he,hg,_⟩ := zero_empty F
        exact (pair_full G hr hf hi hfull hj (by rw [hg i hz]; exact F.base.1)
          (Or.inr (hg i hz))).trans_eq he
      obtain ⟨a,H,he⟩ := retire_point F i (Nat.pos_of_ne_zero hz) hl
      obtain ⟨g,G,he',hg,_⟩ := zero_empty H
      have hi₀ := hg i (Function.update_self ..)
      exact (pair_full G hr hf hi (by rw [Function.update_of_ne hij.symm,hfull])
        (by rw [Function.update_of_ne hij.symm]; exact hj)
        (hi₀.trans_le H.base.1) (Or.inr hi₀)).trans_eq (he'.trans he)
    rcases le_or_gt (h i) d with hw | hw
    · exact pair_full F hr hf hi hfull hj hw (Or.inl hl.le)
    have hu : u = p := by
      ext v
      by_cases hv : v = j
      · rw [hv,hfull]
      have hvi : v ∈ univ.erase j := mem_erase.mpr ⟨hv,mem_univ _⟩
      rw [hi,mem_singleton] at hvi
      rw [hvi,hmax i hl hw]
    subst u
    exact lp_le F
  exact no_high F hr fun i hi => le_of_not_gt fun hh => he ⟨i,hi,hh⟩

theorem two_point (F : Feasible r f p u d h) (hr : 0 < r) (hf : 0 < f)
    (hJ : Fintype.card J = 2) : rLP r f p p ≤ readCost r p u d h := by
  induction hn : (univ.filter (fun j => u j < p j)).card using Nat.strong_induction_on
      generalizing u h with
  | ind n ih =>
    by_cases he : ∃ j, f < u j ∧ d < h j ∧ u j < p j
    · obtain ⟨j,hj,hx,hp⟩ := he
      obtain ⟨g,G,hg⟩ := promote_one F j hj.le hx.le
      have hlt : (univ.filter (fun v => Function.update u j (p j) v < p v)).card < n := by
        rw [← hn]
        apply card_lt_card
        refine ⟨?_,?_⟩
        · intro v hv
          by_cases hvj : v = j
          · simp [hvj] at hv
          simpa [Function.update_of_ne hvj] using hv
        · intro hsub
          have := hsub (mem_filter.mpr ⟨mem_univ j,hp⟩)
          simp at this
      exact (ih _ hlt G rfl).trans_eq hg
    exact pair_reduced F hr hf hJ (fun j hj hx => (F.sub j).antisymm
      (le_of_not_gt fun hp => he ⟨j,hj,hx,hp⟩))

theorem two_groups (hu : ∀ i, u i ≤ p i) (hr : 0 < r) (hf : 0 < f)
    (hJ : Fintype.card J = 2) : rLP r f p p ≤ rLP r f p u := by
  obtain ⟨d,h,F,he⟩ := attain r f hu
  exact (two_point F hr hf hJ).trans_eq he

end InfoTheory.PaperProofs.MdsConvertibleCodes
