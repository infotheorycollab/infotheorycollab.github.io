module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.RegimeOne
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Split

@[expose] public section
noncomputable section

/-! Direct middle-redundancy converse for two groups.
The only correction to the sum of singleton cuts comes from a
group exceeding r. Its effect is bounded by the group imbalance.
The proof applies directly to arbitrary matchings. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Middle
open Finset

def den (d f r : ℝ) := r*(d-f)+2*d*f
def value (d f r : ℝ) := 4*d*d*f/den d f r
def price (d f r : ℝ) := (value d f r-f)/d

variable {d f r p u v x y b D e g : ℝ}

theorem prices (hf : 0 < f) (hfd : f < d) (hr : d < r) (hr' : r < 2*d) :
    0 < den d f r ∧ 0 < price d f r ∧ price d f r < 1 ∧
      den d f r*value d f r = 4*d*d*f ∧ price d f r*d = value d f r-f := by
  have hd := hf.trans hfd
  have hr0 := hd.trans hr
  have hdf := sub_pos.mpr hfd
  have hB : 0 < den d f r := by unfold den; positivity
  have he : den d f r*value d f r = 4*d*d*f := mul_div_cancel₀ _ hB.ne'
  refine ⟨hB,div_pos (sub_pos.mpr ?_) hd,(div_lt_one hd).mpr ?_,he,div_mul_cancel₀ _ hd.ne'⟩
  · apply lt_of_mul_lt_mul_left _ hB.le
    rw [he]
    unfold den
    linarith only [mul_pos hf (mul_pos (sub_pos.mpr hr') hdf),
      mul_pos hf (mul_pos hd hd)]
  apply lt_of_mul_lt_mul_left _ hB.le
  rw [mul_sub,he]
  unfold den
  linarith only [mul_pos (mul_pos (sub_pos.mpr hr) hdf) (add_pos hd hf),
    mul_pos hd (sq_pos_of_pos hdf)]

set_option maxHeartbeats 800000 in
theorem scalar (hf : 0 < f) (hfd : f < d) (hr : d < r) (hr' : r < 2*d)
    (hp : 0 < p) (hpd : p ≤ d) (hu : u ≤ 2*d-p) (hv : v ≤ p)
    (hD : 0 ≤ D) (hD' : u+v+D = 2*d)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hb : 0 ≤ b) (he : 0 ≤ e)
    (h₀ : (r+D)*b + f*(x+y) + e = r)
    (h₁ : (min u r-f)*x ≤ (r+D)*b+e-(r-min u r)*b)
    (h₂ : (min v r-f)*y ≤ (r+D)*b+e-(r-min v r)*b)
    (hg : g = (u-f)*x+(v-f)*y-e) :
    f+price d f r*p ≤ 2*d-g ∧
    (f+price d f r*p = 2*d-g → p = d ∧ D = 0 ∧ e = 0 ∧
      den d f r*b = r*(d-f) ∧ den d f r*x = d*r ∧ den d f r*y = d*r) := by
  let l := max (u-r) 0
  let δ := d-p
  let B := den d f r
  have hd := hf.trans hfd
  have hr0 := hd.trans hr
  have hdf := sub_pos.mpr hfd
  have hδ := sub_nonneg.mpr hpd
  have hl : 0 ≤ l := le_max_right _ _
  have hlr : r+l < 2*d := by unfold l; rcases max_choice (u-r) 0 with h | h <;>
    rw [h] <;> linarith only [hu,hp,hr']
  have hbound : d*l ≤ (2*d-r)*δ ∧ (d*l = (2*d-r)*δ → p = d) := by
    rcases le_or_gt u r with h | h
    · unfold l δ
      rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
      exact ⟨mul_nonneg (sub_nonneg.mpr hr'.le) hδ,fun he =>
        (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (sub_pos.mpr hr').ne')).symm⟩
    unfold l δ
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    have hh : d*(u-r) < (2*d-r)*(d-p) := by
      linarith only [mul_le_mul_of_nonneg_left hu hd.le,mul_pos hp (sub_pos.mpr hr)]
    exact ⟨hh.le,fun he => False.elim (hh.ne he)⟩
  have hmul : (u-f)*x ≤ (D+u)*b+e+l*(x-b) := by
    unfold l
    rcases le_total u r with h | h
    · rw [min_eq_left h] at h₁
      rw [max_eq_right (sub_nonpos.mpr h)]
      linarith only [h₁]
    rw [min_eq_right h] at h₁
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [h₁]
  have hcor : r*(l*(x-b)) ≤ l*(f+D*b+e) := by
    rcases le_total u r with h | h
    · simp [l,max_eq_right (sub_nonpos.mpr h)]
    rw [min_eq_right h] at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ hl,
      mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hl hf.le)]
  rw [min_eq_left (hv.trans (hpd.trans hr.le))] at h₂
  have hfirst : r*g ≤ r*(2*d+D)*b+r*e+l*(f+D*b+e) := by
    have hh : g ≤ (2*d+D)*b+e+l*(x-b) := by
      linarith only [hmul,h₂,hg,congrArg (· * b) hD']
    linarith only [mul_le_mul_of_nonneg_left hh hr0.le,hcor]
  have hsecond : f*g ≤ (d-f)*(r-(r+D)*b)+f*δ-d*e := by
    have hh : g ≤ (d-f)*(x+y)+δ-e := by
      unfold δ
      linarith only [hg,mul_le_mul_of_nonneg_right hu hx.1,mul_le_mul_of_nonneg_right hv hy.1,
        mul_le_mul_of_nonneg_left hx.2 hδ,mul_nonneg hδ hy.1]
    linarith only [mul_le_mul_of_nonneg_left hh hf.le,congrArg ((d-f)*·) h₀]
  obtain ⟨hB,_,_,hval,hprice⟩ := prices hf hfd hr hr'
  let E := 2*d*d-(r+l)*(d-f)
  have hE : 0 < E := by
    unfold E
    linarith only [mul_lt_mul_of_pos_right hlr hdf,mul_pos hd hf]
  have heq : B*(2*d-f-price d f r*p) =
      2*d*r*(d-f) + 2*d*f*δ + f*(d-f)*((2*d-r)*δ)/d := by
    apply mul_left_cancel₀ hd.ne'
    unfold B δ den at *
    linarith only [congrArg (fun v => (r*(d-f)+2*d*f)*p*v) hprice,
      congrArg (p*·) hval,mul_div_cancel₀ (f*(d-f)*((2*d-r)*(d-p))) hd.ne']
  let M := f*(d-f)*((2*d-r)*δ-d*l)
  let N := (d-f)*(2*d-r-l)
  have hN : 0 < N := mul_pos hdf (by linarith only [hlr])
  have hM : 0 ≤ M := mul_nonneg (mul_pos hf hdf).le (sub_nonneg.mpr hbound.1)
  have hmain : B*g+N*(D*b)+E*e+M/d ≤ B*(2*d-f-price d f r*p) := by
    rw [heq]
    have hx' : M/d = f*(d-f)*((2*d-r)*δ)/d-f*(d-f)*l := by
      unfold M
      rw [mul_sub,sub_div,show f*(d-f)*(d*l) = f*(d-f)*l*d by ring,
        mul_div_cancel_right₀ _ hd.ne']
    rw [hx']
    unfold B den N E
    linarith only [mul_le_mul_of_nonneg_left hfirst hdf.le,
      mul_le_mul_of_nonneg_left hsecond hd.le]
  have h1 := mul_nonneg hN.le (mul_nonneg hD hb)
  have h2 := mul_nonneg hE.le he
  have h3 := div_nonneg hM hd.le
  refine ⟨?_,?_⟩
  · apply le_of_mul_le_mul_left _ hB
    change B*_ ≤ B*_
    linarith only [h1,h2,h3,hmain]
  intro hh
  have hg' : g = 2*d-f-price d f r*p := by linarith only [hh]
  rw [← hg'] at hmain
  have hzero : e = 0 := le_antisymm (le_of_mul_le_mul_left (by
    rw [mul_zero]; linarith only [hmain,h1,h3]) hE) he
  have hdb : D*b = 0 := le_antisymm (le_of_mul_le_mul_left (by
    rw [mul_zero]; linarith only [hmain,h2,h3]) hN) (mul_nonneg hD hb)
  have hm : M/d = 0 := le_antisymm (by linarith only [hmain,h1,h2]) h3
  have hmd : M = 0 := (div_eq_zero_iff.mp hm).resolve_right hd.ne'
  have hpd' := hbound.2 (sub_eq_zero.mp
    ((mul_eq_zero.mp hmd).resolve_left (mul_pos hf hdf).ne')).symm
  subst p
  have hl0 : l = 0 := by simp [l,max_eq_right (show u-r ≤ 0 by linarith only [hu,hr])]
  have hδ0 : δ = 0 := sub_self _
  rw [hl0] at hfirst
  rw [hδ0] at hsecond
  have hgb : g ≤ 2*d*b := by
    apply le_of_mul_le_mul_left _ hr0
    linarith only [hfirst,congrArg (r*·) hdb,hzero,congrArg (r*·) hzero]
  have hgv : g = 2*d-value d f r := by linarith only [hh,hprice]
  have hgB : B*g = 2*d*r*(d-f) := by
    rw [hgv,mul_sub]
    unfold B
    rw [hval]
    unfold den
    ring
  have hgg : g = 2*d*b := by
    refine hgb.antisymm ?_
    apply le_of_mul_le_mul_left _ (mul_pos hr0 hdf)
    unfold B den at hgB
    linarith only [hgB,mul_le_mul_of_nonneg_left hsecond hd.le,
      congrArg (fun v => d*(d-f)*v) hdb,congrArg (fun v => d*d*v) hzero]
  have hb' : B*b = r*(d-f) := by
    apply mul_left_cancel₀ hd.ne'
    linarith only [hgB,congrArg (B*·) hgg]
  have hbp := pos_of_mul_pos_right ((mul_pos hr0 hdf).trans_eq hb'.symm) hB.le
  have hD0 := (mul_eq_zero.mp hdb).resolve_right hbp.ne'
  have hu' : u = d := by linarith only [hD',hD0,hv,hu]
  have hv' : v = d := by linarith only [hD',hD0,hv,hu]
  rw [hu',hD0,hzero,hl0] at hmul
  rw [hv',hD0,hzero] at h₂
  rw [hu',hv',hzero] at hg
  have hxx : (d-f)*x = d*b := by linarith only [hmul,h₂,hg,hgg]
  have hyy : (d-f)*y = d*b := by linarith only [hmul,h₂,hg,hgg]
  refine ⟨rfl,hD0,hzero,hb',?_,?_⟩
  · apply mul_left_cancel₀ hdf.ne'
    change _ * (B*x) = _
    linarith only [congrArg (B*·) hxx,congrArg (d*·) hb']
  apply mul_left_cancel₀ hdf.ne'
  change _ * (B*y) = _
  linarith only [congrArg (B*·) hyy,congrArg (d*·) hb']


section Rows
variable {J : Type} [Fintype J] [DecidableEq J] {d f r : ℕ} {p u : J → ℕ}
  {b : ℝ} {h : J → ℝ}

def Sharp (p u : J → ℕ) (d f r : ℕ) (b : ℝ) (h : J → ℝ) :=
  (∀ i, p i = d) ∧ u = p ∧ den d f r*b = r*((d : ℝ)-f) ∧
    ∀ i, den d f r*h i = (d : ℝ)*r

theorem ordered (F : Feasible r f p u b h) (hs : ∑ i, p i = 2*d)
    (hf : 0 < f) (hfd : f < d) (hr : d < r) (hr' : r < 2*d)
    {i j : J} (hij : univ.erase i = {j}) (hle : p j ≤ p i) :
    (f : ℝ)+price d f r*((charge d p : ℝ)-d) ≤ readCost r p u b h ∧
    (readCost r p u b h = (f : ℝ)+price d f r*((charge d p : ℝ)-d) →
      charge d p = d ∨ Sharp p u d f r b h) := by
  have hs₀ {α : Type} [AddCommMonoid α] (w : J → α) :
      (∑ t, w t) = w j+w i := by
    rw [← sum_erase_add _ _ (mem_univ i),hij,sum_singleton]
  rw [hs₀] at hs
  have hpj : p j ≤ d := by omega
  have hpi : d ≤ p i := by omega
  have hcap : charge d p = p j+d := by
    rw [charge,hs₀,min_eq_left hpj,min_eq_right hpi]
  rw [hcap,Nat.cast_add,add_sub_cancel_right]
  have hfpos : 0 < (f : ℝ) := Nat.cast_pos.mpr hf
  have hfd' : (f : ℝ) < d := Nat.cast_lt.mpr hfd
  have hr₁ : (d : ℝ) < r := Nat.cast_lt.mpr hr
  have hr₂ : (r : ℝ) < 2*d := by exact_mod_cast hr'
  obtain ⟨_,_,hprice,_,_⟩ := prices hfpos hfd' hr₁ hr₂
  have hi := F.sub i
  have hj := F.sub j
  have hsmall (hl : u i ≤ f ∨ u j ≤ f) :
      (p j : ℝ)+f ≤ readCost r p u b h := by
    have hbasic := (basic_lp F).1
    rw [hs₀] at hbasic
    have he : p j+f ≤ (p j-(u j-f))+(p i-(u i-f)) := by omega
    have he' : (p j : ℝ)+f ≤ ((p j-(u j-f) : ℕ) : ℝ)+↑(p i-(u i-f) : ℕ) :=
      by exact_mod_cast he
    rw [Nat.cast_sub (by omega : u j-f ≤ p j),Nat.cast_sub (by omega : u i-f ≤ p i)] at he'
    exact he'.trans hbasic
  by_cases hl : u i ≤ f ∨ u j ≤ f
  · have hb := hsmall hl
    refine ⟨by linarith only [hb,mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (p j)) hprice.le],
      fun he => Or.inl ?_⟩
    by_cases hz : p j = 0
    · simp [hz]
    have hp : 0 < (p j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    linarith only [he,hb,mul_lt_mul_of_pos_right hprice hp]
  push Not at hl
  have hp : 0 < (p j : ℝ) := Nat.cast_pos.mpr ((hf.trans hl.2).trans_le hj)
  let D := retired p u
  let e := (r : ℝ)-(((r : ℝ)+D)*b + f*(h i+h j))
  have hc := F.c0
  rw [hs₀,min_eq_right hl.1.le,min_eq_right hl.2.le] at hc
  have he : 0 ≤ e := by unfold e D; linarith only [hc]
  have h₀ : ((r : ℝ)+D)*b + f*(h i+h j)+e = r := by unfold e; ring
  have hsum : (p j : ℝ)+p i = 2*(d : ℝ) := by exact_mod_cast hs
  have hD' : (u i : ℝ)+u j+D = 2*(d : ℝ) := by
    unfold D retired
    rw [hs₀]
    linarith only [hsum]
  have h₁ := singleton_cut F i
  have h₂ := singleton_cut F j
  rw [hs₀,min_eq_right (Nat.cast_le.mpr hl.1.le : (f : ℝ) ≤ u i),
    min_eq_right (Nat.cast_le.mpr hl.2.le : (f : ℝ) ≤ u j)] at h₁ h₂
  have hx : (u i : ℝ) ≤ 2*(d : ℝ)-p j := by
    linarith only [hsum,(Nat.cast_le.mpr hi : (u i : ℝ) ≤ p i)]
  let g := 2*(d : ℝ)-readCost r p u b h
  have hg : g = ((u i : ℝ)-f)*h i+((u j : ℝ)-f)*h j-e := by
    unfold g
    rw [read_loss,hs₀,hs₀]
    unfold D at h₀
    linarith only [hsum,h₀]
  obtain ⟨hbound,heq⟩ := scalar hfpos hfd' hr₁ hr₂ hp (Nat.cast_le.mpr hpj) hx
    (Nat.cast_le.mpr hj) (retired_nonneg F.sub) hD' (F.box i) (F.box j) F.base.1 he h₀
    (by linarith only [h₁,h₀]) (by linarith only [h₂,h₀]) hg
  unfold g at hbound heq
  refine ⟨by linarith only [hbound],?_⟩
  intro hcost
  obtain ⟨hp',hD,_,hb,hx',hy'⟩ := heq (by linarith only [hcost])
  have hp' : p j = d := by exact_mod_cast hp'
  have ht (t : J) : t = i ∨ t = j := by
    by_cases ht : t = i
    · exact Or.inl ht
    have hw : t ∈ univ.erase i := mem_erase.mpr ⟨ht,mem_univ _⟩
    rw [hij,mem_singleton] at hw
    exact Or.inr hw
  right
  refine ⟨fun t => by rcases ht t with rfl | rfl <;> omega,?_,hb,?_⟩
  · ext t
    have hu := (sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr
      (Nat.cast_le.mpr (F.sub j) : (u j : ℝ) ≤ p j))).mp hD t (mem_univ t)
    exact_mod_cast (sub_eq_zero.mp hu).symm
  intro t
  rcases ht t with rfl | rfl
  · exact hx'
  exact hy'

theorem point (F : Feasible r f p u b h) (hs : ∑ i, p i = 2*d)
    (hf : 0 < f) (hfd : f < d) (hr : d < r) (hr' : r < 2*d)
    (hJ : Fintype.card J = 2) :
    (f : ℝ)+price d f r*((charge d p : ℝ)-d) ≤ readCost r p u b h ∧
    (readCost r p u b h = (f : ℝ)+price d f r*((charge d p : ℝ)-d) →
      charge d p = d ∨ Sharp p u d f r b h) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ p (card_pos.mp (by rw [card_univ,hJ]; omega))
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (univ.erase i).card = 1 by
    rw [card_erase_of_mem (mem_univ i),card_univ,hJ])
  exact ordered F hs hf hfd hr hr' hj (hi j (mem_univ _))

end Rows
end InfoTheory.PaperProofs.MdsConvertibleCodes.Middle

/-! Exact two-group middle-redundancy packet law. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Middle
open Finset

variable {J I N : Type} [Fintype J] [DecidableEq J] [Fintype I]
  [Fintype N] [DecidableEq N] {d f r a b q : ℕ}

def denom (d f r : ℕ) := r*(d-f)+2*d*f
def factor (d f r : ℕ) := denom d f r / Nat.gcd (Nat.gcd (r*f) (2*d*f)) (denom d f r)

theorem den_cast (hfd : f ≤ d) (r : ℕ) : (denom d f r : ℝ) = den d f r := by
  simp [denom,den,Nat.cast_sub hfd]

theorem den_pos (hf : 0 < f) (hfd : f < d) (r : ℕ) : 0 < denom d f r := by
  have hd := hf.trans hfd
  unfold denom
  positivity

theorem exact_div (hf : 0 < f) (hfd : f < d) :
    factor d f r ∣ a ↔ denom d f r ∣ r*f*a ∧ denom d f r ∣ 2*d*f*a := by
  let B := denom d f r
  let X := Nat.gcd (r*f) (2*d*f)
  have hh : factor d f r ∣ a ↔ B ∣ X*a := by
    refine ⟨?_,reduce_divisor (den_pos hf hfd r)⟩
    rintro ⟨c,rfl⟩
    change B ∣ X*(B/Nat.gcd X B*c)
    obtain ⟨y,hy⟩ := Nat.gcd_dvd_left X B
    refine ⟨y*c,?_⟩
    calc
      _ = (Nat.gcd X B*(B/Nat.gcd X B))*(y*c) := by
        conv_lhs => lhs; rw [hy]
        ring
      _ = _ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [hh,show X*a = Nat.gcd (r*f*a) (2*d*f*a) by rw [Nat.gcd_mul_right]]
  exact ⟨fun h => ⟨dvd_trans h (Nat.gcd_dvd_left _ _),dvd_trans h (Nat.gcd_dvd_right _ _)⟩,
    fun h => Nat.dvd_gcd h.1 h.2⟩

theorem conditions (hf : 0 < f) (hfd : f < d) (hr : d < r) (hr' : r < 2*d) :
    0 < den d f r ∧ 0 < price d f r ∧ price d f r < 1 ∧
      den d f r*value d f r = 4*(d : ℝ)*d*f ∧ price d f r*d = value d f r-f :=
  prices (by exact_mod_cast hf) (by exact_mod_cast hfd) (by exact_mod_cast hr)
    (by exact_mod_cast hr')

theorem necessity (C : Row N q a (2*d) r f (fun _ : J => d) (fun _ => d))
    (hJ : Fintype.card J = 2) (hf : 0 < f) (hfd : f < d) (hr : d < r) (hr' : r < 2*d)
    (hcost : (∑ v, C.rate v) = value d f r) : factor d f r ∣ a := by
  obtain ⟨hB,_,_,_,he⟩ := conditions hf hfd hr hr'
  have H := (point C.feasible C.total hf hfd hr hr' hJ).2
  rw [C.cost,hcost] at H
  have hc : charge d (fun _ : J => d) = 2*d := by simp [charge,hJ]
  rw [hc] at H
  have hne : 2*d ≠ d := by omega
  have hh := (H (by push_cast; linarith only [he])).resolve_left hne
  obtain ⟨_,_,hb,hx⟩ := hh
  let B := den d f r
  have ht : (r : ℝ)*C.deficit C.v+(∑ j, (f : ℝ)*C.deficit (C.g j)) = r := by
    apply mul_left_cancel₀ hB.ne'
    rw [mul_add,mul_left_comm _ (r : ℝ),hb,mul_sum]
    simp only [mul_left_comm (den d f r) (f : ℝ),hx,sum_const,card_univ,hJ,nsmul_eq_mul]
    unfold den
    push_cast
    ring
  obtain ⟨j,_⟩ := card_pos.mp (show 0 < (univ : Finset J).card by rw [card_univ,hJ]; omega)
  have hu := (C.active r C.vr (fun _ => f) (fun _ => hfd.le)
    ∅ (fun _ _ => le_rfl) (Or.inl ⟨rfl,le_rfl⟩) ht).2 j hf hfd
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (univ.erase j).card = 1 by
    rw [card_erase_of_mem (mem_univ j),card_univ,hJ])
  let w (l : J) := if l = j then d else f
  have hw (l) : w l ≤ d := by unfold w; split; exact le_rfl; exact hfd.le
  have hgood (l) (hl : l ∈ ({j} : Finset J)ᶜ) : w l ≤ f := by
    have : l ≠ j := by simpa using hl
    simp [w,this]
  have hsize : r-d+∑ l ∈ ({j} : Finset J), w l = r := by
    simp [w,Nat.sub_add_cancel hr.le]
  have hme : ((r-d : ℕ) : ℝ)*C.deficit C.v + (∑ l, (w l : ℝ)*C.deficit (C.g l)) = r := by
    have hij : i ≠ j := (mem_erase.mp (show i ∈ univ.erase j by rw [hi]; simp)).1
    rw [← sum_erase_add _ _ (mem_univ j),hi,sum_singleton,Nat.cast_sub hr.le]
    simp only [w,ite_eq_left rfl,ite_eq_right hij]
    apply mul_left_cancel₀ hB.ne'
    rw [mul_add,mul_add,mul_left_comm _ _ (C.deficit C.v),hb,
      mul_left_comm _ _ (C.deficit (C.g i)),hx,mul_left_comm _ _ (C.deficit (C.g j)),hx]
    unfold den
    ring
  have hv := (C.active (r-d) ((Nat.sub_le _ _).trans C.vr) w hw {j} hgood (Or.inr hsize)
    hme).1 (Nat.sub_pos_of_lt hr) (by have := C.vr; omega)
  obtain ⟨n,hn⟩ := card_pos.mp (show 0 < C.v.card from (by omega : 0 < r).trans_le C.vr)
  obtain ⟨v,hv'⟩ := card_pos.mp (show 0 < (C.g j).card by rw [C.gc]; omega)
  have hlen : (C.len n : ℝ) = (1-C.deficit C.v)*a := by
    rw [hv n hn,Row.deficit,sub_sub_cancel]
  have hlen' : (C.len v : ℝ) = (1-C.deficit (C.g j))*a := by
    rw [hu v hv',Row.deficit,sub_sub_cancel]
  have he₀ : 2*d*f*a = denom d f r*C.len n := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_two,Nat.cast_mul,den_cast hfd.le,hlen]
    have h := congrArg (· * (a : ℝ)) hb
    unfold den at h ⊢
    linarith only [h]
  have he₁ : (2*d-r)*f*a = denom d f r*C.len v := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr'.le,Nat.cast_mul,Nat.cast_two,
      Nat.cast_mul,den_cast hfd.le,hlen']
    have h := congrArg (· * (a : ℝ)) (hx j)
    unfold den at h ⊢
    linarith only [h]
  apply (exact_div hf hfd).mpr
  refine ⟨?_,⟨_,he₀⟩⟩
  have he' : r*f*a = 2*d*f*a-(2*d-r)*f*a := by
    rw [Nat.sub_mul,Nat.sub_mul]
    have hw := Nat.mul_le_mul_right a (Nat.mul_le_mul_right f hr'.le)
    omega
  rw [he',he₀,he₁]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)


private theorem scale {B n : ℕ} {x : ℝ} (hB : 0 < B) (hx : 0 ≤ x)
    (he : (B : ℝ)*(1-x) = n) (hd : B ∣ n*a) : ∃ z : ℕ, x*a = z := by
  obtain ⟨z,hz⟩ := hd
  have hmul : (n : ℝ)*a = B*(z : ℝ) := by exact_mod_cast hz
  have heq : x*a = (a : ℝ)-z := by
    apply mul_left_cancel₀ (Nat.cast_pos.mpr hB : 0 < (B : ℝ)).ne'
    linarith only [hmul,congrArg (· * (a : ℝ)) he]
  have hz' : z ≤ a := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [heq,mul_nonneg hx (Nat.cast_nonneg (α := ℝ) a)]
  exact ⟨a-z,heq.trans (Nat.cast_sub hz').symm⟩

theorem sufficiency {K : Type} [Field K] [Fintype K] {x : K}
    (hx : Good K f (2*d) x) (hf : 0 < f) (hfd : f < d) (hr : d < r) (hr' : r < 2*d)
    (ha : factor d f r ∣ a)
    (hq : 2*Fintype.card (SplitPattern 2 d r)+2 < Fintype.card K) :
    ∃ z w : ℕ, ∃ (R : Cover a (pieces 2 w)) (Z : Finset (Fin a)),
      Z.card = a-z ∧ Integral r f 0 a z (pieces 2 d) (pieces 2 w) ∧
      value d f r*a = readSymbols r 0 a z (pieces 2 d) (pieces 2 w) ∧
      Staggered R x d f (univ ×ˢ Z : Finset (Packet r a)) := by
  obtain ⟨hB,_,_,hval,_⟩ := conditions hf hfd hr hr'
  let B := den d f r
  let v := (r : ℝ)*((d : ℝ)-f)/B
  let y := (d : ℝ)*r/B
  have hv : B*v = r*((d : ℝ)-f) := mul_div_cancel₀ _ hB.ne'
  have hy : B*y = (d : ℝ)*r := mul_div_cancel₀ _ hB.ne'
  have hf' : 0 < (f : ℝ) := Nat.cast_pos.mpr hf
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (hf.trans hfd)
  have hfd' : (f : ℝ) < d := Nat.cast_lt.mpr hfd
  have hr₂ : (r : ℝ) < 2*d := by exact_mod_cast hr'
  have hv' : v ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hfd'.le)) hB.le,
      (div_le_one hB).mpr ?_⟩
    unfold den
    exact le_add_of_nonneg_right (by positivity)
  have hy' : y ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by positivity) hB.le,(div_le_one hB).mpr ?_⟩
    unfold den
    linarith only [mul_le_mul_of_nonneg_right hr₂.le hf'.le]
  have h₀ : (r : ℝ)*v+2*f*y = r := by
    apply mul_left_cancel₀ hB.ne'
    change B*_ = B*_
    have h := congrArg ((r : ℝ)*·) hv
    have h' := congrArg ((f : ℝ)*·) hy
    unfold B den at h h' ⊢
    linarith only [h,h']
  have h₁ : ((r : ℝ)-d)*v+(d+f : ℝ)*y = r := by
    apply mul_left_cancel₀ hB.ne'
    change B*_ = B*_
    have h := congrArg (((r : ℝ)-d)*·) hv
    have h' := congrArg (((d : ℝ)+f)*·) hy
    unfold B den at h h' ⊢
    linarith only [h,h']
  have H : Feasible r f (pieces 2 d) (pieces 2 d) v (fun _ => y) := by
    have hkeep : keep (univ : Finset (Fin 2)) d = pieces 2 d := by ext; simp [keep,pieces]
    have G := keep_feasible (C := (univ : Finset (Fin 2))) (q := 1) (t := r-d)
      hfd.le (r := r) (by omega) hv' hy' (by
        unfold threeCuts
        simp only [card_univ,Fintype.card_fin,Nat.cast_two,Nat.cast_one,Nat.cast_sub hr.le]
        exact ⟨by linarith only [h₀],by linarith only [h₁],
          by linarith only [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) r) hy'.2]⟩)
    rwa [hkeep] at G
  have hcost : readCost r (pieces 2 d) (pieces 2 d) v (fun _ => y) = value d f r := by
    rw [read_loss,retired_self,add_zero]
    simp only [pieces,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_two]
    apply mul_left_cancel₀ hB.ne'
    rw [hval]
    have hh := congrArg ((r : ℝ)*·) hv
    have hh' := congrArg ((d : ℝ)*·) hy
    simp only [B,den] at hh hh' ⊢
    linarith only [hh,hh']
  obtain ⟨h1,h2⟩ := (exact_div hf hfd).mp ha
  have h3 : denom d f r ∣ (2*d-r)*f*a := by
    rw [Nat.sub_mul,Nat.sub_mul]
    exact Nat.dvd_sub h2 h1
  obtain ⟨z,hz⟩ := scale (den_pos hf hfd r) hv'.1 (by
    rw [den_cast hfd.le]
    push_cast
    simp only [B,den] at hv ⊢
    linarith only [hv]) h2
  obtain ⟨w,hw⟩ := scale (den_pos hf hfd r) hy'.1 (by
    rw [den_cast hfd.le,Nat.cast_mul,Nat.cast_sub hr'.le]
    push_cast
    simp only [B,den] at hy ⊢
    linarith only [hy]) h3
  have hD : retired (pieces 2 d) (pieces 2 d) = (↑(0 : ℕ) : ℝ) := by simp
  have I := integral H hD hz (y := pieces 2 w) (fun _ => hw)
  have hsum : a ≤ ∑ i, pieces 2 w i := by
    have hr₁ : (d : ℝ) < r := Nat.cast_lt.mpr hr
    have hhalf : 1 ≤ 2*y := by
      apply le_of_mul_le_mul_left _ hB
      change B*_ ≤ B*_
      unfold B den at hy ⊢
      linarith only [hy,mul_le_mul_of_nonneg_right hr₁.le (add_nonneg hd'.le hf'.le),
        mul_nonneg hd'.le (sub_nonneg.mpr hfd'.le)]
    simp only [pieces,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hw,mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α := ℝ) a)]
  obtain ⟨R⟩ := cover_exists I.hidden hsum
  obtain ⟨Z,hZ,hs⟩ := uniform_staggered R hx (by decide) hfd.le I hq hsum
  exact ⟨z,w,R,Z,hZ,I,by rw [← hcost]; exact read_symbols I hD hz (fun _ => hw),hs⟩


theorem regime_middle {P U : I → J → ℕ} (R : ∀ i, Row N q a (2*d) r f (P i) (U i))
    (hI : Fintype.card I = b*2+1) (hJ : Fintype.card J = 2)
    (hf : 0 < f) (hfd : f < d) (hr : d < r) (hr' : r < 2*d)
    (hcols : ∀ j, ∑ i, P i j = (b*2+1)*d) :
    (b : ℝ)*2*f+value d f r ≤ readTotal R ∧
    (readTotal R = (b : ℝ)*2*f+value d f r →
      (∃ i, Shape d P U i) ∧ factor d f r ∣ a) := by
  obtain ⟨_,ht,_,_,he⟩ := conditions hf hfd hr hr'
  have h := aggregate R le_rfl hI hJ (hf.trans hfd) hcols ht (fun i => by
    have hp := point (R i).feasible (R i).total hf hfd hr hr' hJ
    rw [(R i).cost] at hp
    exact ⟨hp.1,fun hc => (hp.2 hc).imp_right (fun hh => ⟨hh.1,hh.2.1⟩)⟩)
  have he' : (f : ℝ)+price d f r*(2*(d : ℝ)-d) = value d f r := by linarith only [he]
  rw [Nat.cast_two,he'] at h
  refine ⟨h.1,?_⟩
  intro hc
  obtain ⟨i,hs,hh⟩ := h.2 hc
  refine ⟨⟨i,hs⟩,?_⟩
  suffices aux : ∀ {p u : J → ℕ} (C : Row N q a (2*d) r f p u), u = p →
      p = (fun _ => d) → (∑ v, C.rate v) = value d f r → factor d f r ∣ a from
    aux (R i) hs.2.1 (funext hs.1) hh
  intro p u C hu hp hcost
  subst u
  subst p
  exact necessity C hJ hf hfd hr hr' hcost

end InfoTheory.PaperProofs.MdsConvertibleCodes.Middle
