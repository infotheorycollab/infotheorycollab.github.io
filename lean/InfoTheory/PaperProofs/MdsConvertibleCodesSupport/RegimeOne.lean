module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Floor
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Conversion

@[expose] public section
noncomputable section

/-! A common row converse for two and three output groups in regime one. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Slope
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {p u h : J → ℝ}
  {m f r d t P z G D b e Z g : ℝ}

structure Test (p u h : J → ℝ) (m f r d P D b e Z g : ℝ) : Prop where
  card : (Fintype.card J : ℝ) = m
  total : (∑ i, p i) = m*d
  sum : (∑ i, u i) = m*d-D
  potential : (∑ i, min (p i) d) = d+P
  sizes : ∀ i, 0 ≤ u i ∧ u i ≤ p i
  box : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1
  retired : 0 ≤ D
  base : 0 ≤ b
  slack : 0 ≤ e
  eq : Z = (r+D)*b+e
  cap : Z = r - ∑ i, min (u i) f*h i
  objective : g = (∑ i, (u i-min (u i) f)*h i)-e
  cut : ∀ i, (min (u i) r-min (u i) f)*h i ≤ Z-(r-min (u i) r)*b

def coeff (u f r G : ℝ) := r*(u-min u f)-G*min u f

omit [Fintype J] [DecidableEq J] in
private theorem active_big {u : ℝ} (hu : 0 ≤ u) (hG : 0 < G)
    (hw : 0 < coeff u f r G) : f < u := by
  by_contra! h
  unfold coeff at hw
  rw [min_eq_left h] at hw
  linarith only [hw,mul_nonneg hG.le hu]

omit [DecidableEq J] in
private theorem zero_gain (H : Data m f r d t P z G)
    (T : Test p u h m f r d P D b e Z g) (hz : Z ≤ 0) : g < G := by
  have he (i) : (u i-min (u i) f)*h i = 0 := by
    rcases le_or_gt (u i) f with hl | hl
    · simp [min_eq_left hl]
    have hc := T.cut i
    rw [min_eq_right hl.le] at hc
    have hpos := sub_pos.mpr (lt_min hl H.hr)
    have he : h i = 0 := le_antisymm (le_of_mul_le_mul_left
      (hc.trans (by rw [mul_zero]; exact (sub_le_self _ (mul_nonneg
        (sub_nonneg.mpr (min_le_right _ _)) T.base)).trans hz)) hpos) (T.box i).1
    rw [he,mul_zero]
  rw [T.objective]
  simp only [he,sum_const_zero]
  linarith only [T.slack,H.gain.2.2]

omit [DecidableEq J] in
private theorem capped_one
    (T : Test p u h m f r d P D b e Z g) (j : J) : u j ≤ m*d-P := by
  have h := single_le_sum (f := fun i => p i-min (p i) d)
    (fun i _ => sub_nonneg.mpr (min_le_left _ _)) (mem_univ j)
  rw [sum_sub_distrib,T.total,T.potential] at h
  linarith only [h,T.sizes j |>.2,min_le_right (p j) d]

private theorem all_long (H : Data m f r d t P z G)
    (T : Test p u h m f r d P D b e Z g) (hm : m = 3)
    (hact : ∀ i, 0 < coeff (u i) f r G) (j : J) (hj : r ≤ u j)
    (hrest : (∑ i ∈ univ.erase j, p i) < r) : g < G := by
  have hf := H.hf
  have hr := hf.trans H.hr
  have hbig (i) := active_big (T.sizes i).1 H.gain.2.2 (hact i)
  have hsmall (i) (hi : i ∈ univ.erase j) : p i < d :=
    ((single_le_sum (f := p) (fun i _ => (T.sizes i).1.trans (T.sizes i).2) hi).trans_lt
      hrest).trans_le H.hd
  have hsum := T.total
  rw [← sum_erase_add _ _ (mem_univ j)] at hsum
  have hd := hr.trans_le H.hd
  have hlarge : d ≤ p j := by linarith only [hsum,congrArg (· * d) hm,hrest,H.hd,hd]
  have hp := T.potential
  rw [← sum_erase_add _ _ (mem_univ j),min_eq_right hlarge,
    sum_congr rfl (g := p) (fun i hi => min_eq_left (hsmall i hi).le)] at hp
  have hP : P < r := by linarith only [hp,hrest]
  have hdiff := single_le_sum (f := fun i => p i-u i)
    (fun i _ => sub_nonneg.mpr (T.sizes i).2) (mem_univ j)
  rw [sum_sub_distrib,T.total,T.sum] at hdiff
  have hu : m*d-P ≤ u j+D := by linarith only [hdiff,hp,hsum]
  apply long_last H hm hP T.retired hu hj
  have he := T.cap
  simp only [min_eq_right (hbig _).le,← mul_sum] at he
  rw [← sum_erase_add _ h (mem_univ j)] at he
  have hc := T.cut j
  rw [min_eq_right hj,min_eq_right (hbig j).le] at hc
  have hbase : r*h j+f*(∑ i ∈ univ.erase j, h i) ≤ r := by linarith only [hc,he]
  have hG : u j-f ≤ G := by
    rw [H.hG]
    linarith only [capped_one T j,mul_le_of_le_one_left H.hP H.rate.2.1.le]
  have hpt (i) (_ : i ∈ univ.erase j) :
      (r*(u i-f)-f*(u j-f))*h i ≤ r*(u i-f)-f*(u j-f) := by
    have hi := hact i
    unfold coeff at hi
    rw [min_eq_right (hbig i).le] at hi
    exact mul_le_of_le_one_right (by linarith only [hi,mul_le_mul_of_nonneg_left hG hf.le])
      (T.box i).2
  have hh' := sum_le_sum (s := univ.erase j) (fun i hi => show
      r*((u i-f)*h i)-f*(u j-f)*h i ≤ r*(u i-f)-f*(u j-f) by
        linarith only [hpt i hi])
  have hcard : ((univ.erase j).card : ℝ) = 2 := by
    have hq : Fintype.card J = 3 := by exact_mod_cast T.card.trans hm
    simp [hq]
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hcard] at hh'
  have hobj := T.objective
  simp only [min_eq_right (hbig _).le] at hobj
  rw [← sum_erase_add _ _ (mem_univ j)] at hobj
  have ht := T.sum
  rw [← sum_erase_add _ _ (mem_univ j)] at ht
  rw [hm] at ht ⊢
  linarith only [hh',congrArg (r*·) hobj,congrArg (r*·) ht,
    mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr (hbig j).le),mul_nonneg hr.le T.slack]

private theorem too_short (H : Data m f r d t P z G)
    (T : Test p u h m f r d P D b e Z g) (hm : m ≤ 3)
    (A : Finset J) (ha : ∀ i ∈ A, 0 < coeff (u i) f r G)
    (hl : r < ∑ i ∈ A, (r-min (p i) r)) (j : J) (hj : j ∈ A) (hrj : r ≤ u j) :
    g < G := by
  have hpos := H.hf.trans H.hr
  have hp : r ≤ p j := hrj.trans (T.sizes j).2
  rw [← sum_erase_add _ _ hj,min_eq_right hp,sub_self,add_zero,sum_sub_distrib,
    sum_const,nsmul_eq_mul] at hl
  have hsum : 0 ≤ ∑ i ∈ A.erase j, min (p i) r := sum_nonneg fun i _ =>
    le_min ((T.sizes i).1.trans (T.sizes i).2) hpos.le
  have hcard : 2 ≤ (A.erase j).card := by
    by_contra! h
    have hc : ((A.erase j).card : ℝ) ≤ 1 := by exact_mod_cast (show (A.erase j).card ≤ 1 by omega)
    linarith only [hl,hsum,mul_le_of_le_one_left hpos.le hc]
  have hj' : Fintype.card J ≤ 3 := by exact_mod_cast T.card.trans_le hm
  have hA : A = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ]; rw [card_erase_of_mem hj] at hcard; omega)
  subst A
  have hh : Fintype.card J = 3 := by
    rw [card_erase_of_mem hj,card_univ] at hcard; omega
  have hm' : m = 3 := by rw [← T.card,hh]; norm_num
  have hh' : ((univ.erase j).card : ℝ) = 2 := by simp [hh]
  rw [hh'] at hl
  have hrest : ∑ i ∈ univ.erase j, min (p i) r < r := by linarith only [hl]
  have hpt (i) (hi : i ∈ univ.erase j) : min (p i) r = p i := by
    have hs := single_le_sum (f := fun t => min (p t) r)
      (fun t _ => le_min ((T.sizes t).1.trans (T.sizes t).2) hpos.le) hi
    exact min_eq_left (le_of_not_ge (fun h => (hs.trans_lt hrest).ne (min_eq_right h)))
  rw [sum_congr rfl hpt] at hrest
  exact all_long H T hm' (fun i => ha i (mem_univ _)) j hrj hrest


private theorem short_cost (H : Data m f r d t P z G)
    (T : Test p u h m f r d P D b e Z g) (A : Finset J) :
    (∑ i ∈ A, (r-min (u i) r)) ≤ D+(z+(∑ i ∈ Aᶜ, u i)-(m-A.card)*d) := by
  have hpt (i) (_ : i ∈ A) : r-min (u i) r ≤ d-u i+(p i-min (p i) d) := by
    rcases le_total r (u i) with h | h
    · rw [min_eq_right h]
      linarith only [(T.sizes i).2,min_le_right (p i) d]
    rw [min_eq_left h]
    linarith only [H.hd,min_le_left (p i) d]
  have hle := sum_le_sum hpt
  rw [sum_add_distrib,sum_sub_distrib (fun _ => d) u,sum_const,nsmul_eq_mul] at hle
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ A) (f := fun i => p i-min (p i) d)
    (fun i _ _ => sub_nonneg.mpr (min_le_left _ _))
  rw [sum_sub_distrib,sum_sub_distrib,T.total,T.potential,← sum_sub_distrib] at hs
  have hu := sum_add_sum_compl A u
  rw [T.sum] at hu
  linarith only [hle,hs,hu,H.hze]

set_option maxHeartbeats 900000 in
theorem estimate (H : Data m f r d t P z G)
    (T : Test p u h m f r d P D b e Z g) (hm : m ≤ 3) (hP : 0 < P) :
    g ≤ G ∧ (g = G → z = 0 ∧ D = 0) := by
  have hf := H.hf
  have hr := hf.trans H.hr
  have hG := H.gain.2.2
  rcases le_or_gt Z 0 with hz | hp
  · have h := zero_gain H T hz
    exact ⟨h.le,fun he => False.elim (h.ne he)⟩
  let A := univ.filter fun i => 0 < coeff (u i) f r G
  let W := ∑ i ∈ A, coeff (u i) f r G*h i
  have ha (i) (hi : i ∈ A) : 0 < coeff (u i) f r G := (mem_filter.mp hi).2
  have hbig (i) (hi : i ∈ A) := active_big (T.sizes i).1 hG (ha i hi)
  have hg : r*(g-G) ≤ W-G*Z-r*e := by
    have hrest : (∑ i ∈ Aᶜ, coeff (u i) f r G*h i) ≤ 0 := sum_nonpos fun i hi =>
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun hw => mem_compl.mp hi
        (mem_filter.mpr ⟨mem_univ _,hw⟩)) (T.box i).1
    have heq : (∑ i, coeff (u i) f r G*h i) ≤ W :=
      (sum_add_sum_compl A _).symm.trans_le (add_le_of_nonpos_right hrest)
    have hw : (∑ i, coeff (u i) f r G*h i) =
        r*(∑ i, (u i-min (u i) f)*h i)-G*(∑ i, min (u i) f*h i) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold coeff; ring
    rw [hw] at heq
    rw [T.objective,T.cap]
    linarith only [heq]
  rcases A.eq_empty_or_nonempty with he | hne
  · have hz : W = 0 := by simp [W,he]
    have hh : g < G := by
      apply lt_of_mul_lt_mul_left _ hr.le
      linarith only [hg,hz,mul_pos hG hp,mul_nonneg hr.le T.slack]
    exact ⟨hh.le,fun h => False.elim (hh.ne h)⟩
  have hA : 1 ≤ (A.card : ℝ) := by exact_mod_cast (show 1 ≤ A.card from card_pos.mpr hne)
  have hZ : r*b ≤ Z := by
    rw [T.eq]
    linarith only [mul_nonneg T.retired T.base,T.slack]
  have hpt (i) (hi : i ∈ A) :
      (r-f)*(coeff (u i) f r G*h i) ≤ (r*(u i-f)-G*f)*Z+
        r*(r-min (u i) r)*(Z-(r-f)*b) := by
    have hw := ha i hi
    have hc := T.cut i
    unfold coeff at hw ⊢
    rw [min_eq_right (hbig i hi).le] at hw hc ⊢
    exact singleton hf H.hr (hbig i hi) hG.le T.base hZ hc hw.le
  rcases le_or_gt (∑ i ∈ A, (r-min (p i) r)) r with hl | hl
  · have hd : (∑ i ∈ A, (r-min (u i) r)) ≤ D+r := by
      have h₁ := sum_le_sum (s := A) fun i _ =>
        show r-min (u i) r ≤ (p i-u i)+(r-min (p i) r) by
          rcases le_total r (u i) with h | h
          · rw [min_eq_right h]; linarith only [(T.sizes i).2,min_le_right (p i) r]
          rw [min_eq_left h]; linarith only [min_le_left (p i) r]
      rw [sum_add_distrib] at h₁
      have h₂ := sum_le_sum_of_subset_of_nonneg (subset_univ A) (f := fun i => p i-u i)
        (fun i _ _ => sub_nonneg.mpr (T.sizes i).2)
      rw [sum_sub_distrib,sum_sub_distrib,T.total,T.sum,← sum_sub_distrib] at h₂
      linarith only [h₁,h₂,hl]
    have hw := sum_le_sum hpt
    rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,
      ← mul_sum,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      ← mul_sum] at hw
    have hu := sum_add_sum_compl A u
    rw [T.sum] at hu
    apply general H hA hP (sum_nonneg fun i _ => (T.sizes i).1) (short_cost H T A)
      hd (sum_nonneg fun i _ => sub_nonneg.mpr (min_le_right _ _)) T.retired T.base T.slack
      T.eq hp _ hg
    unfold W
    linarith only [hw,congrArg (fun x => r*x*Z) hu]
  by_cases hj : ∃ j ∈ A, r ≤ u j
  · obtain ⟨j,hj,hj'⟩ := hj
    have h := too_short H T hm A ha hl j hj hj'
    exact ⟨h.le,fun he => False.elim (h.ne he)⟩
  push Not at hj
  have hmax (i) (hi : i ∈ A) : 0 < r*(r-f)-G*f := by
    have hw := ha i hi
    unfold coeff at hw
    rw [min_eq_right (hbig i hi).le] at hw
    linarith only [hw,mul_lt_mul_of_pos_left (hj i hi) hr]
  have hpt' (i) (hi : i ∈ A) : (r-f)*(coeff (u i) f r G*h i) ≤
      (r*(r-f)-G*f)*Z := by
    have hw := hpt i hi
    rw [min_eq_left (hj i hi).le] at hw
    linarith only [hw,mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr (hj i hi).le))
      (mul_nonneg (sub_nonneg.mpr H.hr.le) T.base)]
  have hw := sum_le_sum hpt'
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hw
  have hz : 0 < z := by
    have hle := sum_le_sum (s := A) (fun i _ =>
      show r-min (p i) r ≤ d-min (p i) d by
        rcases le_total (p i) r with h | h
        · rw [min_eq_left h,min_eq_left (h.trans H.hd)]; exact sub_le_sub H.hd le_rfl
        rw [min_eq_right h]; linarith only [min_le_right (p i) d])
    have h₁ := sum_le_sum_of_subset_of_nonneg (subset_univ A) (f := fun i => d-min (p i) d)
      (fun i _ _ => sub_nonneg.mpr (min_le_right _ _))
    rw [sum_sub_distrib,sum_sub_distrib,T.potential,← sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,T.card] at h₁
    linarith only [hle,h₁,H.hze,hl,hr]
  obtain ⟨j,hj⟩ := hne
  have hsm : (A.card : ℝ) ≤ m := (Nat.cast_le.mpr (card_le_univ A)).trans_eq T.card
  have hh := short_only H hz hsm hp T.slack (hmax j hj).le hw hg
  exact ⟨hh.le,fun he => False.elim (hh.ne he)⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes.Slope

/-! Low redundancy: sharp slope, global partition bound, uniqueness
and the integral constraint from a tight cut. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J I N : Type} [Fintype J] [DecidableEq J] [Fintype I]
  [Fintype N] [DecidableEq N] {m r f d b a q : ℕ} {p u : J → ℕ}
  {x : ℝ} {h : J → ℝ}

def slope (m d r f : ℕ) : ℝ :=
  f*((m : ℝ)*d+r-f)/(d*((r : ℝ)+(m-1 : ℝ)*f))

omit [DecidableEq J] in
theorem max_size (hm : 2 ≤ m) (hJ : Fintype.card J = m)
    (hs : ∑ i, p i = m*d) : ∃ j, d ≤ p j := by
  by_contra! he
  have hle := sum_lt_sum_of_nonempty (show (univ : Finset J).Nonempty from
    card_pos.mp (by rw [card_univ,hJ]; omega)) (fun i _ => he i)
  rw [hs,sum_const,card_univ,hJ,smul_eq_mul] at hle
  exact hle.false

omit [DecidableEq J] in
theorem uniform_eq (hJ : Fintype.card J = m) (hs : ∑ i, p i = m*d)
    (he : charge d p = m*d) : ∀ i, p i = d := by
  have h₀ : (∑ i, min (p i) d) = ∑ i, p i := he.trans hs.symm
  have h₁ : (∑ i, min (p i) d) = ∑ _i : J, d := by simpa [charge,hJ] using he
  intro i
  exact ((sum_eq_sum_iff_of_le (fun j _ => min_le_left (p j) d)).mp h₀ i (mem_univ _)).symm.trans
    ((sum_eq_sum_iff_of_le (fun j _ => min_le_right (p j) d)).mp h₁ i (mem_univ _))

theorem concentrated (h : ∃ j, d ≤ p j) (he : charge d p = d) (hd : 0 < d)
    (hs : ∑ i, p i = m*d) :
    ∃ j, p j = m*d ∧ ∀ i, i ≠ j → p i = 0 := by
  obtain ⟨j,hj⟩ := h
  have he' : (∑ i ∈ univ.erase j, min (p i) d) = 0 := by
    unfold charge at he
    rw [← sum_erase_add _ _ (mem_univ j),min_eq_right hj] at he
    omega
  have hzero (i : J) (hi : i ≠ j) : p i = 0 := by
    have hh := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (min (p i) d))).mp he'
      i (mem_erase.mpr ⟨hi,mem_univ _⟩)
    omega
  rw [sum_eq_single j (fun i _ hi => hzero i hi) (by simp)] at hs
  exact ⟨j,hs,hzero⟩

omit [DecidableEq J] in
theorem slope_data (hm : 2 ≤ m) (hJ : Fintype.card J = m)
    (hf : 0 < f) (hr : f < r) (hd : r ≤ d) (hs : ∑ i, p i = m*d) :
    Slope.Data m f r d (slope m d r f) ((charge d p : ℝ)-d)
      ((m : ℝ)*d-charge d p) ((m : ℝ)*d-f-slope m d r f*((charge d p : ℝ)-d)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd' := (hf.trans hr).trans_le hd
  obtain ⟨j,hj⟩ := max_size hm hJ hs
  have hle : d ≤ charge d p := by
    have h := single_le_sum (fun i _ => Nat.zero_le (min (p i) d)) (mem_univ j)
    rwa [min_eq_right hj] at h
  have hge : charge d p ≤ m*d := (sum_le_sum fun i _ => min_le_left (p i) d).trans_eq hs
  refine ⟨hm',Nat.cast_pos.mpr hf,Nat.cast_lt.mpr hr,Nat.cast_le.mpr hd,
    sub_nonneg.mpr (Nat.cast_le.mpr hle),sub_nonneg.mpr (by exact_mod_cast hge),by ring,?_,rfl⟩
  have hm1 : 0 < (m : ℝ)-1 := by linarith only [hm']
  unfold slope
  rw [mul_assoc]
  exact div_mul_cancel₀ _ (by positivity)

theorem singleton_cut (F : Feasible r f p u x h) (j : J) :
    (min (u j : ℝ) r-min (u j : ℝ) f)*h j ≤
      ((r : ℝ) - ∑ i, min (u i : ℝ) f*h i)-(r-min (u j : ℝ) r)*x := by
  have H := F.me {j} (fun _ => min (u j) r) (by
    intro i hi; rw [mem_singleton.mp hi]; exact min_le_left _ _) (by simp)
  have hset : ({j} : Finset J)ᶜ = univ.erase j := by ext; simp
  rw [sum_singleton,hset,Nat.cast_min] at H
  simp only [Nat.cast_min] at H
  rw [← sum_erase_add _ _ (mem_univ j)]
  linarith only [H]

theorem low_point (hm : 2 ≤ m) (hm' : m ≤ 3) (hJ : Fintype.card J = m)
    (hf : 0 < f) (hr : f < r) (hd : r ≤ d) (hs : ∑ i, p i = m*d)
    (F : Feasible r f p u x h) :
    (f : ℝ)+slope m d r f*((charge d p : ℝ)-d) ≤ readCost r p u x h ∧
    (readCost r p u x h = (f : ℝ)+slope m d r f*((charge d p : ℝ)-d) →
      (charge d p = d ∨ (∀ i, p i = d) ∧ u = p)) := by
  have H := slope_data hm hJ hf hr hd hs
  rcases H.hP.eq_or_lt with he | he
  · have hc : charge d p = d := by exact_mod_cast sub_eq_zero.mp he.symm
    rw [hc,sub_self,mul_zero,add_zero]
    obtain ⟨i,hi⟩ := max_size hm hJ hs
    have hle := single_le_sum (fun j _ => Nat.zero_le (min (p j) f)) (mem_univ i)
    rw [min_eq_right (hr.le.trans (hd.trans hi))] at hle
    obtain ⟨h₁,h₂⟩ := basic_lp F
    exact ⟨(Nat.cast_le.mpr hle).trans (h₂.trans h₁),fun _ => Or.inl rfl⟩
  let Z := (r : ℝ)-∑ i, min (u i : ℝ) f*h i
  let e := Z-((r : ℝ)+retired p u)*x
  have he' : 0 ≤ e := by
    have hc := F.c0
    simp only [Nat.cast_min] at hc
    unfold e Z
    linarith only [hc]
  have hs' : (∑ i, (p i : ℝ)) = (m : ℝ)*d := by exact_mod_cast hs
  have hc : (∑ i, min (p i : ℝ) d) = (charge d p : ℝ) := by simp [charge]
  have T : Slope.Test (fun i => (p i : ℝ)) (fun i => (u i : ℝ)) h
      m f r d ((charge d p : ℝ)-d) (retired p u) x e Z ((m : ℝ)*d-readCost r p u x h) := by
    refine ⟨by exact_mod_cast hJ,hs',?_,by linarith only [hc],
      fun i => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (F.sub i)⟩,F.box,retired_nonneg F.sub,
      F.base.1,he',by unfold e; ring,rfl,?_,singleton_cut F⟩
    · rw [retired,sum_sub_distrib,hs']; ring
    rw [read_loss,hs']
    unfold e Z
    simp only [sub_mul,sum_sub_distrib]
    ring
  obtain ⟨h₁,h₂⟩ := Slope.estimate H T (by exact_mod_cast hm') he
  refine ⟨by linarith only [h₁],?_⟩
  intro hcost
  obtain ⟨hz,hD⟩ := h₂ (by linarith only [hcost])
  have hcap : charge d p = m*d := by exact_mod_cast (sub_eq_zero.mp hz).symm
  refine Or.inr ⟨uniform_eq hJ hs hcap,?_⟩
  ext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr
    (Nat.cast_le.mpr (F.sub j) : (u j : ℝ) ≤ p j))).mp hD i (mem_univ i)
  exact_mod_cast (sub_eq_zero.mp hi).symm



def lowValue (m d r f : ℕ) := (f : ℝ)+slope m d r f*((m : ℝ)*d-d)

theorem low_formula (hm : 2 ≤ m) (hf : 0 < f) (hr : f < r) (hd : r ≤ d) :
    lowValue m d r f * ((r : ℝ)+((m : ℝ)-1)*f) =
      m*(f : ℝ)*(((m : ℝ)-1)*d+r) := by
  have H := slope_data hm (Fintype.card_fin m) hf hr hd (p := pieces m d) (by simp [pieces])
  unfold lowValue
  linarith only [congrArg (fun w => ((m : ℝ)-1)*w) H.ht]

theorem low_tight (hm : 2 ≤ m) (hJ : Fintype.card J = m)
    (hf : 0 < f) (hr : f < r) (hd : r ≤ d)
    (F : Feasible r f (fun _ : J => d) (fun _ => d) x h)
    (he : readCost r (fun _ => d) (fun _ => d) x h = lowValue m d r f) :
    (r : ℝ)*x+(∑ j, (f : ℝ)*h j) = r ∧
      ∀ j, ((r : ℝ)+((m : ℝ)-1)*f)*h j = r := by
  have hfd := hr.trans_le hd
  let B := (r : ℝ)+((m : ℝ)-1)*f
  have hm' : 0 < (m : ℝ)-1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hr' := (Nat.cast_pos.mpr (hf.trans hr) : 0 < (r : ℝ))
  have hf' := (Nat.cast_pos.mpr hf : 0 < (f : ℝ))
  have hB : 0 < B := by unfold B; positivity
  have hp (j) (_ : j ∈ univ) :
      ((r : ℝ)-f)*h j+f*(∑ i, h i) ≤ r := by
    have hh := singleton_cut F j
    simp only [min_eq_right (Nat.cast_le.mpr hd : (r : ℝ) ≤ d),
      min_eq_right (Nat.cast_le.mpr hfd.le : (f : ℝ) ≤ d),← mul_sum] at hh
    linarith only [hh]
  have hs := sum_le_sum hp
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,hJ,nsmul_eq_mul] at hs
  have hc := F.c0
  simp only [retired_self,add_zero,min_eq_right hfd.le,← mul_sum] at hc
  rw [read_loss,retired_self,add_zero,sum_const,card_univ,hJ,nsmul_eq_mul,← mul_sum] at he
  have heq : B*(∑ i, h i) = m*(r : ℝ) := by
    refine le_antisymm (by unfold B; linarith only [hs]) ?_
    have hx : (m : ℝ)*d-((d : ℝ)-f)*(∑ i, h i) ≤ lowValue m d r f :=
      by linarith only [he,hc]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (Nat.cast_lt.mpr hfd : (f : ℝ) < d))
    have hh := mul_le_mul_of_nonneg_left hx hB.le
    unfold B at hh ⊢
    linarith only [hh,low_formula hm hf hr hd]
  have ht : (r : ℝ)*x+f*(∑ j, h j) = r := by
    apply mul_left_cancel₀ hB.ne'
    have he' := congrArg (· * B) he
    have hs' := congrArg (fun v => ((d : ℝ)-f)*v) heq
    unfold B at he' hs' ⊢
    linarith only [he',hs',low_formula hm hf hr hd]
  refine ⟨by rw [← mul_sum]; exact ht,?_⟩
  have hsum : (∑ j, (((r : ℝ)-f)*h j+f*(∑ i, h i))) = ∑ _j : J, (r : ℝ) := by
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,hJ,nsmul_eq_mul]
    unfold B at heq
    linarith only [heq]
  intro j
  have hj := (sum_eq_sum_iff_of_le hp).mp hsum j (mem_univ j)
  apply mul_left_cancel₀ (sub_pos.mpr (Nat.cast_lt.mpr hr : (f : ℝ) < r)).ne'
  have hh := congrArg (B*·) hj
  have hh' := congrArg ((f : ℝ)*·) heq
  unfold B at hh hh'
  linarith only [hh,hh']

theorem low_necessary (C : Row N q a (m*d) r f (fun _ : J => d) (fun _ => d))
    (hm : 2 ≤ m) (hJ : Fintype.card J = m) (hf : 0 < f) (hr : f < r) (hd : r ≤ d)
    (he : (∑ i, C.rate i) = lowValue m d r f) :
    (r+(m-1)*f)/Nat.gcd r ((m-1)*f) ∣ a := by
  obtain ⟨ht,hj⟩ := low_tight hm hJ hf hr hd C.feasible (C.cost.trans he)
  obtain ⟨j,_⟩ := card_pos.mp (show 0 < (univ : Finset J).card by rw [card_univ,hJ]; omega)
  have hu := (C.active r C.vr (fun _ => f) (fun _ => (hr.trans_le hd).le)
    ∅ (fun _ _ => le_rfl) (Or.inl ⟨rfl,le_rfl⟩) ht).2 j hf (hr.trans_le hd)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (C.g j).card by rw [C.gc]; exact (hf.trans hr).trans_le hd)
  have hh := hu v hv
  have h := hj j
  unfold Row.deficit at h
  have hdiv : r+(m-1)*f ∣ r*a := by
    refine ⟨a-C.len v,?_⟩
    have hma : 1 ≤ m := by omega
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hma,Nat.cast_one,
      Nat.cast_sub (C.bound v),hh]
    linarith only [congrArg (· * (a : ℝ)) h]
  have hs := reduce_divisor (by omega : 0 < r+(m-1)*f) hdiv
  rwa [Nat.gcd_self_add_right] at hs

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! A strict per-row slope singles out the staggered partition. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J I N : Type} [Fintype J] [DecidableEq J] [Fintype I]
  [Fintype N] [DecidableEq N] {m r f d b a q : ℕ} {P U : I → J → ℕ}
  (R : ∀ i, Row N q a (m*d) r f (P i) (U i))

def Shape (d : ℕ) (P U : I → J → ℕ) (i : I) : Prop :=
  (∀ j, P i j = d) ∧ U i = P i ∧
    ∀ t, t ≠ i → ∃ j, P t j = Fintype.card J*d ∧ ∀ l, l ≠ j → P t l = 0

theorem aggregate (hm : 2 ≤ m) (hI : Fintype.card I = b*m+1) (hJ : Fintype.card J = m)
    (hd : 0 < d) (hcols : ∀ j, ∑ i, P i j = (b*m+1)*d) {t : ℝ} (ht : 0 < t)
    (hrow : ∀ i, (f : ℝ)+t*((charge d (P i) : ℝ)-d) ≤ (∑ v, (R i).rate v) ∧
      ((∑ v, (R i).rate v) = (f : ℝ)+t*((charge d (P i) : ℝ)-d) →
        charge d (P i) = d ∨ (∀ j, P i j = d) ∧ U i = P i)) :
    (b : ℝ)*m*f+(f+t*((m : ℝ)*d-d)) ≤ readTotal R ∧
    (readTotal R = (b : ℝ)*m*f+(f+t*((m : ℝ)*d-d)) →
      ∃ i, Shape d P U i ∧ (∑ v, (R i).rate v) = f+t*((m : ℝ)*d-d)) := by
  classical
  have hcap (i : I) : d ≤ charge d (P i) := by
    obtain ⟨j,hj⟩ := max_size hm hJ (R i).total
    have h := single_le_sum (fun j _ => Nat.zero_le (min (P i j) d)) (mem_univ j)
    rwa [min_eq_right hj] at h
  have hp (i : I) (j : J) : P i j ≤ m*d :=
    (single_le_sum (fun j _ => Nat.zero_le (P i j)) (mem_univ j)).trans_eq (R i).total
  have hsum : (b*m+m)*d ≤ ∑ i, charge d (P i) := by
    have hh := sum_le_sum (s := univ) fun j _ => capped_column (by omega : 1 ≤ m)
      (fun i => P i j) (fun i => hp i j) (hcols j)
    rw [sum_const,smul_eq_mul,card_univ,hJ,sum_comm] at hh
    rw [show (b*m+m)*d = m*((b+1)*d) by ring]
    exact hh
  let w (i) : ℝ := (charge d (P i) : ℝ)-d
  have hs : (m : ℝ)*d-d ≤ ∑ i, w i := by
    unfold w
    rw [sum_sub_distrib,sum_const,card_univ,hI,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul]
    have h : ((b : ℝ)*m+m)*d ≤ ∑ i, (charge d (P i) : ℝ) := by exact_mod_cast hsum
    linarith only [h]
  have hsum' : (∑ i, (f+t*w i)) = (b : ℝ)*m*f+f+t*∑ i, w i := by
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,hI,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul]; ring
  have hle := sum_le_sum (s := univ) fun i _ => (hrow i).1
  have hlo : (b : ℝ)*m*f+(f+t*((m : ℝ)*d-d)) ≤ ∑ i, (f+t*w i) := by
    rw [hsum']; linarith only [mul_le_mul_of_nonneg_left hs ht.le]
  refine ⟨hlo.trans hle,?_⟩
  intro he
  have htot := hlo.antisymm (hle.trans_eq he)
  have htot' : ∑ i, w i = (m : ℝ)*d-d := by
    rw [hsum'] at htot
    apply mul_left_cancel₀ ht.ne'
    linarith only [htot]
  have hcost (i : I) : (∑ v, (R i).rate v) = f+t*w i :=
    ((sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => (hrow i).1)).mp
      (he.trans htot).symm i (mem_univ _)).symm
  have hw (i) : 0 ≤ w i := sub_nonneg.mpr (Nat.cast_le.mpr (hcap i))
  have hex : ∃ i, 0 < w i := by
    by_contra! hh
    have hu := sum_nonpos (s := univ) fun i _ => hh i
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hm)
    linarith only [hu,htot',mul_lt_mul_of_pos_right hm' (Nat.cast_pos.mpr hd : 0 < (d : ℝ))]
  obtain ⟨i,hi⟩ := hex
  have hx : charge d (P i) ≠ d := fun h => hi.ne' (sub_eq_zero.mpr (by exact_mod_cast h))
  obtain ⟨hpi,hui⟩ := ((hrow i).2 (hcost i)).resolve_left hx
  have heq : w i = (m : ℝ)*d-d := by simp [w,charge,hpi,hJ]
  refine ⟨i,⟨hpi,hui,?_⟩,by rw [hcost,heq]⟩
  intro l hl
  rw [← sum_erase_add _ _ (mem_univ i),heq] at htot'
  have hz : (∑ j ∈ univ.erase i, w j) = 0 := by linarith only [htot']
  have he' := (sum_eq_zero_iff_of_nonneg fun j _ => hw j).mp hz l (mem_erase.mpr ⟨hl,mem_univ _⟩)
  rw [hJ]
  exact concentrated (max_size hm hJ (R l).total) (by exact_mod_cast sub_eq_zero.mp he') hd
    (R l).total

theorem regime_one (hm : 2 ≤ m) (hm' : m ≤ 3)
    (hI : Fintype.card I = b*m+1) (hJ : Fintype.card J = m)
    (hf : 0 < f) (hr : f < r) (hd : r ≤ d)
    (hcols : ∀ j, ∑ i, P i j = (b*m+1)*d) :
    (b : ℝ)*m*f+lowValue m d r f ≤ readTotal R ∧
    (readTotal R = (b : ℝ)*m*f+lowValue m d r f →
      (∃ i, Shape d P U i) ∧ (r+(m-1)*f)/Nat.gcd r ((m-1)*f) ∣ a) := by
  have h := aggregate R hm hI hJ ((hf.trans hr).trans_le hd) hcols
    (slope_data hm (Fintype.card_fin m) hf hr hd (p := pieces m d) (by simp [pieces])).rate.1
    (fun i => by
      have hw := low_point hm hm' hJ hf hr hd (R i).total (R i).feasible
      rwa [(R i).cost] at hw)
  refine ⟨h.1,?_⟩
  intro he
  obtain ⟨i,hshape,hcost⟩ := h.2 he
  refine ⟨⟨i,hshape⟩,?_⟩
  have hp : P i = fun _ => d := funext hshape.1
  suffices haux : ∀ {p u : J → ℕ} (C : Row N q a (m*d) r f p u), u = p →
      p = (fun _ => d) → (∑ v, C.rate v) = lowValue m d r f →
      (r+(m-1)*f)/Nat.gcd r ((m-1)*f) ∣ a from haux (R i) hshape.2.1 hp hcost
  intro p u C hu hp' hc
  subst u
  subst p
  exact low_necessary C hm hJ hf hr hd hc

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! High-redundancy rigidity and the tie at four times the group size. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {I J N : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype N] [DecidableEq N] {m b d f r q a : ℕ} {P U : I → J → ℕ}

omit [DecidableEq J] in
theorem charge_count (p : J → ℕ) (h : ∀ i, p i = 0 ∨ d ≤ p i) :
    charge d p = degree p*d := by
  unfold charge degree
  rw [← smul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases eq_zero_or_pos (p i) with hi | hi
  · simp [hi]
  simp [hi,min_eq_right ((h i).resolve_left hi.ne')]

theorem high_unique (R : ∀ i, Row N q a (m*d) r f (P i) (U i))
    (hm : 2 ≤ m) (hI : Fintype.card I = b*m+1) (hJ : Fintype.card J = m)
    (hf : 0 < f) (hfd : f < d) (hr : m*d ≤ r)
    (hr' : m = 2 ∨ (m = 3 ∧ r < 4*d))
    (hcols : ∀ j, ∑ i, P i j = (b*m+1)*d)
    (he : readTotal R = ((b*m+m : ℕ) : ℝ)*f) :
    ∃ i, Shape d P U i := by
  classical
  obtain ⟨hbig,hu,hrow,i,j,ht,hj,h⟩ := (high_bound R hm hI hJ hf hfd hcols).2 he
  have hp (v w) := (hbig v w).imp_right (fun h => hfd.trans_le h)
  have hd := hf.trans hfd
  have hs : degree (P i) ≤ m := (card_le_univ _).trans_eq hJ
  have heq : degree (P i) = m := by
    rcases hr' with htwo | ⟨hthree,hr'⟩
    · omega
    by_contra hbad
    have hi : degree (P i) = 2 := by omega
    have hh := (R i).floor_necessary (hp i) (hrow i) j (hfd.trans_le hj) (by omega)
    rw [charge_degree _ (hp i),hi,Nat.mul_assoc] at hh
    rw [hi,hthree] at h
    have h2 : P i j = 2*d := by omega
    rw [h2] at hh
    have ha : 0 < f*a := Nat.mul_pos hf (R i).packet
    have hle : f*a ≤ (r-2*d)*(f*a/(2*d)) := by omega
    have hq : 0 < f*a/(2*d) := Nat.pos_of_mul_pos_left (ha.trans_le hle)
    have hlt := Nat.mul_lt_mul_of_pos_right (by omega : r-2*d < 2*d) hq
    exact (hle.trans_lt (hlt.trans_le (Nat.mul_div_le _ _))).false
  have hpi : ∀ j, P i j = d :=
    uniform_eq hJ (R i).total (by rw [charge_count _ (hbig i),heq])
  have hsum : ∑ l, charge f (P l) = (b*m+m)*f := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum,Nat.cast_mul,← he]
    exact sum_congr rfl fun l _ => (hrow l).symm
  have hlow (l : I) (_ : l ∈ univ.erase i) : f ≤ charge f (P l) := by
    obtain ⟨w,hw⟩ := max_size hm hJ (R l).total
    have hh := single_le_sum (fun t _ => Nat.zero_le (min (P l t) f)) (mem_univ w)
    rwa [min_eq_right (hfd.le.trans hw)] at hh
  have he' : (∑ l ∈ univ.erase i, f) = ∑ l ∈ univ.erase i, charge f (P l) := by
    rw [← sum_erase_add _ _ (mem_univ i),charge_degree _ (hp i),heq,add_mul] at hsum
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,hI,Nat.add_sub_cancel]
    omega
  refine ⟨i,hpi,congrFun hu i,?_⟩
  intro l hl
  have hcharge := (sum_eq_sum_iff_of_le hlow).mp he' l (mem_erase.mpr ⟨hl,mem_univ _⟩)
  rw [charge_degree _ (hp l)] at hcharge
  have hdeg : degree (P l) = 1 :=
    Nat.eq_of_mul_eq_mul_right hf (hcharge.symm.trans (one_mul f).symm)
  rw [hJ]
  refine concentrated (max_size hm hJ (R l).total) ?_ hd (R l).total
  · rw [charge_count _ (hbig l),hdeg,one_mul]

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! On the balanced split row the low-redundancy optimum forces
all matches, for any number of groups. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J N : Type} [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
  {r f d m q a : ℕ} {u : J → ℕ} {h : J → ℝ} {b : ℝ}

private theorem scaled_gain {u f r d : ℝ} (hf : 0 < f) (hr : f ≤ r) (hd : r ≤ d)
    (hu : u ≤ d) (hu' : 0 ≤ u) : r*(u-min u f) ≤ (d-f)*min u r := by
  rcases le_or_gt u f with h|h
  · rw [min_eq_left h,sub_self,mul_zero,min_eq_left (h.trans hr)]
    exact mul_nonneg (sub_nonneg.mpr (hr.trans hd)) hu'
  rw [min_eq_right h.le]
  rcases le_total u r with ht|ht
  · rw [min_eq_left ht]
    linarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_right hu hf.le]
  rw [min_eq_right ht]
  linarith only [mul_le_mul_of_nonneg_right hu (hf.le.trans hr)]

set_option maxHeartbeats 800000 in
theorem balanced_forced (hm : 2 ≤ m) (hJ : Fintype.card J = m)
    (hf : 0 < f) (hr : f < r) (hd : r ≤ d)
    (F : Feasible r f (fun _ : J => d) u b h) :
    lowValue m d r f ≤ readCost r (fun _ => d) u b h ∧
    (readCost r (fun _ => d) u b h = lowValue m d r f → u = fun _ => d) := by
  let z i := ((u i : ℝ)-min (u i : ℝ) f)*h i
  let c i := min (u i : ℝ) f*h i
  let Z := ∑ i, z i
  let C := ∑ i, c i
  let B := (r : ℝ)+((m : ℝ)-1)*f
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ)-1 := by linarith only [hm']
  have fp : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have fr : (f : ℝ) < r := Nat.cast_lt.mpr hr
  have rd : (r : ℝ) ≤ d := Nat.cast_le.mpr hd
  have rp := fp.trans fr
  have dp := sub_pos.mpr (fr.trans_le rd)
  have bp : 0 < B := by unfold B; positivity
  have hu (i) : (u i : ℝ) ≤ d := Nat.cast_le.mpr (F.sub i)
  have cap (i) (_ : i ∈ univ) : (f : ℝ)*z i ≤ (d-f : ℝ)*c i := by
    unfold z c
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (scaled_gain fp le_rfl (fr.le.trans rd) (hu i) (Nat.cast_nonneg _)) (F.box i).1
  have cut (i) (_ : i ∈ univ) :
      (r : ℝ)*z i+(d-f : ℝ)*(C-c i) ≤ r*(d-f : ℝ) := by
    have hc : min (u i : ℝ) r*h i+(C-c i) ≤ r := by
      unfold C c
      linarith only [singleton_cut F i,mul_nonneg
        (sub_nonneg.mpr (min_le_right (u i : ℝ) (r : ℝ))) F.base.1]
    unfold z
    linarith only [mul_le_mul_of_nonneg_left hc dp.le,mul_le_mul_of_nonneg_right
      (scaled_gain fp fr.le rd (hu i) (Nat.cast_nonneg _)) (F.box i).1]
  have capsum : (f : ℝ)*Z ≤ (d-f : ℝ)*C := by
    unfold Z C; rw [mul_sum,mul_sum]; exact sum_le_sum cap
  have cutsum : (r : ℝ)*Z+((m : ℝ)-1)*(d-f : ℝ)*C ≤ m*(r : ℝ)*(d-f : ℝ) := by
    have hh := sum_le_sum cut
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,sum_const,
      card_univ,hJ,nsmul_eq_mul,nsmul_eq_mul] at hh
    unfold Z C
    unfold C at hh
    linarith only [hh]
  have hs : B*Z ≤ (m : ℝ)*r*(d-f : ℝ) := by
    unfold B
    linarith only [cutsum,mul_le_mul_of_nonneg_left capsum hm1.le]
  have hv : B*((m : ℝ)*d-lowValue m d r f) = m*(r : ℝ)*(d-f : ℝ) := by
    unfold B
    linarith only [low_formula hm hf hr hd]
  have hl : (m : ℝ)*d-readCost r (fun _ => d) u b h ≤ Z := by
    have hc := F.c0
    simp only [Nat.cast_min] at hc
    rw [read_loss,sum_const,card_univ,hJ,nsmul_eq_mul]
    unfold Z z
    simp only [sub_mul,sum_sub_distrib]
    linarith only [hc]
  have hz : Z ≤ (m : ℝ)*d-lowValue m d r f :=
    le_of_mul_le_mul_left (hs.trans_eq hv.symm) bp
  refine ⟨by linarith only [hl,hz],?_⟩
  intro he
  have ht : B*Z = m*(r : ℝ)*(d-f : ℝ) := by
    rw [he] at hl
    rwa [hz.antisymm hl]
  have heq : (f : ℝ)*Z = (d-f : ℝ)*C := by
    apply le_antisymm capsum
    apply le_of_mul_le_mul_left _ hm1
    unfold B at ht
    linarith only [cutsum,ht]
  have eqcap (i) : (f : ℝ)*z i = (d-f : ℝ)*c i := by
    unfold Z C at heq
    rw [mul_sum,mul_sum] at heq
    exact (sum_eq_sum_iff_of_le cap).mp heq i (mem_univ _)
  have eqcut (i) : (r : ℝ)*z i+(d-f : ℝ)*(C-c i) = r*(d-f : ℝ) := by
    apply (sum_eq_sum_iff_of_le cut).mp _ i (mem_univ _)
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,sum_const,
      card_univ,hJ,nsmul_eq_mul,nsmul_eq_mul]
    unfold B at ht
    unfold Z C at *
    linarith only [heq,ht,congrArg ((m : ℝ)*·) heq]
  funext i
  have hp : z i ≠ 0 := by
    intro h0
    have hmz : ((m : ℝ)*f)*Z = m*(r : ℝ)*(d-f : ℝ) := by
      have e : (f : ℝ)*Z = r*(d-f : ℝ) := by
        linarith only [heq,eqcap i,eqcut i,congrArg ((f : ℝ)*·) h0,congrArg ((r : ℝ)*·) h0]
      rw [mul_assoc,e]; ring
    have hpos : 0 < Z := pos_of_mul_pos_right (ht.symm ▸
      (show 0 < (m : ℝ)*r*(d-f : ℝ) from mul_pos
        (mul_pos (by linarith only [hm']) rp) dp)) bp.le
    unfold B at ht
    linarith only [hmz,ht,mul_pos (sub_pos.mpr fr) hpos]
  have huf : (f : ℝ) < u i := by
    by_contra! hle
    exact hp (by simp [z,min_eq_left hle])
  have hh := eqcap i
  unfold z c at hh
  rw [min_eq_right huf.le] at hh
  have hn : h i ≠ 0 := fun he => hp (by simp [z,he])
  apply Nat.cast_injective (R := ℝ)
  apply mul_right_cancel₀ (mul_ne_zero fp.ne' hn)
  linarith only [hh]

theorem low_arbitrary (C : Row N q a (m*d) r f (fun _ : J => d) u)
    (hm : 2 ≤ m) (hJ : Fintype.card J = m) (hf : 0 < f) (hr : f < r) (hd : r ≤ d)
    (he : (∑ i, C.rate i) = lowValue m d r f) :
    u = (fun _ => d) ∧ (r+(m-1)*f)/Nat.gcd r ((m-1)*f) ∣ a := by
  have hu := (balanced_forced hm hJ hf hr hd C.feasible).2 (C.cost.trans he)
  subst u
  exact ⟨rfl,low_necessary C hm hJ hf hr hd he⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes

/-- Let n = m - 1. A uniform parity size imposes the second
divisibility constraint. Multiplication by n always suffices. -/
theorem uniform_factor {r f n a : ℕ} (h : r+n*f ∣ r*a) :
    (r+n*f ∣ r*(n*a)) ∧ (r+n*f ∣ (n+1)*f*(n*a)) := by
  have h' : r+n*f ∣ n*f*a :=
    (Nat.dvd_add_iff_right h).mpr (by rw [← add_mul]; exact dvd_mul_right ..)
  constructor
  · rw [mul_left_comm]
    exact dvd_mul_of_dvd_right h _
  · rw [show (n+1)*f*(n*a) = (n+1)*(n*f*a) by ring]
    exact dvd_mul_of_dvd_right h' _

/-- r = n, f = 1 give the sharp ratio for each n ≥ 2. -/
theorem uniform_sharp {n a : ℕ} (hn : 2 ≤ n) :
    (n+n ∣ n*a ↔ 2 ∣ a) ∧ ((n+n ∣ n*a ∧ n+n ∣ (n+1)*a) ↔ n+n ∣ a) := by
  constructor
  · rw [← mul_two]
    exact Nat.mul_dvd_mul_iff_left (by omega : 0 < n)
  · constructor
    · rintro ⟨h,k⟩
      apply (Nat.dvd_add_iff_right h).mpr
      rwa [add_mul,one_mul] at k
    · exact fun h => ⟨dvd_mul_of_dvd_right h _, dvd_mul_of_dvd_right h _⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes
