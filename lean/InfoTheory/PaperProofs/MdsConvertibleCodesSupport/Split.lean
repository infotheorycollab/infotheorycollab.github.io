module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Optimizer
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Promotion

@[expose] public section
noncomputable section

/-! A direct secant argument when the full groups have deficit one.
It needs no dual multipliers or common partial size. n and m count
the full and partial groups respectively. P is the sum of partial
deficits, W the partial shortfall in matched nodes, L the mass after
adding the shortfall at deficit d. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes

private theorem residual_certificate (n m k f t : ℝ)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hf : 0 ≤ f) (hk : f ≤ k) (ht : 0 ≤ t) :
    k * (f*(n+m)+t) * (m*k-t) * (n+m) ≤
      m*(m*k+n*f)*((n+m)*f*k+(k-f)*(n*k+t)) := by
  have hk' := hf.trans hk
  have he :
      m*(m*k+n*f)*((n+m)*f*k+(k-f)*(n*k+t)) -
      k * (f*(n+m)+t) * (m*k-t) * (n+m) =
      n*k*(m*(k-f)-t)^2 + n*(m*(k^2+f*(k-f))+n*f*k)*t + m*k*t^2 := by ring
  rw [← sub_nonneg,he]
  have hdiff := sub_nonneg.mpr hk
  positivity

/-- The endpoint at e = r of the secant envelope is feasible. -/
theorem residual_endpoint {n m k f r W P d L h : ℝ}
    (hn : 0 ≤ n) (hm : 0 < m) (hf : 0 < f) (hk : f ≤ k) (hr : n*k ≤ r)
    (hL : L ≤ m*k*d) (hP : L ≤ k*P + W*d)
    (h₀ : (r+W)*d + f*(n+P) ≤ r) (h₁ : (r-n*k)*d + n*k+f*P ≤ r)
    (hh : (n+m)*k*h = n*k+L) :
    ((n+m)*f*k+(k-f)*r)*h ≤ r*k := by
  let t := r - n*k
  have ht : 0 ≤ t := sub_nonneg.mpr hr
  have htk : n*k + t = r := by unfold t; ring
  have hfk := sub_nonneg.mpr hk
  have hk' := hf.trans_le hk
  have hr' := (mul_nonneg hn hk'.le).trans hr
  have hA : f*L ≤ f*n*(k-f)-f*n*k*d + k*t*(1-d) := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hP hf.le,
      mul_le_mul_of_nonneg_left h₀ hf.le,mul_le_mul_of_nonneg_left h₁ hfk]
  have hB : (f*(n+m)+t)*(m*k-L) ≥ f*m*(m*k+n*f) := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [mul_le_mul_of_nonneg_left hA (mul_nonneg hm.le hk'.le),
      mul_le_mul_of_nonneg_left hL (show 0 ≤ f*n*k+k*t by positivity)]
  let B := (n+m)*f*k+(k-f)*r
  have hb : 0 ≤ B := by unfold B; positivity
  have hc := residual_certificate n m k f t hn hm.le hf.le hk ht
  rw [htk] at hc
  have hd : f*k*(f*(n+m)+t)*(m*k-t)*(n+m) ≤ B*((f*(n+m)+t)*(m*k-L)) := by
    unfold B
    unfold B at hb
    linarith only [mul_le_mul_of_nonneg_left hc hf.le, mul_le_mul_of_nonneg_left hB hb]
  have hnm := add_pos_of_nonneg_of_pos hn hm
  apply le_of_mul_le_mul_left _ (show 0 < (f*(n+m)+t)*((n+m)*k) by positivity)
  have he : B - r*k = f*(m*k-t) := by unfold B t; ring
  change (f*(n+m)+t)*((n+m)*k)*(B*h) ≤ _
  calc
    _ = B*((f*(n+m)+t)*((n+m)*k)) - B*((f*(n+m)+t)*(m*k-L)) := by
      rw [show (f*(n+m)+t)*((n+m)*k)*(B*h) = B*(f*(n+m)+t)*((n+m)*k*h) by ring,hh]
      ring
    _ ≤ B*((f*(n+m)+t)*((n+m)*k)) - f*k*(f*(n+m)+t)*(m*k-t)*(n+m) :=
      sub_le_sub_left hd _
    _ = _ := by rw [show B = r*k+f*(m*k-t) by linarith only [he]]; ring

/-- Every intermediate ME cut follows by interpolating the two endpoints. -/
theorem secant_cut {N k f r d h e b : ℝ} (hk : 0 < k) (hr : 0 < r)
    (he : 0 ≤ e) (her : e ≤ r) (hh : 0 ≤ h)
    (h₀ : r*d + N*f*h ≤ r) (h₁ : (N*f*k + (k-f)*r)*h ≤ r*k)
    (hb : k*b ≤ (k-f)*e) :
    (r-e)*d + (N*f+b)*h ≤ r := by
  apply le_of_mul_le_mul_left _ (mul_pos hr hk)
  linarith only [mul_le_mul_of_nonneg_left h₀ (mul_nonneg (sub_nonneg.mpr her) hk.le),
    mul_le_mul_of_nonneg_left h₁ he,mul_le_mul_of_nonneg_left hb (mul_nonneg hr.le hh)]

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Secant interpolation for whole-stripe matchings. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {u : J → ℕ}
  {r f k : ℕ} {d x : ℝ} {h : J → ℝ}

def keep (C : Finset J) (k : ℕ) (i : J) := if i ∈ C then k else 0

theorem keep_sum (C : Finset J) (k : ℕ) : (∑ i, (keep C k i : ℝ)) = C.card*(k : ℝ) := by
  simp [keep]

omit [Fintype J] in
theorem keep_min (C : Finset J) (hk : f ≤ k) (i : J) :
    min (keep C k i) f = keep C f i := by
  by_cases hi : i ∈ C <;> simp [keep,hi,min_eq_right hk]

theorem uniform_feasible (C : Finset J) (hk : 0 < k) (hf : f ≤ k) (hr : 0 < r)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : ((r : ℝ) + retired (fun _ => k) (keep C k))*d + C.card*(f : ℝ)*x ≤ r)
    (h₁ : (C.card*(f : ℝ)*k+((k : ℝ)-f)*r)*x ≤ (r : ℝ)*k) :
    Feasible r f (fun _ => k) (keep C k) d (fun _ => x) := by
  have hsub (i : J) : keep C k i ≤ k := by unfold keep; split <;> simp
  refine ⟨hsub,hd,fun _ => hx,?_,?_⟩
  · simpa only [keep_min C hf, ← sum_mul,keep_sum] using h₀
  intro T c hc hsum
  let e := ∑ i ∈ T, (c i : ℝ)
  let b := e - ∑ i ∈ T, (keep C f i : ℝ)
  have hb : (k : ℝ)*b ≤ ((k : ℝ)-f)*e := by
    unfold b e
    rw [← sum_sub_distrib,mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    by_cases hi' : i ∈ C
    · have hci := hc i hi
      simp [keep,hi'] at hci
      simp only [keep,ite_eq_left hi']
      linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hci : (c i : ℝ) ≤ k)
        (Nat.cast_nonneg (α := ℝ) f)]
    · have hci := hc i hi
      simp [keep,hi'] at hci
      simp [keep,hi',hci]
  have h₂ : (r : ℝ)*d+C.card*(f : ℝ)*x ≤ r := by
    have hn : 0 ≤ retired (fun _ => k) (keep C k) := retired_nonneg hsub
    linarith only [h₀,mul_nonneg hn hd.1]
  have hs := secant_cut (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hr)
    (show 0 ≤ e from sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (show e ≤ (r : ℝ) by unfold e; exact_mod_cast hsum) hx.1 h₂ h₁ hb
  have he := sum_add_sum_compl T (fun i => (keep C f i : ℝ))
  rw [keep_sum] at he
  simp only [keep_min C hf,← sum_mul]
  unfold b e at hs
  linarith only [hs,congrArg (· * x) he]

omit [Fintype J] in
theorem allocate (A : Finset J) (h : r ≤ A.card*k) :
    ∃ c : J → ℕ, (∀ i ∈ A, c i ≤ k) ∧ (∑ i ∈ A, c i) = r := by
  induction A using Finset.induction_on generalizing r with
  | empty =>
    simp at h
    exact ⟨fun _ => 0, by simp,by simp [h]⟩
  | @insert j A hj ih =>
    rw [card_insert_of_notMem hj,add_mul,one_mul] at h
    obtain ⟨c,hc,he⟩ := ih (r := r-k) (by omega)
    refine ⟨Function.update c j (min r k),?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp
      rw [Function.update_of_ne (show i ≠ j from fun he => hj (he ▸ hi))]
      exact hc i hi
    rw [sum_insert hj,Function.update_self]
    have ht : (∑ i ∈ A, Function.update c j (min r k) i) = ∑ i ∈ A, c i :=
      sum_congr rfl fun i hi => Function.update_of_ne (show i ≠ j from fun he => hj (he ▸ hi)) ..
    rw [ht,he]
    omega

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Once full groups have deficit one, fill all remaining partial groups. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {u : J → ℕ}
  {r f k : ℕ} {d : ℝ} {h : J → ℝ}

def partSet (u : J → ℕ) (k : ℕ) := univ.filter (fun i => 0 < u i ∧ u i < k)

omit [DecidableEq J] in
@[simp] theorem mem_partSet {i : J} : i ∈ partSet u k ↔ 0 < u i ∧ u i < k := by
  simp [partSet]

private theorem remaining (F : Feasible r f (fun _ => k) u d h) (hf : 0 < f)
    (A : Finset J) (hA : ∀ i ∈ A, u i = k ∧ h i = 1)
    {j : J} (hj : j ∉ A) (hj' : f ≤ u j) (hh : 0 < h j) : A.card*k ≤ r := by
  by_contra! he
  obtain ⟨c,hc,hc'⟩ := allocate A he.le
  have hm := F.me A c (fun i hi => (hc i hi).trans_eq (hA i hi).1.symm) hc'.le
  have hs : (∑ i ∈ A, (c i : ℝ)*(h i-d)) = r*(1-d) := by
    rw [← hc', Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun i hi => by rw [(hA i hi).2]
  have ht := single_le_sum (f := fun i => ((min (u i) f : ℕ) : ℝ)*h i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (F.box i).1) (mem_compl.mpr hj)
  rw [min_eq_right hj'] at ht
  linarith only [hs,hm,ht,mul_pos (Nat.cast_pos.mpr hf : 0 < (f : ℝ)) hh]

set_option maxHeartbeats 1200000 in
theorem terminal (F : Feasible r f (fun _ => k) u d h) (hr : 0 < r) (hf : 0 < f)
    (hk : f ≤ k) (hfull : ∀ i, u i = k → h i = 1)
    (hb : ∀ i ∈ partSet u k, f ≤ u i ∧ 0 < h i ∧ h i ≤ d)
    (hne : (partSet u k).Nonempty) :
    ∃ (v : J → ℕ) (g : J → ℝ), (∀ i, v i = 0 ∨ v i = k) ∧ Feasible r f (fun _ => k) v d g ∧
      readCost r (fun _ => k) v d g = readCost r (fun _ => k) u d h := by
  let A := univ.filter (fun i => u i = k)
  let B := partSet u k
  let C := A ∪ B
  have hA (i) (hi : i ∈ A) : u i = k := (mem_filter.mp hi).2
  have hB (i) (hi : i ∈ B) := hb i hi
  have hdis : Disjoint A B := disjoint_left.mpr fun i hi hi' =>
    (mem_partSet.mp hi').2.ne (hA i hi)
  have hC (i) (hi : i ∉ C) : u i = 0 := by
    have h₁ := F.sub i
    simp [C,B,A] at hi
    omega
  let n := (A.card : ℝ)
  let m := (B.card : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hcard : (C.card : ℝ) = n + m := by simp [C,card_union_of_disjoint hdis,n,m]
  have hk' := hf.trans_le hk
  have hkr : 0 < (k : ℝ) := Nat.cast_pos.mpr hk'
  have hfr : 0 < (f : ℝ) := Nat.cast_pos.mpr hf
  have hfk : (f : ℝ) ≤ k := Nat.cast_le.mpr hk
  obtain ⟨j,hj⟩ := hne
  have hrem := remaining F hf A (fun i hi => ⟨hA i hi,hfull i (hA i hi)⟩)
    (show j ∉ A from fun hi => disjoint_left.mp hdis hi hj) (hb j hj).1 (hb j hj).2.1
  have hrem' : n*k ≤ (r : ℝ) := by unfold n; exact_mod_cast hrem
  let P := ∑ i ∈ B, h i
  let W := ∑ i ∈ B, ((k : ℝ) - u i)
  let L := ∑ i ∈ B, ((u i : ℝ)*h i+((k : ℝ)-u i)*d)
  let x := (n*k+L)/((n+m)*k)
  have hpos : 0 < (n+m)*k := by positivity
  have he : (n+m)*k*x = n*k+L := mul_div_cancel₀ _ hpos.ne'
  have hdiff (i : J) : 0 ≤ (k : ℝ)-u i := sub_nonneg.mpr (Nat.cast_le.mpr (F.sub i))
  have hL : L ≤ m*k*d := by
    calc
      L ≤ ∑ _i ∈ B, (k : ℝ)*d := sum_le_sum fun i hi => by
        linarith only [mul_le_mul_of_nonneg_left (hB i hi).2.2 (Nat.cast_nonneg (α := ℝ) (u i))]
      _ = _ := by simp [m,mul_assoc]
  have hP : L ≤ k*P + W*d := by
    unfold P W L
    rw [mul_sum,sum_mul,← sum_add_distrib]
    exact sum_le_sum fun i _ => add_le_add_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (F.sub i)) (F.box i).1) _
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    have hL' : 0 ≤ L := sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (F.box i).1) (mul_nonneg (hdiff i) F.base.1)
    refine ⟨div_nonneg (by positivity) hpos.le, (div_le_one hpos).mpr ?_⟩
    linarith only [hL,mul_le_of_le_one_right (mul_nonneg hm.le hkr.le) F.base.2]
  have hsum (w : J → ℝ) (hw : ∀ i, u i = 0 → w i = 0) :
      (∑ i, w i) = (∑ i ∈ A, w i) + ∑ i ∈ B, w i := by
    rw [← sum_union hdis]
    exact (sum_subset (subset_univ C) fun i _ hi => hw i (hC i hi)).symm
  have hcapA : (∑ i ∈ A, ((min (u i) f : ℕ) : ℝ)*h i) = n*f := by
    calc
      _ = ∑ _i ∈ A, (f : ℝ) := sum_congr rfl fun i hi => by
        rw [hfull i (hA i hi),hA i hi,min_eq_right hk,mul_one]
      _ = _ := by simp [n]
  have hcapB : (∑ i ∈ B, ((min (u i) f : ℕ) : ℝ)*h i) = (f : ℝ)*P := by
    unfold P
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [min_eq_right (hB i hi).1]
  have hcostA : (∑ i ∈ A, (u i : ℝ)*h i) = n*k := by
    calc
      _ = ∑ _i ∈ A, (k : ℝ) := sum_congr rfl fun i hi => by
        rw [hfull i (hA i hi),hA i hi,mul_one]
      _ = _ := by simp [n]
  have hret : retired (fun _ => k) u = retired (fun _ => k) (keep C k) + W := by
    unfold retired W
    simp only [sum_sub_distrib,keep_sum,hcard]
    rw [hsum (fun i => (u i : ℝ)) (by intro i hi; simp [hi])]
    have ha : (∑ i ∈ A, (u i : ℝ)) = n*k := by
      rw [← hcostA]
      exact sum_congr rfl fun i hi => by rw [hfull i (hA i hi),mul_one]
    rw [ha,sum_const,nsmul_eq_mul]
    simp only [m,sum_const,nsmul_eq_mul]
    ring
  have hzero := F.c0
  rw [hsum _ (by intro i hi; simp [hi]),hcapA,hcapB,hret] at hzero
  have hw : 0 ≤ W := sum_nonneg fun i _ => hdiff i
  have hret' : 0 ≤ retired (fun _ => k) (keep C k) :=
    retired_nonneg fun i => by unfold keep; split <;> simp
  have h₀ : ((r : ℝ)+W)*d + f*(n+P) ≤ r := by
    linarith only [hzero,mul_nonneg hret' F.base.1]
  have hme := F.me A (fun _ => k) (fun i hi => (hA i hi).symm.le) (by simpa using hrem)
  have hmeA : (∑ i ∈ A, (k : ℝ)*(h i-d)) = n*k*(1-d) := by
    calc
      _ = ∑ _i ∈ A, (k : ℝ)*(1-d) := sum_congr rfl fun i hi => by rw [hfull i (hA i hi)]
      _ = _ := by simp [n,mul_assoc]
  have hmeB : (f : ℝ)*P ≤ ∑ i ∈ Aᶜ, ((min (u i) f : ℕ) : ℝ)*h i := by
    rw [← hcapB]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_compl.mpr fun ha => disjoint_left.mp hdis ha hi)
      (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (F.box i).1)
  have h₁ : ((r : ℝ)-n*k)*d+n*k+f*P ≤ r := by linarith only [hmeA,hmeB,hme]
  refine ⟨keep C k,fun _ => x,fun i => by unfold keep; split <;> simp,
    uniform_feasible C hk' hk hr F.base hx ?_ ?_,?_⟩
  · rw [hcard]
    apply le_of_mul_le_mul_left _ hkr
    linarith only [mul_le_mul_of_nonneg_left hzero hkr.le,
      mul_le_mul_of_nonneg_left hP hfr.le,congrArg ((f : ℝ)*·) he,
      mul_le_mul_of_nonneg_right hfk (mul_nonneg hw F.base.1)]
  · rw [hcard]
    exact residual_endpoint hn hm hfr hfk hrem' hL hP h₀ h₁ he
  · rw [read_loss,read_loss,← sum_mul,keep_sum,hcard,he,hret,
      hsum (fun i => (u i : ℝ)*h i) (by intro i hi; simp [hi]),hcostA]
    unfold L W
    rw [sum_add_distrib,← sum_mul]
    ring

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Whole-stripe reduction by induction on the number of partial groups. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {u : J → ℕ}
  {r f k : ℕ} {d : ℝ} {h : J → ℝ}

private theorem drops {j : J} (hj : j ∈ partSet u k) (a : ℕ) (ha : a = 0 ∨ a = k) :
    (partSet (Function.update u j a) k).card < (partSet u k).card := by
  apply card_lt_card
  have hne : j ∉ partSet (Function.update u j a) k := by
    rcases ha with rfl | rfl <;> simp
  refine ⟨?_, fun hs => hne (hs hj)⟩
  intro i hi
  have he : i ≠ j := fun h => hne (h ▸ hi)
  simpa [Function.update_of_ne he] using hi

private theorem strict_partial (F : Feasible r f (fun _ => k) u d h)
    (hmin : ∀ (v : J → ℕ) (a : ℝ) (g : J → ℝ), (partSet v k).card < (partSet u k).card →
      Feasible r f (fun _ => k) v a g →
      readCost r (fun _ => k) v a g ≠ readCost r (fun _ => k) u d h) :
    ∀ j ∈ partSet u k, f ≤ u j ∧ 0 < h j ∧ h j < d := by
  intro j hj
  have hr : ¬(u j ≤ f ∨ h j = 0) := by
    intro hbad
    obtain ⟨a,ha,he⟩ := retire_point_ext F j (mem_partSet.mp hj).1 hbad
    exact hmin _ _ _ (drops hj 0 (Or.inl rfl)) ha he
  have hfj := le_of_not_ge (fun h => hr (Or.inl h))
  refine ⟨hfj,lt_of_le_of_ne (F.box j).1 (fun he => hr (Or.inr he.symm)),?_⟩
  by_contra! hbad
  obtain ⟨g,hg,he⟩ := promote_one F j hfj hbad
  exact hmin _ _ _ (drops hj k (Or.inr rfl)) hg he

/-- Every feasible read point has a whole-stripe competitor, without
any restrictions on the number or sizes of its partial groups. -/
theorem whole_competitor (F : Feasible r f (fun _ => k) u d h)
    (hr : 0 < r) (hf : 0 < f) (hk : f ≤ k) :
    ∃ (v : J → ℕ) (a : ℝ) (g : J → ℝ), (∀ i, v i = 0 ∨ v i = k) ∧ Feasible r f (fun _ => k) v a g ∧
      readCost r (fun _ => k) v a g ≤ readCost r (fun _ => k) u d h := by
  induction hn : (partSet u k).card using Nat.strong_induction_on generalizing u d h with
  | ind n ih =>
    by_cases hp : (partSet u k).Nonempty
    · by_contra hbad
      have hstrict {a : ℝ} {g : J → ℝ} (G : Feasible r f (fun _ => k) u a g)
          (hc : readCost r (fun _ => k) u a g ≤ readCost r (fun _ => k) u d h) :=
        strict_partial G (by
          intro v b w hv H he
          obtain ⟨v',a',g',hw,HW,hw'⟩ := ih _ (hv.trans_eq hn) H rfl
          exact hbad ⟨v',a',g',hw,HW,hw'.trans (he.trans_le hc)⟩)
      obtain ⟨g,G,c₁,hg,_⟩ := zero_empty F
      obtain ⟨w,W,c₂,hw,heq⟩ := symmetrize G k
      have hc := c₂.trans c₁
      have hstr := hstrict W hc.le
      have hother (i : J) (hi : u i ≠ k) : w i ≤ d := by
        by_cases hi' : u i = 0
        · rw [hw i hi,hg i hi']; exact F.base.1
        exact (hstr i (mem_partSet.mpr ⟨Nat.pos_of_ne_zero hi',
          lt_of_le_of_ne (F.sub i) hi⟩)).2.2.le
      obtain ⟨j,hj⟩ := hp
      obtain ⟨hf',hh,hd⟩ := hstr j hj
      obtain ⟨a,y,Y,cy,hbound⟩ := pivot W hr hf hf' (mem_partSet.mp hj).2 hh hd hother heq
      have hstr' := hstrict Y (cy.trans_eq hc)
      rcases hbound with he | he | he
      · exact (hstr' j hj).2.2.not_ge he
      · exact (hstr' j hj).2.1.ne' he
      obtain ⟨v,z,hv,Z,hz⟩ := terminal Y hr hf hk he (fun i hi =>
        ⟨(hstr' i hi).1,(hstr' i hi).2.1,(hstr' i hi).2.2.le⟩) ⟨j,hj⟩
      exact hbad ⟨v,a,z,hv,Z,hz.trans_le (cy.trans_eq hc)⟩
    refine ⟨u,d,h,?_,F,le_rfl⟩
    intro i
    by_cases hi : u i = 0
    · exact Or.inl hi
    right
    exact (F.sub i).antisymm (le_of_not_gt fun hlt =>
      hp ⟨i,mem_partSet.mpr ⟨Nat.pos_of_ne_zero hi,hlt⟩⟩)

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Scalar LP with three supporting lines.
The objective a*d+v*x increases up to the first intersection,
then varies affinely until the cap. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes

def cornerOK (r a b w z s d x : ℝ) : Prop :=
  d ∈ Set.Icc (0 : ℝ) 1 ∧ x ∈ Set.Icc (0 : ℝ) 1 ∧
  a*d+w*x ≤ r ∧ b*d+z*x ≤ r ∧ s*x ≤ r

def cornerValue (r a b w z s v y : ℝ) : Prop :=
  (∃ d x, cornerOK r a b w z s d x ∧ a*d+v*x = y) ∧
  ∀ d x, cornerOK r a b w z s d x → a*d+v*x ≤ y

variable {r a b w z s v x d A B : ℝ}

theorem corner_first (hr : 0 < r) (ha : r ≤ a) (hw : 0 ≤ w) (hv : w ≤ v)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxr : w*x ≤ r)
    (hc : s*x ≤ r) (hline : (a*z-b*w)*x ≤ (a-b)*r)
    (hmax : ∀ d' x', cornerOK r a b w z s d' x' → x' ≤ x ∨
      ((a*z-b*w)*x = (a-b)*r ∧ 0 < b ∧ b*v ≤ a*z)) :
    cornerValue r a b w z s v (r+(v-w)*x) := by
  have hp := hr.trans_le ha
  let y := (r-w*x)/a
  have he : a*y = r-w*x := mul_div_cancel₀ _ hp.ne'
  constructor
  · refine ⟨y,x,⟨⟨div_nonneg (sub_nonneg.mpr hxr) hp.le,(div_le_one hp).mpr
        ((sub_le_self _ (mul_nonneg hw hx.1)).trans ha)⟩,hx,by linarith only [he],?_,hc⟩,
      by linarith only [he]⟩
    apply le_of_mul_le_mul_left _ hp
    linarith only [congrArg (b*·) he,hline]
  intro d' x' H
  rcases hmax d' x' H with hh | ⟨hh,hb,hv'⟩
  · linarith only [H.2.2.1,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hv)]
  by_cases hl : x' ≤ x
  · linarith only [H.2.2.1,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hv)]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hh,mul_le_mul_of_nonneg_left H.2.2.2.1 hp.le,
    mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr (le_of_not_ge hl))]

theorem corner_last (hr : 0 < r) (ha : r ≤ a) (hw : 0 ≤ w) (hb : 0 < b)
    (hz : z ≤ s) (hv : a*z ≤ b*v) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : s*x = r) (hline : (a-b)*r ≤ (a*z-b*w)*x) :
    cornerValue r a b w z s v (a*((s-z)*x/b)+v*x) := by
  have hp := hr.trans_le ha
  have hs := pos_of_mul_pos_left (hr.trans_eq hc.symm) hx.1
  let y := (s-z)*x/b
  have he : b*y = (s-z)*x := mul_div_cancel₀ _ hb.ne'
  have hy : a*y+w*x ≤ r := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [congrArg (a*·) he,congrArg (a*·) hc,hline]
  constructor
  · refine ⟨y,x,⟨⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hz) hx.1) hb.le,?_⟩,
      hx,hy,by linarith only [he,hc],hc.le⟩,rfl⟩
    apply le_of_mul_le_mul_left _ hp
    linarith only [hy,mul_nonneg hw hx.1,ha]
  intro d' x' H
  have hl : x' ≤ x := le_of_mul_le_mul_left (H.2.2.2.2.trans_eq hc.symm) hs
  apply le_of_mul_le_mul_left _ hb
  change _ ≤ b*(a*y+v*x)
  linarith only [congrArg (a*·) he,congrArg (a*·) hc,
    mul_le_mul_of_nonneg_left H.2.2.2.1 hp.le,
    mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hl)]

/-- Corner A is feasible. If the cap binds beyond it, choose the
better of A and C. This includes the zero-slope case. -/
theorem corner_ac (hr : 0 < r) (ha : r ≤ a) (hw : 0 ≤ w) (hv : w ≤ v)
    (hb : 0 < b) (hz : z ≤ s) (hA : A ∈ Set.Icc (0 : ℝ) 1)
    (hxr : w*A ≤ r) (hc : s*A ≤ r) (hline : (a*z-b*w)*A = (a-b)*r)
    (hB : B ∈ Set.Icc (0 : ℝ) 1) (hB' : s*B = r) (hdet : 0 ≤ a*z-b*w) :
    cornerValue r a b w z s v (max (r+(v-w)*A) (a*((s-z)*B/b)+v*B)) := by
  have hs := pos_of_mul_pos_left (hr.trans_eq hB'.symm) hB.1
  have hAB := le_of_mul_le_mul_left (hc.trans_eq hB'.symm) hs
  have he : b*((s-z)*B/b) = (s-z)*B := mul_div_cancel₀ _ hb.ne'
  rcases le_total (b*v) (a*z) with hl | hl
  · rw [max_eq_left]
    · exact corner_first hr ha hw hv hA hxr hc hline.le
        (fun _ _ _ => Or.inr ⟨hline,hb,hl⟩)
    apply le_of_mul_le_mul_left _ hb
    linarith only [hline,congrArg (a*·) he,congrArg (a*·) hB',
      mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hAB)]
  rw [max_eq_right]
  · exact corner_last hr ha hw hb hz hl hB hB' (hline.symm.trans_le
      (mul_le_mul_of_nonneg_left hAB hdet))
  apply le_of_mul_le_mul_left _ hb
  linarith only [hline,congrArg (a*·) he,congrArg (a*·) hB',
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hAB)]

end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes

def splitGain (r k f q t n l : ℝ) :=
  let A := r + n*(k-f)*((q+l)*k*r)/(q*(r+l*k)*(k-f)+(q+l)*n*k*f)
  let B := r + n*(k-f)*r/(r+(n-q-1)*f)
  let C := r*(n*k+(r+l*k)*(t-f)/t)/(r+(n-q-1)*f)
  if t ≤ f then A else if l*k*(t-f) ≤ q*f*(k-t) then max A C else B

set_option maxHeartbeats 1100000 in
theorem split_corners {r k f q t n l : ℝ}
    (hq : 1 ≤ q) (ht : 0 < t) (hk : t < k) (hf : 0 < f) (hfk : f < k)
    (hn : q+1 ≤ n) (hl : 0 ≤ l) (hreq : r = q*k+t) :
    cornerValue r (r+l*k) t (n*f) (n*f+q*(k-f)) (r+(n-q-1)*f) (n*k)
      (splitGain r k f q t n l) := by
  let a := r+l*k
  let w := n*f
  let z := n*f+q*(k-f)
  let s := r+(n-q-1)*f
  let D := a*z-t*w
  let A := (a-t)*r/D
  let B := r/s
  have hq' : 0 < q := by linarith
  have hn' : 0 < n := by linarith
  have hk' : 0 < k := ht.trans hk
  have hr : 0 < r := by rw [hreq]; positivity
  have ha : r ≤ a := le_add_of_nonneg_right (mul_nonneg hl hk'.le)
  have ha' : 0 < a := hr.trans_le ha
  have hat : 0 < a-t := by unfold a; rw [hreq]; ring_nf; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hv : w ≤ n*k := mul_le_mul_of_nonneg_left hfk.le hn'.le
  have hs : r ≤ s := le_add_of_nonneg_right
    (mul_nonneg (show 0 ≤ n-q-1 by linarith) hf.le)
  have hs' := hr.trans_le hs
  have hD : D = (a-t)*w+a*q*(k-f) := by unfold D z w; ring
  have hD' : 0 < D := by rw [hD]; have := sub_pos.mpr hfk; positivity
  have hden : D = q*(r+l*k)*(k-f)+(q+l)*n*k*f := by
    rw [hD]
    unfold a w
    rw [hreq]
    ring
  have hcut : D-(a-t)*s = q*f*(k-t)-l*k*(t-f) := by
    unfold D z a w s
    rw [hreq]
    ring
  have hAB : s*A ≤ r ↔ l*k*(t-f) ≤ q*f*(k-t) := by
    unfold A
    rw [← mul_div_assoc,div_le_iff₀ hD']
    constructor
    · intro h
      apply le_of_mul_le_mul_left _ hr
      linarith only [congrArg (r*·) hcut,h]
    intro h
    linarith only [congrArg (r*·) hcut,mul_le_mul_of_nonneg_left h hr.le]
  have hA₀ : 0 ≤ A := div_nonneg (mul_nonneg hat.le hr.le) hD'.le
  have hA₁ : w*A ≤ r := by
    unfold A
    rw [← mul_div_assoc,div_le_iff₀ hD',hD]
    linarith only [mul_nonneg hr.le (mul_nonneg (mul_nonneg ha'.le hq'.le)
      (sub_nonneg.mpr hfk.le))]
  have hA₂ : (a*z-t*w)*A = (a-t)*r := mul_div_cancel₀ _ hD'.ne'
  have hbox (h : s*A ≤ r) : A ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hA₀,le_of_mul_le_mul_left (by rw [mul_one]; exact h.trans hs) hs'⟩
  have hB : B ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hr.le hs'.le,(div_le_one hs').mpr hs⟩
  have hB' : s*B = r := mul_div_cancel₀ _ hs'.ne'
  have hEA : r + n*(k-f)*((q+l)*k*r)/(q*(r+l*k)*(k-f)+(q+l)*n*k*f) =
      r+(n*k-w)*A := by
    rw [← hden]
    unfold A w a
    rw [hreq]
    ring
  unfold splitGain
  dsimp only
  rw [hEA]
  split
  next htf =>
    have hcut' : s*A ≤ r := hAB.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hl hk'.le) (sub_nonpos.mpr htf)).trans
        (mul_nonneg (mul_nonneg hq'.le hf.le) (sub_nonneg.mpr hk.le)))
    have hv' : t*(n*k) ≤ a*z := by
      have hkq : k ≤ q*k := le_mul_of_one_le_left hk'.le hq
      have hka : k ≤ a := hkq.trans ((hreq ▸
        (show q*k ≤ q*k+t from le_add_of_nonneg_right ht.le) : q*k ≤ r).trans ha)
      have hwz : w ≤ z := le_add_of_nonneg_right (mul_nonneg hq'.le (sub_nonneg.mpr hfk.le))
      calc
        _ ≤ f*(n*k) := mul_le_mul_of_nonneg_right htf (by positivity)
        _ = k*w := by unfold w; ring
        _ ≤ a*z := mul_le_mul hka hwz hw ha'.le
    exact corner_first hr ha hw hv (hbox hcut') hA₁ hcut' hA₂.le
      (fun _ _ _ => Or.inr ⟨hA₂,ht,hv'⟩)
  next htf =>
    have hz : z ≤ s := by unfold z s; linarith only [hreq,htf]
    split
    next hbound =>
      have hEC : r*(n*k+(r+l*k)*(t-f)/t)/(r+(n-q-1)*f) =
          a*((s-z)*B/t)+n*k*B := by
        have he : s-z = t-f := by unfold s z; linarith only [hreq]
        rw [he]
        unfold B a s
        ring
      rw [hEC]
      exact corner_ac hr ha hw hv ht hz (hbox (hAB.mpr hbound)) hA₁ (hAB.mpr hbound)
        hA₂ hB hB' hD'.le
    next hbound =>
      have hEB : r+n*(k-f)*r/(r+(n-q-1)*f) = r+(n*k-w)*B := by unfold w B s; ring
      rw [hEB]
      have hBA := le_of_mul_le_mul_left (hB'.trans_le (le_of_not_ge
        (fun h => hbound (hAB.mp h)))) hs'
      exact corner_first hr ha hw hv hB ((mul_le_mul_of_nonneg_left hBA hw).trans hA₁)
        hB'.le ((mul_le_mul_of_nonneg_left hBA hD'.le).trans_eq hA₂)
        (fun _ _ H => Or.inl (le_of_mul_le_mul_left (H.2.2.2.2.trans_eq hB'.symm) hs'))

end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {r f k : ℕ}

theorem whole_minimum (J : Type) [Fintype J] [DecidableEq J]
    (hr : 0 < r) (hf : 0 < f) (hk : f ≤ k) :
    ∃ C : Finset J, ∀ u : J → ℕ, (∀ i, u i ≤ k) →
      rLP r f (fun _ => k) (keep C k) ≤ rLP r f (fun _ => k) u := by
  obtain ⟨C,_,hC⟩ := exists_min_image (univ : Finset (Finset J))
    (fun C => rLP r f (fun _ => k) (keep C k)) univ_nonempty
  refine ⟨C,?_⟩
  intro u hu
  obtain ⟨d,h,F,he⟩ := attain r f (p := fun _ => k) hu
  obtain ⟨v,a,g,hv,G,hg⟩ := whole_competitor F hr hf hk
  let B := univ.filter fun i => v i = k
  have hv' : keep B k = v := by
    ext i
    by_cases hi : v i = k
    · simp [keep,B,hi]
    have hv₀ := (hv i).resolve_right hi
    simp [keep,B,hv₀, (hf.trans_le hk).ne]
  have hB := hC B (mem_univ B)
  rw [hv'] at hB
  exact hB.trans ((lp_le G).trans (hg.trans_eq he))

theorem split_optimum (J : Type) [Fintype J] [DecidableEq J]
    (hr : 0 < r) (hf : 0 < f) (hk : f ≤ k) :
    ∃ C : Finset J, ∃ a z : ℕ, ∃ y : J → ℕ, 0 < a ∧
      Integral r f (retiredCount (fun _ => k) (keep C k)) a z (keep C k) y ∧
      (∀ u : J → ℕ, (∀ i, u i ≤ k) →
        (readSymbols r (retiredCount (fun _ => k) (keep C k)) a z (keep C k) y : ℝ)
          ≤ rLP r f (fun _ => k) u * a) ∧
      ∀ (K : Type) [Field K] [Fintype K],
          threshold f k r (retiredCount (fun _ => k) (keep C k)) (keep C k) < Fintype.card K →
        ∃ x : K, Good K f k x ∧ ∃ R H, Realized x r f
          (retiredCount (fun _ => k) (keep C k)) a z (keep C k) y R H := by
  obtain ⟨C,hC⟩ := whole_minimum J hr hf hk
  have hsub (i : J) : keep C k i ≤ k := by unfold keep; split <;> simp
  obtain ⟨a,z,y,ha,I,he,hreal⟩ := optimum_row r f (p := fun _ => k) hsub
    (k := k) (fun _ => le_rfl)
  refine ⟨C,a,z,y,ha,I,?_,hreal⟩
  intro u hu
  rw [← he]
  exact mul_le_mul_of_nonneg_right (hC u hu) (Nat.cast_nonneg _)

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Exact reduction of whole-stripe cuts to three inequalities. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {C : Finset J}
  {r f k q t : ℕ} {d x : ℝ} {h : J → ℝ}

theorem keep_retired (C : Finset J) (k : ℕ) :
    retired (fun _ => k) (keep C k) = ((Fintype.card J : ℝ) - C.card)*k := by
  simp [retired,sum_sub_distrib,keep_sum,sub_mul]

theorem keep_cost (C : Finset J) (r k : ℕ) (d x : ℝ) :
    readCost r (fun _ => k) (keep C k) d (fun _ => x) =
      (Fintype.card J : ℝ)*k + r -
      (((r : ℝ)+((Fintype.card J : ℝ)-C.card)*k)*d+C.card*(k : ℝ)*x) := by
  rw [read_loss,keep_retired,← sum_mul,keep_sum,sum_const,card_univ,nsmul_eq_mul,add_comm]

theorem keep_optimum (C : Finset J) (r f k : ℕ) :
    ∃ d x, Feasible r f (fun _ => k) (keep C k) d (fun _ => x) ∧
      readCost r (fun _ => k) (keep C k) d (fun _ => x) =
        rLP r f (fun _ => k) (keep C k) := by
  have hs (i : J) : keep C k i ≤ k := by unfold keep; split <;> simp
  obtain ⟨d,h,H,hc⟩ := attain r f (p := fun _ => k) hs
  obtain ⟨g,G,hg,_,heq⟩ := symmetrize H k
  have hx : ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i ∈ C, g i = x := by
    rcases C.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [he]⟩
    exact ⟨g i,G.box i,fun j hj => heq j i (by simp [keep,hj]) (by simp [keep,hi])⟩
  obtain ⟨x,hx,he⟩ := hx
  have hw (i : J) (w : ℕ) (hw : w ≤ keep C k i) : (w : ℝ)*x = w*g i := by
    by_cases hi : i ∈ C
    · rw [he i hi]
    simp [keep,hi] at hw
    simp [hw]
  have hm (i : J) := hw i _ (min_le_left _ f)
  refine ⟨d,x,⟨hs,G.base,fun _ => hx,?_,?_⟩,?_⟩
  · simpa only [hm] using G.c0
  · intro T c hc hs
    have h₁ : (∑ i ∈ T, (c i : ℝ)*(x-d)) = ∑ i ∈ T, (c i : ℝ)*(g i-d) :=
      sum_congr rfl fun i hi => by rw [mul_sub,mul_sub,hw i _ (hc i hi)]
    simp only [h₁,hm]
    exact G.me T c hc hs
  · rw [← hc,← hg,read_loss,read_loss]
    exact congrArg (fun y => (r : ℝ)+(∑ _i : J, (k : ℝ)) -
      (((r : ℝ)+retired (fun _ => k) (keep C k))*d+y))
      (sum_congr rfl fun i _ => hw i _ le_rfl)

def threeCuts (r f k q t m n d x : ℝ) : Prop :=
  (r+(m-n)*k)*d + n*f*x ≤ r ∧
  t*d + (n*f+q*(k-f))*x ≤ r ∧
  (r+(n-q-1)*f)*x ≤ r

private theorem keep_compl (C T : Finset J) (f : ℕ) (x : ℝ) :
    (∑ i ∈ Tᶜ, (keep C f i : ℝ)*x) =
      ((C.card : ℝ)-(T ∩ C).card)*f*x := by
  have he : (∑ i ∈ T, (keep C f i : ℝ)) = (T ∩ C).card*(f : ℝ) := by
    simp [keep]
  have hs := sum_add_sum_compl T (fun i => (keep C f i : ℝ))
  rw [keep_sum,he] at hs
  rw [← sum_mul,sub_mul]
  exact congrArg (· * x) (by linarith only [hs])

theorem keep_bounds (H : Feasible r f (fun _ => k) (keep C k) d (fun _ => x))
    (hf : f ≤ k) (hr : r = q*k+t) (ht : t ≤ k) (hq : q+1 ≤ C.card) :
    threeCuts r f k q t (Fintype.card J) C.card d x := by
  have hc := H.c0
  simp only [keep_retired,keep_min C hf,← sum_mul,keep_sum] at hc
  have hbound (a e : ℕ) (ha : a ≤ C.card) (he : e ≤ a*k) (he' : e ≤ r) :
      (e : ℝ)*(x-d)+((C.card : ℝ)-a)*f*x ≤ (r : ℝ)*(1-d) := by
    obtain ⟨T,hT,ht'⟩ := exists_subset_card_eq ha
    obtain ⟨c,hw,hw'⟩ := allocate T (k := k) (r := e) (by rwa [ht'])
    have hm := H.me T c (fun i hi => by simpa [keep,hT hi] using hw i hi) (hw'.trans_le he')
    simp only [keep_min C hf] at hm
    rw [keep_compl,inter_eq_left.mpr hT,ht',← sum_mul,← Nat.cast_sum,hw'] at hm
    exact hm
  refine ⟨hc,?_,?_⟩
  · have hq' := hbound q (q*k) (by omega) le_rfl (by omega)
    rw [hr,Nat.cast_add,Nat.cast_mul] at hq' ⊢
    linarith only [hq']
  · have hq' := hbound (q+1) r hq (by rw [add_mul,one_mul]; omega) le_rfl
    rw [Nat.cast_add,Nat.cast_one] at hq'
    linarith only [hq']

theorem keep_feasible (hf : f ≤ k) (hr : r = q*k+t)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (H : threeCuts r f k q t (Fintype.card J) C.card d x) :
    Feasible r f (fun _ => k) (keep C k) d (fun _ => x) := by
  obtain ⟨h₀,h₁,h₂⟩ := H
  have hc : (r : ℝ)*d+C.card*(f : ℝ)*x ≤ r := by
    have hs : (C.card : ℝ) ≤ Fintype.card J := by exact_mod_cast card_le_univ C
    linarith only [h₀,mul_nonneg (mul_nonneg (sub_nonneg.mpr hs)
      (Nat.cast_nonneg (α := ℝ) k)) hd.1]
  refine ⟨fun i => by unfold keep; split <;> simp,hd,fun _ => hx,?_,?_⟩
  · simpa only [keep_retired,keep_min C hf,← sum_mul,keep_sum] using h₀
  intro T c hs he
  let a := (T ∩ C).card
  let e := ∑ i ∈ T, c i
  have he' : (e : ℝ) ≤ r := Nat.cast_le.mpr he
  have ha : (e : ℝ) ≤ a*(k : ℝ) := by
    have hsub : (∑ i ∈ T, c i) = ∑ i ∈ T ∩ C, c i := by
      refine (sum_subset inter_subset_left ?_).symm
      intro i hi hi'
      have hiC : i ∉ C := fun h => hi' (mem_inter.mpr ⟨hi,h⟩)
      simpa [keep,hiC] using hs i hi
    have hle : e ≤ a*k := calc
      _ = _ := hsub
      _ ≤ ∑ _i ∈ T ∩ C, k := sum_le_sum fun i hi => by
        simpa [keep,(mem_inter.mp hi).2] using hs i (mem_inter.mp hi).1
      _ = _ := by simp [a]
    exact_mod_cast hle
  simp only [keep_min C hf]
  rw [keep_compl,← sum_mul,← Nat.cast_sum]
  change (e : ℝ)*(x-d)+((C.card : ℝ)-a)*f*x ≤ _
  rcases le_total x d with h | h
  · linarith only [hc,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) e)
      (sub_nonpos.mpr h),mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) a)
        (Nat.cast_nonneg (α := ℝ) f)) hx.1]
  rcases lt_or_ge a (q+1) with hl | hl
  · have ha' : (a : ℝ) ≤ q := Nat.cast_le.mpr (by omega)
    rcases eq_zero_or_pos q with hq|hq
    · have hh : a = 0 := by omega
      rw [hh,Nat.cast_zero,zero_mul] at ha
      rw [hh,Nat.cast_zero]
      linarith only [hc,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : 0 < (q : ℝ))
    rw [hr,Nat.cast_add,Nat.cast_mul] at hc h₁ ⊢
    linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ha'),
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_left ha (mul_nonneg (Nat.cast_nonneg (α := ℝ) q)
        (sub_nonneg.mpr h))]
  · have ha' : (q : ℝ)+1 ≤ a := by exact_mod_cast hl
    linarith only [h₂,mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right ha' (mul_nonneg (Nat.cast_nonneg (α := ℝ) f) hx.1)]

end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {C : Finset J}
  {r f k q t : ℕ} {d x : ℝ}

theorem whole_eval (hf : f ≤ k) (hr : r = q*k+t) (ht : t ≤ k)
    (hq : q+1 ≤ C.card) {y : ℝ}
    (H : cornerValue r ((r : ℝ)+((Fintype.card J : ℝ)-C.card)*k) t (C.card*(f : ℝ))
      (C.card*(f : ℝ)+q*((k : ℝ)-f)) ((r : ℝ)+((C.card : ℝ)-q-1)*f) (C.card*(k : ℝ)) y) :
    rLP r f (fun _ => k) (keep C k) = (Fintype.card J : ℝ)*k+r-y := by
  obtain ⟨⟨a,b,⟨ha,hb,hc⟩,he⟩,hbnd⟩ := H
  apply le_antisymm
  · have G := keep_feasible (C := C) hf hr ha hb hc
    rw [← he,← keep_cost]
    exact lp_le G
  obtain ⟨d,x,F,hF⟩ := keep_optimum C r f k
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
  have H := hbnd d x ⟨F.base,F.box i,keep_bounds F hf hr ht hq⟩
  rw [← hF,keep_cost]
  exact sub_le_sub_left H _

theorem split_formula (hf : 0 < f) (hfk : f < k) (hr : r = q*k+t)
    (ht : 0 < t) (htk : t < k) (hq : q+1 ≤ C.card) (hq' : 0 < q) :
    rLP r f (fun _ => k) (keep C k) = (Fintype.card J : ℝ)*k+r-
      splitGain r k f q t C.card ((Fintype.card J : ℝ)-C.card) := by
  apply whole_eval hfk.le hr htk.le hq
  exact split_corners (by exact_mod_cast (Nat.succ_le_of_lt hq')) (by exact_mod_cast ht)
    (by exact_mod_cast htk) (by exact_mod_cast hf) (by exact_mod_cast hfk)
    (by exact_mod_cast hq) (sub_nonneg.mpr (by exact_mod_cast card_le_univ C))
    (by exact_mod_cast hr)

theorem whole_tail (C : Finset J) (hr : 0 < r) (hf : f ≤ k)
    (hn : C.card*k ≤ r) :
    rLP r f (fun _ => k) (keep C k) =
      ((Fintype.card J : ℝ)-C.card)*k+C.card*(f : ℝ) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hfk : (f : ℝ) ≤ k := by exact_mod_cast hf
  have hnk : C.card*(k : ℝ) ≤ r := by exact_mod_cast hn
  let a := (r : ℝ)+retired (fun _ => k) (keep C k)
  let d := ((r : ℝ)-C.card*(f : ℝ))/a
  have har : (r : ℝ) ≤ a := le_add_of_nonneg_right
    (retired_nonneg (fun i => by unfold keep; split <;> simp))
  have ha := hr'.trans_le har
  have he : a*d = (r : ℝ)-C.card*(f : ℝ) := mul_div_cancel₀ _ ha.ne'
  have hd : d ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hfk (Nat.cast_nonneg _)).trans hnk))
      ha.le,(div_le_one ha).mpr ((sub_le_self _ (by positivity)).trans har)⟩
  apply le_antisymm
  · have G : Feasible r f (fun _ => k) (keep C k) d (fun _ => 1) := by
      refine ⟨fun i => by unfold keep; split <;> simp,hd,fun _ => ⟨zero_le_one,le_rfl⟩,?_,?_⟩
      · simp only [keep_min C hf,mul_one,keep_sum]
        unfold a at he
        linarith only [he]
      intro T c hc hs
      have hme : (∑ i ∈ T, (c i : ℝ)*(1-d)) ≤
          ∑ i ∈ T, (keep C k i : ℝ)*(1-d) := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc i hi)) (sub_nonneg.mpr hd.2)
      have h₀ : C.card*(f : ℝ) ≤ r*(1-d) := by
        linarith only [he,mul_le_mul_of_nonneg_right har hd.1]
      have h₁ : C.card*(k : ℝ)*(1-d) ≤ r*(1-d) :=
        mul_le_mul_of_nonneg_right hnk (sub_nonneg.mpr hd.2)
      simp only [keep_min C hf,mul_one]
      apply le_trans (add_le_add_left hme _)
      rcases le_total (k*(1-d)) (f : ℝ) with hl | hl
      · have hpt (i : J) : (keep C k i : ℝ)*(1-d) ≤ keep C f i := by
          by_cases hi : i ∈ C <;> simp [keep,hi,hl]
        refine (add_le_add_left (sum_le_sum fun i _ => hpt i) _).trans ?_
        rw [sum_add_sum_compl,keep_sum]
        exact h₀
      · have hpt (i : J) : (keep C f i : ℝ) ≤ (keep C k i : ℝ)*(1-d) := by
          by_cases hi : i ∈ C <;> simp [keep,hi,hl]
        refine (add_le_add_right (sum_le_sum fun i _ => hpt i) _).trans ?_
        rw [sum_add_sum_compl,← sum_mul,keep_sum]
        exact h₁
    refine (lp_le G).trans_eq ?_
    unfold a at he
    rw [keep_retired] at he
    rw [keep_cost]
    linarith only [he]
  obtain ⟨b,x,F,hF⟩ := keep_optimum C r f k
  have hc := F.c0
  simp only [keep_retired,keep_min C hf,← sum_mul,keep_sum] at hc
  have hmul : C.card*((k : ℝ)-f)*x ≤ C.card*((k : ℝ)-f) := by
    rcases C.eq_empty_or_nonempty with he | ⟨i,_⟩
    · simp [he]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hfk))
      (F.box i).2
  rw [← hF,keep_cost]
  linarith only [hmul,hc]

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Edge cases q=0 or t=0 are governed by a single extra cap. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Split
open Finset

theorem edge_value {r a b w z s v : ℝ}
    (hr : 0 < r) (ha : r ≤ a) (hw : 0 ≤ w) (hv : w ≤ v)
    (hs : r ≤ s) (hz : w ≤ z) (ht : b = 0 ∨ (b = r ∧ z = w)) :
    cornerValue r a b w z s v (r+(v-w)*(r/max z s)) := by
  let x := r/max z s
  have hp := hr.trans_le (hs.trans (le_max_right z s))
  have hx : 0 ≤ x := div_nonneg hr.le hp.le
  have he : max z s*x = r := mul_div_cancel₀ _ hp.ne'
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left z s) hx).trans_eq he
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right z s) hx).trans_eq he
  have h₃ := (mul_le_mul_of_nonneg_right hz hx).trans h₁
  refine corner_first hr ha hw hv ⟨hx,(div_le_one hp).mpr (hs.trans (le_max_right _ _))⟩
    h₃ h₂ ?_ ?_
  · rcases ht with rfl|⟨rfl,rfl⟩
    · linarith only [mul_le_mul_of_nonneg_left h₁ (hr.trans_le ha).le]
    linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ha)]
  intro d y H
  left
  apply (le_div_iff₀ hp).mpr
  have hb : 0 ≤ b := ht.elim (fun h => h.ge) (fun h => hr.le.trans_eq h.1.symm)
  rcases le_total z s with h|h
  · rw [max_eq_right h,mul_comm]; exact H.2.2.2.2
  rw [max_eq_left h]
  linarith only [H.2.2.2.1,mul_nonneg hb H.1.1]

variable {J : Type} [Fintype J] [DecidableEq J] {C : Finset J} {r f q k t : ℕ}

def increment (k f q t : ℝ) := q*(k-f)+max 0 (t-f)

def edge (r k f q t n : ℝ) := r+(n*k-n*f)*(r/(n*f+increment k f q t))

theorem edge_formula (hr : 0 < r) (he : r = q*k+t) (hf : f ≤ k)
    (ht : t ≤ k) (hc : q+1 ≤ C.card) (h : q = 0 ∨ t = 0) :
    rLP r f (fun _ => k) (keep C k) = (Fintype.card J : ℝ)*k+r-edge r k f q t C.card := by
  apply whole_eval hf he ht hc
  have he' : (r : ℝ) = (q : ℝ)*k+t := by exact_mod_cast he
  have hfk : (f : ℝ) ≤ k := Nat.cast_le.mpr hf
  have hn : (q : ℝ)+1 ≤ C.card := by exact_mod_cast hc
  have hm : (C.card : ℝ) ≤ Fintype.card J := by exact_mod_cast card_le_univ _
  have hs : (r : ℝ)+((C.card : ℝ)-q-1)*f =
      C.card*(f : ℝ)+q*(k-f : ℝ)+(t-f : ℝ) := by rw [he']; ring
  have hmax : C.card*(f : ℝ)+increment k f q t =
      max (C.card*(f : ℝ)+q*(k-f : ℝ)) ((r : ℝ)+((C.card : ℝ)-q-1)*f) := by
    rw [hs,increment,← add_assoc,add_max,add_zero]
  rw [edge,hmax]
  apply edge_value (Nat.cast_pos.mpr hr)
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg _))
  · positivity
  · exact mul_le_mul_of_nonneg_left hfk (Nat.cast_nonneg _)
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith only [hn]) (Nat.cast_nonneg _))
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hfk))
  rcases h with h|h
  · right; simp [h] at he' ⊢; exact he'.symm
  left; simp [h]

theorem edge_mono {r k f q t n m : ℝ} (hr : 0 < r) (hf : 0 < f)
    (hk : f < k) (hq : 0 ≤ q) (hn : 0 < n) (hm : n ≤ m) :
    edge r k f q t n ≤ edge r k f q t m := by
  have hi : 0 ≤ increment k f q t :=
    add_nonneg (mul_nonneg hq (sub_nonneg.mpr hk.le)) (le_max_left _ _)
  have hm' := hn.trans_le hm
  unfold edge
  rw [add_le_add_iff_left,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hm)
    (mul_nonneg (mul_pos (sub_pos.mpr hk) hr).le hi)]

/-- Every whole-stripe point retaining at least q+1 groups beats
every tail optimum. Use an interior cap between A and zero. -/
theorem beats_tail (hr : 0 < r) (he : r = q*k+t) (hk : f < k)
    (hc : q+1 ≤ C.card) :
    rLP r f (fun _ => k) (keep C k) <
      (Fintype.card J : ℝ)*k-q*(k-f : ℝ) := by
  have hq : q*f < r := by
    rcases eq_zero_or_pos q with h|h
    · simpa [h] using hr
    exact (Nat.mul_lt_mul_of_pos_left hk h).trans_le ((Nat.le_add_right _ _).trans_eq he.symm)
  have hq' : (q : ℝ)*f < r := by exact_mod_cast hq
  have hn : (q : ℝ) < C.card := Nat.cast_lt.mpr hc
  have hf : (f : ℝ) < k := Nat.cast_lt.mpr hk
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  let n : ℝ := C.card
  let a := (r : ℝ)+((Fintype.card J : ℝ)-n)*k
  let s := (r : ℝ)+(n-q)*f
  let x := (r : ℝ)/s
  let d := ((r : ℝ)-n*f*x)/a
  have hA : (r : ℝ) ≤ a := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ C))) (Nat.cast_nonneg _))
  have hS : (r : ℝ) ≤ s := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hn.le) (Nat.cast_nonneg _))
  have ha := hr'.trans_le hA
  have hs := hr'.trans_le hS
  have hx : 0 < x := div_pos hr' hs
  have hx' : x ≤ 1 := (div_le_one hs).mpr hS
  have hX : s*x = r := mul_div_cancel₀ _ hs.ne'
  have hsx : ((r : ℝ)+(n-q)*f)*x = r := hX
  have hD : a*d = r-n*f*x := mul_div_cancel₀ _ ha.ne'
  have hd : 0 ≤ d := by
    apply div_nonneg _ ha.le
    linarith only [hsx,mul_pos (sub_pos.mpr hq') hx]
  have hdx : d ≤ x := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hD,hsx,mul_le_mul_of_nonneg_right hA hx.le,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) f)) hx.le]
  have H : threeCuts r f k q t (Fintype.card J) C.card d x := by
    have he' : (r : ℝ) = (q : ℝ)*k+t := by exact_mod_cast he
    unfold threeCuts
    unfold a at hD
    unfold n at hD hsx
    refine ⟨by linarith only [hD],?_,?_⟩
    · linarith only [hsx,congrArg (·*x) he',
        mul_le_mul_of_nonneg_left hdx (Nat.cast_nonneg (α := ℝ) t)]
    linarith only [hsx,mul_nonneg (Nat.cast_nonneg (α := ℝ) f) hx.le]
  have G := keep_feasible hk.le he ⟨hd,hdx.trans hx'⟩ ⟨hx.le,hx'⟩ H
  apply lt_of_le_of_lt (lp_le G)
  rw [keep_cost]
  have hh : (q : ℝ) < n*x := by
    apply lt_of_mul_lt_mul_left _ hs.le
    unfold s at hX ⊢
    linarith only [congrArg (n*·) hX,mul_pos (sub_pos.mpr (show (q : ℝ) < n from hn))
      (sub_pos.mpr hq')]
  have hw := mul_lt_mul_of_pos_right hh (sub_pos.mpr hf)
  unfold a at hD
  unfold n at hD hw
  linarith only [hD,hw]

theorem tail_order (C : Finset J) (hr : 0 < r) (hf : f ≤ k)
    (hq : q*k ≤ r) (hn : C.card ≤ q) :
    (Fintype.card J : ℝ)*k-q*(k-f : ℝ) ≤ rLP r f (fun _ => k) (keep C k) := by
  rw [whole_tail C hr hf ((Nat.mul_le_mul_right _ hn).trans hq)]
  have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (C.card : ℝ) ≤ q)
    (sub_nonneg.mpr (Nat.cast_le.mpr hf : (f : ℝ) ≤ k))
  linarith only [hu]

theorem first_minimal (C : Finset J) (hr : 0 < r) (hf : 0 < f) (hk : f < k)
    (he : r = q*k+t) (ht : t < k)
    (h : q = 0 ∨ t = 0 ∨ Fintype.card J ≤ q+1) :
    rLP r f (fun _ => k) (keep (univ : Finset J) k) ≤ rLP r f (fun _ => k) (keep C k) := by
  have hm := card_le_univ C
  have hq : q*k ≤ r := by omega
  rcases le_or_gt (Fintype.card J) q with ha|ha
  · rw [whole_tail univ hr hk.le (by rw [card_univ]; exact (Nat.mul_le_mul_right _ ha).trans hq),
      card_univ]
    have ht' := tail_order C hr hk.le (Nat.mul_le_mul_right _ ha |>.trans hq) hm
    linarith only [ht']
  have hcard : q+1 ≤ (univ : Finset J).card := by rw [card_univ]; omega
  rcases le_or_gt C.card q with hl|hl
  · exact (beats_tail hr he hk hcard).le.trans (tail_order C hr hk.le hq hl)
  by_cases hh : Fintype.card J ≤ q+1
  · rw [show C = univ by exact eq_univ_of_card C (by omega)]
  have h' : q = 0 ∨ t = 0 := by tauto
  rw [edge_formula hr he hk.le ht.le hcard h',edge_formula hr he hk.le ht.le hl h',card_univ]
  exact sub_le_sub_left (edge_mono (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hf)
    (Nat.cast_lt.mpr hk) (Nat.cast_nonneg _) (Nat.cast_pos.mpr (by omega))
    (Nat.cast_le.mpr hm)) _

end InfoTheory.PaperProofs.MdsConvertibleCodes.Split
