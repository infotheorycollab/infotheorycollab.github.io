module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Totient
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Geometry of finite four-cut polytopes. Edges have a distinguished
orientation solely for indexing each unordered vertex pair once. -/
open Finset SimpleGraph
namespace InfoTheory.PaperProofs.SymbolPairFCC

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Painting (n : ℕ) := Fin n → Color
abbrev Vec (n : ℕ) := Edge n → ℝ
variable {n : ℕ}

def indicator (f : Painting n) : Vec n :=
  fun e => disagreement (f e.val.1) (f e.val.2)
def CUT (n : ℕ) := convexHull ℝ (Set.range (indicator (n := n)))
def center (n : ℕ) : Vec n := fun _ => 3/4
def spot (e : Edge n) (b : Bool) : Vec n :=
  fun i => if i = e then (if b then 1 else 0) else 3/4

theorem average_cuts {I : Type} [Fintype I] [Nonempty I] (f : I → Painting n) (p : Vec n)
    (h : ∀ e, ∑ i, indicator (f i) e = (Fintype.card I:ℝ)*p e) : p ∈ CUT n := by
  let w (_ : I) := (Fintype.card I:ℝ)⁻¹
  have hc : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hw : ∑ i, w i = 1 := by simp [w,hc]
  have he : p = ∑ i, w i • indicator (f i) := by
    ext e
    rw [Finset.sum_apply];simp only [Pi.smul_apply,smul_eq_mul,w,← Finset.mul_sum,h]
    field_simp
  rw [he]
  exact (convex_convexHull ℝ _).sum_mem (by intros;unfold w;positivity) hw
    (fun i _ => subset_convexHull ℝ _ ⟨f i,rfl⟩)

theorem beta_mem (hn : 2 ≤ n) : (fun _ : Edge n => beta n) ∈ CUT n := by
  apply average_cuts (I := Equiv.Perm (Fin n)) (fun e i => tint (e i))
  exact fun e => beta_average hn _ _ e.property.ne


def recolor (i : Fin n) (a : Color) (f : Painting n) : Painting n :=
  fun j => if i=j then xorColor a (f j) else f j

theorem uniform_edge (i : Fin n) (g : Painting n → Color)
    (hg : ∀ a f, g (recolor i a f) = g f) :
    ∑ f : Painting n, disagreement (f i) (g f) =
      (Fintype.card (Painting n):ℝ)*(3/4) := by
  have hall (x y : Color) : ∑ a, disagreement (xorColor a x) y = 3 := by
    rcases x with ⟨x1,x2⟩
    rcases y with ⟨y1,y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
      norm_num [Fintype.sum_prod_type,Fintype.sum_bool,xorColor,disagreement]
  have he (a : Color) :
      ∑ f : Painting n, disagreement (xorColor a (f i)) (g f) =
      ∑ f : Painting n, disagreement (f i) (g f) := by
    have hi : Function.Involutive (recolor i a) := by
      intro f
      ext j <;> by_cases h : i=j <;> simp [recolor,h,xorColor]
    have ht := hi.bijective.sum_comp (fun f => disagreement (f i) (g f))
    simp only [hg] at ht
    simpa [recolor] using ht
  have h : ∑ f : Painting n, (3:ℝ) =
      ∑ _ : Color, ∑ f : Painting n, disagreement (f i) (g f) := by
    have h1 := sum_congr (s₁ := univ) rfl (fun a _ => he a)
    rw [← h1]
    rw [sum_comm (s := univ) (t := univ) (f := fun a f => disagreement (xorColor a (f i)) (g f))]
    simp_rw [hall]
  simp only [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Color=4 by decide] at h
  norm_num at h ⊢
  linarith

theorem center_mem (n : ℕ) : center n ∈ CUT n := by
  apply average_cuts (I := Painting n) id
  exact fun e => uniform_edge e.val.1 (fun f => f e.val.2)
    (fun _ _ => by simp [recolor,e.property.ne])

def lock (e : Edge n) (b : Bool) (f : Painting n) : Painting n :=
  fun j => if j=e.val.2 then
    (if b then (!(f e.val.1).1,(f e.val.1).2) else f e.val.1) else f j

theorem span_edge (e : Edge n) (b : Bool) : spot e b ∈ CUT n := by
  apply average_cuts (lock e b)
  intro i
  by_cases hie : i=e
  · subst i
    have hh (f : Painting n) : indicator (lock e b f) e = if b then 1 else 0 := by
      cases b
      · simp [indicator,lock,e.property.ne,disagreement]
      · simp [indicator,lock,e.property.ne,disagreement]
        intro h
        have he := congrArg Prod.fst h
        simp at he
    simp [hh,spot]
  have hx : (i.val.1 ≠ e.val.1 ∧ i.val.1 ≠ e.val.2) ∨
      (i.val.2 ≠ e.val.1 ∧ i.val.2 ≠ e.val.2) := by
    have hi := i.property
    have he := e.property
    by_contra! h
    apply hie
    ext <;> grind
  have ht (u v : Fin n) (hu : u ≠ e.val.1 ∧ u ≠ e.val.2) (h : u ≠ v) :
      ∑ f : Painting n, disagreement (lock e b f u) (lock e b f v) =
        (Fintype.card (Painting n):ℝ)*(3/4) := by
    have hh (f : Painting n) : lock e b f u = f u := by simp [lock,hu.2]
    simp_rw [hh]
    apply uniform_edge u (fun f => lock e b f v)
    intro a f
    simp [lock,recolor,h,hu.1]
  rw [spot,ite_eq_right hie]
  unfold indicator
  rcases hx with h|h
  · exact ht _ _ h i.property.ne
  · have he (x y : Color) : disagreement x y = disagreement y x := by
      simp [disagreement,eq_comm]
    exact (sum_congr rfl (fun _ _ => he _ _)).trans (ht _ _ h i.property.ne.symm)

def cost (x : ℝ) := 4*max x 0 + 4/3*max (-x) 0
def ballCost (p : Vec n) := ∑ i, cost (p i-3/4)

theorem ball (p : Vec n) (hp : ballCost p ≤ 1) : p ∈ CUT n := by
  let w : Option (Edge n) → ℝ := fun i => match i with
    | none => 1-ballCost p
    | some e => cost (p e-3/4)
  let z : Option (Edge n) → Vec n := fun i => match i with
    | none => center n
    | some e => spot e (decide (3/4 ≤ p e))
  have hw : ∑ i, w i = 1 := by rw [Fintype.sum_option];simp [w,ballCost]
  have hw' (i) (_ : i ∈ univ) : 0 ≤ w i := by
    cases i
    · exact sub_nonneg.mpr hp
    · simp only [w,cost]; positivity
  have hz (i) (_ : i ∈ univ) : z i ∈ CUT n := by
    cases i
    · exact center_mem n
    · exact span_edge _ _
  have hh := (convex_convexHull ℝ _).sum_mem hw' hw hz
  suffices ∑ i, w i • z i = p by rwa [this] at hh
  ext i
  rw [Finset.sum_apply];simp only [Pi.smul_apply,smul_eq_mul]
  have he (e : Edge n) :
      w (some e)*z (some e) i = cost (p e-3/4)*(3/4) +
        (if i=e then p i - 3/4 else 0) := by
    by_cases h : i=e
    · subst e
      simp only [w,z,spot,ite_true,cost,decide_eq_true_eq,max_def]
      split_ifs <;> linarith
    · simp [w,z,spot,h]
  rw [Fintype.sum_option]
  simp_rw [he]
  rw [sum_add_distrib,← Finset.sum_mul]
  simp [w,z,center,ballCost]
  ring

theorem open_ball (p : Vec n) (hp : ballCost p < 1) : p ∈ interior (CUT n) := by
  have ho : IsOpen {q : Vec n | ballCost q < 1} :=
    isOpen_lt (by unfold ballCost cost; fun_prop) continuous_const
  exact mem_interior.mpr ⟨_,fun _ h => ball _ (le_of_lt h),ho,hp⟩

theorem center_interior (n : ℕ) : center n ∈ interior (CUT n) := by
  apply open_ball
  norm_num [ballCost,cost,center]

theorem twice_edges (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i)
    (hz : ∀ i, f i i = 0) :
    2*∑ e : Edge n, f e.val.1 e.val.2 = ∑ i, ∑ j, f i j := by
  have he : ∑ e : Edge n, f e.val.1 e.val.2 =
      ∑ i, ∑ j, if i<j then f i j else 0 := by
    rw [← Fintype.sum_prod_type' (fun i j => if i<j then f i j else 0),← sum_filter]
    exact (sum_subtype _ (by simp) (fun e : Fin n × Fin n => f e.1 e.2)).symm
  rw [he,two_mul]
  conv_lhs => rhs;rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt]
  · simp [h,hz]
  · simp [h,h.not_gt,hs j i]

theorem edge_size (n : ℕ) : 2*(Fintype.card (Edge n):ℝ) = n*(n-1:ℝ) := by
  have he := twice_edges (n := n) (fun i j => if i=j then 0 else 1)
    (by intros;simp [eq_comm]) (by simp)
  have ht (i : Fin n) : (∑ j, if i=j then (0:ℝ) else 1) = n-1 := by
    have h (j : Fin n) : (if i=j then (0:ℝ) else 1) = 1-(if i=j then 1 else 0) :=
      by split <;> norm_num
    simp_rw [h,sum_sub_distrib]
    simp
  have he' (e : Edge n) : (if e.val.1=e.val.2 then (0:ℝ) else 1) = 1 := ite_eq_right e.property.ne
  simp only [he',ht] at he
  simpa [mul_sub] using he

theorem edge_choose (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  by_cases hn : n=0
  · subst n; simp
  have he := edge_size n
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ n by omega),← Nat.cast_mul] at he
  have h : 2*Fintype.card (Edge n) = n*(n-1) := by exact_mod_cast he
  rw [Nat.choose_two_right,← h,Nat.mul_div_cancel_left _ (by decide)]

theorem clique_bound (f : Painting n) :
    ∑ e, indicator f e ≤ (turanNumber n 4:ℝ) := by
  let g (i : ℕ) := if h : i < n then f ⟨i,h⟩ else (false,false)
  have h := cut_bound n (n/4) (fun _ => 1) g
  simp [volume] at h
  have he := turan_exact n
  have hb : cut n (fun _ => 1) g ≤ 2*turanNumber n 4 := by
    have e1 : n = n%4+4*(n/4) := (Nat.mod_add_div n 4).symm
    have e2 : n%4 + (4-n%4)=4 := by omega
    nlinarith [congrArg (fun t : ℕ => t^2) e1,congrArg (fun t : ℕ => t*(n%4)) e2,
      congrArg (fun t : ℕ => (2*(n/4)+1)*t) e1]
  have ht : (cut n (fun _ => 1) g:ℝ) = 2*∑ e, indicator f e := by
    unfold indicator
    rw [twice_edges (fun i j => disagreement (f i) (f j))
      (by intros;simp [disagreement,eq_comm]) (by simp [disagreement])]
    unfold cut
    simp only [← Fin.sum_univ_eq_sum_range,g,dite_eq_left,Fin.isLt]
    simp [disagreement]
  have hh : (cut n (fun _ => 1) g:ℝ) ≤ 2*(turanNumber n 4:ℝ) := by exact_mod_cast hb
  linarith

theorem beta_rates (hn : 2 ≤ n) :
    1/(4*n:ℝ) ≤ beta n - 3/4 ∧ beta n - 3/4 ≤ 2/(n:ℝ) ∧ beta n ≤ 1 ∧
    1/(2*n:ℝ) ≤ 8/3-2/beta n ∧ 8/3-2/beta n ≤ 8/(n:ℝ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  have he := turan_exact n
  have hl : 3*(n:ℝ)^2 ≤ 8*(turanNumber n 4:ℝ)+4 := by
    have hb : n%4*(4-n%4) ≤ 4 := by
      have h : n%4 < 4 := Nat.mod_lt _ (by decide)
      generalize n%4 = r at *
      interval_cases r <;> decide
    exact_mod_cast (he.le.trans (Nat.add_le_add_left hb _))
  have hu : 8*(turanNumber n 4:ℝ) ≤ 3*(n:ℝ)^2 := by
    exact_mod_cast (Nat.le_add_right _ _).trans he.ge
  have h1 : 1/(4*n:ℝ) ≤ beta n - 3/4 := by unfold beta;field_simp;linarith
  have h2 : beta n - 3/4 ≤ 2/(n:ℝ) := by unfold beta;field_simp;linarith
  have h3 : beta n ≤ 1 := by
    by_cases hh : n < 4
    · interval_cases n <;> norm_num [beta,turanNumber_eq,Nat.choose_two_right]
    have hh' : (4:ℝ) ≤ n := by exact_mod_cast (le_of_not_gt hh)
    unfold beta
    field_simp
    nlinarith
  have hb : 3/4 ≤ beta n := by linarith [show 0 < 1/(4*n:ℝ) by positivity]
  have hb' : 0 < beta n := by linarith
  refine ⟨h1,h2,h3,?_,?_⟩
  · field_simp at h1 ⊢
    linarith
  · field_simp at h2 ⊢
    linarith

def price (w p : Vec n) := ∑ e, w e*p e
def ValidCut (w : Vec n) (B : ℝ) := ∀ p ∈ CUT n, price w p ≤ B

theorem slack {w : Vec n} {B : ℝ} (hv : ValidCut w B) :
    ‖w‖/4 ≤ B-price w (center n) := by
  have hb := hv _ (center_mem n)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro e
  have he (b : Bool) :
      price w (spot e b) - price w (center n) = w e*((if b then 1 else 0)-3/4) := by
    rw [price,price,← sum_sub_distrib,sum_eq_single e]
    · simp [spot,center,mul_sub]
    · intro i _ hi; simp [spot,center,hi]
    · simp
  have hp := he true
  have hn := he false
  norm_num at hp hn
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hv _ (span_edge e true),hv _ (span_edge e false)]

theorem strict_slack {w p : Vec n} {B : ℝ} (hv : ValidCut w B)
    (hw : w ≠ 0) (hp : ballCost p < 1) : price w p < B := by
  have hn := norm_pos_iff.mpr hw
  let D := B - price w (center n)
  have hd : 0 < D := by unfold D;linarith [slack hv]
  have he : price w p - price w (center n) ≤ D * ballCost p := by
    rw [price,price,← sum_sub_distrib,ballCost,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have h (b : Bool) : w i*((if b then 1 else 0)-3/4) ≤ D := by
      have he' : price w (spot i b) - price w (center n) = w i*((if b then 1 else 0)-3/4) := by
        rw [price,price,← sum_sub_distrib,sum_eq_single i]
        · simp [spot,center,mul_sub]
        · intro j _ hj; simp [spot,center,hj]
        · simp
      rw [← he']
      exact sub_le_sub_right (hv _ (span_edge i b)) _
    unfold cost center
    rcases le_total 0 (p i-3/4) with hq|hq
    · rw [max_eq_left hq,max_eq_right (by linarith)]
      have h' := mul_le_mul_of_nonneg_right (h true) hq
      norm_num at h'
      linarith
    · rw [max_eq_right hq,max_eq_left (by linarith)]
      have h' := mul_le_mul_of_nonneg_right (h false) (neg_nonneg.mpr hq)
      norm_num at h'
      linarith
  have hh := mul_lt_mul_of_pos_left hp hd
  unfold D at hh he
  linarith

theorem profile_slack {w : Vec n} {B : ℝ} (hv : ValidCut w B) (hw : w ≠ 0)
    (p : ℕ → ℝ) (hp : ∀ h ≥ 1, |p h - 3/4| < 1/(4*(n.choose 2:ℝ)))
    (bin : Fin n → ℕ) (hi : Function.Injective bin) :
    price w (fun e => p (Nat.dist (bin e.val.1) (bin e.val.2))) < B := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp hw
  have : Nonempty (Edge n) := ⟨e⟩
  have hn : 0 < (n.choose 2:ℝ) := by rw [← edge_choose]; positivity
  apply strict_slack hv hw
  unfold ballCost
  have ht : ∑ _ : Edge n, 1/(n.choose 2:ℝ) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,edge_choose]
    field_simp
  rw [← ht]
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro i _
  have hd : 1 ≤ Nat.dist (bin i.val.1) (bin i.val.2) := by
    have := hi.ne i.property.ne
    unfold Nat.dist
    omega
  have hb := abs_lt.mp (hp _ hd)
  simp only [cost,max_def]
  rw [show (1:ℝ)/(4*(n.choose 2:ℝ)) = 1/(n.choose 2:ℝ)/4 by ring] at hb
  split_ifs <;> linarith

def ratio (w : Vec n) (B : ℝ) :=
  (2*∑ e, max (w e) 0)/(B + ∑ e, max (-w e) 0)

theorem dual_ceiling (hn : 2 ≤ n) {w : Vec n} {B : ℝ}
    (hv : ValidCut w B) (hw : w ≠ 0) : ratio w B ≤ 2/beta n := by
  have hb := hv _ (beta_mem hn)
  unfold price at hb
  rw [← Finset.sum_mul] at hb
  let P := ∑ e, max (w e) 0
  let M := ∑ e, max (-w e) 0
  have he : ∑ e, w e = P-M := by
    unfold P M
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [max_def]
    split_ifs <;> linarith
  rw [he] at hb
  obtain ⟨h1,_,h3,_⟩ := beta_rates hn
  have hp : 0 < beta n := by linarith [show 0 ≤ 1/(4*n:ℝ) by positivity]
  have hm : 0 ≤ M := sum_nonneg fun _ _ => le_max_right _ _
  have hh : 0 ≤ P := sum_nonneg fun _ _ => le_max_right _ _
  have hB : 0 < B+M := by
    have h := slack hv
    unfold price center at h
    rw [← Finset.sum_mul,he] at h
    linarith [norm_pos_iff.mpr hw]
  change 2*P/(B+M) ≤ _
  rw [div_le_div_iff₀ hB hp]
  nlinarith

theorem sharp_ceiling (hn : 2 ≤ n) :
    ValidCut (fun _ : Edge n => 1) (turanNumber n 4) ∧
    ratio (fun _ : Edge n => 1) (turanNumber n 4) = 2/beta n ∧
    2/beta n = 2*(n.choose 2:ℝ)/(turanNumber n 4) ∧ (2:ℝ)/beta 6 = 30/13 := by
  have ht : (turanNumber n 4:ℝ) ≠ 0 := by
    have hb := (beta_rates hn).1
    by_contra hh
    rw [beta,hh] at hb
    simp only [mul_zero,zero_div] at hb
    linarith [show 0 ≤ 1/(4*n:ℝ) by positivity]
  have he : 2/beta n = 2*(n.choose 2:ℝ)/(turanNumber n 4) := by
    rw [beta,← edge_choose,← edge_size]
    rw [div_div_eq_mul_div]
    ring
  refine ⟨?_,?_,he,?_⟩
  · intro p hp
    have hl : IsLinearMap ℝ (price (fun _ : Edge n => 1)) := by
      constructor
      · intros; simp [price,sum_add_distrib]
      · intros; simp [price,Finset.mul_sum]
    exact convexHull_min (fun _ h => by
      obtain ⟨f,rfl⟩ := h
      simpa [price] using clique_bound f) (convex_halfSpace_le hl _) hp
  · simp [ratio,he,edge_choose]
  · norm_num [beta,turanNumber_eq,Nat.choose_two_right]

open Filter
open scoped Topology

def standalone (w : Vec n) (B : ℝ) (d : Edge n → ℝ) (α : ℝ) :=
  (∑ e, max (w e) 0*(2-α*d e))/(B + ∑ e, max (-w e) 0)

theorem positive_denominator {w : Vec n} {B : ℝ} (hv : ValidCut w B) (hw : w ≠ 0) :
    0 < B + ∑ e, max (-w e) 0 := by
  have ht : (∑ e, w e)*(3/4) + ∑ e, max (-w e) 0 ≥ 0 := by
    rw [sum_mul,← sum_add_distrib]
    apply sum_nonneg
    intro i _
    simp only [max_def]
    split <;> linarith
  have h := slack hv
  unfold price center at h
  rw [← sum_mul] at h
  linarith [norm_pos_iff.mpr hw]

theorem standalone_bound {w : Vec n} {B : ℝ} (hv : ValidCut w B) (hw : w ≠ 0)
    {p : Vec n} (hp : p ∈ CUT n) (hu : ∀ e, p e ≤ 1)
    {C α : ℝ} (hc : 0 ≤ C) (d : Edge n → ℝ)
    (hd : ∀ e, 0 < w e → 2-α*d e ≤ C*p e) :
    standalone w B d α ≤ C := by
  apply (div_le_iff₀ (positive_denominator hv hw)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left (hv p hp) _) hc)
  rw [price,← sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  by_cases h : 0 < w i
  · rw [max_eq_left h.le,max_eq_right (by linarith : -w i ≤ 0)]
    linarith [mul_le_mul_of_nonneg_left (hd i h) h.le]
  rw [max_eq_right (by linarith : w i ≤ 0),max_eq_left (by linarith : 0 ≤ -w i),zero_mul]
  exact mul_nonneg hc (by nlinarith [hu i])

theorem standalone_ceiling (hn : 2 ≤ n) {w : Vec n} {B : ℝ}
    (hv : ValidCut w B) (hw : w ≠ 0) (d : Edge n → ℝ)
    (hd : ∀ e, 0 ≤ d e) {α : ℝ} (ha : 0 ≤ α) :
    standalone w B d α ≤ 2/beta n := by
  apply le_trans _ (dual_ceiling hn hv hw)
  apply div_le_div_of_nonneg_right _ (positive_denominator hv hw).le
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg ha (hd _))) (le_max_right _ _)

theorem standalone_sharp (hn : 2 ≤ n) (d : Edge n → ℝ) :
    Tendsto (standalone (fun _ : Edge n => 1) (turanNumber n 4) d)
      (𝓝[>] 0) (𝓝 (2/beta n)) := by
  let w : Vec n := fun _ => 1
  let B := (turanNumber n 4:ℝ)
  have he : standalone w B d 0 = 2/beta n := by
    rw [← (sharp_ceiling hn).2.1]
    simp [standalone,ratio,w,B,mul_comm]
  rw [← he]
  change Tendsto (standalone w B d) _ _
  apply tendsto_nhdsWithin_of_tendsto_nhds
  apply Continuous.tendsto
  unfold standalone
  apply Continuous.div_const
  fun_prop

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Balanced-block mixture barrier and spectral cone of the uniform
four-quarter process. Fourier summation uses the exact second Bernoulli
polynomial series and its translates by a quarter turn. -/
open Filter Real MeasureTheory Set
open scoped ENNReal
namespace InfoTheory.PaperProofs.SymbolPairFCC

def profile (m : Measure (Ioi (0:ℝ))) (h : ℕ) :=
  ∫ l, (l.val:ℝ)⁻¹ * max (1-(h:ℝ)/l.val) 0 ∂m

theorem mixture_bound (m : Measure (Ioi (0:ℝ))) [IsProbabilityMeasure m]
    {h : ℕ} (hh : 1 ≤ h) : profile m h ≤ 1/(4*h) := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have hb (l : Ioi (0:ℝ)) :
      l.val⁻¹ * max (1-(h:ℝ)/l.val) 0 ≤ 1/(4*h) := by
    have hl : 0 < l.val := l.property
    rcases le_total (1-(h:ℝ)/l.val) 0 with he | he
    · rw [max_eq_right he,mul_zero]; positivity
    rw [max_eq_left he]
    field_simp
    nlinarith [sq_nonneg (l.val-2*h)]
  have ht := integral_mono_of_nonneg (μ := m)
    (f := fun l => l.val⁻¹ * max (1-(h:ℝ)/l.val) 0)
    (Eventually.of_forall fun l => mul_nonneg (inv_nonneg.mpr l.property.le)
      (le_max_right _ _)) (integrable_const _) (Eventually.of_forall hb)
  simpa [profile] using ht

theorem mixture_barrier (m : Measure (Ioi (0:ℝ))) [IsProbabilityMeasure m]
    {s R : ℝ} (hs : 0 < s) (hr : 0 ≤ R)
    (hd : ∀ h : ℕ, 1 ≤ h → 2*s ≤ 3/4*R*(1+profile m h) + h) :
    8/3*s-4*√2/3*√s ≤ R := by
  let x := √(2*s)
  have hx : x^2 = 2*s := Real.sq_sqrt (by positivity)
  have hx' : 0 ≤ x := by unfold x; positivity
  have he : x = √2*√s := Real.sqrt_mul (by norm_num) _
  suffices x^2-x ≤ 3/4*R by linarith
  by_cases h : x < 1
  · nlinarith
  let n := ⌊(x+1)/2⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ) ≤ (x+1)/2 := Nat.floor_le (by positivity)
  have h2 : (x+1)/2 < n+1 := Nat.lt_floor_add_one _
  have h3 : (2*n-x)^2 ≤ 1 := by nlinarith
  have h4 : x^2 ≤ 3/4*R*(1+1/(4*n))+n := by
    rw [hx]
    apply (hd n hn).trans
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_right (mixture_bound m hn) _) (by positivity)) _
  have hp : (0:ℝ) < n := by linarith
  field_simp at h4
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*n+1 by positivity)
  linarith

def radius (x : ℝ) := min (Int.fract x) (1-Int.fract x)
def tent (x : ℝ) := max (1-4*radius x) 0
def coefficient (m : ℕ) := 4*(1-cos (π*m/2))/(π^2*(m:ℝ)^2)
def wave (m : ℕ) (x : ℝ) := cos (2*π*m*x)

theorem radius_range (x : ℝ) : radius x ∈ Icc (0:ℝ) (1/2) := by
  have h1 := Int.fract_nonneg x
  have h2 := Int.fract_lt_one x
  unfold radius
  rw [mem_Icc]
  exact ⟨le_min h1 (by linarith),by rcases le_total (Int.fract x) (1/2) with h|h;exact (min_le_left _ _).trans h;exact (min_le_right _ _).trans (by linarith)⟩

theorem wave_radius (m : ℕ) (x : ℝ) : wave m (radius x) = wave m x := by
  have hf : wave m (Int.fract x) = wave m x := by
    unfold wave Int.fract
    rw [show 2*π*m*(x-⌊x⌋) = 2*π*m*x - (↑((m:ℤ)*⌊x⌋):ℝ)*(2*π) by push_cast; ring,
      Real.cos_sub_int_mul_two_pi]
  rw [← hf]
  unfold radius
  rcases le_total (Int.fract x) (1-Int.fract x) with he|he
  · rw [min_eq_left he]
  rw [min_eq_right he]
  unfold wave
  rw [show 2*π*m*(1-Int.fract x) = (↑(m:ℤ):ℝ)*(2*π) - 2*π*m*Int.fract x by push_cast; ring,
    Real.cos_int_mul_two_pi_sub]

theorem cosine_sum {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun m : ℕ => 1/(m:ℝ)^2 * wave m x) (π^2*(x^2-x+6⁻¹)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  norm_num [Nat.factorial] at h
  convert h using 1
  · simp [wave]
  have he := bernoulliFun_two x
  simp [bernoulliFun] at he
  rw [he]
  ring

theorem tent_series (x : ℝ) :
    HasSum (fun m => coefficient m * wave m x) (tent x - 1/4) := by
  let d := radius x
  obtain ⟨hd,hd'⟩ := radius_range x
  change 0 ≤ d at hd
  change d ≤ 1/2 at hd'
  have h1 := cosine_sum (x := d) ⟨hd,by linarith⟩
  have h2 := cosine_sum (x := d+1/4) ⟨by linarith,by linarith⟩
  have h3 := cosine_sum (x := |d-1/4|) ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have ht := (h1.sub ((h2.add h3).div_const 2)).mul_left (4/π^2)
  convert ht using 1
  · funext m
    have he : wave m |d-1/4| = wave m (d-1/4) := by
      rcases le_total 0 (d-1/4) with hh|hh
      · rw [abs_of_nonneg hh]
      · rw [abs_of_nonpos hh,wave,mul_neg,cos_neg]; rfl
    change coefficient m * wave m x =
      4/π^2 * (1/(m:ℝ)^2 * wave m d -
        (1/(m:ℝ)^2*wave m (d+1/4) + 1/(m:ℝ)^2*wave m |d-1/4|)/2)
    rw [he,← wave_radius m x]
    change coefficient m * wave m d = _
    unfold coefficient wave
    rw [mul_add,mul_sub (2*π*m),cos_add,cos_sub,show 2*π*m*(1/4) = π*m/2 by ring]
    ring
  · change max (1-4*d) 0 - 1/4 = _
    rcases le_total d (1/4) with hh|hh
    · rw [abs_of_nonpos (by linarith : d-1/4 ≤ 0),max_eq_left (by linarith)]
      field_simp
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ d-1/4),max_eq_right (by linarith)]
      field_simp
      ring

theorem positive_coef (m : ℕ) : 0 ≤ coefficient m := by
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))) (by positivity)

theorem total_coef : HasSum coefficient (3/4) := by
  have h := tent_series 0
  norm_num [wave,tent,radius] at h
  exact h

theorem difference_series (x : ℝ) :
    HasSum (fun m => coefficient m * (1 - wave m x)) (1-tent x) := by
  convert total_coef.sub (tent_series x) using 1
  · funext m; simp [mul_sub]
  · ring

def quarter (x : ℝ) : ℤ := ⌊4*Int.fract x⌋
def matchSet (x : ℝ) := {u | quarter u = quarter (u+x)}

theorem wrap (u x : ℝ) (hu : u ∈ Ico (0:ℝ) 1) :
    Int.fract (u+x) =
      if u+Int.fract x < 1 then u+Int.fract x else u+Int.fract x-1 := by
  have h := Int.fract_eq_self.mpr hu
  split
  · rw [← h,Int.fract_fract_add]
    exact Int.fract_add_eq_add_iff.mpr (by rwa [h])
  next hh =>
    have he := Int.fract_add_eq_add_sub_one_iff.mpr
      (show 1 ≤ Int.fract u + Int.fract x by rw [h]; linarith)
    rw [h] at he
    exact he

theorem quarter_mass (x : ℝ) (j : ℤ) (hj : 0 ≤ j) (hj' : j < 4) :
    MeasureTheory.volume.real (Ico ((j:ℝ)/4) (((j:ℝ)+1)/4) ∩ matchSet x) = tent x / 4 := by
  let a := (j:ℝ)/4
  let b := ((j:ℝ)+1)/4
  let d := Int.fract x
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : b ≤ 1 := by
    have : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
    unfold b; linarith
  have hab : b = a+1/4 := by unfold a b; ring
  have hd : 0 ≤ d := Int.fract_nonneg x
  have hd' : d < 1 := Int.fract_lt_one x
  have he : Ico a b ∩ matchSet x = Ico a (b-d) ∪ Ico (a+1-d) b := by
    ext u
    by_cases hu : u ∈ Ico a b
    · have hv : u ∈ Ico (0:ℝ) 1 := ⟨ha.trans hu.1,hu.2.trans_le hb⟩
      have hq : quarter u = j := by
        rw [quarter,Int.fract_eq_self.mpr hv,Int.floor_eq_iff]
        unfold a b at hu
        constructor <;> linarith [hu.1,hu.2]
      simp only [mem_inter_iff,hu,true_and,matchSet,mem_ofPred_eq,hq,mem_union,mem_Ico]
      rw [eq_comm,quarter,Int.floor_eq_iff,wrap u x hv]
      change u ∈ Ico ((j:ℝ)/4) (((j:ℝ)+1)/4) at hu
      simp only [mem_Ico] at hu
      have hj0 : 0 ≤ (j:ℝ) := by exact_mod_cast hj
      have hj1 : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
      unfold a b d
      split <;> constructor <;> intro h
      · left; constructor <;> linarith [h.1,h.2]
      · rcases h with h|h <;> constructor <;> linarith [h.1,h.2,hu.1,hu.2]
      · right; constructor <;> linarith [h.1,h.2,hu.2]
      · rcases h with h|h <;> constructor <;> linarith [h.1,h.2,hu.1,hu.2]
    · simp only [mem_inter_iff,hu,false_and,mem_union,mem_Ico]
      simp only [mem_Ico] at hu
      grind
  have hdj : Disjoint (Ico a (b-d)) (Ico (a+1-d) b) := by
    exact Set.disjoint_left.mpr fun u ha hb => by linarith [ha.2,hb.1]
  change MeasureTheory.volume.real (Ico a b ∩ matchSet x) = max (1-4*min d (1-d)) 0 / 4
  rw [he, measureReal_union hdj measurableSet_Ico (by simp [Real.volume_Ico])
    (by simp [Real.volume_Ico]),volume_real_Ico,volume_real_Ico]
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem matched (x : ℝ) :
    MeasureTheory.volume.real (Ico 0 1 ∩ matchSet x) = tent x := by
  have hm : MeasurableSet (matchSet x) := by
    unfold matchSet quarter
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have he (n : ℕ) (hn : n ≤ 4) :
      MeasureTheory.volume.real (Ico 0 ((n:ℝ)/4) ∩ matchSet x) = n*(tent x/4) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := quarter_mass x (n:ℤ) (by omega) (by omega)
      push_cast at hs ⊢
      rw [← Ico_union_Ico_eq_Ico (show (0:ℝ) ≤ n/4 by positivity)
        (show (n:ℝ)/4 ≤ (n+1:ℝ)/4 by linarith),union_inter_distrib_right]
      rw [measureReal_union ((Ico_disjoint_Ico_same).mono
        inter_subset_left inter_subset_left) (measurableSet_Ico.inter hm)
        (measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Ico]))
        (measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Ico])),ih (by omega),hs]
      ring
  have hh := he 4 le_rfl
  norm_num at hh
  linarith

def circle (θ : ℝ) (u : ℝ) (n : ℕ) := quarter (u+n*θ)
def disagreeProb (θ : ℝ) (h : ℕ) :=
  MeasureTheory.volume.real {u ∈ Ico (0:ℝ) 1 | circle θ u 0 ≠ circle θ u h}

theorem circle_profile (θ : ℝ) (h : ℕ) :
    disagreeProb θ h = 1-tent (h*θ) ∧
    HasSum (fun m => coefficient m * (1-cos (2*π*m*h*θ))) (disagreeProb θ h) := by
  have hm : MeasurableSet (matchSet (h*θ)) := by
    unfold matchSet quarter
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have he : disagreeProb θ h = 1-tent (h*θ) := by
    have hs : {u ∈ Ico (0:ℝ) 1 | circle θ u 0 ≠ circle θ u h} =
        Ico (0:ℝ) 1 \ matchSet (h*θ) := by ext; simp [circle,matchSet]
    have hh := measureReal_sdiff_add_inter (μ := MeasureTheory.volume) (s := Ico 0 1) hm (by simp [Real.volume_Ico])
    rw [matched,volume_real_Ico] at hh
    rw [disagreeProb,hs]
    norm_num at hh
    linarith
  refine ⟨he,?_⟩
  rw [he]
  simpa only [wave,mul_assoc] using difference_series (h*θ)

def folded (n : ℕ) (x : ℝ) := radius (n*x)
def spectrum (m : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n => ENNReal.ofReal (coefficient n) • m.map (folded n)

theorem spectrum_mass (m : Measure ℝ) :
    spectrum m univ = ENNReal.ofReal (3/4) * m univ := by
  have hf (n : ℕ) : Measurable (folded n) := by unfold folded radius; fun_prop
  simp only [spectrum, Measure.sum_apply _ MeasurableSet.univ,smul_apply,
    smul_eq_mul, Measure.map_apply (hf _) MeasurableSet.univ,preimage_univ]
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg positive_coef
    total_coef.summable,total_coef.tsum_eq]

theorem spectrum_finite (m : Measure ℝ) [IsFiniteMeasure m] :
    IsFiniteMeasure (spectrum m) := by
  exact ⟨by rw [spectrum_mass]; finiteness⟩

theorem spectrum_support (m : Measure ℝ) :
    spectrum m (Icc (0:ℝ) (1/2))ᶜ = 0 := by
  rw [spectrum,Measure.sum_apply _ measurableSet_Icc.compl]
  apply tsum_eq_zero_iff.mpr
  intro n
  rw [smul_apply,Measure.map_apply (by unfold folded radius; fun_prop)
    measurableSet_Icc.compl]
  have he : folded n ⁻¹' (Icc (0:ℝ) (1/2))ᶜ = ∅ := by
    ext θ; simp only [mem_preimage,mem_compl_iff,folded,radius_range,not_true,notMem_empty]
  rw [he]; simp

theorem spectral_identity (m : Measure ℝ) (h : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (disagreeProb θ h) ∂m =
    ∫⁻ ω, ENNReal.ofReal (1-wave h ω) ∂spectrum m := by
  let f (ω : ℝ) := ENNReal.ofReal (1-wave h ω)
  have hf : Measurable f := by unfold f wave; fun_prop
  have hg (n : ℕ) : Measurable (folded n) := by unfold folded radius; fun_prop
  have he (θ : ℝ) : ENNReal.ofReal (disagreeProb θ h) =
      ∑' n, ENNReal.ofReal (coefficient n)*f (folded n θ) := by
    rw [(circle_profile θ h).1,← (difference_series (h*θ)).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (f := fun n => coefficient n * (1 - wave n (h*θ))) (fun n => mul_nonneg (positive_coef n)
        (sub_nonneg.mpr (cos_le_one _))) (difference_series _).summable]
    apply tsum_congr
    intro n
    rw [ENNReal.ofReal_mul (positive_coef n)]
    unfold f
    rw [folded,wave_radius,
      show wave n (h*θ) = wave h (n*θ) by unfold wave; ring_nf]
  change _ = ∫⁻ ω, f ω ∂spectrum m
  simp_rw [he]
  rw [lintegral_tsum (f := fun n θ => ENNReal.ofReal (coefficient n)*f (folded n θ)) (fun n => (measurable_const.mul (hf.comp (hg n))).aemeasurable),
    spectrum,lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure,lintegral_map hf (hg n),smul_eq_mul,
    lintegral_const_mul _ (f := fun a => f (folded n a)) (hf.comp (hg n))]

def uniformPhase := MeasureTheory.volume.restrict (Ico (0:ℝ) 1)

theorem rotation (x : ℝ) :
    MeasurePreserving (fun u : ℝ => Int.fract (u+x)) uniformPhase uniformPhase := by
  have hf : Measurable (fun u : ℝ => Int.fract (u+x)) := by fun_prop
  refine ⟨hf,?_⟩
  ext S hS
  rw [Measure.map_apply hf hS, uniformPhase, Measure.restrict_apply (hf hS),
    Measure.restrict_apply hS]
  let d := Int.fract x
  have h0 : 0 ≤ d := Int.fract_nonneg x
  have h1 : d ≤ 1 := (Int.fract_lt_one x).le
  have he : (fun u : ℝ => Int.fract (u+x)) ⁻¹' S ∩ Ico 0 1 =
      ((fun u => u+d) ⁻¹' (S ∩ Ico d 1)) ∪
      ((fun u => u+(d-1)) ⁻¹' (S ∩ Ico 0 d)) := by
    ext u
    by_cases hu : u ∈ Ico (0:ℝ) 1
    · simp only [mem_inter_iff,mem_preimage,hu,and_true,mem_union,wrap u x hu,mem_Ico]
      rw [← add_sub_assoc]
      change (if u+d < 1 then u+d else u+d-1) ∈ S ↔ _
      simp only [mem_Ico] at hu
      split <;> grind
    · simp only [mem_inter_iff,mem_preimage,mem_Ico,mem_union] at hu ⊢
      grind
  have hv : Measurable (fun u => u+(d-1)) := by fun_prop
  rw [he,measure_union (Set.disjoint_left.mpr (fun u hu hv =>
      by have hh : 0 ≤ u+(d-1) := hv.2.1; have : u+d < 1 := hu.2.2; linarith))
    (hv (hS.inter measurableSet_Ico)),
    measure_preimage_add_right,measure_preimage_add_right,add_comm]
  rw [← measure_union (Ico_disjoint_Ico_same.mono inter_subset_right inter_subset_right)
    (hS.inter measurableSet_Ico),← inter_union_distrib_left,Ico_union_Ico_eq_Ico h0 h1]

theorem stationary (θ : ℝ) (n : ℕ) :
    uniformPhase.map (fun u k => circle θ u (n+k)) = uniformPhase.map (circle θ) := by
  have hf : Measurable (circle θ) := by
    apply Measurable.of_eval
    intro k
    unfold circle quarter
    fun_prop
  have he : (fun u k => circle θ u (n+k)) =
      circle θ ∘ (fun u => Int.fract (u+n*θ)) := by
    funext u k
    simp only [circle,quarter,Function.comp_apply,Int.fract_fract_add,Nat.cast_add]
    ring_nf
  rw [he,← Measure.map_map hf (rotation _).measurable,(rotation _).map_eq]

end InfoTheory.PaperProofs.SymbolPairFCC
end
