module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Periodic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Nonnegative circulations on ordered symbol-pair endpoints. We express
conservation against arbitrary vertex test functions, which is equivalent
to the coordinate constraints by testing singletons. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

abbrev Letter := Bool → Color
abbrev Windows (H : ℕ) := Fin (H+1) → Letter
abbrev Flow (H : ℕ) := Windows H → ℝ
abbrev Atoms := List (Phase × ℝ)

variable {H : ℕ}

def src (w : Windows H) : Fin H → Letter := fun a => w a.castSucc
def dst (w : Windows H) : Fin H → Letter := fun a => w a.succ
def window (s : Phase) (i H : ℕ) : Windows H := fun a => s (i+a.val)

def value (m : Flow H) (g : Windows H → ℝ) : ℝ := ∑ w, m w * g w
def Balanced (m : Flow H) :=
  ∀ g : (Fin H → Letter) → ℝ, value m (g ∘ src) = value m (g ∘ dst)
def Circulation (m : Flow H) := (∀ w, 0 ≤ m w) ∧ Balanced m
def disagreement (a b : Color) : ℝ := if a=b then 0 else 1
def point (w : Windows H) (h : ℕ) (a b : Bool) :=
  disagreement (w 0 a) (w ⟨min h H, by omega⟩ b)
def lag (h : ℕ) (a b : Bool) := (h:ℝ) + bit b - bit a
def FeasibleLP (α : ℝ) (m : Flow H) :=
  Circulation m ∧ ∀ h, 1 ≤ h → h ≤ H → ∀ a b : Bool,
    2 - α*lag h a b ≤ value m (fun w => point w h a b)
def feasibleMass (H : ℕ) (α C : ℝ) :=
  ∃ m : Flow H, FeasibleLP α m ∧ value m (fun _ => 1) ≤ C
def optimum (H : ℕ) (α : ℝ) := sInf {C | feasibleMass H α C}

def payout (L : Atoms) (f : Phase → ℝ) :=
  (L.map fun p => p.2 * f p.1).sum
def Realizes (L : Atoms) (m : Flow H) :=
  (∀ p ∈ L, 0 ≤ p.2) ∧
    ∀ i : ℕ, ∀ g : Windows H → ℝ, payout L (fun s => g (window s i H)) = value m g

theorem flow_iff (m : Flow H) :
    Balanced m ↔ ∀ v, (∑ w, if src w = v then m w else 0) =
      ∑ w, if dst w = v then m w else 0 := by
  constructor
  · intro h v
    simpa [value] using h (fun u => if u=v then 1 else 0)
  intro h g
  have group (f : Windows H → Fin H → Letter) :
      value m (g ∘ f) = ∑ v, (∑ w, if f w=v then m w else 0)*g v := by
    simp only [value, Function.comp_apply, Finset.sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun v w => if f w=v then m w*g v else 0)]
    simp
  rw [group src, group dst]
  simp only [h]

def orbit (s : Phase) (N H : ℕ) : Flow H :=
  fun w => ∑ a ∈ range N, if window s a H = w then 1 else 0

theorem eval_orbit (s : Phase) (N : ℕ) (g : Windows H → ℝ) :
    value (orbit s N H) g = ∑ a ∈ range N, g (window s a H) := by
  unfold value orbit
  simp only [Finset.sum_mul]
  rw [sum_comm]
  simp

theorem shift_sum {N : ℕ} (f : ℕ → ℝ) (hf : ∀ i, f (i+N) = f i) (i : ℕ) :
    ∑ k ∈ range N, f (k+i) = ∑ k ∈ range N, f k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he := Finset.sum_range_succ' (fun k => f (k+i)) N
    rw [Finset.sum_range_succ, Nat.add_comm N i, hf, ih] at he
    simp only [Nat.zero_add, Nat.succ_add, Nat.add_succ] at he ⊢
    linarith

theorem window_period {s : Phase} {N : ℕ} (h : ∀ i, s (i+N)=s i) (i H : ℕ) :
    window s (i+N) H = window s i H := by
  funext a
  unfold window
  rw [Nat.add_right_comm, h]

theorem window_succ (s : Phase) (i H : ℕ) :
    src (window s (i+1) H) = dst (window s i H) := by
  funext a
  simp only [src, dst, window, Fin.val_castSucc, Fin.val_succ]
  rw [show i+1+a.val = i+(a.val+1) by omega]

theorem orbit_balanced (s : Phase) (N H : ℕ) (h : ∀ i, s (i+N)=s i) :
    Circulation (orbit s N H) := by
  constructor
  · intro w
    unfold orbit
    exact sum_nonneg fun _ _ => by split <;> norm_num
  intro g
  rw [eval_orbit, eval_orbit]
  have hh := shift_sum (N := N) (fun i => g (src (window s i H)))
    (fun i => by rw [window_period h]) 1
  simpa only [Function.comp_apply, window_succ] using hh.symm

theorem phase_support (m : Flow H) (hm : Circulation m) (h : ∃ w, 0 < m w) :
    ∃ s : Phase, ∃ N : ℕ, 0 < N ∧ (∀ i, s (i+N)=s i) ∧
      ∀ i, 0 < m (window s i H) := by
  classical
  let E := {w : Windows H // 0 < m w}
  have next (e : E) : ∃ d : E, src d.val = dst e.val := by
    by_contra hn
    have hz (w : Windows H) : (if src w = dst e.val then m w else 0) = 0 := by
      split
      · exact le_antisymm (le_of_not_gt (fun hw => hn ⟨⟨w,hw⟩,by assumption⟩)) (hm.1 w)
      · rfl
    have he := (flow_iff m).mp hm.2 (dst e.val)
    simp only [hz, sum_const_zero] at he
    have hg := single_le_sum (f := fun w => if dst w=dst e.val then m w else 0)
      (fun w _ => by split; exact hm.1 w; exact le_rfl) (mem_univ e.val)
    rw [← he, ite_eq_left rfl] at hg
    exact e.property.not_ge hg
  choose step hs using next
  obtain ⟨w,hw⟩ := h
  let e (n : ℕ) : E := Nat.rec (motive := fun _ => E) ⟨w,hw⟩ (fun _ u => step u) n
  have succ (n : ℕ) : e (n+1) = step (e n) := rfl
  have recur : ∃ a b : ℕ, a < b ∧ e a = e b := by
    obtain ⟨a,b,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite e
    rcases lt_or_gt_of_ne hne with hab|hab
    · exact ⟨a,b,hab,he⟩
    · exact ⟨b,a,hab,he.symm⟩
  obtain ⟨a,b,hab,he⟩ := recur
  have hper (i : ℕ) : e (b+i) = e (a+i) := by
    induction i with
    | zero => exact he.symm
    | succ i ih => rw [Nat.add_succ, Nat.add_succ, succ, succ, ih]
  let s : Phase := fun i => (e (a+i)).val 0
  refine ⟨s,b-a,by omega,?_,?_⟩
  · intro i
    unfold s
    rw [show a+(i+(b-a)) = b+i by omega, hper]
  intro i
  suffices window s i H = (e (a+i)).val by rw [this]; exact (e (a+i)).property
  funext j
  have hh (n d : ℕ) (hd : d ≤ H) :
      (e (n+d)).val 0 = (e n).val ⟨d,by omega⟩ := by
    induction d generalizing n with
    | zero => rfl
    | succ d ih =>
      have hv := congrFun (hs (e n)) ⟨d,by omega⟩
      rw [show n+(d+1) = n+1+d by omega, ih (n+1) (by omega), succ]
      exact hv
  unfold window s
  rw [← Nat.add_assoc]
  exact hh (a+i) j.val (by omega)

theorem realizes_orbit (s : Phase) (N H : ℕ) (h : ∀ i, s (i+N)=s i) (d : ℝ) (hd : 0 ≤ d) :
    ∃ L : Atoms, Realizes L (fun w => d * orbit s N H w) := by
  let L : Atoms := (List.range N).map fun k => (fun i => s (k+i),d)
  refine ⟨L, ?_, ?_⟩
  · intro p hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    exact hd
  intro i g
  have he (k : ℕ) : window (fun j => s (k+j)) i H = window s (k+i) H := by
    funext a
    simp [window, Nat.add_assoc]
  have hh := shift_sum (N := N) (fun k => g (window s k H))
    (fun k => by rw [window_period h]) i
  have hv : value (fun w => d * orbit s N H w) g = d * value (orbit s N H) g := by
    simp only [value, Finset.mul_sum, mul_assoc]
  rw [hv, eval_orbit, ← hh, Finset.mul_sum]
  simp only [payout,L,List.map_map,Function.comp_def,he]
  have ht : (List.range N).toFinset = range N := by ext; simp
  rw [← ht, List.sum_toFinset _ List.nodup_range]

theorem eval_sub (m n : Flow H) (d : ℝ) (g : Windows H → ℝ) :
    value (fun w => m w-d*n w) g = value m g - d * value n g := by
  simp only [value, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]

def support (m : Flow H) := univ.filter (fun w => 0 < m w)

theorem peel (m n : Flow H) (hm : Circulation m) (hn : Circulation n)
    (hp : ∃ w, 0 < n w) (hsub : ∀ w, 0 < n w → 0 < m w) :
    ∃ d : ℝ, 0 ≤ d ∧ Circulation (fun w => m w-d*n w) ∧
      (support (fun w => m w-d*n w)).card < (support m).card := by
  obtain ⟨w,hw⟩ := hp
  have hex : (support n).Nonempty := ⟨w, by simp [support, hw]⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image (support n) (fun w => m w / n w) hex
  have hu' : 0 < n u := (mem_filter.mp hu).2
  let d := m u / n u
  have hd : 0 ≤ d := div_nonneg (hm.1 _) hu'.le
  refine ⟨d, hd, ⟨?_,?_⟩, ?_⟩
  · intro v
    by_cases hv : 0 < n v
    · exact sub_nonneg.mpr ((le_div_iff₀ hv).mp (hmin v (by simp [support,hv])))
    · dsimp only
      rw [le_antisymm (not_lt.mp hv) (hn.1 _), mul_zero, sub_zero]
      exact hm.1 _
  · intro g
    rw [eval_sub, eval_sub, hm.2 g, hn.2 g]
  · apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [support, mem_filter, mem_univ, true_and] at *
      exact lt_of_le_of_lt (mul_nonneg hd (hn.1 v)) (sub_pos.mp hv)
    · intro hle
      have h := hle (show u ∈ support m by simp [support,hsub u hu'])
      simp [support,d,div_mul_cancel₀ _ hu'.ne'] at h

theorem decompose (m : Flow H) (hm : Circulation m) : ∃ L : Atoms, Realizes L m := by
  classical
  by_cases h : ∃ w, 0 < m w
  · obtain ⟨s,N,hN,hper,hpos⟩ := phase_support m hm h
    have hn := orbit_balanced s N H hper
    have hp : ∃ w, 0 < orbit s N H w := by
      refine ⟨window s 0 H, ?_⟩
      unfold orbit
      exact sum_pos' (fun _ _ => by split <;> norm_num)
        ⟨0,mem_range.mpr hN,by simp⟩
    have hsub (w : Windows H) (hw : 0 < orbit s N H w) : 0 < m w := by
      by_contra hh
      have hn' (i : ℕ) : window s i H ≠ w := by
        intro he
        exact hh (he ▸ hpos i)
      simp [orbit,hn'] at hw
    obtain ⟨d,hd,hc,hcard⟩ := peel m (orbit s N H) hm hn hp hsub
    obtain ⟨A,hA,eA⟩ := realizes_orbit s N H hper d hd
    obtain ⟨B,hB,eB⟩ := decompose _ hc
    refine ⟨A++B, ?_, ?_⟩
    · intro p hp'
      rcases List.mem_append.mp hp' with ha|hb
      · exact hA p ha
      · exact hB p hb
    intro i g
    have e : payout (A++B) (fun s => g (window s i H)) =
        payout A (fun s => g (window s i H)) + payout B (fun s => g (window s i H)) := by
      simp [payout]
    rw [e, eA, eB, eval_sub]
    simp only [value, mul_sum, mul_assoc]
    ring
  · have h0 (w : Windows H) : m w = 0 :=
      le_antisymm (not_lt.mp (fun hw => h ⟨w,hw⟩)) (hm.1 w)
    exact ⟨[],by simp,by simp [payout,value,h0]⟩
termination_by (support m).card

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Rational half-space projection by eliminating one variable at a time. -/
open Finset
open scoped Classical
namespace InfoTheory.PaperProofs.SymbolPairFCC

variable {I : Type} [Fintype I]

structure Form (I : Type) where
  intercept : ℚ
  slope : ℚ
  scale : ℚ
  weight : I → ℚ

def Form.apply (f : Form I) (α C : ℝ) (x : I → ℝ) :=
  (f.intercept:ℝ) + f.slope*α + f.scale*C + ∑ i, (f.weight i:ℝ)*x i

def Poly (P : ℝ → ℝ → (I → ℝ) → Prop) : Prop :=
  ∃ S : Finset (Form I), ∀ α C x, P α C x ↔ ∀ f ∈ S, 0 ≤ f.apply α C x

theorem one_form (f : Form I) : Poly (fun α C x => 0 ≤ f.apply α C x) := by
  exact ⟨{f}, by simp⟩

theorem conjunction {P Q : ℝ → ℝ → (I → ℝ) → Prop} (hP : Poly P) (hQ : Poly Q) :
    Poly (fun α C x => P α C x ∧ Q α C x) := by
  obtain ⟨s,hs⟩ := hP
  obtain ⟨t,ht⟩ := hQ
  refine ⟨s∪t, ?_⟩
  intro α C x
  simp only [hs,ht]
  simp only [mem_union]
  grind

theorem fin_all {J : Type} {P : J → ℝ → ℝ → (I → ℝ) → Prop}
    (s : Finset J) (hP : ∀ j ∈ s, Poly (P j)) :
    Poly (fun α C x => ∀ j ∈ s, P j α C x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert j t _ ih =>
    simp only [forall_mem_insert] at *
    exact conjunction hP.1 (ih hP.2)

theorem eliminates {J : Type} (s : Finset J) (a b : J → ℝ) :
    (∃ z : ℝ, ∀ j ∈ s, 0 ≤ b j + a j*z) ↔
      (∀ j ∈ s, a j=0 → 0 ≤ b j) ∧
      (∀ j ∈ s, ∀ k ∈ s, 0 < a j → a k < 0 → 0 ≤ a j*b k-a k*b j) := by
  constructor
  · rintro ⟨z,hz⟩
    constructor
    · intro j hj h0
      simpa [h0] using hz j hj
    intro j hj k hk hp hn
    linarith only [mul_nonneg hp.le (hz k hk), mul_nonpos_of_nonpos_of_nonneg hn.le (hz j hj)]
  rintro ⟨h0,hm⟩
  let lo := s.filter (fun j => 0 < a j)
  let hi := s.filter (fun j => a j < 0)
  let u (j : J) := -b j/a j
  have hsep (j : J) (hj : j ∈ lo) (k : J) (hk : k ∈ hi) : u j ≤ u k := by
    obtain ⟨hjs,hjp⟩ := mem_filter.mp hj
    obtain ⟨hks,hkn⟩ := mem_filter.mp hk
    unfold u
    rw [div_le_iff₀ hjp, div_mul_eq_mul_div, le_div_iff_of_neg hkn]
    linarith [hm j hjs k hks hjp hkn]
  have ex : ∃ z, (∀ j ∈ lo, u j ≤ z) ∧ (∀ j ∈ hi, z ≤ u j) := by
    by_cases hl : lo.Nonempty
    · obtain ⟨j,hj,hmax⟩ := exists_max_image lo u hl
      exact ⟨u j,hmax,hsep j hj⟩
    by_cases hh : hi.Nonempty
    · obtain ⟨j,_,hmin⟩ := exists_min_image hi u hh
      exact ⟨u j,fun k hk => (hl ⟨k,hk⟩).elim,hmin⟩
    exact ⟨0,fun k hk => (hl ⟨k,hk⟩).elim,fun k hk => (hh ⟨k,hk⟩).elim⟩
  obtain ⟨z,hlo,hhi⟩ := ex
  refine ⟨z,?_⟩
  intro j hj
  rcases lt_trichotomy (a j) 0 with h|h|h
  · have := (le_div_iff_of_neg h).mp (hhi j (mem_filter.mpr ⟨hj,h⟩))
    linarith
  · simpa [h] using h0 j hj h
  · have := (div_le_iff₀ h).mp (hlo j (mem_filter.mpr ⟨hj,h⟩))
    linarith

def Form.drop (f : Form I) (i : I) : Form I :=
  {f with weight := fun j => if j=i then 0 else f.weight j}

def Form.cross (f g : Form I) (i : I) : Form I :=
  let a := f.weight i
  let b := g.weight i
  ⟨a*g.intercept-b*f.intercept, a*g.slope-b*f.slope, a*g.scale-b*f.scale,
    fun j => a*(g.drop i).weight j - b*(f.drop i).weight j⟩

theorem Form.drop_eval (f : Form I) (i : I) (α C : ℝ) (x : I → ℝ) (z : ℝ) :
    f.apply α C (Function.update x i z) =
      (f.drop i).apply α C x + f.weight i*z := by
  have he (j : I) : (f.weight j:ℝ) * Function.update x i z j =
      ((f.drop i).weight j:ℝ)*x j + (if j=i then (f.weight i:ℝ)*z else 0) := by
    by_cases h : j=i <;> simp [h, Form.drop]
  simp only [Form.apply, he, Finset.sum_add_distrib]
  simp [add_assoc, Form.drop]

theorem Form.cross_eval (f g : Form I) (i : I) (α C : ℝ) (x : I → ℝ) :
    (f.cross g i).apply α C x =
      (f.weight i:ℝ)*(g.drop i).apply α C x - g.weight i*(f.drop i).apply α C x := by
  simp only [Form.cross, Form.apply, Form.drop, Rat.cast_sub, Rat.cast_mul,
    sub_mul, mul_assoc, sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem project_one {P : ℝ → ℝ → (I → ℝ) → Prop} (hP : Poly P) (i : I) :
    Poly (fun α C x => ∃ z : ℝ, P α C (Function.update x i z)) := by
  obtain ⟨s,hs⟩ := hP
  let a := fun f : Form I => (f.weight i : ℝ)
  let zeroes := s.filter (fun f => a f = 0)
  let pos := s.filter (fun f => 0 < a f)
  let neg := s.filter (fun f => a f < 0)
  have h0 : Poly (fun α C x => ∀ f ∈ zeroes, 0 ≤ (f.drop i).apply α C x) :=
    fin_all zeroes (fun f _ => one_form (f.drop i))
  have hp : Poly (fun α C x => ∀ f ∈ pos, ∀ g ∈ neg, 0 ≤ (f.cross g i).apply α C x) :=
    fin_all pos (fun f _ => fin_all neg (fun g _ => one_form (f.cross g i)))
  obtain ⟨t,ht⟩ := conjunction h0 hp
  refine ⟨t, ?_⟩
  intro α C x
  rw [← ht]
  simp only [hs, Form.drop_eval, zeroes, pos, neg, mem_filter, Form.cross_eval]
  rw [eliminates s a (fun f => (f.drop i).apply α C x)]
  unfold a
  grind

theorem project_set {P : ℝ → ℝ → (I → ℝ) → Prop} (hP : Poly P) (s : Finset I) :
    Poly (fun α C x => ∃ y, (∀ i ∉ s, y i = x i) ∧ P α C y) := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨S,hS⟩ := hP
             refine ⟨S,?_⟩
             intro α C x
             rw [← hS]
             simp only [notMem_empty, not_false_eq_true, forall_true_left]
             exact ⟨fun ⟨y,hy,h⟩ => funext hy ▸ h, fun h => ⟨x,fun _ => rfl,h⟩⟩
  | @insert i s hi ih =>
    obtain ⟨S,hS⟩ := project_one ih i
    refine ⟨S, ?_⟩
    intro α C x
    rw [← hS]
    constructor
    · rintro ⟨y,hy,h⟩
      refine ⟨y i,y,?_,h⟩
      intro j hj
      by_cases hji : j=i
      · simp [hji]
      rw [Function.update_of_ne hji, hy j (by simp [hji,hj])]
    · rintro ⟨z,y,hy,h⟩
      refine ⟨y,?_,h⟩
      intro j hj
      simp only [mem_insert, not_or] at hj
      rw [hy j hj.2, Function.update_of_ne hj.1]

theorem project_all {P : ℝ → ℝ → (I → ℝ) → Prop} (hP : Poly P) :
    ∃ S : Finset (Form I), ∀ α C, (∃ y, P α C y) ↔
      ∀ f ∈ S, 0 ≤ (f.intercept:ℝ) + f.slope*α + f.scale*C := by
  obtain ⟨s,hs⟩ := project_set hP univ
  exact ⟨s,fun α C => by simpa [Form.apply] using hs α C (fun _ => 0)⟩

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! The optimal value is attained and is a finite maximum of rational
affine functions for fixed horizon. -/
open Finset
open scoped Classical
namespace InfoTheory.PaperProofs.SymbolPairFCC

variable {H : ℕ} {α β C : ℝ}

theorem of_poly {I : Type} [Fintype I] {P Q : ℝ → ℝ → (I → ℝ) → Prop}
    (hP : Poly P) (he : ∀ α C x, P α C x ↔ Q α C x) : Poly Q := by
  obtain ⟨S,hS⟩ := hP
  exact ⟨S,fun α C x => (he α C x).symm.trans (hS α C x)⟩

theorem poly_all {J I : Type} [Fintype J] [Fintype I]
    {P : J → ℝ → ℝ → (I → ℝ) → Prop}
    (h : ∀ j, Poly (P j)) : Poly (fun α C x => ∀ j, P j α C x) := by
  simpa using fin_all (P := P) univ (fun j _ => h j)

theorem poly_eq {J : Type} [Fintype J] (f g : J → ℚ) :
    Poly (fun _ _ (m : J → ℝ) => (∑ j, (f j:ℝ)*m j) = ∑ j, (g j:ℝ)*m j) := by
  refine of_poly (conjunction (one_form ⟨0,0,0,fun j => f j - g j⟩)
    (one_form ⟨0,0,0,fun j => g j - f j⟩)) ?_
  intro α C m
  simp [Form.apply, sub_mul, sum_sub_distrib]
  grind

theorem poly_flow (H : ℕ) : Poly (fun α C (m : Flow H) =>
    FeasibleLP α m ∧ value m (fun _ => 1) ≤ C) := by
  have hn : Poly (fun _ _ (m : Flow H) => ∀ w, 0 ≤ m w) := by
    apply poly_all
    intro w
    refine of_poly (one_form ⟨0,0,0,fun v => if w=v then 1 else 0⟩) ?_
    intro α C m
    simp [Form.apply, apply_ite]
  have hb : Poly (fun _ _ (m : Flow H) => Balanced m) := by
    refine of_poly (poly_all (J := Fin H → Letter) (fun v =>
      poly_eq (fun w : Windows H => if src w=v then 1 else 0)
        (fun w => if dst w=v then 1 else 0))) ?_
    intro α C m
    simp [flow_iff, apply_ite]
  have he : Poly (fun α _ (m : Flow H) => ∀ i : Fin H, ∀ a b,
      2-α*lag (i.val+1) a b ≤ value m (fun w => point w (i.val+1) a b)) := by
    apply poly_all
    intro i
    apply poly_all
    intro a
    apply poly_all
    intro b
    let f : Form (Windows H) :=
      ⟨-2, (i.val:ℚ)+1+bit b-bit a, 0, fun w =>
        if w 0 a=w ⟨min (i.val+1) H,by omega⟩ b then 0 else 1⟩
    refine of_poly (one_form f) ?_
    intro α C m
    have hw (w : Windows H) : (f.weight w:ℝ)*m w = m w*point w (i.val+1) a b := by
      simp [f, point, disagreement, apply_ite]; split <;> grind
    simp only [Form.apply,hw,value,lag]
    simp [f]
    constructor <;> intro h <;> linarith
  have hc : Poly (fun _ C (m : Flow H) => value m (fun _ => 1) ≤ C) := by
    refine of_poly (one_form ⟨0,0,1,fun _ => -1⟩) ?_
    intro α C m
    simp [Form.apply, value]
  refine of_poly (conjunction (conjunction (conjunction hn hb) he) hc) ?_
  intro α C m
  dsimp only [FeasibleLP, Circulation]
  apply and_congr_left'
  apply and_congr_right'
  constructor
  · intro h n h1 h2 a b
    have h0 := h ⟨n-1,by omega⟩ a b
    simpa only [Nat.sub_add_cancel h1] using h0
  · exact fun h i => h _ (by omega) (by omega)

def pulse (H : ℕ) : Phase := fun i _ => (decide (i%(H+1) = 0),false)

theorem lag_nonneg {h : ℕ} (hh : 1 ≤ h) (a b : Bool) : 0 ≤ lag h a b := by
  unfold lag
  have h : (1:ℝ) ≤ h := by exact_mod_cast hh
  cases a <;> cases b <;> norm_num [bit] <;> linarith

theorem emergency (H : ℕ) :
    ∃ m : Flow H, Circulation m ∧ value m (fun _ => 1) = H+1 ∧
      ∀ h, 1 ≤ h → h ≤ H → ∀ a b : Bool, 1 ≤ value m (fun w => point w h a b) := by
  have hp (i : ℕ) : pulse H (i+(H+1)) = pulse H i := by
    funext a
    simp [pulse]
  refine ⟨_, orbit_balanced _ _ H hp, ?_, ?_⟩
  · rw [eval_orbit]
    simp
  intro h hh ht a b
  rw [eval_orbit]
  have he : point (window (pulse H) 0 H) h a b = 1 := by
    simp [point, disagreement, window, pulse, Nat.min_eq_left ht, Nat.mod_eq_of_lt
      (by omega : h < H+1), Nat.ne_of_gt hh]
  rw [← he]
  exact single_le_sum (f := fun i => point (window (pulse H) i H) h a b)
    (fun _ _ => by unfold point disagreement; split <;> norm_num)
    (mem_range.mpr (by omega))

theorem feasible_circuit (H : ℕ) (hα : 0 ≤ α) :
    feasibleMass H α (2*(H+1)) := by
  obtain ⟨m,hm,hc,he⟩ := emergency H
  have hs (g : Windows H → ℝ) :
      value (fun w => 2*m w) g = 2*value m g := by
    simp only [value, mul_sum, mul_assoc]
  refine ⟨fun w => 2*m w, ⟨⟨fun w => mul_nonneg (by norm_num) (hm.1 w), ?_⟩, ?_⟩, ?_⟩
  · intro g
    rw [hs,hs,hm.2 g]
  · intro h hh ht a b
    rw [hs]
    linarith [he h hh ht a b, mul_nonneg hα (lag_nonneg hh a b)]
  · rw [hs,hc]

theorem mass_nonneg (m : Flow H) (hm : Circulation m) :
    0 ≤ value m (fun _ => 1) := by
  exact sum_nonneg fun w _ => mul_nonneg (hm.1 w) zero_le_one

theorem mass_up (h : feasibleMass H α C) (h' : C ≤ β) : feasibleMass H α β := by
  obtain ⟨m,hm,he⟩ := h
  exact ⟨m,hm,he.trans h'⟩

theorem finite_envelope (H : ℕ) :
    ∃ L : Finset (ℚ × ℚ), L.Nonempty ∧ ∀ α ≥ (0:ℝ), ∀ C,
      feasibleMass H α C ↔ ∀ l ∈ L, (l.1:ℝ)+l.2*α ≤ C := by
  obtain ⟨S,hS⟩ := project_all (poly_flow H)
  let line := fun f : Form (Windows H) => (-f.intercept / f.scale, -f.slope / f.scale)
  let B := S.filter (fun f => 0 < f.scale)
  have heq (f : Form (Windows H)) (hf : 0 < f.scale) (x z : ℝ) :
      ((line f).1:ℝ) + (line f).2*x ≤ z ↔
      0 ≤ (f.intercept:ℝ)+f.slope*x+f.scale*z := by
    have hp : (0:ℝ) < f.scale := by exact_mod_cast hf
    simp only [line,Rat.cast_div,Rat.cast_neg,div_mul_eq_mul_div,← add_div,div_le_iff₀ hp]
    constructor <;> intro h <;> linarith
  refine ⟨insert (0,0) (B.image line), insert_nonempty _ _, ?_⟩
  intro α hα C
  constructor
  · intro hp l hl
    rcases mem_insert.mp hl with rfl|hl
    · obtain ⟨m,hm,hc⟩ := hp
      simpa using (mass_nonneg m hm.1).trans hc
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hl
    obtain ⟨hf,hpos⟩ := mem_filter.mp hf
    exact (heq f hpos α C).mpr ((hS α C).mp hp f hf)
  intro h
  apply (hS α C).mpr
  intro f hf
  by_cases hp : 0 < f.scale
  · exact (heq f hp α C).mp (h _ (mem_insert_of_mem
      (mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,hp⟩,rfl⟩)))
  have hs : (f.scale:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
  let D : ℝ := max (2*(H+1):ℝ) C
  have hd : feasibleMass H α D := mass_up (feasible_circuit H hα) (le_max_left _ _)
  have hu := (hS α D).mp hd f hf
  have hc : C ≤ D := le_max_right _ _
  linarith [mul_le_mul_of_nonpos_left hc hs]

theorem optimum_attained (H : ℕ) (hα : 0 ≤ α) :
    ∃ m : Flow H, FeasibleLP α m ∧ value m (fun _ => 1) = optimum H α := by
  obtain ⟨S,hs,he⟩ := finite_envelope H
  let v (l : ℚ × ℚ) := (l.1:ℝ) + l.2*α
  obtain ⟨l,hl,hmax⟩ := exists_max_image S v hs
  have hm := (he α hα (v l)).mpr hmax
  have hmin : IsLeast {C | feasibleMass H α C} (v l) :=
    ⟨hm,fun C h => (he α hα C).mp h l hl⟩
  obtain ⟨m,hp,hc⟩ := hm
  refine ⟨m,hp,?_⟩
  rw [optimum, hmin.csInf_eq]
  exact le_antisymm hc (hmin.2 (show feasibleMass H α _ from ⟨m,hp,le_rfl⟩))

theorem optimal (h : feasibleMass H α C) : optimum H α ≤ C := by
  apply csInf_le _ h
  refine ⟨0,?_⟩
  rintro _ ⟨m,hm,hc⟩
  exact (mass_nonneg _ hm.1).trans hc

theorem optimum_nonneg (H : ℕ) (hα : 0 ≤ α) : 0 ≤ optimum H α := by
  obtain ⟨m,hp,he⟩ := optimum_attained H hα
  exact (mass_nonneg _ hp.1).trans he.le

theorem optimum_antitone (H : ℕ) (hα : 0 ≤ α) (h : α ≤ β) :
    optimum H β ≤ optimum H α := by
  obtain ⟨m,hp,he⟩ := optimum_attained H hα
  refine optimal ⟨m,⟨hp.1,?_⟩,he.le⟩
  intro k hk hk' a b
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right h (lag_nonneg hk a b)) _)
    (hp.2 k hk hk' a b)

theorem optimum_convex (H : ℕ) (hα : 0 ≤ α) (hβ : 0 ≤ β) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    optimum H (r*α+(1-r)*β) ≤ r*optimum H α + (1-r)*optimum H β := by
  obtain ⟨S,_,he⟩ := finite_envelope H
  apply optimal
  have h1 : 0 ≤ 1-r := by linarith
  apply (he _ (add_nonneg (mul_nonneg hr hα) (mul_nonneg h1 hβ)) _).mpr
  intro l hl
  have hh (x : ℝ) (hx : 0 ≤ x) : (l.1:ℝ)+l.2*x ≤ optimum H x := by
    obtain ⟨m,hp,hc⟩ := optimum_attained H hx
    exact (he x hx _).mp ⟨m,hp,hc.le⟩ l hl
  linarith only [mul_le_mul_of_nonneg_left (hh α hα) hr,
    mul_le_mul_of_nonneg_left (hh β hβ) h1]

end InfoTheory.PaperProofs.SymbolPairFCC
end
