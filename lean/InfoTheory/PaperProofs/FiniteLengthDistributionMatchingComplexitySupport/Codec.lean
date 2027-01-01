module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Window

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
open Real Finset

open scoped Classical
namespace Parameters
variable (a : Parameters)

def table (l r w : ℕ) (L R : ℕ → FloatCount) : Table :=
  ⟨a.rows l r w, L, fun i => R (w-i)⟩

def N (m : ℕ) : ℕ → FloatCount :=
  if _ : m ≤ 1 then fun _ => ⟨1,0⟩
  else fun w => (a.table (m/2) (m-m/2) w (N (m/2)) (N (m-m/2))).parent a.p a.q
termination_by m
decreasing_by all_goals omega

def branch (l r w : ℕ) := a.table l r w (a.N l) (a.N r)

theorem N_step {m w l r : ℕ} (h : 1 < m) (hl : l = m/2) (hr : r = m-m/2) :
    a.N m w = (a.branch l r w).parent a.p a.q := by
  rw [N,dite_eq_right (by omega),hl,hr]
  rfl

theorem cost (x : ℝ) (hx : 1 < x) : 0 < 1-1/(x*a.D) := by
  have hd := a.Dge
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  nlinarith

theorem stepCost :
    1-1/(5*a.D) ≤ (1-1/(8*a.D))*(1-1/(32*a.D))*(1-1/(25*a.D)) := by
  have hd := a.Dge
  field_simp
  nlinarith

theorem rows_card {l r w : ℕ} (hr : 0 < r) (hn : l+r ≤ a.n) :
    (a.rows l r w).card ≤ a.n :=
  (card_filter_le _ _).trans ((card_filter_le _ _).trans (by rw [card_range];omega))

theorem row {l r w i : ℕ} (hi : i ∈ a.rows l r w) :
    i ≤ l ∧ w-i ≤ r ∧ i ≤ w ∧ a.Active l i ∧ a.Active r (w-i) := by
  simp only [rows,A,mem_filter,mem_range] at hi
  exact ⟨by omega,hi.1.2.2,hi.1.2.1,hi.2⟩

def valid (m w : ℕ) := (a.N m w).Good a.p ∧
    (1-1/(5*a.D))^(m-1)*(m.choose w:ℝ) ≤ (a.N m w).value

theorem combine_sum {l r w : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hn : l+r ≤ a.n) (hw : w ≤ l+r)
    (hs : (1-1/(25*a.D))*((l+r).choose w:ℝ) ≤ ∑ i ∈ a.rows l r w, amount l r i (w-i))
    (ih : ∀ i ∈ a.rows l r w, a.valid l i ∧ a.valid r (w-i)) :
    ((a.branch l r w).parent a.p a.q).Good a.p ∧
    (1-1/(5*a.D))^(l+r-1)*((l+r).choose w:ℝ) ≤ ((a.branch l r w).parent a.p a.q).value := by
  have hu : (a.rows l r w).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hs
    exact (mul_pos (a.cost _ (by norm_num))
      (by exact_mod_cast (Nat.choose_pos hw) : (0:ℝ) < (l+r).choose w)).not_ge hs
  have hg : (a.branch l r w).Good a.p :=
    fun i hi => ⟨(ih i hi).1.1,(ih i hi).2.1⟩
  obtain ⟨h₀,h₁⟩ := Table.merged a (a.rows_card hr hn) hu hg
  refine ⟨h₀,?_⟩
  let z := 1-1/(5*a.D)
  have hz : 0 < z := a.cost _ (by norm_num)
  let y := (1-1/(8*a.D))*(1-1/(32*a.D))
  have hy : 0 < y := mul_pos (a.cost _ (by norm_num)) (a.cost _ (by norm_num))
  have h₂ : z^(l-1+(r-1))*(∑ i ∈ a.rows l r w, amount l r i (w-i)) ≤
      ((a.branch l r w).raw:ℝ) := by
    rw [mul_sum,Table.raw,Nat.cast_sum]
    apply sum_le_sum
    intro i hi
    rw [pow_add,amount,mul_mul_mul_comm,Table.prod,Nat.cast_mul]
    exact mul_le_mul (ih i hi).1.2 (ih i hi).2.2 (by positivity) (by positivity)
  apply le_trans _ h₁
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ hy.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (pow_nonneg hz.le _)) hy.le)
  change z^(l+r-1)*_ ≤ _
  rw [show l+r-1=l-1+(r-1)+1 by omega,pow_succ]
  have hc : z ≤ y*(1-1/(25*a.D)) := a.stepCost
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity))
  exact le_of_eq (by ring)

theorem combine {l r w : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hn : l+r ≤ a.n) (hw : w ≤ l+r) (hb : l ≤ r+1) (hb' : r ≤ l+1)
    (hp : a.Active (l+r) w)
    (ih : ∀ i ∈ a.rows l r w, a.valid l i ∧ a.valid r (w-i)) :
    ((a.branch l r w).parent a.p a.q).Good a.p ∧
    (1-1/(5*a.D))^(l+r-1)*((l+r).choose w:ℝ) ≤ ((a.branch l r w).parent a.p a.q).value := by
  exact a.combine_sum hl hr hn hw (a.window_sum hl hr hn hb hb' hp) ih

theorem inductive_retention {m w : ℕ} (hm : 0 < m) (hn : m ≤ a.n)
    (hw : w ≤ m) (hp : a.Active m w) : a.valid m w := by
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    by_cases h : m ≤ 1
    · have h₀ : 1 < 2^a.p := one_lt_pow₀ (by decide) (by have := a.hp;omega)
      have h₁ : m = 1 := by omega
      have h₂ : w = 0 ∨ w = 1 := by omega
      rcases h₂ with rfl|rfl <;> simp [valid,h₁,N,FloatCount.Good,FloatCount.value,h₀]
    let l := m/2
    let r := m-m/2
    have hl : 0 < l := by unfold l;omega
    have hr : 0 < r := by unfold r;omega
    have he : l+r = m := by unfold l r;omega
    have h₁ := a.combine hl hr (he ▸ hn : l+r ≤ a.n) (by omega : w ≤ l+r)
      (by unfold l r;omega) (by unfold l r;omega) (by rw [he];exact hp)
      (fun i hi => by
        obtain ⟨hil,hir,_,hil',hir'⟩ := a.row hi
        exact ⟨ih l (by omega) hl (by omega) hil hil',ih r (by omega) hr (by omega) hir hir'⟩)
    unfold valid
    rw [a.N_step (by omega : 1 < m) (rfl : l=m/2) (rfl : r=m-m/2)]
    rwa [he] at h₁

theorem constant_loss : (2:ℝ)^(-0.37:ℝ) ≤ 4/5 := by
  apply le_of_pow_le_pow_left₀ (n:=3) (by norm_num) (by norm_num)
  rw [← rpow_mul_natCast (by norm_num)]
  apply le_trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (-0.37:ℝ)*(3:ℕ) ≤ -1))
  norm_num

theorem budget {m : ℕ} (hn : m ≤ a.n) :
    max ((2:ℝ)^(-0.37:ℝ)) (1-1/(5*(a.n:ℝ)^a.alpha)) ≤ (1-1/(5*a.D))^(m-1) := by
  have hd := a.Dge
  have hn' := a.npos
  have ha : 1 ≤ (a.n:ℝ)^a.alpha := one_le_rpow
    (by have := a.hn;exact_mod_cast (by omega : 1 ≤ a.n)) a.ha
  have hz := a.cost 5 (by norm_num)
  rw [sub_eq_add_neg 1 (1/(5*a.D))]
  apply le_trans _ (one_add_mul_le_pow (by linarith) (m-1))
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonpos_right
    (by exact_mod_cast (by omega : m-1 ≤ a.n) : ((m-1:ℕ):ℝ) ≤ a.n)
    (by exact neg_nonpos.mpr (by positivity))) _)
  rw [mul_neg,mul_one_div,D,rpow_add_one hn'.ne']
  have he : (a.n:ℝ)/(5*((a.n:ℝ)^a.alpha*a.n)) = 1/(5*(a.n:ℝ)^a.alpha) := by
    field_simp
  rw [he,← sub_eq_add_neg,max_le_iff]
  refine ⟨constant_loss.trans ?_,le_rfl⟩
  have h : 1/(5*(a.n:ℝ)^a.alpha) ≤ 1/5 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith
  linarith

theorem retention {m w : ℕ} (hm : 0 < m) (hn : m ≤ a.n)
    (hw : w ≤ m) (hp : a.Active m w) :
    max ((2:ℝ)^(-0.37:ℝ)) (1-1/(5*(a.n:ℝ)^a.alpha))*(m.choose w:ℝ) ≤ (a.N m w).value := by
  exact (mul_le_mul_of_nonneg_right (a.budget hn) (by positivity)).trans
    (a.inductive_retention hm hn hw hp).2

/-- One arbitrary-length merge, with balanced recursion inside its children.
The retained amount is measured against the full type class at this root. -/
theorem unequal_retention {l r w : ℕ} (hl : 0 < l) (hr : 0 < r) (hn : l+r ≤ a.n)
    (hw : w ≤ l+r) (hn' : 25 ≤ a.n) (hg : 1 ≤ log a.n)
    {B : ℝ} (hb : 5 ≤ B) (hb' : 9*(a.alpha+2) ≤ B^2)
    (hL : a.Margin l (l+r) w B) (hR : a.Margin r (l+r) w B) :
    ((a.branch l r w).parent a.p a.q).Good a.p ∧
    max ((2:ℝ)^(-0.37:ℝ)) (1-1/(5*(a.n:ℝ)^a.alpha))*((l+r).choose w:ℝ) ≤
      ((a.branch l r w).parent a.p a.q).value := by
  have hs := a.unequal_sum hl hr hn hn' hg hb hb' hL hR
  have h := a.combine_sum hl hr hn hw hs (fun i hi => by
    obtain ⟨hil,hir,_,hil',hir'⟩ := a.row hi
    exact ⟨a.inductive_retention hl (by omega) hil hil',a.inductive_retention hr (by omega) hir hir'⟩)
  exact ⟨h.1,(mul_le_mul_of_nonneg_right (a.budget hn) (by positivity)).trans h.2⟩


end Parameters
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
open Real Finset

def decode (split : Bool) (x y : FloatCount) (z : ℕ) : ℕ × ℕ :=
  if split then
    let H := z / 2^(x.exp+y.exp)
    let L := z % 2^(x.exp+y.exp)
    (H/y.mant*2^x.exp + L/2^y.exp,H%y.mant*2^y.exp + L%2^y.exp)
  else (z/y.value,z%y.value)

def join (split : Bool) (x y : FloatCount) (u v : ℕ) :=
  if split then
    (u/2^x.exp*y.mant + v/2^y.exp)*2^(x.exp+y.exp)+
      (u%2^x.exp*2^y.exp+v%2^y.exp)
  else u*y.value + v

theorem div_spec {L R z : ℕ} (hz : z < L*R) :
    z/R < L ∧ z%R < R ∧ z/R*R+z%R = z := by
  have hr : 0 < R := Nat.pos_of_mul_pos_left (Nat.zero_le z |>.trans_lt hz)
  exact ⟨(Nat.div_lt_iff_lt_mul hr).mpr hz,Nat.mod_lt z hr,
    by rw [mul_comm, Nat.div_add_mod]⟩

theorem digit {u v L R : ℕ} (hu : u < L) (hv : v < R) :
    u*R+v < L*R ∧ (u*R+v)/R=u ∧ (u*R+v)%R=v := by
  have hr : 0 < R := (Nat.zero_le v).trans_lt hv
  refine ⟨?_,?_,?_⟩
  · apply lt_of_lt_of_le _ (Nat.mul_le_mul_right R hu)
    rw [Nat.succ_mul];omega
  · rw [add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hv,zero_add]
  · rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hv]

theorem split_spec {x y : FloatCount} {z : ℕ} (split : Bool) (hz : z < x.value*y.value) :
    (decode split x y z).1 < x.value ∧ (decode split x y z).2 < y.value ∧
    join split x y (decode split x y z).1 (decode split x y z).2 = z := by
  cases split
  · exact div_spec hz
  rw [FloatCount.value,FloatCount.value,mul_mul_mul_comm,←pow_add] at hz
  obtain ⟨hH,hL,he⟩ := div_spec hz
  obtain ⟨ha,hb,hh⟩ := div_spec hH
  have hL' : z%2^(x.exp+y.exp)<2^x.exp*2^y.exp := by rwa [←pow_add]
  obtain ⟨hi,hj,hl⟩ := div_spec hL'
  obtain ⟨hu,hu',hu''⟩ := digit ha hi
  obtain ⟨hv,hv',hv''⟩ := digit hb hj
  refine ⟨hu,hv,?_⟩
  simp only [decode,join,↓reduceIte,hu',hv',hu'',hv'',hh,hl,he]

namespace Table

variable (T : Table)
def base (q i : ℕ) := ∑ j ∈ (T.kept q).filter (· < i), T.prod j

theorem parent_le (p q : ℕ) :
    (T.parent p q).value ≤ ∑ i ∈ T.kept q, T.prod i := by
  rw [← T.scaled_eq, parent,roundDown,FloatCount.value]
  dsimp
  rw [add_comm,pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem base_succ (q i : ℕ) :
    T.base q (i+1) = T.base q i + if i ∈ T.kept q then T.prod i else 0 := by
  unfold base
  by_cases h : i ∈ T.kept q
  · have he : (T.kept q).filter (· < i+1) = insert i ((T.kept q).filter (· < i)) := by
      ext j
      simp only [mem_filter,mem_insert]
      grind
    rw [he,sum_insert (by simp),ite_eq_left h,add_comm]
  have he : (T.kept q).filter (· < i+1) = (T.kept q).filter (· < i) := by
    ext j
    simp only [mem_filter]
    grind
  rw [he,ite_eq_right h,add_zero]

theorem locate {p q z : ℕ} (hz : z < (T.parent p q).value) :
    ∃ i ∈ T.kept q, T.base q i ≤ z ∧ z < T.base q i + T.prod i := by
  have hh : ∃ i, z < T.base q (i+1) := by
    refine ⟨(T.kept q).sup id,?_⟩
    have he : (T.kept q).filter (· < (T.kept q).sup id + 1) = T.kept q :=
      filter_true_of_mem (fun i hi => Nat.lt_succ_of_le (le_sup (f := id) hi))
    rw [base,he]
    exact hz.trans_le (T.parent_le p q)
  let i := Nat.find hh
  have hu : z < T.base q (i+1) := Nat.find_spec hh
  have hl : T.base q i ≤ z := by
    by_cases h : i=0
    · simp [h,base]
    have h' : ¬ z < T.base q (i-1+1) := Nat.find_min hh (show i-1 < i from by omega)
    rwa [Nat.sub_add_cancel (by omega),not_lt] at h'
  rw [T.base_succ] at hu
  split at hu
  · exact ⟨i,by assumption,hl,hu⟩
  omega

def eligible (q z : ℕ) :=
  (T.kept q).filter fun i => T.base q i ≤ z ∧ z < T.base q i + T.prod i

def chosen (q z : ℕ) := (T.eligible q z).sup id

theorem chosen_mem {p q z : ℕ} (hz : z < (T.parent p q).value) :
    T.chosen q z ∈ T.kept q ∧ T.base q (T.chosen q z) ≤ z ∧
    z < T.base q (T.chosen q z) + T.prod (T.chosen q z) := by
  obtain ⟨i,hi,h⟩ := T.locate hz
  have hu : (T.eligible q z).Nonempty := ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup (T.eligible q z) hu id
  unfold chosen
  rw [hj']
  exact mem_filter.mp hj

theorem base_eq (q i : ℕ) :
    T.base q i = (∑ j ∈ (T.kept q).filter (· < i), T.term q j) * 2^T.cut q := by
  rw [base,sum_mul]
  exact sum_congr rfl (fun _ hi => T.prod_kept (mem_filter.mp hi).1)

end Table
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
open Real Finset
namespace Parameters
variable (a : Parameters) (split : Bool)

def unrank (m w z : ℕ) : List Bool :=
  if _ : m ≤ 1 then [decide (w = 1)]
  else
    let l := m/2
    let r := m-m/2
    let t := a.branch l r w
    let i := t.chosen a.q z
    let d := decode split (t.left i) (t.right i) (z - t.base a.q i)
    unrank l i d.1 ++ unrank r (w-i) d.2
termination_by m
decreasing_by all_goals omega

def rank (m w : ℕ) (x : List Bool) : ℕ :=
  if _ : m ≤ 1 then 0
  else
    let l := m/2
    let r := m-m/2
    let t := a.branch l r w
    let i := (x.take l).count true
    t.base a.q i + join split (t.left i) (t.right i)
      (rank l i (x.take l)) (rank r (w-i) (x.drop l))
termination_by m
decreasing_by all_goals omega

def shifts (m w : ℕ) (x : List Bool) : List ℕ :=
  if _ : m ≤ 1 then [0]
  else
    let l := m/2
    let r := m-m/2
    let t := a.branch l r w
    let i := (x.take l).count true
    shifts r (w-i) (x.drop l) ++
      (shifts l i (x.take l)).map (· + (t.right i).exp) ++ [t.cut a.q]
termination_by m
decreasing_by all_goals omega

def Correct (m w z : ℕ) (x : List Bool) :=
  x.length = m ∧ x.count true = w ∧ a.rank split m w x = z ∧
    Trace a.p a.q a.n (a.N m w) (a.shifts m w x)


def rootRank (l r w : ℕ) (x : List Bool) : ℕ :=
  let t := a.branch l r w
  let i := (x.take l).count true
  t.base a.q i + join split (t.left i) (t.right i)
    (a.rank split l i (x.take l)) (a.rank split r (w-i) (x.drop l))

def rootShifts (l r w : ℕ) (x : List Bool) : List ℕ :=
  let t := a.branch l r w
  let i := (x.take l).count true
  a.shifts r (w-i) (x.drop l) ++
    (a.shifts l i (x.take l)).map (· + (t.right i).exp) ++ [t.cut a.q]

def rootUnrank (l r w z : ℕ) : List Bool :=
  let t := a.branch l r w
  let i := t.chosen a.q z
  let d := decode split (t.left i) (t.right i) (z - t.base a.q i)
  a.unrank split l i d.1 ++ a.unrank split r (w-i) d.2

def RootCorrect (l r w z : ℕ) (x : List Bool) :=
  x.length = l+r ∧ x.count true = w ∧ a.rootRank split l r w x = z ∧
    Trace a.p a.q a.n ((a.branch l r w).parent a.p a.q) (a.rootShifts l r w x)

theorem join_word {w z i l r : ℕ} (hl : 0 < l) (hr : 0 < r) (hn : l+r ≤ a.n)
    (hi : i ∈ (a.branch l r w).kept a.q)
    (he : (a.branch l r w).base a.q i ≤ z)
    (hz : z < (a.branch l r w).base a.q i + (a.branch l r w).prod i)
    {x y : List Bool}
    (hx : a.Correct split l i
      (decode split (a.N l i) (a.N r (w-i)) (z-(a.branch l r w).base a.q i)).1 x)
    (hy : a.Correct split r (w-i)
      (decode split (a.N l i) (a.N r (w-i)) (z-(a.branch l r w).base a.q i)).2 y) :
    a.RootCorrect split l r w z (x ++ y) := by
  obtain ⟨hxl,hxc,hxr,hxt⟩ := hx
  obtain ⟨hyl,hyc,hyr,hyt⟩ := hy
  have hs : (a.branch l r w).Fits a.p a.n := by
    refine ⟨(a.rows_card (by omega : 0<r) (by omega : l+r ≤ a.n)).trans (by omega),?_⟩
    intro j hj
    obtain ⟨hj₁,hj₂,_,hj₃,hj₄⟩ := a.row hj
    exact ⟨(a.inductive_retention (by omega) (by omega) hj₁ hj₃).1.2.1,
      (a.inductive_retention (by omega) (by omega) hj₂ hj₄).1.2.1⟩
  have ht : (x++y).take l = x := by rw [←hxl];simp
  have hd : (x++y).drop l = y := by rw [←hxl];simp
  have hw := (a.row (mem_filter.mp hi).1).2.2.1
  refine ⟨by rw [List.length_append];omega,by rw [List.count_append];omega,?_,?_⟩
  · have hh : z-(a.branch l r w).base a.q i < (a.branch l r w).prod i := by omega
    have h₀ : z-(a.branch l r w).base a.q i < (a.N l i).value*(a.N r (w-i)).value := hh
    simp only [rootRank,ht,hd,hxc,hxr,hyr]
    exact ((congrArg ((a.branch l r w).base a.q i + ·)
      (split_spec split h₀).2.2)).trans (Nat.add_sub_of_le he)
  simp only [rootShifts,ht,hd,hxc]
  exact Trace.join _ hs i hi hxt hyt

theorem combine_word {m w z i l r : ℕ} (hm : 1 < m) (hn : m ≤ a.n)
    (hl : l = m/2) (hr : r = m-m/2)
    (hi : i ∈ (a.branch l r w).kept a.q)
    (he : (a.branch l r w).base a.q i ≤ z)
    (hz : z < (a.branch l r w).base a.q i + (a.branch l r w).prod i)
    {x y : List Bool}
    (hx : a.Correct split l i
      (decode split (a.N l i) (a.N r (w-i)) (z-(a.branch l r w).base a.q i)).1 x)
    (hy : a.Correct split r (w-i)
      (decode split (a.N l i) (a.N r (w-i)) (z-(a.branch l r w).base a.q i)).2 y) :
    a.Correct split m w z (x ++ y) := by
  have h := a.join_word split (by omega) (by omega) (by omega) hi he hz hx hy
  unfold Correct
  rw [rank,dite_eq_right (by omega),shifts,dite_eq_right (by omega),a.N_step hm hl hr]
  dsimp only
  rw [←hr,←hl]
  exact ⟨by rw [h.1];omega,h.2⟩

theorem codec {m w z : ℕ} (hm : 0 < m) (hn : m ≤ a.n) (hw : w ≤ m)
    (hp : a.Active m w) (hz : z < (a.N m w).value) :
    a.Correct split m w z (a.unrank split m w z) := by
  induction m using Nat.strong_induction_on generalizing w z with
  | ind m ih =>
    by_cases h : m ≤ 1
    · have h₀ : 1 < 2^a.p := one_lt_pow₀ (by decide) (by have := a.hp;omega)
      rw [N,dite_eq_left h] at hz
      have h₁ : z = 0 := by simp [FloatCount.value] at hz;omega
      unfold Correct
      rw [unrank,dite_eq_left h,rank,dite_eq_left h,shifts,dite_eq_left h,N,dite_eq_left h]
      refine ⟨by simp;omega,?_,h₁.symm,Trace.frontier _ (by decide) h₀⟩
      have hw' : w = 0 ∨ w = 1 := by omega
      rcases hw' with rfl|rfl <;> simp
    let l := m/2
    let r := m-m/2
    let t := a.branch l r w
    let i := t.chosen a.q z
    rw [a.N_step (by omega : 1 < m) (rfl : l=m/2) (rfl : r=m-m/2)] at hz
    obtain ⟨hi,he,hu⟩ := t.chosen_mem hz
    have hh : z-t.base a.q i < t.prod i := by unfold i;omega
    have hd : z-t.base a.q i < (a.N l i).value*(a.N r (w-i)).value := hh
    obtain ⟨hl,hr,_⟩ := split_spec split hd
    obtain ⟨hil,hir,_,hil',hir'⟩ := a.row (mem_filter.mp hi).1
    have hL := ih l (by unfold l;omega) (by unfold l;omega) (by unfold l;omega) hil hil' hl
    have hR := ih r (by unfold r;omega) (by unfold r;omega) (by unfold r;omega) hir hir' hr
    rw [unrank,dite_eq_right h]
    exact a.combine_word split (by omega) hn rfl rfl hi he hu hL hR


/-- The two balanced child tables can be combined at an unequal root.
A zero suffix uses the original prefix codec directly. -/
theorem unequal_codec {l r w z : ℕ} (hl : 0 < l) (hr : 0 < r) (hn : l+r ≤ a.n)
    (hz : z < ((a.branch l r w).parent a.p a.q).value) :
    a.RootCorrect split l r w z (a.rootUnrank split l r w z) := by
  let t := a.branch l r w
  let i := t.chosen a.q z
  obtain ⟨hi,he,hu⟩ := t.chosen_mem hz
  have hh : z-t.base a.q i < t.prod i := by unfold i; omega
  have hd : z-t.base a.q i < (a.N l i).value*(a.N r (w-i)).value := hh
  obtain ⟨hd₁,hd₂,_⟩ := split_spec split hd
  obtain ⟨hil,hir,_,hil',hir'⟩ := a.row (mem_filter.mp hi).1
  have hL := a.codec split hl (by omega) hil hil' hd₁
  have hR := a.codec split hr (by omega) hir hir' hd₂
  exact a.join_word split hl hr hn hi he hu hL hR

def codebook (m w : ℕ) :=
  (range (a.N m w).value).image (a.unrank split m w)

theorem codebook_spec {m w : ℕ} (hm : 0 < m) (hn : m ≤ a.n) (hw : w ≤ m)
    (hp : a.Active m w) :
    (a.codebook split m w).card = (a.N m w).value ∧
    ∀ x ∈ a.codebook split m w, x.length = m ∧ x.count true = w ∧
      a.unrank split m w (a.rank split m w x) = x ∧
      (a.shifts m w x).Pairwise (fun i j => i ≤ j + window a.p a.q a.n) := by
  constructor
  · rw [codebook, card_image_of_injOn,card_range]
    intro i hi j hj he
    have hi' := (a.codec split hm hn hw hp (mem_range.mp hi)).2.2.1
    have hj' := (a.codec split hm hn hw hp (mem_range.mp hj)).2.2.1
    rw [he,hj'] at hi'
    exact hi'.symm
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hl,hc,hr,ht⟩ := a.codec split hm hn hw hp (mem_range.mp hi)
  exact ⟨hl,hc,by rw [hr],(ht.spec (by have := a.hp;omega)).2.2.2⟩

end Parameters
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
open Real Finset

namespace Parameters
open scoped Classical
variable (a : Parameters)

def weights (m : ℕ) := (range (m+1)).filter (fun i => a.Active m i)
def paths (d : ℕ) := ∏ j ∈ range d, (a.weights (a.n/2^(j+1))).card

theorem log_bounds : 1 ≤ log a.n ∧ log a.n ≤ a.p := by
  have hn := a.hn
  have hx : (4:ℝ) ≤ a.n := by exact_mod_cast hn
  have hy := a.npos
  constructor
  · rw [le_log_iff_exp_le hy]
    linarith [exp_one_lt_d9]
  have h₀ : (a.n:ℝ) ≤ a.D := by
    unfold D
    simpa using rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ a.n)
      (by linarith [a.ha] : (1:ℝ) ≤ a.alpha+1)
  have h₁ : (a.n:ℝ) ≤ 2^a.p := by linarith [show 16*a.D ≤ 2^a.p from a.hpm]
  have ht := log_le_log hy h₁
  rw [log_pow] at ht
  nlinarith [log_two_lt_d9, Nat.cast_nonneg (α := ℝ) a.p]

theorem width {m k : ℕ} (hk : k ≤ m+1) (hr : m ≤ 2*a.p ∨ (k:ℝ) ≤ a.rad m) :
    k ≤ (a.weights m).card := by
  by_cases h₀ : k=0
  · simp [h₀]
  let x : ℝ := m*a.center
  have hx : 0 ≤ x := mul_nonneg (by positivity) a.hcenter.1
  have hx' : x ≤ m := mul_le_of_le_one_right (by positivity) a.hcenter.2
  let l := min ⌊x⌋₊ (m+1-k)
  have hl : (l:ℝ) ≤ x := le_trans (by exact_mod_cast (min_le_left ⌊x⌋₊ (m+1-k)))
    (Nat.floor_le hx)
  have hu : x ≤ (l:ℝ)+k := by
    by_cases h : ⌊x⌋₊ ≤ m+1-k
    · rw [show l = ⌊x⌋₊ from min_eq_left h]
      have h₁ : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      linarith [Nat.lt_floor_add_one x]
    rw [show l = m+1-k from min_eq_right (by omega),← Nat.cast_add,Nat.sub_add_cancel hk]
    exact hx'.trans (by simp)
  have hs : Ico l (l+k) ⊆ a.weights m := by
    intro i hi
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hi
    have hi₀ : (l:ℝ) ≤ i := by exact_mod_cast h₀
    have hi₁ : (i:ℝ) < l+k := by exact_mod_cast h₁
    refine mem_filter.mpr ⟨mem_range.mpr (by unfold l at *;omega),?_⟩
    rcases hr with h|h
    · exact .inl h
    right
    change |(i:ℝ)-x| ≤ _
    rw [abs_le]
    constructor <;> linarith
  simpa using card_le_card hs

theorem width_sq {m : ℕ} (hm : 2*a.p ≤ m) :
    ((m:ℝ)+1)*log a.n ≤ ((a.weights m).card:ℝ)^2 := by
  obtain ⟨hg,hp⟩ := a.log_bounds
  have h₀ : 1 ≤ (m:ℝ) := by have := a.hp;exact_mod_cast (by omega : 1 ≤ m)
  have h₁ : log a.n ≤ m := hp.trans (by exact_mod_cast (by omega : a.p ≤ m))
  let u := √(((m:ℝ)+1)*log a.n)
  have hu : u^2 = ((m:ℝ)+1)*log a.n := sq_sqrt (by positivity)
  have h₂ : u ≤ ((m+1:ℕ):ℝ) := by push_cast;nlinarith
  have h₃ : u+1 ≤ a.rad m := by
    have h₄ := (abs_le.mp (a.rad_close m)).1
    have h₅ := a.rad_sq m
    have h₆ : 25 ≤ a.C^2 := by nlinarith [a.hc]
    have h₇ : 25*(m:ℝ)*log a.n ≤ (a.radius m)^2 := by
      rw [h₅];gcongr
    have h₈ : 0 ≤ a.radius m := by have := a.hc;unfold radius;positivity
    have h₉ : 1 ≤ u := by unfold u;rw [one_le_sqrt];nlinarith
    have h₁₀ : 3*u ≤ a.radius m := by nlinarith
    linarith
  have h₄ : ⌈u⌉₊ ≤ (a.weights m).card :=
    a.width (Nat.ceil_le.mpr h₂) (.inr ((Nat.ceil_lt_add_one (by unfold u;positivity)).le.trans h₃))
  rw [← hu]
  exact pow_le_pow_left₀ (by unfold u;positivity)
    ((Nat.le_ceil u).trans (by exact_mod_cast h₄)) _

theorem paths_bound {d : ℕ} (hd : 2*a.p*2^d ≤ a.n) :
    ((a.n:ℝ)*log a.n)^d ≤ (a.paths d:ℝ)^2*2^(d*(d+1)/2) := by
  have hg := a.log_bounds.1
  induction d with
  | zero => simp [paths]
  | succ d ih =>
    have h₀ : 2*a.p*2^d ≤ a.n := le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))) hd
    let m := a.n/2^(d+1)
    have hm : 2*a.p ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr hd
    have h₁ : (a.n:ℝ) ≤ ((m:ℝ)+1)*2^(d+1) := by
      exact_mod_cast (show a.n ≤ (m+1)*2^(d+1) by
        unfold m
        rw [add_mul,one_mul,mul_comm _ (2^(d+1))]
        have := Nat.mod_add_div a.n (2^(d+1))
        have := Nat.mod_lt a.n (by positivity : 0 < 2^(d+1))
        omega)
    have hu : (a.n:ℝ)*log a.n ≤ ((a.weights m).card:ℝ)^2 * 2^(d+1) := by
      apply le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (a.width_sq hm) (by positivity)
    have he : (d+1)*(d+1+1)/2=d*(d+1)/2+(d+1) := by
      rw [show (d+1)*(d+1+1)=d*(d+1)+(d+1)*2 by ring,Nat.add_mul_div_right _ _ (by decide)]
    rw [pow_succ _ d,he,pow_add (2:ℝ),paths,prod_range_succ,Nat.cast_mul,mul_pow _ _ 2]
    apply le_trans (mul_le_mul (ih h₀) hu (by positivity) (by positivity))
    change ((a.paths d:ℝ)^2 * _) * (((a.weights m).card:ℝ)^2 * _) ≤ _
    exact le_of_eq (mul_mul_mul_comm _ _ _ _)

theorem superpoly {d k : ℕ} (hd : 2*a.p*2^d ≤ a.n) (hk : 4*k ≤ d) :
    a.n^k ≤ a.paths d := by
  have hn := a.hn
  have hp := a.hp
  have h₁ : 2^(d+1) ≤ a.n := by rw [pow_succ'];exact (Nat.mul_le_mul_right _
    (by omega : 2 ≤ 2*a.p)).trans hd
  have h₂ : a.n^d ≤ (a.paths d)^2*2^(d*(d+1)/2) := by
    have hh : (a.n:ℝ)^d ≤ ((a.n:ℝ)*log a.n)^d :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) a.log_bounds.1) _
    exact_mod_cast hh.trans (a.paths_bound hd)
  have h₃ : (2^(d*(d+1)/2):ℕ)^2 ≤ a.n^d := by
    rw [← pow_mul]
    apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self (d*(d+1)) 2))
    rw [Nat.mul_comm d, pow_mul]
    exact Nat.pow_le_pow_left h₁ d
  have h₄ : a.n^d ≤ (a.paths d)^4 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < a.n^d)
    rw [←sq]
    apply le_trans (Nat.pow_le_pow_left h₂ 2)
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ h₃
  apply le_of_pow_le_pow_left₀ (n:=4) (by omega) (by omega)
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right (by omega) (by omega : k*4 ≤ d)).trans h₄

theorem width_upper (m : ℕ) :
    ((a.weights m).card:ℝ) ≤ (2*a.C+2)*√(((m:ℝ)+1)*a.p) := by
  have hp : (6:ℝ) ≤ a.p := by exact_mod_cast a.hp
  have hc := a.hc
  let R := √(((m:ℝ)+1)*a.p)
  have hr : 1 ≤ R := by
    unfold R
    rw [one_le_sqrt]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  by_cases h : m ≤ 2*a.p
  · have h₁ : (m:ℝ) ≤ 2*a.p := by exact_mod_cast h
    have h₂ : (m:ℝ)+1 ≤ 2*R := by
      have h₃ : R^2 = ((m:ℝ)+1)*a.p := sq_sqrt (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    apply le_trans (by exact_mod_cast (card_filter_le _ _).trans (card_range (m+1)).le :
      ((a.weights m).card:ℝ) ≤ m+1)
    change _ ≤ _*R
    nlinarith
  by_cases hu : (a.weights m).Nonempty
  · let l := (a.weights m).min' hu
    let r := (a.weights m).max' hu
    have hl : l ∈ a.weights m := min'_mem _ _
    have hr' : r ∈ a.weights m := max'_mem _ _
    have hlr : l ≤ r := le_max' _ _ hl
    have h₀ : a.weights m ⊆ Icc l r := fun i hi =>
      mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have h₁ : ((a.weights m).card:ℝ) ≤ (r:ℝ)+1-l := by
      have ht := card_le_card h₀
      rw [Nat.card_Icc] at ht
      exact_mod_cast (show ((a.weights m).card:ℝ) ≤ (r:ℝ)+1-l by
        rw [le_sub_iff_add_le];exact_mod_cast (by omega : (a.weights m).card+l ≤ r+1))
    have hl' := (abs_le.mp ((mem_filter.mp hl).2.resolve_left h)).1
    have hr'' := (abs_le.mp ((mem_filter.mp hr').2.resolve_left h)).2
    have h₂ : a.radius m ≤ a.C*R := by
      unfold radius R
      gcongr
      · simp
      · exact a.log_bounds.2
    change _ ≤ _*R
    linarith [(abs_le.mp (a.rad_close m)).2]
  rw [not_nonempty_iff_eq_empty.mp hu,card_empty,Nat.cast_zero]
  positivity

theorem two_levels {m : ℕ} (hm : 0 < m) :
    ((a.weights (m/2)).card:ℝ)*(a.weights (m/4)).card ≤ (2*a.C+2)^2*m*a.p := by
  have hc := a.hc
  let K := 2*a.C+2
  have h (k : ℕ) (hk : k < m) : ((a.weights k).card:ℝ) ≤ K*√((m:ℝ)*a.p) := by
    apply le_trans (a.width_upper k)
    unfold K
    gcongr
    exact_mod_cast hk
  apply le_trans (mul_le_mul (h _ (by omega : m/2 < m)) (h _ (by omega : m/4 < m))
    (by positivity) (by unfold K;positivity))
  rw [←sq,mul_pow,sq_sqrt (by positivity),←mul_assoc]

end Parameters
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
open Real Finset
open scoped Classical

structure Layer where
  e : ℕ
  M : ℕ → ℕ

def Layer.value (x : Layer) (w : ℕ) := x.M w*2^x.e

namespace Parameters
variable (a : Parameters)

def m₀ := ⌈8*a.C^2*log a.n⌉₊
def wide (m w : ℕ) := m ≤ a.m₀ ∨ a.Active m w

theorem precision_floor (hp : a.p = bits a.n (a.alpha+1)+4) : 2*a.p ≤ a.m₀ := by
  have h := a.log_bounds.1
  have ha := a.ha
  have h₀ : logb 2 a.n ≤ 2*log a.n := by
    rw [logb,div_le_iff₀ (log_pos (by norm_num))]
    nlinarith [log_two_gt_d9]
  have h₁ : 0 ≤ logb 2 a.n := logb_nonneg (by norm_num)
    (by have := a.hn;exact_mod_cast (by omega : 1 ≤ a.n))
  have h₂ : (a.p:ℝ) ≤ (a.alpha+1)*logb 2 a.n+5 := by
    rw [hp,bits]
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (a.alpha+1)*logb 2 a.n)]
  have h₃ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ a.alpha+1 by linarith)
  have h₄ := mul_le_mul_of_nonneg_right a.hc' (show 0 ≤ log a.n by linarith)
  have h₅ : 2*(a.p:ℝ) ≤ 8*a.C^2*log a.n := by nlinarith
  exact_mod_cast h₅.trans (Nat.le_ceil _)

def wideRows (l r w : ℕ) :=
  (A l r w).filter fun i => a.wide l i ∧ a.wide r (w-i)

def raw (l r : ℕ) (L R : Layer) (w : ℕ) :=
  ∑ i ∈ a.wideRows l r w, L.M i * R.M (w-i)

/-- Minimum of the per-weight shifts, equivalent to subtracting
the precision after taking the minimum bit length. -/
def common (m : ℕ) (v : ℕ → ℕ) :=
  sInf ((fun w => shift a.p (v w)) '' {w | w ≤ m ∧ a.wide m w})

def merge (l r : ℕ) (L R : Layer) : Layer :=
  let v := a.raw l r L R
  let t := a.common (l+r) v
  ⟨L.e+R.e+t,fun w => v w / 2^t⟩

def fixed (m : ℕ) : Layer :=
  if _ : m ≤ a.m₀ then ⟨0, m.choose⟩ else
    a.merge (m/2) (m-m/2) (fixed (m/2)) (fixed (m-m/2))
termination_by m
decreasing_by
  all_goals
    have h : 1 ≤ a.m₀ := by
      have hc := a.hc
      have hg := a.log_bounds.1
      have he : (1:ℝ) ≤ 8*a.C^2*log a.n :=
        one_le_mul_of_one_le_of_one_le (by nlinarith) hg
      exact_mod_cast he.trans (Nat.le_ceil _)
    omega

theorem common_le {m w : ℕ} (v : ℕ → ℕ) (hw : w ≤ m) (hp : a.wide m w) :
    a.common m v ≤ shift a.p (v w) :=
  Nat.sInf_le ⟨w,⟨hw,hp⟩,rfl⟩

theorem round_lower {v t : ℕ} (ht : t ≤ shift a.p v) :
    (1-1/(8*a.D))*(v:ℝ) ≤ ((v/2^t*2^t:ℕ):ℝ) := by
  have hd := a.Dge
  by_cases h : t=0
  · simp only [h,pow_zero,Nat.div_one,mul_one]
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  have h₀ : v ≠ 0 := by
    intro he
    have := a.hp
    simp [he,shift] at ht
    omega
  have hp := a.hp
  have h₁ : 2^(a.p-1)*2^t ≤ v := by
    rw [←pow_add]
    apply Nat.pow_le_of_le_log h₀
    unfold shift at ht
    omega
  have h₂ : 2^a.p*(v%2^t) ≤ 2*v := by
    rw [show 2^a.p=2*2^(a.p-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)]]
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (Nat.mod_lt v (by positivity)).le).trans h₁)
  let M : ℝ := (v%2^t:ℕ)
  have h₃ : 2^a.p*M ≤ 2*(v:ℝ) := by unfold M;exact_mod_cast h₂
  have h₄ : M ≤ (v:ℝ)/(8*a.D) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (show 16*a.D ≤ 2^a.p from a.hpm)
      (by unfold M;positivity : 0 ≤ M)]
  have he : M + ((v/2^t*2^t:ℕ):ℝ) = v := by
    unfold M
    exact_mod_cast (show v%2^t+v/2^t*2^t=v by rw [mul_comm,Nat.mod_add_div])
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith

theorem merge_lower {l r w : ℕ} (L R : Layer) (hw : w ≤ l+r) (hp : a.wide (l+r) w) :
    (1-1/(8*a.D))*(∑ i ∈ a.wideRows l r w, (L.value i:ℝ)*R.value (w-i)) ≤
      (a.merge l r L R).value w := by
  let v := a.raw l r L R
  let t := a.common (l+r) v
  have h₀ : ∑ i ∈ a.wideRows l r w, L.value i*R.value (w-i) = v w * 2^(L.e+R.e) := by
    unfold v raw
    rw [sum_mul,pow_add]
    exact sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
  have h₁ : ∑ i ∈ a.wideRows l r w, (L.value i:ℝ)*R.value (w-i) =
      (v w:ℝ)*2^(L.e+R.e) := by exact_mod_cast h₀
  rw [h₁,←mul_assoc]
  have h₂ := mul_le_mul_of_nonneg_right (a.round_lower (a.common_le v hw hp))
    (by positivity : 0 ≤ (2:ℝ)^(L.e+R.e))
  refine h₂.trans_eq ?_
  change _ = ((v w/2^t*2^(L.e+R.e+t):ℕ):ℝ)
  rw [Nat.add_comm _ t,pow_add 2 t,←mul_assoc]
  push_cast
  rfl

def fixedValid (m w : ℕ) :=
  (1-1/(5*a.D))^(m-1)*(m.choose w:ℝ) ≤ (a.fixed m).value w

theorem fixed_step {l r w : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hn : l+r ≤ a.n) (hw : w ≤ l+r) (hb : l ≤ r+1) (hb' : r ≤ l+1)
    (hp : a.Active (l+r) w)
    (ih : ∀ i ∈ a.wideRows l r w, a.fixedValid l i ∧ a.fixedValid r (w-i)) :
    (1-1/(5*a.D))^(l+r-1)*((l+r).choose w:ℝ) ≤
      (a.merge l r (a.fixed l) (a.fixed r)).value w := by
  have hs : (1-1/(25*a.D))*((l+r).choose w:ℝ) ≤
      ∑ i ∈ a.wideRows l r w, amount l r i (w-i) := by
    apply le_trans (a.window_sum hl hr hn hb hb' hp)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h₁,.inr h₂,.inr h₃⟩
    intro i _ _
    unfold amount
    positivity
  let z := 1-1/(5*a.D)
  have hz : 0 < z := a.cost _ (by norm_num)
  let y := 1-1/(8*a.D)
  have hy : 0 < y := a.cost _ (by norm_num)
  have h₂ : z^(l-1+(r-1))*(∑ i ∈ a.wideRows l r w, amount l r i (w-i)) ≤
      ∑ i ∈ a.wideRows l r w, ((a.fixed l).value i:ℝ)*(a.fixed r).value (w-i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [pow_add,amount,mul_mul_mul_comm]
    exact mul_le_mul (ih i hi).1 (ih i hi).2 (by positivity) (by positivity)
  apply le_trans _ (a.merge_lower _ _ hw (.inr hp))
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ hy.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (pow_nonneg hz.le _)) hy.le)
  change z^(l+r-1)*_ ≤ _
  rw [show l+r-1=l-1+(r-1)+1 by omega,pow_succ]
  have hc : z ≤ y*(1-1/(25*a.D)) := by
    have := a.Dge
    unfold z y
    field_simp
    nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity))
  exact le_of_eq (by ring)

theorem all_fixed {m w : ℕ} (hm : 0 < m) (hn : m ≤ a.n) (hw : w ≤ m)
    (hp : a.wide m w) : a.fixedValid m w := by
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    by_cases h : m ≤ a.m₀
    · rw [fixedValid,fixed,dite_eq_left h]
      simp only [Layer.value,pow_zero,mul_one]
      have := a.Dge
      exact mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (a.cost _ (by norm_num)).le (sub_le_self _ (by positivity)))
    have h₀ : 1 ≤ a.m₀ := by
      have hc := a.hc
      have hg := a.log_bounds.1
      have he : (1:ℝ) ≤ 8*a.C^2*log a.n :=
        one_le_mul_of_one_le_of_one_le (by nlinarith) hg
      exact_mod_cast he.trans (Nat.le_ceil _)
    let l := m/2
    let r := m-m/2
    have hl : 0 < l := by unfold l;omega
    have hr : 0 < r := by unfold r;omega
    have he : l+r = m := by unfold l r;omega
    have h₁ := a.fixed_step hl hr (by omega) (by omega : w ≤ l+r)
      (by unfold l r;omega) (by unfold l r;omega) (by rw [he];exact hp.resolve_left h)
      (fun i hi => by
        simp only [wideRows,A,mem_filter,mem_range] at hi
        exact ⟨ih l (by omega) hl (by omega) (by omega) hi.2.1,
          ih r (by omega) hr (by omega) hi.1.2.2 hi.2.2⟩)
    rw [he] at h₁
    rw [fixedValid,fixed,dite_eq_right h]
    exact h₁

theorem fixed_retention {m w : ℕ} (hm : 0 < m) (hn : m ≤ a.n) (hw : w ≤ m)
    (hp : a.wide m w) :
    max ((2:ℝ)^(-0.37:ℝ)) (1-1/(5*(a.n:ℝ)^a.alpha))*(m.choose w:ℝ) ≤ (a.fixed m).value w := by
  exact (mul_le_mul_of_nonneg_right (a.budget hn) (by positivity)).trans (a.all_fixed hm hn hw hp)

end Parameters
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP
end
