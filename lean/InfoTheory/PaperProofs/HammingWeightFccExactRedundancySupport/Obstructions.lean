import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Mixtures

/-! # Periodic binary dual inequalities and the two obstructions -/
noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.General
open Finset Shift
open InfoTheory.PaperProofs.SymbolPairFCC (shift_sum)
open scoped Classical

def binaryCheck (H D : ℕ) (w P : ℕ → ℕ) : Bool :=
  (List.range (2^H)).all fun v =>
    [false,true].all fun a => decide
      ((∑ j ∈ Icc 1 H, w j * (if v.testBit (j-1) = a then 0 else 1)) +
        P (roll H v a) ≤ D+P v)

def reg (H : ℕ) (s : Cycle) (t : ℕ) :=
  pack H (fun j => s.read (t+(H-1-j)) false)

theorem reg_next (H : ℕ) (s : Cycle) (t : ℕ) :
    roll H (reg H s t) (s.read (t+H) false) = reg H s (t+1) := by
  cases H with
  | zero => simp [roll,reg,pack,Nat.mod_one]
  | succ H =>
    let f (j : ℕ) := s.read (t+(H-j)) false
    let g (j : ℕ) := s.read (t+1+(H-j)) false
    let z (j : ℕ) := if j ≤ H then g j else f H
    have hz : pack (H+1) z = pack (H+1) g := pack_ext
      (fun i hi => by simp [z,show i ≤ H by omega])
    change roll (H+1) (pack (H+1) f) _ = pack (H+1) g
    rw [← hz]
    apply roll_pack
    · simp [z,g,show t+1+H=t+(H+1) by omega]
    intro i hi
    by_cases h : i < H
    · simp [z,g,f,show i+1 ≤ H by omega,show t+1+(H-(i+1))=t+(H-i) by omega]
    · simp [z,show i=H by omega]

theorem binary_bound {H D : ℕ} {w P : ℕ → ℕ} (hc : binaryCheck H D w P = true) (s : Cycle) :
    (∑ j ∈ Icc 1 H, (w j:ℝ)*s.dist j false false) ≤ D := by
  let f (t j : ℕ) := (w j:ℝ)*delta (s.read (t+(H-j)) false) (s.read (t+H) false)
  let p (t : ℕ) : ℝ := P (reg H s t)
  have hh (t : ℕ) : (∑ j ∈ Icc 1 H, f t j) + p (t+1) ≤ D+p t := by
    let a := s.read (t+H) false
    have h0 := List.all_eq_true.mp hc (reg H s t) (List.mem_range.mpr (pack_lt _ _))
    have h1 := of_decide_eq_true (List.all_eq_true.mp h0 a (by cases a <;> simp))
    unfold a at h1
    rw [reg_next] at h1
    have h2 := Nat.cast_le (α := ℝ) |>.mpr h1
    rw [Nat.cast_add,Nat.cast_sum,Nat.cast_add] at h2
    apply le_trans _ h2
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    unfold f reg delta
    rw [at_pack _ (by omega : j-1 < H),show H-1-(j-1)=H-j by omega]
    split <;> simp_all only [Nat.cast_mul, Nat.cast_zero, mul_zero, mul_one]
  have he (i : ℕ) : p (i+s.n) = p i := by
    unfold p reg
    congr 2
    apply pack_ext
    intro j _
    rw [Nat.add_right_comm,s.period]
  have ha := sum_le_sum (s := range s.n) (fun t _ => hh t)
  rw [sum_add_distrib,sum_add_distrib,shift_sum p he 1,sum_const,card_range,nsmul_eq_mul,
    add_le_add_iff_right,sum_comm] at ha
  have hx (j : ℕ) (hj : j ∈ Icc 1 H) :
      (∑ t ∈ range s.n, f t j) = (w j:ℝ)*s.dist j false false*s.n := by
    have hv := s.reindex (H-j) j false false
    rw [Nat.sub_add_cancel (mem_Icc.mp hj).2] at hv
    unfold f
    rw [← mul_sum,hv,mul_assoc]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr s.hn : (0:ℝ) < s.n)
  rw [sum_mul, mul_comm (D:ℝ),← sum_congr rfl hx]
  exact ha

def w4 (j : ℕ) := ([0, 4, 0, 0, 1] : List ℕ)[j]?.getD 0
def P4 (v : ℕ) := ([2, 1, 1, 2, 3, 0, 2, 1, 1, 2, 0, 3, 2, 1, 1, 2] : List ℕ)[v]?.getD 0
theorem check4 : binaryCheck 4 4 w4 P4 = true := by decide +kernel
def w7 (j : ℕ) := ([0, 5, 4, 3, 3, 3, 3, 3] : List ℕ)[j]?.getD 0
def P7 (v : ℕ) := ([18, 8, 9, 3, 9, 3, 4, 2, 10, 2, 3, 1, 4, 1, 2, 4, 11, 3, 3, 0, 4, 0, 0, 3, 5, 0, 0, 2, 2, 2, 3, 9, 12, 4, 3, 1, 4, 0, 0, 2, 4, 0, 0, 1, 1, 0, 0, 8, 7, 1, 0, 1, 1, 0, 0, 7, 3, 1, 0, 6, 2, 6, 5, 15, 15, 5, 6, 2, 6, 0, 1, 3, 7, 0, 0, 1, 1, 0, 1, 7, 8, 0, 0, 1, 1, 0, 0, 4, 2, 0, 0, 4, 1, 3, 4, 12, 9, 3, 2, 2, 2, 0, 0, 5, 3, 0, 0, 4, 0, 3, 3, 11, 4, 2, 1, 4, 1, 3, 2, 10, 2, 4, 3, 9, 3, 9, 8, 18] : List ℕ)[v]?.getD 0
theorem check7 : binaryCheck 7 14 w7 P7 = true := by decide +kernel

theorem binary_four (s : Cycle) :
    4*s.dist 1 false false+s.dist 4 false false ≤ 4 := by
  have h := binary_bound check4 s
  rw [show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide] at h
  norm_num [w4] at h
  linarith

theorem four_sum (L : Mix) :
    4*score L 1 false false + score L 4 false false ≤ 4*mass L := by
  induction L with
  | nil => simp [score,mass]
  | cons p L ih =>
    simp only [score,mass,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih,mul_le_mul_of_nonneg_left (binary_four p.s) p.hw]

def g₄ (j : ℕ) : ℝ := if j = 1 ∨ j = 4 then 1 else 0

theorem nonmono_lower {r : ℝ} (hr : r ∈ Separated 4 g₄ (1/2)) : 7/4 ≤ r := by
  obtain ⟨L,hL,q,hq,h,rfl⟩ := hr
  have aux (j : ℕ) (hj : j=1 ∨ j=4) :
      1 ≤ score L j false false ∧ 3/2 ≤ q + score L j false false := by
    have hx := h j (mem_Icc.mpr (by omega))
    have hc (a b : Bool) : score (⟨thermometer,q,hq⟩::L) j a b =
        q*delta a b + score L j false false := by
      change q*thermometer.dist j a b + score L j a b = _
      rw [thermometer_dist,binary_score hL]
    have hh := hx.2.2.1
    have hv := hx.1
    rw [hc] at hh hv
    norm_num [g₄,hj,delta] at hh hv
    exact ⟨hv,by linarith⟩
  have h1 := aux 1 (by simp)
  have h4 := aux 4 (by simp)
  linarith [four_sum L]

def mk (n u v : ℕ) (hn : 0 < n := by decide) : Cycle :=
  ⟨n,hn,fun i a => if a then v.testBit i else u.testBit i⟩

def bargain : Cycle := mk 3 5 1
def alternating : Cycle := mk 2 2 2
def eight : Cycle := mk 8 90 90

def cheap : Mix := [⟨bargain,3/2,by norm_num⟩]
def separate : Mix := [⟨alternating,1/4,by norm_num⟩,⟨eight,1,by norm_num⟩]

theorem bin_mk (n u : ℕ) (hn : 0 < n) : (mk n u u hn).Binary := fun _ => rfl

def count (s : Cycle) (j : ℕ) (a b : Bool) :=
  ∑ i ∈ range s.n, if s.read i a = s.read (i+j) b then 0 else 1

theorem counts (s : Cycle) (j : ℕ) (a b : Bool) :
    s.dist j a b = (count s j a b:ℝ) / s.n := by
  unfold Cycle.dist count delta
  simp [Nat.cast_sum,apply_ite]

theorem cheap_ok : 3/2 ∈ Coupled 4 g₄ (1/2) := by
  refine ⟨cheap,?_,by simp [mass,cheap]⟩
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  interval_cases j <;> norm_num [g₄,score,cheap,bargain,Cycle.dist,Cycle.read,mk,
    sum_range_succ,delta,Nat.testBit_eq_decide_div_mod_eq]

theorem separate_ok : 7/4 ∈ Separated 4 g₄ (1/2) := by
  refine ⟨separate,?_,1/2,by norm_num,?_,by norm_num [mass,separate]⟩
  · intro p hp
    simp only [separate,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact bin_mk 2 2 (by decide)
    · exact bin_mk 8 90 (by decide)
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  interval_cases j <;> norm_num [g₄,score,separate,thermometer,alternating,eight,Cycle.dist,
    Cycle.read,mk,sum_range_succ,delta,Nat.testBit_eq_decide_div_mod_eq]

theorem nonmonotone :
    sInf (Coupled 4 g₄ (1/2)) = 3/2 ∧ sInf (Separated 4 g₄ (1/2)) = 7/4 := by
  refine ⟨le_antisymm (csInf_le coupled_bdd cheap_ok) (le_csInf ⟨_,cheap_ok⟩ ?_),
    le_antisymm (csInf_le sep_bdd separate_ok) (le_csInf ⟨_,separate_ok⟩ fun _ => nonmono_lower)⟩
  rintro _ ⟨L,hL,rfl⟩
  have h := (hL 1 (by decide)).2.2.1.trans (score_le _ _ _ _)
  norm_num [g₄] at h
  linarith


def yStar (j : ℕ) := (w7 j:ℝ)/14

theorem tight :
    IsGreatest {r | ∃ s : Cycle, s.Binary ∧
      r = ∑ j ∈ Icc 1 7, yStar j * s.dist j false false} 1 := by
  constructor
  · refine ⟨alternating,bin_mk 2 2 (by decide),?_⟩
    rw [show Icc 1 7 = ({1,2,3,4,5,6,7}:Finset ℕ) by decide]
    norm_num [yStar,w7,alternating,mk,Cycle.dist,Cycle.read,delta,sum_range_succ,
      Nat.testBit_eq_decide_div_mod_eq]
  · rintro _ ⟨s,_,rfl⟩
    simp only [yStar, div_mul_eq_mul_div,← sum_div]
    exact (div_le_one (by norm_num)).mpr (by exact_mod_cast binary_bound check7 s)

theorem monotone_y : (∀ j ∈ Icc 1 7, 0 ≤ yStar j) ∧ AntitoneOn yStar (Set.Icc 1 7) := by
  refine ⟨fun j _ => by unfold yStar; positivity,?_⟩
  intro i hi j hj hij
  have h : ∀ a : Fin 8, ∀ b : Fin 8, 1 ≤ a.val → a.val ≤ b.val → w7 b.val ≤ w7 a.val := by
    decide +kernel
  have hx := h ⟨i,by simp at hi; omega⟩ ⟨j,by simp at hj; omega⟩ hi.1 hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hx) (by norm_num)

def c1 := mk 14 0xee2 0x1ec2
def c2 := mk 14 0x2b6d 0x929
def c3 := mk 14 0x21bc 0x23b8
def c4 := mk 14 0xa49 0x1b6b

def fourCounts (j : ℕ) (a b : Bool) :=
  count c1 j a b + count c2 j a b + count c3 j a b + count c4 j a b

theorem count_data : (∀ j ∈ Icc 1 7,
    fourCounts j false false = fourCounts j true true ∧
    fourCounts j true false = fourCounts j false false + 4 ∧
    fourCounts j false false ≤ fourCounts j false true + 4) ∧
    (∑ j ∈ Icc 1 7, w7 j * fourCounts j false false) = 732 := by
  decide +kernel

def potentialValue (x y z w : ℕ → ℝ) (s : Cycle) :=
  ∑ j ∈ Icc 1 7, (x j * s.dist j false false + y j * s.dist j true true +
    z j * s.dist j true false + w j * s.dist j false true)

theorem no_lift {x y z w : ℕ → ℝ}
    (hn : ∀ j ∈ Icc 1 7, 0 ≤ x j ∧ 0 ≤ y j ∧ 0 ≤ z j ∧ 0 ≤ w j)
    (he : ∀ j ∈ Icc 1 7, x j + y j + z j + w j = yStar j)
    (hl : 1 ≤ ∑ j ∈ Icc 1 7, (z j - w j)) :
    ∃ s : Cycle, s.n = 14 ∧ 197/196 ≤ potentialValue x y z w s := by
  let f (s : Cycle) (j : ℕ) := x j * s.dist j false false + y j * s.dist j true true +
    z j * s.dist j true false + w j * s.dist j false true
  have step (j : ℕ) (hj : j ∈ Icc 1 7) :
      (w7 j:ℝ)*fourCounts j false false /196 + (z j - w j)*4/14 ≤
      f c1 j + f c2 j + f c3 j + f c4 j := by
    have hx : f c1 j + f c2 j + f c3 j + f c4 j =
        (x j * fourCounts j false false + y j * fourCounts j true true +
        z j * fourCounts j true false + w j * fourCounts j false true)/14 := by
      simp only [f,counts,fourCounts,Nat.cast_add,show c1.n=14 from rfl,show c2.n=14 from rfl,
        show c3.n=14 from rfl,show c4.n=14 from rfl]
      push_cast
      ring
    obtain ⟨h1,h2,h3⟩ := count_data.1 j hj
    rw [hx,← h1,h2,Nat.cast_add]
    have h4 : (fourCounts j false false:ℝ) ≤ fourCounts j false true + (4:ℝ) := by exact_mod_cast h3
    have hh := congrArg (fun a => a*(fourCounts j false false:ℝ)) (he j hj)
    simp only [yStar] at hh
    push_cast
    linarith only [hh,mul_le_mul_of_nonneg_left h4 (hn j hj).2.2.2]
  have h := sum_le_sum step
  rw [sum_add_distrib,← sum_div,← sum_div,← sum_mul,sum_add_distrib,sum_add_distrib,
    sum_add_distrib] at h
  have h0 : (∑ j ∈ Icc 1 7, (w7 j:ℝ)*fourCounts j false false) = 732 := by
    exact_mod_cast count_data.2
  rw [h0] at h
  by_contra! hbad
  have h1 := hbad c1 rfl
  have h2 := hbad c2 rfl
  have h3 := hbad c3 rfl
  have h4 := hbad c4 rfl
  unfold potentialValue at h1 h2 h3 h4
  unfold f at h
  linarith

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.General
end
